/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Differentials of a family of maps applied to tangent fields

Let `f p : M → N` be a jointly `C^m` family of maps between manifolds, with parameters `p` in a
manifold `P`, and let `n + 1 ≤ m`. The differential of the family, applied to `C^n` tangent fields
along `C^n` maps into `P` and `M`, is a `C^n` tangent field of `N` along the composite. These are
the versions for families of `ContMDiffAt.mfderiv_apply_sectionAlong`.

## Main results

* `ContMDiffAt.mfderiv_uncurry_apply_sectionAlong`: the differential of `(p, x) ↦ f p x`, applied to
  a field along a map into `P` and a field along a map into `M`.
* `ContMDiffAt.mfderiv_right_apply_sectionAlong`: the differentials of the members `f p`, applied to
  a field along a map into `M`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  [TopologicalSpace HP] [TopologicalSpace P] [ChartedSpace HP P]
  {IP : ModelWithCorners 𝕜 EP HP} [IsManifold IP 1 P]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX]
  [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  {IX : ModelWithCorners 𝕜 EX HX} {m n : ℕ∞ω} {b : X → P} {c : X → M}
  {s : ∀ y : X, TangentSpace IP (b y)} {t : ∀ y : X, TangentSpace I (c y)}

/-- For a jointly `C^m` family of maps `f p : M → N`, the differential of the uncurried family sends
a pair of `C^n` tangent fields, along a map `b` into the parameters and a map `c` into `M`, to a
`C^n` field along `y ↦ f (b y) (c y)` when `n + 1 ≤ m`. -/
theorem ContMDiffAt.mfderiv_uncurry_apply_sectionAlong {f : P → M → N} {x : X}
    (hf : ContMDiffAt (IP.prod I) J m (Function.uncurry f) (b x, c x))
    (hs : ContMDiffAt IX IP.tangent n (fun y ↦ Bundle.TotalSpace.mk' EP (b y) (s y)) x)
    (ht : ContMDiffAt IX I.tangent n (fun y ↦ Bundle.TotalSpace.mk' E (c y) (t y)) x)
    (hnm : n + 1 ≤ m) :
    ContMDiffAt IX J.tangent n (fun y ↦ Bundle.TotalSpace.mk' F (f (b y) (c y))
      (mfderiv (IP.prod I) J (Function.uncurry f) (b y, c y) (s y, t y))) x :=
  hf.mfderiv_apply_sectionAlong (b := fun y ↦ (b y, c y)) (s := fun y ↦ (s y, t y))
    (contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp x (hs.prodMk ht)) hnm

/-- For a jointly `C^m` family of maps `f p : M → N`, the differentials of the members `f (b y)`
send a `C^n` tangent field along a map `c` into `M` to a `C^n` field along `y ↦ f (b y) (c y)`,
when the parameter `b` is `C^n` and `n + 1 ≤ m`. -/
theorem ContMDiffAt.mfderiv_right_apply_sectionAlong {f : P → M → N} {x : X}
    (hf : ContMDiffAt (IP.prod I) J m (Function.uncurry f) (b x, c x))
    (hb : ContMDiffAt IX IP n b x)
    (ht : ContMDiffAt IX I.tangent n (fun y ↦ Bundle.TotalSpace.mk' E (c y) (t y)) x)
    (hnm : n + 1 ≤ m) :
    ContMDiffAt IX J.tangent n (fun y ↦ Bundle.TotalSpace.mk' F (f (b y) (c y))
      (mfderiv I J (f (b y)) (c y) (t y))) x := by
  -- The differential of a member is that of the uncurried family on the vectors `(0, v)`.
  refine (hf.mfderiv_uncurry_apply_sectionAlong
    ((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace IP : P → Type _)).contMDiffAt.comp x hb)
    ht hnm).congr_of_eventuallyEq ?_
  have hc : ContMDiffAt IX I n c x := (Bundle.contMDiffAt_totalSpace_iff.1 ht).1
  filter_upwards [(hb.prodMk hc).continuousAt.eventually ((hf.of_le
    (le_add_self.trans hnm)).eventually_mdifferentiableAt one_ne_zero)] with y hy
  exact congrArg (Bundle.TotalSpace.mk' F (f (b y) (c y)))
    (hy.mfderiv_uncurry_apply_zero_mk (t y)).symm
