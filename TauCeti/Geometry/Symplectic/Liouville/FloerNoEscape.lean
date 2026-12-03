/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.FloerMaximumPrinciple
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.ReProdIm

/-!
# No escape for Floer cylinders of Hamiltonians linear at infinity

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. Symplectic homology is built from Floer cylinders `u : ℝ × (ℝ ⧸ ℤ) → M` of
Hamiltonians which are linear at infinity, `K = a r + b` on `{r > R}`, and from the continuation
cylinders between them, along which the slope `a` varies with the point `w = s + i t` of the
cylinder. Here a cylinder is a map `u : ℂ → M` periodic of period `I`, and it solves the Floer
equation

`∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`,

with the convention `ι_{X_K} ω = dK`, at the points which it maps into `{r > R}`. If the almost
complex structures `J_w` are of contact type and tamed by `ω` on `{r > R}`, and the slope does
not decrease in `s`, then a Floer cylinder whose two ends lie in `{r ≤ R}` lies entirely in
`{r ≤ R}` (`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`), and
so does a Floer cylinder whose ends converge to loops in `{r ≤ R}`, such as `1`-periodic orbits
of the Hamiltonians at its ends
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`). This is
the a priori bound which confines the Floer and continuation cylinders of Hamiltonians linear at
infinity to the compact set `{r ≤ R}`, the input needed before compactness for Floer cylinders can
be applied in the construction of symplectic homology.

On `{r > R}` the Hamiltonian vector field of `K_w` is `a(w) X_r`
(`TauCeti.IsLiouvilleCompletion.hamiltonianVectorField_eq_smul_of_eventuallyEq`), with
`α(X_r) = -r`
(`TauCeti.IsLiouvilleCompletion.apply_hamiltonianVectorField_liouvilleRadialCoordinate`) and
`ι_{X_r} dα = ι_{X_r} ω = dr`. So the bound is the maximum principle
`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`, by which
`Δ(r ∘ u) = ω(∂ₛu, J ∂ₛu) + ∂ₛa r(u) ≥ 0` there.

The monotonicity of the slope is where the direction of continuation maps enters: where the
slope decreases in `s`, the term `∂ₛa r(u)` is negative and `r ∘ u` need not be subharmonic, so
continuation cylinders are only confined to a compact set when they go from a smaller slope to a
larger one.

## Main results

* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`: a Floer
  cylinder of Hamiltonians linear at infinity, with slope nondecreasing in `s`, whose ends lie in
  `{r ≤ R}`, lies in `{r ≤ R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`: the same
  for a Floer cylinder whose ends converge to loops in `{r ≤ R}`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (the maximum principle for Floer cylinders of Hamiltonians linear at infinity).
-/

public section

open Set Complex Filter
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {J : ℂ → SmoothAlmostComplexStructure I M} {u : ℂ → M} {K : ℂ → M → ℝ} {a b : ℂ → ℝ}

/-- **No escape for Floer cylinders of Hamiltonians linear at infinity.** Let `r` be the radial
coordinate of a completion of the Liouville domain `W`, let `R ≥ 1`, and let `K_w` be a family of
Hamiltonians depending on the point `w` of the cylinder, linear at infinity in the sense that
`K_w = a(w) r + b(w)` on `{r > R}`. Let `J_w` be a family of almost complex structures which on
`{r > R}` are of contact type, `dr ∘ J_w = -α`, and tamed by `ω`.

Let `u : ℂ → M` be periodic of period `I`, a cylinder, with `r ∘ u` continuous. Suppose that at
the points `w` which it maps into `{r > R}`, `u` is `C²` and solves the Floer equation
`∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`, and the slope `a` is differentiable at `w` and nondecreasing in
`s`, `∂ₛa(w) ≥ 0`. If `u` maps the two ends `|ℜ z| ≥ T` of the cylinder into `{r ≤ R}`, then it
maps the whole cylinder into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_le_cylinder_ends (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ} (hR : 1 ≤ R)
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = a w * liouvilleRadialCoordinate Z W x + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (ha : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ a z)
    (has : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → 0 ≤ fderiv ℝ a z 1)
    (hends : ∀ z : ℂ, T ≤ |z.re| → liouvilleRadialCoordinate Z W (u z) ≤ R) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  set r := liouvilleRadialCoordinate Z W
  -- On `{r > R}` the point lies outside `W`, where `r` is smooth.
  have hW (x : M) (hx : R < r x) : x ∉ W :=
    (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 (hR.trans_lt hx)
  have hρ (x : M) (hx : R < r x) : ContMDiffAt I 𝓘(ℝ) 2 r x :=
    (h.contMDiffAt_liouvilleRadialCoordinate hZ (hW x hx)).of_le (by simp)
  -- There the Hamiltonian vector field of `K_w` is `a(w) X_r`.
  have hX (w : ℂ) (x : M) (hx : R < r x) :
      ω.hamiltonianVectorField (K w) x = a w • ω.hamiltonianVectorField r x := by
    have hev : K w =ᶠ[𝓝 x] (fun ρ ↦ a w * ρ + b w) ∘ r := by
      filter_upwards [(h.continuous_liouvilleRadialCoordinate hZ).continuousAt.eventually
        (lt_mem_nhds hx)] with y hy
      exact hK w y hy
    rw [h.hamiltonianVectorField_eq_smul_of_eventuallyEq hZ (hW x hx) hev (by fun_prop)]
    congr 1
    exact (((hasDerivAt_id _).const_mul (a w)).add_const (b w)).deriv.trans (mul_one _)
  refine Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends
    (zero_le_one.trans hR) hper hf hu (fun w hw ↦ (hF w hw).trans (by rw [hX w _ hw])) ha has hρ
    (fun x _ ↦ ((isSmoothForm_def _ _).1 α.isSmoothForm x).of_le (by simp)) hJ
    (fun x hx ↦ h.apply_hamiltonianVectorField_liouvilleRadialCoordinate hZ (hW x hx))
    (fun x _ v ↦ ?_) (fun w x hx v ↦ ?_) hends z
  · -- `ι_{X_r} dα = ι_{X_r} ω = dr`.
    rw [h.mextDeriv_eq, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
      h.isNondegenerate.eval₂_hamiltonianVectorField]
  · rw [h.mextDeriv_eq]
    simpa only [SmoothBundleForm.eval₂_apply] using htame w x hx v

/-- **No escape for Floer cylinders whose ends converge to loops in `{r ≤ R}`.** Under the
hypotheses of `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`,
suppose instead that as `s → -∞` and `s → +∞` the loops `t ↦ u (s + i t)` converge, jointly in
`s` and `t ∈ [0, 1]`, to loops `p` and `q` lying in `{r ≤ R}`, such as `1`-periodic orbits of the
Hamiltonians at the two ends. Then `u` maps the whole cylinder into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ} (hR : 1 ≤ R) {p q : ℝ → M}
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = a w * liouvilleRadialCoordinate Z W x + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (ha : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ a z)
    (has : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → 0 ≤ fderiv ℝ a z 1)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- The ends only approach `{r ≤ R}`, so prove the bound `r ≤ R'` for every `R' > R`: on long
  -- enough ends the cylinder lies in the open set `{r < R'}`.
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  obtain ⟨T, hT⟩ := exists_forall_mem_of_tendsto_strip_ends
    (U := {x | liouvilleRadialCoordinate Z W x < R'})
    (isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ) continuous_const)
    (fun t ht ↦ (hp t ht).trans_lt hR') (fun t ht ↦ (hq t ht).trans_lt hR') hup huq
  -- By periodicity the bound on the ends of the strip `ℝ × [0, 1]` holds on the whole ends.
  have hends (w : ℂ) (hw : T ≤ |w.re|) : liouvilleRadialCoordinate Z W (u w) ≤ R' := by
    obtain ⟨w', hre, him, hw'⟩ := hper.exists_re_eq_and_im_mem_Ico_and_apply_eq w
    rw [← hw']
    exact (hT w' (hre ▸ hw) him.1 him.2.le).le
  have hgt (x : M) (hx : R' < liouvilleRadialCoordinate Z W x) :
      R < liouvilleRadialCoordinate Z W x := hR'.trans hx
  exact liouvilleRadialCoordinate_le_of_le_cylinder_ends h hZ (hR.trans hR'.le)
    (fun w x hx ↦ hK w x (hgt x hx)) (fun w x hx ↦ hJ w x (hgt x hx))
    (fun w x hx ↦ htame w x (hgt x hx)) hper hf (fun w hw ↦ hu w (hgt _ hw))
    (fun w hw ↦ hF w (hgt _ hw)) (fun w hw ↦ ha w (hgt _ hw)) (fun w hw ↦ has w (hgt _ hw))
    hends z

end IsLiouvilleCompletion

end TauCeti
