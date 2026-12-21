/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Distribution
public import TauCeti.Topology.VectorBundle.Complex.LinearPart
import TauCeti.Topology.VectorBundle.Complex.Conjugation

/-!
# The first Chern number of a symplectic distribution on tori

Let `D` be a smooth distribution of rank `k` on a σ-compact Hausdorff manifold `M` modelled on a
finite-dimensional space, and let the two-form `σ` be nondegenerate on every fibre `D x`, so that
`(D, σ|D)` is a smooth symplectic vector bundle. It carries continuous complex structures `J`
compatible with `σ|D` (`TauCeti.SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff`),
and with one of them `D` is a complex vector bundle `J.Fiber`. Its first Chern number on a map
`u` of the torus, read as a map of the square agreeing on opposite edges, is the torus clutching
number of `J.Fiber` along `u` (`TauCeti.torusClutchingNumber`).

This number does not depend on `J`: any two continuous complex structures on `D` tamed by `σ|D`
give the same torus clutching number, whatever their complex model fibres
(`TauCeti.Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_eq_of_tames`). So the
**first Chern number of `(D, σ|D)` on tori** (`TauCeti.SmoothTwoForm.restrictTorusChernNumber`),
defined with a chosen compatible structure, is the torus clutching number for every tame
structure on `D` (`TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber`). It
does not depend on the complex model fibre
(`TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_model`), and it is invariant under
homotopies through maps of the torus
(`TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_homotopy`).

**Reversing the form.** A continuous complex structure `J` on `D` with `σ(J v, v) > 0` for every
nonzero `v`, the tameness convention in which a compatible `J` makes `σ(J ·, ·)` a metric, is tamed
by `-σ|D`: it is the opposite `-I` of a structure `I` tamed by `σ|D`. Its complex vector bundle is
the conjugate of that of `I`, so its torus clutching number is minus the first Chern number of
`(D, σ|D)` (`TauCeti.SmoothTwoForm.torusClutchingNumber_eq_neg_restrictTorusChernNumber`), and the
first Chern number of `(D, -σ|D)` is minus that of `(D, σ|D)`
(`TauCeti.SmoothTwoForm.restrictTorusChernNumber_neg`).

**Symplectic identifications.** Let `f : N → M` be a `C¹` map whose differential identifies every
tangent space `T_y N` with the fibre `D (f y)`, carrying a two-form `σ'` on `N` to `σ`. Then the
first Chern number of `(D, σ|D)` on `f ∘ u` is the torus clutching number of `(TN, K)` on `u` for
every continuous complex structure `K` on `TN` tamed by `σ'`
(`TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber_comp`). For a structure
`J` on `D` compatible with `σ`, the complex-linear part `v ↦ (df v - J (df (K v))) / 2` of the
differential is an isomorphism of complex vector bundles from `(TN, K)` to the pullback of
`(D, J)`. It is injective because `df v = J (df (K v))` would give
`σ'(v, K v) = σ(J (df (K v)), df (K v)) ≤ 0`.

**Symplectic projections.** In the other direction, let `g : M → N` be a `C¹` map whose
differential identifies every fibre `D x` with the tangent space `T_(g x) N`, carrying `σ` on `D` to
a two-form `σ'` on `N`. Then the first Chern number of `(D, σ|D)` on `u` is the torus clutching
number of `(TN, K)` on `g ∘ u` for every continuous complex structure `K` on `TN` tamed by `σ'`
(`TauCeti.SmoothTwoForm.torusClutchingNumber_comp_eq_restrictTorusChernNumber`), through the
complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential on `D`.

**Symplectic maps of distributions.** Likewise, if the differential of `g` maps every fibre `D x`
into the fibre `D' (g x)` of a second smooth distribution of the same rank, carrying `σ'` on `D'`
to `σ` on `D`, then the first Chern number of `(D', σ'|D')` on `g ∘ u` is that of `(D, σ|D)` on `u`
(`TauCeti.SmoothTwoForm.restrictTorusChernNumber_comp`).

The main example is the vertical tangent bundle `V = ker dp` of the mapping torus of a
symplectomorphism, with the fiber form, on which `σ` is degenerate in the direction of the
suspension vector field but nondegenerate on `V`. Its first Chern number on tori is
`TauCeti.SmoothMappingTorus.verticalTorusChernNumber`. The fibre inclusions `x ↦ [t, x]` are
symplectic identifications, so on a torus in a fibre it is the first Chern number of `M`
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_mk`). For the mapping torus of the
identity, the projection `[t, x] ↦ x` is a symplectic projection, so on every torus the vertical
Chern number is the first Chern number of `M` on its projection
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_refl`). The time reversal
`[t, x] ↦ [1 - t, x]` from the mapping torus of `φ` to that of `φ⁻¹` maps one vertical bundle onto
the other symplectically, so it preserves vertical Chern numbers
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_symmMap`).

## Main definitions

* `TauCeti.SmoothTwoForm.restrictTorusChernNumber`: the first Chern number of a symplectic
  distribution on a map of the torus.

## Main results

* `TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber`: it is the torus
  clutching number of every complex structure on the distribution tamed by `σ`.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_model`: it does not depend on the complex
  model fibre.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_homotopy`: it is invariant under
  homotopies through maps of the torus.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_comp_squareSwap`: it changes sign when the two
  coordinates of the torus are exchanged.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_comp_squareReflect`: it changes sign when the
  first coordinate of the torus is reflected.
* `TauCeti.SmoothTwoForm.torusClutchingNumber_eq_neg_restrictTorusChernNumber`: for a complex
  structure `J` on the distribution with `σ(J v, v) > 0`, the torus clutching number is minus the
  first Chern number.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_neg`: the first Chern number of `-σ` is minus
  that of `σ`.
* `TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber_comp`: along a map
  whose differential identifies a tangent bundle with the distribution, carrying a two-form to `σ`,
  it is the torus clutching number of every tame complex structure on that tangent bundle.
* `TauCeti.SmoothTwoForm.torusClutchingNumber_comp_eq_restrictTorusChernNumber`: along a map
  whose differential identifies the distribution with a tangent bundle, carrying `σ` to a two-form
  there, it is the torus clutching number of every tame complex structure on that tangent bundle.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_comp`: along a map whose differential carries
  the distribution symplectically into a second symplectic distribution of the same rank, it is
  the first Chern number of the second distribution on the image of the torus.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (complex structures tamed by the form of a symplectic vector
  bundle, and the Chern classes of a symplectic vector bundle).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

/-! ### Torus clutching numbers along the complex-linear part of a bundle map -/

section LinearPart

variable {B C F F' : Type*} [TopologicalSpace B] [TopologicalSpace C]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)] [∀ b, T2Space (V b)]
  [∀ b, FiniteDimensional ℝ (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V]
  {W : C → Type*} [∀ c, AddCommGroup (W c)] [∀ c, Module ℝ (W c)] [∀ c, TopologicalSpace (W c)]
  [∀ c, IsTopologicalAddGroup (W c)] [∀ c, ContinuousSMul ℝ (W c)] [∀ c, T2Space (W c)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]

/-- **Torus clutching numbers along the complex-linear part of a bundle map.** Let
`L b : V b → W (g b)` be real linear maps covering a continuous map `g`, continuous on total spaces,
whose complex-linear parts `v ↦ (L v - K (L (J v))) / 2` from `J` to `K` are bijective. These
complex-linear parts are then an isomorphism of complex vector bundles from `J.Fiber` to the
pullback of `K.Fiber`, so on every map `u` of the torus the torus clutching number of `K.Fiber` on
`g ∘ u` is that of `J.Fiber` on `u`. -/
private theorem torusClutchingNumber_comp_of_bijective_complexLinearPart
    (J : Bundle.ContinuousComplexStructure F V) (K : Bundle.ContinuousComplexStructure F' W)
    (g : C(B, C)) (L : ∀ b, V b →ₗ[ℝ] W (g b))
    (hL : Continuous fun q : TotalSpace F V ↦ TotalSpace.mk' F' (g q.proj) (L q.proj q.snd))
    (hbij : ∀ b, Function.Bijective
      (complexLinearPart (J b : V b →ₗ[ℝ] V b) (K (g b) : W (g b) →ₗ[ℝ] W (g b)) (L b)))
    (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ F' = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, B)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G' K.Fiber (g.comp u) = torusClutchingNumber G J.Fiber u := by
  let e (b : B) : V b ≃L[ℝ] W (g b) :=
    (LinearEquiv.ofBijective _ (hbij b)).toContinuousLinearEquiv
  have he (b : B) (v : V b) : e b (J b v) = K (g b) (e b v) :=
    (isComplexLinear_complexLinearPart (LinearMap.ext fun w ↦ by simp)
      (LinearMap.ext fun w ↦ by simp) _).apply v
  exact torusClutchingNumber_map_of_continuousLinearEquiv g (J.fiberEquivOfIntertwines K e he)
    (J.continuous_fiberEquivOfIntertwines G K e he G'
      (J.continuous_complexLinearPart_totalSpace K L hL)) u hR hT

end LinearPart

/-! ### The differential along a symplectic identification -/

section Comparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M} (hrange : ∀ y, (mfderiv I' I f y).range = D (f y))

/-- The differential of `f` at `y`, as a linear map into the fibre `D (f y)`. -/
private def diffInto (y : N) : TangentSpace I' y →ₗ[ℝ] D (f y) :=
  (mfderiv I' I f y : TangentSpace I' y →ₗ[ℝ] TangentSpace I (f y)).codRestrict (D (f y))
    fun v ↦ hrange y ▸ LinearMap.mem_range_self _ v

private theorem coe_diffInto (y : N) (v : TangentSpace I' y) :
    (diffInto hrange y v : TangentSpace I (f y)) = mfderiv I' I f y v :=
  (rfl)

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- The differential of `f`, into the fibres of `D`, is continuous on total spaces. -/
private theorem continuous_diffInto (hf : ContMDiff I' I 1 f) :
    Continuous fun q : TangentBundle I' N ↦
      (TotalSpace.mk' (Fin k → ℝ) (f q.proj) (diffInto hrange q.proj q.snd) :
        TotalSpace (Fin k → ℝ) fun x ↦ D x) :=
  (isEmbedding_totalSpace_subbundle E (Fin k → ℝ) D).continuous_iff.2
    (hf.continuous_tangentMap le_rfl)

variable [FiberBundle (Fin k → ℝ) (fun x ↦ D x)] [VectorBundle ℝ (Fin k → ℝ) (fun x ↦ D x)]
  (J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x))
  (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))
  {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' N}
  (hσf : ∀ y v w, σ.eval₂ (f y) (mfderiv I' I f y v) (mfderiv I' I f y w) = σ'.eval₂ y v w)
  (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))
  (hJ : ∀ x (v : D x), v ≠ 0 → 0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

include hσf hK hJ in
/-- The complex-linear part `v ↦ (df v - J (df (K v))) / 2` of the differential of `f`, from `K`
on `TN` to `J` on `D`, is bijective: `df` pulls `σ` on `D` back to `σ'`, tamed by `K`, while `J`
is tamed by `σ`, and `df` maps `T_y N` onto `D (f y)`. -/
private theorem bijective_complexLinearPart_diffInto (y : N) :
    Function.Bijective (complexLinearPart (K y : TangentSpace I' y →ₗ[ℝ] TangentSpace I' y)
      (J (f y) : D (f y) →ₗ[ℝ] D (f y)) (diffInto hrange y)) := by
  have : FiniteDimensional ℝ (TangentSpace I' y) := inferInstanceAs (FiniteDimensional ℝ E')
  have : FiniteDimensional ℝ (TangentSpace I (f y)) := inferInstanceAs (FiniteDimensional ℝ E)
  refine bijective_complexLinearPart_of_tames (β := (σ.bilinFormAt (f y)).restrict (D (f y)))
    (fun v hv ↦ ?_) (fun v ↦ SmoothForm.isAlt_bilinFormAt σ (f y) (v : TangentSpace I (f y)))
    (fun w hw ↦ ?_) fun w ↦ ?_
  · rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, coe_diffInto,
      coe_diffInto, SmoothForm.bilinFormAt_apply, hσf]
    exact hK y v hv
  · simpa using hJ (f y) w hw
  · obtain ⟨v, hv⟩ : (w : TangentSpace I (f y)) ∈ (mfderiv I' I f y).range := by
      rw [hrange y]
      exact w.property
    exact ⟨v, Subtype.ext hv⟩

end Comparison

/-! ### The differential along a symplectic projection of the distribution -/

section DistributionComparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {g : M → N}

variable (I') in
/-- The differential of `g` at `x`, restricted to the fibre `D x`. -/
private def diffFrom (x : M) : D x →ₗ[ℝ] TangentSpace I' (g x) :=
  (mfderiv I I' g x : TangentSpace I x →ₗ[ℝ] TangentSpace I' (g x)).comp (D x).subtype

private theorem diffFrom_apply (x : M) (v : D x) :
    diffFrom I' (g := g) x v = mfderiv I I' g x v :=
  (rfl)

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- The differential of `g` on `D` is continuous on total spaces. -/
private theorem continuous_diffFrom (hg : ContMDiff I I' 1 g) :
    Continuous fun q : TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦
      (TotalSpace.mk' E' (g q.proj) (diffFrom I' q.proj q.snd) : TangentBundle I' N) :=
  (hg.continuous_tangentMap le_rfl).comp
    (isEmbedding_totalSpace_subbundle E (Fin k → ℝ) D).continuous

variable [FiberBundle (Fin k → ℝ) (fun x ↦ D x)] [VectorBundle ℝ (Fin k → ℝ) (fun x ↦ D x)]
  (J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x))
  (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))
  {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' N}
  (hσg : ∀ x, ∀ v ∈ D x, ∀ w ∈ D x,
    σ'.eval₂ (g x) (mfderiv I I' g x v) (mfderiv I I' g x w) = σ.eval₂ x v w)
  (hJ : ∀ x (v : D x), v ≠ 0 → 0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x))
  (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hsurj : ∀ x (w : TangentSpace I' (g x)), ∃ v ∈ D x, mfderiv I I' g x v = w)

include hσg hJ hK hsurj in
/-- The complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential of `g` on `D`, from
`J` on `D` to `K` on `TN`, is bijective: `dg` pulls `σ'` back to `σ` on `D`, tamed by `J`, while
`K` is tamed by `σ'`, and `dg` maps `D x` onto `T_(g x) N`. -/
private theorem bijective_complexLinearPart_diffFrom (x : M) :
    Function.Bijective (complexLinearPart (J x : D x →ₗ[ℝ] D x)
      (K (g x) : TangentSpace I' (g x) →ₗ[ℝ] TangentSpace I' (g x)) (diffFrom I' x)) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I' (g x)) := inferInstanceAs (FiniteDimensional ℝ E')
  refine bijective_complexLinearPart_of_tames (β := σ'.bilinFormAt (g x)) (fun v hv ↦ ?_)
    (SmoothForm.isAlt_bilinFormAt σ' (g x)) (fun w hw ↦ ?_) fun w ↦ ?_
  · rw [diffFrom_apply, diffFrom_apply, ContinuousLinearMap.coe_coe, SmoothForm.bilinFormAt_apply,
      hσg x _ v.property _ (J x v).property]
    exact hJ x v hv
  · simpa using hK (g x) w hw
  · obtain ⟨v, hv, hvw⟩ := hsurj x w
    exact ⟨⟨v, hv⟩, hvw⟩

end DistributionComparison

/-! ### The differential along a symplectic map of distributions -/

section DistributionMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {D' : Π y : N, Submodule ℝ (TangentSpace I' y)} {g : M → N}
  (hmaps : ∀ x, ∀ v ∈ D x, mfderiv I I' g x v ∈ D' (g x))

/-- The differential of `g` at `x`, as a linear map from the fibre `D x` to the fibre
`D' (g x)`. -/
private def diffBetween (x : M) : D x →ₗ[ℝ] D' (g x) :=
  ((mfderiv I I' g x : TangentSpace I x →ₗ[ℝ] TangentSpace I' (g x)).comp
    (D x).subtype).codRestrict (D' (g x)) fun v ↦ hmaps x v v.property

private theorem coe_diffBetween (x : M) (v : D x) :
    (diffBetween hmaps x v : TangentSpace I' (g x)) = mfderiv I I' g x v :=
  (rfl)

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' N}
  (hσg : ∀ x, ∀ v ∈ D x, ∀ w ∈ D x,
    σ'.eval₂ (g x) (mfderiv I I' g x v) (mfderiv I I' g x w) = σ.eval₂ x v w)

include hσg in
/-- The differential of `g` is injective on `D x` when `σ` is nondegenerate on `D x`, since `dg`
pulls `σ'` back to `σ` on `D x`. -/
private theorem injective_diffBetween {x : M}
    (h : ((σ.bilinFormAt x).restrict (D x)).Nondegenerate) :
    Function.Injective (diffBetween hmaps x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ h.1 v fun w ↦ ?_
  have hvw := hσg x _ v.property _ w.property
  rw [← coe_diffBetween hmaps x v, hv, ZeroMemClass.coe_zero, ← SmoothForm.bilinFormAt_apply,
    map_zero, LinearMap.zero_apply] at hvw
  simpa [SmoothForm.bilinFormAt_apply] using hvw.symm

/-- The differential of `g`, from the fibres of `D` to those of `D'`, is continuous on total
spaces. -/
private theorem continuous_diffBetween (hg : ContMDiff I I' 1 g) :
    Continuous fun q : TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦
      (TotalSpace.mk' (Fin k → ℝ) (g q.proj) (diffBetween hmaps q.proj q.snd) :
        TotalSpace (Fin k → ℝ) fun y ↦ D' y) :=
  (isEmbedding_totalSpace_subbundle E' (Fin k → ℝ) D').continuous_iff.2
    ((hg.continuous_tangentMap le_rfl).comp
      (isEmbedding_totalSpace_subbundle E (Fin k → ℝ) D).continuous)

variable [FiberBundle (Fin k → ℝ) (fun x ↦ D x)] [VectorBundle ℝ (Fin k → ℝ) (fun x ↦ D x)]
  [FiberBundle (Fin k → ℝ) (fun y ↦ D' y)] [VectorBundle ℝ (Fin k → ℝ) (fun y ↦ D' y)]
  (J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x))
  (K : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun y ↦ D' y))
  (hJ : ∀ x (v : D x), v ≠ 0 → 0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x))
  (hK : ∀ y (v : D' y), v ≠ 0 →
    0 < σ'.eval₂ y (v : TangentSpace I' y) (K y v : TangentSpace I' y))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

include hσg hJ hK in
/-- The complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential of `g` from `D` to
`D'`, from `J` on `D` to `K` on `D'`, is bijective: `dg` pulls `σ'` on `D'` back to `σ` on `D`,
tamed by `J`, while `K` is tamed by `σ'`, and `dg` maps `D x` onto `D' (g x)`. -/
private theorem bijective_complexLinearPart_diffBetween
    (hsurj : ∀ x, Function.Surjective (diffBetween hmaps x)) (x : M) :
    Function.Bijective (complexLinearPart (J x : D x →ₗ[ℝ] D x)
      (K (g x) : D' (g x) →ₗ[ℝ] D' (g x)) (diffBetween hmaps x)) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I' (g x)) := inferInstanceAs (FiniteDimensional ℝ E')
  refine bijective_complexLinearPart_of_tames (β := (σ'.bilinFormAt (g x)).restrict (D' (g x)))
    (fun v hv ↦ ?_) (fun v ↦ SmoothForm.isAlt_bilinFormAt σ' (g x) (v : TangentSpace I' (g x)))
    (fun w hw ↦ ?_) (hsurj x)
  · rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, coe_diffBetween,
      coe_diffBetween, SmoothForm.bilinFormAt_apply]
    convert hJ x v hv using 1
    exact hσg x _ v.property _ (J x v).property
  · simpa using hK (g x) w hw

end DistributionMap

/-! ### The first Chern number on tori -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} (σ : SmoothTwoForm I M)
  (hD : IsContMDiffDistribution I ∞ k D)
  (h : ∀ x, ((σ.bilinFormAt x).restrict (D x)).Nondegenerate)
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G')]

/-- **The first Chern number of a symplectic distribution on a torus.** For a smooth distribution
`D` on whose fibres `σ` is nondegenerate, and a map `u` of the square, the torus clutching number
of `D` along `u`, made a complex vector bundle with model fibre `G` by a continuous complex
structure compatible with `σ|D`. On maps of the torus it is the torus clutching number for every
complex structure tamed by `σ|D` and every model fibre
(`TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber`). -/
def restrictTorusChernNumber (u : C(Fin 2 → unitInterval, M)) : ℤ :=
  letI := hD.fiberBundle
  haveI := hD.vectorBundle
  torusClutchingNumber G
    (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose.Fiber u

/-- **The first Chern number of a symplectic distribution is that of every tame structure.** On a
map `u` of the torus, the first Chern number of `(D, σ|D)` is the torus clutching number of
`J.Fiber` for every continuous complex structure `J` on `D` tamed by `σ` on every fibre, with any
complex model fibre `G'`. -/
theorem torusClutchingNumber_eq_restrictTorusChernNumber (u : C(Fin 2 → unitInterval, M))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    letI := hD.fiberBundle
    haveI := hD.vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x),
      (∀ x, (σ.restrictSymplecticForm x (D x) (h x)).Tames (J.almostComplexStructureAt x)) →
        torusClutchingNumber G' J.Fiber u = σ.restrictTorusChernNumber hD h G u := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  intro J hJ
  have hJ₀ := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose_spec.1
  exact Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_eq_of_tames G G'
    (fun x ↦ σ.restrictSymplecticForm x (D x) (h x)) (fun x ↦ (hJ₀ x).tames) hJ u hR hT

/-- **The first Chern number of a symplectic distribution does not depend on the model fibre.** On
a map of the torus, the first Chern number of `(D, σ|D)` is the same for any two complex model
fibres `G` and `G'`. -/
theorem restrictTorusChernNumber_eq_of_model (u : C(Fin 2 → unitInterval, M))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    σ.restrictTorusChernNumber hD h G' u = σ.restrictTorusChernNumber hD h G u :=
  σ.torusClutchingNumber_eq_restrictTorusChernNumber hD h G G' u hR hT _
    fun x ↦ ((σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose_spec.1 x).tames

/-- **Homotopy invariance.** If `H` is a homotopy through maps of the torus, its ends `H (0, ·)`
and `H (1, ·)` have the same first Chern number of `(D, σ|D)`. -/
theorem restrictTorusChernNumber_eq_of_homotopy (H : C(unitInterval × (Fin 2 → unitInterval), M))
    (hR : ∀ r t, H (r, ![1, t]) = H (r, ![0, t])) (hT : ∀ r s, H (r, ![s, 1]) = H (r, ![s, 0])) :
    σ.restrictTorusChernNumber hD h G (H.curry 0) = σ.restrictTorusChernNumber hD h G (H.curry 1) :=
  letI := hD.fiberBundle
  haveI := hD.vectorBundle
  torusClutchingNumber_eq_of_homotopy H hR hT

/-- **Transposing the torus reverses the first Chern number.** The first Chern number of
`(D, σ|D)` on `(s, t) ↦ u (t, s)` is minus that on `u`. -/
theorem restrictTorusChernNumber_comp_squareSwap (u : C(Fin 2 → unitInterval, M)) :
    σ.restrictTorusChernNumber hD h G (u.comp SingularCube.squareSwap) =
      -σ.restrictTorusChernNumber hD h G u :=
  letI := hD.fiberBundle
  haveI := hD.vectorBundle
  torusClutchingNumber_comp_squareSwap u

/-- **Reflecting the torus reverses the first Chern number.** The first Chern number of
`(D, σ|D)` on `(s, t) ↦ u (1 - s, t)` is minus that on `u`. -/
theorem restrictTorusChernNumber_comp_squareReflect (u : C(Fin 2 → unitInterval, M)) :
    σ.restrictTorusChernNumber hD h G (u.comp SingularCube.squareReflect) =
      -σ.restrictTorusChernNumber hD h G u :=
  letI := hD.fiberBundle
  haveI := hD.vectorBundle
  torusClutchingNumber_comp_squareReflect u

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- A continuous complex structure `J` on `D` is tamed by `-σ|D` at `x` exactly when
`σ(J v, v) > 0` for every nonzero `v ∈ D x`. -/
private theorem tames_neg_restrictSymplecticForm_iff
    (h' : ∀ x, (((-σ).bilinFormAt x).restrict (D x)).Nondegenerate) (x : M) :
    letI := hD.fiberBundle
    haveI := hD.vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x),
      ((-σ).restrictSymplecticForm x (D x) (h' x)).Tames (J.almostComplexStructureAt x) ↔
        ∀ v : D x, v ≠ 0 → 0 < σ.eval₂ x (J x v : TangentSpace I x) (v : TangentSpace I x) := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  refine fun J ↦ forall₂_congr fun v _ ↦ ?_
  rw [restrictSymplecticForm_apply,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, SmoothBundleForm.eval₂_neg,
    SmoothBundleForm.eval₂_swap, neg_neg]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The opposite `-J` of a continuous complex structure `J` on `D` is tamed by `σ|D` at `x` exactly
when `σ(J v, v) > 0` for every nonzero `v ∈ D x`. -/
private theorem tames_neg_almostComplexStructureAt_iff (x : M) :
    letI := hD.fiberBundle
    haveI := hD.vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x),
      (σ.restrictSymplecticForm x (D x) (h x)).Tames ((-J).almostComplexStructureAt x) ↔
        ∀ v : D x, v ≠ 0 → 0 < σ.eval₂ x (J x v : TangentSpace I x) (v : TangentSpace I x) := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  refine fun J ↦ forall₂_congr fun v _ ↦ ?_
  rw [restrictSymplecticForm_apply,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply,
    Bundle.ContinuousComplexStructure.neg_apply, Submodule.coe_neg,
    SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap, neg_neg]

/-- **The first Chern number for a complex structure with `σ(J v, v) > 0`.** On a map `u` of the
torus, the torus clutching number of `J.Fiber` is minus the first Chern number of
`(D, σ|D)` for every continuous complex structure `J` on `D` with `σ(J v, v) > 0` for every nonzero
`v`, with any complex model fibre `G'`. Such a `J` is tamed by `-σ|D`, and `-J` by `σ|D`. -/
theorem torusClutchingNumber_eq_neg_restrictTorusChernNumber (u : C(Fin 2 → unitInterval, M))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    letI := hD.fiberBundle
    haveI := hD.vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x),
      (∀ x (v : D x), v ≠ 0 →
        0 < σ.eval₂ x (J x v : TangentSpace I x) (v : TangentSpace I x)) →
        torusClutchingNumber G' J.Fiber u = -σ.restrictTorusChernNumber hD h G u := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  intro J hJ
  -- `-J` is tamed by `σ|D`, and the complex vector bundle of `J = -(-J)` is conjugate to that of
  -- `-J`.
  have hJ' := σ.torusClutchingNumber_eq_restrictTorusChernNumber hD h G G' u hR hT (-J)
    fun x ↦ (σ.tames_neg_almostComplexStructureAt_iff hD h x J).2 (hJ x)
  have hneg := (-J).torusClutchingNumber_fiber_neg G' G' u hR hT
  rw [neg_neg] at hneg
  rw [hneg, hJ']

/-- **The first Chern number of the reversed form.** On a map `u` of the torus, the first Chern
number of the symplectic distribution `(D, -σ|D)` is minus that of `(D, σ|D)`. -/
theorem restrictTorusChernNumber_neg
    (h' : ∀ x, (((-σ).bilinFormAt x).restrict (D x)).Nondegenerate) (u : C(Fin 2 → unitInterval, M))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    (-σ).restrictTorusChernNumber hD h' G u = -σ.restrictTorusChernNumber hD h G u := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  obtain ⟨J, hJ, -⟩ := (-σ).exists_compatible_restrictSymplecticForm_contMDiff hD h'
  -- A structure tamed by `-σ|D` has `σ(J v, v) > 0`.
  rw [← (-σ).torusClutchingNumber_eq_restrictTorusChernNumber hD h' G G u hR hT J
    fun x ↦ (hJ x).tames]
  exact σ.torusClutchingNumber_eq_neg_restrictTorusChernNumber hD h G G u hR hT J fun x ↦
    (σ.tames_neg_restrictSymplecticForm_iff hD h' x J).1 (hJ x).tames

/-- The chosen complex structure on `D` compatible with `σ|D` is tamed by `σ` on every fibre. -/
private theorem tames_choose_restrict (x : M) (v : D x) (hv : v ≠ 0) :
    letI := hD.fiberBundle
    haveI := hD.vectorBundle
    0 < σ.eval₂ x (v : TangentSpace I x)
      ((σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose x v :
        TangentSpace I x) := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  simpa using
    ((σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose_spec.1 x).tames v hv

/-! ### Comparison along a map identifying a tangent bundle with the distribution -/

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- **The first Chern number of a symplectic distribution along a symplectic identification.** Let
`f : N → M` be a `C¹` map whose differential at every point `y` has range the fibre `D (f y)` and
carries a two-form `σ'` on `N` to `σ`, and let `K` be a continuous complex structure on `TN` tamed
by `σ'`. Then on every map `u` of the torus into `N`, the torus clutching number of `(TN, K)` is
the first Chern number of `(D, σ|D)` on `f ∘ u`. -/
theorem torusClutchingNumber_eq_restrictTorusChernNumber_comp {f : N → M}
    (hf : ContMDiff I' I 1 f) (hrange : ∀ y, (mfderiv I' I f y).range = D (f y))
    {σ' : SmoothTwoForm I' N}
    (hσf : ∀ y v w, σ.eval₂ (f y) (mfderiv I' I f y v) (mfderiv I' I f y w) = σ'.eval₂ y v w)
    (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))
    (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))
    (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, N)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G' K.Fiber u =
      σ.restrictTorusChernNumber hD h G ((⟨f, hf.continuous⟩ : C(N, M)).comp u) := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  have hJ := σ.tames_choose_restrict hD h
  set J := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose
  have (y : N) : FiniteDimensional ℝ (TangentSpace I' y) := inferInstanceAs (FiniteDimensional ℝ E')
  -- The complex-linear part `v ↦ (df v - J (df (K v))) / 2` of the differential is an isomorphism
  -- of complex vector bundles from `(TN, K)` to the pullback of `(D, J)`.
  exact (torusClutchingNumber_comp_of_bijective_complexLinearPart K J ⟨f, hf.continuous⟩
    (diffInto hrange) (continuous_diffInto hrange hf)
    (bijective_complexLinearPart_diffInto hrange J K hσf hK hJ) G' G u hR hT).symm

/-- **The first Chern number of a symplectic distribution along a symplectic projection.** Let
`g : M → N` be a `C¹` map whose differential maps every fibre `D x` onto the tangent space
`T_(g x) N` and carries a two-form `σ'` on `N` to `σ` on `D`, and let `K` be a continuous complex
structure on `TN` tamed by `σ'`. Then on every map `u` of the torus into `M`, the first Chern
number of `(D, σ|D)` is the torus clutching number of `(TN, K)` on `g ∘ u`. -/
theorem torusClutchingNumber_comp_eq_restrictTorusChernNumber {g : M → N}
    (hg : ContMDiff I I' 1 g)
    (hsurj : ∀ x (w : TangentSpace I' (g x)), ∃ v ∈ D x, mfderiv I I' g x v = w)
    {σ' : SmoothTwoForm I' N}
    (hσg : ∀ x, ∀ v ∈ D x, ∀ w ∈ D x,
      σ'.eval₂ (g x) (mfderiv I I' g x v) (mfderiv I I' g x w) = σ.eval₂ x v w)
    (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))
    (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))
    (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, M)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G' K.Fiber ((⟨g, hg.continuous⟩ : C(M, N)).comp u) =
      σ.restrictTorusChernNumber hD h G u := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  have hJ := σ.tames_choose_restrict hD h
  set J := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose
  have (x : M) : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  -- The complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential on `D` is an
  -- isomorphism of complex vector bundles from `(D, J)` to the pullback of `(TN, K)`.
  exact torusClutchingNumber_comp_of_bijective_complexLinearPart J K ⟨g, hg.continuous⟩
    (diffFrom I') (continuous_diffFrom hg)
    (bijective_complexLinearPart_diffFrom J K hσg hJ hK hsurj) G G' u hR hT

/-- **The first Chern number along a symplectic map of distributions.** Let `g : M → N` be a `C¹`
map whose differential maps every fibre `D x` into the fibre `D' (g x)` of a smooth distribution
`D'` of the same rank on `N`, carrying `σ'` on `D'` to `σ` on `D`. Then on every map `u` of the
torus into `M`, the first Chern number of `(D', σ'|D')` on `g ∘ u` is that of `(D, σ|D)` on `u`. -/
theorem restrictTorusChernNumber_comp [T2Space N] [SigmaCompactSpace N] {g : M → N}
    (hg : ContMDiff I I' 1 g)
    {D' : Π y : N, Submodule ℝ (TangentSpace I' y)} (hD' : IsContMDiffDistribution I' ∞ k D')
    {σ' : SmoothTwoForm I' N} (h' : ∀ y, ((σ'.bilinFormAt y).restrict (D' y)).Nondegenerate)
    (hmaps : ∀ x, ∀ v ∈ D x, mfderiv I I' g x v ∈ D' (g x))
    (hσg : ∀ x, ∀ v ∈ D x, ∀ w ∈ D x,
      σ'.eval₂ (g x) (mfderiv I I' g x v) (mfderiv I I' g x w) = σ.eval₂ x v w)
    (u : C(Fin 2 → unitInterval, M)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    σ'.restrictTorusChernNumber hD' h' G ((⟨g, hg.continuous⟩ : C(M, N)).comp u) =
      σ.restrictTorusChernNumber hD h G u := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  let := hD'.fiberBundle
  have := hD'.vectorBundle
  have hJ := σ.tames_choose_restrict hD h
  have hK := σ'.tames_choose_restrict hD' h'
  set J := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose
  set K := (σ'.exists_compatible_restrictSymplecticForm_contMDiff hD' h').choose
  have (x : M) : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have (y : N) : FiniteDimensional ℝ (TangentSpace I' y) := inferInstanceAs (FiniteDimensional ℝ E')
  -- `dg` is injective on `D x`, since it pulls `σ'` back to the nondegenerate `σ|D`, so it maps
  -- `D x` onto `D' (g x)`, which has the same rank.
  have hsurj (x : M) : Function.Surjective (diffBetween hmaps x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hD.finrank_eq x).trans (hD'.finrank_eq (g x)).symm)).1
      (injective_diffBetween hmaps hσg (h x))
  -- The complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential from `D` to `D'`
  -- is an isomorphism of complex vector bundles from `(D, J)` to the pullback of `(D', K)`.
  exact torusClutchingNumber_comp_of_bijective_complexLinearPart J K ⟨g, hg.continuous⟩
    (diffBetween hmaps) (continuous_diffBetween hmaps hg)
    (bijective_complexLinearPart_diffBetween hmaps hσg J K hJ hK hsurj) G G u hR hT

end TauCeti.SmoothTwoForm
