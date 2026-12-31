/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Distribution.TestFunction.Banach
public import TauCeti.Analysis.Sobolev.ContinuousW1p.Superposition
public import TauCeti.Geometry.Symplectic.AlmostComplex.CompleteLift
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.ContinuousW1p
import TauCeti.Analysis.Sobolev.WeakDeriv.DifferentiableAt
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The Cauchy–Riemann section on continuous `W^{1,p}` maps

Let `Ω` be an open subset with compact closure of a finite-dimensional real normed space `E`, with
an endomorphism `j` of `E`, and let `J : F → End F` be a field of endomorphisms of a Banach space
`F`. The **Cauchy–Riemann section** sends a map `u` in `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`
(`TauCeti.ContinuousW1p`) to

`Du ∘ j - J(u) ∘ Du ∈ Lᵖ(Ω, Hom(E, F))`

(`TauCeti.ContinuousW1p.cauchyRiemannSection`). For almost complex structures `j` and `J` its zeros
are the weak solutions of the equation of `J`-holomorphic curves, and where `u` is differentiable it
is the operator `TauCeti.cauchyRiemannOperator`. On an open subset of `ℂ`, with `j` the
multiplication by `i`, the weak equation is `∂ₛu + J(u) ∂ₜu = 0`
(`TauCeti.ContinuousW1p.cauchyRiemannSection_lsmul_I_eq_zero_iff`), and for `p > 2` and a
finite-dimensional target its solutions are as regular in the interior as `J`
(`TauCeti.ContinuousW1p.contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero`).

**Regularity in the map and the structure together.** The section is studied over a parameter space
of structures: let `J (a, y)` be `C^n` in the parameter `a` of a normed space and the point `y` of
`F` together. Then the section `(a, u) ↦ Du ∘ j - J (a, u) ∘ Du` is `C^n`
(`TauCeti.ContinuousW1p.contDiffAt_cauchyRiemannSection`). The composition `J a ∘ u` enters only
through its values in `C⁰`, so no derivative of `J` is lost at this Sobolev order: this is the
case of `W^{1,p}` maps and an `Lᵖ` target. The derivative at `(a, u)` in the direction `(b, ξ)` is

`Dξ ∘ j - J(a, u) ∘ Dξ - (dJ(a, u) (b, ξ)) ∘ Du`

(`TauCeti.ContinuousW1p.coeFn_fderiv_cauchyRiemannSection`), the linearized operator
`TauCeti.cauchyRiemannLinearization` in the direction of `ξ` plus the variation of the structure.
For a single structure `J` the derivative in the direction `ξ` is
`Dξ ∘ j - J(u) ∘ Dξ - (dJ(u) ξ) ∘ Du`
(`TauCeti.ContinuousW1p.coeFn_fderiv_cauchyRiemannSection_right`), and it is
`TauCeti.cauchyRiemannLinearization` where `u` and `ξ` are differentiable.
The Banach space of `C^ℓ` variations `Y` of a structure `J₀` with support in a fixed compact set is
such a parameter space, with `J (Y, y) = J₀ y + Y y`
(`TauCeti.ContinuousW1p.contDiffAt_cauchyRiemannSection_add`), and there the variation of the
structure in the direction `Y` contributes `-Y(u) ∘ Du`
(`TauCeti.ContinuousW1p.coeFn_fderiv_cauchyRiemannSection_add_mk_zero`). This is the regularity
which the implicit function theorem and the Sard–Smale theorem ask of the universal section whose
zeros are the pairs of a structure and a holomorphic curve.

**Changes of coordinates in the target.** If the derivative of a `C¹` map `φ` intertwines `J` and
`J'`, then the section of `J'` at `φ ∘ u` is `dφ(u)` composed with the section of `J` at `u`
(`TauCeti.ContinuousW1p.coeFn_cauchyRiemannSection_superposition`). So the section in one chart of
the target is the section in another one, followed by an invertible linear map at every point, and
the two have the same zeros.

## Main definitions

* `TauCeti.ContinuousW1p.cauchyRiemannSection`: the section `u ↦ Du ∘ j - J(u) ∘ Du`.

## Main results

* `TauCeti.ContinuousW1p.coeFn_cauchyRiemannSection`: its pointwise formula.
* `TauCeti.ContinuousW1p.cauchyRiemannSection_eq_zero_iff`: its zeros are the weak solutions.
* `TauCeti.ContinuousW1p.cauchyRiemannSection_lsmul_I_eq_zero_iff`: on a plane domain, the zeros `u`
  of the section are the weak solutions of `∂ₛu + J(u) ∂ₜu = 0`, if `J ∘ u` is continuous on the
  closure of the domain and `J(u x)² = -1` for all `x`.
* `TauCeti.ContinuousW1p.contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero`: for `p > 2` and
  a finite-dimensional target, they are of class `C^n` in the interior if `J` is.
* `TauCeti.ContinuousW1p.cauchyRiemannSection_ae_eq_cauchyRiemannOperator_of_differentiableAt`:
  it is the classical operator where the map is differentiable.
* `TauCeti.ContinuousW1p.coeFn_cauchyRiemannSection_superposition`: changes of target coordinates.
* `TauCeti.ContinuousW1p.contDiffAt_cauchyRiemannSection`: joint regularity in the map and the
  structure.
* `TauCeti.ContinuousW1p.coeFn_fderiv_cauchyRiemannSection`: the derivative.
* `TauCeti.ContinuousW1p.coeFn_fderiv_cauchyRiemannSection_right`: the linearized operator of a
  single structure.
* `fderiv_cauchyRiemannSection_right_ae_eq_cauchyRiemannLinearization_of_differentiableAt`:
  it is the classical linearization where the map and the direction are differentiable.
* `TauCeti.ContinuousW1p.cauchyRiemannSection_completeLift_prodMkL_eq_zero_iff`: the zeros `(u, ξ)`
  of the section of the complete lift of `J` are the pairs of a zero `u` of the section of `J` and
  an element `ξ` of the kernel of its derivative at `u`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (the linearized operator), Section 3.2 (the universal section over the almost complex structures
  of finite regularity) and Appendix B.4 (elliptic regularity).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open ContinuousMap (closureToLp extendZero_of_mem)
open scoped ContDiff ENNReal

namespace TauCeti.ContinuousW1p

open WeakDerivStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [CompactSpace (closure (Ω : Set E))] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The section `Du ∘ j - A ∘ Du`, for a continuous field `A` of endomorphisms along `Ω`, as a
function of the pair of `A` and `u`. The Cauchy–Riemann section is its composition with
`u ↦ (J ∘ u, u)`. -/
private def bilinearSection (j : E →L[ℝ] E)
    (q : C(closure (Ω : Set E), F →L[ℝ] F) × ContinuousW1p μ Ω p F) :
    Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)) :=
  ((ContinuousLinearMap.compL ℝ E E F).flip j).compLpL p _ (weakFDerivL _ q.2) -
    (ContinuousLinearMap.compL ℝ E F F).extendZeroHolderL measurableSet_closure.nullMeasurableSet p
      q.1 (weakFDerivL _ q.2)

private theorem coeFn_bilinearSection (j : E →L[ℝ] E)
    (q : C(closure (Ω : Set E), F →L[ℝ] F) × ContinuousW1p μ Ω p F) :
    bilinearSection j q =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (weakFDeriv _ q.2 x).comp j - (q.1.extendZero x).comp (weakFDeriv _ q.2 x) := by
  filter_upwards [Lp.coeFn_sub
      (((ContinuousLinearMap.compL ℝ E E F).flip j).compLpL p (μ.restrict (Ω : Set E))
        (weakFDerivL _ q.2))
      ((ContinuousLinearMap.compL ℝ E F F).extendZeroHolderL
        measurableSet_closure.nullMeasurableSet p q.1 (weakFDerivL _ q.2)),
    ((ContinuousLinearMap.compL ℝ E E F).flip j).coeFn_compLpL (weakFDerivL _ q.2),
    (ContinuousLinearMap.compL ℝ E F F).coeFn_extendZeroHolderL
      measurableSet_closure.nullMeasurableSet p q.1 (weakFDerivL _ q.2)]
    with x h h₁ h₂
  rw [bilinearSection, h, Pi.sub_apply, h₁, h₂]
  simp

/-- The derivative of `bilinearSection` at `(A, u)` in the direction `(B, ξ)` is
`(Dξ ∘ j - A ∘ Dξ) - B ∘ Du`. -/
private theorem hasFDerivAt_bilinearSection (j : E →L[ℝ] E)
    (q : C(closure (Ω : Set E), F →L[ℝ] F) × ContinuousW1p μ Ω p F) :
    ∃ L : C(closure (Ω : Set E), F →L[ℝ] F) × ContinuousW1p μ Ω p F →L[ℝ]
        Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)),
      HasFDerivAt (bilinearSection j) L q ∧ ∀ v,
        L v = bilinearSection j (q.1, v.2) -
          (ContinuousLinearMap.compL ℝ E F F).extendZeroHolderL
            measurableSet_closure.nullMeasurableSet p v.1 (weakFDerivL _ q.2) := by
  -- Differentiate `(A, w) ↦ R w - B A w` and compose with `(A, u) ↦ (A, Du)`.
  let R := ((ContinuousLinearMap.compL ℝ E E F).flip j).compLpL p (μ.restrict (Ω : Set E))
  let B := (ContinuousLinearMap.compL ℝ E F F).extendZeroHolderL (s := closure (Ω : Set E))
    (μ := μ.restrict (Ω : Set E)) measurableSet_closure.nullMeasurableSet p
  let T := (ContinuousLinearMap.id ℝ C(closure (Ω : Set E), F →L[ℝ] F)).prodMap
    (weakFDerivL (closureToLp μ p ℝ (Ω := Ω) (F := F)))
  have hΦ := (R.hasFDerivAt.comp (T q) hasFDerivAt_snd).sub
    (B.isBoundedBilinearMap.hasFDerivAt (T q))
  refine ⟨_, hΦ.comp q T.hasFDerivAt, fun v ↦ ?_⟩
  simp [bilinearSection, R, B, T, sub_sub]

private theorem contDiff_bilinearSection (j : E →L[ℝ] E) {n : ℕ∞ω} :
    ContDiff ℝ n (bilinearSection (μ := μ) (Ω := Ω) (p := p) (F := F) j) := by
  let D := weakFDerivL (closureToLp μ p ℝ (Ω := Ω) (F := F))
  let B := (ContinuousLinearMap.compL ℝ E F F).extendZeroHolderL (s := closure (Ω : Set E))
    (μ := μ.restrict (Ω : Set E)) measurableSet_closure.nullMeasurableSet p
  have hD : ContDiff ℝ n fun q : C(closure (Ω : Set E), F →L[ℝ] F) × ContinuousW1p μ Ω p F ↦
      D q.2 := D.contDiff.comp contDiff_snd
  exact ((((ContinuousLinearMap.compL ℝ E E F).flip j).compLpL p
    (μ.restrict (Ω : Set E))).contDiff.comp hD).sub
    (B.isBoundedBilinearMap.contDiff.comp (contDiff_fst.prodMk hD))

/-- **The Cauchy–Riemann section** `u ↦ Du ∘ j - J(u) ∘ Du` from `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`
to `Lᵖ(Ω, Hom(E, F))`, for an endomorphism `j` of the domain and a field `J` of endomorphisms of the
target. If `x ↦ J (u x)` is not continuous on the closure of `Ω`, it is replaced by `0`. -/
def cauchyRiemannSection (j : E →L[ℝ] E) (J : F → F →L[ℝ] F) (u : ContinuousW1p μ Ω p F) :
    Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)) :=
  bilinearSection j (ContinuousMap.mkD (fun x ↦ J (prev _ u x)) 0, u)

/-- The Cauchy–Riemann section is computed pointwise. -/
theorem coeFn_cauchyRiemannSection (j : E →L[ℝ] E) {J : F → F →L[ℝ] F} {u : ContinuousW1p μ Ω p F}
    (hJ : Continuous fun x ↦ J (prev _ u x)) :
    cauchyRiemannSection j J u =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (weakFDeriv _ u x).comp j - (J ((prev _ u).extendZero x)).comp (weakFDeriv _ u x) := by
  filter_upwards [coeFn_bilinearSection j (ContinuousMap.mkD (fun x ↦ J (prev _ u x)) 0, u),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h hx
  rw [cauchyRiemannSection, h, extendZero_of_mem _ (subset_closure hx),
    extendZero_of_mem _ (subset_closure hx), ContinuousMap.mkD_apply_of_continuous hJ]

/-- If `x ↦ J (u x)` is not continuous on the closure of `Ω`, the Cauchy–Riemann section takes `0`
in place of `J ∘ u`, and is `Du ∘ j`. -/
theorem coeFn_cauchyRiemannSection_of_not_continuous (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {u : ContinuousW1p μ Ω p F} (hJ : ¬ Continuous fun x ↦ J (prev _ u x)) :
    cauchyRiemannSection j J u =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ (weakFDeriv _ u x).comp j := by
  filter_upwards [coeFn_bilinearSection j (ContinuousMap.mkD (fun x ↦ J (prev _ u x)) 0, u)]
    with x h
  rw [cauchyRiemannSection, h, ContinuousMap.mkD_of_not_continuous hJ]
  simp

/-- **The zeros of the Cauchy–Riemann section** are the elements whose weak derivative intertwines
`j` and `J` along the element, almost everywhere. -/
theorem cauchyRiemannSection_eq_zero_iff (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {u : ContinuousW1p μ Ω p F} (hJ : Continuous fun x ↦ J (prev _ u x)) :
    cauchyRiemannSection j J u = 0 ↔ ∀ᵐ x ∂μ.restrict (Ω : Set E),
      (weakFDeriv _ u x).comp j = (J ((prev _ u).extendZero x)).comp (weakFDeriv _ u x) := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    filter_upwards [h, coeFn_cauchyRiemannSection j hJ] with x hx hs
  · rwa [hs, Pi.zero_apply, sub_eq_zero] at hx
  · rw [hs, Pi.zero_apply, sub_eq_zero, hx]

section Plane

variable {Ω : Opens ℂ} [CompactSpace (closure (Ω : Set ℂ))] {J : F → F →L[ℝ] F}

/-- **Zeros of the Cauchy–Riemann section on a plane domain.** If `J` is an almost complex structure
along `u`, that is, `J(u x)² = -1` for every `x`, and `J ∘ u` is continuous, then `u` is a zero of
the section of `J` if and only if it is a weak solution of `∂ₛu + J(u) ∂ₜu = 0`. -/
theorem cauchyRiemannSection_lsmul_I_eq_zero_iff {u : ContinuousW1p volume Ω p F}
    (hJ : Continuous fun x ↦ J (prev _ u x))
    (hJsq : ∀ x, J (prev _ u x) * J (prev _ u x) = -1) :
    cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0 ↔
      IsWeakCauchyRiemannOn p Ω (fun _ ↦ J) 0 (prev _ u).extendZero := by
  rw [cauchyRiemannSection_eq_zero_iff _ hJ]
  have key {z : ℂ} (hz : z ∈ Ω) :=
    (weakFDeriv _ u z : ℂ →ₗ[ℝ] F).forall_apply_I_mul_eq_iff
      (A := (J ((prev _ u).extendZero z) : F →ₗ[ℝ] F)) fun v ↦ by
        rw [extendZero_of_mem _ (subset_closure hz)]
        simpa using DFunLike.congr_fun (hJsq ⟨z, subset_closure hz⟩) v
  rw [isWeakCauchyRiemannOn_extendZero_iff]
  refine eventually_congr <| (ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ ?_
  simpa [ContinuousLinearMap.ext_iff] using key hz

/-- A zero `u` of the Cauchy–Riemann section on a plane domain, for which `J ∘ u` is continuous, is
a weak solution of `∂ₛu + J(u) ∂ₜu = 0`. This direction does not need `J² = -1`. -/
theorem isWeakCauchyRiemannOn_of_cauchyRiemannSection_eq_zero {u : ContinuousW1p volume Ω p F}
    (hJ : Continuous fun x ↦ J (prev _ u x))
    (h : cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0) :
    IsWeakCauchyRiemannOn p Ω (fun _ ↦ J) 0 (prev _ u).extendZero := by
  rw [cauchyRiemannSection_eq_zero_iff _ hJ] at h
  refine isWeakCauchyRiemannOn_extendZero_iff.2 (h.mono fun z hz ↦ ?_)
  -- Evaluate `Du ∘ i = J(u) ∘ Du` at `i`.
  have hI : -weakFDeriv _ u z 1 = J ((prev _ u).extendZero z) (weakFDeriv _ u z Complex.I) := by
    simpa using DFunLike.congr_fun hz Complex.I
  simp [← hI]

/-- **Interior regularity.** Let `2 < p`, let `V` be a finite-dimensional real normed space, and let
`J` be a field of endomorphisms of `V` of class `C^n`, `n ≤ ∞`, on an open set `W ⊆ V`. If `u` is a
zero of the Cauchy–Riemann section of `J` on a plane domain, with values in `W`, and `J` is an
almost complex structure along `u`, that is, `J(u x)² = -1` for every `x`, then `u` is of class
`C^n` on the domain. -/
theorem contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {J : V → V →L[ℝ] V} {W : Set V} (hp : 2 < p)
    (hW : IsOpen W) {n : ℕ∞} (hJ : ContDiffOn ℝ n J W) {u : ContinuousW1p volume Ω p V}
    (hu : u ∈ mapsToSet W) (hJsq : ∀ x, J (prev _ u x) * J (prev _ u x) = -1)
    (h : cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0) :
    ContDiffOn ℝ n (prev _ u).extendZero Ω := by
  have hmaps : MapsTo (prev _ u).extendZero Ω W := fun z hz ↦ by
    rw [extendZero_of_mem _ (subset_closure hz)]
    exact mem_mapsToSet.1 hu _
  exact contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one hp hW hJ hmaps
    (fun z hz v ↦ by
      rw [extendZero_of_mem _ (subset_closure hz)]
      simpa using DFunLike.congr_fun (hJsq ⟨z, subset_closure hz⟩) v)
    (isWeakCauchyRiemannOn_of_cauchyRiemannSection_eq_zero
      (hJ.continuousOn.comp_continuous (prev _ u).continuous (mem_mapsToSet.1 hu)) h)

end Plane

variable [FiniteDimensional ℝ E] in
/-- The Cauchy–Riemann section is the classical Cauchy–Riemann operator at almost every point at
which the element is differentiable. -/
theorem cauchyRiemannSection_ae_eq_cauchyRiemannOperator_of_differentiableAt (j : E →L[ℝ] E)
    {J : F → F →L[ℝ] F} {u : ContinuousW1p μ Ω p F} (hJ : Continuous fun x ↦ J (prev _ u x)) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), DifferentiableAt ℝ (prev _ u).extendZero x →
      cauchyRiemannSection j J u x = cauchyRiemannOperator j J (prev _ u).extendZero x := by
  filter_upwards [coeFn_cauchyRiemannSection j hJ,
    (hasWeakFDerivOn u).ae_eq_fderiv_of_differentiableAt] with x hs hd hx
  ext v
  simp [hs, hd hx]

/-! ### Changes of coordinates in the target -/

variable [FiniteDimensional ℝ E] in
/-- **Naturality of the Cauchy–Riemann section in the target.** If the derivative of `φ` intertwines
`J` and `J'` at the values of `u`, then the section of `J'` at `φ ∘ u` is the section of `J` at `u`
followed by the derivative of `φ`. -/
theorem coeFn_cauchyRiemannSection_superposition (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {J' : G → G →L[ℝ] G} {φ : F → G} {u : ContinuousW1p μ Ω p F}
    (hφ : ∀ x, ContDiffAt ℝ 1 φ (prev _ u x)) (hJ : Continuous fun x ↦ J (prev _ u x))
    (hJ' : Continuous fun x ↦ J' (φ (prev _ u x)))
    (hφJ : ∀ x, (J' (φ (prev _ u x))).comp (fderiv ℝ φ (prev _ u x)) =
      (fderiv ℝ φ (prev _ u x)).comp (J (prev _ u x))) :
    cauchyRiemannSection j J' (superposition φ u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (fderiv ℝ φ ((prev _ u).extendZero x)).comp (cauchyRiemannSection j J u x) := by
  have hJφ : Continuous fun x ↦ J' (prev _ (superposition φ u) x) := by
    simpa only [prev_superposition_apply hφ] using hJ'
  filter_upwards [coeFn_cauchyRiemannSection j hJφ, coeFn_cauchyRiemannSection j hJ,
    coeFn_weakFDeriv_superposition hφ, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ h₃ hx
  rw [extendZero_of_mem _ (subset_closure hx)] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃, prev_superposition_apply hφ, ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hφJ]
  simp only [ContinuousLinearMap.comp_assoc]

variable [FiniteDimensional ℝ E] in
/-- A change of coordinates in the target preserves the zeros of the Cauchy–Riemann section. -/
theorem cauchyRiemannSection_superposition_eq_zero_iff (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {J' : G → G →L[ℝ] G} {φ : F → G} {u : ContinuousW1p μ Ω p F}
    (hφ : ∀ x, ContDiffAt ℝ 1 φ (prev _ u x)) (hJ : Continuous fun x ↦ J (prev _ u x))
    (hJ' : Continuous fun x ↦ J' (φ (prev _ u x)))
    (hφJ : ∀ x, (J' (φ (prev _ u x))).comp (fderiv ℝ φ (prev _ u x)) =
      (fderiv ℝ φ (prev _ u x)).comp (J (prev _ u x)))
    (hinj : ∀ x, Function.Injective (fderiv ℝ φ (prev _ u x))) :
    cauchyRiemannSection j J' (superposition φ u) = 0 ↔ cauchyRiemannSection j J u = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  refine eventually_congr ?_
  filter_upwards [coeFn_cauchyRiemannSection_superposition j hφ hJ hJ' hφJ,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h hx
  rw [h, extendZero_of_mem _ (subset_closure hx), Pi.zero_apply, Pi.zero_apply]
  refine ⟨fun h0 ↦ ContinuousLinearMap.ext fun v ↦ hinj ⟨x, subset_closure hx⟩ ?_, fun h0 ↦ ?_⟩
  · simpa using DFunLike.congr_fun h0 v
  · rw [h0, ContinuousLinearMap.comp_zero]

/-! ### Joint regularity in the map and the structure -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The universal Cauchy–Riemann section is `C^n`.** Let `J (a, y)` be a family of fields of
endomorphisms of `F` with parameter `a` in a normed space. If `J` is `C^n`, `n ≤ ∞`, at the pairs
`(a, u x)`, then `(a, u) ↦ Du ∘ j - J (a, u) ∘ Du` is `C^n` at `(a, u)`. -/
theorem contDiffAt_cauchyRiemannSection (n : ℕ∞) (j : E →L[ℝ] E) {J : P × F → F →L[ℝ] F} {a : P}
    {u : ContinuousW1p μ Ω p F} (hJ : ∀ x, ContDiffAt ℝ (n : ℕ∞ω) J (a, prev _ u x)) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun q : P × ContinuousW1p μ Ω p F ↦
      cauchyRiemannSection j (fun y ↦ J (q.1, y)) q.2) (a, u) :=
  (contDiff_bilinearSection j).contDiffAt.comp (a, u)
    ((contDiffAt_mkD_comp_prodMk n hJ).prodMk contDiffAt_snd)

/-- **The universal Cauchy–Riemann section is `C^n`** on the pairs of a parameter in `V` and an
element with values in `W`, if `V` and `W` are open and the family is `C^n` on `V × W`. -/
theorem contDiffOn_cauchyRiemannSection (n : ℕ∞) (j : E →L[ℝ] E) {J : P × F → F →L[ℝ] F}
    {V : Set P} {W : Set F} (hV : IsOpen V) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ (n : ℕ∞ω) J (V ×ˢ W)) :
    ContDiffOn ℝ (n : ℕ∞ω) (fun q : P × ContinuousW1p μ Ω p F ↦
      cauchyRiemannSection j (fun y ↦ J (q.1, y)) q.2) (V ×ˢ mapsToSet W) :=
  fun _ hq ↦ (contDiffAt_cauchyRiemannSection n j fun x ↦ hJ.contDiffAt
    ((hV.prod hW).mem_nhds ⟨hq.1, mem_mapsToSet.1 hq.2 x⟩)).contDiffWithinAt

/-- **The Cauchy–Riemann section of one structure is `C^n`** at an element, if the structure is
`C^n` at its values. -/
theorem contDiffAt_cauchyRiemannSection_right (n : ℕ∞) (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {u : ContinuousW1p μ Ω p F} (hJ : ∀ x, ContDiffAt ℝ (n : ℕ∞ω) J (prev _ u x)) :
    ContDiffAt ℝ (n : ℕ∞ω) (cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j J) u :=
  (contDiffAt_cauchyRiemannSection (P := ℝ) (a := 0) n j (J := fun y ↦ J y.2)
    fun x ↦ (hJ x).comp (0, prev _ u x) contDiffAt_snd).comp u
      (contDiffAt_const.prodMk contDiffAt_id)

/-- **The linearization of the universal Cauchy–Riemann section.** If the family `J` is `C¹` at the
pairs `(a, u x)`, then the derivative of the section at `(a, u)` in the direction `(b, ξ)` is
`Dξ ∘ j - J (a, u) ∘ Dξ - (dJ (a, u) (b, ξ)) ∘ Du`. -/
theorem coeFn_fderiv_cauchyRiemannSection (j : E →L[ℝ] E) {J : P × F → F →L[ℝ] F} {a : P}
    {u : ContinuousW1p μ Ω p F} (hJ : ∀ x, ContDiffAt ℝ 1 J (a, prev _ u x)) (b : P)
    (ξ : ContinuousW1p μ Ω p F) :
    fderiv ℝ (fun q : P × ContinuousW1p μ Ω p F ↦
        cauchyRiemannSection j (fun y ↦ J (q.1, y)) q.2) (a, u) (b, ξ)
      =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
        (weakFDeriv _ ξ x).comp j - (J (a, (prev _ u).extendZero x)).comp (weakFDeriv _ ξ x) -
          (fderiv ℝ J (a, (prev _ u).extendZero x) (b, (prev _ ξ).extendZero x)).comp
            (weakFDeriv _ u x) := by
  have hc : Continuous fun x ↦ J (a, prev _ u x) := continuous_iff_continuousAt.2 fun x ↦
    (hJ x).continuousAt.comp (f := fun x ↦ (a, prev _ u x)) (by fun_prop)
  have hd := ((contDiffAt_mkD_comp_prodMk 1 hJ).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_bilinearSection j
    (ContinuousMap.mkD (fun x ↦ J (a, prev _ u x)) 0, u)
  have key : HasFDerivAt (fun q : P × ContinuousW1p μ Ω p F ↦
      cauchyRiemannSection j (fun y ↦ J (q.1, y)) q.2) _ (a, u) :=
    hL.comp (a, u) (hd.prodMk hasFDerivAt_snd)
  rw [key.fderiv, ContinuousLinearMap.comp_apply, hLv]
  filter_upwards [Lp.coeFn_sub (bilinearSection j
      (ContinuousMap.mkD (fun x ↦ J (a, prev _ u x)) 0, ξ))
      ((ContinuousLinearMap.compL ℝ E F F).extendZeroHolderL (s := closure (Ω : Set E))
        measurableSet_closure.nullMeasurableSet p _ (weakFDerivL _ u)),
    coeFn_bilinearSection j (ContinuousMap.mkD (fun x ↦ J (a, prev _ u x)) 0, ξ),
    (ContinuousLinearMap.compL ℝ E F F).coeFn_extendZeroHolderL
      measurableSet_closure.nullMeasurableSet p (fderiv ℝ (fun q : P × ContinuousW1p μ Ω p F ↦
        ContinuousMap.mkD (fun x ↦ J (q.1, prev _ q.2 x)) 0) (a, u) (b, ξ)) (weakFDerivL _ u),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ h₃ hx
  simp only [extendZero_of_mem _ (subset_closure hx)] at h₂ h₃ ⊢
  refine h₁.trans ?_
  rw [Pi.sub_apply, h₂]
  refine congrArg₂ _ ?_ (h₃.trans ?_)
  · rw [ContinuousMap.mkD_apply_of_continuous hc]
  · rw [fderiv_mkD_comp_prodMk_apply hJ, ContinuousLinearMap.compL_apply, weakFDerivL_apply]

/-- **The linearized Cauchy–Riemann operator.** If `J` is `C¹` at the values of `u`, then the
derivative of the section of `J` at `u` in the direction `ξ` is
`Dξ ∘ j - J(u) ∘ Dξ - (dJ(u) ξ) ∘ Du`. -/
theorem coeFn_fderiv_cauchyRiemannSection_right (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {u : ContinuousW1p μ Ω p F} (hJ : ∀ x, ContDiffAt ℝ 1 J (prev _ u x))
    (ξ : ContinuousW1p μ Ω p F) :
    fderiv ℝ (cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j J) u ξ
      =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
        (weakFDeriv _ ξ x).comp j - (J ((prev _ u).extendZero x)).comp (weakFDeriv _ ξ x) -
          (fderiv ℝ J ((prev _ u).extendZero x) ((prev _ ξ).extendZero x)).comp
            (weakFDeriv _ u x) := by
  -- The section of `J` is the section of the family `(a, y) ↦ J y` at the parameter `0`.
  have hJ' (x) : ContDiffAt ℝ 1 (fun y : ℝ × F ↦ J y.2) (0, prev _ u x) :=
    (hJ x).comp (0, prev _ u x) contDiffAt_snd
  have key : fderiv ℝ (cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j J) u = _ :=
    fderiv_slice_right ((contDiffAt_cauchyRiemannSection (P := ℝ) (a := 0) 1 j hJ').differentiableAt
      one_ne_zero)
  rw [key]
  filter_upwards [coeFn_fderiv_cauchyRiemannSection j hJ' 0 ξ,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h hx
  simp only [extendZero_of_mem _ (subset_closure hx)] at h ⊢
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h,
    ← Function.comp_def J Prod.snd, fderiv_comp_snd]
  simp

variable [FiniteDimensional ℝ E] in
/-- The derivative of the Cauchy–Riemann section of one structure is the classical linearization
`cauchyRiemannLinearization` at almost every point at which the element and the direction are
differentiable. -/
theorem fderiv_cauchyRiemannSection_right_ae_eq_cauchyRiemannLinearization_of_differentiableAt
    (j : E →L[ℝ] E) {J : F → F →L[ℝ] F} {u : ContinuousW1p μ Ω p F}
    (hJ : ∀ x, ContDiffAt ℝ 1 J (prev _ u x)) (ξ : ContinuousW1p μ Ω p F) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), DifferentiableAt ℝ (prev _ u).extendZero x →
      DifferentiableAt ℝ (prev _ ξ).extendZero x →
      fderiv ℝ (cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j J) u ξ x =
        cauchyRiemannLinearization j J (prev _ u).extendZero (prev _ ξ).extendZero x := by
  filter_upwards [coeFn_fderiv_cauchyRiemannSection_right j hJ ξ,
    (hasWeakFDerivOn u).ae_eq_fderiv_of_differentiableAt,
    (hasWeakFDerivOn ξ).ae_eq_fderiv_of_differentiableAt] with x hs hu hξ hxu hxξ
  ext v
  simp [hs, hu hxu, hξ hxξ]

/-- **Prolongation of the Cauchy–Riemann equation.** Let `J` be `C¹` at the values of `u`. Then
`(u, ξ)` is a zero of the Cauchy–Riemann section of the complete lift of `J` if and only if `u` is a
zero of the section of `J` and `ξ` is in the kernel of the derivative of this section at `u`. -/
theorem cauchyRiemannSection_completeLift_prodMkL_eq_zero_iff (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {u : ContinuousW1p μ Ω p F} (hJ : ∀ x, ContDiffAt ℝ 1 J (prev _ u x))
    (ξ : ContinuousW1p μ Ω p F) :
    cauchyRiemannSection j (completeLift J) (prodMkL μ Ω p F F (u, ξ)) = 0 ↔
      cauchyRiemannSection j J u = 0 ∧
        fderiv ℝ (cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j J) u ξ = 0 := by
  have hJ0 : Continuous fun x ↦ J (prev _ u x) := continuous_iff_continuousAt.2 fun x ↦
    (hJ x).continuousAt.comp (prev _ u).continuous.continuousAt
  -- The complete lift is continuous over the open set on which `J` is `C¹`.
  have hW : IsOpen {y | ContDiffAt ℝ 1 J y} := isOpen_setOf_contDiffAt (by simp)
  have hT : Continuous fun x ↦ completeLift J (prev _ (prodMkL μ Ω p F F (u, ξ)) x) :=
    (contDiffOn_completeLift (n := 0) hW fun _ hy ↦ by
      simpa using hy.contDiffWithinAt).continuousOn.comp_continuous
        (prev _ (prodMkL μ Ω p F F (u, ξ))).continuous fun x ↦ by simpa using hJ x
  rw [cauchyRiemannSection_eq_zero_iff j hT, cauchyRiemannSection_eq_zero_iff j hJ0,
    Lp.eq_zero_iff_ae_eq_zero, Filter.EventuallyEq, ← eventually_and]
  refine eventually_congr ?_
  filter_upwards [coeFn_fderiv_cauchyRiemannSection_right j hJ ξ, coeFn_weakFDeriv_prodMkL u ξ]
    with x h₁ h₂
  rw [h₁, h₂, extendZero_prev_prodMkL, Pi.zero_apply, sub_sub, sub_eq_zero]
  simp [ContinuousLinearMap.ext_iff, forall_and, add_comm]

/-! ### Compactly supported variations of a structure -/

section Supported

variable {k : ℕ} {K : Compacts F}

/-- **The Cauchy–Riemann section over the compactly supported variations of a structure.** On the
product of the Banach space of `C^k` variations `Y` with support in a compact set and
`W^{1,p} ∩ C⁰`, the section `(Y, u) ↦ Du ∘ j - (J₀ + Y)(u) ∘ Du` is `C^k`, at every pair such that
`J₀` is `C^k` at the values of the element. -/
theorem contDiffAt_cauchyRiemannSection_add (j : E →L[ℝ] E) {J₀ : F → F →L[ℝ] F}
    {q : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K × ContinuousW1p μ Ω p F}
    (hJ₀ : ∀ x, ContDiffAt ℝ k J₀ (prev _ q.2 x)) :
    ContDiffAt ℝ k (fun q : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K ×
      ContinuousW1p μ Ω p F ↦ cauchyRiemannSection j (fun y ↦ J₀ y + q.1 y) q.2) q :=
  contDiffAt_cauchyRiemannSection k j
    (J := fun r : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K × F ↦ J₀ r.2 + r.1 r.2) fun x ↦
    ((hJ₀ x).comp (q.1, prev _ q.2 x) contDiffAt_snd).add
      NormedContDiffMapSupportedIn.contDiff_eval.contDiffAt

/-- **The variation of the structure** contributes `-Y(u) ∘ Du` to the derivative of the
Cauchy–Riemann section. -/
theorem coeFn_fderiv_cauchyRiemannSection_add_mk_zero (hk : k ≠ 0) (j : E →L[ℝ] E)
    {J₀ : F → F →L[ℝ] F}
    {q : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K × ContinuousW1p μ Ω p F}
    (hJ₀ : ∀ x, ContDiffAt ℝ 1 J₀ (prev _ q.2 x))
    (Y : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K) :
    fderiv ℝ (fun q : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K × ContinuousW1p μ Ω p F ↦
        cauchyRiemannSection j (fun y ↦ J₀ y + q.1 y) q.2) q (Y, 0)
      =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
        -(Y ((prev _ q.2).extendZero x)).comp (weakFDeriv _ q.2 x) := by
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hE := NormedContDiffMapSupportedIn.contDiff_eval (E := F) (F := F →L[ℝ] F) (ℓ := k) (K := K)
  have hJ (x) : ContDiffAt ℝ 1 (fun r : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K × F ↦
      J₀ r.2 + r.1 r.2) (q.1, prev _ q.2 x) :=
    ((hJ₀ x).comp (q.1, prev _ q.2 x) contDiffAt_snd).add (hE.contDiffAt.of_le hk')
  -- The variation `(Y, 0)` moves only the field, and `(Y, y) ↦ Y y` is linear in `Y`.
  have hY (z) : fderiv ℝ (fun r : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K × F ↦
      J₀ r.2 + r.1 r.2) (q.1, prev _ q.2 z) (Y, 0) = Y (prev _ q.2 z) := by
    have h₁ : DifferentiableAt ℝ (fun r : NormedContDiffMapSupportedIn F (F →L[ℝ] F) k K × F ↦
        J₀ r.2) (q.1, prev _ q.2 z) :=
      ((hJ₀ z).differentiableAt one_ne_zero).comp (q.1, prev _ q.2 z) differentiableAt_snd
    rw [fderiv_fun_add h₁ (hE.differentiable (by exact_mod_cast hk) _), add_apply,
      fderiv_comp_snd_apply_mk_zero, NormedContDiffMapSupportedIn.fderiv_eval_apply hk]
    simp
  filter_upwards [coeFn_fderiv_cauchyRiemannSection j hJ Y 0,
    Lp.coeFn_zero (E →L[ℝ] F) p (μ.restrict (Ω : Set E)), ae_restrict_mem Ω.isOpen.measurableSet]
    with x h h0 hx
  have hD : weakFDeriv _ (0 : ContinuousW1p μ Ω p F) = 0 := by rw [← weakFDerivL_apply, map_zero]
  rw [h, hD, h0, prev_zero]
  simp only [extendZero_of_mem _ (subset_closure hx), zero_apply, Pi.zero_apply, hY]
  simp

end Supported

end TauCeti.ContinuousW1p
