/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Sobolev.Cylinder.Frame
import TauCeti.Geometry.Symplectic.AlmostComplex.Frame
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.FrameTrivialization

/-!
# The linearized Floer operator at a nondegenerate orbit in a unitary frame

Let `(V, ω)` be a finite-dimensional symplectic vector space, `x` a one-periodic orbit of a
one-periodic Hamiltonian `H` with `x(0)` a nondegenerate fixed point of the time-one map, and
`J_t(y)` a family of almost complex structures. At the stationary cylinder `u(s, t) = x(t)` the
linearized Floer operator is the translation-invariant operator

`D_u = ∂s + J_t(x(t)) (∂t - S_t)`,  `S_t = dX_{H_t}(x(t))`.

This file proves that for every exponent `2 ≤ p < ∞` its realization
`D_u : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` (`TauCeti.SymplecticForm.floerSobolevOperator p`) is an
isomorphism of Banach spaces: the invertible block of a stationary cylinder over a nondegenerate
orbit, for a general loop `J_t(x(t))` rather than only the constant structure `i` of a unitary
trivialization. For `p = 2` this is the setting of the linear Fredholm theory, and for `p > 2` that
of the nonlinear Floer section, whose elements are continuous.

The loop of structures is straightened by a **unitary frame**: a `C²` one-periodic family of
invertible maps `Φ_t : F → V` from a finite-dimensional complex inner product space, carrying
`Im ⟪·, ·⟫` to `ω` and `i` to `J_t(x(t))`. Such a frame makes every `J_t(x(t))` compatible with
`ω` (`TauCeti.SymplecticForm.compatible_of_isInvertible_of_forall_eq_im_inner`).

* **The loop in the frame.** Read in the frame, `S` becomes the `C¹` loop
  `S'_t = Φ_t⁻¹ (S_t Φ_t - Φ_t')` (`TauCeti.trivializedCoeff`), infinitesimally symplectic for
  `Im ⟪·, ·⟫`, and `det (1 - Ψ'(1)) ≠ 0` for the return map `Ψ'(1)` of `ζ' = S'_t ζ`, since the
  return maps of `S` and `S'` are conjugate and the orbit is nondegenerate
  (`TauCeti.SymplecticForm.exists_loop_eq_trivializedCoeff`).
* **Conjugation.** `D_u` is the stationary cylinder operator `∂s + J_t(x(t)) (∂t - S_t)`
  (`TauCeti.SymplecticForm.floerJetCoeff_eq_stationaryJetCoeff`). Reading sections in the frame
  and multiplying values by `Φ⁻¹` are isomorphisms of `W^{1,p}` and of `Lᵖ`, and they carry `D_u`
  to the stationary cylinder operator `D_F = ∂s + i (∂t - S')` on `F`
  (`TauCeti.CylinderSobolev.isInvertible_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff`).
* **The unitary trivialization.** `D_F` is an isomorphism `W^{1,p}(F) ≃ Lᵖ(F)`
  (`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`).

When the inner product of `V` is the metric `ω(·, J₀ ·)` of a structure `J₀` with a frame
`Φ : F ≃ V`, the unitary frames `Ψ_t` of a `C²` loop of compatible structures
(`TauCeti.SymplecticForm.unitaryFrame`) give the frame `Ψ_t Φ`, so the operator is invertible
for every such loop.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame`: `D_u` is an isomorphism
  `W^{1,p} ≃ Lᵖ` for every `2 ≤ p < ∞`.
* `range_floerSobolevOperator_eq_top_of_isNondegenerateFixedPt_of_frame`: `D_u` is onto.
* `isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_compatible`: the same for a `C²`
  one-periodic loop of compatible structures along `x`, through its unitary frames.
* `range_floerSobolevOperator_eq_top_of_isNondegenerateFixedPt`,
  `isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt`: the case of the identity frame, a
  unitary trivialization with `ω = Im ⟪·, ·⟫` and `J = i`, on `W^{1,2}`.
* `isInvertible_stationarySobolevOperator_of_compatible`: in a unitary trivialization, the
  stationary cylinder operator `∂s + J_t (∂t - S_t)` over a nondegenerate orbit is invertible on
  `W^{1,2}` for every `C²` loop of compatible structures, which need not be the structures of a
  Floer datum along the orbit. On a punctured surface it serves both as the model of an end and as
  an invertible operator with a prescribed constant principal part.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the invertibility of `∂s + J_t (∂t - S_t)` at a nondegenerate
  orbit, read in a unitary trivialization along the orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  on unitary trivializations of real Cauchy–Riemann operators.
-/

public section

noncomputable section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure)

section Frame

/-! ### Invertibility at a nondegenerate orbit in a unitary frame -/

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
  (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
  (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Periodic H 1) {x : ℝ → V}
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
  {J : ℝ → V → AlmostComplexStructure V}
  {Φ : ℝ → F →L[ℝ] V} (hΦ : ContDiff ℝ 2 Φ) (hΦp : Periodic Φ 1)
  (hΦi : ∀ t, (Φ t).IsInvertible) (hΦω : ∀ t v w, ω (Φ t v) (Φ t w) = (inner ℂ v w).im)
  (hΦJ : ∀ t v, J t (x t) (Φ t v) = Φ t (Complex.I • v))

include hΦ hΦi hΦJ in
/-- A unitary frame `Φ` of the structures `J_t(x(t))` makes them continuous in `t`, since
`J_t(x(t)) = Φ_t i Φ_t⁻¹`. -/
theorem continuous_toContinuousLinearMap_of_frame :
    Continuous fun t ↦ (J t (x t)).toLinearMap.toContinuousLinearMap := by
  refine (hΦ.continuous.clm_comp ((continuous_const (y := (AlmostComplexStructure.ofComplexModule
    F).toLinearMap.toContinuousLinearMap)).clm_comp (hΦ.clm_inverse hΦi).continuous)).congr
    fun t ↦ ContinuousLinearMap.ext fun v ↦ ?_
  conv_rhs => rw [← (hΦi t).self_apply_inverse v]
  simp [hΦJ, AlmostComplexStructure.ofComplexModule_apply]

include hH hHp hx hxp hΦ hΦp hΦi hΦω in
/-- The linearized Hamiltonian vector field `S_t = dX_{H_t}(x(t))` along a nondegenerate orbit,
read in a unitary frame `Φ`, is a `C¹` loop `S'_t = Φ_t⁻¹ (S_t Φ_t - Φ_t')` on the circle that is
infinitesimally symplectic for `Im ⟪·, ·⟫` and with `det (1 - Ψ(1)) ≠ 0` for the return map
`Ψ(1)` of `ζ' = S'_t ζ`. -/
private theorem exists_loop_eq_trivializedCoeff_of_isNondegenerateFixedPt
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    ∃ S : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ S t) =
        trivializedCoeff Φ (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ∧
      ContDiff ℝ 1 (fun t : ℝ ↦ S t) ∧
      (∀ θ v w, (inner ℂ (S θ v) w).im + (inner ℂ v (S θ w)).im = 0) ∧
      LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hH₂ : ContDiff ℝ 2 (Function.uncurry H) := hH.of_le (by norm_num)
  exact ω.exists_loop_eq_trivializedCoeff hΦ hΦp hΦi hΦω
    (ω.contDiff_fderiv_hamiltonianVectorField_comp (n := 1) hH
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx))
    (ω.periodic_fderiv_hamiltonianVectorField_comp hHp hxp)
    (fun t ↦ ω.apply_fderiv_hamiltonianVectorField_add
      (hH₂.comp (contDiff_prodMk_right t)).contDiffAt)
    (ω.det_one_sub_dysonSeriesLeft_ne_zero_of_isNondegenerateFixedPt hX hH₂ hx hnd)

include hH hHp hx hxp hΦ hΦp hΦi hΦω hΦJ in
/-- **The linearized Floer operator at a nondegenerate orbit is invertible.** Let `x` be a
one-periodic orbit of a one-periodic, jointly `C³` time-dependent Hamiltonian `H` whose suspended
vector field is globally Lipschitz, with `x(0)` a nondegenerate fixed point of the time-one map,
and let `J_t(y)` be a family of almost complex structures. Suppose that along `x` the structures
`J_t(x(t))` have a unitary frame: a `C²` one-periodic family of invertible maps `Φ_t : F → V` from
a finite-dimensional complex inner product space, carrying `Im ⟪·, ·⟫` to `ω` and `i` to
`J_t(x(t))`. Then for every `2 ≤ p < ∞`, at the stationary cylinder `u(s, t) = x(t)`, the
realization `D_u : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` of the linearized Floer operator is an
isomorphism of Banach spaces. -/
theorem isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2)).IsInvertible := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- Read in the frame, `S_t = dX_{H_t}(x(t))` is a loop `S'` whose stationary cylinder operator
  -- `∂s + i (∂t - S')` is invertible.
  obtain ⟨S', hS'f, hS'₁, hS'ω, hdet⟩ :=
    exists_loop_eq_trivializedCoeff_of_isNondegenerateFixedPt ω hX hH hHp hx hxp hΦ hΦp hΦi hΦω hnd
  have hF := Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hS'₁ hS'ω hdet hp hpt
  rw [hS'f, funext (Floer.stationaryJetCoeff_eq_firstOrderJetCoeff _ _)] at hF
  -- `D_u` is `∂s + J_t(x(t)) (∂t - S_t)`, which the frame carries to `∂s + i (∂t - S')`.
  have hM := Floer.memLp_stationaryJetCoeff (continuous_toContinuousLinearMap_of_frame hΦ hΦi hΦJ)
    (ω.continuous_fderiv_hamiltonianVectorField_comp (hH.of_le (by norm_num)) hxc)
  rw [funext (Floer.stationaryJetCoeff_eq_firstOrderJetCoeff _ _)] at hM
  rw [floerSobolevOperator_def, floerJetCoeff_eq_stationaryJetCoeff ω J H hx,
    funext (Floer.stationaryJetCoeff_eq_firstOrderJetCoeff _ _)]
  exact (isInvertible_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff hΦ hΦp hΦi
    (J := fun t ↦ (J t (x t)).toLinearMap.toContinuousLinearMap)
    (J₀ := fun _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
    (fun t ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [hΦJ, AlmostComplexStructure.ofComplexModule_apply])
    (S := fun z ↦ fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2)) hM).1 hF

include hH hHp hx hxp hΦ hΦp hΦi hΦω hΦJ in
/-- **The linearized Floer operator at a nondegenerate orbit is onto.** Under the hypotheses of
`TauCeti.SymplecticForm.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame`, for
every `2 ≤ p < ∞` the realization `D_u : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` of the linearized
Floer operator at the stationary cylinder `u(s, t) = x(t)` is onto. -/
theorem range_floerSobolevOperator_eq_top_of_isNondegenerateFixedPt_of_frame
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2)).range = ⊤ :=
  LinearMap.range_eq_top.2 (isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame
    ω hX hH hHp hx hxp hΦ hΦp hΦi hΦω hΦJ hp hpt hnd).surjective

end Frame

section Unitary

/-! ### Invertibility at a nondegenerate orbit in a unitary trivialization -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SymplecticForm F) {H : ℝ → F → ℝ} {K : ℝ≥0}
  (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
  (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Periodic H 1) {x : ℝ → F}
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)

include hH hHp hx hxp in
/-- **The linearized Floer operator at a nondegenerate orbit is onto in a unitary trivialization.**
Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω` is
`Im ⟪·, ·⟫`, and let `x` be a one-periodic orbit of a one-periodic, jointly `C³` time-dependent
Hamiltonian `H` whose suspended vector field is globally Lipschitz, with `x(0)` a nondegenerate
fixed point of the time-one map. At the stationary cylinder `u(s, t) = x(t)`, with the complex
structure `i`, the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer
operator is onto. This is the case of the identity frame of
`TauCeti.SymplecticForm.range_floerSobolevOperator_eq_top_of_isNondegenerateFixedPt_of_frame`. -/
theorem range_floerSobolevOperator_eq_top_of_isNondegenerateFixedPt
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2)).range = ⊤ :=
  range_floerSobolevOperator_eq_top_of_isNondegenerateFixedPt_of_frame ω hX hH hHp hx hxp
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Φ := fun _ ↦ ContinuousLinearMap.id ℝ F) contDiff_const (fun _ ↦ rfl)
    (fun _ ↦ ⟨.refl ℝ F, rfl⟩) (fun _ ↦ hω)
    (fun _ v ↦ AlmostComplexStructure.ofComplexModule_apply v) le_rfl ENNReal.ofNat_ne_top hnd

include hH hHp hx hxp in
/-- **The linearized Floer operator at a nondegenerate orbit is invertible in a unitary
trivialization.** Under the hypotheses of
`TauCeti.SymplecticForm.range_floerSobolevOperator_eq_top_of_isNondegenerateFixedPt`, the
realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer operator at the
stationary cylinder `u(s, t) = x(t)` is an isomorphism of Banach spaces. This is the case of the
identity frame of
`TauCeti.SymplecticForm.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame`. -/
theorem isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2)).IsInvertible :=
  isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame ω hX hH hHp hx hxp
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Φ := fun _ ↦ ContinuousLinearMap.id ℝ F) contDiff_const (fun _ ↦ rfl)
    (fun _ ↦ ⟨.refl ℝ F, rfl⟩) (fun _ ↦ hω)
    (fun _ v ↦ AlmostComplexStructure.ofComplexModule_apply v) le_rfl ENNReal.ofNat_ne_top hnd

end Unitary

section CompatibleLoop

/-! ### Invertibility at a nondegenerate orbit for a loop of compatible structures -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SymplecticForm E) {H : ℝ → E → ℝ} {K : ℝ≥0}
  (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
  (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Periodic H 1) {x : ℝ → E}
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
  {J : ℝ → E → AlmostComplexStructure E}

include hH hHp hx hxp in
/-- **The linearized Floer operator at a nondegenerate orbit is invertible for a loop of compatible
structures.** Let the inner product of `E` be the metric `ω(·, J₀ ·)` of a structure `J₀` with a
frame `Φ : F ≃ E` from a finite-dimensional complex inner product space: `Φ (i v) = J₀ (Φ v)` and
`ω (Φ v) (Φ w) = Im ⟪v, w⟫`. Let `x` be a one-periodic orbit of a one-periodic, jointly `C³`
time-dependent Hamiltonian `H` whose suspended vector field is globally Lipschitz, with `x(0)` a
nondegenerate fixed point of the time-one map, and let `J_t(y)` be a family of almost complex
structures such that along `x` the structures `J_t(x(t))` are `ω`-compatible, one-periodic and `C²`
in `t`. Then for every `2 ≤ p < ∞`, at the stationary cylinder `u(s, t) = x(t)`, the realization
`D_u : W^{1,p}(ℝ × S¹, E) → Lᵖ(ℝ × S¹, E)` of the linearized Floer operator is an isomorphism of
Banach spaces. -/
theorem isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_compatible
    {J₀ : AlmostComplexStructure E} (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) {Φ : F ≃L[ℝ] E}
    (hΦ : ∀ v, Φ (Complex.I • v) = J₀ (Φ v)) (hΦω : ∀ v w, ω (Φ v) (Φ w) = (inner ℂ v w).im)
    (hJx : ∀ t, ω.Compatible (J t (x t)))
    (hJx₂ : ContDiff ℝ 2 fun t ↦ (J t (x t)).toLinearMap.toContinuousLinearMap)
    (hJxp : Periodic (fun t ↦ J t (x t)) 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (hpt : p ≠ ∞)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, E) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2)).IsInvertible :=
  -- The frame of `J_t(x(t))` is `Ψ_t Φ`, for the unitary frames `Ψ_t` of the loop.
  isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame ω hX hH hHp hx hxp
    (Φ := fun t ↦ ω.unitaryFrame (J t (x t)) ∘L (Φ : F →L[ℝ] E))
    ((hJx₂.unitaryFrame hJx).clm_comp contDiff_const)
    (fun t ↦ congrArg (fun J' ↦ ω.unitaryFrame J' ∘L (Φ : F →L[ℝ] E)) (hJxp t))
    (fun t ↦ (hJx t).isInvertible_unitaryFrame.comp ⟨Φ, rfl⟩)
    (fun t v w ↦ by simp [(hJx t).apply_unitaryFrame_unitaryFrame hg, hΦω])
    (fun t v ↦ by simp [(hJx t).apply_unitaryFrame hg, hΦ]) hp hpt hnd

end CompatibleLoop

section CompatibleLoopUnitary

/-! ### The stationary operator for a loop of compatible structures in a unitary trivialization -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- In a unitary trivialization, the stationary cylinder operator `∂s + J_t (∂t - S_t)` at a
nondegenerate one-periodic orbit, `S_t = dX_{H_t}(x(t))`, is invertible on `W^{1,2}` for every
`C²` one-periodic loop `J_t` of `ω`-compatible structures. -/
theorem isInvertible_stationarySobolevOperator_of_compatible (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : ℝ → F → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHp : Periodic H 1) {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J₁ : ℝ → AlmostComplexStructure F} (hJ₁ : ∀ t, ω.Compatible (J₁ t))
    (hJ₁₂ : ContDiff ℝ 2 fun t ↦ (J₁ t).toLinearMap.toContinuousLinearMap)
    (hJ₁p : Periodic J₁ 1) :
    (Floer.stationarySobolevOperator J₁
      fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)).IsInvertible := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have h := ω.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_compatible hX hH hHp
    hx hxp (J := fun t _ ↦ J₁ t) (ω.apply_ofComplexModule_eq_inner hω)
    (Φ := ContinuousLinearEquiv.refl ℝ F)
    (fun v ↦ by simp [AlmostComplexStructure.ofComplexModule_apply]) (fun v w ↦ by simp [hω])
    hJ₁ hJ₁₂ hJ₁p (p := 2) le_rfl ENNReal.ofNat_ne_top hnd
  rwa [floerSobolevOperator_def, floerJetCoeff_eq_stationaryJetCoeff ω (fun t _ ↦ J₁ t) H hx,
    ← Floer.stationarySobolevOperator_def] at h

end CompatibleLoopUnitary

end TauCeti.SymplecticForm
