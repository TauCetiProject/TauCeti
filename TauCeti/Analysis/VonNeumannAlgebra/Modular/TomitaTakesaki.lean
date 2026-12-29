/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Modular.Criterion
import TauCeti.Analysis.VonNeumannAlgebra.Modular.ProjectionRelation
import TauCeti.Analysis.InnerProductSpace.StandardSubspace.StripExtension
import TauCeti.Analysis.InnerProductSpace.Modular.WeightedOrbit
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OrbitIntegral
import TauCeti.Analysis.Fourier.WeightedSechUniqueness

/-!
# The bounded Tomita–Takesaki theorem

For a cyclic separating vector, the polar factor of the difference of the two
real projections implements the commutant equality. The bounded Borel calculus
of their average gives a strongly continuous unitary group preserving the algebra.

The projection relation and `TauCeti.Modular.integral_weighted_orbit_eq_inner`
identify scalar integrals of the conjugated commutant. The Fourier uniqueness
argument of Lemma 4.8 then gives membership at each time. This inclusion and
the commutation criterion give `conjOperator_modularConjugation_mem_iff` and
`mapsTo_conjStarAlgEquiv_modularGroup`. The membership criteria for conjugation of
the algebra are `conjOperator_modularConjugation_mem_commutant_iff` and
`conjStarAlgEquiv_modularGroup_mem_iff`. The existence statement is
`exists_conj_commutant_eq_of_isCyclic_of_isSeparating`.

Modular conjugation interchanges the closed self-adjoint orbits of the algebra
and its commutant. The theorem `selfAdjointOrbitClosure_commutant` identifies
the second orbit closure with the symplectic complement of the first.
The bundled form is `standardSubspace_commutant`.

Adapted from Bora Basa's `ModularTheory.TomitaTakesaki.Commutation`.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §§2–4.
-/

open scoped Real InnerProductSpace
open MeasureTheory Filter Topology
open TauCeti.Modular ClosedSubmodule

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ω : H}
local notation "Op" => H →L[ℂ] H

/-- Pass from the projection relation to the normalization used in the strip integral. -/
private theorem normalized_relation (S : StandardSubspace H) (y X : Op) (z : ℂ)
    (e : let K := S.toClosedSubmodule
         let R := K.projectionSum
         ∀ v, K.projectionSub (y (K.projectionSub v)) =
           z • (2 - R) (X (R v)) + star z • R (X ((2 - R) v))) :
    let P := S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart
    let V := (2 : ℝ)⁻¹ • S.toClosedSubmodule.projectionSubModulus
    V * S.modularConjugation.conjOperator y * V =
      z • ((1 - P) * X * P) + star z • (P * X * (1 - P)) := by
  intro P V
  let K := S.toClosedSubmodule
  let R := K.projectionSum
  let T := K.projectionSubModulus
  have rel : T * S.modularConjugation.conjOperator y * T =
      z • ((2 - R) * X * R) + star z • (R * X * (2 - R)) := by
    ext v
    simpa only [T, R, K, FunLike.coe_mul_eq_comp, Function.comp_def, add_apply,
      smul_apply, LinearIsometryEquiv.conjOperator_apply,
      S.modularConjugation_symm, S.modularConjugation_projectionSubModulus_apply,
      S.projectionSubModulus_modularConjugation_apply] using e v
  have hp : P = (2 : ℝ)⁻¹ • R := by
    unfold R
    rw [K.projectionSum_def, inv_smul_smul₀ two_ne_zero]
  have hq : (1 : Op) - P = (2 : ℝ)⁻¹ • ((2 : Op) - R) := by
    rw [hp, smul_sub, (one_add_one_eq_two (R := Op)).symm, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero]
  dsimp only [T, K] at rel
  rw [hq, hp]
  simp only [V, smul_mul_assoc, mul_smul_comm, rel, smul_add, smul_comm ((2 : ℝ)⁻¹) z,
    smul_comm ((2 : ℝ)⁻¹) (star z)]

/-- Rieffel–van Daele, Lemma 4.8. For a strongly continuous family of unitaries `U`,
if the weak weighted integrals of `(U t)⁻¹ Y (U t)` belong to `M` for weights accumulating
at a point of `(-π, π)`, then each conjugate belongs to `M`. No group law is required. -/
public theorem conjStarAlgEquiv_symm_mem_of_weighted_orbit_integrals
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (Y : Op) (cont : ∀ v, Continuous (fun t => U t v))
    {θ₀ : ℝ} (hθ₀ : |θ₀| < π)
    (hav : ∃ᶠ θ : ℝ in 𝓝[≠] θ₀, ∃ X : Op, X ∈ M ∧ ∀ u v : H,
      (∫ t : ℝ, Complex.exp (-(θ : ℂ) * t) * inner ℂ (U t u) (Y (U t v)) /
        (2 * (Real.cosh (π * t) : ℂ))) = inner ℂ u (X v))
    (t : ℝ) : (U t).conjStarAlgEquiv.symm Y ∈ M := by
  let L (a b : H) (s : ℝ) := inner ℂ (U s a) (Y (U s b))
  have lc (a b : H) : Continuous (L a b) :=
    (cont a).inner (Y.continuous.comp (cont b))
  have lb (a b : H) (s : ℝ) : ‖L a b s‖ ≤ ‖a‖ * (‖Y‖ * ‖b‖) :=
    (U s).toLinearIsometry.norm_inner_map_le Y a b
  have coeff (u v : H) : inner ℂ u ((U t).conjStarAlgEquiv.symm Y v) = L u v t := by
    rw [LinearIsometryEquiv.symm_conjStarAlgEquiv_apply_apply, ← (U t).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro d hd
  ext v
  apply ext_inner_left ℂ
  intro u
  simp only [FunLike.coe_mul_eq_comp, Function.comp_def, ← d.adjoint_inner_left, coeff]
  refine congrFun ((lc _ _).eq_of_frequently_integral_exp_div_cosh_smul_eq (lc _ _) (lb _ _)
    (lb _ _) hθ₀ ?_) t
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  refine hav.mono ?_
  rintro θ ⟨X, hX, e⟩
  have eq : X (d v) = d (X v) :=
    congrArg (fun B : H →L[ℂ] H => B v) (VonNeumannAlgebra.mem_commutant_iff.mp hd X hX)
  unfold L
  rw [e, e, d.adjoint_inner_left, eq]

/-- Modular evolution carries the conjugated commutant into the algebra. -/
public theorem conjStarAlgEquiv_conjOperator_mem (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω) :
    ∀ t y, y ∈ M.commutant → ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv
      ((standardSubspace hc hs).modularConjugation.conjOperator y) ∈ M := by
  let S := standardSubspace hc hs
  let K := S.toClosedSubmodule
  have er := hs.existsUnique_projection_relation
  rw [← toClosedSubmodule_standardSubspace hc hs] at er
  let J := S.modularConjugation
  let P := K.toSubmodule.starProjection.complexLinearPart
  let V := (2 : ℝ)⁻¹ • K.projectionSubModulus
  let U := S.modularGroup
  have hP := K.isSelfAdjoint_complexLinearPart_starProjection
  have phase := S.hasBorelPhase_modularGroup
  have hV : 0 ≤ V := smul_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹) K.projectionSubModulus_nonneg
  have hreg := S.hasRegularizedStripExtension_modularGroup
  have hUP := phase.apply_comm_of_commute (Commute.refl P)
  have hUT := phase.apply_comm_of_sq_eq_mul_one_sub hV K.inv_two_smul_projectionSubModulus_sq
  intro t y hy
  suffices h : (U (-t)).conjStarAlgEquiv.symm (J.conjOperator y) ∈ M by
    simpa only [U, LinearIsometryEquiv.symm_conjStarAlgEquiv, S.modularGroup_symm, neg_neg] using h
  refine conjStarAlgEquiv_symm_mem_of_weighted_orbit_integrals (fun s => U (-s))
    (J.conjOperator y) (fun v => (phase.continuous_apply v).comp continuous_neg)
    (θ₀ := 0) (by simpa using Real.pi_pos) ?_ t
  have hn : {x : ℝ | |x| < π} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_id.abs continuous_const).mem_nhds (by simp [Real.pi_pos])
  have hp : ∀ᶠ θ : ℝ in 𝓝 0, (Complex.exp ((θ : ℂ) * Complex.I / 2)).re ≠ 0 := by
    have hc : Continuous (fun θ : ℝ => (Complex.exp ((θ : ℂ) * Complex.I / 2)).re) := by
      fun_prop
    exact hc.continuousAt.eventually_ne (by simp)
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds hn, hp.filter_mono nhdsWithin_le_nhds] with θ hθ hz
  obtain ⟨X, hX, e⟩ := (er y hy _ hz).exists
  have rel := normalized_relation S y X _ e
  dsimp only at rel
  have hsθ : star (Complex.exp ((θ : ℂ) * Complex.I / 2)) =
      Complex.exp (-(θ : ℂ) * Complex.I / 2) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [neg_div, map_ofNat]
  rw [hsθ] at rel
  exact ⟨X, hX, fun u v => (integral_weighted_orbit_eq_inner U P V (J.conjOperator y) X θ
    (by simpa using hθ) phase.map_zero_apply hreg hP hV.isSelfAdjoint hUP hUT rel u v).2⟩

/-- Modular conjugation interchanges the algebra and its commutant. -/
@[simp] public theorem conjOperator_modularConjugation_mem_iff (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) (y : Op) :
    (standardSubspace hc hs).modularConjugation.conjOperator y ∈ M ↔ y ∈ M.commutant :=
  ((forall_conjStarAlgEquiv_conjOperator_mem_iff hc hs).mp
    (conjStarAlgEquiv_conjOperator_mem hc hs)).1 y

/-- Modular conjugation takes the algebra onto its commutant. The higher priority lets
`simp` remove the conjugation before `mem_commutant_iff` expands membership. -/
@[simp high] public theorem conjOperator_modularConjugation_mem_commutant_iff (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) (x : Op) :
    (standardSubspace hc hs).modularConjugation.conjOperator x ∈ M.commutant ↔ x ∈ M := by
  have h := (conjOperator_modularConjugation_mem_iff hc hs
    ((standardSubspace hc hs).modularConjugation.conjOperator.symm x)).symm
  rwa [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.conjOperator_symm,
    StandardSubspace.modularConjugation_symm] at h

/-- The modular unitaries preserve the algebra by conjugation. -/
public theorem mapsTo_conjStarAlgEquiv_modularGroup (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω)
    (t : ℝ) : Set.MapsTo ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv
      (M : Set _) (M : Set _) :=
  ((forall_conjStarAlgEquiv_conjOperator_mem_iff hc hs).mp
    (conjStarAlgEquiv_conjOperator_mem hc hs)).2 t

/-- Conjugation by each modular unitary preserves and reflects algebra membership. -/
@[simp] public theorem conjStarAlgEquiv_modularGroup_mem_iff (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) (t : ℝ) (x : Op) :
    ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv x ∈ M ↔ x ∈ M := by
  refine ⟨fun hx => ?_, fun hx => mapsTo_conjStarAlgEquiv_modularGroup hc hs t hx⟩
  have h := mapsTo_conjStarAlgEquiv_modularGroup hc hs (-t) hx
  rwa [← StandardSubspace.modularGroup_symm, ← LinearIsometryEquiv.symm_conjStarAlgEquiv,
    StarAlgEquiv.symm_apply_apply] at h

/-- Every element of the commutant is of the form J x J for an algebra element. -/
public theorem mem_commutant_iff_exists_modularConjugation (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) (y : Op) :
    y ∈ M.commutant ↔ ∃ x ∈ M, ∀ v, y v = (standardSubspace hc hs).modularConjugation
      (x ((standardSubspace hc hs).modularConjugation v)) := by
  rw [← conjOperator_modularConjugation_mem_iff hc hs]
  let J := (standardSubspace hc hs).modularConjugation
  have h := Set.mem_image_iff_of_inverse J.conjOperator.symm_apply_apply
    J.conjOperator.apply_symm_apply (s := (M : Set _)) (b := y)
  simpa only [J, Set.mem_image, ContinuousLinearMap.ext_iff, LinearIsometryEquiv.conjOperator_apply,
    LinearIsometryEquiv.conjOperator_symm, StandardSubspace.modularConjugation_symm,
    eq_comm, SetLike.mem_coe] using h.symm

/-- The modular conjugation carries the algebra onto its commutant. Its sign is fixed
on the real closed span of the self-adjoint orbit. -/
public theorem exists_conj_commutant_eq_of_isCyclic_of_isSeparating
    (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω) :
    ∃ J : H ≃ₗᵢ⋆[ℂ] H, Function.Involutive J ∧
      (∀ v, v ∈ (Submodule.span ℝ {η | ∃ x ∈ M, IsSelfAdjoint x ∧ x Ω = η}).closure ↔
        J v ∈ (Submodule.span ℝ {η | ∃ x ∈ M, IsSelfAdjoint x ∧ x Ω = η}).closure.symplComp) ∧
      (∀ v ∈ (Submodule.span ℝ {η | ∃ x ∈ M, IsSelfAdjoint x ∧ x Ω = η}).closure,
        0 ≤ (inner ℂ v (J v)).re) ∧
      ∀ y : Op, y ∈ M.commutant ↔ ∃ x ∈ M, ∀ v, y v = J (x (J v)) := by
  have span : M.selfAdjointOrbitClosure Ω =
      (Submodule.span ℝ {η | ∃ x ∈ M, IsSelfAdjoint x ∧ x Ω = η}).closure :=
    M.selfAdjointOrbitClosure_eq_closure_span Ω
  rw [← span, ← toClosedSubmodule_standardSubspace hc hs]
  let S := standardSubspace hc hs
  obtain ⟨hj, hmem, hsign⟩ := S.eq_modularConjugation_iff.mp rfl
  exact ⟨S.modularConjugation, hj, hmem, hsign, mem_commutant_iff_exists_modularConjugation hc hs⟩

/-- Modular conjugation maps the closed self-adjoint orbit of the algebra onto
the closed self-adjoint orbit of its commutant. -/
@[simp] public theorem image_modularConjugation_selfAdjointOrbitClosure (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) :
    (standardSubspace hc hs).modularConjugation '' (M.selfAdjointOrbitClosure Ω : Set H) =
      (M.commutant.selfAdjointOrbitClosure Ω : Set H) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, StarSubalgebra.mem_selfAdjointOrbitClosure_iff] at hv
    let J := (standardSubspace hc hs).modularConjugation
    refine Set.MapsTo.closure_left ?_ J.continuous
      (M.commutant.selfAdjointOrbitClosure Ω).isClosed hv
    rintro _ ⟨a, ha, sa, rfl⟩
    have h : IsSelfAdjoint (J.conjOperator a) := by
      rw [isSelfAdjoint_iff, ← J.conjOperator_star, sa.star_eq]
    have hmem := (conjOperator_modularConjugation_mem_commutant_iff hc hs a).mpr ha
    simpa only [J, LinearIsometryEquiv.conjOperator_apply, StandardSubspace.modularConjugation_symm,
      modularConjugation_standardSubspace_apply_self, SetLike.mem_coe] using
      StarSubalgebra.mem_selfAdjointOrbitClosure (Ω := Ω)
        (M := M.commutant.toStarSubalgebra) hmem h
  · have hj := (standardSubspace hc hs).image_modularConjugation
    rw [toClosedSubmodule_standardSubspace] at hj
    rw [hj, SetLike.coe_subset_coe]
    -- The underlying star subalgebra of the commutant is the centralizer by definition.
    exact M.selfAdjointOrbitClosure_centralizer_le_symplComp Ω

/-- The closed self-adjoint orbit of the commutant is the symplectic complement of
the closed self-adjoint orbit of the algebra. -/
public theorem selfAdjointOrbitClosure_commutant (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω) :
    M.commutant.selfAdjointOrbitClosure Ω = (M.selfAdjointOrbitClosure Ω).symplComp := by
  apply SetLike.coe_injective
  rw [← image_modularConjugation_selfAdjointOrbitClosure hc hs]
  simpa only [toClosedSubmodule_standardSubspace] using
    (standardSubspace hc hs).image_modularConjugation

/-- Modular conjugation maps the closed self-adjoint orbit of the commutant back onto
the closed self-adjoint orbit of the algebra. -/
@[simp] public theorem image_modularConjugation_selfAdjointOrbitClosure_commutant
    (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω) :
    (standardSubspace hc hs).modularConjugation '' (M.commutant.selfAdjointOrbitClosure Ω : Set H) =
      (M.selfAdjointOrbitClosure Ω : Set H) := by
  rw [selfAdjointOrbitClosure_commutant hc hs]
  simpa only [toClosedSubmodule_standardSubspace] using
    (standardSubspace hc hs).image_modularConjugation_symplComp

/-- The standard real subspace for the commutant is the symplectic complement of
the standard real subspace for the algebra. -/
@[simp] public theorem standardSubspace_commutant (hc : M.commutant.IsCyclic Ω)
    (hs : M.commutant.IsSeparating Ω) :
    standardSubspace hc hs =
      (standardSubspace ((M.isCyclic_iff_isSeparating_commutant Ω).mpr hs)
        ((M.isSeparating_iff_isCyclic_commutant Ω).mpr hc)).symplComp := by
  apply StandardSubspace.toClosedSubmodule_injective
  simp only [StandardSubspace.toClosedSubmodule_symplComp, toClosedSubmodule_standardSubspace]
  exact selfAdjointOrbitClosure_commutant ((M.isCyclic_iff_isSeparating_commutant Ω).mpr hs)
    ((M.isSeparating_iff_isCyclic_commutant Ω).mpr hc)

end VonNeumannAlgebra
