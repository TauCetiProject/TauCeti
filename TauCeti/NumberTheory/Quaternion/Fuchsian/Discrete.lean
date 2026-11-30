/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Fuchsian.NormOneImage
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.NumberTheory.NumberField.RingOfIntegers.BoundedConjugates

/-!
# Discreteness of projective norm-one images

The projective norm-one group of an order in a quaternion algebra split at exactly one
real place is discrete. The arithmetic input is finiteness of algebraic integers with bounded
conjugates; at the other real places the norm-one equation bounds every quaternion coordinate.

## References

* J. Voight, *Quaternion Algebras*, Proposition 38.3.8.
-/

public noncomputable section

open scoped Quaternion MatrixGroups Topology NumberField

namespace TauCeti.RealSplitting

open IntegralOrder

/-- At a ramified real place, the norm-one equation bounds every coordinate. -/
private theorem ramified_coord_bound {k : Type*} [Field k] {a b : k}
    (S : RealSplitting k a b) (σ : k →+* ℝ) (hσ : σ ≠ S.place)
    (x : unitary ℍ[k,a,b]) (i : Fin 4) :
    ‖σ ((_root_.QuaternionAlgebra.basisOneIJK a 0 b).coord i x)‖ ≤
      1 + Real.sqrt (1 / (-σ a)) + Real.sqrt (1 / (-σ b)) +
        Real.sqrt (1 / (σ a * σ b)) := by
  have norm_le {d t : ℝ} (hd : 0 < d) (h : d * t ^ 2 ≤ 1) :
      ‖t‖ ≤ Real.sqrt (1 / d) := by
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt ((le_div_iff₀ hd).2 (by simpa [mul_comm] using h))
  obtain ⟨ha, hb⟩ := S.ramified σ hσ
  have hab : 0 < σ a * σ b := mul_pos_of_neg_of_neg ha hb
  have hx := congrArg σ
    ((_root_.QuaternionAlgebra.mem_unitary_iff_normForm_eq_one a 0 b _).1 x.property)
  simp only [_root_.QuaternionAlgebra.normForm_apply_coordinates, map_add, map_sub, map_mul,
    map_pow, zero_mul, add_zero, sub_zero, map_one] at hx
  have hr : (σ (x : ℍ[k,a,b]).re) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (σ (x : ℍ[k,a,b]).imI), sq_nonneg (σ (x : ℍ[k,a,b]).imJ),
      mul_nonneg hab.le (sq_nonneg (σ (x : ℍ[k,a,b]).imK))]
  have hi : (-σ a) * (σ (x : ℍ[k,a,b]).imI) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (σ (x : ℍ[k,a,b]).re), sq_nonneg (σ (x : ℍ[k,a,b]).imJ),
      mul_nonneg hab.le (sq_nonneg (σ (x : ℍ[k,a,b]).imK))]
  have hj : (-σ b) * (σ (x : ℍ[k,a,b]).imJ) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (σ (x : ℍ[k,a,b]).re), sq_nonneg (σ (x : ℍ[k,a,b]).imI),
      mul_nonneg hab.le (sq_nonneg (σ (x : ℍ[k,a,b]).imK))]
  have hk : (σ a * σ b) * (σ (x : ℍ[k,a,b]).imK) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (σ (x : ℍ[k,a,b]).re), sq_nonneg (σ (x : ℍ[k,a,b]).imI),
      sq_nonneg (σ (x : ℍ[k,a,b]).imJ)]
  have hr' : ‖σ (x : ℍ[k,a,b]).re‖ ≤ 1 := by
    simpa using norm_le (d := 1) zero_lt_one (by simpa using hr)
  have hi' := norm_le (neg_pos.2 ha) hi
  have hj' := norm_le (neg_pos.2 hb) hj
  have hk' := norm_le hab hk
  fin_cases i <;> simp [Module.Basis.coord_apply] at hr' hi' hj' hk' ⊢ <;>
    linarith [Real.sqrt_nonneg (-(σ a)⁻¹), Real.sqrt_nonneg (-(σ b)⁻¹),
      Real.sqrt_nonneg ((σ b)⁻¹ * (σ a)⁻¹)]

variable {k : Type*} [Field k] {a b : k} (S : RealSplitting k a b)

/-- A quaternion coordinate read from a split real matrix. -/
private def splitCoord (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  ((_root_.QuaternionAlgebra.basisOneIJK (S.place a) 0 (S.place b)).coord i).comp
    S.realAlgEquiv.symm.toLinearMap

/-- Splitting followed by coordinate extraction reads the coordinate through the place. -/
private theorem splitCoord_splitting (x : ℍ[k,a,b]) (i : Fin 4) :
    S.splitCoord i (S.splitting x) =
      S.place ((_root_.QuaternionAlgebra.basisOneIJK a 0 b).coord i x) := by
  rw [← S.realAlgEquiv_map]
  simp only [splitCoord, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
  fin_cases i <;> simp [Module.Basis.coord_apply]

/-- A symmetric matrix neighborhood controlling the four quaternion coordinates. -/
private def splitNeighborhood : Set (SL(2, ℝ)) :=
  {g | ∀ i : Fin 4, ‖S.splitCoord i (g : Matrix (Fin 2) (Fin 2) ℝ)‖ < 2}

/-- The coordinate neighborhood is open because coordinate extraction is linear. -/
private theorem isOpen_splitNeighborhood : IsOpen S.splitNeighborhood := by
  simp only [splitNeighborhood, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (((S.splitCoord i).continuous_of_finiteDimensional.comp continuous_subtypeVal).norm)
    continuous_const

/-- The coordinate neighborhood contains the identity matrix. -/
private theorem one_mem_splitNeighborhood : (1 : SL(2, ℝ)) ∈ S.splitNeighborhood := by
  intro i
  have h : (1 : Matrix (Fin 2) (Fin 2) ℝ) = S.splitting 1 := (map_one _).symm
  rw [Matrix.SpecialLinearGroup.coe_one, h, splitCoord_splitting]
  fin_cases i <;> norm_num [Module.Basis.coord_apply]

/-- A common coordinate bound at each real embedding. -/
private def coordinateBound (σ : k →+* ℝ) : ℝ := by
  classical
  exact if σ = S.place then 2 else
    1 + Real.sqrt (1 / (-σ a)) + Real.sqrt (1 / (-σ b)) +
      Real.sqrt (1 / (σ a * σ b))

/-- Only finitely many norm-one order elements lie in the coordinate neighborhood. -/
private theorem finite_unitary_preimage [NumberField k] [NumberField.IsTotallyReal k]
    [alg : Algebra (𝓞 k) ℍ[k,a,b]]
    [@IsScalarTower (𝓞 k) k ℍ[k,a,b] _ _ alg.toSMul]
    {Λ : Subalgebra (𝓞 k) ℍ[k,a,b]} (hΛ : IntegralOrder.IsOrder k Λ) :
    {x : unitary ℍ[k,a,b] | (x : ℍ[k,a,b]) ∈ Λ ∧
      S.unitaryToSpecialLinear x ∈ S.splitNeighborhood}.Finite := by
  classical
  let : Module (𝓞 k) ℍ[k,a,b] := alg.toModule
  let B := _root_.QuaternionAlgebra.basisOneIJK a 0 b
  let c (i : Fin 4) : ℍ[k,a,b] →ₗ[𝓞 k] k := (B.coord i).restrictScalars (𝓞 k)
  let M (i : Fin 4) := Λ.toSubmodule.map (c i)
  let C (w : NumberField.InfinitePlace k) := S.coordinateBound
    (NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w))
  have hfin (i : Fin 4) : {t ∈ M i | ∀ w, w t ≤ C w}.Finite :=
    NumberField.finite_bounded_of_fg ((Module.Finite.iff_fg.1 hΛ.finite).map _) C
  refine Set.Finite.of_injOn (f := fun x : unitary ℍ[k,a,b] => fun i => B.coord i x)
    (t := {f : Fin 4 → k | ∀ i, f i ∈ {t ∈ M i | ∀ w, w t ≤ C w}}) ?_ ?_
    (Set.Finite.pi' hfin)
  · rintro x ⟨hx, hU⟩ i
    refine ⟨⟨x, hx, rfl⟩, fun w => ?_⟩
    rw [← NumberField.InfinitePlace.norm_embedding_of_isReal
      (NumberField.IsTotallyReal.isReal w)]
    let σ := NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
    by_cases hσ : σ = S.place
    · have hi := (hU i).le
      rw [coe_unitaryToSpecialLinear_apply, splitCoord_splitting] at hi
      simpa [C, coordinateBound, σ, hσ, B] using hi
    · simpa [C, coordinateBound, σ, hσ, B] using S.ramified_coord_bound σ hσ x i
  · intro x _ y _ h
    apply Subtype.ext
    exact B.repr.injective (Finsupp.ext fun i => congrFun h i)

/-- The coordinate neighborhood is saturated for the quotient by the two central signs. -/
private theorem mem_splitNeighborhood_of_projective_eq {g h : SL(2, ℝ)}
    (hh : h ∈ S.splitNeighborhood)
    (heq : (QuotientGroup.mk g : PSL(2, ℝ)) = QuotientGroup.mk h) :
    g ∈ S.splitNeighborhood := by
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.1 heq.symm with hgh | hgh
  · simpa [hgh] using hh
  · intro i
    simpa [hgh, Matrix.SpecialLinearGroup.coe_neg] using hh i

/-- The projective norm-one image of an order over the ring of integers of a totally real
number field is discrete when the quaternion algebra splits at exactly one real place.
This is the discreteness assertion of Voight, Proposition 38.3.8. -/
theorem discreteTopology_normOneImage [NumberField k] [NumberField.IsTotallyReal k]
    [alg : Algebra (𝓞 k) ℍ[k,a,b]]
    [@IsScalarTower (𝓞 k) k ℍ[k,a,b] _ _ alg.toSMul]
    {Λ : Subalgebra (𝓞 k) ℍ[k,a,b]} (hΛ : IntegralOrder.IsOrder k Λ) :
    DiscreteTopology (S.normOneImage hΛ) := by
  let O := StarOrder.ofSubalgebra Λ hΛ fun _ hx => hΛ.star_mem hx
  let q : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' _
  let f := (q.comp S.unitaryToSpecialLinear).comp O.unitarySubgroup.subtype
  let W := q '' S.splitNeighborhood
  have hW : W ∈ 𝓝 1 := by
    apply IsOpen.mem_nhds
      (QuotientGroup.isOpenMap_coe S.splitNeighborhood S.isOpen_splitNeighborhood)
    exact ⟨1, S.one_mem_splitNeighborhood, map_one q⟩
  have hfin : (f ⁻¹' W).Finite := by
    refine Set.Finite.of_injOn (f := Subtype.val) (t := {x : unitary ℍ[k,a,b] |
      (x : ℍ[k,a,b]) ∈ Λ ∧ S.unitaryToSpecialLinear x ∈ S.splitNeighborhood}) ?_
      Subtype.val_injective.injOn (S.finite_unitary_preimage hΛ)
    rintro x ⟨g, hg, heq⟩
    refine ⟨?_, S.mem_splitNeighborhood_of_projective_eq hg heq.symm⟩
    exact StarOrder.mem_ofSubalgebra.mp ((StarOrder.mem_unitarySubgroup O).mp x.property)
  have hrange : f.range = S.normOneImage hΛ := by
    rw [normOneImage_def, MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← hrange]
  exact f.discreteTopology_range_of_finite_preimage hW hfin

end TauCeti.RealSplitting
