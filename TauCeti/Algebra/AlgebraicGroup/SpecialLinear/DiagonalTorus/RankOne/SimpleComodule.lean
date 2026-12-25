/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.PowerComodule
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Simple representations of the normalizer of the diagonal torus of `SL₂`

Let `T` be the diagonal torus of `SL₂` over a field `k`, and `N(T)` its scheme normalizer. This file
classifies the simple rational representations of `N(T)`, that is, the simple comodules over its
coordinate ring, in every characteristic. They are

* the trivial character and the sign character, of weight `0`, which coincide exactly in
  characteristic two;
* for each `n ≥ 1` the two-dimensional representation `W_n` on which a matrix `[[a, b], [c, d]]`
  acts by `[[aⁿ, bⁿ], [cⁿ, dⁿ]]`, with weights `n` and `-n`.

In particular every simple representation has exactly one weight `n ≥ 0`, its highest weight, and
every `n ≥ 0` occurs. Simple representations with the same highest weight are isomorphic if `k` has
characteristic two. In every other characteristic the two characters are different simple
representations of highest weight `0` (`torusNormalizer_forall_exists_hom_bijective_iff`).

## The argument

The Weyl point `w = [[0, -1], [1, 0]]` satisfies `w diag(t, t⁻¹) = diag(t⁻¹, t) w`, so it exchanges
the weights `n` and `-n`, and `w² = diag(-1, -1)` acts on weight `n` by `(-1)ⁿ`. A function on
`N(T)` is determined by its values on `T` and on `T w`. Comparing these values gives the coaction of
a vector `v` of weight `n`: it is `v ⊗ aⁿ + w v ⊗ cⁿ` for `n ≥ 1`, and `v ⊗ a d - w v ⊗ b c` for
`n = 0`. So a vector of weight `n ≥ 1` in a representation `V` is the same as a morphism `W_n → V`,
and a vector `v` of weight `0` spans a trivial or a sign character if `w v = v` or `w v = -v`.

## Main declarations

All of the following are in the namespace `TauCeti.SpecialLinear`.

* `map_torusNormalizerWeylPoint_cocharacterWeightSpace`: the Weyl point acts by inversion on the
  weights.
* `torusNormalizer_coact_of_mem_cocharacterWeightSpace`: the coaction on vectors of weight `n ≥ 1`.
* `powerRepresentationLift`: the morphism `W_n → V` given by a vector of weight `n`.
* `powerRepresentation_hom_ext`: a morphism out of `W_n` is determined by that vector.
* `isSimpleOrder_powerRepresentation`: `W_n` is simple.
* `torusNormalizer_exists_hom_bijective_of_isSimpleOrder`: the classification.
* `torusNormalizer_existsUnique_cocharacterWeightSpace_ne_bot`: a simple representation has a single
  highest weight.
* `torusNormalizer_exists_hom_bijective_of_ne_bot`: simple representations with the same highest
  weight are isomorphic if it is positive or the characteristic is two.
* `torusNormalizer_forall_exists_hom_bijective_iff`: highest weights separate the simple
  representations exactly in characteristic two.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VI.11.2.
* J. S. Milne, *Algebraic Groups* (2017), §4 and Example 21.2.
-/

public section

open CategoryTheory WithConv Matrix Module
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u v w

variable {k : Type u} [Field k]

/-! ### The Weyl point and the torus -/

section Points

variable {A : Type w} [CommRing A] [Algebra k A]

/-- The Weyl point sends the coordinate matrix to `[[0, -1], [1, 0]]`, over every algebra. -/
private theorem mapValue_torusNormalizerWeylPoint_torusNormalizerMatrix (i j : Fin 2) :
    (AlgHom.mapValue (Algebra.ofId k A) (torusNormalizerWeylPoint k)).ofConv
      (torusNormalizerMatrix k i j) = !![0, -1; 1, 0] i j := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    torusNormalizerWeylPoint_torusNormalizerMatrix]
  fin_cases i <;> fin_cases j <;> simp

/-- **The Weyl point acts on the diagonal torus by inversion**:
`w diag(s, s⁻¹) = diag(s⁻¹, s) w`. -/
theorem torusNormalizerWeylPoint_mul_pointsHom (s : Aˣ) :
    AlgHom.mapValue (Algebra.ofId k A) (torusNormalizerWeylPoint k) *
        Cocharacter.pointsHom A (torusNormalizerCocharacter k) s =
      Cocharacter.pointsHom A (torusNormalizerCocharacter k) s⁻¹ *
        AlgHom.mapValue (Algebra.ofId k A) (torusNormalizerWeylPoint k) := by
  refine torusNormalizer_point_ext fun i j ↦ ?_
  simp only [mul_apply_torusNormalizerMatrix, Fin.sum_univ_two,
    pointsHom_torusNormalizerCocharacter_torusNormalizerMatrix,
    mapValue_torusNormalizerWeylPoint_torusNormalizerMatrix]
  fin_cases i <;> fin_cases j <;> simp

end Points

/-- The square of the Weyl point is `diag(-1, -1)`. -/
theorem torusNormalizerWeylPoint_mul_self :
    torusNormalizerWeylPoint k * torusNormalizerWeylPoint k =
      Cocharacter.pointsHom k (torusNormalizerCocharacter k) (-1) := by
  refine torusNormalizer_point_ext fun i j ↦ ?_
  simp only [mul_apply_torusNormalizerMatrix, Fin.sum_univ_two,
    pointsHom_torusNormalizerCocharacter_torusNormalizerMatrix,
    torusNormalizerWeylPoint_torusNormalizerMatrix]
  fin_cases i <;> fin_cases j <;> simp

/-! ### The coaction on weight vectors -/

section Coaction

variable {V : Type v} [AddCommGroup V] [Module k V] [Comodule k (torusNormalizer k) V]
  {n : ℤ} {v : V}

/-- The generic antidiagonal point `diag(T, T⁻¹) w` acts on a vector `v` of weight `n` by
`v ↦ T⁻ⁿ w v`. -/
theorem endOfPoint_torusNormalizerAntidiagonal
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (torusNormalizerAntidiagonal k).ofConv (1 ⊗ₜ[k] v) =
      LaurentPolynomial.T (-n) ⊗ₜ[k]
        Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v := by
  have h := torusNormalizerWeylPoint_mul_pointsHom (k := k) (LaurentPolynomial.genericUnit k)⁻¹
  rw [inv_inv] at h
  rw [torusNormalizerAntidiagonal_eq_mul, Cocharacter.genericPoint_eq_pointsHom, ← h,
    Comodule.endOfPoint_convMul, LinearMap.comp_apply,
    BialgHom.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace _ _ _ hv,
    Comodule.endOfPoint_mapValue_algebraOfId_tmul, one_mul, _root_.inv_zpow',
    LaurentPolynomial.genericUnit_zpow_val]

/-- **The Weyl point acts by inversion on the weights of the torus**: it sends a vector of weight
`n` to a vector of weight `-n`. -/
theorem basePointsRepresentation_torusNormalizerWeylPoint_mem
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V n) :
    Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v ∈
      (torusNormalizerCocharacter k).cocharacterWeightSpace V (-n) := by
  rw [BialgHom.mem_cocharacterWeightSpace_iff_endOfPoint,
    ← endOfPoint_torusNormalizerAntidiagonal hv, torusNormalizerAntidiagonal_eq_mul,
    Comodule.endOfPoint_convMul, LinearMap.comp_apply,
    Comodule.endOfPoint_mapValue_algebraOfId_tmul, BialgHom.genericPoint_self, ofConv_toConv]

/-- The square of the Weyl point acts on a vector of weight `n` by `(-1)ⁿ`. -/
theorem basePointsRepresentation_torusNormalizerWeylPoint_apply_apply
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V n) :
    Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k)
      (Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v) =
        (((-1) ^ n : kˣ) : k) • v := by
  rw [← mul_apply_eq_comp, ← map_mul, torusNormalizerWeylPoint_mul_self,
    BialgHom.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace _ _ hv]

variable (k V n) in
/-- **The Weyl point carries the weight space of weight `n` onto that of weight `-n`.** -/
theorem map_torusNormalizerWeylPoint_cocharacterWeightSpace :
    ((torusNormalizerCocharacter k).cocharacterWeightSpace V n).map
        (Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k)) =
      (torusNormalizerCocharacter k).cocharacterWeightSpace V (-n) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun v hv ↦
    basePointsRepresentation_torusNormalizerWeylPoint_mem hv) fun v hv ↦ ?_
  have hw := basePointsRepresentation_torusNormalizerWeylPoint_mem hv
  rw [neg_neg] at hw
  refine ⟨((-1 : kˣ) ^ n : kˣ) • Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v,
    Submodule.smul_mem _ _ hw, ?_⟩
  rw [Units.smul_def, map_smul, basePointsRepresentation_torusNormalizerWeylPoint_apply_apply hv,
    smul_smul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_smul]

variable (k V) in
/-- Every nonzero representation of the normalizer of the diagonal torus has a nonzero vector of
nonnegative weight. -/
theorem torusNormalizer_exists_mem_cocharacterWeightSpace_ne_zero [Nontrivial V] :
    ∃ n : ℕ, ∃ v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V n, v ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨m, hm, -⟩ := (torusNormalizerCocharacter
    k).exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration hu
  have hv := (torusNormalizerCocharacter k).cocharacterWeightProj_mem m u
  refine ⟨m.natAbs, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · exact ⟨_, h ▸ hv, hm⟩
  · refine ⟨_, ?_, (map_ne_zero_iff _ (Representation.apply_bijective
      (Comodule.basePointsRepresentation V) (torusNormalizerWeylPoint k)).injective).mpr hm⟩
    have hw := basePointsRepresentation_torusNormalizerWeylPoint_mem hv
    rwa [neg_eq_iff_eq_neg.mpr h] at hw

/-- The coaction of a vector `v` of weight `n` is the only element of `V ⊗ O(N(T))` with value
`v ⊗ Tⁿ` at the generic diagonal point and value `w v ⊗ T⁻ⁿ` at the generic antidiagonal point. -/
theorem torusNormalizer_coact_eq_of_mem_cocharacterWeightSpace
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V n)
    {z : V ⊗[k] torusNormalizer k}
    (h : (torusNormalizerCocharacter k).toLinearMap.lTensor V z = v ⊗ₜ LaurentPolynomial.T n)
    (h' : (torusNormalizerAntidiagonal k).ofConv.toLinearMap.lTensor V z =
      Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v ⊗ₜ
        LaurentPolynomial.T (-n)) :
    Comodule.coact (R := k) (C := torusNormalizer k) v = z := by
  have hinj : Function.Injective ((torusNormalizerCocharacter k).toLinearMap.prod
      (torusNormalizerAntidiagonal k).ofConv.toLinearMap) := fun x y hxy ↦
    eq_of_torusNormalizerCocharacter_eq (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  refine (TensorProduct.prod_lTensor_injective_iff _ _).mpr
    (Module.Flat.lTensor_preserves_injective_linearMap (M := V) _ hinj) (Prod.ext ?_ ?_)
  · exact ((BialgHom.mem_cocharacterWeightSpace _).mp hv).trans h.symm
  · refine ((TensorProduct.comm k V _).injective ?_).trans h'.symm
    have hq := endOfPoint_torusNormalizerAntidiagonal hv
    rwa [Comodule.endOfPoint_tmul, one_smul] at hq

/-- The coaction of a vector `v` of weight `n ≥ 1` is `v ⊗ aⁿ + w v ⊗ cⁿ`. -/
theorem torusNormalizer_coact_of_mem_cocharacterWeightSpace {n : ℕ} (hn : n ≠ 0)
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V n) :
    Comodule.coact (R := k) (C := torusNormalizer k) v =
      v ⊗ₜ[k] (torusNormalizerMatrix k 0 0 ^ n) +
        Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v ⊗ₜ[k]
          (torusNormalizerMatrix k 1 0 ^ n) := by
  refine torusNormalizer_coact_eq_of_mem_cocharacterWeightSpace hv ?_ ?_
  · simp [zero_pow hn, LaurentPolynomial.T_pow]
  · simp [zero_pow hn, LaurentPolynomial.T_pow]

/-- The coaction of a vector `v` of weight `-n`, for `n ≥ 1`, is `(-1)ⁿ w v ⊗ bⁿ + v ⊗ dⁿ`. -/
theorem torusNormalizer_coact_of_mem_cocharacterWeightSpace_neg {n : ℕ} (hn : n ≠ 0)
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V (-n)) :
    Comodule.coact (R := k) (C := torusNormalizer k) v =
      ((-1 : k) ^ n • Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v) ⊗ₜ[k]
          (torusNormalizerMatrix k 0 1 ^ n) + v ⊗ₜ[k] (torusNormalizerMatrix k 1 1 ^ n) := by
  refine torusNormalizer_coact_eq_of_mem_cocharacterWeightSpace hv ?_ ?_
  · simp [zero_pow hn, LaurentPolynomial.T_pow]
  · have hT : (-LaurentPolynomial.T 1 : LaurentPolynomial k) ^ n =
        (-1 : k) ^ n • LaurentPolynomial.T n := by
      rw [← neg_one_smul k, smul_pow, LaurentPolynomial.T_pow, mul_one]
    simp [zero_pow hn, hT, TensorProduct.smul_tmul', smul_smul, ← mul_pow]

/-- The coaction of a vector `v` of weight `0` is `v ⊗ a d - w v ⊗ b c`. -/
theorem torusNormalizer_coact_of_mem_cocharacterWeightSpace_zero
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V 0) :
    Comodule.coact (R := k) (C := torusNormalizer k) v =
      v ⊗ₜ[k] (torusNormalizerMatrix k 0 0 * torusNormalizerMatrix k 1 1) -
        Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v ⊗ₜ[k]
          (torusNormalizerMatrix k 0 1 * torusNormalizerMatrix k 1 0) := by
  have hT : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : LaurentPolynomial k) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  refine torusNormalizer_coact_eq_of_mem_cocharacterWeightSpace hv ?_ ?_
  · simp [-LaurentPolynomial.T_mul, hT]
  · simp [-LaurentPolynomial.T_mul, hT, TensorProduct.tmul_neg]

/-! ### Morphisms out of the power representations -/

/-- **The morphism `W_n → V` given by a vector `v` of weight `n`.** It sends the first basis vector
of `W_n` to `v` and the second to `w v`, for the Weyl point `w`. -/
noncomputable def powerRepresentationLift (n : ℕ+) (v : V)
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V (n : ℕ)) :
    Comodule.Hom k (torusNormalizer k) (powerRepresentation k n) V where
  toLinearMap := (powerRepresentationBasis k n).constr k
    ![v, Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v]
  map_coact := by
    refine (powerRepresentationBasis k n).ext fun j ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coact_powerRepresentationBasis,
      Basis.constr_basis]
    fin_cases j
    · simp [torusNormalizer_coact_of_mem_cocharacterWeightSpace n.ne_zero hv]
    · have hw := basePointsRepresentation_torusNormalizerWeylPoint_mem hv
      simp [torusNormalizer_coact_of_mem_cocharacterWeightSpace_neg n.ne_zero hw,
        basePointsRepresentation_torusNormalizerWeylPoint_apply_apply hv, smul_smul, ← mul_pow]

/-- The morphism `W_n → V` given by `v` sends the first basis vector to `v`. -/
@[simp]
theorem powerRepresentationLift_basis_zero (n : ℕ+) (v : V)
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V (n : ℕ)) :
    powerRepresentationLift n v hv (powerRepresentationBasis k n 0) = v :=
  (powerRepresentationBasis k n).constr_basis k _ 0

/-- The morphism `W_n → V` given by `v` sends the second basis vector to `w v`. -/
@[simp]
theorem powerRepresentationLift_basis_one (n : ℕ+) (v : V)
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace V (n : ℕ)) :
    powerRepresentationLift n v hv (powerRepresentationBasis k n 1) =
      Comodule.basePointsRepresentation V (torusNormalizerWeylPoint k) v :=
  (powerRepresentationBasis k n).constr_basis k _ 1

end Coaction

/-- The Weyl point sends the first basis vector of `W_n` to the second. -/
@[simp]
theorem basePointsRepresentation_powerRepresentationBasis_zero (n : ℕ+) :
    Comodule.basePointsRepresentation (powerRepresentation k n) (torusNormalizerWeylPoint k)
      (powerRepresentationBasis k n 0) = powerRepresentationBasis k n 1 := by
  rw [Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul,
    coact_powerRepresentationBasis]
  simp [Fin.sum_univ_two, zero_pow n.ne_zero]

/-- The Weyl point sends the second basis vector of `W_n` to `(-1)ⁿ` times the first. -/
@[simp]
theorem basePointsRepresentation_powerRepresentationBasis_one (n : ℕ+) :
    Comodule.basePointsRepresentation (powerRepresentation k n) (torusNormalizerWeylPoint k)
      (powerRepresentationBasis k n 1) = (-1 : k) ^ (n : ℕ) • powerRepresentationBasis k n 0 := by
  rw [Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul,
    coact_powerRepresentationBasis]
  simp [Fin.sum_univ_two, zero_pow n.ne_zero]

/-- A morphism out of `W_n` is determined by its value on the first basis vector. -/
theorem powerRepresentation_hom_ext {V : Type v} [AddCommMonoid V] [Module k V]
    [Comodule k (torusNormalizer k) V] {n : ℕ+}
    {f g : Comodule.Hom k (torusNormalizer k) (powerRepresentation k n) V}
    (h : f (powerRepresentationBasis k n 0) = g (powerRepresentationBasis k n 0)) : f = g := by
  refine Comodule.Hom.toLinearMap_injective ((powerRepresentationBasis k n).ext
    (Fin.forall_fin_two.mpr ⟨h, ?_⟩))
  rw [← basePointsRepresentation_powerRepresentationBasis_zero, Comodule.Hom.coe_toLinearMap,
    Comodule.Hom.coe_toLinearMap, Comodule.Hom.map_basePointsRepresentation,
    Comodule.Hom.map_basePointsRepresentation, h]

/-! ### Simplicity -/

/-- **The representation `W_n` is simple**, for every `n ≥ 1` and over every field. -/
instance isSimpleOrder_powerRepresentation (n : ℕ+) :
    IsSimpleOrder (Subcomodule k (torusNormalizer k) (powerRepresentation k n)) := by
  let b := powerRepresentationBasis k n
  have : Nontrivial (Subcomodule k (torusNormalizer k) (powerRepresentation k n)) :=
    Subcomodule.nontrivial_iff.mpr ⟨b 0, 0, b.ne_zero 0⟩
  refine ⟨fun N ↦ or_iff_not_imp_left.mpr fun hN ↦ ?_⟩
  -- A nonzero subrepresentation contains a nonzero vector `p` of nonnegative weight `m`.
  obtain ⟨m, p, hpN, hp0, hp⟩ : ∃ m : ℕ, ∃ p ∈ N, p ≠ 0 ∧
      p ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace (powerRepresentation k n) m := by
    obtain ⟨q, hqN, hq0⟩ := Subcomodule.ne_bot_iff.mp hN
    have : Nontrivial N := ⟨⟨q, hqN⟩, 0, fun h ↦ hq0 (congrArg Subtype.val h)⟩
    obtain ⟨m, v, hv, hv0⟩ := torusNormalizer_exists_mem_cocharacterWeightSpace_ne_zero k N
    have hv' := BialgHom.map_mem_cocharacterWeightSpace _ N.subtype hv
    rw [Subcomodule.subtype_apply] at hv'
    exact ⟨m, v, v.property, fun h ↦ hv0 (Subtype.ext h), hv'⟩
  -- The only such weight is `n`, and its weight space is the line spanned by `b 0`.
  have hfin := finrank_cocharacterWeightSpace_powerRepresentation (k := k) n m
  have hm : m = n := by
    by_contra h
    rw [Int.natAbs_natCast, ite_eq_right h, Submodule.finrank_eq_zero] at hfin
    exact hp0 ((Submodule.eq_bot_iff _).mp hfin p hp)
  subst hm
  rw [Int.natAbs_natCast, ite_eq_left rfl] at hfin
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨p, hp⟩ : (torusNormalizerCocharacter
    k).cocharacterWeightSpace (powerRepresentation k n) (n : ℕ))
      fun h ↦ hp0 (congrArg Subtype.val h)).mp hfin
        ⟨b 0, powerRepresentationBasis_mem_cocharacterWeightSpace n 0⟩
  have h0 : b 0 ∈ N := by
    have hc' : c • p = b 0 := congrArg Subtype.val hc
    exact hc' ▸ SMulMemClass.smul_mem c hpN
  -- The Weyl point sends `b 0` to `b 1`.
  have h1 := Comodule.basePointsRepresentation_mem N (torusNormalizerWeylPoint k) h0
  rw [basePointsRepresentation_powerRepresentationBasis_zero] at h1
  refine Subcomodule.toSubmodule_eq_top.mp (top_unique ?_)
  rw [← b.span_eq, Submodule.span_le]
  exact Set.range_subset_iff.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

section Classification

variable {L : Type v} [AddCommGroup L] [Module k L] [Comodule k (torusNormalizer k) L]
  [IsSimpleOrder (Subcomodule k (torusNormalizer k) L)]

/-- A nonzero vector of weight `n ≥ 1` in a simple representation `L` of the normalizer of the
diagonal torus gives an isomorphism from `W_n` to `L`. -/
theorem powerRepresentationLift_bijective (n : ℕ+) {v : L} (hv0 : v ≠ 0)
    (hv : v ∈ (torusNormalizerCocharacter k).cocharacterWeightSpace L (n : ℕ)) :
    Function.Bijective (powerRepresentationLift n v hv) :=
  Comodule.Hom.bijective_of_ne_zero fun h ↦ hv0 <| by
    rw [← powerRepresentationLift_basis_zero n v hv, h, Comodule.Hom.zero_apply]

variable (L) in
/-- **The simple representations of the normalizer of the diagonal torus of `SL₂`.** Over every
field, a simple representation of `N(T)` is isomorphic to the trivial character, to the sign
character or to the two-dimensional representation `W_n` for some `n ≥ 1`. -/
theorem torusNormalizer_exists_hom_bijective_of_isSimpleOrder :
    (∃ f : Comodule.Hom k (torusNormalizer k)
        (1 : GroupLike k (torusNormalizer k)).line L, Function.Bijective f) ∨
      (∃ f : Comodule.Hom k (torusNormalizer k) (torusNormalizerSign k).line L,
        Function.Bijective f) ∨
      ∃ (n : ℕ+) (f : Comodule.Hom k (torusNormalizer k) (powerRepresentation k n) L),
        Function.Bijective f := by
  have := Comodule.nontrivial_of_isSimpleOrder k (torusNormalizer k) L
  obtain ⟨n, v, hv, hv0⟩ := torusNormalizer_exists_mem_cocharacterWeightSpace_ne_zero k L
  by_cases hn : n = 0
  swap
  · lift n to ℕ+ using Nat.pos_of_ne_zero hn
    exact .inr (.inr ⟨n, _, powerRepresentationLift_bijective n hv0 hv⟩)
  subst hn
  -- A nonzero morphism from a line is an isomorphism.
  have hline (g : GroupLike k (torusNormalizer k)) (x : L) (hx0 : x ≠ 0)
      (hx : Comodule.coact (R := k) (C := torusNormalizer k) x = x ⊗ₜ (g : torusNormalizer k)) :
      ∃ f : Comodule.Hom k (torusNormalizer k) g.line L, Function.Bijective f := by
    refine ⟨g.lineHom x hx, Comodule.Hom.bijective_of_ne_zero fun h ↦ hx0 ?_⟩
    rw [← one_smul k x, ← g.lineHom_apply x hx, h]
    exact Comodule.Hom.zero_apply _
  rw [Nat.cast_zero] at hv
  have hwv := basePointsRepresentation_torusNormalizerWeylPoint_mem hv
  have hww := basePointsRepresentation_torusNormalizerWeylPoint_apply_apply hv
  rw [neg_zero] at hwv
  rw [zpow_zero, Units.val_one, one_smul] at hww
  -- If `w v = -v` then `v` spans the sign character; otherwise `v + w v` is a fixed vector.
  by_cases hs : v + Comodule.basePointsRepresentation L (torusNormalizerWeylPoint k) v = 0
  · refine .inr (.inl (hline _ v hv0 ?_))
    rw [torusNormalizer_coact_of_mem_cocharacterWeightSpace_zero hv, coe_torusNormalizerSign,
      TensorProduct.tmul_add, eq_neg_of_add_eq_zero_right hs, TensorProduct.neg_tmul,
      sub_neg_eq_add]
  · refine .inl (hline 1 _ hs ?_)
    rw [torusNormalizer_coact_of_mem_cocharacterWeightSpace_zero (add_mem hv hwv), map_add, hww,
      add_comm (Comodule.basePointsRepresentation L _ v) v, ← TensorProduct.tmul_sub,
      torusNormalizerMatrix_det, GroupLike.val_one]

/-! ### Highest weights -/

variable (L) in
/-- **The weights of a simple representation of the normalizer of the diagonal torus of `SL₂`** are
`n` and `-n` for a natural number `n`. -/
theorem torusNormalizer_exists_forall_cocharacterWeightSpace_ne_bot_iff :
    ∃ n : ℕ, ∀ m : ℤ,
      (torusNormalizerCocharacter k).cocharacterWeightSpace L m ≠ ⊥ ↔ m.natAbs = n := by
  rcases torusNormalizer_exists_hom_bijective_of_isSimpleOrder (k := k) L with
    ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨n, f, hf⟩
  · have : Nontrivial (1 : GroupLike k (torusNormalizer k)).line :=
      inferInstanceAs (Nontrivial k)
    refine ⟨0, fun m ↦ ?_⟩
    rw [Ne, ← BialgHom.cocharacterWeightSpace_eq_bot_iff_of_bijective _ f hf,
      cocharacterWeightSpace_one_line]
    simp
  · have : Nontrivial (torusNormalizerSign k).line := inferInstanceAs (Nontrivial k)
    refine ⟨0, fun m ↦ ?_⟩
    rw [Ne, ← BialgHom.cocharacterWeightSpace_eq_bot_iff_of_bijective _ f hf,
      cocharacterWeightSpace_torusNormalizerSign_line]
    simp
  · refine ⟨n, fun m ↦ ?_⟩
    rw [Ne, ← BialgHom.cocharacterWeightSpace_eq_bot_iff_of_bijective _ f hf,
      ← Submodule.finrank_eq_zero, finrank_cocharacterWeightSpace_powerRepresentation]
    simp

variable (L) in
/-- **A simple representation of the normalizer of the diagonal torus of `SL₂` has a single
highest weight**: exactly one natural number is a weight of it. -/
theorem torusNormalizer_existsUnique_cocharacterWeightSpace_ne_bot :
    ∃! n : ℕ, (torusNormalizerCocharacter k).cocharacterWeightSpace L n ≠ ⊥ := by
  obtain ⟨n, hn⟩ := torusNormalizer_exists_forall_cocharacterWeightSpace_ne_bot_iff (k := k) L
  exact ⟨n, (hn n).mpr (Int.natAbs_natCast n), fun m hm ↦ by simpa using (hn m).mp hm⟩

/-- The representations `W_m` and `W_n` are isomorphic exactly when `m = n`. -/
theorem exists_hom_powerRepresentation_bijective_iff {m n : ℕ+} :
    (∃ f : Comodule.Hom k (torusNormalizer k) (powerRepresentation k m) (powerRepresentation k n),
      Function.Bijective f) ↔ m = n := by
  constructor
  · rintro ⟨f, hf⟩
    have h := (torusNormalizerCocharacter k).cocharacterWeightSpace_eq_bot_iff_of_bijective f hf m
    rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero,
      finrank_cocharacterWeightSpace_powerRepresentation,
      finrank_cocharacterWeightSpace_powerRepresentation, Int.natAbs_natCast] at h
    simpa using h
  · rintro rfl
    exact ⟨Comodule.Hom.id _ _ _, Function.bijective_id⟩

/-- A simple representation of the normalizer of the diagonal torus of `SL₂` with a nonzero vector
fixed by the torus is isomorphic to the trivial character or to the sign character. -/
theorem torusNormalizer_exists_hom_line_bijective
    (hL : (torusNormalizerCocharacter k).cocharacterWeightSpace L 0 ≠ ⊥) :
    (∃ f : Comodule.Hom k (torusNormalizer k)
        (1 : GroupLike k (torusNormalizer k)).line L, Function.Bijective f) ∨
      ∃ f : Comodule.Hom k (torusNormalizer k) (torusNormalizerSign k).line L,
        Function.Bijective f := by
  rcases torusNormalizer_exists_hom_bijective_of_isSimpleOrder (k := k) L with h | h | ⟨n, f, hf⟩
  · exact .inl h
  · exact .inr h
  · rw [Ne, ← BialgHom.cocharacterWeightSpace_eq_bot_iff_of_bijective _ f hf,
      ← Submodule.finrank_eq_zero, finrank_cocharacterWeightSpace_powerRepresentation] at hL
    simp [n.ne_zero.symm] at hL

/-- **Simple representations with the same highest weight.** Two simple representations of the
normalizer of the diagonal torus of `SL₂` with a common weight `n ≥ 0` are isomorphic if `n` is
positive or the characteristic is two. -/
theorem torusNormalizer_exists_hom_bijective_of_ne_bot {L' : Type w} [AddCommGroup L']
    [Module k L'] [Comodule k (torusNormalizer k) L']
    [IsSimpleOrder (Subcomodule k (torusNormalizer k) L')] {n : ℕ} (hn : n ≠ 0 ∨ (2 : k) = 0)
    (hL : (torusNormalizerCocharacter k).cocharacterWeightSpace L n ≠ ⊥)
    (hL' : (torusNormalizerCocharacter k).cocharacterWeightSpace L' n ≠ ⊥) :
    ∃ f : Comodule.Hom k (torusNormalizer k) L L', Function.Bijective f := by
  -- It is enough to have isomorphisms from one representation to both.
  suffices h : ∃ (M : FGComoduleCat.{u, u, u} k (torusNormalizer k))
      (f : Comodule.Hom k (torusNormalizer k) M L) (g : Comodule.Hom k (torusNormalizer k) M L'),
        Function.Bijective f ∧ Function.Bijective g by
    obtain ⟨M, f, g, hf, hg⟩ := h
    exact ⟨g.comp (f.inverse hf), hg.comp (f.inverse_bijective hf)⟩
  by_cases h0 : n = 0
  · subst h0
    have hsign : torusNormalizerSign k = 1 :=
      torusNormalizerSign_eq_one_iff.mpr (hn.resolve_left (· rfl))
    have h := torusNormalizer_exists_hom_line_bijective hL
    have h' := torusNormalizer_exists_hom_line_bijective hL'
    rw [hsign, or_self] at h h'
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := h'
    exact ⟨_, f, g, hf, hg⟩
  · lift n to ℕ+ using Nat.pos_of_ne_zero h0
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hL
    obtain ⟨v', hv', hv0'⟩ := (Submodule.ne_bot_iff _).mp hL'
    exact ⟨_, _, _, powerRepresentationLift_bijective n hv0 hv,
      powerRepresentationLift_bijective n hv0' hv'⟩

end Classification

/-- **The trivial and the sign character are isomorphic exactly in characteristic two.** -/
theorem exists_hom_one_line_torusNormalizerSign_line_bijective_iff :
    (∃ f : Comodule.Hom k (torusNormalizer k) (1 : GroupLike k (torusNormalizer k)).line
      (torusNormalizerSign k).line, Function.Bijective f) ↔ (2 : k) = 0 := by
  rw [GroupLike.exists_hom_line_bijective_iff, eq_comm, torusNormalizerSign_eq_one_iff]

/-- **Highest weights separate the simple representations of the normalizer of the diagonal torus of
`SL₂` exactly in characteristic two.** In every other characteristic the trivial and the sign
character are different simple representations with highest weight `0`. -/
theorem torusNormalizer_forall_exists_hom_bijective_iff :
    (∀ (L L' : FGComoduleCat.{u, u, u} k (torusNormalizer k))
      [IsSimpleOrder (Subcomodule k (torusNormalizer k) L)]
      [IsSimpleOrder (Subcomodule k (torusNormalizer k) L')] (n : ℕ),
        (torusNormalizerCocharacter k).cocharacterWeightSpace L n ≠ ⊥ →
        (torusNormalizerCocharacter k).cocharacterWeightSpace L' n ≠ ⊥ →
          ∃ f : Comodule.Hom k (torusNormalizer k) L L', Function.Bijective f) ↔ (2 : k) = 0 := by
  refine ⟨fun h ↦ ?_, fun h2 L L' _ _ n hL hL' ↦
    torusNormalizer_exists_hom_bijective_of_ne_bot (.inr h2) hL hL'⟩
  have h0 : (1 : k) ≠ 0 := one_ne_zero
  refine exists_hom_one_line_torusNormalizerSign_line_bijective_iff.mp (h _ _ 0 ?_ ?_)
  · rw [Nat.cast_zero, cocharacterWeightSpace_one_line, ite_eq_left rfl]
    exact (Submodule.ne_bot_iff _).mpr ⟨(1 : k), Submodule.mem_top, h0⟩
  · rw [Nat.cast_zero, cocharacterWeightSpace_torusNormalizerSign_line, ite_eq_left rfl]
    exact (Submodule.ne_bot_iff _).mpr ⟨(1 : k), Submodule.mem_top, h0⟩

end TauCeti.SpecialLinear
