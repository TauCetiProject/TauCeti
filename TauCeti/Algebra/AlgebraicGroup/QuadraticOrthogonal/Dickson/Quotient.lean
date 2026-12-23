/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SpecialOrthogonal
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Reflection
import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The quotient `O(q) / SO(q)` is `ℤ/2ℤ`

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, which is split over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`), with Dickson invariant `D_q : O(q) → ℤ/2ℤ`
(`TauCeti.QuadraticOrthogonal.dicksonMap`) and `SO(q) = ker D_q`. Nothing is assumed of `2`.

A reflection in a vector `v` for which `q(v)` is a unit has Dickson invariant `1`. The values of `q`
generate the unit ideal, so every point of `ℤ/2ℤ` with values in an `R`-algebra `A` is a value of
`D_q` over each member of a finite Zariski cover of `Spec A`: where the point is nontrivial, use the
reflection in a vector of invertible norm, and elsewhere the identity. No extension of the ring is
needed to split `q`. Hence `D_q` is an epimorphism of fppf sheaves, and it identifies the fppf
quotient `O(q) / SO(q)` with the constant group `ℤ/2ℤ`.

## Main definitions

* `TauCeti.QuadraticOrthogonal.dicksonFppfQuotientIso`: the isomorphism `O(q) / SO(q) ≅ ℤ/2ℤ` of
  group objects in fppf sheaves induced by `D_q`.

## Main results

* `TauCeti.QuadraticOrthogonal.dicksonMap_delta_reflectionOrthogonal`: reflections have Dickson
  invariant `1`.
* `TauCeti.QuadraticOrthogonal.exists_span_eq_top_and_forall_exists_comp_dicksonMap`: `D_q` is
  surjective for the Zariski topology.
* `TauCeti.QuadraticOrthogonal.dicksonMap_injective` and
  `TauCeti.QuadraticOrthogonal.comap_dicksonMap_surjective`: `D_q` is schematically dominant and
  surjective on the underlying spaces.
* `TauCeti.QuadraticOrthogonal.fppfQuotientProjection_comp_dicksonFppfQuotientIso_hom`: the
  isomorphism carries the quotient projection to `D_q`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the Dickson invariant and
  the special orthogonal group scheme of a nondegenerate quadratic space of even rank.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsFlatLocallySplit IsSplitting isFlatLocallySplit_iff isSplitting_iff
  baseChangeForm baseChangeForm_baseChangeForm baseChangeForm_algebraMap_comp)
open TauCeti.QuadraticMap (reflection reflection_apply reflectionOrthogonal
  coe_reflectionOrthogonal)
open scoped TensorProduct

namespace TauCeti.QuadraticOrthogonal

universe u w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

/-! ### Reflections -/

section Reflection

variable {R : Type u} [CommRing R] {n : ℕ} {q : QuadraticForm R (Fin (2 * n) → R)}
  {A : Type w} [CommRing A] [Algebra R A]

private theorem matrixLinearEquiv_eq_mulVec (P : GL (Fin (2 * n)) A) (x : Fin (2 * n) → A) :
    matrixLinearEquiv P x = (P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x := by
  simp

/-- The isometry from `q_A` to the split even form given by a splitting `P` of `q` over `A`. -/
private noncomputable def splittingIsometryEquiv {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    (baseChangeForm q A).IsometryEquiv (splitEvenForm A n) :=
  QuadraticMap.IsometryEquiv.trans
    { matrixLinearEquiv P with
      map_app' := fun x ↦ (congrArg _ (matrixLinearEquiv_eq_mulVec P x)).trans
        (isSplitting_iff.mp hP x) }
    (splitFormIsometryEquiv A n)

private theorem splittingIsometryEquiv_apply {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (x : Fin (2 * n) → A) : splittingIsometryEquiv hP x =
      splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) := by
  rw [← matrixLinearEquiv_eq_mulVec]
  rfl

private theorem splitPointsMulEquiv_splitConj_reflectionOrthogonal {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (v : Fin (2 * n) → A) [Invertible (baseChangeForm q A v)]
    [Invertible (splitEvenForm A n (splittingIsometryEquiv hP v))] :
    splitPointsMulEquiv R n A (splitConj hP ((pointsMulEquivOrthogonalGroup R (2 * n) q A).symm
        (reflectionOrthogonal (baseChangeForm q A) v))) =
      reflectionOrthogonal (splitEvenForm A n) (splittingIsometryEquiv hP v) := by
  set p := (pointsMulEquivOrthogonalGroup R (2 * n) q A).symm
    (reflectionOrthogonal (baseChangeForm q A) v)
  have hp (x : Fin (2 * n) → A) : ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
      Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x = reflection (baseChangeForm q A) v x := by
    rw [← pointsMulEquivOrthogonalGroup_apply, MulEquiv.apply_symm_apply, coe_reflectionOrthogonal]
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  obtain ⟨x, rfl⟩ : ∃ x, splittingIsometryEquiv hP x = w :=
    ⟨_, (splittingIsometryEquiv hP).apply_symm_apply w⟩
  rw [coe_reflectionOrthogonal, TauCeti.QuadraticMap.reflection_map_apply,
    QuadraticMap.IsometryEquiv.symm_apply_apply, splitPointsMulEquiv_apply,
    coe_pointsMulEquiv_splitConj, splittingIsometryEquiv_apply, splittingIsometryEquiv_apply,
    QuadraticMap.IsometryEquiv.symm_apply_apply, ← hp, Units.val_mul, Units.val_mul,
    mulVec_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.inv_mul, mul_one]

/-- Scalar extension of the point of `O(q)` given by a reflection. -/
private theorem mapValue_pointsMulEquivOrthogonalGroup_symm_reflectionOrthogonal {B : Type*}
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] (v : Fin (2 * n) → A)
    [Invertible (baseChangeForm q A v)] [Invertible (baseChangeForm q B (algebraMap A B ∘ v))] :
    AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) (IsScalarTower.toAlgHom R A B)
        ((pointsMulEquivOrthogonalGroup R (2 * n) q A).symm
          (reflectionOrthogonal (baseChangeForm q A) v)) =
      (pointsMulEquivOrthogonalGroup R (2 * n) q B).symm
        (reflectionOrthogonal (baseChangeForm q B) (algebraMap A B ∘ v)) := by
  set p := (pointsMulEquivOrthogonalGroup R (2 * n) q A).symm
    (reflectionOrthogonal (baseChangeForm q A) v)
  have hq (x : Fin (2 * n) → A) : baseChangeForm q B (algebraMap A B ∘ x) =
      algebraMap A B (baseChangeForm q A x) := by
    rw [← baseChangeForm_algebraMap_comp, baseChangeForm_baseChangeForm]
  have hpolar (x : Fin (2 * n) → A) :
      QuadraticMap.polar (baseChangeForm q B) (algebraMap A B ∘ v) (algebraMap A B ∘ x) =
        algebraMap A B (QuadraticMap.polar (baseChangeForm q A) v x) := by
    have hadd : algebraMap A B ∘ v + algebraMap A B ∘ x = algebraMap A B ∘ (v + x) := by
      ext i
      simp
    simp only [QuadraticMap.polar, hadd, hq, map_sub]
  have hinv : ⅟(baseChangeForm q B (algebraMap A B ∘ v)) =
      algebraMap A B (⅟(baseChangeForm q A v)) := by
    refine invOf_eq_right_inv ?_
    rw [hq, ← map_mul, mul_invOf_self, map_one]
  rw [MulEquiv.eq_symm_apply]
  refine Subtype.ext (LinearEquiv.toLinearMap_injective ((Pi.basisFun B _).ext fun i ↦ ?_))
  have hi : (Pi.single i 1 : Fin (2 * n) → B) = algebraMap A B ∘ Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, apply_ite (algebraMap A B)]
  rw [Pi.basisFun_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    pointsMulEquivOrthogonalGroup_apply, coe_pointsMulEquiv_mapValue, coe_reflectionOrthogonal, hi,
    reflection_apply, hpolar, hinv, ← map_mul]
  have hp : ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
      Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ Pi.single i 1 =
        reflection (baseChangeForm q A) v (Pi.single i 1) := by
    rw [← pointsMulEquivOrthogonalGroup_apply, MulEquiv.apply_symm_apply, coe_reflectionOrthogonal]
  funext j
  have h := congrArg (algebraMap A B) (congrFun hp j)
  rw [reflection_apply] at h
  refine (RingHom.map_mulVec (algebraMap A B) _ _ j).symm.trans (h.trans ?_)
  simp

variable [NeZero n]

/-- **Reflections have Dickson invariant `1`**: if `v` is a vector over an `R`-algebra `A` with
`q(v)` a unit, the point of `O(q)` given by the reflection `y ↦ y - (b_q(v, y) / q(v)) v` has
Dickson invariant `1`. Nothing is assumed of `2`: where `2 = 0` the reflection has determinant
`1`, but it does not lie in `SO(q)`. -/
theorem dicksonMap_delta_reflectionOrthogonal (hq : IsFlatLocallySplit q) (v : Fin (2 * n) → A)
    [Invertible (baseChangeForm q A v)] :
    ((pointsMulEquivOrthogonalGroup R (2 * n) q A).symm
        (reflectionOrthogonal (baseChangeForm q A) v)).ofConv
      ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) = 1 := by
  obtain ⟨S, _, _, P₀, _, hP₀⟩ := isFlatLocallySplit_iff.mp hq
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin (2 * n)) (A ⊗[R] S), IsSplitting q P :=
    ⟨_, hP₀.map Algebra.TensorProduct.includeRight⟩
  have hv : baseChangeForm q (A ⊗[R] S) (algebraMap A (A ⊗[R] S) ∘ v) =
      algebraMap A (A ⊗[R] S) (baseChangeForm q A v) := by
    rw [← baseChangeForm_algebraMap_comp, baseChangeForm_baseChangeForm]
  let _ : Invertible (baseChangeForm q (A ⊗[R] S) (algebraMap A (A ⊗[R] S) ∘ v)) :=
    (Invertible.map (algebraMap A (A ⊗[R] S)) (baseChangeForm q A v)).copy _ hv
  let _ : Invertible (splitEvenForm (A ⊗[R] S) n
      (splittingIsometryEquiv hP (algebraMap A (A ⊗[R] S) ∘ v))) :=
    Invertible.copy ‹_› _ ((splittingIsometryEquiv hP).map_app _)
  apply FaithfulSMul.algebraMap_injective A (A ⊗[R] S)
  have h := dicksonMap_delta_eq_splitEvenDickson hq hP
    ((pointsMulEquivOrthogonalGroup R (2 * n) q (A ⊗[R] S)).symm
      (reflectionOrthogonal (baseChangeForm q (A ⊗[R] S)) (algebraMap A (A ⊗[R] S) ∘ v)))
  rw [splitPointsMulEquiv_splitConj_reflectionOrthogonal,
    splitEvenDickson_reflectionOrthogonal,
    ← mapValue_pointsMulEquivOrthogonalGroup_symm_reflectionOrthogonal] at h
  rw [AlgHom.mapValue_apply] at h
  exact h.trans (map_one (algebraMap A (A ⊗[R] S))).symm

end Reflection

/-! ### Surjectivity of the Dickson invariant -/

section Surjective

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q)

include hq in
/-- **The values of a flat-locally split form of positive rank generate the unit ideal.** -/
private theorem span_range_eq_top : Ideal.span (Set.range q) = ⊤ := by
  obtain ⟨S, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp hq
  set I := Ideal.span (Set.range q)
  -- the values of `q_S` lie in `I S`, and the split form takes the value `1`
  have hmem (x : Fin (2 * n) → S) : baseChangeForm q S x ∈ I.map (algebraMap R S) := by
    simp only [_root_.QuadraticForm.baseChangeForm_apply, dotProduct, mulVec, Matrix.map_apply]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ ↦
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
        (_root_.QuadraticForm.coefficientMatrix_mem_span_range q (Pi.basisFun R _) i j)))
  have hn : 0 < n := Nat.pos_of_neZero n
  let k : Fin (2 * n) := ⟨0, by lia⟩
  let y : Fin (2 * n) → S := fun i ↦ if i = k ∨ i = k.rev then 1 else 0
  have hy : QuadraticForm.splitForm S (2 * n) y = 1 := by
    rw [TauCeti.QuadraticForm.splitForm_apply, Finset.sum_eq_single k]
    · simp [y, k, hn]
    · intro i _ hi
      split_ifs with h
      · have hi' : i ≠ k.rev := fun h' ↦ by
          have := congrArg Fin.val h'
          simp only [Fin.val_rev, k] at this
          lia
        simp [y, hi, hi']
      · rfl
    · exact fun h ↦ (h (Finset.mem_univ k)).elim
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I, Ideal.comap_eq_top_iff,
    Ideal.eq_top_iff_one, ← hy]
  have h := hmem ((P⁻¹ : GL (Fin (2 * n)) S) *ᵥ y)
  rwa [← isSplitting_iff.mp hP, mulVec_mulVec, Units.mul_inv, one_mulVec] at h

include hq in
/-- For `e` in `A`, the element `1 - e` and the elements `q(v) e` generate the unit ideal. -/
private theorem span_insert_range_mul_eq_top {A : Type u} [CommRing A] [Algebra R A] (e : A) :
    Ideal.span (insert (1 - e) (Set.range fun v ↦ baseChangeForm q A v * e)) = ⊤ := by
  set T : Set A := insert (1 - e) (Set.range fun v ↦ baseChangeForm q A v * e)
  have h1 : 1 - e ∈ Ideal.span T := Ideal.subset_span (Set.mem_insert _ _)
  have h2 (a : A) (ha : a ∈ Ideal.span (Set.range (baseChangeForm q A))) :
      a * e ∈ Ideal.span T := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨v, rfl⟩ := ha
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c ha
  rw [Ideal.eq_top_iff_one]
  have h := add_mem h1 (h2 1 (span_range_eq_top (hq.baseChangeForm A) ▸ Submodule.mem_top))
  rwa [one_mul, sub_add_cancel] at h

/-- **`D_q` is surjective for the Zariski topology**: a point `y` of `ℤ/2ℤ` with values in an
`R`-algebra `A` is a value of `D_q` over every member of some finite cover of `Spec A` by principal
open subsets. -/
theorem exists_span_eq_top_and_forall_exists_comp_dicksonMap {A : Type u} [CommRing A] [Algebra R A]
    (y : ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ f ∈ s,
      ∃ z : coordinateHopfAlgebra R (2 * n) q →ₐ[R] Localization.Away f,
        z.comp (dicksonMap hq).hom.toAlgHom =
          (IsScalarTower.toAlgHom R A (Localization.Away f)).comp y := by
  set e : A := y (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)
  set T : Set A := insert (1 - e) (Set.range fun v ↦ baseChangeForm q A v * e)
  have hT : Ideal.span T = ⊤ := span_insert_range_mul_eq_top hq e
  obtain ⟨s, hsT, hs⟩ := (Ideal.span_eq_top_iff_finite T).mp hT
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  have key (z : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R (Localization.Away f)))
      (hz : z.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
        algebraMap A (Localization.Away f) e) :
      ∃ z : coordinateHopfAlgebra R (2 * n) q →ₐ[R] Localization.Away f,
        z.comp (dicksonMap hq).hom.toAlgHom =
          (IsScalarTower.toAlgHom R A (Localization.Away f)).comp y :=
    ⟨z.ofConv, toConv_injective (ConstantGroup.zmodTwo_point_ext R hz)⟩
  have hunit : IsUnit (algebraMap A (Localization.Away f) f) :=
    IsLocalization.Away.algebraMap_isUnit f
  have he : e * e = e :=
    ((ConstantGroup.isIdempotentElem_delta R (Multiplicative (ZMod 2)) τ).map y).eq
  rcases hsT hf with rfl | ⟨v, rfl⟩
  · -- where `1 - e` is a unit, `e = 0`: use the identity
    refine key 1 (((mapDomain_dicksonMap_eq_one_iff hq _).mp (map_one _)).trans ?_)
    refine (hunit.mul_left_eq_zero.mp ?_).symm
    rw [← map_mul, mul_sub, mul_one, he, sub_self, map_zero]
  · -- where `q(v) e` is a unit, `e = 1`: use the reflection in `v`
    set B := Localization.Away (baseChangeForm q A v * e)
    have he1 : algebraMap A B e = 1 := by
      refine hunit.mul_left_cancel ?_
      rw [← map_mul, mul_assoc, he, mul_one]
    have hv : IsUnit (baseChangeForm q B (algebraMap A B ∘ v)) := by
      rw [← baseChangeForm_baseChangeForm q A B, baseChangeForm_algebraMap_comp]
      rw [map_mul] at hunit
      exact isUnit_of_mul_isUnit_left hunit
    let _ := hv.invertible
    exact key _ ((dicksonMap_delta_reflectionOrthogonal hq (algebraMap A B ∘ v)).trans he1.symm)

/-- The generic point of `ℤ/2ℤ` is a value of `D_q` over a faithfully flat extension. -/
private theorem exists_faithfullyFlat_comp_dicksonMap :
    ∃ (B : Type u) (_ : CommRing B)
      (j : ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)) →+* B)
      (z : coordinateHopfAlgebra R (2 * n) q →+* B),
      j.FaithfullyFlat ∧ z.comp (dicksonMap hq).hom.toAlgHom.toRingHom = j := by
  obtain ⟨B, _, _, _, _, _, p, hp⟩ := exists_mapDomain_dicksonMap_eq_mapValue hq
    (toConv (AlgHom.id R (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)))))
  refine ⟨B, inferInstance, algebraMap _ B, p.ofConv.toRingHom,
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance, RingHom.ext fun x ↦ ?_⟩
  have h := DFunLike.congr_fun (congrArg WithConv.ofConv hp) x
  rw [BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply] at h
  exact h

/-- **`D_q` is schematically dominant**: a function on `ℤ/2ℤ` is determined by its pullback to
`O(q)`. -/
theorem dicksonMap_injective : Function.Injective (dicksonMap hq).hom := by
  obtain ⟨B, _, j, z, hj, hz⟩ := exists_faithfullyFlat_comp_dicksonMap hq
  have h : Function.Injective (z.comp (dicksonMap hq).hom.toAlgHom.toRingHom) := hz ▸ hj.injective
  exact Function.Injective.of_comp (f := z) h

/-- **`D_q` is surjective on the underlying spaces**: every prime ideal of the coordinate ring of
`ℤ/2ℤ` is the preimage of a prime ideal of the coordinate ring of `O(q)`. So every fiber of
`O(q) → Spec R` meets both `SO(q)` and its complement. -/
theorem comap_dicksonMap_surjective :
    Function.Surjective (PrimeSpectrum.comap (dicksonMap hq).hom.toAlgHom.toRingHom) := by
  obtain ⟨B, _, j, z, hj, hz⟩ := exists_faithfullyFlat_comp_dicksonMap hq
  have h := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hj).2
  rw [← hz, PrimeSpectrum.comap_comp] at h
  exact h.of_comp

/-! ### The quotient -/

/-- The comparison from the fppf quotient `O(q) / SO(q)` to `ℤ/2ℤ` is an isomorphism. -/
theorem isIso_kernelFppfQuotientHom_dicksonMap :
    IsIso (CommHopfAlgCat.kernelFppfQuotientHom (dicksonMap hq)) := by
  refine CommHopfAlgCat.isIso_kernelFppfQuotientHom_of_exists_lift _ fun A y ↦ ?_
  obtain ⟨s, hs, hlift⟩ := exists_span_eq_top_and_forall_exists_comp_dicksonMap hq y
  choose z hz using fun f : s ↦ hlift f f.property
  obtain ⟨hflat, hfp⟩ := AlgHom.faithfullyFlat_finitePresentation_pi_localizationAway R s hs
  refine ⟨CommAlgCat.of R (∀ f : s, Localization.Away (f : A)),
    CommAlgCat.ofHom (AlgHom.pi fun f : s ↦ IsScalarTower.toAlgHom R A _), AlgHom.pi z,
    hflat, hfp, AlgHom.ext fun x ↦ funext fun f ↦ ?_⟩
  exact DFunLike.congr_fun (hz f) x

/-- **`O(q) / SO(q) ≅ ℤ/2ℤ`**: for a flat-locally split form `q` of rank `2n ≥ 2` over any
commutative ring, the Dickson invariant induces an isomorphism from the fppf quotient of `O(q)` by
`SO(q)` to the constant group `ℤ/2ℤ`, as group objects in fppf sheaves. -/
noncomputable def dicksonFppfQuotientIso :
    CommHopfAlgCat.fppfQuotientSheaf (coordinateHopfAlgebra R (2 * n) q) (dicksonKernelHopfIdeal hq)
        (CommHopfAlgCat.isNormal_kernelHopfIdeal (dicksonMap hq)) ≅
      CommHopfAlgCat.pointsFppfGroupObject
        (_root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2)))) :=
  have := isIso_kernelFppfQuotientHom_dicksonMap hq
  asIso (CommHopfAlgCat.kernelFppfQuotientHom (dicksonMap hq))

/-- The isomorphism `O(q) / SO(q) ≅ ℤ/2ℤ` is the kernel-quotient comparison of `D_q`. -/
@[simp]
theorem dicksonFppfQuotientIso_hom :
    (dicksonFppfQuotientIso hq).hom = CommHopfAlgCat.kernelFppfQuotientHom (dicksonMap hq) :=
  (rfl)

/-- Under `O(q) / SO(q) ≅ ℤ/2ℤ`, the quotient projection is the Dickson invariant. -/
@[reassoc]
theorem fppfQuotientProjection_comp_dicksonFppfQuotientIso_hom :
    CommHopfAlgCat.fppfQuotientProjection (coordinateHopfAlgebra R (2 * n) q)
        (dicksonKernelHopfIdeal hq) (CommHopfAlgCat.isNormal_kernelHopfIdeal (dicksonMap hq)) ≫
        (dicksonFppfQuotientIso hq).hom =
      CommHopfAlgCat.pointsFppfGroupObjectMap (dicksonMap hq) := by
  rw [dicksonFppfQuotientIso_hom, CommHopfAlgCat.fppfQuotientProjection_comp_kernelFppfQuotientHom]

end Surjective

end TauCeti.QuadraticOrthogonal
