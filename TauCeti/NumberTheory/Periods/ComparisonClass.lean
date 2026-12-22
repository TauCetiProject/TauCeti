/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RingTheory.TotallySplit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Classes of comparison determinants modulo coefficient units

A comparison isomorphism between scalar extensions of two finite free coefficient modules
has a determinant coordinate in the unit group of the scalar algebra. Changing the two
coefficient bases multiplies that coordinate by the image of a coefficient unit. The resulting
class in the quotient of unit groups is thus intrinsic to the comparison isomorphism.

For periods with coefficients in a number field `E`, the scalar algebra is
`E ⊗[ℚ] ℂ`. Equality of period classes requires one unit of `E` relating the
coordinates at every complex embedding. Evaluation in an individual embedding descends to
the corresponding quotient of complex units.

## References

* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure
  Math. 33 (1979), Part 2, §§0.4, 2.6 and 5.1.
-/

public section

open scoped TensorProduct
open Module Matrix

namespace TauCeti

variable {R S T : Type*} [Semiring R] [CommSemiring S] [CommSemiring T]

/-- The group of period coordinates in `Sˣ` modulo the image of the coefficient units
under the ring map `f : R →+* S`. -/
abbrev PeriodClass (f : R →+* S) :=
  Sˣ ⧸ (Units.map (f : R →* S)).range

namespace PeriodClass

/-- The class of a unit in the scalar algebra. -/
abbrev mk (f : R →+* S) : Sˣ →* PeriodClass f :=
  QuotientGroup.mk' _

/-- Two period coordinates represent the same class if and only if a single coefficient
unit relates them. -/
theorem mk_eq_mk_iff (f : R →+* S) (x y : Sˣ) :
    mk f x = mk f y ↔ ∃ u : Rˣ, x = Units.map f.toMonoidHom u * y := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (div_eq_iff_eq_mul.mp hu.symm)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, by simp⟩

/-- A period class is trivial exactly when its representative is an image of a coefficient unit. -/
theorem mk_eq_one_iff (f : R →+* S) (x : Sˣ) :
    mk f x = 1 ↔ ∃ u : Rˣ, x = Units.map f.toMonoidHom u := by
  rw [← (mk f).map_one, mk_eq_mk_iff]
  simp

/-- Every coefficient unit represents the identity period class. -/
@[simp]
theorem mk_map (f : R →+* S) (u : Rˣ) :
    (Units.map (f : R →* S) u : PeriodClass f) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

/-- A map of scalar algebras respecting the coefficient map induces a homomorphism
on the comparison period classes. -/
def map (f : R →+* S) (f' : R →+* T) (g : S →+* T) (h : g.comp f = f') :
    PeriodClass f →* PeriodClass f' :=
  QuotientGroup.map _ _ (Units.map g.toMonoidHom) <| by
    rintro _ ⟨u, rfl⟩
    refine ⟨u, Units.ext ?_⟩
    simpa using (RingHom.congr_fun h (u : R)).symm

/-- The induced homomorphism sends the class of a unit to the class of its image. -/
@[simp]
theorem map_mk (f : R →+* S) (f' : R →+* T) (g : S →+* T)
    (h : g.comp f = f') (x : Sˣ) :
    map f f' g h (x : PeriodClass f) = (Units.map (g : S →* T) x : PeriodClass f') :=
  (rfl)

end PeriodClass

section Complex

variable (E : Type*) [Field E] [CharZero E]

/-- Simultaneous period classes for a coefficient field, with complex coordinates at all
embeddings. -/
abbrev ComplexPeriodClass := PeriodClass (algebraMap E (E ⊗[ℚ] ℂ))

namespace ComplexPeriodClass

open Algebra.TensorProduct

/-- Evaluation at a chosen embedding descends to the period group of that embedding. -/
noncomputable def component (σ : E →ₐ[ℚ] ℂ) : ComplexPeriodClass E →* PeriodClass (σ : E →+* ℂ) :=
  PeriodClass.map _ _ (productMap σ (AlgHom.id ℚ ℂ)).toRingHom <| by
    ext x
    simp

/-- A representative of the component class is the value of the original unit at the embedding. -/
@[simp]
theorem component_mk (σ : E →ₐ[ℚ] ℂ) (x : (E ⊗[ℚ] ℂ)ˣ) :
    component E σ (x : ComplexPeriodClass E) =
      (Units.map (productMap σ (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) x :
        PeriodClass (σ : E →+* ℂ)) :=
  (rfl)

variable [FiniteDimensional ℚ E]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Equality of simultaneous period classes is equivalent to the existence of one
coefficient unit relating the complex coordinates at *every* embedding. -/
theorem mk_eq_mk_iff_exists_forall (x y : (E ⊗[ℚ] ℂ)ˣ) :
    PeriodClass.mk (algebraMap E _) x = PeriodClass.mk (algebraMap E _) y ↔
      ∃ u : Eˣ, ∀ σ : E →ₐ[ℚ] ℂ,
        productMap σ (AlgHom.id ℚ ℂ) (x : E ⊗[ℚ] ℂ) =
          σ (u : E) * productMap σ (AlgHom.id ℚ ℂ) (y : E ⊗[ℚ] ℂ) := by
  rw [PeriodClass.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, fun σ ↦ by simp⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, Units.ext ?_⟩
    apply (TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiOfSplits ℚ E ℂ
      (fun _ ↦ IsAlgClosed.splits _)).injective
    funext σ
    simpa using hu σ

/-- Component classes can all be trivial while the simultaneous period class is nontrivial.
For a field with two distinct embeddings, use a tuple equal to two at one embedding and one
elsewhere. -/
theorem exists_ne_one_forall_component_eq_one [Nontrivial (E →ₐ[ℚ] ℂ)] :
    ∃ c : ComplexPeriodClass E, c ≠ 1 ∧ ∀ σ, component E σ c = 1 := by
  classical
  obtain ⟨σ, τ, hστ⟩ := exists_pair_ne (E →ₐ[ℚ] ℂ)
  let e := TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiOfSplits ℚ E ℂ
    (fun _ ↦ IsAlgClosed.splits _)
  let u : Eˣ := Units.mk0 2 (by norm_num)
  let v : (E →ₐ[ℚ] ℂ) → ℂˣ := fun φ ↦
    if φ = σ then Units.map (φ : E →* ℂ) u else 1
  let x : (E ⊗[ℚ] ℂ)ˣ := Units.map e.symm.toRingHom.toMonoidHom
    (MulEquiv.piUnits.symm v)
  have hx (φ : E →ₐ[ℚ] ℂ) :
      productMap φ (AlgHom.id ℚ ℂ) (x : E ⊗[ℚ] ℂ) = (v φ : ℂ) := by
    rw [← TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiOfSplits_apply
      (fun _ ↦ IsAlgClosed.splits _)]
    have he : e (x : E ⊗[ℚ] ℂ) = (MulEquiv.piUnits.symm v : ((E →ₐ[ℚ] ℂ) → ℂ)ˣ) := by
      simp [x]
    exact congrFun he φ
  refine ⟨PeriodClass.mk (algebraMap E _) x, ?_, ?_⟩
  · intro h
    have h' : PeriodClass.mk (algebraMap E _) x = PeriodClass.mk (algebraMap E _) 1 := by
      simpa using h
    obtain ⟨w, hw⟩ := (mk_eq_mk_iff_exists_forall E x 1).mp h'
    have hwτ : τ (w : E) = 1 := by
      simpa [hx, v, hστ.symm] using (hw τ).symm
    have hw1 : (w : E) = 1 := τ.injective (by simpa using hwτ)
    have hwσ : σ (2 : E) = 1 := by
      simpa [hx, v, u, hw1] using hw σ
    exact (by norm_num : (2 : E) ≠ 1) (σ.injective (by simpa using hwσ))
  · intro φ
    rw [QuotientGroup.mk'_apply, component_mk]
    have hunit : Units.map (productMap φ (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) x = v φ :=
      Units.ext (hx φ)
    rw [hunit]
    by_cases h : φ = σ
    · subst φ
      simp only [v, ite_eq_left rfl]
      exact PeriodClass.mk_map (σ : E →+* ℂ) u
    · simp only [v, ite_eq_right h]
      rfl

end ComplexPeriodClass

end Complex

end TauCeti

namespace LinearEquiv

open TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {B D : Type*} [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant class of a comparison isomorphism in a pair of finite coefficient bases.
The determinant is taken in the direction of the given linear equivalence. -/
noncomputable def periodClassOfBases (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) : PeriodClass (algebraMap R S) :=
  PeriodClass.mk _ (I.isUnit_det (b.baseChange S) (d.baseChange S)).unit

/-- The class is represented by the matrix determinant in the scalar-extended bases. -/
theorem periodClassOfBases_def (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) :
    I.periodClassOfBases b d =
      PeriodClass.mk _ (I.isUnit_det (b.baseChange S) (d.baseChange S)).unit :=
  (rfl)

/-- Changing either of the coefficient bases preserves the class of the comparison
determinant. -/
theorem periodClassOfBases_eq (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b b' : Basis ι R B) (d d' : Basis ι R D) :
    I.periodClassOfBases b' d' = I.periodClassOfBases b d := by
  rw [periodClassOfBases, periodClassOfBases, PeriodClass.mk_eq_mk_iff]
  let u := (d'.isUnit_det d).unit * (b.isUnit_det b').unit
  refine ⟨u, Units.ext ?_⟩
  simp only [u, Units.val_mul, IsUnit.unit_spec, Units.coe_map, map_mul, Basis.det_apply]
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    (b'.baseChange S) (b.baseChange S) (d'.baseChange S) (d.baseChange S) I.toLinearMap]
  simp only [Matrix.det_mul, Basis.baseChange_toMatrix_baseChange, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  ac_rfl

/-- Simultaneously reindexing the two coefficient bases preserves the determinant class. -/
theorem periodClassOfBases_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (b : Basis ι R B) (d : Basis ι R D) (e : ι ≃ κ) :
    I.periodClassOfBases (b.reindex e) (d.reindex e) = I.periodClassOfBases b d := by
  rw [periodClassOfBases_def, periodClassOfBases_def]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Basis.baseChange_reindex]
  rw [LinearMap.toMatrix_eq_basisToMatrix, LinearMap.toMatrix_eq_basisToMatrix,
    ← Basis.det_apply, ← Basis.det_apply, Basis.coe_reindex, ← Function.comp_assoc]
  exact Basis.det_reindex_symm _ _ e.symm

/-- A comparison which is itself the scalar extension of an isomorphism of coefficient
modules has trivial determinant class. -/
@[simp]
theorem periodClassOfBases_baseChange (f : B ≃ₗ[R] D) (b : Basis ι R B) (d : Basis ι R D) :
    (f.baseChange R S B D).periodClassOfBases b d = 1 := by
  rw [periodClassOfBases_def]
  have h : ((f.baseChange R S B D).isUnit_det (b.baseChange S) (d.baseChange S)).unit =
      Units.map (algebraMap R S : R →* S) (f.isUnit_det b d).unit := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.coe_map, LinearEquiv.coe_baseChange,
      Basis.toMatrix_baseChange_baseChange, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [h, QuotientGroup.mk'_apply, PeriodClass.mk_map]

/-- An identity comparison has trivial determinant class in any pair of coefficient bases. -/
@[simp]
theorem periodClassOfBases_refl (b d : Basis ι R B) :
    (LinearEquiv.refl S (S ⊗[R] B)).periodClassOfBases b d = 1 := by
  simpa only [← LinearEquiv.one_eq_refl, LinearEquiv.baseChange_one] using
    (periodClassOfBases_baseChange (S := S) (1 : B ≃ₗ[R] B) b d)

/-- Determinant classes multiply under composition of comparisons. -/
theorem periodClassOfBases_trans {F : Type*} [AddCommGroup F] [Module R F]
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (J : S ⊗[R] D ≃ₗ[S] S ⊗[R] F)
    (b : Basis ι R B) (d : Basis ι R D) (f : Basis ι R F) :
    (I.trans J).periodClassOfBases b f =
      J.periodClassOfBases d f * I.periodClassOfBases b d := by
  simp only [periodClassOfBases_def, ← map_mul]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_mul, ← LinearEquiv.comp_coe,
    LinearMap.toMatrix_comp (b.baseChange S) (d.baseChange S) (f.baseChange S), Matrix.det_mul]

/-- Reversing the comparison inverts its determinant class. -/
@[simp]
theorem periodClassOfBases_symm (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) :
    I.symm.periodClassOfBases d b = (I.periodClassOfBases b d)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← periodClassOfBases_trans I I.symm b d b, LinearEquiv.self_trans_symm]
  rw [periodClassOfBases_def]
  simp

/-- The determinant class of a comparison of zero-rank modules is the identity. -/
@[simp]
theorem periodClassOfBases_of_isEmpty [IsEmpty ι] (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) : I.periodClassOfBases b d = 1 := by
  rw [periodClassOfBases_def]
  have h : (I.isUnit_det (b.baseChange S) (d.baseChange S)).unit = 1 := by
    apply Units.ext
    simp
  rw [h]
  exact map_one _

/-- The determinant class of a block sum of comparison isomorphisms is the product of
the determinant classes of the summands. -/
theorem periodClassOfBases_prodCongr {κ B' D' : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup B'] [Module R B'] [AddCommGroup D'] [Module R D']
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (J : S ⊗[R] B' ≃ₗ[S] S ⊗[R] D')
    (b : Basis ι R B) (d : Basis ι R D) (b' : Basis κ R B') (d' : Basis κ R D') :
    (((TensorProduct.prodRight R S S B B').trans (I.prodCongr J)).trans
      (TensorProduct.prodRight R S S D D').symm).periodClassOfBases (b.prod b') (d.prod d') =
      I.periodClassOfBases b d * J.periodClassOfBases b' d' := by
  let eB := TensorProduct.prodRight R S S B B'
  let eD := TensorProduct.prodRight R S S D D'
  simp only [periodClassOfBases_def, ← map_mul]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_mul]
  have hmatrix :
      LinearMap.toMatrix ((b.prod b').baseChange S) ((d.prod d').baseChange S)
        ((eB.trans (I.prodCongr J)).trans eD.symm).toLinearMap =
      LinearMap.toMatrix ((b.baseChange S).prod (b'.baseChange S))
        ((d.baseChange S).prod (d'.baseChange S)) (I.toLinearMap.prodMap J.toLinearMap) := by
    rw [← b.baseChange_prod (S := S) b', ← d.baseChange_prod (S := S) d',
      LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
    simp only [eB, eD, ← LinearEquiv.comp_coe, LinearEquiv.coe_prodCongr]
  rw [hmatrix, LinearMap.toMatrix_prodMap, Matrix.det_fromBlocks_zero₁₂]

section FiniteFree

variable [Nontrivial S]
variable [Module.Free R B] [Module.Finite R B] [Module.Free R D] [Module.Finite R D]

omit [Module.Finite R B] [Module.Finite R D] in
private theorem finrank_eq_of_baseChange_equiv (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) :
    finrank R D = finrank R B := by
  have := (algebraMap R S).domain_nontrivial
  simpa only [Module.finrank_baseChange] using I.finrank_eq.symm

/-- The determinant class of a comparison of scalar extensions of finite free modules.
It is independent of the choice of finite bases used to compute it. -/
noncomputable def periodClass (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) :
    PeriodClass (algebraMap R S) := by
  letI := (algebraMap R S).domain_nontrivial
  exact I.periodClassOfBases (Module.finBasis R B)
    (Module.finBasisOfFinrankEq R D (finrank_eq_of_baseChange_equiv I))

/-- The intrinsic determinant class can be computed in any pair of finite coefficient bases. -/
theorem periodClass_eq_periodClassOfBases (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) : I.periodClass = I.periodClassOfBases b d := by
  have := (algebraMap R S).domain_nontrivial
  unfold periodClass
  let e : ι ≃ Fin (finrank R B) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  rw [← I.periodClassOfBases_reindex b d e]
  exact I.periodClassOfBases_eq _ _ _ _

/-- Comparisons descended from the coefficient ring have trivial intrinsic class. -/
@[simp]
theorem periodClass_baseChange (f : B ≃ₗ[R] D) :
    (f.baseChange R S B D).periodClass = 1 := by
  have := (algebraMap R S).domain_nontrivial
  rw [periodClass_eq_periodClassOfBases _ (Module.finBasis R B)
    (Module.finBasisOfFinrankEq R D f.finrank_eq.symm), periodClassOfBases_baseChange]

/-- An identity comparison has trivial intrinsic determinant class. -/
@[simp]
theorem periodClass_refl : (LinearEquiv.refl S (S ⊗[R] B)).periodClass = 1 := by
  simpa only [← LinearEquiv.one_eq_refl, LinearEquiv.baseChange_one] using
    (periodClass_baseChange (S := S) (1 : B ≃ₗ[R] B))

/-- A comparison of coefficient modules of rank zero has trivial intrinsic determinant class. -/
theorem periodClass_eq_one_of_finrank_eq_zero (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (h : finrank R B = 0) : I.periodClass = 1 := by
  have := (algebraMap R S).domain_nontrivial
  rw [periodClass_eq_periodClassOfBases I (Module.finBasisOfFinrankEq R B h)
    (Module.finBasisOfFinrankEq R D ((finrank_eq_of_baseChange_equiv I).trans h)),
    periodClassOfBases_of_isEmpty]

/-- The intrinsic class is multiplicative under composition. -/
@[simp]
theorem periodClass_trans {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (J : S ⊗[R] D ≃ₗ[S] S ⊗[R] F) :
    (I.trans J).periodClass = J.periodClass * I.periodClass := by
  have := (algebraMap R S).domain_nontrivial
  have hD := finrank_eq_of_baseChange_equiv I
  have hF := finrank_eq_of_baseChange_equiv (I.trans J)
  let b := Module.finBasis R B
  let d := Module.finBasisOfFinrankEq R D hD
  let f := Module.finBasisOfFinrankEq R F hF
  rw [periodClass_eq_periodClassOfBases (I.trans J) b f, periodClass_eq_periodClassOfBases J d f,
    periodClass_eq_periodClassOfBases I b d, periodClassOfBases_trans]

/-- The class of scalar multiplication by a unit is the class of that unit raised to the
rank of the coefficient module. -/
@[simp]
theorem periodClass_smulOfUnit (u : Sˣ) :
    (LinearEquiv.smulOfUnit u : S ⊗[R] B ≃ₗ[S] S ⊗[R] B).periodClass =
      PeriodClass.mk (algebraMap R S) u ^ finrank R B := by
  have := (algebraMap R S).domain_nontrivial
  rw [periodClass_eq_periodClassOfBases _ (Module.finBasis R B) (Module.finBasis R B),
    periodClassOfBases_def, ← map_pow]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_pow_eq_pow_val]
  rw [LinearMap.det_toMatrix ((Module.finBasis R B).baseChange S)]
  have h : (LinearEquiv.smulOfUnit u : S ⊗[R] B ≃ₗ[S] S ⊗[R] B).toLinearMap =
      (u : S) • LinearMap.id := by
    ext
    rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_baseChange]

/-- The inverse comparison has the inverse intrinsic period class. -/
@[simp]
theorem periodClass_symm (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) :
    I.symm.periodClass = I.periodClass⁻¹ := by
  have := (algebraMap R S).domain_nontrivial
  have h := finrank_eq_of_baseChange_equiv I
  rw [periodClass_eq_periodClassOfBases I (Module.finBasis R B)
    (Module.finBasisOfFinrankEq R D h), periodClass_eq_periodClassOfBases I.symm
    (Module.finBasisOfFinrankEq R D h) (Module.finBasis R B), periodClassOfBases_symm]

/-- The intrinsic class of the block sum of two comparisons is the product of their classes. -/
theorem periodClass_prodCongr {B' D' : Type*}
    [AddCommGroup B'] [Module R B'] [Module.Free R B'] [Module.Finite R B']
    [AddCommGroup D'] [Module R D'] [Module.Free R D'] [Module.Finite R D']
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (J : S ⊗[R] B' ≃ₗ[S] S ⊗[R] D') :
    (((TensorProduct.prodRight R S S B B').trans (I.prodCongr J)).trans
      (TensorProduct.prodRight R S S D D').symm).periodClass = I.periodClass * J.periodClass := by
  have := (algebraMap R S).domain_nontrivial
  have h := finrank_eq_of_baseChange_equiv I
  have h' := finrank_eq_of_baseChange_equiv J
  let b := Module.finBasis R B
  let d := Module.finBasisOfFinrankEq R D h
  let b' := Module.finBasis R B'
  let d' := Module.finBasisOfFinrankEq R D' h'
  rw [periodClass_eq_periodClassOfBases _ (b.prod b') (d.prod d'),
    periodClass_eq_periodClassOfBases I b d, periodClass_eq_periodClassOfBases J b' d',
    periodClassOfBases_prodCongr]

/-- The comparison on the dual coefficient modules, transported through the canonical
base-change isomorphisms for duals and given by the inverse transpose, has inverse period class. -/
theorem periodClass_dualMap_symm (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) :
    ((((TensorProduct.isBaseChange R B S).toDualBaseChange).trans I.symm.dualMap).trans
      ((TensorProduct.isBaseChange R D S).toDualBaseChange).symm).periodClass =
      I.periodClass⁻¹ := by
  let eB := (TensorProduct.isBaseChange R B S).toDualBaseChange
  let eD := (TensorProduct.isBaseChange R D S).toDualBaseChange
  let J := (eB.trans I.symm.dualMap).trans eD.symm
  have := (algebraMap R S).domain_nontrivial
  have h := finrank_eq_of_baseChange_equiv I
  let b := Module.finBasis R B
  let d := Module.finBasisOfFinrankEq R D h
  rw [← periodClass_symm I, periodClass_eq_periodClassOfBases J b.dualBasis d.dualBasis,
    periodClass_eq_periodClassOfBases I.symm d b, periodClassOfBases_def, periodClassOfBases_def]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec]
  have hmatrix :
      LinearMap.toMatrix (b.dualBasis.baseChange S) (d.dualBasis.baseChange S) J.toLinearMap =
      (LinearMap.toMatrix (d.baseChange S) (b.baseChange S) I.symm.toLinearMap)ᵀ := by
    have hdual : I.symm.dualMap.toLinearMap = Module.Dual.transpose I.symm.toLinearMap := by
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro x
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.dualMap_apply,
        Module.Dual.transpose_apply, LinearMap.comp_apply]
    rw [← LinearMap.toMatrix_transpose, ← b.baseChange_dualBasis (A := S),
      ← d.baseChange_dualBasis (A := S), LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
    simp only [J, eB, eD, ← LinearEquiv.comp_coe, hdual]
  rw [hmatrix, Matrix.det_transpose]

end FiniteFree

end LinearEquiv
