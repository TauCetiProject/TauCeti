/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.LinearAlgebra.Dimension.BaseChange
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.RingTheory.TotallySplit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.Algebra.Module.Equiv.Basic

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
under the ring map `f : R →+* S`. The quotient coercion sends a unit of `S` to its class. -/
abbrev PeriodClass (f : R →+* S) :=
  Sˣ ⧸ (Units.map (f : R →* S)).range

namespace PeriodClass

/-- Two period coordinates represent the same class if and only if a single coefficient
unit relates them. -/
theorem mk_eq_mk_iff (f : R →+* S) (x y : Sˣ) :
    (x : PeriodClass f) = y ↔ ∃ u : Rˣ, x = Units.map f.toMonoidHom u * y := by
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (div_eq_iff_eq_mul.mp hu.symm)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, by simp⟩

/-- A period class is trivial exactly when its representative is an image of a coefficient unit. -/
theorem mk_eq_one_iff (f : R →+* S) (x : Sˣ) :
    (x : PeriodClass f) = 1 ↔ ∃ u : Rˣ, x = Units.map f.toMonoidHom u := by
  rw [← QuotientGroup.mk_one, mk_eq_mk_iff]
  simp

/-- Every coefficient unit represents the identity period class. -/
@[simp]
theorem mk_unitsMap_eq_one (f : R →+* S) (u : Rˣ) :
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

/-- The identity scalar map induces the identity on period classes. -/
@[simp]
theorem map_id (f : R →+* S) :
    map f f (RingHom.id S) (RingHom.id_comp f) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ x => simp [map_mk]

/-- The homomorphisms on period classes compose along compatible scalar maps. -/
@[simp]
theorem map_comp {U : Type*} [CommSemiring U] (f : R →+* S) (f' : R →+* T)
    (f'' : R →+* U) (g : S →+* T) (k : T →+* U) (hg : g.comp f = f')
    (hk : k.comp f' = f'') :
    (map f' f'' k hk).comp (map f f' g hg) =
      map f f'' (k.comp g) (by rw [RingHom.comp_assoc, hg, hk]) := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ x =>
    simp only [MonoidHom.comp_apply, map_mk]
    exact congrArg (fun u : Uˣ ↦ (u : PeriodClass f'')) (Units.ext (by simp))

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
    (x : ComplexPeriodClass E) = y ↔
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

/-- If `E` has two distinct complex embeddings, there is a nontrivial simultaneous period class
whose component at every embedding is trivial. -/
theorem exists_ne_one_forall_component_eq_one [Nontrivial (E →ₐ[ℚ] ℂ)] :
    ∃ c : ComplexPeriodClass E, c ≠ 1 ∧ ∀ σ, component E σ c = 1 := by
  classical
  obtain ⟨σ, τ, hστ⟩ := exists_pair_ne (E →ₐ[ℚ] ℂ)
  let e := TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiOfSplits ℚ E ℂ
    (fun _ ↦ IsAlgClosed.splits _)
  let u : Eˣ := Units.mk0 2 (by norm_num)
  -- Use the tuple that is two at σ and one at every other embedding.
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
    exact (congrFun he φ).trans (MulEquiv.val_piUnits_symm_apply ..)
  refine ⟨(x : ComplexPeriodClass E), ?_, ?_⟩
  · intro h
    have h' : (x : ComplexPeriodClass E) = ((1 : (E ⊗[ℚ] ℂ)ˣ) : ComplexPeriodClass E) := by
      simpa using h
    obtain ⟨w, hw⟩ := (mk_eq_mk_iff_exists_forall E x 1).mp h'
    have hwτ : τ (w : E) = 1 := by
      simpa [hx, v, hστ.symm] using (hw τ).symm
    have hw1 : (w : E) = 1 := τ.injective (by simpa using hwτ)
    have hwσ : σ (2 : E) = 1 := by
      simpa [hx, v, u, hw1] using hw σ
    exact (by norm_num : (2 : E) ≠ 1) (σ.injective (by simpa using hwσ))
  · intro φ
    rw [component_mk]
    have hunit : Units.map (productMap φ (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) x = v φ :=
      Units.ext (by simpa only [Units.coe_map, MonoidHom.coe_ofClass] using hx φ)
    rw [hunit]
    by_cases h : φ = σ
    · subst φ
      simp only [v, ite_eq_left rfl]
      exact PeriodClass.mk_unitsMap_eq_one (σ : E →+* ℂ) u
    · simp only [v, ite_eq_right h, QuotientGroup.mk_one]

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
  ((I.isUnit_det (b.baseChange S) (d.baseChange S)).unit : PeriodClass (algebraMap R S))

/-- The class is represented by the matrix determinant in the scalar-extended bases. -/
theorem periodClassOfBases_def (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) :
    I.periodClassOfBases b d =
      ((I.isUnit_det (b.baseChange S) (d.baseChange S)).unit : PeriodClass (algebraMap R S)) :=
  (rfl)

/-- Mapping a determinant class gives the class of the determinant of the entrywise mapped
comparison matrix. -/
theorem map_periodClassOfBases {T : Type*} [CommRing T] (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (f : R →+* T) (g : S →+* T) (h : g.comp (algebraMap R S) = f)
    (b : Basis ι R B) (d : Basis ι R D) :
    PeriodClass.map _ f g h (I.periodClassOfBases b d) =
      ((show IsUnit (g.mapMatrix (LinearMap.toMatrix (b.baseChange S) (d.baseChange S)
        I.toLinearMap)).det from by
          rw [← RingHom.map_det]
          exact (I.isUnit_det (b.baseChange S) (d.baseChange S)).map g).unit : PeriodClass f) := by
  rw [periodClassOfBases_def, PeriodClass.map_mk]
  congr 1
  apply Units.ext
  simp only [Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_ofClass, RingHom.map_det]

/-- Changing either of the coefficient bases preserves the class of the comparison
determinant. -/
theorem periodClassOfBases_eq_periodClassOfBases (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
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
@[simp]
theorem periodClassOfBases_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (b : Basis ι R B) (d : Basis ι R D) (e : ι ≃ κ) :
    I.periodClassOfBases (b.reindex e) (d.reindex e) = I.periodClassOfBases b d := by
  rw [periodClassOfBases_def, periodClassOfBases_def]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Basis.baseChange_reindex]
  rw [LinearMap.toMatrix_eq_basisToMatrix, LinearMap.toMatrix_eq_basisToMatrix,
    ← Basis.det_apply, ← Basis.det_apply, Basis.coe_reindex, ← Function.comp_assoc]
  simpa only [Equiv.symm_symm] using
    Basis.det_reindex_symm (d.baseChange S) (I.toLinearMap ∘ (b.baseChange S)) e.symm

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
      Basis.toMatrix_baseChange_baseChange, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      MonoidHom.coe_ofClass]
  rw [h, PeriodClass.mk_unitsMap_eq_one]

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
  simp only [periodClassOfBases_def, ← QuotientGroup.mk_mul]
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
theorem periodClassOfBases_eq_one_of_isEmpty [IsEmpty ι] (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) : I.periodClassOfBases b d = 1 := by
  rw [periodClassOfBases_def]
  have h : (I.isUnit_det (b.baseChange S) (d.baseChange S)).unit = 1 := by
    apply Units.ext
    simp
  rw [h]
  exact QuotientGroup.mk_one _

/-- The determinant class of a block sum of comparison isomorphisms is the product of
the determinant classes of the summands. -/
@[simp]
theorem periodClassOfBases_prodCongrOfBaseChange {κ B' D' : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup B'] [Module R B'] [AddCommGroup D'] [Module R D']
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (J : S ⊗[R] B' ≃ₗ[S] S ⊗[R] D')
    (b : Basis ι R B) (d : Basis ι R D) (b' : Basis κ R B') (d' : Basis κ R D') :
    (I.prodCongrOfBaseChange J).periodClassOfBases (b.prod b') (d.prod d') =
      I.periodClassOfBases b d * J.periodClassOfBases b' d' := by
  simp only [periodClassOfBases_def, ← QuotientGroup.mk_mul]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_mul]
  have hmatrix :
      LinearMap.toMatrix ((b.prod b').baseChange S) ((d.prod d').baseChange S)
        (I.prodCongrOfBaseChange J).toLinearMap =
      LinearMap.toMatrix ((b.baseChange S).prod (b'.baseChange S))
        ((d.baseChange S).prod (d'.baseChange S)) (I.toLinearMap.prodMap J.toLinearMap) := by
    rw [← b.baseChange_prod (S := S) b', ← d.baseChange_prod (S := S) d',
      LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
    congr 1
    apply LinearMap.ext
    intro x
    simp [prodCongrOfBaseChange_apply, Prod.map]
  rw [hmatrix, LinearMap.toMatrix_prodMap, Matrix.det_fromBlocks_zero₁₂]

/-- The class of a tensor product of comparisons is the product of their classes with
exponents equal to the respective ranks of the other factors. -/
@[simp]
theorem periodClassOfBases_tensorProductCongrOfBaseChange {κ B' D' : Type*}
    [Fintype κ] [DecidableEq κ] [AddCommGroup B'] [Module R B'] [AddCommGroup D'] [Module R D']
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (J : S ⊗[R] B' ≃ₗ[S] S ⊗[R] D')
    (b : Basis ι R B) (d : Basis ι R D) (b' : Basis κ R B') (d' : Basis κ R D') :
    (I.tensorProductCongrOfBaseChange J).periodClassOfBases
      (b.tensorProduct b') (d.tensorProduct d') =
      I.periodClassOfBases b d ^ Fintype.card κ * J.periodClassOfBases b' d' ^ Fintype.card ι := by
  simp only [periodClassOfBases_def, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_mul, Units.val_pow_eq_pow_val]
  have hmatrix :
      LinearMap.toMatrix ((b.tensorProduct b').baseChange S) ((d.tensorProduct d').baseChange S)
        (I.tensorProductCongrOfBaseChange J).toLinearMap =
      LinearMap.toMatrix ((b.baseChange S).tensorProduct (b'.baseChange S))
        ((d.baseChange S).tensorProduct (d'.baseChange S))
        (TensorProduct.map I.toLinearMap J.toLinearMap) := by
    rw [← b.baseChange_tensorProduct (A := S) b', ← d.baseChange_tensorProduct (A := S) d',
      LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
    congr 1
    apply LinearMap.ext
    intro x
    apply (TensorProduct.AlgebraTensorModule.distribBaseChange R S D D').injective
    simp [← TensorProduct.toLinearMap_congr]
  rw [hmatrix, TensorProduct.toMatrix_map, Matrix.det_kronecker]

section FiniteFree

variable [Nontrivial S]
variable [Module.Free R B] [Module.Finite R B] [Module.Free R D] [Module.Finite R D]

/-- The determinant class of a comparison of scalar extensions of finite free modules.
It is independent of the choice of finite bases used to compute it. -/
noncomputable def periodClass (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) :
    PeriodClass (algebraMap R S) := by
  letI := (algebraMap R S).domain_nontrivial
  exact I.periodClassOfBases (Module.finBasis R B)
    (Module.finBasisOfFinrankEq R D I.finrank_eq_of_baseChange.symm)

/-- The intrinsic determinant class can be computed in any pair of finite coefficient bases. -/
theorem periodClass_eq_periodClassOfBases (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (b : Basis ι R B) (d : Basis ι R D) : I.periodClass = I.periodClassOfBases b d := by
  have := (algebraMap R S).domain_nontrivial
  unfold periodClass
  let e : ι ≃ Fin (finrank R B) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  rw [← I.periodClassOfBases_reindex b d e]
  exact I.periodClassOfBases_eq_periodClassOfBases _ _ _ _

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
    (Module.finBasisOfFinrankEq R D (I.finrank_eq_of_baseChange.symm.trans h)),
    periodClassOfBases_eq_one_of_isEmpty]

/-- The intrinsic class is multiplicative under composition. -/
@[simp]
theorem periodClass_trans {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D)
    (J : S ⊗[R] D ≃ₗ[S] S ⊗[R] F) :
    (I.trans J).periodClass = J.periodClass * I.periodClass := by
  have := (algebraMap R S).domain_nontrivial
  have hD := I.finrank_eq_of_baseChange.symm
  have hF := (I.trans J).finrank_eq_of_baseChange.symm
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
      (u : PeriodClass (algebraMap R S)) ^ finrank R B := by
  have := (algebraMap R S).domain_nontrivial
  rw [periodClass_eq_periodClassOfBases _ (Module.finBasis R B) (Module.finBasis R B),
    periodClassOfBases_def, ← QuotientGroup.mk_pow]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_pow_eq_pow_val]
  rw [LinearMap.det_toMatrix ((Module.finBasis R B).baseChange S)]
  have h : (LinearEquiv.smulOfUnit u : S ⊗[R] B ≃ₗ[S] S ⊗[R] B).toLinearMap =
      (u : S) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.smulOfUnit_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_baseChange]

/-- The inverse comparison has the inverse intrinsic period class. -/
@[simp]
theorem periodClass_symm (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) :
    I.symm.periodClass = I.periodClass⁻¹ := by
  have := (algebraMap R S).domain_nontrivial
  have h := I.finrank_eq_of_baseChange.symm
  rw [periodClass_eq_periodClassOfBases I (Module.finBasis R B)
    (Module.finBasisOfFinrankEq R D h), periodClass_eq_periodClassOfBases I.symm
    (Module.finBasisOfFinrankEq R D h) (Module.finBasis R B), periodClassOfBases_symm]

/-- The intrinsic class of the block sum of two comparisons is the product of their classes. -/
@[simp]
theorem periodClass_prodCongrOfBaseChange {B' D' : Type*}
    [AddCommGroup B'] [Module R B'] [Module.Free R B'] [Module.Finite R B']
    [AddCommGroup D'] [Module R D'] [Module.Free R D'] [Module.Finite R D']
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (J : S ⊗[R] B' ≃ₗ[S] S ⊗[R] D') :
    (I.prodCongrOfBaseChange J).periodClass = I.periodClass * J.periodClass := by
  have := (algebraMap R S).domain_nontrivial
  have h := I.finrank_eq_of_baseChange.symm
  have h' := J.finrank_eq_of_baseChange.symm
  let b := Module.finBasis R B
  let d := Module.finBasisOfFinrankEq R D h
  let b' := Module.finBasis R B'
  let d' := Module.finBasisOfFinrankEq R D' h'
  rw [periodClass_eq_periodClassOfBases _ (b.prod b') (d.prod d'),
    periodClass_eq_periodClassOfBases I b d, periodClass_eq_periodClassOfBases J b' d',
    periodClassOfBases_prodCongrOfBaseChange]

/-- The intrinsic class of the tensor product of two comparisons has the determinant
rank exponents, so for comparisons of lines the classes multiply. -/
@[simp]
theorem periodClass_tensorProductCongrOfBaseChange {B' D' : Type*}
    [AddCommGroup B'] [Module R B'] [Module.Free R B'] [Module.Finite R B']
    [AddCommGroup D'] [Module R D'] [Module.Free R D'] [Module.Finite R D']
    (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) (J : S ⊗[R] B' ≃ₗ[S] S ⊗[R] D') :
    (I.tensorProductCongrOfBaseChange J).periodClass =
      I.periodClass ^ finrank R B' * J.periodClass ^ finrank R B := by
  have := (algebraMap R S).domain_nontrivial
  let b := Module.finBasis R B
  let d := Module.finBasisOfFinrankEq R D I.finrank_eq_of_baseChange.symm
  let b' := Module.finBasis R B'
  let d' := Module.finBasisOfFinrankEq R D' J.finrank_eq_of_baseChange.symm
  rw [periodClass_eq_periodClassOfBases _ (b.tensorProduct b') (d.tensorProduct d'),
    periodClass_eq_periodClassOfBases I b d, periodClass_eq_periodClassOfBases J b' d',
    periodClassOfBases_tensorProductCongrOfBaseChange, Fintype.card_fin, Fintype.card_fin]

/-- The comparison on the dual coefficient modules, transported through the canonical
base-change isomorphisms for duals and given by the inverse transpose, has inverse period class. -/
@[simp]
theorem periodClass_dualMapSymmOfBaseChange (I : S ⊗[R] B ≃ₗ[S] S ⊗[R] D) :
    I.dualMapSymmOfBaseChange.periodClass = I.periodClass⁻¹ := by
  let J := I.dualMapSymmOfBaseChange
  have := (algebraMap R S).domain_nontrivial
  have h := I.finrank_eq_of_baseChange.symm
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
    rw [← LinearMap.toMatrix_transpose, ← b.baseChange_dualBasis (A := S),
      ← d.baseChange_dualBasis (A := S), LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
    congr 1
    apply LinearMap.ext
    intro φ
    apply (TensorProduct.isBaseChange R D S).toDualBaseChange.injective
    apply LinearMap.ext
    intro x
    simp [J, toDualBaseChange_dualMapSymmOfBaseChange_apply, Module.Dual.transpose_apply]
  rw [hmatrix, Matrix.det_transpose]

end FiniteFree

end LinearEquiv

namespace TauCeti.ComplexPeriodClass

open Algebra.TensorProduct

/-- At each embedding, the intrinsic period class is the class of the determinant of the
comparison matrix evaluated entrywise at that embedding, in any coefficient bases. -/
theorem component_periodClass {E : Type*} [Field E] [CharZero E]
    {B D : Type*} [AddCommGroup B] [Module E B] [Module.Finite E B]
    [AddCommGroup D] [Module E D] [Module.Finite E D]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : E →ₐ[ℚ] ℂ)
    (I : (E ⊗[ℚ] ℂ) ⊗[E] B ≃ₗ[E ⊗[ℚ] ℂ] (E ⊗[ℚ] ℂ) ⊗[E] D)
    (b : Basis ι E B) (d : Basis ι E D) :
    component E σ I.periodClass =
      ((show IsUnit ((productMap σ (AlgHom.id ℚ ℂ)).toRingHom.mapMatrix
        (LinearMap.toMatrix (b.baseChange (E ⊗[ℚ] ℂ)) (d.baseChange (E ⊗[ℚ] ℂ))
          I.toLinearMap)).det from by
            rw [← RingHom.map_det]
            exact (I.isUnit_det _ _).map _).unit : PeriodClass (σ : E →+* ℂ)) := by
  rw [I.periodClass_eq_periodClassOfBases b d, component, I.map_periodClassOfBases]

end TauCeti.ComplexPeriodClass
