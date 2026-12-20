/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Rational cohomology of a constant group

Let `G` be a finite group and let `V` be a representation of `G` over a commutative ring `R`. Then
`V` is a comodule over the coordinate ring `R^G` of the constant group scheme of `G`. This file
identifies the Hochschild complex of this comodule with the complex of inhomogeneous cochains of
`G`. Hence the rational cohomology of the constant group is the group cohomology of `G`.

A Hochschild cochain `v ⊗ h₁ ⊗ ⋯ ⊗ hₙ` corresponds to the function
`(g₁, …, gₙ) ↦ h₁(g₁) ⋯ hₙ(gₙ) v`. The first coface is the coaction, which gives `ρ(g₁)`. The
middle cofaces are the comultiplication, which gives the products `gᵢ gᵢ₊₁`. The last coface adds
the factor `1`, which forgets the last group element.

As an application, the rational cohomology of a cyclic group with trivial coefficients in a ring
where the order of the group is zero does not vanish in any degree.

## Main definitions

* `TauCeti.ConstantGroup.evalCochains`: the Hochschild cochains as functions on `Gⁿ`.
* `TauCeti.ConstantGroup.hochschildComplexIso`: the isomorphism of complexes.
* `TauCeti.ConstantGroup.cohomologyIsoGroupCohomology`: the isomorphism of the cohomology.

## Main results

* `TauCeti.ConstantGroup.evalCochains_hochschildDifferential`: the Hochschild differential is the
  inhomogeneous differential.
* `TauCeti.ConstantGroup.not_isZero_cohomology_of_isCyclic`: the cohomology of a cyclic group does
  not vanish in any degree.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.4.14–4.16.
* K. S. Brown, *Cohomology of Groups*, III.1.
-/

public section

open scoped TensorProduct
open CategoryTheory TauCeti.Comodule TauCeti.Comodule.Cohomology

namespace TauCeti.ConstantGroup

universe u v w

noncomputable section

section Cochains

variable (R : Type u) [CommRing R] (G : Type v) [Finite G]
variable (V : Type (max u v w)) [AddCommGroup V] [Module R V]

/-- A Hochschild cochain of the constant group as a function on `Gⁿ`: the cochain
`v ⊗ h₁ ⊗ ⋯ ⊗ hₙ` is the function `(g₁, …, gₙ) ↦ h₁(g₁) ⋯ hₙ(gₙ) v`. -/
def evalCochains : (n : ℕ) →
    hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n ≃ₗ[R] ((Fin n → G) → V)
  | 0 => (LinearEquiv.funUnique (Fin 0 → G) R V).symm
  | n + 1 =>
    letI := Fintype.ofFinite G
    letI := Classical.decEq G
    (TensorProduct.congr (evalCochains n) (functionLinearEquiv R G)).trans <|
      (TensorProduct.piScalarRight R R ((Fin n → G) → V) G).trans <|
        (LinearEquiv.curry R V G (Fin n → G)).symm.trans
          (LinearEquiv.funCongrLeft R V (Fin.snocEquiv fun _ ↦ G).symm)

@[simp]
theorem evalCochains_zero_apply (v : V) (g : Fin 0 → G) : evalCochains.{u, v, w} R G V 0 v g = v :=
  (rfl)

@[simp]
theorem evalCochains_succ_tmul (n : ℕ) (c : hochschildCochains.{u, max u v, max u v w} R
      (coordinateRing R G) V n) (h : coordinateRing R G) (g : Fin (n + 1) → G) :
    evalCochains.{u, v, w} R G V (n + 1) (c ⊗ₜ[R] h) g =
      functionAlgEquiv R G h (g (Fin.last n)) • evalCochains R G V n c (Fin.init g) := by
  rw [functionAlgEquiv_apply, ← functionLinearEquiv_apply]
  rfl

end Cochains

section Indicators

variable (R : Type u) [CommRing R] (G : Type v) [Fintype G]

/-- The sum of the coordinate indicators is the constant function one. -/
private theorem sum_delta : ∑ g : G, delta R G g = 1 := by
  classical
  apply (functionAlgEquiv R G).injective
  ext g
  simp [Finset.sum_ite_eq]

variable (V : Type (max u v w)) [AddCommGroup V] [Module R V]

/-- The comodule of the trivial representation is the trivial comodule. -/
theorem representationComodule_trivial [Group G] :
    representationComodule R (Representation.trivial R G V) =
      Comodule.trivial (R := R) (C := coordinateRing R G) (M := V) := by
  classical
  apply Comodule.ext
  apply LinearMap.ext
  intro v
  rw [representationComodule_coact_apply, Comodule.trivial_coact_apply]
  simp only [Representation.trivial_apply, ← TensorProduct.tmul_sum, sum_delta]

end Indicators



section Points

variable (R : Type u) [CommRing R] (G : Type v) [Group G] [Fintype G]
variable (V : Type w) [AddCommGroup V] [Module R V] [Comodule R (coordinateRing R G) V]

/-- A comodule over the coordinate ring of a finite group is the comodule of its
base-point representation. -/
theorem representationComodule_basePointsRepresentation :
    representationComodule R
      ((Comodule.basePointsRepresentation (H := coordinateRing R G) V).comp (toPoints R G)) =
      (inferInstance : Comodule R (coordinateRing R G) V) := by
  classical
  have hb (x : coordinateRing R G) : ∑ g, (eval R G g).toLinearMap x • delta R G g = x := by
    apply (functionAlgEquiv R G).injective
    ext g
    simp [eval_apply, Finset.sum_ite_eq]
  apply Comodule.ext
  apply LinearMap.ext
  intro m
  rw [representationComodule_coact_apply]
  refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans
    (LinearMap.sum_tensorComponent_tmul (delta R G) (fun g ↦ (eval R G g).toLinearMap) hb
      (Comodule.coact (R := R) (C := coordinateRing R G) m))
  congr 1
  simpa only [MonoidHom.comp_apply, toPoints_apply] using
    (Comodule.basePointsRepresentation_apply_eq_tensorComponent (toPoints R G g) m)

end Points

section Evaluation

variable (R : Type u) [CommRing R] {G : Type v} [Finite G]
variable {V : Type (max u v w)} [AddCommGroup V] [Module R V]

/-- Evaluation on a reassociated tensor contracts the last two coordinate factors and scales
the evaluation on the remaining entries. -/
private theorem evalCochains_assoc_symm (n : ℕ)
    (c : hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n)
    (t : coordinateRing R G ⊗[R] coordinateRing R G) (g : Fin (n + 2) → G) :
    evalCochains.{u, v, w} R G V (n + 2)
        ((TensorProduct.assoc R (hochschildCochains.{u, max u v, max u v w} R
          (coordinateRing R G) V n) (coordinateRing R G) (coordinateRing R G)).symm (c ⊗ₜ[R] t)) g =
      Algebra.TensorProduct.lift (eval R G (g (Fin.last n).castSucc))
        (eval R G (g (Fin.last (n + 1)))) (fun _ _ ↦ .all _ _) t •
          evalCochains.{u, v, w} R G V n c (Fin.init (Fin.init g)) := by
  induction t with
  | add t t' h h' =>
    simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, add_smul, h, h']
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.lift_tmul, eval_apply, eval_apply,
      mul_comm, mul_smul]
    exact (evalCochains_succ_tmul ..).trans (congrArg _ (evalCochains_succ_tmul ..))

variable [Monoid G] [Comodule R (coordinateRing R G) V]

/-- A Hochschild coface other than the first multiplies two adjacent group elements, or forgets
the last group element. -/
theorem evalCochains_hochschildCoface_succ (n : ℕ) (j : Fin (n + 1))
    (c : hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n)
    (g : Fin (n + 1) → G) :
    evalCochains.{u, v, w} R G V (n + 1) (hochschildCoface R (coordinateRing R G) V n j.succ c) g =
      evalCochains.{u, v, w} R G V n c (Fin.contractNth j (· * ·) g) := by
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, hochschildCoface_last_apply, evalCochains_succ_tmul, Fin.contractNth_last,
      map_one, Pi.one_apply, one_smul]
  | cast j =>
    induction n with
    | zero => exact j.elim0
    | succ n ih =>
      rw [Fin.succ_castSucc]
      induction c using TensorProduct.inductionOn with
      | add c c' h h' => simp only [map_add, Pi.add_apply, h, h']
      | tmul c h =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, hochschildCoface_succ_castSucc_last_tmul, evalCochains_assoc_symm,
            evalCochains_succ_tmul, Fin.contractNth_castSucc_last_apply_last,
            Fin.init_contractNth_castSucc,
            Fin.contractNth_last]
          refine congrArg (· • _) ?_
          rw [← AlgHom.convMul_apply, ← eval_mul, eval_apply]
        | cast j =>
          rw [Fin.succ_castSucc, hochschildCoface_succ_castSucc_castSucc, evalCochains_succ_tmul,
            Fin.contractNth_castSucc_castSucc_apply_last, Fin.init_contractNth_castSucc]
          refine (evalCochains_succ_tmul ..).trans ?_
          exact congrArg _ ((congrArg (evalCochains.{u, v, w} R G V (n + 1) · (Fin.init g))
            (by rw [Fin.succ_castSucc])).trans (ih c (Fin.init g) j))

end Evaluation

section Differential

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [Fintype G]
variable {V : Type (max u v w)} [AddCommGroup V] [Module R V] (ρ : Representation R G V)

/-- The first Hochschild coface is the action of the first group element. -/
theorem evalCochains_hochschildCoface_zero (n : ℕ)
    (c : hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n)
    (g : Fin (n + 1) → G) :
    letI := representationComodule R ρ
    evalCochains.{u, v, w} R G V (n + 1) (hochschildCoface R (coordinateRing R G) V n 0 c) g =
      ρ (g 0) (evalCochains.{u, v, w} R G V n c fun i ↦ g i.succ) := by
  classical
  let := representationComodule R ρ
  induction n with
  | zero =>
    refine (congrArg (evalCochains.{u, v, w} R G V 1 · g)
      ((LinearMap.congr_fun (hochschildCoface_zero_castSucc R (coordinateRing R G) V 0) c).trans
        (representationComodule_coact_apply R ρ c))).trans ?_
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single (g 0)]
    · exact (evalCochains_succ_tmul ..).trans (by simp; rfl)
    · intro h _ hh
      exact (evalCochains_succ_tmul ..).trans (by simp [hh.symm])
    · simp
  | succ n ih =>
    have h0 : (0 : Fin (n + 3)) = (0 : Fin (n + 1)).castSucc.castSucc := rfl
    rw [h0, hochschildCoface_succ_castSucc_castSucc]
    induction c using TensorProduct.inductionOn with
    | add c c' h h' => simp only [map_add, Pi.add_apply, h, h']
    | tmul c h =>
      refine (evalCochains_succ_tmul ..).trans ?_
      refine (congrArg _ (ih c (Fin.init g))).trans ?_
      exact ((ρ (g 0)).map_smul _ _).symm.trans
        (congrArg (ρ (g 0)) (evalCochains_succ_tmul R G V n c h fun i ↦ g i.succ).symm)

/-- The Hochschild differential is the inhomogeneous differential of group cohomology. -/
theorem evalCochains_hochschildDifferential (n : ℕ)
    (c : hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n)
    (g : Fin (n + 1) → G) :
    letI := representationComodule R ρ
    evalCochains.{u, v, w} R G V (n + 1)
        (hochschildDifferential R (coordinateRing R G) V n c) g =
      ρ (g 0) (evalCochains.{u, v, w} R G V n c fun i ↦ g i.succ) +
        ∑ j : Fin (n + 1), (-1 : R) ^ ((j : ℕ) + 1) •
          evalCochains.{u, v, w} R G V n c (Fin.contractNth j (· * ·) g) := by
  let := representationComodule R ρ
  rw [hochschildDifferential_apply, Fin.sum_univ_succ, map_add, Pi.add_apply, map_sum,
    Finset.sum_apply]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul, evalCochains_hochschildCoface_zero]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, Pi.smul_apply, evalCochains_hochschildCoface_succ, Fin.val_succ,
      ← Int.cast_smul_eq_zsmul R]
    push_cast
    rfl

end Differential

section GeneralDifferential

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [Finite G]
variable {V : Type (max u v w)} [AddCommGroup V] [Module R V]

/-- The differential comparison for an arbitrary comodule over the constant group. -/
theorem evalCochains_hochschildDifferential_of_comodule
    [Comodule R (coordinateRing R G) V] (n : ℕ)
    (c : hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n)
    (g : Fin (n + 1) → G) :
    evalCochains.{u, v, w} R G V (n + 1)
        (hochschildDifferential R (coordinateRing R G) V n c) g =
      (Comodule.basePointsRepresentation (H := coordinateRing R G) V (toPoints R G (g 0)))
        (evalCochains.{u, v, w} R G V n c fun i ↦ g i.succ) +
        ∑ j : Fin (n + 1), (-1 : R) ^ ((j : ℕ) + 1) •
          evalCochains.{u, v, w} R G V n c (Fin.contractNth j (· * ·) g) := by
  let := Fintype.ofFinite G
  have h := evalCochains_hochschildDifferential R
    ((Comodule.basePointsRepresentation (H := coordinateRing R G) V).comp (toPoints R G)) n c g
  have he := congrArg (fun s : Comodule R (coordinateRing R G) V ↦
    letI := s
    hochschildDifferential R (coordinateRing R G) V n c)
    (representationComodule_basePointsRepresentation R G V)
  exact (congrArg (fun z ↦ evalCochains.{u, v, w} R G V (n + 1) z g) he.symm).trans h

end GeneralDifferential

section Comparison

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep.{u} R G)

/-- The Hochschild complex of a representation of a finite group `G`, as a comodule over the
coordinate ring of the constant group, is the complex of inhomogeneous cochains of `G`. -/
def hochschildComplexIso :
    letI := representationComodule R A.ρ
    hochschildComplex.{u, u, u} R (coordinateRing R G) A.V ≅
      groupCohomology.inhomogeneousCochains A :=
  letI := representationComodule R A.ρ
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (evalCochains.{u, u, u} R G A.V n).toModuleIso) (by
      rintro i j ⟨rfl⟩
      rw [hochschildComplex_d, groupCohomology.inhomogeneousCochains.d_def]
      ext c g
      exact ((evalCochains_hochschildDifferential R A.ρ i c g).trans
        (_root_.inhomogeneousCochains.d_hom_apply A i _ g).symm).symm)

@[simp]
theorem hochschildComplexIso_hom_f (n : ℕ) :
    (hochschildComplexIso A).hom.f n =
      ModuleCat.ofHom (evalCochains.{u, u, u} R G A.V n).toLinearMap := (rfl)

@[simp]
theorem hochschildComplexIso_inv_f (n : ℕ) :
    (hochschildComplexIso A).inv.f n =
      ModuleCat.ofHom (evalCochains.{u, u, u} R G A.V n).symm.toLinearMap := (rfl)

/-- **The rational cohomology of a constant group is group cohomology.** -/
def cohomologyIsoGroupCohomology (n : ℕ) :
    letI := representationComodule R A.ρ
    cohomology.{u, u, u} R (coordinateRing R G) A.V n ≅ groupCohomology A n :=
  letI := representationComodule R A.ρ
  HomologicalComplex.homologyMapIso (hochschildComplexIso A) n

@[simp]
theorem cohomologyIsoGroupCohomology_hom (n : ℕ) :
    (cohomologyIsoGroupCohomology A n).hom =
      HomologicalComplex.homologyMap (hochschildComplexIso A).hom n := (rfl)

@[simp]
theorem cohomologyIsoGroupCohomology_inv (n : ℕ) :
    (cohomologyIsoGroupCohomology A n).inv =
      HomologicalComplex.homologyMap (hochschildComplexIso A).inv n := (rfl)

end Comparison

section ComoduleComparison

variable {R G : Type u} [CommRing R] [Group G] [Finite G]

/-- The complex of an arbitrary comodule computes ordinary group cochains. -/
def hochschildComplexIsoOfComodule
    (V : Type u) [AddCommGroup V] [Module R V] [Comodule R (coordinateRing R G) V] :
    hochschildComplex.{u, u, u} R (coordinateRing R G) V ≅
      groupCohomology.inhomogeneousCochains
        (Rep.of ((Comodule.basePointsRepresentation (H := coordinateRing R G) V).comp
          (toPoints R G))) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (evalCochains.{u, u, u} R G V n).toModuleIso) (by
      rintro i j ⟨rfl⟩
      rw [hochschildComplex_d, groupCohomology.inhomogeneousCochains.d_def]
      ext c g
      exact ((evalCochains_hochschildDifferential_of_comodule R i c g).trans
        (_root_.inhomogeneousCochains.d_hom_apply
          (Rep.of ((Comodule.basePointsRepresentation (H := coordinateRing R G) V).comp
            (toPoints R G))) i (evalCochains.{u, u, u} R G V i c) g).symm).symm)

/-- The cohomology comparison for an arbitrary comodule over a finite constant group. -/
noncomputable def cohomologyIsoGroupCohomologyOfComodule
    (V : Type u) [AddCommGroup V] [Module R V] [Comodule R (coordinateRing R G) V] (n : ℕ) :
    cohomology.{u, u, u} R (coordinateRing R G) V n ≅
      groupCohomology
        (Rep.of ((Comodule.basePointsRepresentation (H := coordinateRing R G) V).comp
          (toPoints R G))) n :=
  HomologicalComplex.homologyMapIso (hochschildComplexIsoOfComodule (G := G) (R := R) V) n

end ComoduleComparison

section Cyclic

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] [IsCyclic G]

/-- The positive even cohomology of a finite cyclic group with trivial coefficients is
nonzero if its order is not a unit in the coefficient ring. -/
theorem not_isZero_cohomology_of_isCyclic_of_not_isUnit
    (hG : ¬ IsUnit (Nat.card G : R)) {i : ℕ} [NeZero i] (hi : Even i) :
    letI := representationComodule R (Representation.trivial R G R)
    ¬ Limits.IsZero (cohomology.{u, u, u} R (coordinateRing R G) R i) := by
  let : CommGroup G := IsCyclic.commGroup
  intro h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let A : Rep.{u} R G := Rep.trivial R G R
  have hA : Limits.IsZero (groupCohomology A i) :=
    h.of_iso (cohomologyIsoGroupCohomology A i).symm
  have h1 : (1 : R) ∈ LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap := by
    simp [A, Rep.sub_hom, Rep.applyAsHom, Representation.trivial_apply]
  have h0 := (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A g hg i hi ⟨1, h1⟩).mp
    ((ModuleCat.subsingleton_of_isZero hA).elim _ _)
  obtain ⟨y, hy⟩ := h0
  have hy' : Representation.norm (Representation.trivial R G R) y = 1 := hy
  simp only [Representation.norm, LinearMap.sum_apply, Representation.isTrivial_apply] at hy'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hy'
  exact hG (IsUnit.of_mul_eq_one y hy')

end Cyclic

section Cyclic

variable {R G : Type u} [CommRing R] [Group G] [Finite G] [IsCyclic G]

/-- If the order of a finite cyclic group vanishes in a nontrivial coefficient ring, the
cohomology of its constant group with trivial coefficients is nonzero in every degree. -/
theorem not_isZero_cohomology_of_isCyclic [Nontrivial R] (hG : (Nat.card G : R) = 0)
    (i : ℕ) :
    letI := Comodule.trivial (R := R) (C := coordinateRing R G) (M := R)
    ¬ Limits.IsZero (cohomology.{u, u, u} R (coordinateRing R G) R i) := by
  let := Fintype.ofFinite G
  intro h
  have he := congrArg (fun s : Comodule R (coordinateRing R G) R ↦
    letI := s
    cohomology.{u, u, u} R (coordinateRing R G) R i)
    (representationComodule_trivial R G R)
  have hz : Limits.IsZero (groupCohomology (Rep.trivial R G R) i) :=
    h.of_iso ((cohomologyIsoGroupCohomology (Rep.trivial R G R) i).symm ≪≫ eqToIso he)
  have := ModuleCat.subsingleton_of_isZero hz
  have htor : Module.IsTorsionBy R R (Nat.card G : R) := fun x ↦ by rw [hG, zero_smul]
  have hr := Rep.FiniteCyclicGroup.finrank_groupCohomology_trivial_of_isTorsionBy
    R (G := G) R htor i
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_self] at hr
  exact Nat.zero_ne_one hr

end Cyclic

end

end TauCeti.ConstantGroup
