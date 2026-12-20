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
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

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
where the order of the group is zero does not vanish in any positive even degree.

## Main definitions

* `TauCeti.ConstantGroup.evalCochains`: the Hochschild cochains as functions on `Gⁿ`.
* `TauCeti.ConstantGroup.hochschildComplexIso`: the isomorphism of complexes.
* `TauCeti.ConstantGroup.cohomologyIsoGroupCohomology`: the isomorphism of the cohomology.

## Main results

* `TauCeti.ConstantGroup.evalCochains_hochschildDifferential`: the Hochschild differential is the
  inhomogeneous differential.
* `TauCeti.ConstantGroup.not_isZero_cohomology_of_isCyclic`: the cohomology of a cyclic group does
  not vanish in positive even degrees.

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

variable (R : Type u) [CommRing R] (G : Type v) [Fintype G]
variable (V : Type (max u v w)) [AddCommGroup V] [Module R V]

/-- A Hochschild cochain of the constant group as a function on `Gⁿ`: the cochain
`v ⊗ h₁ ⊗ ⋯ ⊗ hₙ` is the function `(g₁, …, gₙ) ↦ h₁(g₁) ⋯ hₙ(gₙ) v`. -/
def evalCochains : (n : ℕ) →
    hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n ≃ₗ[R] ((Fin n → G) → V)
  | 0 => (LinearEquiv.funUnique (Fin 0 → G) R V).symm
  | n + 1 =>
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

section Contraction

variable {G : Type v} (op : G → G → G) {n : ℕ}

private theorem contractNth_last (g : Fin (n + 1) → G) :
    Fin.contractNth (Fin.last n) op g = Fin.init g :=
  funext fun k ↦ Fin.contractNth_apply_of_lt _ _ _ _ k.isLt

private theorem contractNth_castSucc_last (g : Fin (n + 2) → G) :
    Fin.contractNth (Fin.last n).castSucc op g (Fin.last n) =
      op (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) :=
  Fin.contractNth_apply_of_eq _ _ _ _ rfl

private theorem init_contractNth_castSucc (j : Fin (n + 1)) (g : Fin (n + 2) → G) :
    Fin.init (Fin.contractNth j.castSucc op g) = Fin.contractNth j op (Fin.init g) :=
  rfl

private theorem contractNth_castSucc_castSucc_last (j : Fin n) (g : Fin (n + 2) → G) :
    Fin.contractNth j.castSucc.castSucc op g (Fin.last n) = g (Fin.last (n + 1)) :=
  Fin.contractNth_apply_of_gt _ _ _ _ j.isLt

end Contraction

section Differential

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [Fintype G]
variable {V : Type (max u v w)} [AddCommGroup V] [Module R V] (ρ : Representation R G V)

omit [Group G] in
/-- The comultiplication of the coordinate ring evaluates at two group elements as the product. -/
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
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, add_smul, ← h, ← h']
    rfl
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.lift_tmul, eval_apply, eval_apply,
      mul_comm, mul_smul]
    exact (evalCochains_succ_tmul ..).trans (congrArg _ (evalCochains_succ_tmul ..))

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

/-- A Hochschild coface other than the first multiplies two adjacent group elements, or forgets
the last group element. -/
theorem evalCochains_hochschildCoface_succ (n : ℕ) (j : Fin (n + 1))
    (c : hochschildCochains.{u, max u v, max u v w} R (coordinateRing R G) V n)
    (g : Fin (n + 1) → G) :
    letI := representationComodule R ρ
    evalCochains.{u, v, w} R G V (n + 1) (hochschildCoface R (coordinateRing R G) V n j.succ c) g =
      evalCochains.{u, v, w} R G V n c (Fin.contractNth j (· * ·) g) := by
  let := representationComodule R ρ
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, hochschildCoface_last_apply, evalCochains_succ_tmul, contractNth_last,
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
            evalCochains_succ_tmul, contractNth_castSucc_last, init_contractNth_castSucc,
            contractNth_last]
          refine congrArg (· • _) ?_
          rw [← AlgHom.convMul_apply, ← eval_mul, eval_apply]
        | cast j =>
          rw [Fin.succ_castSucc, hochschildCoface_succ_castSucc_castSucc, evalCochains_succ_tmul,
            contractNth_castSucc_castSucc_last, init_contractNth_castSucc]
          refine (evalCochains_succ_tmul ..).trans ?_
          exact congrArg _ ((congrArg (evalCochains.{u, v, w} R G V (n + 1) · (Fin.init g))
            (by rw [Fin.succ_castSucc])).trans (ih c (Fin.init g) j))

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

/-- **The rational cohomology of a constant group is group cohomology.** -/
def cohomologyIsoGroupCohomology (n : ℕ) :
    letI := representationComodule R A.ρ
    cohomology.{u, u, u} R (coordinateRing R G) A.V n ≅ groupCohomology A n :=
  letI := representationComodule R A.ρ
  HomologicalComplex.homologyMapIso (hochschildComplexIso A) n

end Comparison

section Cyclic

variable {R G : Type u} [CommRing R] [Nontrivial R] [CommGroup G] [Fintype G] [IsCyclic G]

/-- **Cohomology of a cyclic group in the modular case.** If the order of a finite cyclic group `G`
is zero in `R`, then the rational cohomology of the constant group `G` with trivial coefficients `R`
is not zero in any positive even degree. -/
theorem not_isZero_cohomology_of_isCyclic (hG : (Fintype.card G : R) = 0) {i : ℕ} [NeZero i]
    (hi : Even i) :
    letI := representationComodule R (Representation.trivial R G R)
    ¬ Limits.IsZero (cohomology.{u, u, u} R (coordinateRing R G) R i) := by
  intro h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let A : Rep.{u} R G := Rep.trivial R G R
  have hA : Limits.IsZero (groupCohomology A i) := h.of_iso (cohomologyIsoGroupCohomology A i).symm
  have h1 : (1 : R) ∈ LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap :=
    sub_eq_zero.mpr (Representation.isTrivial_apply (Representation.trivial R G R) g 1)
  have h0 := (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A g hg i hi ⟨1, h1⟩).mp
    ((ModuleCat.subsingleton_of_isZero hA).elim _ _)
  obtain ⟨y, hy⟩ := h0
  have hy' : Representation.norm (Representation.trivial R G R) y = 1 := hy
  simp only [Representation.norm, LinearMap.sum_apply, Representation.isTrivial_apply] at hy'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hG, zero_mul] at hy'
  exact zero_ne_one hy'

end Cyclic

end

end TauCeti.ConstantGroup
