/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter.Universal.Projection
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.Basic
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.SemidirectInvariants

/-!
# Excursion families are pseudocharacters with prescribed projection

Let `H` be a commutative Hopf algebra over a commutative ring `R`, let a finite group `Q` act on `H`
by `ρ : Q →* Aut H`, and let `J = Spec H ⋊ Q_R`. Let `η : Γ → Q` be a homomorphism. Two objects
describe the conjugation invariants of the lifts of `η` to `J`:

* the excursion families for `η`, which use the natural functions on tuples in the groups
  `H(A) ⋊ Q`. The invariant word algebra of `η` represents them;
* the pseudocharacters of `Γ` for conjugation by the normal factor `Spec H` of `J`, with the
  projection `η`. The quotient of the universal algebra by the component equations represents them.

This file proves that they are the same, and that the two representing algebras are isomorphic. The
condition of an excursion family on the functions of the coordinates in `Q` is the condition of a
pseudocharacter on the component idempotents. A crossed cocycle `c` for `η` gives the homomorphism
`γ ↦ (c γ, η γ)` to the points of `J`, and the excursion family of `c` corresponds to the
pseudocharacter of this homomorphism.

If `Spec H` is connected and `Q_R` is the group of components, then `Spec H` is the identity
component of `J`. Then the second object is the one of Quast for the generalized reductive group
`J`, and the first one is the one of Fargues and Scholze. No condition on `H` is necessary for the
comparison, and no continuity is imposed.

## Main definitions

* `TauCeti.ConstantGroup.excursionFamilyEquiv`: excursion families are pseudocharacters with
  prescribed projection.
* `TauCeti.ConstantGroup.projectedUniversalAlgebraEquiv`: the isomorphism of the representing
  algebras.

## Main results

* `TauCeti.ConstantGroup.coe_excursionFamilyEquiv_map`,
  `TauCeti.ConstantGroup.coe_excursionFamilyEquiv_comap`: naturality in the coefficients and in the
  group.
* `TauCeti.ConstantGroup.coe_excursionFamilyEquiv_ofCocycle`: the comparison for crossed cocycles.
* `TauCeti.ConstantGroup.projectedUniversalAlgebraEquiv_map`: the isomorphism of algebras is natural
  in the group.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.3.7.
* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definition 3.1 and Theorem 3.20.
-/

public section

noncomputable section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.ConstantGroup

universe u w

variable {R : Type u} [CommRing R] {Q : Type u} [Finite Q] [Group Q]
  {H : _root_.CommHopfAlgCat.{u} R} {ρ : Q →* Aut H} {n : ℕ}

/-! ### Excursion families -/

section Families

variable [DecidableEq Q] {Γ : Type w} [MulOne Γ] {η : Γ →* Q} {A B : Type*} [Semiring A]
  [Algebra R A] [Semiring B] [Algebra R B]

/-- **Excursion families are pseudocharacters with prescribed projection.** The excursion families
for `η : Γ → Q` with values in `A` are in bijection with the pseudocharacters of `Γ` for conjugation
by the normal factor of `Spec H ⋊ Q_R` that have the projection `η`. The two forms of invariant
functions correspond by `TauCeti.ConstantGroup.semidirectInvariantsEquiv`. -/
def excursionFamilyEquiv :
    InvariantWordAlgebra.ExcursionFamily
      (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _) (pointsFunctorAction ρ)
      (map_pointsFunctorAction ρ) η A ≃
    {Θ : RelativePseudocharacter (action ρ).coordinateInl.hom Γ A //
      Θ.HasProjection (action ρ).coordinateInl_coordinateRightHom η} where
  toFun Θ := ⟨{
      toAlgHom n := (Θ.toAlgHom n).comp (semidirectInvariantsEquiv ρ n).toAlgHom
      toAlgHom_reindexInvariants ζ f γ := by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, semidirectInvariantsEquiv_reindexInvariants]
        exact Θ.toAlgHom_reindex ζ _ γ
      toAlgHom_mergeInvariants f γ := by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, semidirectInvariantsEquiv_mergeInvariants]
        exact Θ.toAlgHom_substitute_mulLast _ γ },
    RelativePseudocharacter.hasProjection_iff.mpr fun γ ↦ by
      rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, semidirectInvariantsEquiv_componentIdempotent,
        Θ.toAlgHom_componentFunctions]
      simp [Function.comp_def]⟩
  invFun Θ := .ofSingle
    (fun n ↦ (Θ.val.toAlgHom n).comp (semidirectInvariantsEquiv ρ n).symm.toAlgHom)
    (fun ζ F γ ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        semidirectInvariantsEquiv_symm_reindex, Θ.val.toAlgHom_reindexInvariants])
    (fun F γ ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        semidirectInvariantsEquiv_symm_substitute_mulLast, Θ.val.toAlgHom_mergeInvariants])
    fun γ ↦ by
      rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        semidirectInvariantsEquiv_symm_componentFunctions_single,
        Θ.property.toAlgHom_componentIdempotent, ite_eq_left rfl]
  left_inv Θ := InvariantWordAlgebra.ExcursionFamily.ext_apply fun n F γ ↦ by
    rw [InvariantWordAlgebra.ExcursionFamily.ofSingle_toAlgHom]
    exact congrArg (Θ.toAlgHom n · γ) ((semidirectInvariantsEquiv ρ n).apply_symm_apply F)
  right_inv Θ := Subtype.ext <| RelativePseudocharacter.ext_apply fun n f γ ↦ by
    simp only [InvariantWordAlgebra.ExcursionFamily.ofSingle_toAlgHom]
    exact congrArg (Θ.val.toAlgHom n · γ) ((semidirectInvariantsEquiv ρ n).symm_apply_apply f)

/-- The pseudocharacter of an excursion family `Θ` has at `f` the value of `Θ` at the natural
function of `f`. -/
theorem excursionFamilyEquiv_toAlgHom_apply (Θ : InvariantWordAlgebra.ExcursionFamily
      (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _) (pointsFunctorAction ρ)
      (map_pointsFunctorAction ρ) η A)
    (f : (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    (excursionFamilyEquiv Θ).val.toAlgHom n f γ =
      Θ.toAlgHom n (semidirectInvariantsEquiv ρ n f) γ :=
  (rfl)

/-- The excursion family of a pseudocharacter `Θ` has at a natural function the value of `Θ` at the
corresponding function on `(Spec H ⋊ Q_R)ⁿ`. -/
theorem excursionFamilyEquiv_symm_toAlgHom_apply
    (Θ : {Θ : RelativePseudocharacter (action ρ).coordinateInl.hom Γ A //
      Θ.HasProjection (action ρ).coordinateInl_coordinateRightHom η})
    (F : semidirectInvariants ρ n) (γ : Fin n → Γ) :
    (excursionFamilyEquiv.symm Θ).toAlgHom n F γ =
      Θ.val.toAlgHom n ((semidirectInvariantsEquiv ρ n).symm F) γ := by
  obtain ⟨Θ, rfl⟩ := excursionFamilyEquiv.surjective Θ
  rw [Equiv.symm_apply_apply, excursionFamilyEquiv_toAlgHom_apply, AlgEquiv.apply_symm_apply]

/-- The bijection commutes with the change of coefficients. -/
theorem coe_excursionFamilyEquiv_map (φ : A →ₐ[R] B) (Θ : InvariantWordAlgebra.ExcursionFamily
      (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _) (pointsFunctorAction ρ)
      (map_pointsFunctorAction ρ) η A) :
    (excursionFamilyEquiv (Θ.map φ)).val = (excursionFamilyEquiv Θ).val.map φ :=
  RelativePseudocharacter.ext_apply fun n f γ ↦ by
    rw [excursionFamilyEquiv_toAlgHom_apply, RelativePseudocharacter.map_apply,
      excursionFamilyEquiv_toAlgHom_apply]
    exact Θ.map_apply φ _ γ

/-- The bijection commutes with the restriction along a homomorphism over `Q`. -/
theorem coe_excursionFamilyEquiv_comap {Γ' : Type*} [MulOne Γ'] {η' : Γ' →* Q} (g : Γ →* Γ')
    (hg : η'.comp g = η) (Θ : InvariantWordAlgebra.ExcursionFamily
      (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _) (pointsFunctorAction ρ)
      (map_pointsFunctorAction ρ) η' A) :
    (excursionFamilyEquiv (Θ.comap g hg)).val = (excursionFamilyEquiv Θ).val.comap g :=
  RelativePseudocharacter.ext_apply fun n f γ ↦ by
    rw [excursionFamilyEquiv_toAlgHom_apply, RelativePseudocharacter.comap_apply,
      excursionFamilyEquiv_toAlgHom_apply]
    exact Θ.comap_apply g hg _ γ

/-- The excursion family of a crossed cocycle `c` corresponds to the pseudocharacter of the
homomorphism `γ ↦ (c γ, η γ)` to the points of `Spec H ⋊ Q_R`. -/
theorem coe_excursionFamilyEquiv_ofCocycle {Γ : Type w} [Monoid Γ] {η : Γ →* Q}
    {A : CommAlgCat.{u} R} (c : CrossedCocycle ((pointsAction ρ A).comp η)) :
    (excursionFamilyEquiv (InvariantWordAlgebra.ExcursionFamily.ofCocycle
      (N := (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _))
      (φ := pointsFunctorAction ρ) (hφ := map_pointsFunctorAction ρ) c)).val =
    RelativePseudocharacter.ofHom (action ρ).coordinateInl.hom
      ((semidirectPoint ρ A).comp c.toSemidirectHom) :=
  RelativePseudocharacter.ext_apply fun n f γ ↦ by
    rw [excursionFamilyEquiv_toAlgHom_apply, RelativePseudocharacter.ofHom_apply]
    exact (InvariantWordAlgebra.ExcursionFamily.ofCocycle_apply c _ γ).trans
      (semidirectInvariantsEquiv_apply ρ f A _)

end Families

/-! ### The representing algebras -/

section Algebras

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {η : Γ →* Q} {η' : Γ' →* Q}

variable (ρ η) in
/-- **The invariant word algebra represents pseudocharacters with prescribed projection.** The
quotient of the universal algebra of pseudocharacters by the component equations for `η : Γ → Q` is
isomorphic to the invariant word algebra of `η`. -/
def projectedUniversalAlgebraEquiv :
    RelativePseudocharacter.ProjectedUniversalAlgebra
        (action ρ).coordinateInl_coordinateRightHom η ≃ₐ[R]
      InvariantWordAlgebra (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _)
        (pointsFunctorAction ρ) (map_pointsFunctorAction ρ) η :=
  haveI := Classical.decEq Q
  .ofAlgHom
    (RelativePseudocharacter.projectedHomEquiv.symm
      (excursionFamilyEquiv (.universal _ _ _ η)))
    (InvariantWordAlgebra.ExcursionFamily.homEquiv.symm <| excursionFamilyEquiv.symm
      ⟨_, RelativePseudocharacter.hasProjection_projectedUniversal _ η⟩)
    (InvariantWordAlgebra.hom_ext fun γ F ↦ by
      rw [AlgHom.comp_apply, InvariantWordAlgebra.ExcursionFamily.homEquiv_symm_ι,
        excursionFamilyEquiv_symm_toAlgHom_apply,
        RelativePseudocharacter.projectedHomEquiv_symm_projectedUniversal,
        excursionFamilyEquiv_toAlgHom_apply, AlgEquiv.apply_symm_apply,
        InvariantWordAlgebra.ExcursionFamily.universal_apply, AlgHom.id_apply])
    (RelativePseudocharacter.ProjectedUniversalAlgebra.algHom_ext _ fun n f γ ↦ by
      rw [AlgHom.comp_apply, RelativePseudocharacter.projectedHomEquiv_symm_projectedUniversal,
        excursionFamilyEquiv_toAlgHom_apply,
        InvariantWordAlgebra.ExcursionFamily.universal_apply,
        InvariantWordAlgebra.ExcursionFamily.homEquiv_symm_ι,
        excursionFamilyEquiv_symm_toAlgHom_apply, AlgEquiv.symm_apply_apply, AlgHom.id_apply])

/-- The isomorphism sends the value of the universal pseudocharacter with the projection `η` at `f`
and `γ` to the class at `γ` of the natural function of `f`. -/
theorem projectedUniversalAlgebraEquiv_projectedUniversal
    (f : (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    projectedUniversalAlgebraEquiv ρ η
        ((RelativePseudocharacter.projectedUniversal _ η).toAlgHom n f γ) =
      InvariantWordAlgebra.ι _ _ _ η γ (semidirectInvariantsEquiv ρ n f) := by
  classical
  refine (RelativePseudocharacter.projectedHomEquiv_symm_projectedUniversal _ f γ).trans ?_
  rw [excursionFamilyEquiv_toAlgHom_apply, InvariantWordAlgebra.ExcursionFamily.universal_apply]

/-- The inverse isomorphism sends the class at `γ` of a natural function to the value of the
universal pseudocharacter with the projection `η` at the corresponding function on
`(Spec H ⋊ Q_R)ⁿ`. -/
theorem projectedUniversalAlgebraEquiv_symm_ι (F : semidirectInvariants ρ n) (γ : Fin n → Γ) :
    (projectedUniversalAlgebraEquiv ρ η).symm (InvariantWordAlgebra.ι _ _ _ η γ F) =
      (RelativePseudocharacter.projectedUniversal _ η).toAlgHom n
        ((semidirectInvariantsEquiv ρ n).symm F) γ := by
  rw [AlgEquiv.symm_apply_eq, projectedUniversalAlgebraEquiv_projectedUniversal,
    AlgEquiv.apply_symm_apply]

/-- The isomorphism is natural in the group over `Q`. -/
theorem projectedUniversalAlgebraEquiv_map (g : Γ →* Γ') (hg : η'.comp g = η)
    (b : RelativePseudocharacter.ProjectedUniversalAlgebra
      (action ρ).coordinateInl_coordinateRightHom η) :
    projectedUniversalAlgebraEquiv ρ η'
        (RelativePseudocharacter.ProjectedUniversalAlgebra.map _ g hg b) =
      InvariantWordAlgebra.map _ _ _ g hg (projectedUniversalAlgebraEquiv ρ η b) := by
  obtain ⟨n, f, γ, rfl⟩ := RelativePseudocharacter.exists_projectedUniversal_eq _ b
  rw [RelativePseudocharacter.ProjectedUniversalAlgebra.map_projectedUniversal,
    projectedUniversalAlgebraEquiv_projectedUniversal,
    projectedUniversalAlgebraEquiv_projectedUniversal, InvariantWordAlgebra.map_ι]

/-- The evaluation of the invariant word algebra at a crossed cocycle `c` corresponds to the value
at the homomorphism `γ ↦ (c γ, η γ)` to the points of `Spec H ⋊ Q_R`. -/
theorem evalCocycle_projectedUniversalAlgebraEquiv {A : CommAlgCat.{u} R}
    (c : CrossedCocycle ((pointsAction ρ A).comp η))
    (f : (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    InvariantWordAlgebra.evalCocycle (N := (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _))
        (φ := pointsFunctorAction ρ) (hφ := map_pointsFunctorAction ρ) c
        (projectedUniversalAlgebraEquiv ρ η
          ((RelativePseudocharacter.projectedUniversal _ η).toAlgHom n f γ)) =
      tupleEval (S := A) (fun i ↦ semidirectPoint ρ A (c.toSemidirectHom (γ i))) f.val := by
  rw [projectedUniversalAlgebraEquiv_projectedUniversal]
  exact (InvariantWordAlgebra.evalCocycle_ι c γ _).trans (semidirectInvariantsEquiv_apply ρ f A _)

end Algebras

end TauCeti.ConstantGroup
