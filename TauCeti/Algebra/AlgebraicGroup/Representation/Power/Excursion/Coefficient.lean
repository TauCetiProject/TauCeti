/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Coefficient
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Pairing
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Excursion operators depend only on coefficient functions

Consider a coherent action of the representations of the powers of a split extension of a
finite constant group by `N` on an `R`-linear monoidal category. Assume the action is linear
over the representations of the powers of the quotient and the section is compatible with
the quotient map. Fix a finite family of legs and a tuple.

* `excursionPairing` pairs invariant vectors and functionals naturally on finite projective
  representations. Its values are excursion operators (`excursionPairing_apply`).
* `excursion_eq_of_coefficient_eq` identifies the operators of any two presentations of the
  same coefficient over a Dedekind domain when the coordinate ring of the power is flat.
  `excursion_eq_of_counit_comp` treats a presentation mapping to the regular comodule
  with the coefficient itself as vector and evaluation at the identity as functional.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem VIII.4.1, pp. 291–292, https://arxiv.org/abs/2102.13459.
* `LinearMap.SemiInvariantPairing.pairing_eq_of_matrixCoefficient_eq`.
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup

universe u v w x

namespace TauCeti.PowerRepAction.RepLinear

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}
  {I : Type} [Finite I] {n : H ⟶ N} {V : PowerRep R H I}
  {Γ : Type v} [Monoid Γ] {E : Type w} [Category.{x} E] [MonoidalCategory E]
  [Preadditive E] [Linear R E] {T : PowerRepAction R H Γ E} {Q : Type u} [Group Q] [Finite Q]
  {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)
  {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))

/-- The natural pairing of diagonal invariant vectors and functionals at a fixed tuple. -/
noncomputable def excursionPairing (γ : I → Γ) :
    (diagonalHom n I).hom.toAlgHom.toLinearMap.SemiInvariantPairing 1 1 (End (𝟙_ E))
      (isProjective.{u, u, u} R (tensorPower R H I)) where
  pairing V hV := (L.excursion h hp ⟨V, hV⟩ γ).compl₁₂
    ((diagonalVectorEquiv n ⟨V, hV⟩).symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _
        (PowerRep.diagonalInvariants_eq_semiInvariants n
          (⟨V, hV⟩ : PowerRep R H I))).symm.toLinearMap)
    ((diagonalFunctionalEquiv n ⟨V, hV⟩).symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ (PowerRep.diagonalInvariantFunctionals_eq_semiInvariantFunctionals
        n (⟨V, hV⟩ : PowerRep R H I))).symm.toLinearMap)
  naturality {V W} hV hW i m φ := by
    let g : (⟨V, hV⟩ : PowerRep R H I) ⟶ ⟨W, hW⟩ := ObjectProperty.homMk (FGComoduleCat.ofHom i)
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    refine Eq.trans ?_ ((L.excursion_comp_map h hp g γ
      ((diagonalVectorEquiv n ⟨V, hV⟩).symm ((LinearEquiv.ofEq _ _
        (PowerRep.diagonalInvariants_eq_semiInvariants n
          (⟨V, hV⟩ : PowerRep R H I))).symm m))
      ((diagonalFunctionalEquiv n ⟨W, hW⟩).symm ((LinearEquiv.ofEq _ _
        (PowerRep.diagonalInvariantFunctionals_eq_semiInvariantFunctionals n
          (⟨W, hW⟩ : PowerRep R H I))).symm φ))).trans ?_)
    · refine congrArg (fun a ↦ L.excursion h hp ⟨W, hW⟩ γ a _) ?_
      apply (diagonalVectorEquiv n ⟨W, hW⟩).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [diagonalVectorEquiv_comp_map, LinearEquiv.apply_symm_apply]
      -- Corestriction keeps the carrier, so both sides are the same linear map by definition.
      -- The underlying comodule morphism of `g` is `i` by definition.
      rfl
    · apply congrArg
      apply (diagonalFunctionalEquiv n ⟨V, hV⟩).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [diagonalFunctionalEquiv_map_comp, LinearEquiv.apply_symm_apply]
      -- Corestriction keeps the carrier, so both sides are the same linear map by definition.
      -- The underlying comodule morphism of `g` is `i` by definition.
      rfl

/-- At the vector and functional of a datum the pairing gives its excursion operator. -/
@[simp↓]
theorem excursionPairing_apply (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    (L.excursionPairing h hp γ).pairing V.obj V.property
      (LinearEquiv.ofEq _ _ (V.diagonalInvariants_eq_semiInvariants n)
        (diagonalVectorEquiv n V α))
      (LinearEquiv.ofEq _ _ (V.diagonalInvariantFunctionals_eq_semiInvariantFunctionals n)
        (diagonalFunctionalEquiv n V β)) = L.excursion h hp V γ α β := by
  simp only [excursionPairing, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- Over a Dedekind domain with flat coordinate ring of the power, equal coefficient functions
give equal excursion operators at each fixed tuple. -/
theorem excursion_eq_of_coefficient_eq [IsDedekindDomain R] [Module.Flat R (tensorPower R H I)]
    {W : PowerRep R H I} (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (α' : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj W)
    (β' : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _)
    (hc : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) =
      W.coefficient β'.hom.hom.toLinearMap (α'.hom.hom.toLinearMap (1 : R))) :
    L.excursion h hp V γ α β = L.excursion h hp W γ α' β' := by
  refine (L.excursionPairing_apply h hp γ α β).symm.trans (Eq.trans ?_
    (L.excursionPairing_apply h hp γ α' β'))
  have he := (PowerRep.coefficient_def V _ _).symm.trans
    (hc.trans (PowerRep.coefficient_def W _ _))
  refine (L.excursionPairing h hp γ).pairing_eq_of_matrixCoefficient_eq ?_
    V.property W.property _ _ _ _ (by
      simpa only [LinearEquiv.coe_ofEq_apply, diagonalFunctionalEquiv_apply,
        diagonalVectorEquiv_apply] using he)
  intro U i hi
  have : Module.IsTorsionFree R U := Function.Injective.moduleIsTorsionFree i hi (map_smul i)
  have : Module.FinitePresentation R U := Module.finitePresentation_of_finite R U
  exact (isProjective_iff U).mpr Module.Flat.projective_of_finitePresentation

/-- Over a Dedekind domain with flat coordinate ring of the power, a presentation mapping to the
regular comodule with vector the given coefficient and functional the counit gives the same
operator. This applies in particular to the inclusion of a finite projective subcomodule. -/
theorem excursion_eq_of_counit_comp [IsDedekindDomain R] [Module.Flat R (tensorPower R H I)]
    {W : PowerRep R H I} (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (α' : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj W)
    (β' : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _)
    (j : Comodule.Hom R (tensorPower R H I) W.obj (tensorPower R H I))
    (hα : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) =
      j (α'.hom.hom.toLinearMap (1 : R)))
    (hβ : β'.hom.hom.toLinearMap = Coalgebra.counit (R := R) ∘ₗ j.toLinearMap) :
    L.excursion h hp V γ α β = L.excursion h hp W γ α' β' := by
  refine L.excursion_eq_of_coefficient_eq h hp γ α β α' β' (hα.trans (Eq.symm ?_))
  refine (PowerRep.coefficient_def W _ _).trans ?_
  exact (congrArg (fun φ : Module.Dual R W.obj ↦
    Comodule.matrixCoefficient (C := tensorPower R H I) φ (α'.hom.hom.toLinearMap (1 : R)))
      hβ).trans (Comodule.matrixCoefficient_counit_comp j _)

end TauCeti.PowerRepAction.RepLinear
