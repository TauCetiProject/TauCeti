/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence.CentralCharacter.ActionCategory
public import TauCeti.Algebra.Lie.Current.AdjointLift.CompletedCoordinate
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Twist

/-!
# Loops and coordinate changes on smooth modules with a varying central character

Let `G` be an affine group over a field `K`, with finite-dimensional cotangent space and Lie algebra
`𝔤`, let `Φ` be an invariant symmetric form on `𝔤`, let `U = U(ĝ) / (ι K - a)` be the enveloping
algebra at the central value `a` of the residue central extension of `Φ`, and let `Û` be its
completion. The loops `g ∈ G(K⸨t⸩)` preserving `Φ` and the formal coordinates `φ` act on `U` and `Û`
by automorphisms `a_g` and `a_σ`, where `σ` substitutes the inverse coordinate `φ⁻¹`, and `(g, φ)`
acts by `a_g a_σ` for the semidirect product with `(g, φ) (h, ψ) = (g (φ • h), φ ψ)`.

Let the formal coordinates act on a type `X` of parameters, and let every `x : X` carry a character
`χ x` of the center of `Û`. Suppose that loops preserve every `χ x`, for instance because they fix
the center, and that coordinates move the characters along with the parameters:
`χ (φ • x) = χ x ∘ a_σ⁻¹`. In the motivating case `X` is the space of opers on the punctured disc
and `χ x` is the critical central character attached to an oper. Loops then twist the category of
modules with character `χ x`, while a coordinate carries it to the category for `χ (φ • x)`. Loops
and coordinates do not commute in general, so these functors are indexed by the semidirect product,
acting on `X` through its quotient of coordinates
(`TauCeti.CurrentAlgebra.loopSemidirectMulAction`).

* `TauCeti.CurrentAlgebra.loopSemidirectDiscreteFamily`: the discrete `Û`-modules with strict
  central character `χ x`, as a pseudofunctor out of the action groupoid of the semidirect product
  on `X`. The arrow of `(g, φ)` is the arrow of `φ` followed by that of `g`
  (`TauCeti.CurrentAlgebra.coordinateArrow_comp_loopArrow`), and these act by restriction of scalars
  along `a_σ⁻¹` and `a_g⁻¹`.
* `TauCeti.CurrentAlgebra.monoidalLeftAction_loopFunctor_comp_loopSemidirectDiscreteFamily`: over a
  fixed `x`, the family restricts to the coherent twisting action of loops on the modules with
  character `χ x`.
* `TauCeti.CurrentAlgebra.loopSemidirectCovarianceIso`: the covariance `T_φ ∘ T_g ≅ T_(φ • g) ∘ T_φ`
  of the loop twists `T_g` under the coordinate twists `T_φ`, with the identity as underlying maps.
* `TauCeti.CurrentAlgebra.loopSemidirectSmoothFamily`: the same family in terms of smooth
  `U`-modules, and `TauCeti.CurrentAlgebra.loopSemidirectFamilyEquivalence`: the equivalence between
  the two.

The families are abbreviations for the constructions of
`TauCeti.Algebra.Category.ModuleCat.CentralCharacter.ActionCategory` and
`TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence.CentralCharacter.ActionCategory`, so the
computations of their unit and composition comparisons and the linearity of their transport functors
apply.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.4–1.3.6, for the twists of categories of smooth modules by loops and coordinate changes, and
  §10.1, for the categories with the central character of an oper.
-/

public section

noncomputable section

open CategoryTheory Bicategory MonoidalCategory
-- The bicategory of pseudofunctors, strong transformations and modifications.
open scoped Pseudofunctor.StrongTrans LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe v

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}

/-- The semidirect product of the loops preserving `Φ` and the formal coordinates. -/
local notation "LS" =>
  Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate K

variable {X : Type*} [MulAction (FormalCoordinate K) X]

/-! ### The action groupoid -/

variable (K H Φ X) in
/-- The semidirect product of loops and formal coordinates acts on every type with an action of the
formal coordinates, through its projection to the coordinates. So loops act trivially. -/
abbrev loopSemidirectMulAction : MulAction LS X :=
  MulAction.compHom X SemidirectProduct.rightHom

attribute [local instance] loopSemidirectMulAction

/-- The pair `(g, φ)` moves a parameter by `φ`. -/
@[simp]
lemma loopSemidirectMulAction_smul_def (p : LS) (x : X) : p • x = p.right • x :=
  -- The action is pulled back along the projection to the coordinates, by definition.
  rfl

variable (K H Φ) in
/-- The loops as automorphisms of `x` in the action groupoid of the semidirect product: the functor
sending a loop `g` to the arrow `x ⟶ x` labelled `(g, 1)`. -/
abbrev loopFunctor (x : X) : SingleObj (Derivation.adjointFormStabilizer K⸨X⸩ Φ) ⥤
    ActionCategory LS X :=
  ActionCategory.singleObjFunctor SemidirectProduct.inl x fun g ↦ by simp

/-- The arrow `x ⟶ x` of a loop `g`, labelled `(g, 1)`. -/
abbrev loopArrow (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (x : X) :
    ActionCategory.objEquiv LS X x ⟶ ActionCategory.objEquiv LS X x :=
  Functor.Elements.homMk (SemidirectProduct.inl g) (one_smul (FormalCoordinate K) x)

variable (H Φ) in
/-- The arrow `x ⟶ φ • x` of a formal coordinate `φ`, labelled `(1, φ)`. -/
abbrev coordinateArrow (φ : FormalCoordinate K) (x : X) :
    ActionCategory.objEquiv LS X x ⟶ ActionCategory.objEquiv LS X (φ • x) :=
  Functor.Elements.homMk (SemidirectProduct.inr φ) rfl

/-- The arrow of the pair `(g, φ)` is the arrow of the coordinate `φ` followed by that of the loop
`g`. -/
lemma coordinateArrow_comp_loopArrow (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ)
    (φ : FormalCoordinate K) (x : X) :
    coordinateArrow H Φ φ x ≫ loopArrow g (φ • x) = Functor.Elements.homMk (⟨g, φ⟩ : LS) rfl :=
  Functor.Elements.hom_ext (SemidirectProduct.mk_eq_inl_mul_inr φ g).symm

/-- **Loops and coordinates commute up to the action of coordinates on loops**: the loop `g`
followed by the coordinate `φ` is the coordinate `φ` followed by the loop `φ • g`. -/
theorem commSq_loopArrow_coordinateArrow (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ)
    (φ : FormalCoordinate K) (x : X) :
    CommSq (loopArrow g x) (coordinateArrow H Φ φ x) (coordinateArrow H Φ φ x)
      (loopArrow (φ • g) (φ • x)) :=
  ActionCategory.commSq_inl_inr rfl rfl rfl rfl

/-! ### The family of discrete modules -/

variable (χ : X → (Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K))
  (hL : ∀ (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (x : X),
    (χ x).comp (Subalgebra.centerCongr
      ((loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ x)
  (hC : ∀ (φ : FormalCoordinate K) (x : X), χ (φ • x) =
    (χ x).comp (Subalgebra.centerCongr
      (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv).symm).toAlgHom)

include hL hC in
/-- If loops preserve the characters and coordinates transport them, then the characters are
compatible with the joint action of loops and coordinates. -/
theorem smul_eq_comp_centerCongr_loopSemidirectCompletedEnvelopingAut_symm (p : LS) (x : X) :
    χ (p • x) = (χ x).comp
      (Subalgebra.centerCongr (loopSemidirectCompletedEnvelopingAut hΦ hΦs a p).symm).toAlgHom :=
  smul_eq_comp_centerCongr_symm_of_inl_of_inr
    (fun g x ↦ by simp [hL]) (fun φ x ↦ by simp [hC]) p x

/-- **Loops and coordinate changes on discrete modules with a varying central character.** The
categories of discrete `Û`-modules with strict central character `χ x`, as a pseudofunctor out of
the action groupoid of the semidirect product of loops and coordinates on `X`. The pair `(g, φ)`
acts by restriction of scalars along `(a_g a_σ)⁻¹`, where `σ` substitutes the inverse coordinate
`φ⁻¹`. -/
abbrev loopSemidirectDiscreteFamily : LocallyDiscrete (ActionCategory LS X) ⥤ᵖ Cat :=
  discreteCentralCharacterFamily.{v} X (loopSemidirectCompletedEnvelopingAut hΦ hΦs a)
    continuous_loopSemidirectCompletedEnvelopingAut_symm χ
    (smul_eq_comp_centerCongr_loopSemidirectCompletedEnvelopingAut_symm χ hL hC)

/-- On underlying modules, a loop `g` acts by restriction of scalars along `a_g⁻¹`. -/
theorem loopSemidirectDiscreteFamily_map_loopArrow_comp_ι
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (x : X) :
    ((loopSemidirectDiscreteFamily.{v} χ hL hC).map (loopArrow g x).toLoc).toFunctor ⋙
        (discreteCentralCharacterModules (χ x)).ι =
      (discreteCentralCharacterModules (χ x)).ι ⋙
        ModuleCat.restrictScalars
          ((loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a g).symm.toRingHom := by
  rw [← loopSemidirectCompletedEnvelopingAut_inl]
  exact discreteCentralCharacterFamily_map_toFunctor_comp_ι _

/-- On underlying modules, a formal coordinate `φ` acts by restriction of scalars along `a_σ⁻¹`,
where `σ` substitutes the inverse coordinate `φ⁻¹`. -/
theorem loopSemidirectDiscreteFamily_map_coordinateArrow_comp_ι (φ : FormalCoordinate K) (x : X) :
    ((loopSemidirectDiscreteFamily.{v} χ hL hC).map (coordinateArrow H Φ φ x).toLoc).toFunctor ⋙
        (discreteCentralCharacterModules (χ (φ • x))).ι =
      (discreteCentralCharacterModules (χ x)).ι ⋙ ModuleCat.restrictScalars
        (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv).symm.toRingHom := by
  rw [← loopSemidirectCompletedEnvelopingAut_inr]
  exact discreteCentralCharacterFamily_map_toFunctor_comp_ι _

/-- **The family restricts to the action of loops on each fiber.** Over a fixed parameter `x`, the
arrows labelled `(g, 1)` act on the discrete `Û`-modules with central character `χ x` by the
coherent twisting action of loops. The two actions agree in all their data: action functors,
associators and unitors. -/
theorem monoidalLeftAction_loopFunctor_comp_loopSemidirectDiscreteFamily (x : X) :
    ((loopFunctor K H Φ x).toPseudofunctor.comp
        (loopSemidirectDiscreteFamily.{v} χ hL hC)).monoidalLeftAction =
      ((loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a
        ).discreteCentralCharacterMonoidalLeftAction (χ x)
        ((loopMaurerCartanAction K H Φ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
        (hL · x) := by
  rw [monoidalLeftAction_comp_discreteCentralCharacterFamily]
  congr 1
  ext
  simp

/-- **Covariance of the loop twists under coordinate changes**: `T_φ ∘ T_g ≅ T_(φ • g) ∘ T_φ`, from
the modules with central character `χ x` to those with central character `χ (φ • x)`. It is the
comparison of the family at the two factorizations of the arrow labelled `(φ • g, φ)`, and its
underlying maps are identities
(`TauCeti.discreteCentralCharacterFamily_isoMapOfCommSq_hom_app_hom_hom_apply`). -/
abbrev loopSemidirectCovarianceIso (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ)
    (φ : FormalCoordinate K) (x : X) :
    (loopSemidirectDiscreteFamily.{v} χ hL hC).map (loopArrow g x).toLoc ≫
        (loopSemidirectDiscreteFamily.{v} χ hL hC).map (coordinateArrow H Φ φ x).toLoc ≅
      (loopSemidirectDiscreteFamily.{v} χ hL hC).map (coordinateArrow H Φ φ x).toLoc ≫
        (loopSemidirectDiscreteFamily.{v} χ hL hC).map (loopArrow (φ • g) (φ • x)).toLoc :=
  (loopSemidirectDiscreteFamily.{v} χ hL hC).isoMapOfCommSq
    (commSq_loopArrow_coordinateArrow g φ x).toLoc

/-! ### The family of smooth modules -/

/-- **Loops and coordinate changes on smooth modules with a varying central character.** The
categories of smooth `U`-modules on which the center of `Û` acts through `χ x`, as a pseudofunctor
out of the action groupoid of the semidirect product of loops and coordinates on `X`. The pair
`(g, φ)` acts by restriction of scalars along the inverse of its action
`TauCeti.CurrentAlgebra.loopSemidirectEnvelopingAut` on `U`. -/
abbrev loopSemidirectSmoothFamily : LocallyDiscrete (ActionCategory LS X) ⥤ᵖ Cat :=
  ModuleTower.smoothCentralCharacterFamily.{v}
    (exists_forall_mul_mem_orderLeftIdeal_natCast Φ hΦ hΦs a) X
    (loopSemidirectEnvelopingAut hΦ hΦs a) (loopSemidirectCompletedEnvelopingAut hΦ hΦs a)
    (loopSemidirectCompletedEnvelopingAut_toLimQuotients hΦ hΦs a)
    continuous_loopSemidirectCompletedEnvelopingAut_symm χ
    (smul_eq_comp_centerCongr_loopSemidirectCompletedEnvelopingAut_symm χ hL hC)

/-- On underlying modules, a loop `g` acts by restriction of scalars along the inverse of its action
on `U`. -/
theorem loopSemidirectSmoothFamily_map_loopArrow_comp_ι
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (x : X) :
    ((loopSemidirectSmoothFamily.{v} χ hL hC).map (loopArrow g x).toLoc).toFunctor ⋙
        (smoothCentralCharacterModules (χ x)).ι =
      (smoothCentralCharacterModules (χ x)).ι ⋙
        ModuleCat.restrictScalars
          ((loopMaurerCartanAction K H Φ).envelopingAut hΦ hΦs a g).symm.toRingHom := by
  rw [← loopSemidirectEnvelopingAut_inl]
  exact ModuleTower.smoothCentralCharacterFamily_map_toFunctor_comp_ι _

/-- On underlying modules, a formal coordinate `φ` acts by restriction of scalars along the inverse
of the action on `U` of the substitution of the inverse coordinate `φ⁻¹`. -/
theorem loopSemidirectSmoothFamily_map_coordinateArrow_comp_ι (φ : FormalCoordinate K) (x : X) :
    ((loopSemidirectSmoothFamily.{v} χ hL hC).map (coordinateArrow H Φ φ x).toLoc).toFunctor ⋙
        (smoothCentralCharacterModules (χ (φ • x))).ι =
      (smoothCentralCharacterModules (χ x)).ι ⋙ ModuleCat.restrictScalars
        (coordinateEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv).symm.toRingHom := by
  rw [← loopSemidirectEnvelopingAut_inr]
  exact ModuleTower.smoothCentralCharacterFamily_map_toFunctor_comp_ι _

/-- Over a fixed parameter `x`, the arrows labelled `(g, 1)` act on the smooth `U`-modules with
central character `χ x` by the coherent twisting action of loops. -/
theorem monoidalLeftAction_loopFunctor_comp_loopSemidirectSmoothFamily (x : X) :
    ((loopFunctor K H Φ x).toPseudofunctor.comp
        (loopSemidirectSmoothFamily.{v} χ hL hC)).monoidalLeftAction =
      smoothCentralCharacterMonoidalLeftAction (χ x)
        ((loopMaurerCartanAction K H Φ).envelopingAut hΦ hΦs a)
        ((loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a)
        ((loopMaurerCartanAction K H Φ).completedEnvelopingAut_toCompletedEnveloping hΦ hΦs a)
        ((loopMaurerCartanAction K H Φ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
        (hL · x) := by
  rw [ModuleTower.monoidalLeftAction_comp_smoothCentralCharacterFamily]
  congr 1 <;> ext <;> simp

/-- **The discrete and the smooth presentations agree, compatibly with loops and coordinates.**
Restriction of scalars along `U → Û` is an equivalence of pseudofunctors, given over `x` by
`TauCeti.CurrentAlgebra.smoothCentralCharacterModulesEquivalence` for the character `χ x`. -/
abbrev loopSemidirectFamilyEquivalence :
    Bicategory.Equivalence (loopSemidirectDiscreteFamily.{v} χ hL hC)
      (loopSemidirectSmoothFamily.{v} χ hL hC) :=
  ModuleTower.discreteSmoothCentralCharacterFamilyEquivalence.{v}
    (exists_forall_mul_mem_orderLeftIdeal_natCast Φ hΦ hΦs a) X
    (loopSemidirectEnvelopingAut hΦ hΦs a) (loopSemidirectCompletedEnvelopingAut hΦ hΦs a)
    _ continuous_loopSemidirectCompletedEnvelopingAut_symm χ _

end TauCeti.CurrentAlgebra
