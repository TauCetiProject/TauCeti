/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Reduction
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Infinitesimal.Comparison
import TauCeti.Algebra.Category.ModuleCat.FirstOrderFamily.Constant
import TauCeti.CategoryTheory.Functor.Whiskering
import TauCeti.RingTheory.TensorProduct.MapMul

/-!
# Lifts of the critical categories of opers with compatible first-order data

Let `K` be a field of characteristic zero, and let `C_R(q)` be the critical category for `SL₂` of a
`PGL₂`-oper `q` over a local Artinian `K`-algebra `R` with residue field `K`. A relative lift, over
all such `R` or over those whose maximal ideal has `(n + 1)`-st power zero, is a coherent system of
functors `C_R(q) ⥤ C_R(q')` for all gauge transformations, compatible with base change. Its
infinitesimal system (`TauCeti.CurrentAlgebra.InfinitesimalOperSystem`) consists of the transport
functors over the dual numbers along the *infinitesimal* arrows `f`, those which are the identity
modulo `ε`, and of isomorphisms between the reductions modulo `ε` of a module `M` and of its
transport. A first-order comparison (`TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Comparison`)
identifies the transport along `f` with restriction of scalars along `1 + ε D_f`, for a derivation
`D_f` of the completed enveloping algebra `Û`.

Both sides of a comparison do nothing modulo `ε`: the reduction of the transport of `M` is that of
`M` by the isomorphisms of the system, and the reduction of the restriction of scalars along
`1 + ε D_f` is that of `M` by `s ⊗ m ↦ s ⊗ m`. This file states the condition that a comparison
respects these identifications. It holds at the identities, and it is preserved by composition of
arrows, but it is not part of the definition of a comparison.

For a comparison with this property, the first-order deformations are transported as they should be.
Let `M` be a family over `K[ε]`, flat to first order, with reduction `N`. Its transport along `f` is
again a deformation of `N`, and its class in `Ext¹(N, N)` is the sum of the class of `M` and of the
class of the self-extension of `N` given by a derivation of `Û` over `f`. Any derivation `D` over
`f` can be taken here, not only the chosen `D_f`. In particular, the transport of the constant
family `K[ε] ⊗ N` has the class of the self-extension given by `D`.

A relative lift with a compatible comparison is called a first-order refinement here. There is one
type of these over all Artinian coefficients and one over jets of each order `n ≠ 0`, where `n = 2`
is the case of two-jets, and the first restricts to the others. The existence of such refinements is
stated as propositions, which are not proved. The inner and central automorphisms of the
self-extensions, and the second-order data over `K[ε, η]/(ε², η²)`, are not treated.

## Main definitions

* `TauCeti.CurrentAlgebra.InfinitesimalOperSystem.transportExtClass`: the extension class of a
  transported deformation.
* `TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Comparison.IsCompatibleWithReduction`: the
  compatibility of a comparison with reduction modulo `ε`.
* `TauCeti.CurrentAlgebra.ArtinianOperFirstOrderRefinement`,
  `TauCeti.CurrentAlgebra.JetOperFirstOrderRefinement`: the relative lifts over all Artinian
  coefficients, and over jets, with a compatible comparison.
* `TauCeti.CurrentAlgebra.ArtinianOperFirstOrderRefinement.toJet`: restriction to jets.
* `TauCeti.CurrentAlgebra.ArtinianOperFirstOrderRefinementConjecture`,
  `TauCeti.CurrentAlgebra.JetOperFirstOrderRefinementConjecture`: the statements that these types
  are nonempty.

## Main results

In the namespace `TauCeti.CurrentAlgebra.InfinitesimalOperSystem`:

* `transportExtClass_id`, `transportExtClass_comp` and `transportExtClass_naturality`: identities,
  composition and naturality.
* `Hom.transportExtClass_eq`: a morphism of infinitesimal systems identifies the classes of
  transported deformations.

In the namespace `TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Comparison`:

* `isCompatibleWithReductionAt_id` and `IsCompatibleWithReductionAt.comp`: compatibility holds at
  identities and is preserved by composition.

In its namespace `IsCompatibleWithReductionAt`:

* `transportExtClass_eq_add_extClass`: the sum formula for the derivation `D_f`.
* `transportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift`: the sum formula for any
  derivation over `f`.
* `transportExtClass_eq_extClass_of_iso_moduleCatBaseChange`: the class of the transport of a
  constant family.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the action of the Lie algebroid of the isomonodromy groupoid of opers
  by outer derivations, and the resulting self-extensions.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §10.1 and §10.3, for the conjectural
  equivalences between the categories attached to gauge equivalent opers.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TrivSqZeroExt CommAlgCat Derivation Abelian
open TauCeti.Deformation TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
open TauCeti.derivationLieAlgebra
open scoped DualNumber LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe u

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦs : Φ.IsSymm} {a : K}
  {h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}

attribute [local instance] specialLinearLoopAction

/- **Coefficients.** The algebra underlying `ArtinLocalAlg.dualNumbers K K` is `K[ε]`, and that
underlying `ArtinLocalAlg.residue K K` is `K`, by definition only. Reduction modulo `ε` is stated
for `dualNumbers K K`, and the first-order cocycle is over `K[ε]`. So the general lemmas are given
their coefficients `R` and their morphism `f` explicitly, and they are applied as terms, not by
rewriting. The comments below refer to this as the identification of the coefficients. -/

variable (hΦ hΦs h) in
/-- Restriction of scalars along `1 + ε D_f` does not change the reduction modulo `ε`, by
`s ⊗ m ↦ s ⊗ m`. -/
def infinitesimalOperCocycleReductionIso [Invertible (2 : K)]
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    ((infinitesimalOperCocycle hΦ hΦs h).transport.{u} f).functor ⋙
        infinitesimalOperReduction hΦ hΦs h q ≅ infinitesimalOperReduction hΦ hΦs h p :=
  -- This uses the identification of the coefficients.
  FirstOrderCocycle.transportReductionIso
    (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
    (f := (ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
    (infinitesimalOperCocycle hΦ hΦs h)
    (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero f

/-- The isomorphism of the reductions is that of the first-order cocycle of the derivations `D_f`,
for the morphism `K[ε] → K`. -/
theorem infinitesimalOperCocycleReductionIso_eq [Invertible (2 : K)]
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    infinitesimalOperCocycleReductionIso hΦ hΦs h f =
      FirstOrderCocycle.transportReductionIso
        (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
        (f := (ArtinLocalAlg.forget K K).map
          (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
        (infinitesimalOperCocycle hΦ hΦs h)
        (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero f :=
  (rfl)

/-- The isomorphism of the reductions is that of first-order transport along the derivation
`D_f`. -/
theorem infinitesimalOperCocycleReductionIso_hom_app [Invertible (2 : K)]
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom.app M =
      (firstOrderTransportReductionIso
        (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
        (f := (ArtinLocalAlg.forget K K).map
          (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))) DualNumber.eps_mul_eps
        (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero
        ((infinitesimalOperCocycle hΦ hΦs h).continuous_derivation f)
        ((infinitesimalOperCocycle hΦ hΦs h).firstOrderCharacter_eq f)).hom.app M :=
  -- This uses the identification of the coefficients.
  congrArg (·.hom.app M) ((infinitesimalOperCocycleReductionIso_eq f).trans
    (FirstOrderCocycle.transportReductionIso_eq
      (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K)) _ _ f))

/-- The isomorphism of the reductions sends `s ⊗ m` to `s ⊗ m`, where the first `m` is regarded as
an element of the transport of `M`, which has the same elements as `M`. -/
theorem infinitesimalOperCocycleReductionIso_hom_app_hom_hom_tmul [Invertible (2 : K)]
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory)
    (s : (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.residue K K))
    (m : (((infinitesimalOperCocycle hΦ hΦs h).transport.{u} f).functor.obj M).obj) :
    ((infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom.app M).hom.hom
        (moduleCatBaseChangeTmul (R := (ArtinLocalAlg.forget K K).obj
          (ArtinLocalAlg.dualNumbers K K)) (CompletedEnveloping Φ hΦ hΦs a)
          ((ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
          s m) =
      moduleCatBaseChangeTmul (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
        (CompletedEnveloping Φ hΦ hΦs a)
        ((ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
        s (N := M.obj) m := by
  rw [infinitesimalOperCocycleReductionIso_eq]
  -- This uses the identification of the coefficients.
  exact FirstOrderCocycle.transportReductionIso_hom_app_hom_hom_tmul
    (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
    (infinitesimalOperCocycle hΦ hΦs h) _ f M s m

/-- The inverse of the isomorphism of the reductions sends `s ⊗ m` to `s ⊗ m`. -/
theorem infinitesimalOperCocycleReductionIso_inv_app_hom_hom_tmul [Invertible (2 : K)]
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory)
    (s : (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.residue K K)) (m : M.obj) :
    ((infinitesimalOperCocycleReductionIso hΦ hΦs h f).inv.app M).hom.hom
        (moduleCatBaseChangeTmul (R := (ArtinLocalAlg.forget K K).obj
          (ArtinLocalAlg.dualNumbers K K)) (CompletedEnveloping Φ hΦ hΦs a)
          ((ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
          s (N := M.obj) m) =
      moduleCatBaseChangeTmul (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
        (CompletedEnveloping Φ hΦ hΦs a)
        ((ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
        s (N := (((infinitesimalOperCocycle hΦ hΦs h).transport.{u} f).functor.obj M).obj) m := by
  rw [infinitesimalOperCocycleReductionIso_eq]
  -- This uses the identification of the coefficients.
  exact FirstOrderCocycle.transportReductionIso_inv_app_hom_hom_tmul
    (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
    (infinitesimalOperCocycle hΦ hΦs h) _ f M s m

namespace InfinitesimalOperSystem

/-! ### Extension classes of transported deformations -/

section ExtClass

variable (S : InfinitesimalOperSystem hΦ hΦs h) {p q : InfinitesimalOperGroupoid K K}

/-- The transport functors, as functors between character fibers over the algebra underlying
`ArtinLocalAlg.dualNumbers K K`. This uses the identification of the coefficients, and the lemmas on
`CommAlgCat.IsFirstOrderThickening.mapDeformationClass` are applied to these functors. -/
private def coeffTransport (f : p ⟶ q) :
    (relativeDiscreteCentralCharacterModules.{u}
      (artinianOperCharacter hΦ hΦs h (ArtinLocalAlg.dualNumbers K K) p.obj)).FullSubcategory ⥤
    (relativeDiscreteCentralCharacterModules.{u}
      (artinianOperCharacter hΦ hΦs h (ArtinLocalAlg.dualNumbers K K) q.obj)).FullSubcategory :=
  S.lift.actionTransport f

private instance isEquivalence_coeffTransport (f : p ⟶ q) :
    (S.coeffTransport f).IsEquivalence :=
  have := IsGroupoid.all_isIso f
  S.lift.isEquivalence_transport f

private instance linear_coeffTransport (f : p ⟶ q) :
    (S.coeffTransport f).Linear
      ((ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K)) :=
  S.isLinear.linear_transport f

/-- Transport along an infinitesimal arrow preserves flatness to first order. -/
theorem isFlatToFirstOrder_actionTransport_obj (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj) :
    IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps
      ((S.lift.actionTransport f).obj M).obj :=
  -- This uses the identification of the coefficients.
  IsFlatToFirstOrder.map_characterFiber
    (χ := artinianOperCharacter hΦ hΦs h (ArtinLocalAlg.dualNumbers K K) p.obj) hM
    (S.coeffTransport f)

/-- **The extension class of a deformation transported along an infinitesimal arrow.** Let `M` be a
family over `K[ε]` in the category `C(p)` which is flat to first order, that is, a first-order
deformation of its reduction `N`. For every infinitesimal system, the transport of `M` along an
infinitesimal arrow `f : p ⟶ q` is again a deformation of `N`. This is its class in
`Ext¹(N, N)`. -/
def transportExtClass (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) : Ext.{u} N N 1 :=
  -- This uses the identification of the coefficients.
  (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).mapDeformationClass
    (S.coeffTransport f) (S.reduction.iso f) hM θ

/-- **The class of the transported deformation is the class of the transport of `M`**, as a
deformation of `N` by the isomorphism of the reductions. -/
theorem transportExtClass_eq_deformationClass (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    S.transportExtClass f hM θ =
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h q)).obj ((S.lift.actionTransport f).obj M))
        (S.isFlatToFirstOrder_actionTransport_obj f hM) ((S.reduction.iso f).app M ≪≫ θ) :=
  (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).mapDeformationClass_def
    (S.coeffTransport f) (S.reduction.iso f) hM θ

/-- A morphism of infinitesimal systems identifies the classes of transported deformations. -/
theorem Hom.transportExtClass_eq {S S' : InfinitesimalOperSystem hΦ hΦs h} (ψ : S.Hom S')
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    S.transportExtClass f hM θ = S'.transportExtClass f hM θ :=
  (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).mapDeformationClass_eq_of_hom
    (E := S.coeffTransport f) (E' := S'.coeffTransport f) hM θ
    ((ψ.hom.actionTransportIso f).hom.app M) (ψ.map_hom_comp_iso f M)

/-- Transport along the identity of `p` does not change the class of a deformation. -/
theorem transportExtClass_id
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    S.transportExtClass (𝟙 p) hM θ =
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h p)).obj M) hM θ :=
  (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K
    ).mapDeformationClass_eq_deformationClass (E := S.coeffTransport (𝟙 p)) hM θ
      ((S.lift.actionTransportId p).hom.app M) (S.reduction.iso_id_hom_app p M).symm

/-- The class of the transport along a composite of infinitesimal arrows is that of the transport
along the second arrow of the transport along the first. -/
theorem transportExtClass_comp {r : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (g : q ⟶ r) {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    S.transportExtClass (f ≫ g) hM θ =
      S.transportExtClass g (S.isFlatToFirstOrder_actionTransport_obj f hM)
        ((S.reduction.iso f).app M ≪≫ θ) :=
  (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).mapDeformationClass_comp
    (E := S.coeffTransport f) (E' := S.coeffTransport g)
    (E'' := S.coeffTransport (f ≫ g)) hM θ
    ((S.lift.actionTransportComp f g (f ≫ g) rfl).hom.app M)
    (S.reduction.iso_comp_hom_app f g (f ≫ g) rfl M)

/-- The class of a transported deformation is natural in the deformation. -/
theorem transportExtClass_naturality (f : p ⟶ q)
    {M M' : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    (hM' : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M'.obj)
    {N N' : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    {θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N}
    {θ' : (infinitesimalOperReduction hΦ hΦs h p).obj M' ≅ N'} (φ : M ⟶ M') {α : N ⟶ N'}
    (hφ : (infinitesimalOperReduction hΦ hΦs h p).map φ ≫ θ'.hom = θ.hom ≫ α) :
    (S.transportExtClass f hM θ).comp (Ext.mk₀ α) (add_zero 1) =
      (Ext.mk₀ α).comp (S.transportExtClass f hM' θ') (zero_add 1) :=
  (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).mapDeformationClass_naturality
    (S.coeffTransport f) (S.reduction.iso f) hM hM' φ hφ

/-- **Transport which is compared with restriction of scalars along `1 + ε D`.** Let `D` be a
continuous derivation of `Û` which carries the central character of `p` to that of `q`, and let `j`
be a morphism from the restriction of scalars of `M` along `1 + ε D` to the transport of `M` along
`f`. If `j` is compatible with the identifications of the reductions modulo `ε` of both with that of
`M`, transport along `f` adds the class of the self-extension of `N` given by `D` to the class
of `M`. -/
theorem transportExtClass_eq_add_extClass_of_firstOrderTransport (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N)
    {D : derivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a)}
    (hD : Continuous (D : Module.End K (CompletedEnveloping Φ hΦ hΦs a)))
    (hχ : (restrictCenter K (CompletedEnveloping Φ hΦ hΦs a) D).firstOrderCharacter ε
      DualNumber.eps_mul_eps (infinitesimalOperCharacter hΦ hΦs h p) =
        infinitesimalOperCharacter hΦ hΦs h q)
    (j : (firstOrderTransport.{u} ε DualNumber.eps_mul_eps hD hχ).functor.obj M ⟶
      (S.lift.actionTransport f).obj M)
    (hj : (infinitesimalOperReduction hΦ hΦs h q).map j ≫ (S.reduction.iso f).hom.app M =
      (firstOrderTransportReductionIso
        (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
        (f := (ArtinLocalAlg.forget K K).map
          (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))) DualNumber.eps_mul_eps
        (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero hD
          hχ).hom.app M) :
    S.transportExtClass f hM θ =
      ((ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h p)).obj M) hM θ : Ext.{u} N N 1) +
        DerivationExtension.extClass.{u, u} hD N :=
  (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K
    ).mapDeformationClass_eq_add_extClass_of_firstOrderTransport (E := S.coeffTransport f)
      hD hM θ hχ j hj

end ExtClass

end InfinitesimalOperSystem

/-- For a relative lift over all Artinian coefficients, the class of a transported deformation is
that of `TauCeti.RelativeEquivariantLift.transportExtClass`, for the thickening `K[ε] → K`. -/
theorem ArtinianLift.transportExtClass_infinitesimalSystem (L : ArtinianOperLift hΦ hΦs h)
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    L.infinitesimalSystem.transportExtClass f hM θ =
      L.val.transportExtClass (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj) (p' := q.obj)
        (hL := L.isLinear) (N := N) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
        (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ :=
  -- This uses the identification of the coefficients.
  (L.infinitesimalSystem.transportExtClass_eq_deformationClass f hM θ).trans
    (L.val.transportExtClass_eq_deformationClass_twistLift (R := ArtinLocalAlg.dualNumbers K K)
      (p := p.obj) (p' := q.obj) (hL := L.isLinear) rfl
      (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ).symm

/-- For a relative lift over jets, the class of a transported deformation is that of
`TauCeti.RelativeEquivariantLift.transportExtClassPre`, for the thickening `K[ε] → K`. -/
theorem JetLift.transportExtClass_infinitesimalSystem {n : ℕ} [NeZero n]
    (L : JetOperLift hΦ hΦs h n) {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    L.infinitesimalSystem.transportExtClass f hM θ =
      L.val.transportExtClassPre (ArtinLocalAlg.jetDualNumbersToResidue K K n) (p := p.obj)
        (p' := q.obj) (hL := L.isLinear) (hg' := isIso_infinitesimalOperGroupoid_hom f) (N₀ := N)
        rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
        (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ :=
  -- This uses the identification of the coefficients.
  (L.infinitesimalSystem.transportExtClass_eq_deformationClass f hM θ).trans
    (L.val.transportExtClassPre_eq_deformationClass_twistLiftPre
      (ArtinLocalAlg.jetDualNumbersToResidue K K n) (p := p.obj) (p' := q.obj)
      (hL := L.isLinear) (hg' := isIso_infinitesimalOperGroupoid_hom f) rfl
      (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ).symm

variable [Invertible (2 : K)]

namespace InfinitesimalOperSystem.Comparison

variable {S : InfinitesimalOperSystem hΦ hΦs h} (φ : S.Comparison)
  {p q r : InfinitesimalOperGroupoid K K}

/-- **Compatibility of a comparison with reduction modulo `ε` at an infinitesimal arrow `f`.** The
reduction of the transport of a module `M` along `f` is identified with that of `M` by the
isomorphism of the system, and the reduction of the restriction of scalars of `M`
along `1 + ε D_f` is identified with that of `M` by `s ⊗ m ↦ s ⊗ m`. The condition is that the
comparison at `f` intertwines the two identifications. -/
def IsCompatibleWithReductionAt (f : p ⟶ q) : Prop :=
  Functor.isoWhiskerRight ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ f)
        (infinitesimalOperReduction hΦ hΦs h q) ≪≫
      infinitesimalOperCocycleReductionIso hΦ hΦs h f =
    S.reduction.iso f

/-- Compatibility with reduction at `f`, as an equation for every module `M`. -/
theorem isCompatibleWithReductionAt_iff {f : p ⟶ q} : φ.IsCompatibleWithReductionAt f ↔
    ∀ M : (relativeDiscreteCentralCharacterModules.{u}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory,
      (infinitesimalOperReduction hΦ hΦs h q).map
            (((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ f).hom.app M) ≫
          (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom.app M =
        (S.reduction.iso f).hom.app M := by
  rw [IsCompatibleWithReductionAt, Iso.ext_iff, NatTrans.ext_iff, funext_iff]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]

/-- Every comparison is compatible with reduction at the identities. -/
theorem isCompatibleWithReductionAt_id (p : InfinitesimalOperGroupoid K K) :
    φ.IsCompatibleWithReductionAt (𝟙 p) := by
  refine φ.isCompatibleWithReductionAt_iff.2 fun M ↦ ?_
  let P := infinitesimalOperReduction hΦ hΦs h p
  -- This uses the identification of the coefficients.
  have h₁ : (infinitesimalOperCocycleReductionIso hΦ hΦs h (𝟙 p)).hom.app M =
      P.map (((infinitesimalOperCocycle hΦ hΦs h).transportId p).hom.app M) :=
    (congrArg (·.hom.app M) (infinitesimalOperCocycleReductionIso_eq (𝟙 p))).trans <|
    FirstOrderCocycle.transportReductionIso_id_hom_app
      (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
      (f := (ArtinLocalAlg.forget K K).map
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
      (infinitesimalOperCocycle hΦ hΦs h)
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero p M
  rw [S.reduction.iso_id_hom_app p M,
    ← (infinitesimalOperCocycle hΦ hΦs h).homTransportIso_hom_app_comp_transportId φ p M,
    Functor.map_comp]
  exact congrArg
    (P.map (((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ (𝟙 p)).hom.app M) ≫ ·) h₁

/-- **A comparison is compatible with reduction modulo `ε`** if it is so at every infinitesimal
arrow: on the reductions, the identification of the transport of the system along `f` with
restriction of scalars along `1 + ε D_f` is the identity, when the reductions of both are identified
with those of the modules which are transported. -/
def IsCompatibleWithReduction : Prop :=
  ∀ ⦃p q : InfinitesimalOperGroupoid K K⦄ (f : p ⟶ q), φ.IsCompatibleWithReductionAt f

/-- A comparison is compatible with reduction if it is so at every infinitesimal arrow. -/
theorem isCompatibleWithReduction_iff : φ.IsCompatibleWithReduction ↔
    ∀ ⦃p q : InfinitesimalOperGroupoid K K⦄ (f : p ⟶ q), φ.IsCompatibleWithReductionAt f :=
  Iff.rfl

variable {φ}

namespace IsCompatibleWithReductionAt

/-- Compatibility with reduction is preserved by composition of infinitesimal arrows. -/
theorem comp {f : p ⟶ q} {g : q ⟶ r}
    (hf : φ.IsCompatibleWithReductionAt f) (hg : φ.IsCompatibleWithReductionAt g) :
    φ.IsCompatibleWithReductionAt (f ≫ g) := by
  refine φ.isCompatibleWithReductionAt_iff.2 fun M ↦ ?_
  let P := infinitesimalOperReduction hΦ hΦs h r
  have hc : P.map (((infinitesimalOperCocycle hΦ hΦs h).transportComp f g (f ≫ g) rfl).hom.app M) ≫
        (infinitesimalOperCocycleReductionIso hΦ hΦs h (f ≫ g)).hom.app M =
      (infinitesimalOperCocycleReductionIso hΦ hΦs h g).hom.app
          (((infinitesimalOperCocycle hΦ hΦs h).transport f).functor.obj M) ≫
        (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom.app M := by
    simp only [infinitesimalOperCocycleReductionIso_eq]
    -- This uses the identification of the coefficients.
    exact FirstOrderCocycle.transportReductionIso_comp_hom_app
      (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
      (f := (ArtinLocalAlg.forget K K).map
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
      (infinitesimalOperCocycle hΦ hΦs h)
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero f g (f ≫ g) rfl M
  have key := NatTrans.map_app_comp_map_app_comp_app
    ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ f).hom
    ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ g).hom
    ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ (f ≫ g)).hom
    (S.lift.actionTransportComp f g (f ≫ g) rfl).hom
    ((infinitesimalOperCocycle hΦ hΦs h).transportComp f g (f ≫ g) rfl).hom
    (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom
    (infinitesimalOperCocycleReductionIso hΦ hΦs h g).hom
    (infinitesimalOperCocycleReductionIso hΦ hΦs h (f ≫ g)).hom M
    ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso_transportComp_hom_app φ f g (f ≫ g) rfl M)
    hc
  rw [φ.isCompatibleWithReductionAt_iff.1 hf M, φ.isCompatibleWithReductionAt_iff.1 hg _] at key
  refine (cancel_epi (P.map
    ((S.lift.actionTransportComp f g (f ≫ g) rfl).hom.app M))).1 ?_
  exact key.trans (S.reduction.iso_comp_hom_app f g (f ≫ g) rfl M).symm

/-- **Compatibility with reduction is preserved by composition with a morphism of infinitesimal
systems.** -/
theorem hom_comp {S' : InfinitesimalOperSystem hΦ hΦs h} (ψ : S'.Hom S) {f : p ⟶ q}
    (hf : φ.IsCompatibleWithReductionAt f) :
    IsCompatibleWithReductionAt (S := S') (ψ.hom.comp φ) f := by
  refine (isCompatibleWithReductionAt_iff _).2 fun M ↦ ?_
  -- `infinitesimalOperLift` is the lift of the cocycle by definition, so the general lemma is applied
  -- as a term.
  refine (congrArg (fun t ↦ (infinitesimalOperReduction hΦ hΦs h q).map t ≫ _)
    ((infinitesimalOperCocycle hΦ hΦs h).comp_homTransportIso_hom_app φ ψ.hom f M)).trans ?_
  rw [Functor.map_comp, Category.assoc, φ.isCompatibleWithReductionAt_iff.1 hf M]
  exact ψ.map_hom_comp_iso f M

/-- **The sum formula.** Let the comparison `φ` be compatible with reduction at `f`, and let `D` be
any continuous derivation of `Û` over the arrow `f`, in the sense of
`TauCeti.CurrentAlgebra.IsInfinitesimalArrowLift`. For a first-order deformation `M` of `N` over the
source of `f`, transport along `f` adds the class of the self-extension of `N` given by `D` to the
class of `M` in `Ext¹(N, N)`. -/
theorem transportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift
    {p p' : K[ε]⸨X⸩}
    {f : InfinitesimalOperGroupoid.objEquiv K K p ⟶ InfinitesimalOperGroupoid.objEquiv K K p'}
    (hf : φ.IsCompatibleWithReductionAt f)
    {D : continuousDerivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a)}
    (hD : IsInfinitesimalArrowLift hΦ hΦs h (p := p) (p' := p') f.hom D)
    {M : (relativeDiscreteCentralCharacterModules.{u} (infinitesimalOperCharacter hΦ hΦs h
      (InfinitesimalOperGroupoid.objEquiv K K p))).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h _).obj M ≅ N) :
    S.transportExtClass f hM θ =
      ((ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion (infinitesimalOperCharacter hΦ hΦs h
          (InfinitesimalOperGroupoid.objEquiv K K p))).obj M) hM θ : Ext.{u} N N 1) +
        DerivationExtension.extClass.{u, u}
          (mem_continuousDerivationLieAlgebra.1 D.property) N := by
  let P := infinitesimalOperReduction hΦ hΦs h (InfinitesimalOperGroupoid.objEquiv K K p')
  obtain ⟨b, i, hi⟩ := exists_infinitesimalOperCocycle_transport_iso.{u} hΦ hΦs h f hD
  have hε := (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero
  -- `i` is multiplication by `1 + ε ⊗ b`, which is `1` modulo `ε`, so it induces the identity of
  -- the reductions. This uses the identification of the coefficients.
  have h₁ := map_comp_firstOrderTransportReductionIso_hom_app
    (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
    (f := (ArtinLocalAlg.forget K K).map
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))
    DualNumber.eps_mul_eps hε (i.hom.app M)
      (Algebra.TensorProduct.map_one_add_tmul_of_map_eq_zero hε _ b) (hi M)
  -- The compatibility of `φ` with reduction, for the inverse of the comparison at `f`.
  have h₂ : P.map (((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ f).inv.app M) ≫
      (S.reduction.iso f).hom.app M =
        (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom.app M :=
    (congrArg (_ ≫ ·) (φ.isCompatibleWithReductionAt_iff.1 hf M)).symm.trans
      ((P.mapIso
        (((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ f).app M)).inv_hom_id_assoc _)
  refine S.transportExtClass_eq_add_extClass_of_firstOrderTransport f hM θ _
    (hD.firstOrderCharacter_objEquiv_symm h _)
    (i.inv.app M ≫ ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso φ f).inv.app M) ?_
  -- The composite of the inverses of `i` and of the comparison respects the reductions, by `h₂` and
  -- then `h₁`. By the identification of the coefficients, the equations are composed as terms.
  refine (congrArg (· ≫ _) (P.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (P.map (i.inv.app M) ≫ ·)
    (h₂.trans ((infinitesimalOperCocycleReductionIso_hom_app f M).trans h₁.symm))).trans ?_
  exact (P.mapIso (i.app M)).inv_hom_id_assoc _

/-- **The sum formula for the derivation `D_f`.** Let the comparison `φ` be compatible with
reduction at `f`. For a first-order deformation `M` of `N` over `p`, transport along `f` adds the
class of the self-extension of `N` given by the derivation `D_f` to the class of `M` in
`Ext¹(N, N)`. -/
theorem transportExtClass_eq_add_extClass
    {f : p ⟶ q} (hf : φ.IsCompatibleWithReductionAt f)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    S.transportExtClass f hM θ =
      ((ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h p)).obj M) hM θ : Ext.{u} N N 1) +
        DerivationExtension.extClass.{u, u}
          ((infinitesimalOperCocycle hΦ hΦs h).continuous_derivation f) N := by
  obtain ⟨p, rfl⟩ := (InfinitesimalOperGroupoid.objEquiv K K).surjective p
  obtain ⟨q, rfl⟩ := (InfinitesimalOperGroupoid.objEquiv K K).surjective q
  simpa only [infinitesimalOperCocycle_derivation] using
    hf.transportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift
      (isInfinitesimalArrowLift_infinitesimalArrowDerivation hΦ hΦs h f) hM θ

/-- **Transport of a constant family.** Let the comparison `φ` be compatible with reduction at `f`,
and let `D` be a continuous derivation of `Û` over `f`. If the deformation `M` of `N` over the
source of `f` is isomorphic to a constant family `K[ε] ⊗ N₀`, the class of its transport along `f`
is the class of the self-extension of `N` given by `D`. -/
theorem transportExtClass_eq_extClass_of_iso_moduleCatBaseChange
    {p p' : K[ε]⸨X⸩}
    {f : InfinitesimalOperGroupoid.objEquiv K K p ⟶ InfinitesimalOperGroupoid.objEquiv K K p'}
    (hf : φ.IsCompatibleWithReductionAt f)
    {D : continuousDerivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a)}
    (hD : IsInfinitesimalArrowLift hΦ hΦs h (p := p) (p' := p') f.hom D)
    {M : (relativeDiscreteCentralCharacterModules.{u} (infinitesimalOperCharacter hΦ hΦs h
      (InfinitesimalOperGroupoid.objEquiv K K p))).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h _).obj M ≅ N)
    {N₀ : ModuleCat.{u} ((ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.residue K K) ⊗[K]
      CompletedEnveloping Φ hΦ hΦs a)}
    (i : (moduleCatBaseChange (CompletedEnveloping Φ hΦ hΦs a) ((ArtinLocalAlg.forget K K).map
      (ArtinLocalAlg.residueToDualNumbers K K))).obj N₀ ≅ M.obj) :
    S.transportExtClass f hM θ =
      DerivationExtension.extClass.{u, u} (mem_continuousDerivationLieAlgebra.1 D.property) N := by
  have hs : (ArtinLocalAlg.forget K K).map (ArtinLocalAlg.residueToDualNumbers K K) ≫
      (ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)) =
        𝟙 _ := by
    rw [← Functor.map_comp, ArtinLocalAlg.residueToDualNumbers_comp_toResidue]
    exact (ArtinLocalAlg.forget K K).map_id _
  refine (hf.transportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift
    hD hM θ).trans ?_
  -- This uses the identification of the coefficients.
  exact (congrArg (· + _) ((ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K
    ).deformationClass_eq_zero_of_iso_moduleCatBaseChange hs hM θ i)).trans (zero_add _)

end IsCompatibleWithReductionAt

end InfinitesimalOperSystem.Comparison

/-! ### The type of lifts with compatible first-order data -/

variable (hΦ hΦs h) in
/-- **Lifts of the critical categories of opers with compatible first-order data**: a relative lift
over all Artinian coefficients, with a first-order comparison which is compatible with reduction
modulo `ε`. The value at the point is that of the underlying lift,
`TauCeti.CurrentAlgebra.ArtinianLift.toPointLift`. No second-order data are included. -/
@[ext]
structure ArtinianOperFirstOrderRefinement where
  /-- The underlying relative lift. -/
  lift : ArtinianOperLift hΦ hΦs h
  /-- The comparison of its transport along infinitesimal arrows with restriction of scalars. -/
  comparison : lift.infinitesimalSystem.Comparison
  /-- The comparison is compatible with reduction modulo `ε`. -/
  isCompatibleWithReduction : comparison.IsCompatibleWithReduction

variable (hΦ hΦs h) in
/-- **Lifts over jets of order `n ≠ 0` with compatible first-order data**: the data of
`TauCeti.CurrentAlgebra.ArtinianOperFirstOrderRefinement` for the algebras whose maximal ideal has
`(n + 1)`-st power zero, which include the dual numbers. For `n = 2` these are the lifts over
two-jets, where the maximal ideal has cube zero. No second-order data are included. -/
@[ext]
structure JetOperFirstOrderRefinement (n : ℕ) [NeZero n] where
  /-- The underlying relative lift over jets. -/
  lift : JetOperLift hΦ hΦs h n
  /-- The comparison of its transport along infinitesimal arrows with restriction of scalars. -/
  comparison : lift.infinitesimalSystem.Comparison
  /-- The comparison is compatible with reduction modulo `ε`. -/
  isCompatibleWithReduction : comparison.IsCompatibleWithReduction

/-- **The restriction to jets** of a lift with compatible first-order data. The underlying lift is
restricted, and the comparison is composed with the identification
`TauCeti.CurrentAlgebra.ArtinianLift.toJetLiftInfinitesimalHom` of the infinitesimal systems. -/
-- Exposed because the statements of `toJet_comparison` and `toJet_homTransportIso_hom_app`
-- typecheck only if `(L.toJet n).lift` unfolds to `L.lift.toJetLift n`.
@[expose, simps]
def ArtinianOperFirstOrderRefinement.toJet (L : ArtinianOperFirstOrderRefinement hΦ hΦs h) (n : ℕ)
    [NeZero n] : JetOperFirstOrderRefinement hΦ hΦs h n where
  lift := L.lift.toJetLift n
  comparison := (L.lift.toJetLiftInfinitesimalHom n).hom.comp L.comparison
  isCompatibleWithReduction :=
    (InfinitesimalOperSystem.Comparison.isCompatibleWithReduction_iff _).2 fun _ _ f ↦
      (L.comparison.isCompatibleWithReduction_iff.1 L.isCompatibleWithReduction f).hom_comp _

/-- The comparison of the restriction to jets identifies the transport functors with restriction of
scalars in the same way as that of `L`. -/
theorem ArtinianOperFirstOrderRefinement.toJet_homTransportIso_hom_app
    (L : ArtinianOperFirstOrderRefinement hΦ hΦs h) (n : ℕ) [NeZero n]
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso (L.toJet n).comparison f).hom.app M =
      ((infinitesimalOperCocycle hΦ hΦs h).homTransportIso L.comparison f).hom.app M :=
  ((infinitesimalOperCocycle hΦ hΦs h).comp_homTransportIso_hom_app L.comparison
    (L.lift.toJetLiftInfinitesimalHom n).hom f M).trans
      ((congrArg (· ≫ _) (L.lift.toJetLiftInfinitesimalHom_hom_actionTransportIso_hom_app n f
        M)).trans (Category.id_comp _))

variable (hΦ hΦs h) in
/-- **The question whether a lift with compatible first-order data exists.** This is a statement,
which is not proved here, and which does not follow here from the existence of a lift. -/
def ArtinianOperFirstOrderRefinementConjecture : Prop :=
  Nonempty (ArtinianOperFirstOrderRefinement hΦ hΦs h)

variable (hΦ hΦs h) in
/-- **The question whether a lift over jets of order `n ≠ 0` with compatible first-order data
exists.** This is a statement, which is not proved here. -/
def JetOperFirstOrderRefinementConjecture (n : ℕ) [NeZero n] : Prop :=
  Nonempty (JetOperFirstOrderRefinement hΦ hΦs h n)

/-- The conjecture says that a lift with compatible first-order data exists. -/
theorem artinianOperFirstOrderRefinementConjecture_iff :
    ArtinianOperFirstOrderRefinementConjecture hΦ hΦs h ↔
      Nonempty (ArtinianOperFirstOrderRefinement hΦ hΦs h) :=
  Iff.rfl

/-- The conjecture over jets says that a lift over jets with compatible first-order data exists. -/
theorem jetOperFirstOrderRefinementConjecture_iff {n : ℕ} [NeZero n] :
    JetOperFirstOrderRefinementConjecture hΦ hΦs h n ↔
      Nonempty (JetOperFirstOrderRefinement hΦ hΦs h n) :=
  Iff.rfl

/-- The existence of a lift with compatible first-order data implies the existence of a lift, by
forgetting the first-order data. -/
theorem ArtinianOperFirstOrderRefinementConjecture.artinianOperLiftConjecture
    (H : ArtinianOperFirstOrderRefinementConjecture hΦ hΦs h) :
    ArtinianOperLiftConjecture hΦ hΦs h :=
  artinianOperLiftConjecture_iff.2 (H.map ArtinianOperFirstOrderRefinement.lift)

/-- The existence of a lift over jets with compatible first-order data implies the existence of a
lift over jets, by forgetting the first-order data. -/
theorem JetOperFirstOrderRefinementConjecture.jetOperLiftConjecture {n : ℕ} [NeZero n]
    (H : JetOperFirstOrderRefinementConjecture hΦ hΦs h n) : JetOperLiftConjecture hΦ hΦs h n :=
  jetOperLiftConjecture_iff.2 (H.map JetOperFirstOrderRefinement.lift)

/-- The existence of a lift with compatible first-order data implies its existence over jets, by
restriction. -/
theorem ArtinianOperFirstOrderRefinementConjecture.jetOperFirstOrderRefinementConjecture
    (H : ArtinianOperFirstOrderRefinementConjecture hΦ hΦs h) (n : ℕ) [NeZero n] :
    JetOperFirstOrderRefinementConjecture hΦ hΦs h n :=
  H.map fun L ↦ L.toJet n

end TauCeti.CurrentAlgebra
