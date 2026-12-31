/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Reduction
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Transport
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Infinitesimal.Comparison
import TauCeti.Algebra.Category.ModuleCat.FirstOrderFamily.Constant
import TauCeti.CategoryTheory.Functor.Whiskering
import TauCeti.RingTheory.TensorProduct.MapMul

/-!
# Lifts of the critical categories of opers with compatible first-order data

Let `K` be a field of characteristic zero, and let `C_R(q)` be the critical category for `SL₂` of a
`PGL₂`-oper `q` over a local Artinian `K`-algebra `R` with residue field `K`. Let `L` be a relative
lift (`TauCeti.CurrentAlgebra.ArtinianOperLift`), a coherent system of functors
`C_R(q) ⥤ C_R(q')` for all gauge transformations, compatible with base change. A first-order
comparison for `L` (`TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison`) identifies the
transport of `L` over the dual numbers along each *infinitesimal* arrow `f`, one which is the
identity modulo `ε`, with restriction of scalars along `1 + ε D_f`, for a derivation `D_f` of the
completed enveloping algebra `Û`.

Both sides of a comparison do nothing modulo `ε`. As `f` reduces to an identity, compatibility with
base change along `K[ε] → K` identifies the reduction of the transport of `M` with that of `M`. The
reduction of the restriction of scalars along `1 + ε D_f` is that of `M` by `s ⊗ m ↦ s ⊗ m`. This
file states the condition that a comparison respects these identifications. It holds at the
identities, and it is preserved by composition of arrows, but it is not part of the definition of a
comparison.

For a comparison with this property, the first-order deformations are transported as they should be.
Let `M` be a family over `K[ε]`, flat to first order, with reduction `N`. Its transport along `f` is
again a deformation of `N`, and its class in `Ext¹(N, N)` is the sum of the class of `M` and of the
class of the self-extension of `N` given by a derivation of `Û` over `f`. Any derivation `D` over
`f` can be taken here, not only the chosen `D_f`. In particular, the transport of the constant
family `K[ε] ⊗ N` has the class of the self-extension given by `D`.

A relative lift with a compatible comparison is called a first-order refinement here. The existence
of one is stated as a proposition, which is not proved. The inner and central automorphisms of the
self-extensions, the analogue over jets, and the second-order data over `K[ε, η]/(ε², η²)` are not
treated.

## Main definitions

* `TauCeti.CurrentAlgebra.ArtinianLift.infinitesimalTransportReductionIso`: transport along an
  infinitesimal arrow does not change the reduction modulo `ε`.
* `TauCeti.CurrentAlgebra.ArtinianLift.infinitesimalTransportExtClass`: the extension class of a
  transported deformation.
* `TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison.IsCompatibleWithReduction`: the
  compatibility of a comparison with reduction modulo `ε`.
* `TauCeti.CurrentAlgebra.ArtinianOperFirstOrderRefinement`: the relative lifts with a compatible
  comparison, and `TauCeti.CurrentAlgebra.ArtinianOperFirstOrderRefinementConjecture`: the statement
  that there is one.

## Main results

In the namespace `TauCeti.CurrentAlgebra.ArtinianLift`:

* `infinitesimalTransportExtClass_eq_deformationClass`: the class of a transported deformation is
  that of the transport of the family, with the isomorphism of the reductions.
* `infinitesimalTransportExtClass_id`, `infinitesimalTransportExtClass_comp` and
  `infinitesimalTransportExtClass_naturality`: identities, composition and naturality.

In the namespace `TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison`:

* `isCompatibleWithReductionAt_id` and `IsCompatibleWithReductionAt.comp`: compatibility holds at
  identities and is preserved by composition.

In its namespace `IsCompatibleWithReductionAt`:

* `infinitesimalTransportExtClass_eq_add_extClass`: the sum formula for the derivation `D_f`.
* `infinitesimalTransportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift`: the sum formula for
  any derivation over `f`.
* `infinitesimalTransportExtClass_eq_extClass_of_iso_moduleCatBaseChange`: the class of the
  transport of a constant family.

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

attribute [local instance] infinitesimalOperLoopAction leftLinearInfinitesimalOperCocycleTransport

/- **Coefficients.** The algebra underlying `ArtinLocalAlg.dualNumbers K K` is `K[ε]`, and that
underlying `ArtinLocalAlg.residue K K` is `K`, by definition only. The relative lift is evaluated at
`dualNumbers K K`, and the first-order cocycle is over `K[ε]`. So the general lemmas are given their
coefficients `R` and their morphism `f` explicitly, and they are applied as terms, not by rewriting.
The comments below refer to this as the identification of the coefficients. -/

variable (hΦ hΦs h) in
/-- **Reduction modulo `ε`** of the families of `Û`-modules over `K[ε]` in the critical category
`C(p)`: the functor `M ↦ K ⊗[K[ε]] M` to discrete `Û`-modules. -/
-- The source consists of modules over `K[ε] ⊗[K] Û`, by the identification of the coefficients.
abbrev infinitesimalOperReduction (p : InfinitesimalOperGroupoid K K) :
    (relativeDiscreteCentralCharacterModules.{u}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory ⥤
      (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory :=
  relativeDiscreteCentralCharacterModulesInclusion (infinitesimalOperCharacter hΦ hΦs h p) ⋙
    discreteReduction (CompletedEnveloping Φ hΦ hΦs a)
      ((ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))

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

namespace ArtinianLift

/-! ### Transport along infinitesimal arrows and reduction -/

section Reduction

variable (L : ArtinianOperLift hΦ hΦs h) {p q r : InfinitesimalOperGroupoid K K}

/-- **Transport along an infinitesimal arrow does not change the reduction modulo `ε`**, for every
relative lift: this is the compatibility of the lift with base change along `K[ε] → K`, where the
arrow becomes an identity. -/
def infinitesimalTransportReductionIso (f : p ⟶ q) :
    L.infinitesimalRestriction.actionTransport f ⋙ infinitesimalOperReduction hΦ hΦs h q ≅
      infinitesimalOperReduction hΦ hΦs h p :=
  -- The restriction is the pullback of the twisted lift over `dualNumbers K K`, by definition.
  L.val.twistTransportReductionIso (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj) (p' := q.obj)
    rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)

/-- The isomorphism of the reductions is that of the value of the lift over the dual numbers for the
twisting action. -/
theorem infinitesimalTransportReductionIso_eq (f : p ⟶ q) :
    L.infinitesimalTransportReductionIso f =
      L.val.twistTransportReductionIso (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj)
        (p' := q.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
          (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f) :=
  (rfl)

/-- The isomorphism of the reductions at an identity is the reduction of the unit isomorphism of
transport. -/
theorem infinitesimalTransportReductionIso_id_hom_app (p : InfinitesimalOperGroupoid K K)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (L.infinitesimalTransportReductionIso (𝟙 p)).hom.app M =
      (infinitesimalOperReduction hΦ hΦs h p).map
        ((L.infinitesimalRestriction.actionTransportId p).hom.app M) := by
  -- The restriction of the lift is the pullback of the twisted lift over `dualNumbers K K`, and the
  -- categories over `K[ε]` are those over `dualNumbers K K`, by definition only. So the equations
  -- are composed as terms.
  have h₂ : (L.infinitesimalRestriction.actionTransportId p).hom.app M =
      ((L.val.twistLift (ArtinLocalAlg.dualNumbers K K)).transportId p.obj).hom.app M :=
    (congrArg (·.hom.app M) (L.infinitesimalRestriction.actionTransportId_eq_transportId p)).trans
      ((EquivariantGroupoidLift.pullback_transportId_hom_app
        (L.val.twistLift (ArtinLocalAlg.dualNumbers K K)) (infinitesimalOperInclusion K) p
          M).trans (Category.id_comp _))
  refine (congrArg (·.hom.app M) (L.infinitesimalTransportReductionIso_eq (𝟙 p))).trans ?_
  exact (L.val.twistTransportReductionIso_id_hom_app (R := ArtinLocalAlg.dualNumbers K K)
    (f := ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)) (p := p.obj) rfl M).trans
      (congrArg (infinitesimalOperReduction hΦ hΦs h p).map h₂.symm)

/-- The isomorphisms of the reductions are compatible with composition of infinitesimal arrows. -/
theorem infinitesimalTransportReductionIso_comp_hom_app (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (infinitesimalOperReduction hΦ hΦs h r).map
          ((L.infinitesimalRestriction.actionTransportComp f g fg hfg).hom.app M) ≫
        (L.infinitesimalTransportReductionIso fg).hom.app M =
      (L.infinitesimalTransportReductionIso g).hom.app
          ((L.infinitesimalRestriction.actionTransport f).obj M) ≫
        (L.infinitesimalTransportReductionIso f).hom.app M := by
  -- The restriction of the lift is the pullback of the twisted lift, by definition only, so the
  -- equations are composed as terms.
  have h₂ : (L.infinitesimalRestriction.actionTransportComp f g fg hfg).hom.app M =
      ((L.val.twistLift (ArtinLocalAlg.dualNumbers K K)).transportComp (p := p.obj) (q := q.obj)
        (r := r.obj) f.hom g.hom fg.hom (congrArg (·.hom) hfg)).hom.app M :=
    (congrArg (·.hom.app M)
      (L.infinitesimalRestriction.actionTransportComp_eq_transportComp f g fg hfg)).trans
        (congrArg (·.hom.app M) (EquivariantGroupoidLift.pullback_transportComp
          (L.val.twistLift (ArtinLocalAlg.dualNumbers K K))
            (infinitesimalOperInclusion K) f g fg hfg))
  rw [infinitesimalTransportReductionIso_eq, infinitesimalTransportReductionIso_eq,
    infinitesimalTransportReductionIso_eq]
  exact (congrArg (fun φ ↦ (infinitesimalOperReduction hΦ hΦs h r).map φ ≫ _) h₂).trans
      (L.val.twistTransportReductionIso_comp_hom_app (R := ArtinLocalAlg.dualNumbers K K)
        (f := ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)) (p := p.obj) (p' := q.obj)
        (p'' := r.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f) g.hom fg.hom
        (congrArg (·.hom) hfg) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom g)
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom g)
        (artinianOperGroupoid_map_toResidue_obj_eq_of_hom fg)
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom fg) M)

end Reduction

/-! ### Extension classes of transported deformations -/

section ExtClass

variable (L : ArtinianOperLift hΦ hΦs h) {p q : InfinitesimalOperGroupoid K K}

/-- **The extension class of a deformation transported along an infinitesimal arrow.** Let `M` be a
family over `K[ε]` in the category `C(p)` which is flat to first order, that is, a first-order
deformation of its reduction `N`. For every relative lift, the transport of `M` along an
infinitesimal arrow `f : p ⟶ q` is again a deformation of `N`. This is its class in
`Ext¹(N, N)`. -/
def infinitesimalTransportExtClass (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) : Ext.{u} N N 1 :=
  -- This uses the identification of the coefficients.
  L.val.transportExtClass (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj) (p' := q.obj)
    (hL := L.isLinear) (N := N) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
    (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
    (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ

/-- The class of the transported deformation, as the class given by the relative lift at the
first-order thickening `K[ε] → K`. -/
theorem infinitesimalTransportExtClass_def (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    L.infinitesimalTransportExtClass f hM θ =
      L.val.transportExtClass (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj) (p' := q.obj)
        (hL := L.isLinear) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
        (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ :=
  (rfl)

/-- Transport along an infinitesimal arrow preserves flatness to first order. -/
theorem isFlatToFirstOrder_infinitesimalRestriction_actionTransport_obj (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj) :
    IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps
      ((L.infinitesimalRestriction.actionTransport f).obj M).obj :=
  -- The restriction is the pullback of the twisted lift over `dualNumbers K K`, by definition.
  L.val.isFlatToFirstOrder_twistLift_transport_obj_obj (R := ArtinLocalAlg.dualNumbers K K)
    (p := p.obj) (p' := q.obj) (hL := L.isLinear) (he := DualNumber.eps_mul_eps) f.hom hM

/-- **The class of the transported deformation is the class of the transport of `M`**, as a
deformation of `N` by the isomorphism of the reductions. -/
theorem infinitesimalTransportExtClass_eq_deformationClass (f : p ⟶ q)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    L.infinitesimalTransportExtClass f hM θ =
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h q)).obj
            ((L.infinitesimalRestriction.actionTransport f).obj M))
        (L.isFlatToFirstOrder_infinitesimalRestriction_actionTransport_obj f hM)
        ((L.infinitesimalTransportReductionIso f).app M ≪≫ θ) := by
  rw [infinitesimalTransportReductionIso_eq, infinitesimalTransportExtClass_def]
  -- The restriction is the pullback of the twisted lift over `dualNumbers K K`, by definition.
  exact L.val.transportExtClass_eq_deformationClass_twistLift (R := ArtinLocalAlg.dualNumbers K K)
    (p := p.obj) (p' := q.obj) (hL := L.isLinear) rfl
    (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
    (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
    (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ

/-- Transport along the identity of `p` does not change the class of a deformation. -/
theorem infinitesimalTransportExtClass_id
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    L.infinitesimalTransportExtClass (𝟙 p) hM θ =
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h p)).obj M) hM θ :=
  -- This uses the identification of the coefficients.
  (L.infinitesimalTransportExtClass_def (𝟙 p) hM θ).trans
    (L.val.transportExtClass_id (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj)
      (hL := L.isLinear) rfl
      (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM θ)

/-- The class of the transport along a composite of infinitesimal arrows is that of the transport
along the second arrow of the transport along the first. -/
theorem infinitesimalTransportExtClass_comp {r : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (g : q ⟶ r) {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    L.infinitesimalTransportExtClass (f ≫ g) hM θ =
      L.infinitesimalTransportExtClass g
        (L.isFlatToFirstOrder_infinitesimalRestriction_actionTransport_obj f hM)
        ((L.infinitesimalTransportReductionIso f).app M ≪≫ θ) := by
  rw [infinitesimalTransportReductionIso_eq, infinitesimalTransportExtClass_def,
    infinitesimalTransportExtClass_def]
  -- The restriction is the pullback of the twisted lift over `dualNumbers K K`, by definition.
  exact L.val.transportExtClass_comp_twistLift (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj)
    (p' := q.obj) (p'' := r.obj) (hL := L.isLinear) rfl
    (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
    (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
    (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K)
    g.hom (f ≫ g).hom rfl rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom g)
    (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom g)
    (artinianOperGroupoid_map_toResidue_obj_eq_of_hom (f ≫ g))
    (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom (f ≫ g)) hM θ

/-- The class of a transported deformation is natural in the deformation. -/
theorem infinitesimalTransportExtClass_naturality (f : p ⟶ q)
    {M M' : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    (hM' : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M'.obj)
    {N N' : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    {θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N}
    {θ' : (infinitesimalOperReduction hΦ hΦs h p).obj M' ≅ N'} (φ : M ⟶ M') {α : N ⟶ N'}
    (hφ : (infinitesimalOperReduction hΦ hΦs h p).map φ ≫ θ'.hom = θ.hom ≫ α) :
    (L.infinitesimalTransportExtClass f hM θ).comp (Ext.mk₀ α) (add_zero 1) =
      (Ext.mk₀ α).comp (L.infinitesimalTransportExtClass f hM' θ') (zero_add 1) := by
  rw [infinitesimalTransportExtClass_def, infinitesimalTransportExtClass_def]
  -- This uses the identification of the coefficients.
  exact L.val.transportExtClass_naturality (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj)
    (p' := q.obj) (hL := L.isLinear) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f)
    f.hom (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)
    (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hM hM' φ hφ

/-- **Transport which is compared with restriction of scalars along `1 + ε D`.** Let `D` be a
continuous derivation of `Û` which carries the central character of `p` to that of `q`, and let `j`
be a morphism from the restriction of scalars of `M` along `1 + ε D` to the transport of `M` along
`f`. If `j` is compatible with the identifications of the reductions modulo `ε` of both with that of
`M`, transport along `f` adds the class of the self-extension of `N` given by `D` to the class
of `M`. -/
theorem infinitesimalTransportExtClass_eq_add_extClass_of_firstOrderTransport (f : p ⟶ q)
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
      (L.infinitesimalRestriction.actionTransport f).obj M)
    (hj : (infinitesimalOperReduction hΦ hΦs h q).map j ≫
        (L.infinitesimalTransportReductionIso f).hom.app M =
      (firstOrderTransportReductionIso
        (R := (ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
        (f := (ArtinLocalAlg.forget K K).map
          (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))) DualNumber.eps_mul_eps
        (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).map_eq_zero hD
          hχ).hom.app M) :
    L.infinitesimalTransportExtClass f hM θ =
      ((ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h p)).obj M) hM θ : Ext.{u} N N 1) +
        DerivationExtension.extClass.{u, u} hD N :=
  -- The restriction is the pullback of the twisted lift over `dualNumbers K K`, by definition, so
  -- `j` is a morphism to a transport of that lift, and `hj` applies as a term.
  (L.infinitesimalTransportExtClass_def f hM θ).trans <|
  L.val.transportExtClass_eq_add_extClass_of_firstOrderTransport
    (R := ArtinLocalAlg.dualNumbers K K) (p := p.obj) (p' := q.obj) (hL := L.isLinear)
    (ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K) hD rfl
    (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
    (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f) hM θ hχ j
    ((congrArg (fun i ↦ (infinitesimalOperReduction hΦ hΦs h q).map j ≫ i.hom.app M)
      (L.infinitesimalTransportReductionIso_eq f)).symm.trans hj)

end ExtClass

variable [Invertible (2 : K)]

namespace InfinitesimalComparison

variable {L : ArtinianOperLift hΦ hΦs h} (φ : InfinitesimalComparison L)
  {p q r : InfinitesimalOperGroupoid K K}

/-- **Compatibility of a comparison with reduction modulo `ε` at an infinitesimal arrow `f`.** The
reduction of the transport of a module `M` along `f` is identified with that of `M` by the
compatibility of the lift with base change, and the reduction of the restriction of scalars of `M`
along `1 + ε D_f` is identified with that of `M` by `s ⊗ m ↦ s ⊗ m`. The condition is that the
comparison at `f` intertwines the two identifications. -/
def IsCompatibleWithReductionAt (f : p ⟶ q) : Prop :=
  Functor.isoWhiskerRight (firstOrderTransportIso φ f) (infinitesimalOperReduction hΦ hΦs h q) ≪≫
      infinitesimalOperCocycleReductionIso hΦ hΦs h f =
    L.infinitesimalTransportReductionIso f

/-- Compatibility with reduction at `f`, as an equation for every module `M`. -/
theorem isCompatibleWithReductionAt_iff {f : p ⟶ q} : φ.IsCompatibleWithReductionAt f ↔
    ∀ M : (relativeDiscreteCentralCharacterModules.{u}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory,
      (infinitesimalOperReduction hΦ hΦs h q).map ((firstOrderTransportIso φ f).hom.app M) ≫
          (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom.app M =
        (L.infinitesimalTransportReductionIso f).hom.app M := by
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
  rw [L.infinitesimalTransportReductionIso_id_hom_app p M,
    ← firstOrderTransportIso_hom_app_comp_transportId φ p M, Functor.map_comp]
  exact congrArg (P.map ((firstOrderTransportIso φ (𝟙 p)).hom.app M) ≫ ·) h₁

/-- **A comparison is compatible with reduction modulo `ε`** if it is so at every infinitesimal
arrow: on the reductions, the identification of the transport of the lift along `f` with restriction
of scalars along `1 + ε D_f` is the identity, when the reductions of both are identified with those
of the modules which are transported. -/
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
  have key := NatTrans.map_app_comp_map_app_comp_app (firstOrderTransportIso φ f).hom
    (firstOrderTransportIso φ g).hom (firstOrderTransportIso φ (f ≫ g)).hom
    (L.infinitesimalRestriction.actionTransportComp f g (f ≫ g) rfl).hom
    ((infinitesimalOperCocycle hΦ hΦs h).transportComp f g (f ≫ g) rfl).hom
    (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom
    (infinitesimalOperCocycleReductionIso hΦ hΦs h g).hom
    (infinitesimalOperCocycleReductionIso hΦ hΦs h (f ≫ g)).hom M
    (firstOrderTransportIso_transportComp_hom_app φ f g (f ≫ g) rfl M) hc
  rw [φ.isCompatibleWithReductionAt_iff.1 hf M, φ.isCompatibleWithReductionAt_iff.1 hg _] at key
  refine (cancel_epi (P.map
    ((L.infinitesimalRestriction.actionTransportComp f g (f ≫ g) rfl).hom.app M))).1 ?_
  exact key.trans (L.infinitesimalTransportReductionIso_comp_hom_app f g (f ≫ g) rfl M).symm

/-- **The sum formula.** Let the comparison `φ` be compatible with reduction at `f`, and let `D` be
any continuous derivation of `Û` over the arrow `f`, in the sense of
`TauCeti.CurrentAlgebra.IsInfinitesimalArrowLift`. For a first-order deformation `M` of `N` over the
source of `f`, transport along `f` adds the class of the self-extension of `N` given by `D` to the
class of `M` in `Ext¹(N, N)`. -/
theorem infinitesimalTransportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift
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
    L.infinitesimalTransportExtClass f hM θ =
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
  have h₂ : P.map ((firstOrderTransportIso φ f).inv.app M) ≫
      (L.infinitesimalTransportReductionIso f).hom.app M =
        (infinitesimalOperCocycleReductionIso hΦ hΦs h f).hom.app M :=
    (congrArg (_ ≫ ·) (φ.isCompatibleWithReductionAt_iff.1 hf M)).symm.trans
      ((P.mapIso ((firstOrderTransportIso φ f).app M)).inv_hom_id_assoc _)
  refine L.infinitesimalTransportExtClass_eq_add_extClass_of_firstOrderTransport f hM θ _
    (hD.firstOrderCharacter_objEquiv_symm h _)
    (i.inv.app M ≫ (firstOrderTransportIso φ f).inv.app M) ?_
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
theorem infinitesimalTransportExtClass_eq_add_extClass
    {f : p ⟶ q} (hf : φ.IsCompatibleWithReductionAt f)
    {M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory}
    (hM : IsFlatToFirstOrder (R := K[ε]) DualNumber.eps_mul_eps M.obj)
    {N : (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory}
    (θ : (infinitesimalOperReduction hΦ hΦs h p).obj M ≅ N) :
    L.infinitesimalTransportExtClass f hM θ =
      ((ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K).deformationClass
        (Y := (relativeDiscreteCentralCharacterModulesInclusion
          (infinitesimalOperCharacter hΦ hΦs h p)).obj M) hM θ : Ext.{u} N N 1) +
        DerivationExtension.extClass.{u, u}
          ((infinitesimalOperCocycle hΦ hΦs h).continuous_derivation f) N := by
  obtain ⟨p, rfl⟩ := (InfinitesimalOperGroupoid.objEquiv K K).surjective p
  obtain ⟨q, rfl⟩ := (InfinitesimalOperGroupoid.objEquiv K K).surjective q
  simpa only [infinitesimalOperCocycle_derivation] using
    hf.infinitesimalTransportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift
      (isInfinitesimalArrowLift_infinitesimalArrowDerivation hΦ hΦs h f) hM θ

/-- **Transport of a constant family.** Let the comparison `φ` be compatible with reduction at `f`,
and let `D` be a continuous derivation of `Û` over `f`. If the deformation `M` of `N` over the
source of `f` is isomorphic to a constant family `K[ε] ⊗ N₀`, the class of its transport along `f`
is the class of the self-extension of `N` given by `D`. -/
theorem infinitesimalTransportExtClass_eq_extClass_of_iso_moduleCatBaseChange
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
    L.infinitesimalTransportExtClass f hM θ =
      DerivationExtension.extClass.{u, u} (mem_continuousDerivationLieAlgebra.1 D.property) N := by
  have hs : (ArtinLocalAlg.forget K K).map (ArtinLocalAlg.residueToDualNumbers K K) ≫
      (ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)) =
        𝟙 _ := by
    rw [← Functor.map_comp, ArtinLocalAlg.residueToDualNumbers_comp_toResidue]
    exact (ArtinLocalAlg.forget K K).map_id _
  refine (hf.infinitesimalTransportExtClass_eq_add_extClass_of_isInfinitesimalArrowLift
    hD hM θ).trans ?_
  -- This uses the identification of the coefficients.
  exact (congrArg (· + _) ((ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers K K
    ).deformationClass_eq_zero_of_iso_moduleCatBaseChange hs hM θ i)).trans (zero_add _)

end IsCompatibleWithReductionAt

end InfinitesimalComparison

end ArtinianLift

/-! ### The type of lifts with compatible first-order data -/

section Refinement

variable [Invertible (2 : K)]

variable (hΦ hΦs h) in
/-- **Lifts of the critical categories of opers with compatible first-order data**: a relative lift
over all Artinian coefficients, with a first-order comparison which is compatible with reduction
modulo `ε`. The restriction to coefficients of jets and the value at the point are those of the
underlying lift, `TauCeti.CurrentAlgebra.ArtinianLift.toJetLift` and
`TauCeti.CurrentAlgebra.ArtinianLift.toPointLift`. No second-order data are included. -/
@[ext]
structure ArtinianOperFirstOrderRefinement where
  /-- The underlying relative lift. -/
  lift : ArtinianOperLift hΦ hΦs h
  /-- The comparison of its transport along infinitesimal arrows with restriction of scalars. -/
  comparison : lift.InfinitesimalComparison
  /-- The comparison is compatible with reduction modulo `ε`. -/
  isCompatibleWithReduction : comparison.IsCompatibleWithReduction

variable (hΦ hΦs h) in
/-- **The question whether a lift with compatible first-order data exists.** This is a statement,
which is not proved here, and which does not follow here from the existence of a lift. -/
def ArtinianOperFirstOrderRefinementConjecture : Prop :=
  Nonempty (ArtinianOperFirstOrderRefinement hΦ hΦs h)

/-- The conjecture says that a lift with compatible first-order data exists. -/
theorem artinianOperFirstOrderRefinementConjecture_iff :
    ArtinianOperFirstOrderRefinementConjecture hΦ hΦs h ↔
      Nonempty (ArtinianOperFirstOrderRefinement hΦ hΦs h) :=
  Iff.rfl

/-- The existence of a lift with compatible first-order data implies the existence of a lift, by
forgetting the first-order data. -/
theorem ArtinianOperFirstOrderRefinementConjecture.artinianOperLiftConjecture
    (H : ArtinianOperFirstOrderRefinementConjecture hΦ hΦs h) :
    ArtinianOperLiftConjecture hΦ hΦs h :=
  artinianOperLiftConjecture_iff.2 (H.map ArtinianOperFirstOrderRefinement.lift)

end Refinement

end TauCeti.CurrentAlgebra
