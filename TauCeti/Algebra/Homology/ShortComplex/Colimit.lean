/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Homology and exact colimits

Mathlib shows that homology of short complexes in an abelian category commutes with colimits of
every shape whose colimits are exact (an instance of
`Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible`), and that taking
the short complex of a homological complex at one degree preserves all existing colimits. This
file deduces that homology of homological complexes commutes with such colimits, and reads off
quasi-isomorphisms out of a coproduct, coproducts of quasi-isomorphisms and, more generally,
colimits of quasi-isomorphisms. It also records that such colimits of exact sequences are exact.

## Main results

* `CategoryTheory.ComposableArrows.exact_mk₂_colimMap`: a colimit, of any exact shape, of exact
  sequences `G₁ ⟶ G₂ ⟶ G₃` is exact.
* `TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape`: homology of homological
  complexes preserves colimits of any exact shape.
* `TauCeti.quasiIsoAt_sigmaDesc_iff`: a map out of a coproduct is a quasi-isomorphism in a degree
  exactly when its restrictions exhibit the homology of the target as the coproduct of the
  homologies of the summands.
* `TauCeti.quasiIsoAt_sigmaMap_iff`: a coproduct of maps is a quasi-isomorphism in a degree exactly
  when every map is.
* `TauCeti.quasiIso_of_isColimit`: a morphism of colimits of diagrams of homological complexes
  induced by an objectwise quasi-isomorphism is a quasi-isomorphism.
-/

public section

namespace CategoryTheory.ComposableArrows

open Limits

/-- **Colimits of exact sequences.** When colimits of shape `J` are exact, a sequence
`G₁ ⟶ G₂ ⟶ G₃` of diagrams of shape `J` which is exact at every object of `J` induces an exact
sequence of colimits. -/
lemma exact_mk₂_colimMap {C : Type*} [Category* C] [Abelian C] {J : Type*} [Category* J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] {G₁ G₂ G₃ : J ⥤ C} (a : G₁ ⟶ G₂)
    (b : G₂ ⟶ G₃) (h : ∀ j, (mk₂ (a.app j) (b.app j)).Exact) :
    (mk₂ (colimMap a) (colimMap b)).Exact := by
  let S : ShortComplex (J ⥤ C) := ShortComplex.mk a b (by ext j; exact (h j).toIsComplex.zero 0)
  exact ((ShortComplex.exact_of_forall_evaluation S fun j ↦ (h j).exact 0).map
    colim).exact_toComposableArrows

end CategoryTheory.ComposableArrows

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w w' u' v'

variable {C : Type u'} [Category.{v'} C] [Abelian C]
variable {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
variable {I : Type*} (c : ComplexShape I) (q : I)

/-- Homology in any degree of a homological complex preserves colimits of any exact shape. -/
instance homologicalComplexHomologyFunctor_preservesColimitsOfShape :
    PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor C c q) := by
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso C c q).symm

section Coproduct

variable {β : Type w} [HasColimitsOfShape (Discrete β) C] [HasExactColimitsOfShape (Discrete β) C]
  {c q} {K : β → HomologicalComplex C c} {L : HomologicalComplex C c}

/-- **Quasi-isomorphisms out of a coproduct.** When coproducts indexed by `β` are exact, a map out
of the coproduct of a family of homological complexes is a quasi-isomorphism in degree `q` exactly
when its restrictions to the summands exhibit the homology of the target in degree `q` as the
coproduct of the homologies of the summands. -/
theorem quasiIsoAt_sigmaDesc_iff (f : ∀ b, K b ⟶ L) :
    QuasiIsoAt (Sigma.desc f) q ↔ Nonempty (IsColimit
      (Cofan.mk (L.homology q) fun b ↦ HomologicalComplex.homologyMap (f b) q)) := by
  have h := sigmaComparison_map_desc (HomologicalComplex.homologyFunctor C c q) K L f
  simp only [HomologicalComplex.homologyFunctor_map] at h
  rw [quasiIsoAt_iff_isIso_homologyMap, Cofan.nonempty_isColimit_iff_isIso_sigmaDesc]
  exact (isIso_comp_left_iff (sigmaComparison _ K) _).symm.trans (iff_of_eq (congrArg IsIso h))

/-- **Coproducts of quasi-isomorphisms.** When coproducts indexed by `β` are exact, the coproduct
of a family of maps of homological complexes is a quasi-isomorphism in degree `q` exactly when
every map of the family is. Each map of the family is a retract of the coproduct, which gives one
direction; homology commutes with the coproduct, which gives the other. -/
theorem quasiIsoAt_sigmaMap_iff {K L : β → HomologicalComplex C c} (f : ∀ b, K b ⟶ L b) :
    QuasiIsoAt (Limits.Sigma.map f) q ↔ ∀ b, QuasiIsoAt (f b) q := by
  classical
  constructor
  · intro _ b
    -- `f b` is a retract of `Sigma.map f`: include the summand `b`, then project onto it.
    have r : RetractArrow (f b) (Limits.Sigma.map f) :=
      { i := Arrow.homMk (Sigma.ι K b) (Sigma.ι L b) (Sigma.ι_map f b)
        r := Arrow.homMk (Sigma.π K b) (Sigma.π L b) (Sigma.hom_ext _ _ fun b' ↦ by
          by_cases h : b' = b
          · subst h
            simp
          · simp [Sigma.ι_π_of_ne _ h, Sigma.ι_π_of_ne_assoc _ h])
        retract := Arrow.hom_ext _ _ (Sigma.ι_π_eq_id K b) (Sigma.ι_π_eq_id L b) }
    exact quasiIsoAt_of_retract r q
  · intro hf
    let G := HomologicalComplex.homologyFunctor C c q
    have h := sigmaComparison_map_sigmaMap G f
    have (b : β) : IsIso (G.map (f b)) := (quasiIsoAt_iff_isIso_homologyMap (f b) q).mp (hf b)
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (sigmaComparison G K ≫ G.map (Limits.Sigma.map f)) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left (sigmaComparison G K) (G.map (Limits.Sigma.map f))

end Coproduct

section Diagram

variable {c} {F G : J ⥤ HomologicalComplex C c}

/-- **Colimits of quasi-isomorphisms.** When colimits of shape `J` are exact, a morphism between
the points of colimit cocones over two diagrams of homological complexes is a quasi-isomorphism
as soon as it is compatible with a morphism of diagrams which is a quasi-isomorphism at every
object: homology commutes with the two colimits. -/
theorem quasiIso_of_isColimit {s : Cocone F} {t : Cocone G} (hs : IsColimit s)
    (ht : IsColimit t) (α : F ⟶ G) [∀ j, QuasiIso (α.app j)] (φ : s.pt ⟶ t.pt)
    (hφ : ∀ j, s.ι.app j ≫ φ = α.app j ≫ t.ι.app j) : QuasiIso φ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C c n
  have (j : J) : IsIso ((Functor.whiskerRight α H).app j) :=
    (quasiIsoAt_iff_isIso_homologyMap (α.app j) n).1 inferInstance
  have : IsIso (Functor.whiskerRight α H) := NatIso.isIso_of_isIso_app _
  let e := (isColimitOfPreserves H hs).coconePointsIsoOfNatIso (isColimitOfPreserves H ht)
    (asIso (Functor.whiskerRight α H))
  have : H.map φ = e.hom := (isColimitOfPreserves H hs).hom_ext fun j ↦ by
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    simp only [Functor.mapCocone_ι_app, asIso_hom, Functor.whiskerRight_app]
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (hφ j)
  exact (this ▸ inferInstance : IsIso (H.map φ))

end Diagram

end TauCeti
