/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
import TauCeti.AlgebraicGeometry.LineBundle.SectionLift.BaseChange
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.BaseChange

/-!
# Base change of commutators of lifts of translations

Let `G` be a group scheme over a ring `R` and `L` a line bundle on `G`. When every global function
on `G` comes from `R`, as for an abelian scheme, lifts to `L` of the translations by two commuting
sections of `G` commute up to a scalar in `R`, the value of the commutator pairing of the theta
group of `L`; in general they commute only up to a unit global function. This file shows that
such a scalar is compatible with base change along a ring homomorphism `φ : R → K`: if
`Φ (Ψ s) = c • Ψ (Φ s)` over `R`, then the base-changed lifts satisfy the same relation with
`φ c` on the section pulled back from `s`.

## Main results

* `TauCeti.AlgebraicGeometry.apply_apply_eq_smul_apply_apply_of_isSectionLift_leftTranslation`:
  commutators of lifts of translations are compatible with base change.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), §1, for
  the theta group of a line bundle and its commutator pairing.
* Adapted from `New.ThetaObject.IsPullbackAlong.translationLift_comm_coordSection` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  stated there for the coordinate sections of an object of a theta family.
-/

public section

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- **Commutators of lifts of translations are compatible with base change.** Let `G` be a group
scheme over a ring `R`, `φ : R → K` a ring homomorphism and `G'` the base change of `G` to `K`, all
of whose global functions come from `K`. Let `z`, `w` be sections of `G` and `z'`, `w'` the
sections of `G'` with the same images in `G`, let `Φ`, `Ψ` be lifts of the translations by `z`, `w`
to a line bundle `L` on `G` and `Φ'`, `Ψ'` lifts of the translations by `z'`, `w'` to a line bundle
`L'` on `G'`, and let `P` be a lift of the projection `G' ⟶ G`. If `Φ (Ψ s) = c • Ψ (Φ s)` for a
section `s` of `L` and `c : R`, then `Φ' (Ψ' (P s)) = φ c • Ψ' (Φ' (P s))`. -/
theorem apply_apply_eq_smul_apply_apply_of_isSectionLift_leftTranslation {R K : Type u}
    [CommRing R] [CommRing K] (φ : R →+* K) {G : Over (Spec (.of R))} [GrpObj G]
    (hK : Function.Surjective (Scheme.Modules.baseRingToGlobalSections K
      ((Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj G).left))
    {L : InvertibleSheaf G.left}
    {L' : InvertibleSheaf ((Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj G).left}
    {P : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤)}
    (hP : (Limits.pullback.fst G.hom (Spec.map (CommRingCat.ofHom φ))).IsSectionLift L.obj L'.obj P)
    {z w : 𝟙_ (Over (Spec (.of R))) ⟶ G}
    {z' w' : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj G}
    (hz : z'.left ≫ Limits.pullback.fst G.hom _ = Spec.map (CommRingCat.ofHom φ) ≫ z.left)
    (hw : w'.left ≫ Limits.pullback.fst G.hom _ = Spec.map (CommRingCat.ofHom φ) ≫ w.left)
    {Φ Ψ : Γ(L.obj, ⊤) → Γ(L.obj, ⊤)} {Φ' Ψ' : Γ(L'.obj, ⊤) → Γ(L'.obj, ⊤)}
    (hΦ : (leftTranslation z).hom.left.IsSectionLift L.obj L.obj Φ)
    (hΨ : (leftTranslation w).hom.left.IsSectionLift L.obj L.obj Ψ)
    (hΦ' : (leftTranslation z').hom.left.IsSectionLift L'.obj L'.obj Φ')
    (hΨ' : (leftTranslation w').hom.left.IsSectionLift L'.obj L'.obj Ψ')
    {c : R} {s : Γ(L.obj, ⊤)} (hs : Φ (Ψ s) = c • Ψ (Φ s)) :
    Φ' (Ψ' (P s)) = φ c • Ψ' (Φ' (P s)) :=
  hP.apply_apply_eq_smul_apply_apply hK Limits.pullback.condition
    (leftTranslation_hom_left_comp_pullback_fst _ hz)
    (leftTranslation_hom_left_comp_pullback_fst _ hw) hΦ hΨ hΦ' hΨ' hs

end TauCeti.AlgebraicGeometry
