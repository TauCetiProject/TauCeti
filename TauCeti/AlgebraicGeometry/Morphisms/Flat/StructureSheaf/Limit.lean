/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Over
import TauCeti.Algebra.Category.Ring.AdjoinFinset
import TauCeti.CategoryTheory.Comma.Over

/-!
# Global functions under limits of base changes

For a quasi-compact, quasi-separated morphism, the comparison of global functions in a
base change is an isomorphism if it is an isomorphism at each stage of an affine-transition
presentation of the base. Over a Noetherian affine base, this reduces a test on arbitrary
affine base changes to the Noetherian affine case.

## References

* The Stacks Project, [Tag 01Z0](https://stacks.math.columbia.edu/tag/01Z0), on global
  sections of limits of schemes.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The global functions comparison under a quasi-compact, quasi-separated morphism is an
isomorphism at the limit of a cofiltered diagram if it is an isomorphism at every stage. -/
theorem isIso_appTop_pullback_fst_of_isLimit {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) [∀ ⦃i j⦄ (g : i ⟶ j), IsAffineHom (D.map g)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (t : D ⟶ (Functor.const J).obj S) {c : Cone D} (hc : IsLimit c) (b : c.pt ⟶ S)
    (hb : ∀ j, c.π.app j ≫ t.app j = b)
    (h : ∀ j, IsIso (pullback.fst (t.app j) f).appTop) :
    IsIso (pullback.fst b f).appTop := by
  have : Nonempty J := IsCofiltered.nonempty
  let F := Over.pullback f ⋙ Over.forget X
  let E := Over.lift D t ⋙ F
  let q := F.mapCone (Over.liftCone D t c b hb)
  have hq : IsLimit q := isLimitOfPreserves F (Over.isLimitLiftCone D t c b hb hc)
  have {i j : J} (g : i ⟶ j) : IsAffineHom (E.map g) :=
    MorphismProperty.of_isPullback
      (Over.isPullback_pullback_map_left f ((Over.lift D t).map g)).flip
      (inferInstanceAs (IsAffineHom (D.map g)))
  have (j : J) : CompactSpace (E.obj j) :=
    inferInstanceAs (CompactSpace ↥(pullback (t.app j) f))
  have (j : J) : QuasiSeparatedSpace (E.obj j) := by
    have hp : QuasiSeparated (pullback.fst (t.app j) f) :=
      MorphismProperty.of_isPullback (P := @QuasiSeparated)
        (IsPullback.of_hasPullback (t.app j) f).flip ‹QuasiSeparated f›
    exact @quasiSeparatedSpace_of_quasiSeparated _ _ (pullback.fst (t.app j) f) inferInstance hp
  let p : E ⟶ D :=
    { app j := pullback.fst (t.app j) f
      naturality i j g := by
        -- Expose the map of the pullback functor so the projection formula applies.
        change ((Over.pullback f).map ((Over.lift D t).map g)).left ≫
          pullback.fst (t.app j) f = pullback.fst (t.app i) f ≫ D.map g
        exact pullback.lift_fst _ _ _ }
  let α : D.op ⋙ Scheme.Γ ⟶ E.op ⋙ Scheme.Γ :=
    { app j := (p.app j.unop).appTop
      naturality i j g := by
        -- The opposite scheme diagrams reverse the naturality square of the projections.
        change (D.map g.unop).appTop ≫ (p.app j.unop).appTop =
          (p.app i.unop).appTop ≫ (E.map g.unop).appTop
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, p.naturality] }
  have (j : Jᵒᵖ) : IsIso (α.app j) := h j.unop
  have := NatIso.isIso_of_isIso_app α
  let e := asIso α
  let h₁ := (nonempty_isColimit_Γ_mapCocone D c hc).some
  let h₂ := (nonempty_isColimit_Γ_mapCocone E q hq).some
  let h₂' := (IsColimit.precomposeHomEquiv e _).symm h₂
  let e' : Γ(c.pt, ⊤) ≅ Γ(pullback b f, ⊤) := h₁.coconePointUniqueUpToIso h₂'
  have heq : (pullback.fst b f).appTop = e'.hom := by
    apply h₁.hom_ext
    intro j
    refine Eq.trans ?_ (IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂' j).symm
    -- The two sides are the pullbacks along the sides of the stage projection square.
    change (c.π.app j.unop).appTop ≫ (pullback.fst b f).appTop =
      (p.app j.unop).appTop ≫ (q.π.app j.unop).appTop
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (pullback.lift_fst (f := t.app j.unop) (g := f)
      (pullback.fst b f ≫ c.π.app j.unop) (pullback.snd b f) (by
        rw [Category.assoc, hb, pullback.condition])).symm
  rw [heq]
  exact e'.isIso_hom

/-- Over an affine locally Noetherian base, it suffices to test the global functions comparison
of a quasi-compact, quasi-separated morphism on affine locally Noetherian base changes. -/
theorem isIso_appTop_pullback_snd_of_noetherian_tests {X S : Scheme.{u}} [IsAffine S]
    [IsLocallyNoetherian S] (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (h : ∀ (T : Scheme.{u}) [IsAffine T] [IsLocallyNoetherian T] (g : T ⟶ S),
      IsIso (pullback.snd f g).appTop) {T : Scheme.{u}} [IsAffine T] (b : T ⟶ S) :
    IsIso (pullback.snd f b).appTop := by
  classical
  let A := Γ(S, ⊤)
  let B := Γ(T, ⊤)
  let : Algebra A B := b.appTop.hom.toAlgebra
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  let D := (TauCeti.CommRingCat.adjoinFinsetDiagram A B).op ⋙ Scheme.Spec
  let k := Scheme.Spec.mapCone (TauCeti.CommRingCat.adjoinFinsetCocone A B).op
  let c := k.extend T.isoSpec.hom
  have hk : IsLimit k := isLimitOfPreserves Scheme.Spec
    (TauCeti.CommRingCat.isColimitAdjoinFinsetCocone A B).op
  have hc : IsLimit c := hk.ofIsoLimit (k.extendIso T.isoSpec.symm)
  have {i j : (Finset B)ᵒᵖ} (g : i ⟶ j) : IsAffineHom (D.map g) := by dsimp [D]; infer_instance
  have (j : (Finset B)ᵒᵖ) : IsAffine (D.obj j) := by dsimp [D]; infer_instance
  have (j : (Finset B)ᵒᵖ) : IsLocallyNoetherian (D.obj j) := by
    have := Algebra.FiniteType.adjoin_of_finite (R := A) j.unop.finite_toSet
    exact isLocallyNoetherian_Spec.mpr
      (Algebra.FiniteType.isNoetherianRing A (Algebra.adjoin A (j.unop : Set B)))
  let t : D ⟶ (Functor.const _).obj S :=
    { app j := Spec.map (CommRingCat.ofHom (algebraMap A (Algebra.adjoin A (j.unop : Set B)))) ≫
        S.isoSpec.inv
      naturality i j g := by
        simp only [D, Functor.comp_map, Functor.op_map, Scheme.Spec_map,
          TauCeti.CommRingCat.adjoinFinsetDiagram_map, Functor.const_obj_map]
        -- The diagram maps are inclusions of subalgebras, so they commute with algebraMap.
        change Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
          (Algebra.adjoin_mono (Finset.coe_subset.mpr g.unop.le))).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (Algebra.adjoin A (j.unop : Set B)))) ≫
          S.isoSpec.inv = (Spec.map (CommRingCat.ofHom
            (algebraMap A (Algebra.adjoin A (i.unop : Set B)))) ≫ S.isoSpec.inv) ≫ 𝟙 S
        rw [Category.comp_id, ← Spec.map_comp_assoc]
        rfl }
  have hb (j : (Finset B)ᵒᵖ) : c.π.app j ≫ t.app j = b := by
    -- The explicit affine model identifies the cone map with the inclusion of coordinate rings.
    change (T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.adjoin A (j.unop : Set B)).val.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Algebra.adjoin A (j.unop : Set B)))) ≫
        S.isoSpec.inv = b
    rw [Category.assoc, ← Spec.map_comp_assoc,
      show CommRingCat.ofHom (algebraMap A (Algebra.adjoin A (j.unop : Set B))) ≫
        CommRingCat.ofHom (Algebra.adjoin A (j.unop : Set B)).val.toRingHom = b.appTop from rfl,
      Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have := f.isIso_appTop_pullback_fst_of_isLimit D t hc b hb fun j ↦ by
    have := h (D.obj j) (t.app j)
    rw [← pullbackSymmetry_hom_comp_snd (f := t.app j) (g := f), Scheme.Hom.comp_appTop]
    have : IsIso ((pullbackSymmetry (t.app j) f).hom.appTop) :=
      inferInstanceAs (IsIso (Scheme.Γ.map (pullbackSymmetry (t.app j) f).hom.op))
    infer_instance
  rw [← pullbackSymmetry_hom_comp_fst (f := f) (g := b), Scheme.Hom.comp_appTop]
  have : IsIso ((pullbackSymmetry f b).hom.appTop) :=
    inferInstanceAs (IsIso (Scheme.Γ.map (pullbackSymmetry f b).hom.op))
  infer_instance

end AlgebraicGeometry.Scheme.Hom
