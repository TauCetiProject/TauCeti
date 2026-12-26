/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.AlgebraicGeometry.Sites.Zariski.Coproduct

/-!
# Coproducts of schemes over a fixed base

Sections glue across the summands when the associated presheaf of pairs is a Zariski sheaf.
To compare maps into such a coproduct, one may restrict to the open sets on which both maps
factor through the same summand.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable {S : Scheme.{u}} {ι : Type v} [Small.{u} ι] (Y : ι → Over S)

/-- The scheme coproduct of a family over `S`, equipped with the induced map to `S`. -/
@[expose]
def sigmaOver : Over S :=
  Over.mk (Sigma.desc fun i ↦ (Y i).hom)

/-- The coprojection over the common base. -/
def sigmaOverι (i : ι) : Y i ⟶ sigmaOver Y :=
  Over.homMk (Sigma.ι (fun j ↦ (Y j).left) i) (Sigma.ι_comp_desc _ _)

/-- The scheme underlying the coproduct over the base. -/
@[simp]
theorem sigmaOver_left : (sigmaOver Y).left = ∐ fun i ↦ (Y i).left := (rfl)

/-- The coproduct structure map is induced by the summand structure maps. -/
@[simp]
theorem sigmaOver_hom : (sigmaOver Y).hom = Sigma.desc (fun i ↦ (Y i).hom) := (rfl)

/-- The underlying morphism of the coprojection is the scheme coprojection. -/
@[simp]
theorem sigmaOverι_left (i : ι) : (sigmaOverι Y i).left = Sigma.ι (fun j ↦ (Y j).left) i := (rfl)

instance (i : ι) : IsOpenImmersion (sigmaOverι Y i).left := by
  rw [sigmaOverι_left]
  exact inferInstanceAs (IsOpenImmersion (Sigma.ι (fun j ↦ (Y j).left) i))

private theorem exists_section_sigmaOver_of_pair
    {P : (Over S)ᵒᵖ ⥤ Type (u + 1)} {a : ∀ i, P.obj (op (Y i))}
    (t : (Over.sigmaPresheaf P).obj (op (sigmaOver Y).left))
    (h : ∀ i, (Over.sigmaPresheaf P).map (sigmaOverι Y i).left.op t = ⟨(Y i).hom, a i⟩) :
    ∃ s : P.obj (op (sigmaOver Y)),
      (⟨(sigmaOver Y).hom, s⟩ : (Over.sigmaPresheaf P).obj (op (sigmaOver Y).left)) = t ∧
        ∀ i, P.map (sigmaOverι Y i).op s = a i := by
  obtain ⟨q, s⟩ := t
  have hq : q = (sigmaOver Y).hom := by
    apply Sigma.hom_ext
    intro i
    rw [← sigmaOverι_left Y i]
    have hi := h i
    rw [Over.sigmaPresheaf_map] at hi
    exact (congrArg Sigma.fst hi).trans (Over.w (sigmaOverι Y i)).symm
  subst q
  refine ⟨s, rfl, fun i ↦ ?_⟩
  exact eq_of_heq (Sigma.mk.inj
    ((Over.sigmaPresheaf_map_left_mk (sigmaOverι Y i) s).symm.trans (h i))).2

/-- Sections over the summands glue uniquely if the presheaf of pairs is a Zariski sheaf. -/
theorem existsUnique_section_sigmaOver {P : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (hP : Presieve.IsSheaf Scheme.zariskiTopology (Over.sigmaPresheaf P))
    (a : ∀ i, P.obj (op (Y i))) :
    ∃! s : P.obj (op (sigmaOver Y)), ∀ i, P.map (sigmaOverι Y i).op s = a i := by
  let F := Over.sigmaPresheaf P
  let b (i : ι) : uliftYoneda.{u + 1}.obj (Y i).left ⟶ F :=
    uliftYonedaEquiv.symm ⟨(Y i).hom, a i⟩
  obtain ⟨z, hz, huniq⟩ := existsUnique_uliftYoneda_sigma_desc hP b
  let t : F.obj (op (sigmaOver Y).left) := uliftYonedaEquiv z
  have hres (i : ι) : F.map (sigmaOverι Y i).left.op t = ⟨(Y i).hom, a i⟩ :=
    (uliftYonedaEquiv_naturality z (sigmaOverι Y i).left.op).trans
      ((congrArg uliftYonedaEquiv (hz i)).trans (uliftYonedaEquiv.apply_symm_apply _))
  obtain ⟨s, hs, hmap⟩ := exists_section_sigmaOver_of_pair Y t hres
  refine ⟨s, hmap, fun w hw ↦ ?_⟩
  let w' : F.obj (op (∐ fun i ↦ (Y i).left)) := ⟨(sigmaOver Y).hom, w⟩
  have hrestrict (i : ι) : F.map (sigmaOverι Y i).left.op w' = ⟨(Y i).hom, a i⟩ :=
    (Over.sigmaPresheaf_map_left_mk (sigmaOverι Y i) w).trans
      (congrArg (Sigma.mk (Y i).hom) (hw i))
  have he := huniq (uliftYonedaEquiv.symm w') fun i ↦ by
    rw [uliftYonedaEquiv_symm_naturality_left]
    apply congrArg uliftYonedaEquiv.symm
    rw [← sigmaOverι_left]
    exact hrestrict i
  have hw' : w' = t :=
    (uliftYonedaEquiv.apply_symm_apply w').symm.trans (congrArg uliftYonedaEquiv he)
  exact eq_of_heq (Sigma.mk.inj (hw'.trans hs.symm)).2

/-- A map into a coproduct over `S` factors through a summand when its range lies there. -/
theorem exists_comp_sigmaOverι_of_range_subset {T : Over S} (g : T ⟶ sigmaOver Y) (i : ι)
    (h : Set.range g.left ⊆ Set.range (sigmaOverι Y i).left) :
    ∃ b : T ⟶ Y i, b ≫ sigmaOverι Y i = g := by
  let j := sigmaOverι Y i
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (sigmaOverι Y i).left)
  let l := IsOpenImmersion.lift j.left g.left h
  have hl : l ≫ j.left = g.left := IsOpenImmersion.lift_fac _ _ _
  have hw : l ≫ (Y i).hom = T.hom := by
    rw [← Over.w j, ← Category.assoc, hl, Over.w]
  exact ⟨Over.homMk l hw, Over.OverMorphism.ext hl⟩

/-- To compare two maps that land pointwise in common summands, it suffices to compare
their factorizations after restriction to a common summand. -/
theorem sigmaOver_hom_ext {T : Over S} {a b : T ⟶ sigmaOver Y}
    (h : ∀ x : T.left, ∃ i, a.left x ∈ Set.range (sigmaOverι Y i).left ∧
      b.left x ∈ Set.range (sigmaOverι Y i).left)
    (hlocal : ∀ {W : Over S} (j : W ⟶ T) (i : ι) (a' b' : W ⟶ Y i),
      a' ≫ sigmaOverι Y i = j ≫ a → b' ≫ sigmaOverι Y i = j ≫ b → a' = b') :
    a = b := by
  let k (i : ι) := (sigmaOverι Y i).left
  have (i : ι) : IsOpenImmersion (k i) :=
    inferInstanceAs (IsOpenImmersion (sigmaOverι Y i).left)
  let U (i : ι) := a.left ⁻¹ᵁ (k i).opensRange ⊓ b.left ⁻¹ᵁ (k i).opensRange
  have hc : IsOpenCover U := by
    refine .mk (top_unique fun x _ ↦ ?_)
    obtain ⟨i, ha, hb⟩ := h x
    exact Opens.mem_iSup.mpr ⟨i, ⟨ha, hb⟩⟩
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext (T.left.openCoverOfIsOpenCover U hc) _ _ fun i ↦ ?_
  let W : Over S := Over.mk ((U i).ι ≫ T.hom)
  let j : W ⟶ T := Over.homMk (U i).ι
  have ha : Set.range (j ≫ a).left ⊆ Set.range (k i) := by
    rintro _ ⟨x, rfl⟩
    exact x.property.1
  have hb : Set.range (j ≫ b).left ⊆ Set.range (k i) := by
    rintro _ ⟨x, rfl⟩
    exact x.property.2
  obtain ⟨a', ea⟩ := exists_comp_sigmaOverι_of_range_subset Y (j ≫ a) i ha
  obtain ⟨b', eb⟩ := exists_comp_sigmaOverι_of_range_subset Y (j ≫ b) i hb
  exact congrArg Over.Hom.left
    (ea.symm.trans ((congrArg (· ≫ sigmaOverι Y i) (hlocal j i a' b' ea eb)).trans eb))

end

end TauCeti.AlgebraicGeometry
