/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Coproducts of schemes over a fixed base

`Scheme.sigmaOver` is the disjoint union of a family of schemes over a common base, and
`Scheme.sigmaOverι` gives the inclusions that exhibit it as a coproduct in the slice category.
To compare maps into it, one may restrict to the open sets on which both maps factor through
the same summand.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}} {ι : Type*} [Small.{u} ι] (V : ι → Over S)

/-- The disjoint union, over `S`, of a family of `S`-schemes: the coproduct `∐ (V i).left` of the
underlying schemes, with the structure morphism induced by those of the `V i`. -/
noncomputable abbrev sigmaOver : Over S :=
  Over.mk (Sigma.desc fun i ↦ (V i).hom)

/-- The inclusion of a member of a family of `S`-schemes into its disjoint union. -/
noncomputable abbrev sigmaOverι (i : ι) : V i ⟶ sigmaOver V :=
  Over.homMk (Sigma.ι (fun i ↦ (V i).left) i)

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable {S : Scheme.{u}} {ι : Type v} [Small.{u} ι] (Y : ι → Over S)

/-- A point is in the image of a coprojection exactly when its summand has that index. -/
theorem mem_range_sigmaOverι_left_iff (i : ι) (x : (Scheme.sigmaOver Y).left) :
    x ∈ Set.range (Scheme.sigmaOverι Y i).left ↔ sigmaIndex (fun j ↦ (Y j).left) x = i :=
  (Set.ext_iff.mp (sigmaIndex_fiber (fun j ↦ (Y j).left) i) x).symm

/-- The disjoint union of schemes over `S` is their coproduct in `Over S`. -/
def isColimitSigmaOver : IsColimit (Cofan.mk (Scheme.sigmaOver Y) (Scheme.sigmaOverι Y)) :=
  isColimitOfIsColimitCofanMkObj (Over.forget S) Y _ (coproductIsCoproduct _)

/-- Each summand is an open subscheme of the coproduct over the base. -/
instance (i : ι) : IsOpenImmersion (Scheme.sigmaOverι Y i).left :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun j ↦ (Y j).left) i))

/-- Each summand is a closed subscheme of the coproduct over the base. -/
instance (i : ι) : IsClosedImmersion (Scheme.sigmaOverι Y i).left :=
  isClosedImmersion_sigmaι (fun j ↦ (Y j).left) i

/-- A map into a coproduct over `S` factors through a summand when its range lies there. -/
theorem exists_comp_sigmaOverι_of_range_subset {T : Over S} (g : T ⟶ Scheme.sigmaOver Y) (i : ι)
    (h : Set.range g.left ⊆ Set.range (Scheme.sigmaOverι Y i).left) :
    ∃ b : T ⟶ Y i, b ≫ Scheme.sigmaOverι Y i = g :=
  ⟨(overHomEquivOfIsOpenImmersion (Scheme.sigmaOverι Y i)).symm ⟨g, h⟩,
    overHomEquivOfIsOpenImmersion_symm_comp _ ⟨g, h⟩⟩

/-- To compare two maps that land pointwise in common summands, it suffices to compare
their factorizations after restriction to a common summand. -/
theorem sigmaOver_hom_ext {T : Over S} {a b : T ⟶ Scheme.sigmaOver Y}
    (h : ∀ x : T.left, ∃ i, a.left x ∈ Set.range (Scheme.sigmaOverι Y i).left ∧
      b.left x ∈ Set.range (Scheme.sigmaOverι Y i).left)
    (hlocal : ∀ {W : Over S} (j : W ⟶ T) (i : ι) (a' b' : W ⟶ Y i),
      a' ≫ Scheme.sigmaOverι Y i = j ≫ a → b' ≫ Scheme.sigmaOverι Y i = j ≫ b → a' = b') :
    a = b := by
  let k (i : ι) := (Scheme.sigmaOverι Y i).left
  have (i : ι) : IsOpenImmersion (k i) :=
    inferInstanceAs (IsOpenImmersion (Scheme.sigmaOverι Y i).left)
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
    (ea.symm.trans ((congrArg (· ≫ Scheme.sigmaOverι Y i) (hlocal j i a' b' ea eb)).trans eb))

end

end TauCeti.AlgebraicGeometry
