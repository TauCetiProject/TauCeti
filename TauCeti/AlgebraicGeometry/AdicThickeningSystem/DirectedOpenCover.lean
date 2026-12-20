/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.Gluing
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Basic

/-!
# Locally directed open covers of adic thickening systems

A *locally directed open cover* of an adic thickening system `𝔛`
(`TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover`) is a family of adic thickening
systems `X i` indexed by a preorder, with morphisms `f i : X i ⟶ 𝔛` and transition morphisms
`X i ⟶ X j` for `i ≤ j` over `𝔛`, such that at every level `n` the components `(f i).app n` are
open immersions covering `𝔛.X n`, and the intersection of the images of `X i` and `X j` is covered
by the images of the `X k` with `k ≤ i` and `k ≤ j`. The formal completions of the affine opens of
a scheme `X` form such a cover of its formal completion along a closed subscheme
(`AlgebraicGeometry.Scheme.formalCompletion.directedAffineCover`).

At every level `n`, such a cover is a locally directed open cover of the scheme `𝔛.X n` in the
sense of Mathlib (`TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover.levelCover`),
so `𝔛.X n` is the colimit of the diagram `levelFunctor n` of the `n`-th levels of the members of
the cover (`TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover.levelIso`). Sheaves of
modules on `𝔛.X n` can therefore be glued from modules on the `n`-th levels of the members of the
cover, which is how coherent formal modules on `𝔛` are glued from coherent formal modules on the
members of the cover.

## Main definitions

* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover`: a locally directed open
  cover of an adic thickening system.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover.levelCover`: the locally
  directed open cover of the `n`-th level by the `n`-th levels of the members of the cover.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover.levelFunctor`: the diagram of
  the `n`-th levels of the members of the cover.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover.levelIso`: the `n`-th level of
  `𝔛` is the colimit of this diagram.

## References

* [Stacks Project, Section 26.14](https://stacks.math.columbia.edu/tag/01JA), gluing schemes.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem

/-- A *locally directed open cover* of an adic thickening system `𝔛`: adic thickening systems
`X i` indexed by a preorder, with morphisms `f i : X i ⟶ 𝔛` and transition morphisms
`X i ⟶ X j` for `i ≤ j` over `𝔛`, such that at every level `n` the components `(f i).app n` are
open immersions covering `𝔛.X n`, and every point of the intersection of the images of `X i` and
`X j` at level `n` comes from some `X k` with `k ≤ i` and `k ≤ j`. -/
structure DirectedOpenCover (𝔛 : AdicThickeningSystem.{u}) where
  /-- The index set of the cover. -/
  I₀ : Type u
  /-- The order of the index set. -/
  [preorder : Preorder I₀]
  /-- The members of the cover. -/
  X : I₀ → AdicThickeningSystem.{u}
  /-- The morphisms from the members of the cover. -/
  f (i : I₀) : X i ⟶ 𝔛
  /-- The transition morphisms. -/
  trans {i j : I₀} (h : i ≤ j) : X i ⟶ X j
  /-- The transition morphism along `i ≤ i` is the identity. -/
  trans_rfl (i : I₀) : trans (le_refl i) = 𝟙 (X i)
  /-- The transition morphisms are compatible with composition. -/
  trans_trans {i j k : I₀} (h : i ≤ j) (h' : j ≤ k) : trans (h.trans h') = trans h ≫ trans h'
  /-- The transition morphisms are morphisms over `𝔛`. -/
  trans_f {i j : I₀} (h : i ≤ j) : trans h ≫ f j = f i
  /-- At every level, the morphisms from the members of the cover are open immersions. -/
  isOpenImmersion_f_app (i : I₀) (n : ℕ) : IsOpenImmersion ((f i).app n)
  /-- At every level, the images of the members of the cover cover `𝔛`. -/
  exists_mem_range (n : ℕ) (x : 𝔛.X n) : ∃ i, x ∈ Set.range ((f i).app n)
  /-- At every level, the intersection of the images of `X i` and `X j` is covered by the images
  of the `X k` with `k ≤ i` and `k ≤ j`. -/
  directed (n : ℕ) {i j : I₀} (x : (pullback ((f i).app n) ((f j).app n)).carrier) :
    ∃ (k : I₀) (hki : k ≤ i) (hkj : k ≤ j) (y : (X k).X n),
      pullback.lift ((trans hki).app n) ((trans hkj).app n)
        (by rw [← comp_app, ← comp_app, trans_f, trans_f]) y = x

namespace DirectedOpenCover

variable {𝔛 : AdicThickeningSystem.{u}} (𝒰 : 𝔛.DirectedOpenCover)

attribute [instance] preorder isOpenImmersion_f_app

attribute [reassoc (attr := simp)] trans_f

/-- The transition morphisms of a locally directed open cover are open immersions at every level,
since the morphisms from the members of the cover are. -/
instance isOpenImmersion_trans_app {i j : 𝒰.I₀} (h : i ≤ j) (n : ℕ) :
    IsOpenImmersion ((𝒰.trans h).app n) :=
  have : IsOpenImmersion ((𝒰.trans h).app n ≫ (𝒰.f j).app n) := by
    rw [← comp_app, trans_f]; infer_instance
  .of_comp _ ((𝒰.f j).app n)

/-- The transition morphism along `i ≤ i` is the identity at every level. -/
theorem trans_rfl_app (i : 𝒰.I₀) (n : ℕ) : (𝒰.trans (le_refl i)).app n = 𝟙 _ := by
  rw [trans_rfl, id_app]

/-- The transition morphisms are compatible with composition at every level. -/
theorem trans_trans_app {i j k : 𝒰.I₀} (h : i ≤ j) (h' : j ≤ k) (n : ℕ) :
    (𝒰.trans (h.trans h')).app n = (𝒰.trans h).app n ≫ (𝒰.trans h').app n := by
  rw [trans_trans, comp_app]

/-- The transition morphisms are morphisms over `𝔛` at every level. -/
@[reassoc (attr := simp)]
theorem trans_f_app {i j : 𝒰.I₀} (h : i ≤ j) (n : ℕ) :
    (𝒰.trans h).app n ≫ (𝒰.f j).app n = (𝒰.f i).app n := by
  rw [← comp_app, trans_f]

/-- The open cover of the `n`-th level of `𝔛` by the `n`-th levels of the members of a locally
directed open cover. -/
-- `@[expose]` lets the indices, members and transition maps of the level cover unfold to those
-- of `𝒰`, as the order, the transition maps and the colimit cocone below require.
@[expose, simps I₀ X f]
noncomputable def levelCover (n : ℕ) : (𝔛.X n).OpenCover where
  I₀ := 𝒰.I₀
  X i := (𝒰.X i).X n
  f i := (𝒰.f i).app n
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨𝒰.exists_mem_range n, fun i ↦ inferInstance⟩

/-- The indices of the level cover are ordered as those of `𝒰`. -/
instance (n : ℕ) : Preorder (𝒰.levelCover n).I₀ := 𝒰.preorder

/-- The level cover is locally directed, with the levels of the transition morphisms as
transition maps. -/
noncomputable instance (n : ℕ) : (𝒰.levelCover n).LocallyDirected where
  trans h := (𝒰.trans h.le).app n
  trans_id i := 𝒰.trans_rfl_app i n
  trans_comp h h' := 𝒰.trans_trans_app h.le h'.le n
  w h := 𝒰.trans_f_app h.le n
  directed x := by
    obtain ⟨k, hki, hkj, y, hy⟩ := 𝒰.directed n x
    exact ⟨k, homOfLE hki, homOfLE hkj, y, hy⟩
  property_trans h := 𝒰.isOpenImmersion_trans_app h.le n

/-- The transition maps of the level cover are the levels of the transition morphisms. -/
@[simp]
theorem levelCover_trans (n : ℕ) {i j : (𝒰.levelCover n).I₀} (h : i ⟶ j) :
    (𝒰.levelCover n).trans h = (𝒰.trans h.le).app n :=
  (rfl)

/-- At every level, the images of the members of a locally directed open cover cover the level of
`𝔛`. -/
theorem isOpenCover_opensRange_f_app (n : ℕ) :
    TopologicalSpace.IsOpenCover fun i ↦ ((𝒰.f i).app n).opensRange :=
  Scheme.OpenCover.isOpenCover_opensRange (𝒰.levelCover n)

/-- The diagram of the `n`-th levels of the members of a locally directed open cover. -/
-- This is definitionally `(𝒰.levelCover n).functorOfLocallyDirected`, but stated on `𝒰.I₀` with
-- objects `(𝒰.X i).X n`: Mathlib's diagram has objects `(𝒰.levelCover n).X i`, which instance
-- search and `simp` do not reduce, so the gluing of modules over it does not elaborate.
@[simps]
noncomputable abbrev levelFunctor (n : ℕ) : 𝒰.I₀ ⥤ Scheme.{u} where
  obj i := (𝒰.X i).X n
  map h := (𝒰.trans h.le).app n
  map_id i := 𝒰.trans_rfl_app i n
  map_comp h h' := 𝒰.trans_trans_app h.le h'.le n

/-- The maps of the level diagram are open immersions. -/
instance (n : ℕ) {i j : 𝒰.I₀} (h : i ⟶ j) : IsOpenImmersion ((𝒰.levelFunctor n).map h) :=
  𝒰.isOpenImmersion_trans_app h.le n

/-- The level diagram is locally directed, being the diagram of the level cover. -/
instance (n : ℕ) : (𝒰.levelFunctor n ⋙ Scheme.forget).IsLocallyDirected :=
  inferInstanceAs ((𝒰.levelCover n).functorOfLocallyDirected ⋙ Scheme.forget).IsLocallyDirected

/-- The `n`-th level of `𝔛` is the colimit of the `n`-th levels of the members of a locally
directed open cover: `levelFunctor n` is Mathlib's `functorOfLocallyDirected` of the level cover,
whose cocone `coconeOfLocallyDirected` is colimiting. -/
noncomputable def levelIso (n : ℕ) : colimit (𝒰.levelFunctor n) ≅ 𝔛.X n :=
  (colimit.isColimit (𝒰.levelFunctor n)).coconePointUniqueUpToIso
    (𝒰.levelCover n).isColimitCoconeOfLocallyDirected

/-- The identification of the colimit with the `n`-th level of `𝔛` restricts on the `n`-th level
of `X i` to `(f i).app n`. -/
@[reassoc (attr := simp)]
theorem ι_levelIso_hom (n : ℕ) (i : 𝒰.I₀) :
    colimit.ι (𝒰.levelFunctor n) i ≫ (𝒰.levelIso n).hom = (𝒰.f i).app n :=
  (colimit.isColimit (𝒰.levelFunctor n)).comp_coconePointUniqueUpToIso_hom
    (𝒰.levelCover n).isColimitCoconeOfLocallyDirected i

/-- The preimage in the colimit of an open contained in the image of the `n`-th level of `X i` is
contained in the image of the `n`-th level of `X i`. -/
theorem preimage_levelIso_hom_le (n : ℕ) (i : 𝒰.I₀) {W : (𝔛.X n).Opens}
    (hW : W ≤ ((𝒰.f i).app n).opensRange) :
    (𝒰.levelIso n).hom ⁻¹ᵁ W ≤
      (colimit.ι (𝒰.levelFunctor n) i).opensRange := by
  intro x hx
  obtain ⟨y, hy⟩ := hW hx
  refine ⟨y, (𝒰.levelIso n).hom.isOpenEmbedding.injective ?_⟩
  exact (Scheme.Hom.comp_apply _ _ y).symm.trans
    ((congrArg (fun g : (𝒰.X i).X n ⟶ 𝔛.X n ↦ g y) (𝒰.ι_levelIso_hom n i)).trans hy)

end DirectedOpenCover

end TauCeti.AlgebraicGeometry.AdicThickeningSystem
