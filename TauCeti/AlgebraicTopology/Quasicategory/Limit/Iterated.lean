/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.JoinMap
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Cocones under cones and cones over cocones

Let `p : K ⟶ C` be a diagram in a simplicial set. A map `F : A ⟶ C_{/p}` is a family of cones over
`p`, that is, a map `A ⋆ K ⟶ C` extending `p`, and it is itself a diagram in `C`; its cocones form
the simplicial set `SSet.slice.under F`. Dually a family `G : B ⟶ C_{p/}` of cocones is a diagram
`K ⋆ B ⟶ C` with cones `SSet.coslice.over G`. Since the join is associative, maps `B ⟶ under F`
over `G` and maps `A ⟶ over G` over `F` are the same thing, namely maps `A ⋆ K ⋆ B ⟶ C`
(`SSet.slice.under.exchange`).

For example, let `K = ∂Δ[1]` be two points. A cocone under a cone `x ⟶ o`, `x ⟶ o'` over two
vertices `o` and `o'` is a square with corners `x`, `o`, `o'` and `z`, which is also a cone over
the cocone `o ⟶ z`, `o' ⟶ z`.

In a quasicategory, restricting the family of cones along a right anodyne extension, for example
to the last vertex of a simplex, does not change the cocones: the restriction is a trivial
fibration (`SSet.slice.under.rlp_map`, `SSet.slice.under.rlp_δ_zero`). The dual statements hold
for left anodyne extensions and the first vertex (`SSet.coslice.over.rlp_map`,
`SSet.coslice.over.rlp_δ_one`).

## Main definitions

* `SSet.slice.under F`, `SSet.coslice.over G`: cocones under a family of cones and cones over a
  family of cocones, with restriction maps `under.map` and `over.map` and projections `under.π` to
  `C_{p/}` and `over.π` to `C_{/p}`.
* `SSet.slice.under.exchange`: the exchange bijection.
* `SSet.slice.under.toOver`: its effect on vertices.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and §2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

variable {K C A A' A'' B B' B'' : SSet.{u}} {p : K ⟶ C}

namespace slice

/-- For a family `f : A ⟶ C_{/p}` of cones over `p : K ⟶ C`, corresponding to a map `A ⋆ K ⟶ C`,
the simplicial set of cocones under that map. Its vertices are maps `(A ⋆ K) ⋆ Δ[0] ⟶ C`. -/
noncomputable abbrev under (f : A ⟶ slice p) : SSet.{u} :=
  coslice (slice.homEquiv f).val

/-- Restriction of cocones under a family of cones along a map `θ : A' ⟶ A` of the parameters. -/
noncomputable def under.map (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under f ⟶ under f' :=
  coslice.map (join.map θ (𝟙 K)) (𝟙 C) (by rw [← h, slice.homEquiv_comp_coe, Category.comp_id])

/-- The cocone under `p` underlying a cocone under a family of cones over `p`. -/
noncomputable def under.π (f : A ⟶ slice p) : under f ⟶ coslice p :=
  coslice.map (join.inr A K) (𝟙 C) (by rw [Category.comp_id, (slice.homEquiv f).property])

/-- Restriction along `θ` depends only on `θ`, not on the proof identifying the restricted family.
-/
lemma under.map_congr {θ θ' : A' ⟶ A} (w : θ = θ') {f : A ⟶ slice p} {f' : A' ⟶ slice p}
    (h : θ ≫ f = f') : under.map θ h = under.map θ' (w ▸ h) := by
  subst w
  rfl

/-- Restriction along the identity is the identity. -/
@[simp]
lemma under.map_id (f : A ⟶ slice p) (h : 𝟙 A ≫ f = f) : under.map (𝟙 A) h = 𝟙 (under f) := by
  simp [under.map]

/-- Restrictions of cocones compose. -/
@[reassoc]
lemma under.map_comp (θ : A' ⟶ A) (θ' : A'' ⟶ A') {f : A ⟶ slice p} {f' : A' ⟶ slice p}
    {f'' : A'' ⟶ slice p} (h : θ ≫ f = f') (h' : θ' ≫ f' = f'') :
    under.map θ h ≫ under.map θ' h' = under.map (θ' ≫ θ) (by rw [Category.assoc, h, h']) := by
  simp only [under.map, coslice.map_comp, ← join.map_comp, Category.comp_id]

/-- Restriction of the family of cones does not change the underlying cocone under `p`. -/
@[reassoc (attr := simp)]
lemma under.map_π (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under.map θ h ≫ under.π f' = under.π f := by
  simp only [under.map, under.π, coslice.map_comp, join.inr_map, Category.comp_id, Category.id_comp]

/-- Elementwise form of `SSet.slice.under.map_π`. -/
lemma under.π_app_map_app (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') {n}
    (s : (under f).obj n) : (under.π f').app _ ((under.map θ h).app _ s) = (under.π f).app _ s := by
  rw [← NatTrans.comp_app_apply, under.map_π]

/-- In a quasicategory, restriction along a right anodyne extension of the parameters is a trivial
fibration. -/
lemma under.rlp_map [Quasicategory C] (θ : A' ⟶ A) (hθ : rightAnodyneExtensions θ)
    {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    (monomorphisms SSet.{u}).rlp (under.map θ h) := by
  -- The map is the relative coslice map of `C ⟶ Δ[0]`, followed by an isomorphism.
  let i := join.map θ (𝟙 K)
  let F := (slice.homEquiv f).val
  have : IsIso (coslice.map i (𝟙 _) (by simp) :
      coslice (F ≫ terminal.from C) ⟶ coslice (i ≫ F ≫ terminal.from C)) :=
    isIso_of_isTerminal (coslice.isTerminal _ terminalIsTerminal)
      (coslice.isTerminal _ terminalIsTerminal) _
  have key (q) (w : i ≫ F ≫ 𝟙 C = q) :
      (monomorphisms SSet.{u}).rlp (coslice.map i (𝟙 C) w) := by
    obtain rfl : i ≫ F = q := by simpa using w
    rw [← coslice.restrictionMap_fst i (terminal.from C) F]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (coslice.rlp_restrictionMap i
        (join.rightAnodyneExtensions_map_id_of_rightAnodyneExtensions hθ K) _ F)
      (rlp_of_isIso _ _)
  exact key _ _

/-- Restriction of cocones under an `(n + 1)`-simplex of cones to its `i`-th face. -/
noncomputable abbrev under.δ {n : ℕ} (i : Fin (n + 2)) (f : (slice p) _⦋n + 1⦌)
    {f' : (slice p) _⦋n⦌}
    (h : (slice p).δ i f = f') : under (yonedaEquiv.symm f) ⟶ under (yonedaEquiv.symm f') :=
  under.map (stdSimplex.δ i) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h])

/-- Two iterated faces of a cocone agree when the corresponding faces of the simplex do. -/
lemma under.δ_app_δ_app {n : ℕ} {i i' : Fin (n + 3)} {j j' : Fin (n + 2)}
    {F : (slice p) _⦋n + 2⦌} {f f' : (slice p) _⦋n + 1⦌} {x : (slice p) _⦋n⦌}
    (h : (slice p).δ i F = f) (h' : (slice p).δ i' F = f') (hx : (slice p).δ j f = x)
    (hx' : (slice p).δ j' f' = x)
    (w : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ j' ≫ SimplexCategory.δ i')
    {m} (M : (under (yonedaEquiv.symm F)).obj m) :
    (under.δ j f hx).app _ ((under.δ i F h).app _ M) =
      (under.δ j' f' hx').app _ ((under.δ i' F h').app _ M) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, under.map_comp, under.map_comp]
  have : (stdSimplex.δ j ≫ stdSimplex.δ i : Δ[n] ⟶ Δ[n + 2]) =
      stdSimplex.δ j' ≫ stdSimplex.δ i' :=
    (stdSimplex.map_comp _ _).symm.trans ((congrArg _ w).trans (stdSimplex.map_comp _ _))
  rw [under.map_congr this]

/-- In a quasicategory, restriction of cocones under an edge of cones to its target is a trivial
fibration. -/
lemma under.rlp_δ_zero [Quasicategory C] (f : (slice p) _⦋1⦌) {f' : (slice p) _⦋0⦌}
    (h : (slice p).δ 0 f = f') : (monomorphisms SSet.{u}).rlp (under.δ 0 f h) := by
  refine under.rlp_map _ ?_ _
  have e : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ (Fin.last _)) = stdSimplex.δ 0 :=
    congrArg _ SimplexCategory.δ_zero_eq_const.symm
  exact e ▸ rightAnodyneExtensions_last.{u} 0

end slice

namespace coslice

/-- For a family `g : B ⟶ C_{p/}` of cocones under `p : K ⟶ C`, corresponding to a map
`K ⋆ B ⟶ C`, the simplicial set of cones over that map. Its vertices are maps
`Δ[0] ⋆ (K ⋆ B) ⟶ C`. -/
noncomputable abbrev over (g : B ⟶ coslice p) : SSet.{u} :=
  slice (coslice.homEquiv g).val

/-- Restriction of cones over a family of cocones along a map `κ : B' ⟶ B` of the parameters. -/
noncomputable def over.map (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over g ⟶ over g' :=
  slice.map (join.map (𝟙 K) κ) (𝟙 C) (by rw [← h, coslice.homEquiv_comp_coe, Category.comp_id])

/-- The cone over `p` underlying a cone over a family of cocones under `p`. -/
noncomputable def over.π (g : B ⟶ coslice p) : over g ⟶ slice p :=
  slice.map (join.inl K B) (𝟙 C) (by rw [Category.comp_id, (coslice.homEquiv g).property])

/-- Restriction along `κ` depends only on `κ`, not on the proof identifying the restricted family.
-/
lemma over.map_congr {κ κ' : B' ⟶ B} (w : κ = κ') {g : B ⟶ coslice p} {g' : B' ⟶ coslice p}
    (h : κ ≫ g = g') : over.map κ h = over.map κ' (w ▸ h) := by
  subst w
  rfl

/-- Restriction along the identity is the identity. -/
@[simp]
lemma over.map_id (g : B ⟶ coslice p) (h : 𝟙 B ≫ g = g) : over.map (𝟙 B) h = 𝟙 (over g) := by
  simp [over.map]

/-- Restrictions of cones compose. -/
@[reassoc]
lemma over.map_comp (κ : B' ⟶ B) (κ' : B'' ⟶ B') {g : B ⟶ coslice p} {g' : B' ⟶ coslice p}
    {g'' : B'' ⟶ coslice p} (h : κ ≫ g = g') (h' : κ' ≫ g' = g'') :
    over.map κ h ≫ over.map κ' h' = over.map (κ' ≫ κ) (by rw [Category.assoc, h, h']) := by
  simp only [over.map, slice.map_comp, ← join.map_comp, Category.comp_id]

/-- Restriction of the family of cocones does not change the underlying cone over `p`. -/
@[reassoc (attr := simp)]
lemma over.map_π (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over.map κ h ≫ over.π g' = over.π g := by
  simp only [over.map, over.π, slice.map_comp, join.inl_map, Category.comp_id, Category.id_comp]

/-- Elementwise form of `SSet.coslice.over.map_π`. -/
lemma over.π_app_map_app (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') {n}
    (s : (over g).obj n) : (over.π g').app _ ((over.map κ h).app _ s) = (over.π g).app _ s := by
  rw [← NatTrans.comp_app_apply, over.map_π]

/-- In a quasicategory, restriction along a left anodyne extension of the parameters is a trivial
fibration. -/
lemma over.rlp_map [Quasicategory C] (κ : B' ⟶ B) (hκ : leftAnodyneExtensions κ)
    {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    (monomorphisms SSet.{u}).rlp (over.map κ h) := by
  -- The map is the relative slice map of `C ⟶ Δ[0]`, followed by an isomorphism.
  let i := join.map (𝟙 K) κ
  let F := (coslice.homEquiv g).val
  have : IsIso (slice.map i (𝟙 _) (by simp) :
      slice (F ≫ terminal.from C) ⟶ slice (i ≫ F ≫ terminal.from C)) :=
    isIso_of_isTerminal (slice.isTerminal _ terminalIsTerminal)
      (slice.isTerminal _ terminalIsTerminal) _
  have key (q) (w : i ≫ F ≫ 𝟙 C = q) :
      (monomorphisms SSet.{u}).rlp (slice.map i (𝟙 C) w) := by
    obtain rfl : i ≫ F = q := by simpa using w
    rw [← slice.restrictionMap_fst i (terminal.from C) F]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (slice.rlp_restrictionMap i
        (join.leftAnodyneExtensions_map_id_of_leftAnodyneExtensions hκ K) _ F)
      (rlp_of_isIso _ _)
  exact key _ _

/-- Restriction of cones over an `(n + 1)`-simplex of cocones to its `i`-th face. -/
noncomputable abbrev over.δ {n : ℕ} (i : Fin (n + 2)) (g : (coslice p) _⦋n + 1⦌)
    {g' : (coslice p) _⦋n⦌} (h : (coslice p).δ i g = g') :
    over (yonedaEquiv.symm g) ⟶ over (yonedaEquiv.symm g') :=
  over.map (stdSimplex.δ i) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h])

/-- Two iterated faces of a cone agree when the corresponding faces of the simplex do. -/
lemma over.δ_app_δ_app {n : ℕ} {i i' : Fin (n + 3)} {j j' : Fin (n + 2)}
    {F : (coslice p) _⦋n + 2⦌} {g g' : (coslice p) _⦋n + 1⦌} {x : (coslice p) _⦋n⦌}
    (h : (coslice p).δ i F = g) (h' : (coslice p).δ i' F = g') (hx : (coslice p).δ j g = x)
    (hx' : (coslice p).δ j' g' = x)
    (w : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ j' ≫ SimplexCategory.δ i')
    {m} (M : (over (yonedaEquiv.symm F)).obj m) :
    (over.δ j g hx).app _ ((over.δ i F h).app _ M) =
      (over.δ j' g' hx').app _ ((over.δ i' F h').app _ M) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, over.map_comp, over.map_comp]
  have : (stdSimplex.δ j ≫ stdSimplex.δ i : Δ[n] ⟶ Δ[n + 2]) =
      stdSimplex.δ j' ≫ stdSimplex.δ i' :=
    (stdSimplex.map_comp _ _).symm.trans ((congrArg _ w).trans (stdSimplex.map_comp _ _))
  rw [over.map_congr this]

/-- In a quasicategory, restriction of cones over an edge of cocones to its source is a trivial
fibration. -/
lemma over.rlp_δ_one [Quasicategory C] (g : (coslice p) _⦋1⦌) {g' : (coslice p) _⦋0⦌}
    (h : (coslice p).δ 1 g = g') : (monomorphisms SSet.{u}).rlp (over.δ 1 g h) := by
  refine over.rlp_map _ ?_ _
  have e : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0) = stdSimplex.δ 1 :=
    congrArg _ SimplexCategory.δ_one_eq_const.symm
  exact e ▸ leftAnodyneExtensions_zero.{u} 0

/-- The family of cones over `p` underlying `v : A ⟶ over G` is the restriction of the map
`A ⋆ (K ⋆ B) ⟶ C` to `A ⋆ K`. -/
lemma over.homEquiv_comp_π_coe {G : B ⟶ coslice p} (v : A ⟶ over G) :
    (slice.homEquiv (v ≫ over.π G)).val =
      join.map (𝟙 A) (join.inl K B) ≫ (slice.homEquiv v).val := by
  rw [over.π, slice.homEquiv_comp_map_coe, Category.comp_id]

end coslice

namespace slice

open coslice

/-- The family of cocones under `p` underlying `u : B ⟶ under F` is the restriction of the map
`(A ⋆ K) ⋆ B ⟶ C` to `K ⋆ B`. -/
lemma under.homEquiv_comp_π_coe {F : A ⟶ slice p} (u : B ⟶ under F) :
    (coslice.homEquiv (u ≫ under.π F)).val =
      join.map (join.inr A K) (𝟙 B) ≫ (coslice.homEquiv u).val := by
  rw [under.π, coslice.homEquiv_comp_map_coe, Category.comp_id]

/-- **Cocones under cones are cones over cocones.** For `F : A ⟶ C_{/p}` and `G : B ⟶ C_{p/}`,
maps `B ⟶ under F` over `G` and maps `A ⟶ over G` over `F` are both maps `A ⋆ K ⋆ B ⟶ C`
restricting to `F` and `G`, through the associator of the join. -/
noncomputable def under.exchange {F : A ⟶ slice p} {G : B ⟶ coslice p} :
    {u : B ⟶ under F // u ≫ under.π F = G} ≃ {v : A ⟶ over G // v ≫ over.π G = F} where
  toFun u := ⟨slice.homEquiv.symm ⟨(join.associator A K B).inv ≫ (coslice.homEquiv u.val).val, by
      rw [join.inr_associator_inv_assoc, ← under.homEquiv_comp_π_coe, u.property]⟩,
    slice.hom_ext (by
      refine Eq.trans ?_ (coslice.homEquiv u.val).property
      rw [over.homEquiv_comp_π_coe, Equiv.apply_symm_apply,
        ← join.inl_associator_hom_assoc, Iso.hom_inv_id_assoc])⟩
  invFun v := ⟨coslice.homEquiv.symm ⟨(join.associator A K B).hom ≫ (slice.homEquiv v.val).val, by
      rw [join.inl_associator_hom_assoc, ← over.homEquiv_comp_π_coe, v.property]⟩,
    coslice.hom_ext (by
      refine Eq.trans ?_ (slice.homEquiv v.val).property
      rw [under.homEquiv_comp_π_coe, Equiv.apply_symm_apply,
        ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc])⟩
  left_inv u := Subtype.ext (coslice.hom_ext (by simp))
  right_inv v := Subtype.ext (slice.hom_ext (by simp))

/-- Under the universal properties, `SSet.slice.under.exchange` is the associator of the join. -/
lemma under.homEquiv_exchange_coe {F : A ⟶ slice p} {G : B ⟶ coslice p}
    (u : {u : B ⟶ under F // u ≫ under.π F = G}) :
    (slice.homEquiv (under.exchange u).val).val =
      (join.associator A K B).inv ≫ (coslice.homEquiv u.val).val :=
  congrArg Subtype.val (slice.homEquiv.apply_symm_apply _)

/-- The exchange of cocones and cones is natural in both families of parameters. -/
lemma under.exchange_comp {F : A ⟶ slice p} {G : B ⟶ coslice p}
    {F' : A' ⟶ slice p}
    {G' : B' ⟶ coslice p} (θ : A' ⟶ A) (κ : B' ⟶ B) (hF : θ ≫ F = F') (hG : κ ≫ G = G')
    (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B' ⟶ under F' // u ≫ under.π F' = G'}) (h : u'.val = κ ≫ u.val ≫ under.map θ hF) :
    (under.exchange u').val = θ ≫ (under.exchange u).val ≫ over.map κ hG := by
  refine slice.hom_ext ?_
  rw [under.homEquiv_exchange_coe, h, ← Category.assoc θ, over.map, slice.homEquiv_comp_map_coe,
    slice.homEquiv_comp_coe, under.homEquiv_exchange_coe, under.map, ← Category.assoc κ,
    coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe]
  simp only [Category.comp_id, ← join.map_associator_inv_assoc, ← join.map_comp_assoc,
    Category.id_comp]

/-- Naturality of the exchange in the family of cocones. -/
lemma under.exchange_eq_comp_map_iff {F : A ⟶ slice p} {G : B ⟶ coslice p} {G' : B' ⟶ coslice p}
    (κ : B' ⟶ B) (hG : κ ≫ G = G') (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B' ⟶ under F // u ≫ under.π F = G'}) :
    (under.exchange u').val = (under.exchange u).val ≫ over.map κ hG ↔ u'.val = κ ≫ u.val := by
  have h := under.exchange_comp (𝟙 A) κ (Category.id_comp F) hG u ⟨κ ≫ u.val, by
    rw [Category.assoc, u.property, hG]⟩ (by rw [under.map_id, Category.comp_id])
  rw [Category.id_comp] at h
  rw [← h, ← Subtype.ext_iff, under.exchange.apply_eq_iff_eq, Subtype.ext_iff]

/-- Naturality of the exchange in the family of cones. -/
lemma under.exchange_eq_comp_iff {F : A ⟶ slice p} {F' : A' ⟶ slice p} {G : B ⟶ coslice p}
    (θ : A' ⟶ A) (hF : θ ≫ F = F') (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B ⟶ under F' // u ≫ under.π F' = G}) :
    (under.exchange u').val = θ ≫ (under.exchange u).val ↔ u'.val = u.val ≫ under.map θ hF := by
  have h := under.exchange_comp θ (𝟙 B) hF (Category.id_comp G) u ⟨u.val ≫ under.map θ hF, by
    rw [Category.assoc, under.map_π, u.property]⟩ (by rw [Category.id_comp])
  rw [over.map_id, Category.comp_id] at h
  rw [← h, ← Subtype.ext_iff, under.exchange.apply_eq_iff_eq, Subtype.ext_iff]

/-- A cocone `e` under a cone `x`, read as a cone over the cocone under `p` underlying `e`. -/
noncomputable def under.toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    (over (yonedaEquiv.symm ((under.π _).app _ e))) _⦋0⦌ :=
  yonedaEquiv (under.exchange ⟨yonedaEquiv.symm e, (yonedaEquiv_symm_comp _ _)⟩).val

/-- The map `Δ[0] ⟶ over _` given by `SSet.slice.under.toOver` is the exchange of the one given by
`e`. -/
lemma under.yonedaEquiv_symm_toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    yonedaEquiv.symm (under.toOver e) =
      (under.exchange ⟨yonedaEquiv.symm e, yonedaEquiv_symm_comp _ _⟩).val :=
  yonedaEquiv.symm_apply_apply _

/-- The cone over `p` underlying `SSet.slice.under.toOver e` is the cone `x` that `e` lies under.
-/
@[simp]
lemma under.π_app_toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    (over.π _).app _ (under.toOver e) = x := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, under.yonedaEquiv_symm_toOver, (under.exchange _).property]

end slice

end SSet
