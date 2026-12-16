/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.PFilter.Map

/-!
# Filters on a product of preorders

Let `P` and `Q` be preorders of forcing conditions, smaller conditions being stronger, and give
`P × Q` the componentwise order: this is product forcing. This file relates the filters of `P × Q`
to pairs of filters of `P` and `Q`, and describes which tests a product of filters meets.

* **Product filters.** For filters `G` of `P` and `H` of `Q`, the pairs with first coordinate in
  `G` and second coordinate in `H` form a filter `G.prod H` of `P × Q`.
* **Coordinate projections.** The projection of a filter `G` of `P × Q` to `P` is its forward
  transport `G.map OrderHom.fst` along the first projection, and similarly for `Q`. Because a
  filter is upward closed, these projections are the images of `G` themselves
  (`Order.PFilter.mem_map_fst`). Every filter of `P × Q` is the product of its two projections,
  since two members `(p, q')` and `(p', q)` have a common strengthening, which lies below `(p, q)`.
  So filters of `P × Q` correspond to pairs of filters (`Order.PFilter.prodOrderIso`).
* **Genericity of a product.** The product `G.prod H` meets a set `D ⊆ P × Q` exactly when `H`
  meets the *section* `{q | ∃ p ∈ G, (p, q) ∈ D}` of `D` over `G`
  (`Order.PFilter.isGeneric_prod_iff_right`), and symmetrically. If `D` is dense and `G` meets, for
  every `q`, the dense set `{p | ∃ q' ≤ q, (p, q') ∈ D}`, then this section is dense. This is the
  order-theoretic content of the product lemma of forcing: when `G` is generic over a ground model
  `M` and `D ∈ M`, these tests lie in `M` and the section lies in the extension `M[G]`, so a filter
  `H` meeting the dense subsets of `Q` lying in `M[G]` makes `G.prod H` generic over `M`.
  Since this file has no models, the family of subsets of `Q` lying in the intermediate extension
  is a parameter `ℰ`, and the hypothesis that the sections of the tests lie in `ℰ` stands for the
  fact that they lie in `M[G]` (`Order.PFilter.isGeneric_prod_of_left`).
* **Separate and mutual genericity.** When every dense set is a test, `G.prod H` is generic exactly
  when `G` and `H` both are (`Order.PFilter.isGeneric_prod_setOf_isCoinitial_iff`). For a
  restricted family of tests separate genericity is weaker: `G.prod H` never meets the
  incompatible pairs `{x | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2}` of `P × P` when some filter contains both
  `G` and `H`, for instance when `G ≤ H`, so no `G.prod G` is generic for a family containing them
  (`Order.PFilter.not_isGeneric_prod_self`). For an atomless preorder this set is dense
  (`TauCeti.Forcing.isAtomless_iff_isCoinitial_setOf_not_compatible`).

## Main declarations

* `Order.PFilter.prod`: the product of two filters, characterised by `Order.PFilter.mem_prod`.
* `Order.PFilter.mem_map_fst`, `Order.PFilter.mem_map_snd`: the coordinate projections of a
  filter of `P × Q`.
* `Order.PFilter.prod_map_fst_map_snd`, `Order.PFilter.map_fst_prod`,
  `Order.PFilter.prodOrderIso`: filters of `P × Q` correspond to pairs of filters.
* `Order.PFilter.isGeneric_prod_iff_right`, `Order.PFilter.isGeneric_prod_iff_left`: the tests a
  product of filters meets.
* `Order.PFilter.isGeneric_map_fst_iff`, `Order.PFilter.isGeneric_map_snd_iff`: the tests a
  coordinate projection meets.
* `Order.PFilter.isGeneric_prod_of_left`, `Order.PFilter.isGeneric_prod_of_right`: a filter
  generic for the localized tests, paired with a filter meeting the dense sections, gives a
  generic product.
* `Order.PFilter.isGeneric_prod_setOf_isCoinitial_iff`: a product meets every dense set exactly
  when both factors do.
* `Order.PFilter.not_exists_le_and_le_of_isGeneric_prod`, `Order.PFilter.not_le_of_isGeneric_prod`,
  `Order.PFilter.not_isGeneric_prod_self`: the factors of a product meeting the incompatible pairs
  lie in no common filter, so they are incomparable.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VIII, §1 (product forcing: Lemma 1.2 on the filters of a product and the product lemma,
  Theorem 1.4).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 15 (the product
  lemma, Lemma 15.9).
-/

public section

open Set

namespace Order.PFilter

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-! ### Product filters -/

section Prod

variable {G G' : PFilter P} {H H' : PFilter Q} {x : P × Q}

/-- The **product** of a filter `G` of `P` and a filter `H` of `Q`: the filter of `P × Q` made of
the pairs whose first coordinate lies in `G` and whose second coordinate lies in `H`. -/
def prod (G : PFilter P) (H : PFilter Q) : PFilter (P × Q) :=
  IsPFilter.toPFilter (F := (G : Set P) ×ˢ (H : Set Q)) <| .of_def
    (G.nonempty.prod H.nonempty)
    (G.directed.prod H.directed)
    fun hxy hx ↦ ⟨G.mem_of_le hxy.1 hx.1, H.mem_of_le hxy.2 hx.2⟩

/-- The members of a product of filters are the pairs with each coordinate in its factor. -/
@[simp]
theorem mem_prod : x ∈ G.prod H ↔ x.1 ∈ G ∧ x.2 ∈ H :=
  (Iff.rfl)

/-- The underlying set of a product of filters is the product of their underlying sets. -/
theorem coe_prod : (G.prod H : Set (P × Q)) = (G : Set P) ×ˢ (H : Set Q) :=
  (rfl)

/-- The product of filters is monotone in each factor, and reflects inclusion. -/
@[simp]
theorem prod_le_prod_iff : G.prod H ≤ G'.prod H' ↔ G ≤ G' ∧ H ≤ H' := by
  simp only [← SetLike.coe_subset_coe, coe_prod, prod_subset_prod_iff' (G.nonempty.prod H.nonempty)]

/-- The product of two principal filters is the principal filter of the pair. -/
@[simp]
theorem prod_principal (p : P) (q : Q) : (principal p).prod (principal q) = principal (p, q) := by
  ext x
  simp [Prod.le_def]

end Prod

/-! ### Coordinate projections -/

section Projection

variable {G : PFilter (P × Q)} {p : P} {q : Q}

/-- The projection of a filter of `P × Q` to `P` consists of the first coordinates of its
members. It has priority over the general `Order.PFilter.mem_map`, whose upward closure is not
needed here. -/
@[simp high]
theorem mem_map_fst : p ∈ G.map OrderHom.fst ↔ ∃ q, (p, q) ∈ G :=
  ⟨fun h ↦ let ⟨x, hx, hxp⟩ := (mem_map _).1 h
      ⟨x.2, G.mem_of_le (x := x) (y := (p, x.2)) ⟨hxp, le_rfl⟩ hx⟩,
    fun ⟨q, h⟩ ↦ (mem_map _).2 ⟨(p, q), h, le_rfl⟩⟩

/-- The projection of a filter of `P × Q` to `Q` consists of the second coordinates of its
members. It has priority over the general `Order.PFilter.mem_map`. -/
@[simp high]
theorem mem_map_snd : q ∈ G.map OrderHom.snd ↔ ∃ p, (p, q) ∈ G :=
  ⟨fun h ↦ let ⟨x, hx, hxq⟩ := (mem_map _).1 h
      ⟨x.1, G.mem_of_le (x := x) (y := (x.1, q)) ⟨le_rfl, hxq⟩ hx⟩,
    fun ⟨p, h⟩ ↦ (mem_map _).2 ⟨(p, q), h, le_rfl⟩⟩

/-- The projection of a filter of `P × Q` to `P` is the image of the filter: no upward closure is
needed. -/
theorem coe_map_fst : (G.map OrderHom.fst : Set P) = Prod.fst '' (G : Set (P × Q)) := by
  ext p
  simp

/-- The projection of a filter of `P × Q` to `Q` is the image of the filter. -/
theorem coe_map_snd : (G.map OrderHom.snd : Set Q) = Prod.snd '' (G : Set (P × Q)) := by
  ext q
  simp

/-- **A filter of a product is the product of its projections.** -/
@[simp]
theorem prod_map_fst_map_snd (G : PFilter (P × Q)) :
    (G.map OrderHom.fst).prod (G.map OrderHom.snd) = G := by
  refine SetLike.ext' <| by
    rw [coe_prod, coe_map_fst, coe_map_snd]
    refine subset_antisymm (fun _ hx ↦ ?_) subset_fst_image_prod_snd_image
    -- a member of `G` lies below `x`
    obtain ⟨_, hz, hzx⟩ := G.directed.isCoinitialFor_fst_image_prod_snd_image hx
    exact G.mem_of_le hzx hz

/-- The projection of a product of filters to the first factor is the first filter. -/
@[simp]
theorem map_fst_prod (G : PFilter P) (H : PFilter Q) : (G.prod H).map OrderHom.fst = G :=
  SetLike.ext' <| by rw [coe_map_fst, coe_prod, fst_image_prod _ H.nonempty]

/-- The projection of a product of filters to the second factor is the second filter. -/
@[simp]
theorem map_snd_prod (G : PFilter P) (H : PFilter Q) : (G.prod H).map OrderHom.snd = H :=
  SetLike.ext' <| by rw [coe_map_snd, coe_prod, snd_image_prod G.nonempty]

variable (P Q) in
/-- **Filters of a product correspond to pairs of filters**: a pair of filters is sent to their
product, and a filter of `P × Q` to its two coordinate projections. -/
def prodOrderIso : PFilter P × PFilter Q ≃o PFilter (P × Q) where
  toFun GH := GH.1.prod GH.2
  invFun G := (G.map OrderHom.fst, G.map OrderHom.snd)
  left_inv _ := Prod.ext (map_fst_prod _ _) (map_snd_prod _ _)
  right_inv := prod_map_fst_map_snd
  map_rel_iff' := prod_le_prod_iff

/-- The correspondence sends a pair of filters to their product. -/
@[simp]
theorem prodOrderIso_apply (GH : PFilter P × PFilter Q) :
    prodOrderIso P Q GH = GH.1.prod GH.2 :=
  (rfl)

/-- The inverse correspondence sends a filter of `P × Q` to its two coordinate projections. -/
@[simp]
theorem prodOrderIso_symm_apply (G : PFilter (P × Q)) :
    (prodOrderIso P Q).symm G = (G.map OrderHom.fst, G.map OrderHom.snd) :=
  (rfl)

end Projection

/-! ### Genericity of products and projections -/

section Generic

variable {G : PFilter P} {H : PFilter Q} {𝒟 : Set (Set (P × Q))}

/-- **The tests a product meets, through the second factor.** The product `G.prod H` meets every
test of `𝒟` exactly when `H` meets the section `{q | ∃ p ∈ G, (p, q) ∈ D}` of every test
`D ∈ 𝒟` over `G`. -/
theorem isGeneric_prod_iff_right :
    (G.prod H).IsGeneric 𝒟 ↔ H.IsGeneric ((fun D ↦ {q | ∃ p ∈ G, (p, q) ∈ D}) '' 𝒟) := by
  simp only [isGeneric_iff, forall_mem_image, ← SetLike.mem_coe, coe_prod, exists_prod_set]
  exact forall₂_congr fun _ _ ↦ ⟨fun ⟨p, hp, q, hq, h⟩ ↦ ⟨q, hq, p, hp, h⟩,
    fun ⟨q, hq, p, hp, h⟩ ↦ ⟨p, hp, q, hq, h⟩⟩

/-- **The tests a product meets, through the first factor.** The product `G.prod H` meets every
test of `𝒟` exactly when `G` meets the section `{p | ∃ q ∈ H, (p, q) ∈ D}` of every test
`D ∈ 𝒟` over `H`. -/
theorem isGeneric_prod_iff_left :
    (G.prod H).IsGeneric 𝒟 ↔ G.IsGeneric ((fun D ↦ {p | ∃ q ∈ H, (p, q) ∈ D}) '' 𝒟) := by
  simp only [isGeneric_iff, forall_mem_image, ← SetLike.mem_coe, coe_prod, exists_prod_set]
  rfl

/-- The projection of a filter of `P × Q` to `P` meets every test of a family `𝒟` exactly when the
filter meets the preimage of every test under the first projection. -/
theorem isGeneric_map_fst_iff {G : PFilter (P × Q)} {𝒟 : Set (Set P)} :
    (G.map OrderHom.fst).IsGeneric 𝒟 ↔ G.IsGeneric ((Prod.fst ⁻¹' ·) '' 𝒟) := by
  simp only [isGeneric_iff, forall_mem_image, ← SetLike.mem_coe, coe_map_fst, exists_mem_image]
  rfl

/-- The projection of a filter of `P × Q` to `Q` meets every test of a family `𝒟` exactly when the
filter meets the preimage of every test under the second projection. -/
theorem isGeneric_map_snd_iff {G : PFilter (P × Q)} {𝒟 : Set (Set Q)} :
    (G.map OrderHom.snd).IsGeneric 𝒟 ↔ G.IsGeneric ((Prod.snd ⁻¹' ·) '' 𝒟) := by
  simp only [isGeneric_iff, forall_mem_image, ← SetLike.mem_coe, coe_map_snd, exists_mem_image]
  rfl

/-- **The product lemma, from the first factor.** Let `𝒟` be a family of subsets of `P × Q`, and
suppose that `G` meets, for each `D ∈ 𝒟` and each `q`, the set `{p | ∃ q' ≤ q, (p, q') ∈ D}` (dense
when `D` is dense, by `IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_left`). If the section
`{q | ∃ p ∈ G, (p, q) ∈ D}` of each `D ∈ 𝒟` over `G` belongs to a family `ℰ`, and `H` meets every
dense member of `ℰ`, then `G.prod H` meets every test of `𝒟`. The first hypothesis makes these
sections dense, so `H` meets them.

In the forcing application, `G` is generic over a ground model `M` containing the tests, `ℰ` is the
family of subsets of `Q` lying in the extension `M[G]`, which contains the sections, and `H` is
generic over `M[G]`. -/
theorem isGeneric_prod_of_left {ℰ : Set (Set Q)}
    (hG : G.IsGeneric (⋃ D ∈ 𝒟, range fun q ↦ {p | ∃ q' ≤ q, (p, q') ∈ D}))
    (hℰ : ∀ D ∈ 𝒟, {q | ∃ p ∈ G, (p, q) ∈ D} ∈ ℰ) (hH : H.IsGeneric {E ∈ ℰ | IsCoinitial E}) :
    (G.prod H).IsGeneric 𝒟 := by
  refine isGeneric_prod_iff_right.2 <| hH.subset <| image_subset_iff.2 fun D hD𝒟 ↦
    ⟨hℰ D hD𝒟, fun q ↦ ?_⟩
  -- the section is dense: `G` meets the test of `D` localized below `q`
  obtain ⟨p, hp, q', hq', h⟩ :=
    (isGeneric_iff.1 hG) _ (mem_biUnion hD𝒟 (mem_range_self q))
  exact ⟨q', ⟨p, hp, h⟩, hq'⟩

/-- **The product lemma, from the second factor.** Let `𝒟` be a family of subsets of `P × Q`, and
suppose that `H` meets, for each `D ∈ 𝒟` and each `p`, the set `{q | ∃ p' ≤ p, (p', q) ∈ D}` (dense
when `D` is dense, by `IsCoinitial.isCoinitial_setOf_exists_le_mk_mem_right`). If the section
`{p | ∃ q ∈ H, (p, q) ∈ D}` of each `D ∈ 𝒟` over `H` belongs to a family `ℰ`, and `G` meets every
dense member of `ℰ`, then `G.prod H` meets every test of `𝒟`. -/
theorem isGeneric_prod_of_right {ℰ : Set (Set P)}
    (hH : H.IsGeneric (⋃ D ∈ 𝒟, range fun p ↦ {q | ∃ p' ≤ p, (p', q) ∈ D}))
    (hℰ : ∀ D ∈ 𝒟, {p | ∃ q ∈ H, (p, q) ∈ D} ∈ ℰ) (hG : G.IsGeneric {E ∈ ℰ | IsCoinitial E}) :
    (G.prod H).IsGeneric 𝒟 := by
  refine isGeneric_prod_iff_left.2 <| hG.subset <| image_subset_iff.2 fun D hD𝒟 ↦
    ⟨hℰ D hD𝒟, fun p ↦ ?_⟩
  -- the section is dense: `H` meets the test of `D` localized below `p`
  obtain ⟨q, hq, p', hp', h⟩ :=
    (isGeneric_iff.1 hH) _ (mem_biUnion hD𝒟 (mem_range_self p))
  exact ⟨p', ⟨q, hq, h⟩, hp'⟩

/-- **Separate and mutual genericity for all dense sets.** A product of filters meets every dense
subset of `P × Q` exactly when each factor meets every dense subset of its preorder. For a
restricted family of tests, such as the dense sets lying in a ground model, the second factor has
to meet the sections of the tests (`Order.PFilter.isGeneric_prod_iff_right`), and no filter is
mutually generic with itself once the incompatible pairs are a test
(`Order.PFilter.not_isGeneric_prod_self`). -/
theorem isGeneric_prod_setOf_isCoinitial_iff :
    (G.prod H).IsGeneric {D | IsCoinitial D} ↔
      G.IsGeneric {D | IsCoinitial D} ∧ H.IsGeneric {D | IsCoinitial D} := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hG, hH⟩ ↦ isGeneric_prod_of_left (ℰ := univ)
    (hG.subset <| iUnion₂_subset fun D hD ↦ range_subset_iff.2
      hD.isCoinitial_setOf_exists_le_mk_mem_left)
    (fun _ _ ↦ mem_univ _) (hH.subset fun _ hE ↦ hE.2)⟩
  · rw [← map_fst_prod G H]
    exact isGeneric_map_fst_iff.2 <| h.subset <| image_subset_iff.2 fun _ hD ↦ hD.preimage_fst
  · rw [← map_snd_prod G H]
    exact isGeneric_map_snd_iff.2 <| h.subset <| image_subset_iff.2 fun _ hD ↦ hD.preimage_snd

/-! ### The incompatible pairs -/

variable {G H : PFilter P} {𝒟 : Set (Set (P × P))}

/-- If a product `G.prod H` meets the incompatible pairs `{x | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2}` of
`P × P`, then no filter contains both `G` and `H`. -/
theorem not_exists_le_and_le_of_isGeneric_prod (h : (G.prod H).IsGeneric 𝒟)
    (h𝒟 : {x : P × P | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2} ∈ 𝒟) : ¬∃ K : PFilter P, G ≤ K ∧ H ≤ K :=
  fun ⟨K, hGK, hHK⟩ ↦ by
    obtain ⟨x, hx, hxc⟩ := h.exists_mem h𝒟
    obtain ⟨r, -, hr₁, hr₂⟩ := K.directed _ (hGK hx.1) _ (hHK hx.2)
    exact hxc ⟨r, hr₁, hr₂⟩

/-- If a product `G.prod H` meets the incompatible pairs `{x | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2}` of
`P × P`, then `G` is not contained in `H`. -/
theorem not_le_of_isGeneric_prod (h : (G.prod H).IsGeneric 𝒟)
    (h𝒟 : {x : P × P | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2} ∈ 𝒟) : ¬G ≤ H := fun hGH ↦
  not_exists_le_and_le_of_isGeneric_prod h h𝒟 ⟨H, hGH, le_rfl⟩

/-- If a product `G.prod H` meets the incompatible pairs `{x | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2}` of
`P × P`, then `H` is not contained in `G`. -/
theorem not_ge_of_isGeneric_prod (h : (G.prod H).IsGeneric 𝒟)
    (h𝒟 : {x : P × P | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2} ∈ 𝒟) : ¬H ≤ G := fun hHG ↦
  not_exists_le_and_le_of_isGeneric_prod h h𝒟 ⟨G, le_rfl, hHG⟩

/-- **Separately generic filters need not be mutually generic.** The square `G.prod G` of a filter
is generic for no family of tests containing the incompatible pairs of `P × P`. That set is dense
when `P` is atomless (`TauCeti.Forcing.isAtomless_iff_isCoinitial_setOf_not_compatible`), so a
filter generic over a ground model containing it is never mutually generic with itself. -/
theorem not_isGeneric_prod_self (G : PFilter P)
    (h𝒟 : {x : P × P | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2} ∈ 𝒟) : ¬(G.prod G).IsGeneric 𝒟 := fun h ↦
  not_le_of_isGeneric_prod h h𝒟 le_rfl

end Generic

end Order.PFilter
