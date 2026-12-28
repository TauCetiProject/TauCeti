/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.Data.ZMod.Two
public import TauCeti.GroupTheory.SemidirectProduct.CyclicTwo
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.GroupTheory.SemidirectProduct

/-!
# The swap wreath product and its sum-kernel, anti-diagonal and graph models

Write `C₂ = Multiplicative (ZMod 2)` and `σ = ofAdd 1` for its generator. For a group `G`, the
generator acting on `G × G` by swapping the factors (`TauCeti.swapAction`) gives the wreath product
`W(G) = (G × G) ⋊ C₂` (`TauCeti.SwapWreath`). It is isomorphic to Mathlib's regular wreath product
`G ≀ᵣ C₂` (`TauCeti.SwapWreath.mulEquivRegularWreathProduct`); the semidirect-product form keeps the
two base coordinates as a pair, which is how the subgroups below are described.

The two factor inclusions `SwapWreath.first` and `SwapWreath.second` generate the kernel of the
projection to `C₂`. Adjoining `SwapWreath.swap` to generators of the first factor alone generates
the whole group. Its conjugation action exchanges the factors, so the elements of the base
centralizing it form the diagonal.

Inside `W(G)` live the finite marked groups of Wood's table of reduced Schur multipliers:

* the **sum-kernel model** `TauCeti.sumKernelModel G`, the kernel of
  `((a, b), t) ↦ [a][b] ∈ Gᵃᵇ`. Its order is `2 |G| |[G, G]|`, it is all of `W(G)`
  exactly when `G` is perfect, and it is marked by its *outside involutions*
  (`TauCeti.sumKernelMarking G`), the involutions over `σ`, which generate it. An element
  `((a, b), σ)` of `W(G)` is an involution exactly when `b = a⁻¹`, and every such element lies in
  the sum kernel.
* the **graph model**: for an action `φ` of `C₂` on `G` with `θ = φ σ`, the map
  `(g, t) ↦ ((g, θ g), t)` is an injective homomorphism `G ⋊[φ] C₂ → W(G)`
  (`TauCeti.SwapWreath.graphEmbedding`), with image of order `2 |G|`. In `G ⋊[φ] C₂` an element
  `(g, σ)` is an involution exactly when `θ g = g⁻¹`
  (`SemidirectProduct.sq_eq_one_iff_of_right_ne_one`).
* the **anti-diagonal model** `F(G)`: for commutative `G` the sum kernel consists of the elements
  `((a, a⁻¹), t)`. It is the graph model of the inversion action (`TauCeti.inversionAction`), so
  `G ⋊ C₂ ≃* F(G)` with `σ` acting on `G` by inversion (`TauCeti.antidiagonalMulEquiv`). The
  inclusion `g ↦ ((g, g⁻¹), 1)` of the base (`TauCeti.antidiagonalInclusion`) has image the kernel
  of the projection to `C₂`, every element over `σ` conjugates the base by inversion, and the order
  of `F(G)` is `2 |G|`. The marking consists of all elements over `σ`; it generates `F(G)` and, when
  `|G|` is odd, is a single conjugacy class, since conjugating `((a, a⁻¹), σ)` by `((b, b⁻¹), 1)`
  gives `((a b², (a b²)⁻¹), σ)`.

These marked groups carry the fixed-point counts for reduced Schur covers, and the anti-diagonal
model is the group whose multiplier is compared with the exterior square of an abelian `G` of odd
order.

## References

* M. M. Wood, *Nonabelian Cohen–Lenstra moments*, Duke Math. J. 168 (2019), introduction,
  pp. 378–379, §8.2, Table 2, p. 419, and the opening of the Appendix, p. 420.
-/

public section

open SemidirectProduct

namespace TauCeti

variable (G : Type*) [Group G]

/-! ### The swap wreath product -/

/-- The action of the cyclic group of order two on `G × G` whose generator swaps the two
factors. -/
noncomputable def swapAction : Multiplicative (ZMod 2) →* MulAut (G × G) :=
  (zmodMonoidHomEquiv 2 _).symm ⟨MulEquiv.prodComm, MulEquiv.ext fun _ ↦ by simp [sq]⟩

/-- The generator of `C₂` swaps the two factors. -/
@[simp]
theorem swapAction_ofAdd_one : swapAction G (.ofAdd 1) = MulEquiv.prodComm :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

/-- The **swap wreath product** `W(G) = (G × G) ⋊ C₂`, in which the generator of the cyclic group
`C₂` of order two swaps the two factors of `G × G`. -/
abbrev SwapWreath : Type _ :=
  (G × G) ⋊[swapAction G] Multiplicative (ZMod 2)

namespace SwapWreath

/-- The swap wreath product of `G` has order `2 |G|²`. -/
theorem card : Nat.card (SwapWreath G) = 2 * Nat.card G ^ 2 := by
  rw [SemidirectProduct.card, Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative _),
    Fintype.card_multiplicative, ZMod.card, sq, mul_comm]

/-- The swap wreath product `(G × G) ⋊ C₂` is the regular wreath product `G ≀ᵣ C₂`: the pair
`(a, b)` is the function on `C₂` with value `a` at `1` and `b` at the generator. -/
noncomputable def mulEquivRegularWreathProduct : SwapWreath G ≃* G ≀ᵣ Multiplicative (ZMod 2) where
  toFun x := ⟨fun q ↦ if q = 1 then x.left.1 else x.left.2, x.right⟩
  invFun y := ⟨(y.left 1, y.left (.ofAdd 1)), y.right⟩
  left_inv x := by
    ext <;> simp
  right_inv y := by
    ext q
    · rcases q.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
        simp
    · rfl
  map_mul' x y := by
    ext q
    · rcases x.right.eq_one_or_eq_ofAdd_one with hx | hx <;>
        rcases q.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
        simp [hx]
    · rfl

variable {G} in
/-- The function on `C₂` of `((a, b), t)` takes the value `a` at `1`. -/
@[simp]
theorem mulEquivRegularWreathProduct_apply_left_one (x : SwapWreath G) :
    (mulEquivRegularWreathProduct G x).left 1 = x.left.1 := by
  simp [mulEquivRegularWreathProduct]

variable {G} in
/-- The function on `C₂` of `((a, b), t)` takes the value `b` at the generator. -/
@[simp]
theorem mulEquivRegularWreathProduct_apply_left_ofAdd_one (x : SwapWreath G) :
    (mulEquivRegularWreathProduct G x).left (.ofAdd 1) = x.left.2 := by
  simp [mulEquivRegularWreathProduct]

variable {G} in
/-- The isomorphism `W(G) ≃* G ≀ᵣ C₂` preserves the `C₂`-coordinate. -/
@[simp]
theorem mulEquivRegularWreathProduct_apply_right (x : SwapWreath G) :
    (mulEquivRegularWreathProduct G x).right = x.right :=
  (rfl)

variable {G} in
/-- The inverse of `W(G) ≃* G ≀ᵣ C₂` evaluates a function on `C₂` at `1` and at the generator. -/
@[simp]
theorem mulEquivRegularWreathProduct_symm_apply (y : G ≀ᵣ Multiplicative (ZMod 2)) :
    (mulEquivRegularWreathProduct G).symm y = ⟨(y.left 1, y.left (.ofAdd 1)), y.right⟩ :=
  (rfl)

/-- An element of `W(G)` over the generator of `C₂` is an involution exactly when its second base
coordinate is the inverse of its first. -/
theorem sq_eq_one_iff_of_right_ne_one {G : Type*} [Group G] {x : SwapWreath G}
    (hx : x.right ≠ 1) : x ^ 2 = 1 ↔ x.left.2 = x.left.1⁻¹ := by
  rw [SemidirectProduct.sq_eq_one_iff_of_right_ne_one hx, swapAction_ofAdd_one,
    MulEquiv.coe_prodComm, Prod.ext_iff]
  exact ⟨And.left, fun h ↦ ⟨h, by simp [h]⟩⟩

/-! ### The sum-kernel model -/

/-- The homomorphism `W(G) → Gᵃᵇ`, `((a, b), t) ↦ [a][b]`. It is well defined because the swap
does not change the product in the commutative group `Gᵃᵇ`. -/
noncomputable def abelianizedSum : SwapWreath G →* Group.Abelianization G :=
  SemidirectProduct.lift (MonoidHom.coprod Group.Abelianization.of Group.Abelianization.of)
    (1 : Multiplicative (ZMod 2) →* Group.Abelianization G) fun t ↦ by
      rcases t.eq_one_or_eq_ofAdd_one with rfl | rfl <;> ext x <;> simp [mul_comm]

variable {G} in
/-- The value of `SwapWreath.abelianizedSum` on `((a, b), t)` is `[a][b]`. -/
@[simp]
theorem abelianizedSum_apply (x : SwapWreath G) :
    abelianizedSum G x = Group.Abelianization.of x.left.1 * Group.Abelianization.of x.left.2 := by
  simp [abelianizedSum, SemidirectProduct.lift]

/-- Every class of `Gᵃᵇ` is the image of an element `((a, 1), 1)` of `W(G)`. -/
theorem abelianizedSum_surjective : Function.Surjective (abelianizedSum G) := by
  rintro ⟨a⟩
  exact ⟨inl (a, 1), by simp⟩

/-! ### The two factors and the swapping involution -/

/-- Inclusion of the first copy of `G` in the base. -/
noncomputable def first : G →* SwapWreath G :=
  inl.comp (MonoidHom.inl G G)

/-- Inclusion of the second copy of `G` in the base. -/
noncomputable def second : G →* SwapWreath G :=
  inl.comp (MonoidHom.inr G G)

/-- The involution which interchanges the two copies of `G`. -/
noncomputable def swap : SwapWreath G := inr (.ofAdd 1)

theorem swap_def : swap G = inr (.ofAdd 1) := (rfl)

variable {G} in
@[simp low]
theorem first_apply (a : G) : first G a = inl (a, 1) := (rfl)

variable {G} in
@[simp low]
theorem second_apply (a : G) : second G a = inl (1, a) := (rfl)

theorem first_injective : Function.Injective (first G) := by
  intro a b h
  simpa using h

theorem second_injective : Function.Injective (second G) := by
  intro a b h
  simpa using h

/-- The two factor images together give exactly the kernel of the projection to `C₂`. -/
theorem range_first_sup_range_second :
    (first G).range ⊔ (second G).range = (rightHom : SwapWreath G →* _).ker := by
  calc
    _ = ((MonoidHom.inl G G).range ⊔ (MonoidHom.inr G G).range).map inl := by
      simp only [first, second, MonoidHom.range_comp, Subgroup.map_sup]
    _ = (inl : G × G →* SwapWreath G).range := by
      rw [MonoidHom.range_inl, MonoidHom.range_inr, Subgroup.prod_bot_sup_bot_prod,
        Subgroup.top_prod_top, Subgroup.map_top]
    _ = _ := range_inl_eq_ker_rightHom

@[simp]
theorem left_swap : (swap G).left = 1 := by simp [swap_def]

@[simp]
theorem right_swap : (swap G).right = .ofAdd 1 := by simp [swap_def]

@[simp]
theorem swap_mul_swap : swap G * swap G = 1 := by
  rw [swap_def, ← map_mul, ofAdd_one_mul_ofAdd_one, map_one]

@[simp]
theorem swap_sq : swap G ^ 2 = 1 := by rw [sq, swap_mul_swap]

@[simp]
theorem inv_swap : (swap G)⁻¹ = swap G :=
  inv_eq_of_mul_eq_one_right (swap_mul_swap G)

variable {G} in
/-- Conjugation by the swapping involution exchanges the base coordinates. -/
@[simp]
theorem swap_mul_inl_mul_swap (p : G × G) :
    swap G * inl p * swap G = inl p.swap := by
  simpa using mul_inl_mul_inv (swap G) p

variable {G} in
/-- The swap and a generating set in just the first factor generate the whole wreath product. -/
theorem closure_insert_swap_image_first {s : Set G} (hs : Subgroup.closure s = ⊤) :
    Subgroup.closure (insert (swap G) (first G '' s)) = ⊤ := by
  let H := Subgroup.closure (insert (swap G) (first G '' s))
  have hσ : swap G ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have h₁ : (first G).range ≤ H := by
    rw [MonoidHom.range_eq_map, ← hs, MonoidHom.map_closure]
    exact Subgroup.closure_mono (Set.subset_insert _ _)
  have h₂ : (second G).range ≤ H := by
    rintro _ ⟨x, rfl⟩
    have hx : first G x ∈ H := h₁ ⟨x, rfl⟩
    simpa using H.mul_mem (H.mul_mem hσ hx) hσ
  refine top_unique ?_
  rw [← ker_rightHom_sup_range_inr (φ := swapAction G), ← range_first_sup_range_second]
  refine sup_le (sup_le h₁ h₂) ?_
  rintro _ ⟨t, rfl⟩
  rcases t.eq_one_or_eq_ofAdd_one with rfl | rfl
  · rw [map_one]
    exact H.one_mem
  · rwa [← swap_def]

variable {G} in
/-- The centralizer of the swap consists of elements with diagonal base coordinate,
on either side of the projection to `C₂`. -/
@[simp]
theorem mem_centralizer_swap_iff {x : SwapWreath G} :
    x ∈ Subgroup.centralizer {swap G} ↔ x.left.1 = x.left.2 := by
  rw [Subgroup.mem_centralizer_singleton_iff, swap_def, commute_inr_iff]
  simp [Prod.ext_iff, Commute.all, eq_comm]

end SwapWreath

open SwapWreath

/-- The **sum-kernel model** `{((a, b), t) ∈ W(G) | [a][b] = 1 in Gᵃᵇ}`, the kernel of
`SwapWreath.abelianizedSum G`. For commutative `G` it is the anti-diagonal model
`{((a, a⁻¹), t)}`, and for perfect `G` it is all of `W(G)`. -/
noncomputable def sumKernelModel : Subgroup (SwapWreath G) :=
  (abelianizedSum G).ker

variable {G} in
/-- An element `((a, b), t)` of `W(G)` lies in the sum-kernel model exactly when `[a][b] = 1` in
`Gᵃᵇ`. -/
@[simp]
theorem mem_sumKernelModel_iff {x : SwapWreath G} :
    x ∈ sumKernelModel G ↔
      Group.Abelianization.of x.left.1 * Group.Abelianization.of x.left.2 = 1 := by
  rw [sumKernelModel, MonoidHom.mem_ker, abelianizedSum_apply]

/-- The elements of `C₂`, acting by swapping the factors, lie in the sum-kernel model. -/
theorem inr_mem_sumKernelModel (t : Multiplicative (ZMod 2)) :
    (inr t : SwapWreath G) ∈ sumKernelModel G := by
  simp

/-- The projection of the sum-kernel model to `C₂` is onto. -/
theorem rightHom_comp_subtype_sumKernelModel_surjective :
    Function.Surjective (rightHom.comp (sumKernelModel G).subtype) :=
  fun t ↦ ⟨⟨inr t, inr_mem_sumKernelModel G t⟩, by simp⟩

/-- The sum-kernel model has order `2 |G| |[G, G]|`. For finite `G`, it is the kernel of a
surjection from `W(G)`, of order `2 |G|²`, onto `Gᵃᵇ`, of order `|G| / |[G, G]|`; for infinite `G`
both sides are `0`, since `g ↦ ((g, g⁻¹), 1)` embeds `G` in the sum-kernel model. -/
theorem card_sumKernelModel :
    Nat.card (sumKernelModel G) = 2 * Nat.card G * Nat.card (commutator G) := by
  cases finite_or_infinite G
  swap
  · have : Infinite (sumKernelModel G) := Infinite.of_injective
      (fun g : G ↦ (⟨inl (g, g⁻¹), by simp⟩ : sumKernelModel G)) fun a b h ↦ by
        simpa using congrArg (fun x : sumKernelModel G ↦ (x : SwapWreath G).left.1) h
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite, mul_zero, zero_mul]
  have hidx : (sumKernelModel G).index = (commutator G).index := by
    rw [sumKernelModel, Subgroup.index_ker, MonoidHom.range_eq_top.2
      (abelianizedSum_surjective G), Subgroup.card_top, ← Group.Abelianization.ker_of,
      Subgroup.index_ker, MonoidHom.range_eq_top.2 (Group.Abelianization.surjective_of G),
      Subgroup.card_top]
  have hK := Subgroup.card_mul_index (sumKernelModel G)
  rw [hidx, SwapWreath.card] at hK
  refine Nat.eq_of_mul_eq_mul_right (commutator G).index_pos ?_
  rw [hK, mul_assoc, Subgroup.card_mul_index, sq, mul_assoc]

/-- The sum-kernel model is all of `W(G)` exactly when `G` is perfect. -/
theorem sumKernelModel_eq_top_iff : sumKernelModel G = ⊤ ↔ Group.IsPerfect G := by
  rw [← Group.subsingleton_abelianization_iff_isPerfect]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ Subgroup.eq_top_iff' _ |>.2 fun x ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Group.Abelianization.surjective_of G x
    obtain ⟨b, rfl⟩ := Group.Abelianization.surjective_of G y
    have hmem (c : G) : Group.Abelianization.of c = 1 := by
      have hc : (inl (c, 1) : SwapWreath G) ∈ sumKernelModel G := h ▸ Subgroup.mem_top _
      simpa using hc
    rw [hmem a, hmem b]
  · exact mem_sumKernelModel_iff.2 (Subsingleton.elim _ _)

/-- An involution of `W(G)` over the generator of `C₂` lies in the sum-kernel model. -/
theorem mem_sumKernelModel_of_sq_eq_one {x : SwapWreath G} (hx : x.right ≠ 1) (hx2 : x ^ 2 = 1) :
    x ∈ sumKernelModel G := by
  rw [mem_sumKernelModel_iff, (SwapWreath.sq_eq_one_iff_of_right_ne_one hx).1 hx2, map_inv,
    mul_inv_cancel]

/-- The **outside involutions** of the sum-kernel model: its involutions over the generator of
`C₂`. They mark the sum-kernel model as a marked group. -/
def sumKernelMarking : Set (sumKernelModel G) :=
  {x | (x : SwapWreath G).right ≠ 1 ∧ x ^ 2 = 1}

variable {G} in
/-- An element of the sum-kernel model is an outside involution exactly when it lies over the
generator of `C₂` and squares to `1`. -/
theorem mem_sumKernelMarking {x : sumKernelModel G} :
    x ∈ sumKernelMarking G ↔ (x : SwapWreath G).right ≠ 1 ∧ x ^ 2 = 1 :=
  Iff.rfl

variable {G} in
/-- An element of the sum-kernel model is an outside involution exactly when it lies over the
generator of `C₂` and its second base coordinate is the inverse of its first. -/
theorem mem_sumKernelMarking_iff {x : sumKernelModel G} :
    x ∈ sumKernelMarking G ↔
      (x : SwapWreath G).right ≠ 1 ∧ (x : SwapWreath G).left.2 = (x : SwapWreath G).left.1⁻¹ := by
  refine and_congr_right fun hx ↦ ?_
  rw [← SwapWreath.sq_eq_one_iff_of_right_ne_one hx, ← Subgroup.coe_pow, OneMemClass.coe_eq_one]

/-- The outside involutions form a conjugation-invariant subset of the sum-kernel model. -/
theorem conj_mem_sumKernelMarking {x : sumKernelModel G} (hx : x ∈ sumKernelMarking G)
    (g : sumKernelModel G) : g * x * g⁻¹ ∈ sumKernelMarking G := by
  refine ⟨?_, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩
  simpa [mul_right_comm, ← mul_assoc] using hx.1

/-- The outside involutions generate the sum-kernel model. Products of the outside involutions
`((a, a⁻¹), σ)` give the elements `((a, a⁻¹), 1)` and then `((1, ⁅a, b⁆), 1)`, so every element
`((a, b), 1)` with `a b ∈ [G, G]` is reached as `((a, a⁻¹), 1) ((1, a b), 1)`, and the outside
involution `((1, 1), σ)` reaches the elements over `σ`. -/
theorem closure_sumKernelMarking : Subgroup.closure (sumKernelMarking G) = ⊤ := by
  let K := (Subgroup.closure (sumKernelMarking G)).map (sumKernelModel G).subtype
  have hσ (a : G) : (⟨(a, a⁻¹), .ofAdd 1⟩ : SwapWreath G) ∈ K := by
    have hmem : (⟨(a, a⁻¹), .ofAdd 1⟩ : SwapWreath G) ∈ sumKernelModel G := by simp
    have hmark : (⟨_, hmem⟩ : sumKernelModel G) ∈ sumKernelMarking G :=
      mem_sumKernelMarking_iff.2 ⟨by simp, rfl⟩
    exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure hmark)
  have hdiag (a : G) : (inl (a, a⁻¹) : SwapWreath G) ∈ K := by
    convert K.mul_mem (hσ a) (hσ 1) using 1
    ext <;> simp [ofAdd_one_mul_ofAdd_one]
  have hcomm : commutator G ≤ K.comap (inl.comp (MonoidHom.inr G G)) := by
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap]
    convert K.mul_mem (K.mul_mem (hdiag a⁻¹) (hdiag b⁻¹)) (hdiag (b * a)) using 1
    ext <;> simp [commutatorElement_def, mul_assoc]
  refine Subgroup.eq_top_iff' _ |>.2 fun x ↦
    (Subgroup.mem_map_iff_mem (sumKernelModel G).subtype_injective).1 ?_
  have hx : (x : SwapWreath G).left.1 * (x : SwapWreath G).left.2 ∈ commutator G := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul]
    exact mem_sumKernelModel_iff.1 x.property
  rw [Subgroup.coe_subtype, ← inl_left_mul_inr_right (x : SwapWreath G)]
  refine K.mul_mem ?_ ?_
  · convert K.mul_mem (hdiag (x : SwapWreath G).left.1) (hcomm hx) using 1
    ext <;> simp
  · rcases (x : SwapWreath G).right.eq_one_or_eq_ofAdd_one with h | h
    · simp [h, K.one_mem]
    · convert hσ 1 using 1
      ext <;> simp [h]

/-! ### The graph model -/

section Graph

variable {G} (φ : Multiplicative (ZMod 2) →* MulAut G)

/-- The **graph embedding** `G ⋊[φ] C₂ → W(G)`, `(g, t) ↦ ((g, θ g), t)` with `θ = φ σ` the
involution by which the generator `σ` of `C₂` acts. -/
noncomputable def SwapWreath.graphEmbedding : G ⋊[φ] Multiplicative (ZMod 2) →* SwapWreath G :=
  SemidirectProduct.map ((MonoidHom.id G).prod (φ (.ofAdd 1)).toMonoidHom) (MonoidHom.id _)
    fun t ↦ by
      have hθ (g : G) : φ (.ofAdd 1) (φ (.ofAdd 1) g) = g := by
        rw [← MulAut.mul_apply, ← map_mul, ofAdd_one_mul_ofAdd_one, map_one,
          MulAut.one_apply]
      rcases t.eq_one_or_eq_ofAdd_one with rfl | rfl <;> ext g <;> simp [hθ]

/-- The graph embedding sends `(g, t)` to `((g, θ g), t)`: its base coordinate. -/
@[simp]
theorem SwapWreath.graphEmbedding_left (x : G ⋊[φ] Multiplicative (ZMod 2)) :
    (graphEmbedding φ x).left = (x.left, φ (.ofAdd 1) x.left) :=
  (rfl)

/-- The graph embedding sends `(g, t)` to `((g, θ g), t)`: its `C₂`-coordinate. -/
@[simp]
theorem SwapWreath.graphEmbedding_right (x : G ⋊[φ] Multiplicative (ZMod 2)) :
    (graphEmbedding φ x).right = x.right :=
  (rfl)

/-- The graph embedding is injective. -/
theorem SwapWreath.graphEmbedding_injective : Function.Injective (graphEmbedding φ) :=
  fun _ _ hxy ↦ SemidirectProduct.ext (congrArg (fun z ↦ z.left.1) hxy)
    (congrArg (fun z ↦ z.right) hxy)

/-- The graph model of `G` has order `2 |G|`. -/
theorem SwapWreath.card_range_graphEmbedding :
    Nat.card (graphEmbedding φ).range = 2 * Nat.card G := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (graphEmbedding_injective φ)).toEquiv,
    SemidirectProduct.card,
    Nat.card_eq_fintype_card (α := Multiplicative _), Fintype.card_multiplicative, ZMod.card,
    mul_comm]

end Graph

/-! ### The anti-diagonal model -/

section Antidiagonal

variable (G : Type*) [CommGroup G]

variable {G} in
/-- For commutative `G`, the sum-kernel model is the anti-diagonal model: an element of `W(G)`
lies in it exactly when its second base coordinate is the inverse of its first. -/
theorem mem_sumKernelModel_iff_of_commGroup {x : SwapWreath G} :
    x ∈ sumKernelModel G ↔ x.left.2 = x.left.1⁻¹ := by
  rw [mem_sumKernelModel_iff, ← map_mul, ← Group.Abelianization.equivOfComm_apply,
    MulEquivClass.map_eq_one_iff, mul_eq_one_iff_eq_inv']

variable {G} in
/-- For commutative `G`, every element of the anti-diagonal model over the generator of `C₂` is
an outside involution. -/
theorem mem_sumKernelMarking_iff_of_commGroup {x : sumKernelModel G} :
    x ∈ sumKernelMarking G ↔ (x : SwapWreath G).right ≠ 1 := by
  rw [mem_sumKernelMarking_iff, and_iff_left_iff_imp]
  exact fun _ ↦ mem_sumKernelModel_iff_of_commGroup.1 x.property

/-- The inclusion `G → F(G)`, `g ↦ ((g, g⁻¹), 1)`, of a commutative group as the base of its
anti-diagonal model. -/
noncomputable def antidiagonalInclusion : G →* sumKernelModel G :=
  ((inl (φ := swapAction G)).comp ((MonoidHom.id G).prod invMonoidHom)).codRestrict
    (sumKernelModel G) fun g ↦ by simp

variable {G} in
/-- The inclusion of the base sends `g` to `((g, g⁻¹), 1)`. -/
@[simp]
theorem coe_antidiagonalInclusion (g : G) :
    (antidiagonalInclusion G g : SwapWreath G) = inl (g, g⁻¹) :=
  (rfl)

/-- The inclusion of the base into the anti-diagonal model is injective. -/
theorem antidiagonalInclusion_injective : Function.Injective (antidiagonalInclusion G) :=
  fun g h hgh ↦ by simpa using congrArg (fun x : sumKernelModel G ↦ (x : SwapWreath G).left.1) hgh

/-- The base of the anti-diagonal model is the kernel of its projection to `C₂`. -/
theorem range_antidiagonalInclusion :
    (antidiagonalInclusion G).range = (rightHom.comp (sumKernelModel G).subtype).ker := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(x : SwapWreath G).left.1, Subtype.ext ?_⟩⟩
  · rintro ⟨g, rfl⟩
    simp
  · have h2 := mem_sumKernelModel_iff_of_commGroup.1 x.property
    ext <;> simp_all

/-- Every element of the anti-diagonal model over the generator of `C₂` acts on the base by
inversion. -/
theorem mul_antidiagonalInclusion_mul_inv {x : sumKernelModel G}
    (hx : (x : SwapWreath G).right ≠ 1) (g : G) :
    x * antidiagonalInclusion G g * x⁻¹ = antidiagonalInclusion G g⁻¹ := by
  have hσ : (x : SwapWreath G).right = .ofAdd 1 :=
    (x : SwapWreath G).right.eq_one_or_eq_ofAdd_one.resolve_left hx
  apply Subtype.ext
  ext
  · simp [hσ, mul_comm]
  · simp [hσ, mul_comm]
  · simp

/-- The anti-diagonal model of a commutative group `G` has order `2 |G|`. -/
theorem card_sumKernelModel_of_commGroup :
    Nat.card (sumKernelModel G) = 2 * Nat.card G := by
  rw [card_sumKernelModel, commutator_eq_bot, Subgroup.card_bot, mul_one]

/-- For a finite commutative group `G` of odd order, the outside involutions of the anti-diagonal
model are a single conjugacy class: conjugating `((a, a⁻¹), σ)` by `((b, b⁻¹), 1)` gives
`((a b², (a b²)⁻¹), σ)`, and squaring is a bijection of `G`. -/
theorem isConj_of_mem_sumKernelMarking (hodd : Odd (Nat.card G))
    {x y : sumKernelModel G} (hx : x ∈ sumKernelMarking G) (hy : y ∈ sumKernelMarking G) :
    IsConj x y := by
  have hσ (z : sumKernelModel G) (hz : z ∈ sumKernelMarking G) :
      (z : SwapWreath G).right = .ofAdd 1 :=
    (z : SwapWreath G).right.eq_one_or_eq_ofAdd_one.resolve_left hz.1
  have hx2 := mem_sumKernelModel_iff_of_commGroup.1 x.property
  have hy2 := mem_sumKernelModel_iff_of_commGroup.1 y.property
  obtain ⟨b, hb⟩ := (powCoprime (Nat.coprime_two_right.2 hodd)).surjective
    ((y : SwapWreath G).left.1 * (x : SwapWreath G).left.1⁻¹)
  rw [powCoprime_apply, eq_mul_inv_iff_mul_eq] at hb
  rw [isConj_iff]
  refine ⟨antidiagonalInclusion G b, Subtype.ext ?_⟩
  ext
  · simp [hσ x hx, ← hb, sq, mul_comm, mul_left_comm]
  · simp [hσ x hx, ← hb, hx2, hy2, sq, mul_comm, mul_left_comm, mul_assoc]
  · simp [hσ x hx, hσ y hy]

/-- The anti-diagonal model is the graph model of the inversion action. -/
theorem range_graphEmbedding_inversionAction :
    (graphEmbedding (inversionAction G)).range = sumKernelModel G := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x.left.1, x.right⟩, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    simp
  · have h2 := mem_sumKernelModel_iff_of_commGroup.1 hx
    ext <;> simp [h2]

/-- The anti-diagonal model of a commutative group `G` is the semidirect product `G ⋊ C₂` in which
the generator acts by inversion, through `(g, t) ↦ ((g, g⁻¹), t)`. -/
noncomputable def antidiagonalMulEquiv :
    G ⋊[inversionAction G] Multiplicative (ZMod 2) ≃* sumKernelModel G :=
  (MonoidHom.ofInjective (graphEmbedding_injective _)).trans
    (MulEquiv.subgroupCongr (range_graphEmbedding_inversionAction G))

variable {G} in
/-- The isomorphism `G ⋊ C₂ ≃* F(G)` is the graph embedding of the inversion action. -/
@[simp]
theorem coe_antidiagonalMulEquiv_apply (x : G ⋊[inversionAction G] Multiplicative (ZMod 2)) :
    (antidiagonalMulEquiv G x : SwapWreath G) = graphEmbedding (inversionAction G) x :=
  (rfl)

variable {G} in
/-- The inverse of `G ⋊ C₂ ≃* F(G)` sends `((a, a⁻¹), t)` to `(a, t)`. -/
@[simp]
theorem antidiagonalMulEquiv_symm_apply (x : sumKernelModel G) :
    (antidiagonalMulEquiv G).symm x = ⟨(x : SwapWreath G).left.1, (x : SwapWreath G).right⟩ := by
  rw [MulEquiv.symm_apply_eq]
  ext
  · simp
  · simp [mem_sumKernelModel_iff_of_commGroup.1 x.property]
  · simp

end Antidiagonal

end TauCeti
