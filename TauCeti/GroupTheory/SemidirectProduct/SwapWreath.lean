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

/-!
# The swap wreath product and its sum-kernel, anti-diagonal and graph models

Write `C₂ = Multiplicative (ZMod 2)` and `σ = ofAdd 1` for its generator. For a group `G`, the
generator acting on `G × G` by swapping the factors (`TauCeti.swapAction`) gives the wreath product
`W(G) = (G × G) ⋊ C₂` (`TauCeti.SwapWreath`). It is isomorphic to Mathlib's regular wreath product
`G ≀ᵣ C₂` (`TauCeti.SwapWreath.mulEquivRegularWreathProduct`); the semidirect-product form keeps the
two base coordinates as a pair, which is how the subgroups below are described.

Inside `W(G)` live the finite marked groups of Wood's table of reduced Schur multipliers:

* the **sum-kernel model** `TauCeti.sumKernelModel G`, the kernel of
  `((a, b), t) ↦ [a][b] ∈ Gᵃᵇ`. Its order is `2 |G| |[G, G]|` for finite `G`, it is all of `W(G)`
  exactly when `G` is perfect, and it is marked by its *outside involutions*
  (`TauCeti.sumKernelMarking G`), the involutions over `σ`. An element `((a, b), σ)` of `W(G)` is an
  involution exactly when `b = a⁻¹`, and every such element lies in the sum kernel.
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

/-! ### Involutions over the generator of `C₂` -/

namespace SemidirectProduct

variable {N : Type*} [Group N] {φ : Multiplicative (ZMod 2) →* MulAut N}

/-- An element of `N ⋊[φ] C₂` over the generator of `C₂` squares to the identity exactly when the
generator sends its normal coordinate to its inverse. -/
theorem sq_eq_one_iff_of_right_ne_one {x : N ⋊[φ] Multiplicative (ZMod 2)} (hx : x.right ≠ 1) :
    x ^ 2 = 1 ↔ φ (.ofAdd 1) x.left = x.left⁻¹ := by
  have hx : x.right = .ofAdd 1 := x.right.eq_one_or_eq_ofAdd_one.resolve_left hx
  rw [sq, SemidirectProduct.ext_iff, mul_left, mul_right, hx, one_left, one_right,
    show (Multiplicative.ofAdd (1 : ZMod 2)) * .ofAdd 1 = 1 by decide, and_iff_left rfl,
    mul_eq_one_iff_inv_eq, eq_comm]

end SemidirectProduct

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
    ext <;> simp [show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide]
  right_inv y := by
    ext q
    · rcases q.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
        simp [show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide]
    · rfl
  map_mul' x y := by
    ext q
    · rcases x.right.eq_one_or_eq_ofAdd_one with hx | hx <;>
        rcases q.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
        simp [hx, show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide,
          show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = .ofAdd 1 by decide,
          show (Multiplicative.ofAdd (1 : ZMod 2)) * .ofAdd 1 = 1 by decide]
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
  simp [mulEquivRegularWreathProduct, show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide]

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
theorem mem_sumKernelModel_iff {x : SwapWreath G} :
    x ∈ sumKernelModel G ↔
      Group.Abelianization.of x.left.1 * Group.Abelianization.of x.left.2 = 1 := by
  rw [sumKernelModel, MonoidHom.mem_ker, abelianizedSum_apply]

/-- The elements of `C₂`, acting by swapping the factors, lie in the sum-kernel model. -/
theorem inr_mem_sumKernelModel (t : Multiplicative (ZMod 2)) :
    (inr t : SwapWreath G) ∈ sumKernelModel G := by
  simp [mem_sumKernelModel_iff]

/-- The projection of the sum-kernel model to `C₂` is onto. -/
theorem rightHom_comp_subtype_sumKernelModel_surjective :
    Function.Surjective (rightHom.comp (sumKernelModel G).subtype) :=
  fun t ↦ ⟨⟨inr t, inr_mem_sumKernelModel G t⟩, by simp⟩

/-- The sum-kernel model of a finite group `G` has order `2 |G| |[G, G]|`: it is the kernel of a
surjection from `W(G)`, of order `2 |G|²`, onto `Gᵃᵇ`, of order `|G| / |[G, G]|`. -/
theorem card_sumKernelModel [Finite G] :
    Nat.card (sumKernelModel G) = 2 * Nat.card G * Nat.card (commutator G) := by
  have hidx : (sumKernelModel G).index = (commutator G).index := by
    rw [sumKernelModel, Subgroup.index_ker, MonoidHom.range_eq_top.2
      (abelianizedSum_surjective G), Subgroup.card_top]
    rfl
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
      simpa [mem_sumKernelModel_iff] using hc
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

/-! ### The graph model -/

section Graph

variable {G} (φ : Multiplicative (ZMod 2) →* MulAut G)

/-- The **graph embedding** `G ⋊[φ] C₂ → W(G)`, `(g, t) ↦ ((g, θ g), t)` with `θ = φ σ` the
involution by which the generator `σ` of `C₂` acts. -/
noncomputable def SwapWreath.graphEmbedding : G ⋊[φ] Multiplicative (ZMod 2) →* SwapWreath G :=
  SemidirectProduct.map ((MonoidHom.id G).prod (φ (.ofAdd 1)).toMonoidHom) (MonoidHom.id _)
    fun t ↦ by
      have hθ (g : G) : φ (.ofAdd 1) (φ (.ofAdd 1) g) = g := by
        rw [← MulAut.mul_apply, ← map_mul, show (Multiplicative.ofAdd (1 : ZMod 2)) * .ofAdd 1 = 1
          by decide, map_one, MulAut.one_apply]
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
    (sumKernelModel G) fun g ↦ by simp [mem_sumKernelModel_iff_of_commGroup]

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

/-- The anti-diagonal model of a finite commutative group `G` has order `2 |G|`. -/
theorem card_sumKernelModel_of_commGroup [Finite G] :
    Nat.card (sumKernelModel G) = 2 * Nat.card G := by
  rw [card_sumKernelModel, commutator_eq_bot, Subgroup.card_bot, mul_one]

/-- The outside involutions generate the anti-diagonal model: an element `((a, a⁻¹), 1)` is the
product of the outside involutions `((a, a⁻¹), σ)` and `((1, 1), σ)`. -/
theorem closure_sumKernelMarking : Subgroup.closure (sumKernelMarking G) = ⊤ := by
  refine Subgroup.eq_top_iff' _ |>.2 fun x ↦ ?_
  have hσ : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  by_cases hx : (x : SwapWreath G).right = 1
  · let s : sumKernelModel G := ⟨inr (.ofAdd 1), inr_mem_sumKernelModel G _⟩
    have hs : s ∈ sumKernelMarking G := (mem_sumKernelMarking_iff_of_commGroup G).2 hσ
    have hxs : x * s ∈ sumKernelMarking G := (mem_sumKernelMarking_iff_of_commGroup G).2 <| by
      simp [s, hx]
    simpa using Subgroup.mul_mem _ (Subgroup.subset_closure hxs)
      (Subgroup.inv_mem _ (Subgroup.subset_closure hs))
  · exact Subgroup.subset_closure ((mem_sumKernelMarking_iff_of_commGroup G).2 hx)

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

/-- The action of `C₂` on a commutative group `G` whose generator acts by inversion. -/
noncomputable def inversionAction : Multiplicative (ZMod 2) →* MulAut G :=
  (zmodMonoidHomEquiv 2 _).symm ⟨MulEquiv.inv G, MulEquiv.ext fun _ ↦ by simp [sq]⟩

/-- The generator of `C₂` acts by inversion. -/
@[simp]
theorem inversionAction_ofAdd_one : inversionAction G (.ofAdd 1) = MulEquiv.inv G :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

/-- The anti-diagonal model is the graph model of the inversion action. -/
theorem range_graphEmbedding_inversionAction :
    (graphEmbedding (inversionAction G)).range = sumKernelModel G := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x.left.1, x.right⟩, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    simp [mem_sumKernelModel_iff_of_commGroup]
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

end Antidiagonal

end TauCeti
