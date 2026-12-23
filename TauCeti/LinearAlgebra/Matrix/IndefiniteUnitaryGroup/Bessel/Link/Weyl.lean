/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl

/-!
# Links of Weyl translates

Let `σ` be an isometry of the split form of `ϱ` hyperbolic pairs and a middle block `T` that fixes
every hyperbolic pair (`σ ∈ H_ϱ`, `TauCeti.floorFixingSubgroup ϱ T ϱ`), and let `w_p` be the Weyl
element exchanging each pair `(e_a, e*_a)` with weights `p_a` (`TauCeti.splitWeylElement`). The
link of `w_p σ` is the graph of the middle block `σ₀` of `σ` (`TauCeti.splitMiddleBlock`), so it
determines `σ`. The frame Gram matrix and the frame discriminant of `w_p σ` are
`TauCeti.frameGram_splitWeylElement_mul` and `TauCeti.besselFrameDiscriminant_splitWeylElement_mul`.

## Main results

* `TauCeti.eq_iff_splitMiddleBlock_eq_of_mem_floorFixingSubgroup`: an element of `H_ϱ` is
  determined by its middle block.
* `TauCeti.mem_splitLink_splitWeylElement_mul_iff`: `(y, y')` is in the link of `w_p σ` exactly
  when `y = σ₀ y'`.
* `TauCeti.splitLink_splitWeylElement_mul_eq_iff`: for `σ, τ ∈ H_ϱ`, the links of `w_p σ` and
  `w_q τ` agree exactly when `σ = τ`.

Adapted from `New.Filling.mem_link_weylElem_mul_iff` and `New.Filling.link_weylElem_mul_eq_iff`
(`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean, where `w_p` is `weylElem ϱ p`, `H_ϱ` is `floorGroup ϱ` and the scalars form a
field; here they form a commutative star ring.
-/

public section

open Matrix

namespace TauCeti

section MiddleBlock

variable {R : Type*} {ϱ : ℕ} {μ : Type*}

/-- The middle block of a matrix on the split index: its entries at the middle indices. -/
def splitMiddleBlock (g : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) : Matrix μ μ R :=
  g.submatrix (fun i ↦ .inr (.inl i)) (fun i ↦ .inr (.inl i))

@[simp]
theorem splitMiddleBlock_apply (g : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (i j : μ) :
    splitMiddleBlock g i j = g (.inr (.inl i)) (.inr (.inl j)) :=
  (rfl)

end MiddleBlock

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {σ τ : unitaryGroupOf (splitGram ϱ T)}

/-- An element of `H_ϱ` is determined by its middle block: it is `diag(1, σ₀, 1)`. -/
theorem eq_iff_splitMiddleBlock_eq_of_mem_floorFixingSubgroup
    (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ) (hτ : τ ∈ floorFixingSubgroup ϱ T ϱ) :
    σ = τ ↔ splitMiddleBlock ((σ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      splitMiddleBlock ((τ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  refine ⟨fun h ↦ h ▸ rfl, fun hmid ↦ Subtype.ext <| Units.ext ?_⟩
  ext i j
  rcases i with a | i | a
  · rw [apply_inl_row_of_mem_floorFixingSubgroup hσ a.isLt,
      apply_inl_row_of_mem_floorFixingSubgroup hτ a.isLt]
  · rcases j with b | j | b
    · rw [(mem_floorFixingSubgroup ϱ T).1 hσ _ (.inl b) (by simp),
        (mem_floorFixingSubgroup ϱ T).1 hτ _ (.inl b) (by simp)]
    · exact congrFun₂ hmid i j
    · rw [(mem_floorFixingSubgroup ϱ T).1 hσ _ (.inr (.inr b)) (by simp),
        (mem_floorFixingSubgroup ϱ T).1 hτ _ (.inr (.inr b)) (by simp)]
  · rw [apply_eStar_of_mem_floorFixingSubgroup hσ a.isLt,
      apply_eStar_of_mem_floorFixingSubgroup hτ a.isLt]

/-- **The link of `w_p σ`.** For `σ ∈ H_ϱ` and the Weyl element `w_p` of all `ϱ` hyperbolic
pairs, a pair `(y, y')` lies in the link of `w_p σ` exactly when `y = σ₀ y'`, for the middle block
`σ₀` of `σ`. -/
theorem mem_splitLink_splitWeylElement_mul_iff (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ)
    (p : Fin ϱ → Rˣ) {v : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R} :
    v ∈ splitLink T ((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) ↔
      splitMiddleBlock ((σ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inl := by
  -- `σ` acts on `(x, y', 0)` by `σ₀` on `y'` and fixes `x`.
  have hmid (x : Fin ϱ → R) (i : κ ⊕ Unit) :
      (((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Sum.elim x (Sum.elim (v ∘ Sum.inr) 0)) (.inr (.inl i)) =
        (splitMiddleBlock ((σ : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ (v ∘ Sum.inr)) i := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_zero fun b _ ↦ by
      rw [(mem_floorFixingSubgroup ϱ T).1 hσ _ (.inl b) (by simp)]; simp, zero_add]
    simp only [splitMiddleBlock_apply, Function.comp_apply]
  have hinl (y : BesselIndex ϱ κ → R) (a : Fin ϱ) :
      (((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ y)
        (.inl a) = y (.inl a) := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [apply_inl_row_of_mem_floorFixingSubgroup hσ a.isLt]]
    simp [Matrix.one_apply]
  have hW (y : BesselIndex ϱ κ → R) :
      (splitWeylMatrix ϱ ϱ p *ᵥ y) ∘ Sum.inr = Sum.elim (fun i ↦ y (.inr (.inl i)))
        (fun a ↦ (p a : R) * y (.inl a)) := by
    ext (i | a) <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply, Matrix.one_apply]
  rw [mem_splitLink_iff (splitWeylElement ϱ p T * σ).property]
  simp only [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement, ← mulVec_mulVec, hW]
  constructor
  · rintro ⟨x, hx⟩
    ext i
    simpa [hmid] using congrFun hx (.inl i)
  · intro h
    refine ⟨0, ?_⟩
    ext (i | a)
    · simpa [hmid] using congrFun h i
    · rw [Sum.elim_inr, hinl]
      simp

/-- **The link of `w_p σ` determines `σ`.** For `σ, τ ∈ H_ϱ` and Weyl elements `w_p`, `w_q` of all
`ϱ` hyperbolic pairs, `w_p σ` and `w_q τ` have the same link exactly when `σ = τ`. -/
theorem splitLink_splitWeylElement_mul_eq_iff (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ)
    (hτ : τ ∈ floorFixingSubgroup ϱ T ϱ) (p q : Fin ϱ → Rˣ) :
    splitLink T ((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) =
      splitLink T ((splitWeylElement ϱ q T * τ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) ↔ σ = τ := by
  constructor
  · intro h
    -- The pairs `(τ₀ b, b)` lie in both links, so `σ₀ = τ₀`.
    refine (eq_iff_splitMiddleBlock_eq_of_mem_floorFixingSubgroup hσ hτ).2 <|
      ext_iff_mulVec.2 fun b ↦ ?_
    have hmem : Sum.elim (splitMiddleBlock ((τ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ b) b ∈ splitLink T
        ((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
          GL (BesselIndex ϱ κ) R) := by
      rw [h, mem_splitLink_splitWeylElement_mul_iff hτ, Sum.elim_comp_inr, Sum.elim_comp_inl]
    simpa using (mem_splitLink_splitWeylElement_mul_iff hσ p).1 hmem
  · rintro rfl
    ext v
    rw [mem_splitLink_splitWeylElement_mul_iff hσ, mem_splitLink_splitWeylElement_mul_iff hσ]

end TauCeti
