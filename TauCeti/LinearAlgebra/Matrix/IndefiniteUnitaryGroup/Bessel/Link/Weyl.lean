/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp

/-!
# Links of Weyl translates

Let `σ` be an isometry of the split form of `ϱ` hyperbolic pairs and a middle block `T` that fixes
every hyperbolic pair (`σ ∈ H_ϱ`, `TauCeti.floorFixingSubgroup ϱ T ϱ`), and let `w_p` be the Weyl
element exchanging each pair `(e_a, e*_a)` with weights `p_a` (`TauCeti.splitWeylElement`). The
link of `w_p σ` is the graph of the middle block `σ₀` of `σ`, so it determines `σ`, and the frame
Gram matrix and the frame discriminant of `w_p σ` are explicit.

## Main results

* `TauCeti.apply_eq_one_apply_of_mem_floorFixingSubgroup`: an element of `H_ϱ` is
  `diag(1, σ₀, 1)`.
* `TauCeti.mem_besselLink_splitWeylElement_mul_iff`: `(y, y')` is in the link of `w_p σ` exactly
  when `y = σ₀ y'`.
* `TauCeti.besselLink_splitWeylElement_mul_eq_iff`: for `σ, τ ∈ H_ϱ`, the links of `w_p σ` and
  `w_q τ` agree exactly when `σ = τ`.
* `TauCeti.frameGram_splitWeylElement_mul`: the frame Gram matrix of `w_p σ` is diagonal, with
  entries `p_a` and `Z(σ)_{zz}`.
* `TauCeti.besselFrameDiscriminant_splitWeylElement_mul`: the frame discriminant of `w_p σ` is
  `d (star d) (t (star t) - N²)` for `d = ∏ p_a` and `t = Z(σ)_{zz}`.

Adapted from `New.Filling.mem_link_weylElem_mul_iff`, `New.Filling.link_weylElem_mul_eq_iff` and
`New.Filling.frameDisc_weylElem_mul` (`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean, where `w_p` is `weylElem ϱ p`, `H_ϱ` is `floorGroup ϱ` and the scalars form a
field; here they form a commutative star ring.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {σ τ : unitaryGroupOf (splitGram ϱ T)}

/-- An element of `H_ϱ` is block diagonal `diag(1, σ₀, 1)`: its entries outside the middle block
are those of `1`. -/
theorem apply_eq_one_apply_of_mem_floorFixingSubgroup
    (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ) (i j : BesselIndex ϱ κ)
    (h : (∃ a, i = .inl a ∨ i = .inr (.inr a)) ∨ ∃ b, j = .inl b ∨ j = .inr (.inr b)) :
    ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  rcases h with ⟨a, rfl | rfl⟩ | ⟨b, rfl | rfl⟩
  · exact apply_inl_row_of_mem_floorFixingSubgroup hσ a.isLt j
  · exact apply_eStar_of_mem_floorFixingSubgroup hσ a.isLt j
  · exact (mem_floorFixingSubgroup ϱ T).1 hσ i _ (by simp)
  · exact (mem_floorFixingSubgroup ϱ T).1 hσ i _ (by simp)

/-- The middle block `σ₀` of `σ`. -/
abbrev middleBlock (σ : unitaryGroupOf (splitGram ϱ T)) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
  ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
    (fun i ↦ .inr (.inl i)) (fun i ↦ .inr (.inl i))

/-- **The link of `w_p σ`.** For `σ ∈ H_ϱ` and the Weyl element `w_p` of all `ϱ` hyperbolic
pairs, a pair `(y, y')` lies in the link of `w_p σ` exactly when `y = σ₀ y'`, for the middle block
`σ₀` of `σ`. -/
theorem mem_besselLink_splitWeylElement_mul_iff (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ)
    (p : Fin ϱ → Rˣ) {v : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R} :
    v ∈ besselLink T ((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) ↔
      middleBlock σ *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inl := by
  have hS := apply_eq_one_apply_of_mem_floorFixingSubgroup hσ
  -- `σ` acts on `(x, y', 0)` by `σ₀` on `y'` and fixes `x`.
  have hmid (x : Fin ϱ → R) (i : κ ⊕ Unit) :
      (((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Sum.elim x (Sum.elim (v ∘ Sum.inr) 0)) (.inr (.inl i)) =
        (middleBlock σ *ᵥ (v ∘ Sum.inr)) i := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_zero fun b _ ↦ by rw [hS _ _ (.inr ⟨b, .inl rfl⟩)]; simp, zero_add]
    rfl
  have hinl (y : BesselIndex ϱ κ → R) (a : Fin ϱ) :
      (((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ y)
        (.inl a) = y (.inl a) := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hS _ _ (.inl ⟨a, .inl rfl⟩)]]
    simp [Matrix.one_apply]
  have hW (y : BesselIndex ϱ κ → R) :
      (splitWeylMatrix ϱ ϱ p *ᵥ y) ∘ Sum.inr = Sum.elim (fun i ↦ y (.inr (.inl i)))
        (fun a ↦ (p a : R) * y (.inl a)) := by
    ext (i | a) <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply, Matrix.one_apply]
  rw [mem_besselLink_iff (splitWeylElement ϱ p T * σ).property]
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
theorem besselLink_splitWeylElement_mul_eq_iff (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ)
    (hτ : τ ∈ floorFixingSubgroup ϱ T ϱ) (p q : Fin ϱ → Rˣ) :
    besselLink T ((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) =
      besselLink T ((splitWeylElement ϱ q T * τ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) ↔ σ = τ := by
  constructor
  · intro h
    -- The pairs `(τ₀ b, b)` lie in both links, so `σ₀ = τ₀`.
    have hmid : middleBlock σ = middleBlock τ := by
      refine ext_iff_mulVec.2 fun b ↦ ?_
      have hmem : Sum.elim (middleBlock τ *ᵥ b) b ∈ besselLink T
          ((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
            GL (BesselIndex ϱ κ) R) := by
        rw [h, mem_besselLink_splitWeylElement_mul_iff hτ]
        rfl
      exact (mem_besselLink_splitWeylElement_mul_iff hσ p).1 hmem
    apply Subtype.ext
    apply Units.ext
    ext i j
    rcases i with a | i | a
    · rw [apply_eq_one_apply_of_mem_floorFixingSubgroup hσ _ _ (.inl ⟨a, .inl rfl⟩),
        apply_eq_one_apply_of_mem_floorFixingSubgroup hτ _ _ (.inl ⟨a, .inl rfl⟩)]
    · rcases j with b | j | b
      · rw [apply_eq_one_apply_of_mem_floorFixingSubgroup hσ _ _ (.inr ⟨b, .inl rfl⟩),
          apply_eq_one_apply_of_mem_floorFixingSubgroup hτ _ _ (.inr ⟨b, .inl rfl⟩)]
      · exact congrFun₂ hmid i j
      · rw [apply_eq_one_apply_of_mem_floorFixingSubgroup hσ _ _ (.inr ⟨b, .inr rfl⟩),
          apply_eq_one_apply_of_mem_floorFixingSubgroup hτ _ _ (.inr ⟨b, .inr rfl⟩)]
    · rw [apply_eq_one_apply_of_mem_floorFixingSubgroup hσ _ _ (.inl ⟨a, .inr rfl⟩),
        apply_eq_one_apply_of_mem_floorFixingSubgroup hτ _ _ (.inl ⟨a, .inr rfl⟩)]
  · rintro rfl
    ext v
    rw [mem_besselLink_splitWeylElement_mul_iff hσ, mem_besselLink_splitWeylElement_mul_iff hσ]

/-- **The frame Gram matrix of `w_p σ`.** For `σ ∈ H_ϱ` it is diagonal, with the entries `p_a`
followed by the entry of `Z(σ)` at `(z, z)`. -/
theorem frameGram_splitWeylElement_mul (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ) (p : Fin ϱ → Rˣ) :
    frameGram T (((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      diagonal (Fin.snoc (fun a ↦ (p a : R)) (frameGram T
        ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (Fin.last ϱ) (Fin.last ϱ))) := by
  have hS := apply_eq_one_apply_of_mem_floorFixingSubgroup hσ
  have hcoe : (((splitWeylElement ϱ p T * σ : unitaryGroupOf (splitGram ϱ T)) :
      GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      splitWeylMatrix ϱ ϱ p *
        ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
    simp
  ext i j
  rw [frameGram_apply]
  cases i using Fin.lastCases with
  | last =>
    rw [hcoe]
    cases j using Fin.lastCases with
    | last =>
      simp only [besselFrame_last, Fin.snoc_last, diagonal_apply_eq, frameGram_apply,
        BesselIndex.z, splitGram_mul_apply_middle, splitWeylMatrix_mul_apply_middle]
    | cast b =>
      rw [diagonal_apply_ne _ (Fin.castSucc_lt_last b).ne']
      simp only [besselFrame_last, besselFrame_castSucc, BesselIndex.z, splitGram_mul_apply_middle,
        splitWeylMatrix_mul_apply_middle]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [hS _ _ (.inr ⟨b, .inl rfl⟩)]; simp
  | cast a =>
    cases j using Fin.lastCases with
    | last =>
      rw [hcoe, besselFrame_castSucc, splitGram_mul_apply_inl, splitWeylMatrix_mul_apply_eStar,
        ite_eq_left_of_eq_true _ _ (eq_true a.isLt), hS _ _ (.inl ⟨a, .inl rfl⟩),
        diagonal_apply_ne _ (Fin.castSucc_lt_last a).ne, besselFrame_last]
      simp
    | cast b =>
      rw [besselFrame_castSucc, besselFrame_castSucc,
        splitGram_mul_splitWeylElement_mul_apply_inl_inl p hσ a.isLt.le b.isLt.le]
      simp [diagonal_apply]

/-- **The frame discriminant of `w_p σ`.** For `σ ∈ H_ϱ`, with `t = Z(σ)_{zz}` and
`d = p_0 ⋯ p_{ϱ-1}`, the frame discriminant of `w_p σ` is `d (star d) (t (star t) - N²)`. -/
theorem besselFrameDiscriminant_splitWeylElement_mul {N : R}
    {σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram N) ϱ) (p : Fin ϱ → Rˣ) :
    besselFrameDiscriminant N
        (((splitWeylElement ϱ p (middleGram N) * σ :
          unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      (∏ a, (p a : R)) * star (∏ a, (p a : R)) *
        (frameGram (middleGram N) ((σ : GL (BesselIndex ϱ κ) R) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (Fin.last ϱ) (Fin.last ϱ) *
          star (frameGram (middleGram N) ((σ : GL (BesselIndex ϱ κ) R) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (Fin.last ϱ) (Fin.last ϱ)) - N ^ 2) := by
  rw [besselFrameDiscriminant_def, frameGram_splitWeylElement_mul hσ,
    submatrix_diagonal _ _ (Fin.castSucc_injective ϱ), det_diagonal, det_diagonal,
    Fin.prod_univ_castSucc]
  simp only [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last, star_mul']
  ring

end TauCeti
