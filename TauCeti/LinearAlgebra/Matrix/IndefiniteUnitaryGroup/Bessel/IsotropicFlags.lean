/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Isotropic flags of Bessel translates

Let `f = (e₀, …, e_{ϱ-1}, z)` be the standard Bessel frame (`TauCeti.besselFrameMatrix`), so that
`A = ⟨e₀, …, e_{ϱ-1}⟩` is isotropic and `z` has norm `-N` for the split form `J` of
`diag(1_κ, -N)`. For a matrix `M` and `j ≤ ϱ + 1` let `M F_{<j}` be the span of `M e₀, …, M e_{j-1}`
(with `M e_ϱ = M z`). For an isometry `γ` of `J` this file studies the common isotropic space
`I_γ = A ∩ γ A`:

* the flag spaces have dimension `j` for invertible `M`;
* if norm-one pairs occur for `γ` from `j ≤ ϱ` (`TauCeti.BesselNormOnePairOccursFrom`), then
  `γ A = γ F_{<j} + I_γ` and `A = F_{<j} + I_γ`, and the frame discriminant of `γ` vanishes;
* `A = γ A` exactly when `dim I_γ = ϱ`;
* for `u, u'` in the unipotent Bessel group, `I_{u γ u'} = u I_γ` (SecondMoments §4.12 (d)).

## Main definitions and results

* `TauCeti.besselFlagSpan`, `TauCeti.besselIsotropicSpan`, `TauCeti.besselCommonIsotropic`: the
  spaces `M F_{<j}`, `M A` and `I_γ`.
* `TauCeti.finrank_besselFlagSpan`: `dim M F_{<j} = j`.
* `TauCeti.mul_star_last_eq_of_besselFrameMatrix_mulVec_eq`: the coefficients at `z` and `γ z` of a
  common vector of the two frames have the same norm.
* `TauCeti.BesselNormOnePairOccursFrom.besselFlagSpan_sup_besselCommonIsotropic`,
  `TauCeti.BesselNormOnePairOccursFrom.besselFlagSpan_one_sup_besselCommonIsotropic`.
* `TauCeti.BesselNormOnePairOccursFrom.besselFrameDiscriminant_eq_zero`.
* `TauCeti.besselIsotropicSpan_one_eq_iff_finrank`.
* `TauCeti.besselCommonIsotropic_besselU_mul`, `TauCeti.finrank_besselCommonIsotropic_besselU_mul`.

## References

* Adapted from `New.Filling.flagSpan`, `New.Filling.isotropicSpan`, `New.Filling.commonIsotropic`
  and the lemmas about them in the Riemann Hypothesis project of the Lean community
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`,
  file `src/New/Spanning/Unfolding/TermStructure.lean`), stated here for matrices over a field
  with involution instead of the rational points of the filling data.
-/

public section

open Matrix Module

namespace TauCeti

variable {K : Type*} [Field K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section Flags

/-- The flag space `M F_{<j}`: the span of the images under `M` of the first `j` vectors of the
frame `f = (e₀, …, e_{ϱ-1}, z)`, that is, the vectors `M f x` with `x` vanishing from `j` on. -/
def besselFlagSpan (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (j : ℕ) :
    Submodule K (BesselIndex ϱ κ → K) :=
  (Submodule.pi {a : Fin (ϱ + 1) | j ≤ (a : ℕ)} fun _ ↦ ⊥).map
    (M * besselFrameMatrix).mulVecLin

/-- The vectors of `M F_{<j}` are the vectors `M f x` with coefficients `x` vanishing from the
index `j` on. -/
theorem mem_besselFlagSpan {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {j : ℕ}
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselFlagSpan M j ↔ ∃ x : Fin (ϱ + 1) → K,
      (∀ a : Fin (ϱ + 1), j ≤ (a : ℕ) → x a = 0) ∧ M *ᵥ (besselFrameMatrix *ᵥ x) = y := by
  simp [besselFlagSpan, Submodule.mem_pi]

/-- The isotropic space `M A`, where `A = ⟨e₀, …, e_{ϱ-1}⟩`: the flag space of the first `ϱ`
frame vectors. -/
abbrev besselIsotropicSpan (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Submodule K (BesselIndex ϱ κ → K) :=
  besselFlagSpan M ϱ

/-- The vectors of `M A` are the vectors `M f x` whose coefficient at `z` vanishes. -/
theorem mem_besselIsotropicSpan {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselIsotropicSpan M ↔ ∃ x : Fin (ϱ + 1) → K,
      x (Fin.last ϱ) = 0 ∧ M *ᵥ (besselFrameMatrix *ᵥ x) = y := by
  have h (x : Fin (ϱ + 1) → K) :
      (∀ a : Fin (ϱ + 1), ϱ ≤ (a : ℕ) → x a = 0) ↔ x (Fin.last ϱ) = 0 :=
    ⟨fun h ↦ h _ le_rfl, fun h a ha ↦ by
      rwa [show a = Fin.last ϱ from Fin.ext (le_antisymm (Fin.is_le a) ha)]⟩
  simp only [mem_besselFlagSpan, h]

/-- The common isotropic space `I_γ = A ∩ γ A`. -/
def besselCommonIsotropic (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Submodule K (BesselIndex ϱ κ → K) :=
  besselIsotropicSpan 1 ⊓ besselIsotropicSpan γ

/-- `I_γ` lies in `A`. -/
theorem besselCommonIsotropic_le_one (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselCommonIsotropic γ ≤ besselIsotropicSpan 1 :=
  inf_le_left

/-- `I_γ` lies in `γ A`. -/
theorem besselCommonIsotropic_le (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselCommonIsotropic γ ≤ besselIsotropicSpan γ :=
  inf_le_right

/-- The coefficient vectors vanishing from the index `j` on form a space of dimension
`min (ϱ + 1) j`. -/
private theorem finrank_pi_bot (j : ℕ) :
    finrank K (Submodule.pi {a : Fin (ϱ + 1) | j ≤ (a : ℕ)} fun _ ↦ (⊥ : Submodule K K)) =
      min (ϱ + 1) j := by
  classical
  let r := LinearMap.funLeft K K (Subtype.val : {a : Fin (ϱ + 1) // j ≤ (a : ℕ)} → Fin (ϱ + 1))
  have hker : Submodule.pi {a : Fin (ϱ + 1) | j ≤ (a : ℕ)} (fun _ ↦ (⊥ : Submodule K K)) =
      LinearMap.ker r := by
    ext x
    simp [Submodule.mem_pi, r, funext_iff, LinearMap.funLeft_apply]
  have hrange : LinearMap.range r = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective)
  have hcard : Fintype.card {a : Fin (ϱ + 1) // j ≤ (a : ℕ)} = ϱ + 1 - min (ϱ + 1) j := by
    rw [Fintype.card_subtype, ← Fin.card_filter_val_lt (n := ϱ + 1) (m := j)]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a : Fin (ϱ + 1) ↦ (a : ℕ) < j)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at this
    omega
  have h := LinearMap.finrank_range_add_finrank_ker r
  rw [hrange, finrank_top, finrank_fintype_fun_eq_card, hcard, finrank_fintype_fun_eq_card,
    Fintype.card_fin, ← hker] at h
  omega

/-- For invertible `M`, the flag space `M F_{<j}` has dimension `j` when `j ≤ ϱ + 1`. -/
theorem finrank_besselFlagSpan {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hM : IsUnit M) {j : ℕ} (hj : j ≤ ϱ + 1) : finrank K (besselFlagSpan M j) = j := by
  have hinj : Function.Injective (M * besselFrameMatrix (κ := κ) (K := K)).mulVecLin := by
    intro x y hxy
    simp only [mulVecLin_apply, ← mulVec_mulVec] at hxy
    have h := mulVec_injective_of_isUnit hM hxy
    funext b
    rw [← besselFrameMatrix_mulVec_apply_besselFrame (κ := κ) x b, h,
      besselFrameMatrix_mulVec_apply_besselFrame]
  rw [besselFlagSpan, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_pi_bot,
    min_eq_right hj]

/-- Restricting the columns of `M` to the frame indices is multiplying by the frame matrix. -/
theorem submatrix_besselFrame_mulVec (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
    (x : Fin (ϱ + 1) → K) :
    M.submatrix id besselFrame *ᵥ x = M *ᵥ (besselFrameMatrix *ᵥ x) := by
  rw [mulVec_mulVec, besselFrameMatrix_eq_submatrix, mul_submatrix_one]
  rfl

/-- For `g` invertible, `y ∈ g F_{<j}` exactly when `g⁻¹ y ∈ F_{<j}`. -/
theorem mem_besselFlagSpan_iff_inv_mulVec (g : GL (BesselIndex ϱ κ) K) {j : ℕ}
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselFlagSpan (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) j ↔
      ((g⁻¹ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
        besselFlagSpan 1 j := by
  simp only [mem_besselFlagSpan, one_mulVec]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  · rw [h, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

/-- The flag spaces increase with `j`. -/
theorem besselFlagSpan_mono (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) {j j' : ℕ}
    (hjj' : j ≤ j') : besselFlagSpan M j ≤ besselFlagSpan M j' := fun y hy ↦ by
  obtain ⟨x, hx, rfl⟩ := mem_besselFlagSpan.1 hy
  exact mem_besselFlagSpan.2 ⟨x, fun a ha ↦ hx a (hjj'.trans ha), rfl⟩

/-- The flag space `M F_{<0}` is `⊥`. -/
@[simp]
theorem besselFlagSpan_zero (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselFlagSpan M 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_besselFlagSpan.1 hy
  rw [show x = 0 from funext fun a ↦ hx a (Nat.zero_le _), mulVec_zero, mulVec_zero]

/-- Let `I ≤ M A` and `j ≤ ϱ`, and suppose that `I` contains vectors `M f x'` with any given
coefficients at the indices from `j` on, the last one being `0`. Then `M A = M F_{<j} + I`. -/
theorem besselFlagSpan_sup_eq_besselIsotropicSpan
    {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {j : ℕ}
    {I : Submodule K (BesselIndex ϱ κ → K)} (hj : j ≤ ϱ) (hI : I ≤ besselIsotropicSpan M)
    (hcoeff : ∀ x : Fin (ϱ + 1) → K, x (Fin.last ϱ) = 0 → ∃ x' : Fin (ϱ + 1) → K,
      (∀ a : Fin (ϱ + 1), j ≤ (a : ℕ) → x' a = x a) ∧ M *ᵥ (besselFrameMatrix *ᵥ x') ∈ I) :
    besselFlagSpan M j ⊔ I = besselIsotropicSpan M := by
  refine le_antisymm (sup_le (fun w hw ↦ ?_) hI) fun w hw ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := mem_besselFlagSpan.1 hw
    exact mem_besselIsotropicSpan.2 ⟨x, hx _ hj, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_besselIsotropicSpan.1 hw
    obtain ⟨x', hx', hmem⟩ := hcoeff x hx
    rw [← sub_add_cancel x x', mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup
      (mem_besselFlagSpan.2 ⟨x - x', fun a ha ↦ sub_eq_zero.2 (hx' a ha).symm, rfl⟩) hmem

/-- For invertible `γ`, we have `A = γ A` exactly when `I_γ = A ∩ γ A` has dimension `ϱ`. -/
theorem besselIsotropicSpan_one_eq_iff_finrank {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : IsUnit γ) :
    besselIsotropicSpan 1 = besselIsotropicSpan γ ↔ finrank K (besselCommonIsotropic γ) = ϱ := by
  have hone : finrank K (besselIsotropicSpan (1 : Matrix (BesselIndex ϱ κ) _ K)) = ϱ :=
    finrank_besselFlagSpan isUnit_one (Nat.le_succ ϱ)
  have hγ' : finrank K (besselIsotropicSpan γ) = ϱ := finrank_besselFlagSpan hγ (Nat.le_succ ϱ)
  refine ⟨fun h ↦ by rw [besselCommonIsotropic, ← h, inf_idem, hone], fun h ↦ ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq (besselCommonIsotropic_le_one γ)
    (h.trans hone.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq (besselCommonIsotropic_le γ) (h.trans hγ'.symm))

end Flags

section Pairs

variable [StarRing K] {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- An isometry of the split form of `diag(1, -N)`, `N ≠ 0`, is invertible. -/
theorem isUnit_of_conjTranspose_mul_splitGram_mul_eq (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) : IsUnit γ := by
  have hJ := (Matrix.isUnit_iff_isUnit_det _).1
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) hN.isUnit))
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse
    (B := (splitGram ϱ (middleGram N))⁻¹ * γᴴ * splitGram ϱ (middleGram (κ := κ) N)) ?_)
  rw [Matrix.mul_assoc (_ * γᴴ), Matrix.mul_assoc, ← Matrix.mul_assoc γᴴ, hγ,
    Matrix.nonsing_inv_mul _ hJ]

/-- The coefficients at `z` and `γ z` of a common vector `f x = γ f y` have the same norm. -/
theorem mul_star_last_eq_of_besselFrameMatrix_mulVec_eq (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {x y : Fin (ϱ + 1) → K} (hxy : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y)) :
    x (Fin.last ϱ) * star (x (Fin.last ϱ)) = y (Fin.last ϱ) * star (y (Fin.last ϱ)) := by
  have hform (w : Fin (ϱ + 1) → K) :
      star (besselFrameMatrix (κ := κ) *ᵥ w) ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ
        besselFrameMatrix *ᵥ w = -(star (w (Fin.last ϱ)) * N * w (Fin.last ϱ)) := by
    rw [besselFrameMatrix_eq_submatrix]
    exact star_mulVec_dotProduct_splitGram_mulVec_besselFrame w
  have h := Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec γ (splitGram ϱ (middleGram N)) γ
    (besselFrameMatrix *ᵥ y) (besselFrameMatrix *ᵥ y)
  rw [hγ, ← hxy, hform, hform] at h
  have h' : N * (x (Fin.last ϱ) * star (x (Fin.last ϱ))) =
      N * (y (Fin.last ϱ) * star (y (Fin.last ϱ))) := by
    linear_combination h
  exact mul_left_cancel₀ hN h'

/-- A common vector `f x = γ f x'` of `A + ⟨z⟩` and `γ (A + ⟨z⟩)` lies in `I_γ = A ∩ γ A` as soon
as one of its coefficients at `z` and `γ z` vanishes, since these have the same norm. -/
theorem besselFrameMatrix_mulVec_mem_besselCommonIsotropic (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {x x' : Fin (ϱ + 1) → K} (hxx' : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ x'))
    (hlast : x (Fin.last ϱ) = 0 ∨ x' (Fin.last ϱ) = 0) :
    besselFrameMatrix *ᵥ x ∈ besselCommonIsotropic γ := by
  have hnorm := mul_star_last_eq_of_besselFrameMatrix_mulVec_eq hN hγ hxx'
  obtain ⟨hx, hx'⟩ : x (Fin.last ϱ) = 0 ∧ x' (Fin.last ϱ) = 0 := by
    obtain h | h := hlast <;> simp_all
  exact ⟨mem_besselIsotropicSpan.2 ⟨x, hx, one_mulVec _⟩,
    mem_besselIsotropicSpan.2 ⟨x', hx', hxx'.symm⟩⟩

/-- If norm-one pairs occur for `γ` from `j`, then for every `v` a combination `x` of the frame
`f` equals a combination `x'` of `γ f`, where `x` agrees with `v` at the indices from `j` on. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_and_apply_eq_left {j : ℕ}
    (hγ : BesselNormOnePairOccursFrom j γ) (v : Fin (ϱ + 1) → K) :
    ∃ x x' : Fin (ϱ + 1) → K, besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ x') ∧
      ∀ a : Fin (ϱ + 1), j ≤ a → x a = v a := by
  suffices h : ∀ k : Fin (ϱ + 2), ∃ x x' : Fin (ϱ + 1) → K,
      besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ x') ∧
      ∀ a : Fin (ϱ + 1), k ≤ a.castSucc → j ≤ a → x a = v a by
    obtain ⟨x, x', hxx', h⟩ := h 0
    exact ⟨x, x', hxx', fun a ha ↦ h a (Fin.zero_le _) ha⟩
  intro k
  induction k using Fin.reverseInduction with
  | last => exact ⟨0, 0, by simp, fun a ha ↦ absurd ha (not_le.2 a.castSucc_lt_last)⟩
  | cast k ih =>
    obtain ⟨x, x', hxx', h⟩ := ih
    by_cases hk : j ≤ k
    · obtain ⟨X, X', hXX', hXk, -, habove⟩ := hγ.exists_mulVec_eq hk
      rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hXX'
      set c := (v k - x k) * star (X k)
      refine ⟨x + c • X, x' + c • X',
        by simp only [mulVec_add, mulVec_smul, hxx', hXX'], fun a hka ha ↦ ?_⟩
      obtain rfl | hlt := eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.1 hka)
      · simp [c, mul_assoc, mul_comm (star _), hXk]
      · simp [h a (Fin.succ_le_castSucc_iff.2 hlt) ha, (habove a hlt).1]
    · refine ⟨x, x', hxx', fun a hka ha ↦ h a (Fin.succ_le_castSucc_iff.2 ?_) ha⟩
      refine lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.1 hka) ?_
      rintro rfl
      exact hk ha

/-- If norm-one pairs occur for `γ` from `j ≤ ϱ`, then `γ A = γ F_{<j} + I_γ`. -/
theorem BesselNormOnePairOccursFrom.besselFlagSpan_sup_besselCommonIsotropic (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) {j : ℕ}
    (hocc : BesselNormOnePairOccursFrom j γ) (hj : j ≤ ϱ) :
    besselFlagSpan γ j ⊔ besselCommonIsotropic γ = besselIsotropicSpan γ := by
  refine besselFlagSpan_sup_eq_besselIsotropicSpan hj (besselCommonIsotropic_le γ)
    fun v hv ↦ ?_
  obtain ⟨x, x', hxx', hx'⟩ := hocc.exists_mulVec_eq_and_apply_eq v
  rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hxx'
  refine ⟨x', hx', ?_⟩
  rw [← hxx']
  exact besselFrameMatrix_mulVec_mem_besselCommonIsotropic hN hγ hxx'
    (.inr ((hx' _ hj).trans hv))

/-- If norm-one pairs occur for `γ` from `j ≤ ϱ`, then `A = F_{<j} + I_γ`. -/
theorem BesselNormOnePairOccursFrom.besselFlagSpan_one_sup_besselCommonIsotropic (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) {j : ℕ}
    (hocc : BesselNormOnePairOccursFrom j γ) (hj : j ≤ ϱ) :
    besselFlagSpan 1 j ⊔ besselCommonIsotropic γ = besselIsotropicSpan 1 := by
  refine besselFlagSpan_sup_eq_besselIsotropicSpan hj (besselCommonIsotropic_le_one γ)
    fun v hv ↦ ?_
  obtain ⟨x, x', hxx', hx⟩ := hocc.exists_mulVec_eq_and_apply_eq_left v
  refine ⟨x, hx, ?_⟩
  rw [one_mulVec]
  exact besselFrameMatrix_mulVec_mem_besselCommonIsotropic hN hγ hxx'
    (.inl ((hx _ hj).trans hv))

/-- If norm-one pairs occur for `γ` from some `j ≤ ϱ`, the frame discriminant of `γ` vanishes: the
shared vector at `z` is a nonzero vector in both frame spans. -/
theorem BesselNormOnePairOccursFrom.besselFrameDiscriminant_eq_zero (hN : N ≠ 0)
    (hNs : star N = N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) {j : ℕ}
    (hocc : BesselNormOnePairOccursFrom j γ) (hj : j ≤ ϱ) : besselFrameDiscriminant N γ = 0 := by
  by_contra hdisc
  obtain ⟨x, x', hxx', -, hx', -⟩ := hocc.exists_mulVec_eq (b := Fin.last ϱ) (by simpa using hj)
  rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hxx'
  have hne : γ *ᵥ (besselFrameMatrix *ᵥ x') ≠ 0 := by
    intro h
    have h0 := congr_fun (mulVec_injective_of_isUnit
      (isUnit_of_conjTranspose_mul_splitGram_mul_eq hN hγ) (h.trans (mulVec_zero γ).symm))
      (besselFrame (Fin.last ϱ))
    rw [besselFrameMatrix_mulVec_apply_besselFrame, hx'] at h0
    exact one_ne_zero h0
  exact hne (Submodule.disjoint_def.1 (disjoint_range_besselFrameMatrix γ
    ((det_besselFramePairGram_ne_zero_iff hNs hγ).2 hdisc)) _ ⟨x, hxx'⟩
      ⟨x', by rw [mulVecLin_apply, ← mulVec_mulVec]⟩)

end Pairs

section Unipotent

variable [StarRing K] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}
  {u u' : unitaryGroupOf (splitGram ϱ T)} {y : BesselIndex ϱ κ → K}

omit [Fintype κ] [StarRing K] in
/-- A combination of the first `ϱ` frame vectors is a combination of the frame with last
coefficient `0`. -/
private theorem submatrix_castSucc_mulVec (w : Fin ϱ → K) :
    (besselFrameMatrix (κ := κ) (K := K)).submatrix id Fin.castSucc *ᵥ w =
      besselFrameMatrix *ᵥ Fin.snoc w 0 := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- An element `u` of the unipotent group maps `A` into itself. -/
theorem mulVec_mem_besselIsotropicSpan_one (hu : u ∈ besselU ϱ T)
    (hy : y ∈ besselIsotropicSpan 1) :
    ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
      besselIsotropicSpan 1 := by
  obtain ⟨x, hx, rfl⟩ := mem_besselIsotropicSpan.1 hy
  obtain ⟨M, -, hM, -⟩ := lowersFlag_iff.1 (lowersFlag_besselFrameMatrix_of_mem_besselU hu)
  refine mem_besselIsotropicSpan.2 ⟨x + Fin.snoc (M *ᵥ x) 0, by simp [hx], ?_⟩
  rw [one_mulVec, one_mulVec, mulVec_add, ← submatrix_castSucc_mulVec, mulVec_mulVec, ← hM,
    ← mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]

/-- An element `u` of the unipotent group preserves `A`: `u y ∈ A` exactly when `y ∈ A`. -/
theorem mulVec_mem_besselIsotropicSpan_one_iff (hu : u ∈ besselU ϱ T) :
    ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
      besselIsotropicSpan 1 ↔ y ∈ besselIsotropicSpan 1 := by
  refine ⟨fun h ↦ ?_, mulVec_mem_besselIsotropicSpan_one hu⟩
  simpa [mulVec_mulVec] using mulVec_mem_besselIsotropicSpan_one (inv_mem hu) h

/-- For `u, u'` in the unipotent group, `I_{u γ u'} = u I_γ`. -/
theorem besselCommonIsotropic_besselU_mul (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
    (γ : unitaryGroupOf (splitGram ϱ T)) :
    besselCommonIsotropic (((u * γ * u' : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) =
      (besselCommonIsotropic (((γ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))).map
          ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).mulVecLin
      := by
  have hmem (g : unitaryGroupOf (splitGram ϱ T)) (z : BesselIndex ϱ κ → K) :
      z ∈ besselIsotropicSpan ((g : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
        (((g⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ z ∈ besselIsotropicSpan 1 :=
    mem_besselFlagSpan_iff_inv_mulVec _
  ext y
  have hinv : ((((u * γ * u')⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) K) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y =
      (((u'⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ
      ((((γ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ
      ((((u⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y)) := by
    simp [mulVec_mulVec]
  have h : y ∈ besselCommonIsotropic (((u * γ * u' : unitaryGroupOf (splitGram ϱ T)) :
      GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      (((u⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
        besselCommonIsotropic ((γ : GL (BesselIndex ϱ κ) K) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) := by
    rw [besselCommonIsotropic, besselCommonIsotropic, Submodule.mem_inf, Submodule.mem_inf, hmem,
      hmem, hinv, mulVec_mem_besselIsotropicSpan_one_iff (inv_mem hu'),
      ← mulVec_mem_besselIsotropicSpan_one_iff (y := y) (inv_mem hu)]
  rw [Submodule.mem_map]
  refine h.trans ⟨fun h ↦ ⟨_, h, by simp [mulVec_mulVec]⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  simpa [mulVec_mulVec] using ht

/-- For `u, u'` in the unipotent group, `I_{u γ u'}` and `I_γ` have the same dimension. -/
theorem finrank_besselCommonIsotropic_besselU_mul (hu : u ∈ besselU ϱ T)
    (hu' : u' ∈ besselU ϱ T) (γ : unitaryGroupOf (splitGram ϱ T)) :
    finrank K (besselCommonIsotropic (((u * γ * u' : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) =
      finrank K (besselCommonIsotropic (((γ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))) := by
  rw [besselCommonIsotropic_besselU_mul hu hu']
  exact (Submodule.equivMapOfInjective _
    (mulVec_injective_of_isUnit (u : GL (BesselIndex ϱ κ) K).isUnit) _).finrank_eq.symm

end Unipotent

end TauCeti
