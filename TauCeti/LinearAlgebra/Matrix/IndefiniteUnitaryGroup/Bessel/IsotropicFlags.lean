/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition
public import TauCeti.LinearAlgebra.Span.Flag
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Isotropic flags of Bessel translates

Let `f = (e₀, …, e_{ϱ-1}, z)` be the standard Bessel frame (`TauCeti.besselFrameMatrix`), so that
`A = ⟨e₀, …, e_{ϱ-1}⟩` is isotropic and `z` has norm `-N` for the split form `J` of
`diag(1_κ, -N)`. For a matrix `M` and `j ≤ ϱ + 1` let `M F_{<j}` be the span of `M e₀, …, M e_{j-1}`
(with `M e_ϱ = M z`). For `N ≠ 0` and an isometry `γ` of `J` this file studies the common
isotropic space `I_γ = A ∩ γ A`:

* the flag spaces have dimension `j` for invertible `M`, and the unipotent Bessel group preserves
  each `F_{<j}`;
* if norm-one pairs occur for `γ` from `j ≤ ϱ` (`TauCeti.BesselNormOnePairOccursFrom`), then
  `γ A = γ F_{<j} + I_γ` and `A = F_{<j} + I_γ`, and, if also `star N = N`, the frame
  discriminant of `γ` vanishes;
* `A = γ A` exactly when `dim I_γ = ϱ`;
* for `u, u'` in the unipotent Bessel group, `I_{u γ u'} = u I_γ`, so `dim I_γ` is constant on the
  double cosets of the unipotent Bessel group.

## Main definitions and results

* `TauCeti.besselFlagSpan`, `TauCeti.besselIsotropicSpan`, `TauCeti.besselCommonIsotropic`: the
  spaces `M F_{<j}` (the flag `TauCeti.spanFlag` of the columns of `M f`), `M A` and `I_γ`.
* `TauCeti.mem_besselFlagSpan`, `TauCeti.finrank_besselFlagSpan`: the vectors of `M F_{<j}` and
  `dim M F_{<j} = j`; `TauCeti.mem_besselCommonIsotropic`: the vectors of `I_γ`.
* `TauCeti.mulVec_mem_besselFlagSpan_one_iff`: the unipotent Bessel group preserves `F_{<j}`.
* `TauCeti.BesselNormOnePairOccursFrom.besselFlagSpan_sup_besselCommonIsotropic`,
  `TauCeti.BesselNormOnePairOccursFrom.besselFlagSpan_one_sup_besselCommonIsotropic`.
* `TauCeti.BesselNormOnePairOccursFrom.besselFrameDiscriminant_eq_zero`.
* `TauCeti.besselIsotropicSpan_one_eq_iff_finrank`.
* `TauCeti.besselCommonIsotropic_mul_mul_of_mem_besselU`,
  `TauCeti.finrank_besselCommonIsotropic_mul_mul_of_mem_besselU`.

## References

* Adapted from `New.Filling.flagSpan`, `New.Filling.isotropicSpan`, `New.Filling.commonIsotropic`
  and the lemmas about them in the Riemann Hypothesis project of the Lean community
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`,
  file `src/New/Spanning/Unfolding/TermStructure.lean`), which descends from
  https://github.com/lsernau/grh-lean, stated here for matrices over a field
  with involution instead of the rational points of the filling data.
-/

public section

open Matrix Module

namespace TauCeti

variable {K : Type*} [Field K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section Flags

/-- The flag space `M F_{<j}`: the span of the images under `M` of the first `j` vectors of the
frame `f = (e₀, …, e_{ϱ-1}, z)`, that is, of the first `j` columns of `M f`. -/
abbrev besselFlagSpan (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (j : ℕ) :
    Submodule K (BesselIndex ϱ κ → K) :=
  spanFlag K (M * besselFrameMatrix).col j

/-- The vectors of `M F_{<j}` are the vectors `M f x` with coefficients `x` vanishing from the
index `j` on. -/
theorem mem_besselFlagSpan {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {j : ℕ}
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselFlagSpan M j ↔ ∃ x : Fin (ϱ + 1) → K,
      (∀ a : Fin (ϱ + 1), j ≤ (a : ℕ) → x a = 0) ∧ M *ᵥ (besselFrameMatrix *ᵥ x) = y := by
  classical
  have hsum (x : Fin (ϱ + 1) → K) :
      M *ᵥ (besselFrameMatrix *ᵥ x) = ∑ a, x a • (M * besselFrameMatrix).col a := by
    rw [mulVec_mulVec]
    ext i
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs : {a : Fin (ϱ + 1) | (a : ℕ) < j} =
      ↑(Finset.univ.filter fun a : Fin (ϱ + 1) ↦ (a : ℕ) < j) := by
    simp
  rw [besselFlagSpan, spanFlag_def, hs, Submodule.mem_span_image_finset_iff_exists_fun']
  simp only [hsum]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun a ↦ if (a : ℕ) < j then c a else 0, fun a ha ↦ by simp [not_lt.2 ha], ?_⟩
    simp [Finset.sum_filter, ite_smul]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_⟩
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rfl
    · simp [hx a (not_lt.1 ha)]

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

/-- `I_γ` is the intersection `A ⊓ γ A`. -/
theorem besselCommonIsotropic_def (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselCommonIsotropic γ = besselIsotropicSpan 1 ⊓ besselIsotropicSpan γ :=
  (rfl)

/-- The vectors of `I_γ` are those of both `A` and `γ A`. -/
@[simp]
theorem mem_besselCommonIsotropic {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselCommonIsotropic γ ↔ y ∈ besselIsotropicSpan 1 ∧ y ∈ besselIsotropicSpan γ := by
  rw [besselCommonIsotropic_def, Submodule.mem_inf]

/-- `I_γ` lies in `A`. -/
theorem besselCommonIsotropic_le_besselIsotropicSpan_one
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselCommonIsotropic γ ≤ besselIsotropicSpan 1 :=
  fun _ hy ↦ (mem_besselCommonIsotropic.1 hy).1

/-- `I_γ` lies in `γ A`. -/
theorem besselCommonIsotropic_le_besselIsotropicSpan
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselCommonIsotropic γ ≤ besselIsotropicSpan γ :=
  fun _ hy ↦ (mem_besselCommonIsotropic.1 hy).2

/-- For invertible `M`, the combinations `M f x` of the frame determine their coefficients. -/
private theorem mulVec_besselFrameMatrix_injective
    {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (hM : IsUnit M) :
    Function.Injective fun x : Fin (ϱ + 1) → K ↦ M *ᵥ (besselFrameMatrix *ᵥ x) := by
  intro x y hxy
  have h := mulVec_injective_of_isUnit hM hxy
  funext b
  rw [← besselFrameMatrix_mulVec_apply_besselFrame (κ := κ) x b, h,
    besselFrameMatrix_mulVec_apply_besselFrame]

/-- For invertible `M`, the flag space `M F_{<j}` has dimension `j` when `j ≤ ϱ + 1`. -/
theorem finrank_besselFlagSpan {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hM : IsUnit M) {j : ℕ} (hj : j ≤ ϱ + 1) : finrank K (besselFlagSpan M j) = j := by
  have hinj : Function.Injective (M * besselFrameMatrix (κ := κ) (K := K)).mulVec := by
    intro x y hxy
    simp only [← mulVec_mulVec] at hxy
    exact mulVec_besselFrameMatrix_injective hM hxy
  exact (mulVec_injective_iff.1 hinj).finrank_spanFlag hj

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
  refine ⟨fun h ↦ by rw [besselCommonIsotropic_def, ← h, inf_idem, hone], fun h ↦ ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq (besselCommonIsotropic_le_besselIsotropicSpan_one γ)
    (h.trans hone.symm)).symm.trans (Submodule.eq_of_le_of_finrank_eq
      (besselCommonIsotropic_le_besselIsotropicSpan γ) (h.trans hγ'.symm))

end Flags

section Pairs

variable [StarRing K] {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- A common vector `f x = γ f x'` of `A + ⟨z⟩` and `γ (A + ⟨z⟩)` lies in `I_γ = A ∩ γ A` as soon
as one of its coefficients at `z` and `γ z` vanishes. -/
theorem besselFrameMatrix_mulVec_mem_besselCommonIsotropic (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {x x' : Fin (ϱ + 1) → K} (hxx' : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ x'))
    (hlast : x (Fin.last ϱ) = 0 ∨ x' (Fin.last ϱ) = 0) :
    besselFrameMatrix *ᵥ x ∈ besselCommonIsotropic γ := by
  -- The two coefficients have the same norm.
  have hnorm := mul_star_last_eq_of_besselFrame_mulVec_eq hN hγ (by
    simpa only [besselFrameMatrix_eq_submatrix, Equiv.coe_refl] using hxx')
  obtain ⟨hx, hx'⟩ : x (Fin.last ϱ) = 0 ∧ x' (Fin.last ϱ) = 0 := by
    obtain h | h := hlast <;> simp_all
  exact mem_besselCommonIsotropic.2 ⟨mem_besselIsotropicSpan.2 ⟨x, hx, one_mulVec _⟩,
    mem_besselIsotropicSpan.2 ⟨x', hx', hxx'.symm⟩⟩

/-- If norm-one pairs occur for `γ` from `j ≤ ϱ`, then `γ A = γ F_{<j} + I_γ`. -/
theorem BesselNormOnePairOccursFrom.besselFlagSpan_sup_besselCommonIsotropic (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) {j : ℕ}
    (hocc : BesselNormOnePairOccursFrom j γ) (hj : j ≤ ϱ) :
    besselFlagSpan γ j ⊔ besselCommonIsotropic γ = besselIsotropicSpan γ := by
  refine besselFlagSpan_sup_eq_besselIsotropicSpan hj
    (besselCommonIsotropic_le_besselIsotropicSpan γ) fun v hv ↦ ?_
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
  refine besselFlagSpan_sup_eq_besselIsotropicSpan hj
    (besselCommonIsotropic_le_besselIsotropicSpan_one γ) fun v hv ↦ ?_
  obtain ⟨x, x', hxx', hx⟩ := hocc.exists_mulVec_eq_and_apply_eq_left v
  rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hxx'
  refine ⟨x, hx, ?_⟩
  rw [one_mulVec]
  exact besselFrameMatrix_mulVec_mem_besselCommonIsotropic hN hγ hxx'
    (.inl ((hx _ hj).trans hv))

/-- If norm-one pairs occur for `γ` from some `j ≤ ϱ`, the frame discriminant of `γ` vanishes. -/
theorem BesselNormOnePairOccursFrom.besselFrameDiscriminant_eq_zero (hN : N ≠ 0)
    (hNs : star N = N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) {j : ℕ}
    (hocc : BesselNormOnePairOccursFrom j γ) (hj : j ≤ ϱ) : besselFrameDiscriminant N γ = 0 := by
  -- The shared vector at `z` is a nonzero vector in both frame spans.
  by_contra hdisc
  obtain ⟨x, x', hxx', -, hx', -⟩ := hocc.exists_mulVec_eq (b := Fin.last ϱ) (by simpa using hj)
  rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hxx'
  have hne : γ *ᵥ (besselFrameMatrix *ᵥ x') ≠ 0 := by
    intro h
    have h0 : x' = 0 := mulVec_besselFrameMatrix_injective
      (isUnit_of_conjTranspose_mul_mul_eq (isUnit_splitGram ϱ (isUnit_middleGram hN.isUnit)) hγ)
      (by simpa using h)
    simp [h0] at hx'
  exact hne (Submodule.disjoint_def.1 (disjoint_range_besselFrameMatrix γ
    ((det_besselFramePairGram_ne_zero_iff hNs hγ).2 hdisc)) _ ⟨x, hxx'⟩
      ⟨x', by rw [mulVecLin_apply, ← mulVec_mulVec]⟩)

end Pairs

section Unipotent

variable [StarRing K] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}
  {u u' : unitaryGroupOf (splitGram ϱ T)} {y : BesselIndex ϱ κ → K}

/-- An element `u` of the unipotent group maps each flag space `F_{<j}` into itself. -/
theorem mulVec_mem_besselFlagSpan_one (hu : u ∈ besselU ϱ T) {j : ℕ}
    (hy : y ∈ besselFlagSpan 1 j) :
    ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
      besselFlagSpan 1 j := by
  obtain ⟨x, hx, rfl⟩ := mem_besselFlagSpan.1 hy
  -- `u - 1` maps `f x` to `f' (M x)`, `f'` the first `ϱ` frame vectors and `M` strictly upper
  -- triangular, so `M x` vanishes from `j` on as `x` does.
  obtain ⟨M, hM0, hM, -⟩ := lowersFlag_iff.1 (lowersFlag_besselFrameMatrix_of_mem_besselU hu)
  refine mem_besselFlagSpan.2 ⟨x + Fin.snoc (M *ᵥ x) 0, fun a ha ↦ ?_, ?_⟩
  · rw [Pi.add_apply, hx a ha, zero_add]
    induction a using Fin.lastCases with
    | last => simp
    | cast a =>
      have ha' : j ≤ (a : ℕ) := by simpa using ha
      simp only [Fin.snoc_castSucc, mulVec, dotProduct]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : (b : ℕ) ≤ a
      · rw [hM0 a b hb, zero_mul]
      · rw [hx b (by omega), mul_zero]
  · rw [one_mulVec, one_mulVec, mulVec_add, mulVec_snoc_zero, mulVec_mulVec, ← hM,
      ← mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]

/-- An element `u` of the unipotent group preserves each flag space `F_{<j}`: `u y ∈ F_{<j}`
exactly when `y ∈ F_{<j}`. -/
theorem mulVec_mem_besselFlagSpan_one_iff (hu : u ∈ besselU ϱ T) {j : ℕ} :
    ((u : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
      besselFlagSpan 1 j ↔ y ∈ besselFlagSpan 1 j := by
  refine ⟨fun h ↦ ?_, mulVec_mem_besselFlagSpan_one hu⟩
  simpa [mulVec_mulVec] using mulVec_mem_besselFlagSpan_one (inv_mem hu) h

/-- For `u, u'` in the unipotent group, `I_{u γ u'} = u I_γ`. -/
theorem besselCommonIsotropic_mul_mul_of_mem_besselU (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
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
    by rw [InvMemClass.coe_inv]; exact mem_besselFlagSpan_iff_inv_mulVec _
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
    rw [mem_besselCommonIsotropic, mem_besselCommonIsotropic, hmem, hmem, hinv,
      mulVec_mem_besselFlagSpan_one_iff (inv_mem hu'),
      ← mulVec_mem_besselFlagSpan_one_iff (y := y) (inv_mem hu)]
  rw [Submodule.mem_map]
  refine h.trans ⟨fun h ↦ ⟨_, h, by simp [mulVec_mulVec]⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  simpa [mulVec_mulVec] using ht

/-- For `u, u'` in the unipotent group, `I_{u γ u'}` and `I_γ` have the same dimension. -/
theorem finrank_besselCommonIsotropic_mul_mul_of_mem_besselU (hu : u ∈ besselU ϱ T)
    (hu' : u' ∈ besselU ϱ T) (γ : unitaryGroupOf (splitGram ϱ T)) :
    finrank K (besselCommonIsotropic (((u * γ * u' : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) =
      finrank K (besselCommonIsotropic (((γ : GL (BesselIndex ϱ κ) K) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))) := by
  rw [besselCommonIsotropic_mul_mul_of_mem_besselU hu hu']
  exact (Submodule.equivMapOfInjective _
    (mulVec_injective_of_isUnit (u : GL (BesselIndex ϱ κ) K).isUnit) _).finrank_eq.symm

end Unipotent

end TauCeti
