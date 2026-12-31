/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.CellRank
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
public import TauCeti.LinearAlgebra.Span.Flag
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Flags of Bessel translates and their common isotropic space

Let `f = (e₀, …, e_{ϱ-1}, z)` be the standard Bessel frame (`TauCeti.besselFrameMatrix`), so that
`A = ⟨e₀, …, e_{ϱ-1}⟩` is isotropic and `z` has norm `-N` for the split form `J` of
`diag(1_κ, -N)`. For a matrix `M` and `j ≤ ϱ + 1` let `M F_{<j}` be the span of `M e₀, …, M e_{j-1}`
(with `M e_ϱ = M z`). For `j ≤ ϱ` the space `F_{<j}` lies in `A`, so `M F_{<j}` is isotropic when
`M` preserves `J`; the last step `F_{<ϱ+1} = A + ⟨z⟩` is not isotropic for `N ≠ 0`. For a matrix
`γ` this file studies the space `I_γ = A ∩ γ A`, which is isotropic as a subspace of `A`:

* the flag spaces have dimension `j` when `M` acts injectively, and the Bessel subgroup `S`
  (`TauCeti.besselS`), which contains the unipotent Bessel group, preserves each `F_{<j}`;
* if norm-one pairs occur for `γ` from `j ≤ ϱ` (`TauCeti.BesselNormOnePairOccursFrom`), then
  `γ A = γ F_{<j} + I_γ` and `A = F_{<j} + I_γ`;
* for a left-regular `N` and an isometry `γ` of `J`, over a ring with a proper star, a common vector
  of `A + ⟨z⟩` and `γ (A + ⟨z⟩)` lies in `I_γ` as soon as one of its coefficients at `z` and `γ z`
  vanishes;
* for a left-regular `N` and an isometry `γ` of `J`, if the form of the positive middle coordinates
  is anisotropic, then `I_γ` is the space of the vectors orthogonal to `f` and `γ f` whose positive
  middle coordinates vanish;
* over a field, `A = γ A` exactly when `dim I_γ = ϱ`;
* for any matrix `γ` and `s, s' ∈ S`, `I_{s γ s'} = s I_γ`, so `dim I_γ` is constant on the double
  cosets of `S`, and in particular on those of the unipotent Bessel group.

## Main definitions and results

* `TauCeti.besselFlagSpan`, `TauCeti.besselIsotropicSpan`, `TauCeti.besselCommonIsotropic`: the
  spaces `M F_{<j}` (the flag `TauCeti.spanFlag` of the columns of `M f`), `M A` and `I_γ`.
* `TauCeti.mem_besselFlagSpan`, `TauCeti.finrank_besselFlagSpan`: the vectors of `M F_{<j}` and
  `dim M F_{<j} = j`; `TauCeti.mem_besselCommonIsotropic`: the vectors of `I_γ`.
* `TauCeti.besselIsotropicSpan_one_eq_splitIsotropicFrameSpan`: the space `A` is the span
  `TauCeti.splitIsotropicFrameSpan` of the hyperbolic vectors `e_a` that the links of isometries
  are defined with. `TauCeti.mem_besselIsotropicSpan_one` describes its vanishing coordinates.
* `TauCeti.map_ker_besselFramePerpToMiddle`: the kernel of the projection
  `TauCeti.besselFramePerpToMiddle` of the common orthogonal complement of `f` and `γ f`, viewed in
  the ambient module, is `I_γ`.
* `TauCeti.besselFlagSpan_mul`, `TauCeti.besselFlagSpan_eq_map`: `(M M') F_{<j}` is the image under
  `M` of `M' F_{<j}`, and `M F_{<j}` is the image of `F_{<j}`.
* `TauCeti.map_mulVecLin_besselFlagSpan_one_of_mem_besselS`,
  `TauCeti.mulVec_mem_besselFlagSpan_one_iff_of_mem_besselS`: the Bessel subgroup preserves
  `F_{<j}`.
* `TauCeti.BesselNormOnePairOccursFrom.besselFlagSpan_min_sup_besselCommonIsotropic` and
  `TauCeti.BesselNormOnePairOccursFrom.besselFlagSpan_one_sup_besselCommonIsotropic`.
* `TauCeti.linearIndependent_mkQ_besselSubframe_of_frameMinor_ne_zero`: over an integral domain,
  the first `min(ϱ, j)` and last translated frame columns are independent modulo `I_γ` if the
  leading minor of order `j` is nonzero and every kernel vector has last coordinate zero.
* `TauCeti.BesselNormOnePairOccursFrom.span_besselSubframe_sup_besselCommonIsotropic`: when
  norm-one pairs occur from `j`, those columns and `I_γ` generate the translated frame span.
* `TauCeti.BesselHasCellRank.exists_basis_besselSubframe_quotient`: over an integral domain, those
  columns give a basis of the translated frame span modulo `I_γ` at cell rank `j`.
* `TauCeti.besselIsotropicSpan_one_eq_iff_finrank_besselCommonIsotropic_eq`.
* `TauCeti.besselCommonIsotropic_mul_mul_of_mem_besselS`,
  `TauCeti.finrank_besselCommonIsotropic_mul_mul_of_mem_besselS`.

## References

* Adapted from `New.Filling.flagSpan`, `New.Filling.isotropicSpan`, `New.Filling.commonIsotropic`
  and the lemmas about them in the Riemann Hypothesis project of the Lean community
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`,
  file `src/New/Spanning/Unfolding/TermStructure.lean`), which descends from
  https://github.com/lsernau/grh-lean, stated here for matrices over a
  commutative ring instead of the rational points of the filling data.
* The kernel result is adapted from `New.Filling.ker_framePerpToX₀` in
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/TermStructure.lean`.
* The quotient basis follows `New.Filling.HasCellRank.linearIndependent_mkQ_frameImage_and_sup_eq`
  (`src/New/Spanning/RemainingTerms/Denominators.lean`) in the same source.
-/

public section

open Matrix Module

namespace TauCeti

variable {K : Type*} [CommRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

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
  rw [besselFlagSpan, mem_spanFlag_iff]
  simp only [mulVec_mulVec]
  simp only [mulVec_eq_sum, op_smul_eq_smul, col_def]

/-- The flag spaces of a product: `(M M') F_{<j}` is the image under `M` of `M' F_{<j}`. -/
theorem besselFlagSpan_mul (M M' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (j : ℕ) :
    besselFlagSpan (M * M') j = (besselFlagSpan M' j).map M.mulVecLin := by
  rw [besselFlagSpan, besselFlagSpan, map_spanFlag, Matrix.mul_assoc]
  exact congrArg (spanFlag K · j) (funext fun _ ↦ col_mul_eq_mulVec_col)

/-- The flag space `M F_{<j}` is the image under `M` of `F_{<j}`. -/
theorem besselFlagSpan_eq_map (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (j : ℕ) :
    besselFlagSpan M j = (besselFlagSpan 1 j).map M.mulVecLin := by
  rw [← besselFlagSpan_mul, Matrix.mul_one]

/-- The image `M A` of the standard isotropic space `A = ⟨e₀, …, e_{ϱ-1}⟩`, that is, the flag space
of the first `ϱ` frame vectors. It is isotropic when `M` preserves the split form. -/
abbrev besselIsotropicSpan (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    Submodule K (BesselIndex ϱ κ → K) :=
  besselFlagSpan M ϱ

/-- The vectors of `M A` are the vectors `M f x` whose coefficient at `z` vanishes. -/
theorem mem_besselIsotropicSpan {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    {y : BesselIndex ϱ κ → K} :
    y ∈ besselIsotropicSpan M ↔ ∃ x : Fin (ϱ + 1) → K,
      x (Fin.last ϱ) = 0 ∧ M *ᵥ (besselFrameMatrix *ᵥ x) = y := by
  have h (a : Fin (ϱ + 1)) : ϱ ≤ (a : ℕ) ↔ a = Fin.last ϱ := by
    rw [← Fin.last_le_iff, Fin.le_def, Fin.val_last]
  simp only [mem_besselFlagSpan, h, forall_eq]

/-- The standard isotropic space `A = ⟨e₀, …, e_{ϱ-1}⟩` is the space of the vectors whose middle
and last blocks vanish. -/
theorem besselIsotropicSpan_one_eq_splitIsotropicFrameSpan :
    besselIsotropicSpan (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) =
      splitIsotropicFrameSpan K ϱ (κ ⊕ Unit) := by
  ext y
  simp only [mem_besselIsotropicSpan, one_mulVec, mem_splitIsotropicFrameSpan_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ ((i | i) | i) <;> simp [hx]
  · intro hy
    refine ⟨Fin.snoc (fun a ↦ y (.inl a)) 0, by simp, ?_⟩
    ext (a | (i | i) | a) <;> simp [hy]

/-- A vector is in the standard isotropic span exactly when its `e*`, `z` and positive middle
coordinates vanish. -/
theorem mem_besselIsotropicSpan_one {y : BesselIndex ϱ κ → K} :
    y ∈ besselIsotropicSpan (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) ↔
      ((∀ a : Fin ϱ, y (.inr (.inr a)) = 0) ∧ y (BesselIndex.z ϱ κ) = 0) ∧
        ∀ i : κ, y (.inr (.inl (.inl i))) = 0 := by
  rw [besselIsotropicSpan_one_eq_splitIsotropicFrameSpan, mem_splitIsotropicFrameSpan_iff,
    Sum.forall, Sum.forall]
  exact ⟨fun ⟨⟨hm, hz⟩, he⟩ ↦ ⟨⟨he, hz ()⟩, hm⟩,
    fun ⟨⟨he, hz⟩, hm⟩ ↦ ⟨⟨hm, fun () ↦ hz⟩, he⟩⟩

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

/-- A common vector `f x = γ f x'` of the two frame spans whose coefficients at `z` and `γ z` both
vanish lies in `I_γ = A ∩ γ A`. -/
theorem besselFrameMatrix_mulVec_mem_besselCommonIsotropic_of_last_eq_zero
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} {x x' : Fin (ϱ + 1) → K}
    (hxx' : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ x'))
    (hx : x (Fin.last ϱ) = 0) (hx' : x' (Fin.last ϱ) = 0) :
    besselFrameMatrix *ᵥ x ∈ besselCommonIsotropic γ :=
  mem_besselCommonIsotropic.2 ⟨mem_besselIsotropicSpan.2 ⟨x, hx, one_mulVec _⟩,
    mem_besselIsotropicSpan.2 ⟨x', hx', hxx'.symm⟩⟩

/-- For a matrix `M` acting injectively, for instance an invertible one, the flag space `M F_{<j}`
has dimension `j` when `j ≤ ϱ + 1`. -/
theorem finrank_besselFlagSpan [Nontrivial K]
    {M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (hM : Function.Injective M.mulVec) {j : ℕ}
    (hj : j ≤ ϱ + 1) : finrank K (besselFlagSpan M j) = j :=
  (linearIndependent_col_mul_besselFrameMatrix hM).finrank_spanFlag hj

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

/-- Over a field, `A = γ A` exactly when `I_γ = A ∩ γ A` has dimension `ϱ`. -/
theorem besselIsotropicSpan_one_eq_iff_finrank_besselCommonIsotropic_eq {F : Type*} [Field F]
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) F} :
    besselIsotropicSpan 1 = besselIsotropicSpan γ ↔ finrank F (besselCommonIsotropic γ) = ϱ := by
  have hone : finrank F (besselIsotropicSpan (1 : Matrix (BesselIndex ϱ κ) _ F)) = ϱ :=
    finrank_besselFlagSpan (mulVec_injective_of_isUnit isUnit_one) (Nat.le_succ ϱ)
  -- `γ A` is the image of `A`, so its dimension is at most `ϱ`.
  have hle : finrank F (besselIsotropicSpan γ) ≤ ϱ := by
    rw [besselIsotropicSpan, besselFlagSpan_eq_map]
    exact (Submodule.finrank_map_le _ _).trans hone.le
  refine ⟨fun h ↦ by rw [besselCommonIsotropic_def, ← h, inf_idem, hone], fun h ↦ ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le (besselCommonIsotropic_le_besselIsotropicSpan_one γ)
    (hone.trans h.symm).le).symm.trans (Submodule.eq_of_le_of_finrank_le
      (besselCommonIsotropic_le_besselIsotropicSpan γ) (hle.trans h.ge))

/-- Over an integral domain, if the leading minor of order `j` is nonzero and every kernel
vector of the translated Bessel frame matrix has last coordinate zero, its first `min(ϱ, j)` and
last columns are linearly independent modulo the common isotropic span. -/
theorem linearIndependent_mkQ_besselSubframe_of_frameMinor_ne_zero [IsDomain K]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {j : Fin (ϱ + 2)}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : ∀ x, (γ * besselFrameMatrix) *ᵥ x = 0 → x (Fin.last ϱ) = 0)
    (hminor : frameMinor T γ j ≠ 0) :
    LinearIndependent K (fun a ↦ (besselCommonIsotropic γ).mkQ
      ((γ * besselFrameMatrix).col (besselSubframe (Nat.min_le_left ϱ j.val) a))) := by
  classical
  let e := besselSubframe (Nat.min_le_left ϱ j.val)
  let C := (γ * besselFrameMatrix).submatrix id e
  have he : Function.Injective e := besselSubframe_injective _
  refine Fintype.linearIndependent_iff.2 fun c hc a ↦ ?_
  have hC : C *ᵥ c = (γ * besselFrameMatrix) *ᵥ e.extend c 0 := by
    rw [mulVec_extend_zero he]
  have hcomb : Fintype.linearCombination K C.col c = C *ᵥ c := by
    simpa only [Algebra.algebraMap_self_apply] using linearCombination_col_eq_mulVec C c
  have hquot : (besselCommonIsotropic γ).mkQ (C *ᵥ c) = 0 := by
    rw [← hcomb, Fintype.linearCombination_apply, map_sum]
    simpa only [map_smul, C, col_submatrix_eq_comp, Function.comp_id] using hc
  have hmem : C *ᵥ c ∈ besselCommonIsotropic γ := by
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hquot
  simp only [mem_besselCommonIsotropic, mem_besselIsotropicSpan] at hmem
  obtain ⟨⟨x, hx, hxC⟩, ⟨y, hy, hyC⟩⟩ := hmem
  have hy' : (γ * besselFrameMatrix) *ᵥ y = (γ * besselFrameMatrix) *ᵥ e.extend c 0 := by
    rw [← hC, ← mulVec_mulVec, hyC]
  have hker : (γ * besselFrameMatrix) *ᵥ (e.extend c 0 - y) = 0 := by
    rw [mulVec_sub, hy', sub_self]
  have hlast : e.extend c 0 (Fin.last ϱ) = 0 := by
    simpa only [Pi.sub_apply, hy, sub_zero] using hγ _ hker
  have hxy : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ x =
      γ.submatrix id besselFrame *ᵥ e.extend c 0 := by
    rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, hxC, hC, mulVec_mulVec]
  have hGram : frameGram T γ *ᵥ e.extend c 0 = 0 := by
    simpa only [hx, mul_zero, Pi.single_zero] using frameGram_mulVec_eq_single_of_mulVec_eq T hxy
  -- After the last coefficient vanishes, the nonzero leading minor makes the combination zero.
  have hcoeff : e.extend c 0 = 0 := by
    by_contra hne
    refine hminor (frameMinor_eq_zero_of_mulVec_eq_zero hne
      (fun a _ ↦ congrFun hGram a) fun b hb ↦ ?_)
    by_cases hlast' : b = Fin.last ϱ
    · rwa [hlast']
    · have hnot : b ∉ Set.range e := fun hb' ↦ ((mem_range_besselSubframe_iff _).1 hb').elim
        (fun hlt ↦ (not_lt_of_ge (le_trans (Nat.min_le_right ϱ j.val) hb)) hlt) hlast'
      rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply]
  rw [← he.extend_apply c 0 a, hcoeff, Pi.zero_apply]

end Flags

section Kernel

variable [StarRing K]

local notation "M" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K

/-- If `N` is left-regular and the positive middle form is anisotropic, the kernel of the projection
of the common orthogonal complement of `f` and `γ f` to the positive middle coordinates is
`I_γ = A ∩ γ A`, where `γ` is an isometry of the split form of `diag(1_κ, -N)`. -/
theorem map_ker_besselFramePerpToMiddle {N : K} (hN : IsLeftRegular N)
    {γ : GL (BesselIndex ϱ κ) K} (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram N)))
    (hpos : ∀ t : κ → K, star t ⬝ᵥ t = 0 → t = 0) :
    (LinearMap.ker (besselFramePerpToMiddle N (γ : M))).map (besselFramePerp N (γ : M)).subtype =
      besselCommonIsotropic (γ : M) := by
  have hback (t : BesselIndex ϱ κ → K) : (γ : M) *ᵥ ((↑γ⁻¹ : M) *ᵥ t) = t := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  -- `t ∈ γ A` exactly when `γ⁻¹ t ∈ A`.
  have htranslate (t : BesselIndex ϱ κ → K) :
      t ∈ besselIsotropicSpan (γ : M) ↔ (↑γ⁻¹ : M) *ᵥ t ∈ besselIsotropicSpan (1 : M) := by
    simp only [mem_besselIsotropicSpan, one_mulVec]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ by rw [h, hback]⟩
    rintro rfl
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  ext t
  simp only [Submodule.mem_map, Submodule.coe_subtype, mem_besselCommonIsotropic, htranslate,
    mem_besselIsotropicSpan_one]
  constructor
  · rintro ⟨⟨y, hy⟩, hyker, rfl⟩
    let z := (↑γ⁻¹ : M) *ᵥ y
    have hcoords := (mem_besselFramePerp_iff_apply_eq_zero hN hγ).1 hy
    have hz : z ∈ besselFramePerp N (↑γ⁻¹ : M) :=
      (mem_besselFramePerp_iff_apply_eq_zero hN (inv_mem hγ)).2
        ⟨hcoords.2, by rw [inv_inv, hback]; exact hcoords.1⟩
    let y' : besselFramePerp N (γ : M) := ⟨y, hy⟩
    let z' : besselFramePerp N (↑γ⁻¹ : M) := ⟨z, hz⟩
    have hyzero : besselFramePerpToMiddle N (γ : M) y' = 0 := LinearMap.mem_ker.mp hyker
    have hzzero : besselFramePerpToMiddle N (↑γ⁻¹ : M) z' = 0 := hpos _ <| calc
      _ = star z ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ z :=
        (star_dotProduct_splitGram_mulVec_of_besselFramePerp z' z').symm
      _ = star y ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ y :=
        (mem_unitaryGroupOf_iff_forall_dotProduct.1 (inv_mem hγ)) y y
      _ = 0 := by
        have hform := star_dotProduct_splitGram_mulVec_of_besselFramePerp y' y'
        rw [hyzero, dotProduct_zero] at hform
        exact hform
    refine ⟨⟨hcoords.1, fun i ↦ ?_⟩, ⟨hcoords.2, fun i ↦ ?_⟩⟩
    · simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using congrFun hyzero i
    · simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using congrFun hzzero i
  · rintro ⟨⟨ht, hm⟩, ⟨ht', -⟩⟩
    refine ⟨⟨t, (mem_besselFramePerp_iff_apply_eq_zero hN hγ).2 ⟨ht, ht'⟩⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ ?_), rfl⟩
    simpa only [besselFramePerpToMiddle_apply, Pi.zero_apply] using hm i

end Kernel

section Pairs

variable [StarRing K] {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

/-- Let `γ` be an isometry of the split form of `diag(1, -N)`, for a left-regular `N`, over a ring
with a proper star. A common vector `f x = γ f x'` of `A + ⟨z⟩` and `γ (A + ⟨z⟩)` lies in
`I_γ = A ∩ γ A` as soon as one of its coefficients at `z` and `γ z` vanishes. -/
theorem besselFrameMatrix_mulVec_mem_besselCommonIsotropic [IsProperStar K] (hN : IsLeftRegular N)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {x x' : Fin (ϱ + 1) → K} (hxx' : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ x'))
    (hlast : x (Fin.last ϱ) = 0 ∨ x' (Fin.last ϱ) = 0) :
    besselFrameMatrix *ᵥ x ∈ besselCommonIsotropic γ := by
  -- One coefficient vanishes exactly when the other does.
  have hiff := apply_last_eq_zero_iff_of_besselFrame_mulVec_eq hN hγ (by
    simpa only [besselFrameMatrix_eq_submatrix, Equiv.coe_refl] using hxx')
  exact besselFrameMatrix_mulVec_mem_besselCommonIsotropic_of_last_eq_zero hxx'
    (hlast.elim id hiff.2) (hlast.elim hiff.1 id)

/-- If norm-one pairs occur for `γ` from `j`, the first `min(ϱ, j)` columns and the common
isotropic span generate the translated isotropic span. -/
theorem BesselNormOnePairOccursFrom.besselFlagSpan_min_sup_besselCommonIsotropic {j : ℕ}
    (hocc : BesselNormOnePairOccursFrom j γ) :
    besselFlagSpan γ (min ϱ j) ⊔ besselCommonIsotropic γ = besselIsotropicSpan γ := by
  by_cases hlt : ϱ < j
  · simpa only [min_eq_left hlt.le] using
      sup_eq_left.mpr (besselCommonIsotropic_le_besselIsotropicSpan γ)
  have hj := le_of_not_gt hlt
  rw [min_eq_right hj]
  refine besselFlagSpan_sup_eq_besselIsotropicSpan hj
    (besselCommonIsotropic_le_besselIsotropicSpan γ) fun v hv ↦ ?_
  obtain ⟨x, x', hxx', hx', hzero⟩ := hocc.exists_mulVec_eq_and_apply_eq v
  rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hxx'
  -- The coefficients at `z` and `γ z` vanish because the prescribed one does.
  obtain ⟨h, h'⟩ := hzero ϱ (fun a ha ↦ by rwa [Fin.last_le_iff.1 ha]) (Fin.last ϱ) le_rfl
  refine ⟨x', hx', ?_⟩
  rw [← hxx']
  exact besselFrameMatrix_mulVec_mem_besselCommonIsotropic_of_last_eq_zero hxx' h h'

/-- If norm-one pairs occur for `γ` from `j ≤ ϱ`, then `A = F_{<j} + I_γ`. -/
theorem BesselNormOnePairOccursFrom.besselFlagSpan_one_sup_besselCommonIsotropic {j : ℕ}
    (hocc : BesselNormOnePairOccursFrom j γ) (hj : j ≤ ϱ) :
    besselFlagSpan 1 j ⊔ besselCommonIsotropic γ = besselIsotropicSpan 1 := by
  refine besselFlagSpan_sup_eq_besselIsotropicSpan hj
    (besselCommonIsotropic_le_besselIsotropicSpan_one γ) fun v hv ↦ ?_
  obtain ⟨x, x', hxx', hx, hzero⟩ := hocc.exists_mulVec_eq_and_apply_eq_left v
  rw [submatrix_besselFrame_mulVec, submatrix_besselFrame_mulVec, one_mulVec] at hxx'
  -- The coefficients at `z` and `γ z` vanish because the prescribed one does.
  obtain ⟨h, h'⟩ := hzero ϱ (fun a ha ↦ by rwa [Fin.last_le_iff.1 ha]) (Fin.last ϱ) le_rfl
  refine ⟨x, hx, ?_⟩
  rw [one_mulVec]
  exact besselFrameMatrix_mulVec_mem_besselCommonIsotropic_of_last_eq_zero hxx' h h'

/-- If norm-one pairs occur from `j`, the first `min(ϱ, j)` and last columns of the translated
frame generate its span together with the common isotropic span. -/
theorem BesselNormOnePairOccursFrom.span_besselSubframe_sup_besselCommonIsotropic {j : ℕ}
    (h : BesselNormOnePairOccursFrom j γ) :
    Submodule.span K (Set.range ((γ * besselFrameMatrix).col ∘
      besselSubframe (Nat.min_le_left ϱ j))) ⊔
        besselCommonIsotropic γ = besselFlagSpan γ (ϱ + 1) := by
  let c := (γ * besselFrameMatrix).col
  have hcolumns : Set.range (c ∘ besselSubframe (Nat.min_le_left ϱ j)) =
      c '' {k | (k : ℕ) < min ϱ j} ∪ {c (Fin.last ϱ)} := by
    simp [Set.range_comp, Set.ofPred_or]
  have hselected : Submodule.span K (Set.range (c ∘ besselSubframe (Nat.min_le_left ϱ j))) =
      besselFlagSpan γ (min ϱ j) ⊔ K ∙ c (Fin.last ϱ) := by
    rw [hcolumns, Submodule.span_union, besselFlagSpan, spanFlag_def]
  rw [hselected, sup_right_comm, h.besselFlagSpan_min_sup_besselCommonIsotropic]
  simpa only [besselFlagSpan, Fin.val_last] using
    (spanFlag_succ (R := K) (x := c) (Fin.last ϱ)).symm

end Pairs

/-- Over an integral domain, the first `min(ϱ, j)` and last frame columns of a translate of cell
rank `j` form a basis modulo the common isotropic span. These columns and the common isotropic span
generate the translated frame span. -/
theorem BesselHasCellRank.exists_basis_besselSubframe_quotient [IsDomain K] [StarRing K]
    {N : K} {j : Fin (ϱ + 2)} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (h : BesselHasCellRank N j γ) :
    let V := besselFlagSpan γ (ϱ + 1)
    let I := besselCommonIsotropic γ
    let c := (γ * besselFrameMatrix).col ∘ besselSubframe (Nat.min_le_left ϱ j.val)
    Submodule.span K (Set.range c) ⊔ I = V ∧
      ∃ b : Basis (Fin (min ϱ j.val + 1)) K (V ⧸ I.comap V.subtype),
        ∀ a, ∃ ha : c a ∈ V, b a = (I.comap V.subtype).mkQ ⟨c a, ha⟩ := by
  classical
  intro V I c
  have hspan : Submodule.span K (Set.range c) ⊔ I = V :=
    h.normOnePairOccursFrom.span_besselSubframe_sup_besselCommonIsotropic
  have hli : LinearIndependent K (I.mkQ ∘ c) :=
    linearIndependent_mkQ_besselSubframe_of_frameMinor_ne_zero
      (fun _ ↦ h.apply_last_eq_zero_of_mulVec_eq_zero) h.frameMinor_ne_zero
  have hmap : Submodule.span K (Set.range (I.mkQ ∘ c)) = V.map I.mkQ := by
    simpa only [Set.range_comp, Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq,
      Submodule.map_span] using congrArg (Submodule.map I.mkQ) hspan
  have hc (a : Fin (min ϱ j.val + 1)) : c a ∈ V :=
    apply_mem_spanFlag (besselSubframe (Nat.min_le_left ϱ j.val) a).isLt
  let e := V.quotientComapSubtypeEquivMapMkQ I
  refine ⟨hspan, (Basis.ofSpanEq hli hmap).map e.symm, fun a ↦ ⟨hc a, ?_⟩⟩
  have hb : Basis.ofSpanEq hli hmap a = ⟨I.mkQ (c a), Submodule.mem_map_of_mem (hc a)⟩ :=
    Subtype.ext (Basis.coe_ofSpanEq hli hmap a)
  rw [Basis.map_apply, hb]
  simpa only [Submodule.mkQ_apply] using
    V.quotientComapSubtypeEquivMapMkQ_symm_apply I ⟨c a, hc a⟩

section BesselSubgroup

variable [StarRing K] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}
  {s s' : unitaryGroupOf (splitGram ϱ T)} {y : BesselIndex ϱ κ → K}

/-- An element `s` of the Bessel subgroup maps each flag space `F_{<j}` into itself. -/
theorem mulVec_mem_besselFlagSpan_one_of_mem_besselS (hs : s ∈ besselS ϱ T) {j : ℕ}
    (hy : y ∈ besselFlagSpan 1 j) :
    ((s : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
      besselFlagSpan 1 j := by
  -- `s` moves each frame vector by a combination of the earlier ones.
  refine apply_mem_spanFlag_of_sub_mem (g := mulVecLin _) (fun k _ ↦ ?_) hy
  have hcol (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
      (M.submatrix id besselFrame)ᵀ = (M * besselFrameMatrix).col := by
    rw [besselFrameMatrix_eq_submatrix, mul_submatrix_one, Equiv.refl_symm, Equiv.coe_refl,
      Function.id_comp, col_def]
  have hk := transpose_submatrix_mul_sub_mem_span_of_mem_besselS hs 1 k
  simp only [hcol, Matrix.one_mul] at hk
  simpa only [mulVecLin_apply, ← col_mul_eq_mulVec_col, Matrix.one_mul, spanFlag_def, Set.Iio,
    Fin.lt_def] using hk

/-- An element `s` of the Bessel subgroup preserves each flag space `F_{<j}`: `s y ∈ F_{<j}`
exactly when `y ∈ F_{<j}`. -/
theorem mulVec_mem_besselFlagSpan_one_iff_of_mem_besselS (hs : s ∈ besselS ϱ T) {j : ℕ} :
    ((s : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ y ∈
      besselFlagSpan 1 j ↔ y ∈ besselFlagSpan 1 j := by
  refine ⟨fun h ↦ ?_, mulVec_mem_besselFlagSpan_one_of_mem_besselS hs⟩
  simpa [mulVec_mulVec] using mulVec_mem_besselFlagSpan_one_of_mem_besselS (inv_mem hs) h

/-- An element `s` of the Bessel subgroup maps each flag space `F_{<j}` onto itself. -/
theorem map_mulVecLin_besselFlagSpan_one_of_mem_besselS (hs : s ∈ besselS ϱ T) (j : ℕ) :
    (besselFlagSpan 1 j).map
      ((s : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).mulVecLin =
      besselFlagSpan 1 j := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun y hy ↦
    mulVec_mem_besselFlagSpan_one_of_mem_besselS hs hy) fun y hy ↦ ?_
  exact ⟨_, mulVec_mem_besselFlagSpan_one_of_mem_besselS (inv_mem hs) hy, by simp [mulVec_mulVec]⟩

/-- For `s, s'` in the Bessel subgroup and any matrix `γ`, `I_{s γ s'} = s I_γ`. -/
theorem besselCommonIsotropic_mul_mul_of_mem_besselS (hs : s ∈ besselS ϱ T) (hs' : s' ∈ besselS ϱ T)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    besselCommonIsotropic
        (((s : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * γ *
          ((s' : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)) =
      (besselCommonIsotropic γ).map
      ((s : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).mulVecLin := by
  set S := ((s : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  set S' := ((s' : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K)
  -- `s' A = A`, so `s γ s' A = s (γ A)`.
  have hA : besselIsotropicSpan (S * γ * S') = (besselIsotropicSpan γ).map S.mulVecLin := by
    rw [besselIsotropicSpan, besselFlagSpan_mul, besselFlagSpan_eq_map S',
      map_mulVecLin_besselFlagSpan_one_of_mem_besselS hs', ← besselFlagSpan_eq_map,
      besselFlagSpan_mul]
  rw [besselCommonIsotropic_def, besselCommonIsotropic_def, hA,
    Submodule.map_inf _ (mulVec_injective_of_isUnit (s : GL (BesselIndex ϱ κ) K).isUnit),
    map_mulVecLin_besselFlagSpan_one_of_mem_besselS hs]

/-- For `s, s'` in the Bessel subgroup and any matrix `γ`, `I_{s γ s'}` and `I_γ` have the same
dimension. -/
theorem finrank_besselCommonIsotropic_mul_mul_of_mem_besselS (hs : s ∈ besselS ϱ T)
    (hs' : s' ∈ besselS ϱ T) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    finrank K (besselCommonIsotropic
        (((s : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) * γ *
          ((s' : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K))) =
      finrank K (besselCommonIsotropic γ) := by
  rw [besselCommonIsotropic_mul_mul_of_mem_besselS hs hs']
  exact (Submodule.equivMapOfInjective _
    (mulVec_injective_of_isUnit (s : GL (BesselIndex ϱ κ) K).isUnit) _).finrank_eq.symm

end BesselSubgroup

end TauCeti
