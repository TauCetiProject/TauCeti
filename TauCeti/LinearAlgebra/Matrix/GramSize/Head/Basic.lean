/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Frame
public import TauCeti.LinearAlgebra.Matrix.GramSize.Lengths
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent

/-!
# Heads keep a point of the split unitary group bounded

Let `S` be a size for the split form `J = TauCeti.splitGram ϱ T` on the basis
`e₀, …, e_{ϱ-1}, x_i, z, e*₀, …, e*_{ϱ-1}`, where `T` is invertible, let `Q_j` be the group
`TauCeti.partialUnitriangularSubgroup ϱ T j`, `𝒩_{<j}` the group `TauCeti.unipotentBelow ϱ T j`,
and `w_p = TauCeti.splitWeylElement j p T` the Weyl element of the first `j` hyperbolic pairs
with parameters `p`, for `j ≤ ϱ`. Suppose that `s g` and `η w_p⁻¹ g` have size `1` for some
`s, η ∈ Q_j`.

* The leading minors of order at most `l` of the frame Gram matrix of `γ` have size `9l` when
  `ξ g` and `η γ⁻¹ g` have size `1` for some `ξ, η ∈ Q_l`
  (`TauCeti.GramSize.frameMinor_mem_ofSize_of_mem_partialUnitriangularSubgroup`). For `γ = w_p`
  and `l ≤ j ≤ ϱ` the minor of order `l` is the product `p₀ ⋯ p_{l-1}`, which therefore has size
  `9l` (`TauCeti.GramSize.prod_mem_ofSize_of_splitWeylElement`).
* By Cramer's rule, for `a < j`, `p₀ ⋯ p_a` times each entry of the column `s e*_a` has size `8ϱ`
  (`TauCeti.GramSize.prod_mul_apply_eStar_mem_ofSize_of_splitWeylElement`): it is the minor of
  `s w_p η⁻¹` on the rows `e*₀, …, e*_{a-1}, i` and the columns `e₀, …, e_a`
  (`TauCeti.det_submatrix_mul_splitWeylElement`).
* If `p` is a head of length `j` (`TauCeti.GramSize.IsHead`), then for `a < j` the column
  `s e*_a` has size `8ϱ + 1` (`TauCeti.GramSize.IsHead.mulVec_single_eStar_mem_vecsOfSize`, after
  `New.Floors.Size.dual_mem_vecsOfSize`), and the units `p_a`, `p_a⁻¹` and the entries of the
  column `s e*_a` have size `10n`, `n = ϱ + 1`
  (`TauCeti.GramSize.IsHead.mem_ofSize_of_splitWeylElement`).
* A Weyl matrix whose parameters and their inverses have size `i` has size `i`
  (`TauCeti.GramSize.splitWeylMatrix_mem_matsOfSize`).
* An element `s` of `𝒩_{<j}` whose columns `s e*_a`, `a < j`, have size `d` has an inverse of size
  `(d + 1) j + d + 2` (`TauCeti.GramSize.inv_mem_matsOfSize_of_mem_unipotentBelow`): the rows `e_a`
  of `s⁻¹` are read off `J s⁻¹ = star s J`, and its columns `e*_a` come from Cramer's rule.
* For `s ∈ 𝒩_{<j}` the lengths at `1` and at `s⁻¹` along the flag `TauCeti.GramSize.splitFrameVec`
  of the vectors `e_b` agree on `Y^(j)`
  (`TauCeti.GramSize.lengthsDifferLe_splitFrameVec_one_inv_of_mem_unipotentBelow`), and the `e*_a`
  are short duals (`TauCeti.GramSize.hasShortDual_splitFrameVec_one_inv`).
* Hence, over a head of length `j`, `g` has size `60n²` and
  `w_p⁻¹ g` has size `99n²` when `s ∈ 𝒩_{<j}`
  (`TauCeti.GramSize.IsHead.mem_matsOfSize_of_splitWeylElement`), using that the inverse of an
  isometry of size `i` of the invertible form `J` has size `i + 4`
  (`TauCeti.GramSize.inv_mem_matsOfSize_of_mem_unitaryGroupOf`).
* The basis vector `e*_a` is dual to `e_a` along the flag of the `e_b`
  (`TauCeti.GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec_single_eStar`), and the `e_b`
  are orthogonal to each other
  (`TauCeti.GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec_splitFrameVec`).

## Provenance

These statements follow `New.Floors.Size.head_prod_mul_dual_mem_ofSize`,
`New.Floors.Size.head_products_mem_ofSize`, `New.Floors.Size.dual_mem_vecsOfSize`,
`New.Floors.Size.head_entries_mem_ofSize`, `New.Floors.Size.hasMatrixSize_weylElem_inv`,
`New.Floors.Size.hasMatrixSize_inv_of_mem_unipotentBelow` and
`New.Floors.Size.hasMatrixSize_of_isHead` in `src/New/Spanning/Frames/TwoGauges.lean` of the
Lean project https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0) at commit
`bc0e48a9c6`, which descends from https://github.com/lsernau/grh-lean. Here the set of bounded
isometries is replaced by size hypotheses on the two representatives, and the inverse of an element
of `𝒩_{<j}` is bounded by Cramer's rule instead of a comparison of lengths, so that `T` need not be
Hermitian.
-/

public section

open Matrix

namespace TauCeti.GramSize

variable {A : Type*} [CommRing A] [StarRing A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} (S : GramSize (splitGram ϱ T))

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

/-! ### Leading minors -/

/-- **Bounded representatives bound the leading minors.** Let `ξ, η ∈ Q_l`, and let `ξ g` and
`η γ⁻¹ g` have size `1`. Then for `j ≤ l` the leading minor `δ_j(γ)` of the frame Gram matrix of
`γ` has size `9j`. -/
theorem frameMinor_mem_ofSize_of_mem_partialUnitriangularSubgroup (hT : IsUnit T) {l : ℕ}
    {g γ ξ η : unitaryGroupOf (splitGram ϱ T)} (hξ : ξ ∈ partialUnitriangularSubgroup ϱ T l)
    (hη : η ∈ partialUnitriangularSubgroup ϱ T l) (hξg : ⟪ξ * g⟫ ∈ S.matsOfSize 1)
    (hηg : ⟪η * γ⁻¹ * g⟫ ∈ S.matsOfSize 1) (j : Fin (ϱ + 2)) (hj : (j : ℕ) ≤ l) :
    frameMinor T ⟪γ⟫ j ∈ S.ofSize (9 * j) := by
  have hf : Function.Injective (besselFrame (κ := κ) ∘ Fin.castLE j.is_le) :=
    besselFrame_injective.comp (Fin.castLE_injective _)
  -- An element of `Q_l` moves the first `j` frame vectors by a unitriangular matrix.
  have h_col {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ partialUnitriangularSubgroup ϱ T l) :=
    apply_besselFrame_castLE_of_mem_partialUnitriangularSubgroup j.is_le hj hv
  have h_move {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ partialUnitriangularSubgroup ϱ T l) :
      ⟪v⟫.submatrix id (besselFrame ∘ Fin.castLE j.is_le) =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A).submatrix id
          (besselFrame ∘ Fin.castLE j.is_le) *
        ⟪v⟫.submatrix (besselFrame ∘ Fin.castLE j.is_le) (besselFrame ∘ Fin.castLE j.is_le) := by
    simpa using submatrix_mul_of_apply_eq_one_apply
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) ⟪v⟫ id hf (h_col hv)
  rw [frameMinor_def]
  exact det_submatrix_frameGram_mem_of_bounded_representatives S j.is_le hT g γ ξ η
    (blockUnitriangular_submatrix_of_apply_eq_one_apply _ hf (h_col hξ))
    (blockUnitriangular_submatrix_of_apply_eq_one_apply _ hf (h_col hη)) (h_move hξ) (h_move hη)
    hξg hηg

/-- **The products of the Weyl parameters are bounded.** Let `j ≤ ϱ`, and let `s g` and
`η w_p⁻¹ g` have size `1` for some `s, η ∈ Q_j`. Then the products `p₀ ⋯ p_{l-1}`, `l ≤ j`, have
size `9l`. -/
theorem prod_mem_ofSize_of_splitWeylElement (hT : IsUnit T) {j : ℕ} (hj : j ≤ ϱ) (p : ℕ → Aˣ)
    {g η s : unitaryGroupOf (splitGram ϱ T)} (hη : η ∈ partialUnitriangularSubgroup ϱ T j)
    (hηg : ⟪η * (splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g⟫ ∈ S.matsOfSize 1)
    (hs : s ∈ partialUnitriangularSubgroup ϱ T j) (hsg : ⟪s * g⟫ ∈ S.matsOfSize 1) {l : ℕ}
    (hl : l ≤ j) : (↑(∏ a ∈ Finset.range l, p a) : A) ∈ S.ofSize (9 * l) := by
  have h := S.frameMinor_mem_ofSize_of_mem_partialUnitriangularSubgroup hT hs hη hsg hηg
    ⟨l, by omega⟩ hl
  rw [frameMinor_splitWeylElement _ ⟨l, by omega⟩ (by simp; omega) hl] at h
  simpa [Units.coe_prod, ← Fin.prod_univ_eq_prod_range] using h

/-! ### Cramer's rule over a Weyl element -/

/-- **Cramer's rule bounds the dual columns.** Let `s g` and `η w_p⁻¹ g` have size `1` for some
`s, η ∈ Q_j`, and let `a < j`. Then `p₀ ⋯ p_a` times each entry of the column `s e*_a` has size
`8ϱ`. -/
theorem prod_mul_apply_eStar_mem_ofSize_of_splitWeylElement (hT : IsUnit T) {j : ℕ} (p : ℕ → Aˣ)
    {g η s : unitaryGroupOf (splitGram ϱ T)} (hη : η ∈ partialUnitriangularSubgroup ϱ T j)
    (hηg : ⟪η * (splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g⟫ ∈ S.matsOfSize 1)
    (hs : s ∈ partialUnitriangularSubgroup ϱ T j) (hsg : ⟪s * g⟫ ∈ S.matsOfSize 1) {a : Fin ϱ}
    (ha : (a : ℕ) < j) (i : BesselIndex ϱ κ) :
    (↑(∏ b ∈ Finset.range (a + 1), p b) : A) * ⟪s⟫ i (.inr (.inr a)) ∈ S.ofSize (8 * ϱ) := by
  set w := splitWeylElement j (fun a : Fin ϱ ↦ p a) T
  let R (b : Fin (a + 1)) : BesselIndex ϱ κ :=
    if b = Fin.last a then i else .inr (.inr (Fin.castLE a.is_lt b))
  let f : Fin (a + 1) → BesselIndex ϱ κ := besselFrame ∘ Fin.castLE (Nat.le_succ_of_le a.is_lt)
  have hf : Function.Injective f := besselFrame_injective.comp (Fin.castLE_injective _)
  -- The block `Z` of `s w_p η⁻¹ = (s g) (η w_p⁻¹ g)⁻¹` on the rows `R` and the columns `f` has
  -- size `7`.
  set Z := ⟪s * w * η⁻¹⟫.submatrix R f with hZ_def
  have hZ : Z ∈ S.matsOfSize 7 := by
    have hprod : s * w * η⁻¹ = (s * g) * (η * w⁻¹ * g)⁻¹ := by group
    have hinv : ⟪(η * w⁻¹ * g)⁻¹⟫ ∈ S.matsOfSize 5 := by
      rw [Subgroup.coe_inv]
      exact S.inv_mem_matsOfSize_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hT)
        (η * w⁻¹ * g).property hηg
    have h : ⟪(s * g) * (η * w⁻¹ * g)⁻¹⟫ ∈ S.matsOfSize _ :=
      S.mul_mem_matsOfSize hsg hinv
    rw [← hprod] at h
    exact S.mem_matsOfSize.mpr fun b d ↦ S.mem_matsOfSize.mp h (R b) (f d)
  -- Dropping `η⁻¹ ∈ Q_j`, which is unitriangular on the frame columns, keeps the minor.
  have h_col := apply_besselFrame_castLE_of_mem_partialUnitriangularSubgroup
    (Nat.le_succ_of_le a.is_lt) ha (inv_mem hη)
  have hZdet : Z.det = (⟪s * w⟫.submatrix R f).det := by
    -- The matrix of `s * w * η⁻¹` is `⟪s * w⟫ * ⟪η⁻¹⟫` by `Subgroup.coe_mul` and `Units.val_mul`.
    rw [hZ_def, Subgroup.coe_mul, Units.val_mul,
      submatrix_mul_of_apply_eq_one_apply ⟪s * w⟫ ⟪η⁻¹⟫ R hf h_col, det_mul,
      (blockUnitriangular_submatrix_of_apply_eq_one_apply _ hf h_col).det_eq_one, mul_one]
  have hdet := det_submatrix_mul_splitWeylElement (fun b : Fin ϱ ↦ p b) hs ha i
  simp only [Fin.val_castLE] at hdet
  rw [Fin.prod_univ_eq_prod_range (fun b ↦ (p b : A))] at hdet
  rw [Units.coe_prod, ← hdet, ← hZdet]
  exact S.mem_of_le (S.det_mem (by simp; omega) hZ) (by simp; nlinarith [a.is_lt])

/-! ### Heads -/

/-- **A head bounds the dual columns.** Let `p` be a head of length `j`, and let `s g` and
`η w_p⁻¹ g` have size `1` for some `s, η ∈ Q_j`. Then for `a < j` the column `s e*_a` has size
`8ϱ + 1`. -/
theorem IsHead.mulVec_single_eStar_mem_vecsOfSize (hT : IsUnit T) {j : ℕ} {p : ℕ → Aˣ}
    (hp : S.IsHead j p) {g η s : unitaryGroupOf (splitGram ϱ T)}
    (hη : η ∈ partialUnitriangularSubgroup ϱ T j)
    (hηg : ⟪η * (splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g⟫ ∈ S.matsOfSize 1)
    (hs : s ∈ partialUnitriangularSubgroup ϱ T j) (hsg : ⟪s * g⟫ ∈ S.matsOfSize 1) {a : Fin ϱ}
    (ha : (a : ℕ) < j) :
    ⟪s⟫ *ᵥ Pi.single (.inr (.inr a)) 1 ∈ S.vecsOfSize (8 * ϱ + 1) := by
  refine S.mem_vecsOfSize.2 fun i ↦ ?_
  -- Dividing the Cramer bound by the product `p₀ ⋯ p_a`, whose inverse has size `1`.
  have h := S.mul_mem (isHead_iff.mp hp ((a : ℕ) + 1) ha)
    (S.prod_mul_apply_eStar_mem_ofSize_of_splitWeylElement hT p hη hηg hs hsg ha i)
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h
  rw [mulVec_single_one, col_apply]
  exact S.mem_of_le h (by omega)

/-- **A head bounds its entries and the dual columns.** Let `j ≤ ϱ`, let `p` be a head of length
`j`, and let `s g` and `η w_p⁻¹ g` have size `1` for some `s, η ∈ Q_j`. Then for `a < j` the unit
`p_a`, its inverse and the entries of the column `s e*_a` have size `10 (ϱ + 1)`. -/
theorem IsHead.mem_ofSize_of_splitWeylElement (hT : IsUnit T) {j : ℕ} (hj : j ≤ ϱ)
    {p : ℕ → Aˣ} (hp : S.IsHead j p) {g η s : unitaryGroupOf (splitGram ϱ T)}
    (hη : η ∈ partialUnitriangularSubgroup ϱ T j)
    (hηg : ⟪η * (splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g⟫ ∈ S.matsOfSize 1)
    (hs : s ∈ partialUnitriangularSubgroup ϱ T j) (hsg : ⟪s * g⟫ ∈ S.matsOfSize 1) {a : ℕ}
    (ha : a < j) :
    (p a : A) ∈ S.ofSize (10 * (ϱ + 1)) ∧ (↑(p a)⁻¹ : A) ∈ S.ofSize (10 * (ϱ + 1)) ∧
      ∀ i : BesselIndex ϱ κ, ⟪s⟫ i (.inr (.inr ⟨a, by omega⟩)) ∈ S.ofSize (10 * (ϱ + 1)) := by
  -- `p_a` and its inverse are quotients of two consecutive products `p₀ ⋯ p_{l-1}`.
  let P (l : ℕ) : Aˣ := ∏ b ∈ Finset.range l, p b
  have h_quot {l m : ℕ} (hl : l ≤ j) (hm : m ≤ j) : (↑((P l)⁻¹ * P m) : A) ∈
      S.ofSize (10 * (ϱ + 1)) :=
    S.mem_of_le (S.mul_mem (isHead_iff.mp hp l hl)
      (S.prod_mem_ofSize_of_splitWeylElement hT hj p hη hηg hs hsg hm)) (by omega)
  have h_succ : P (a + 1) = P a * p a := Finset.prod_range_succ p a
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa only [h_succ, inv_mul_cancel_left] using h_quot ha.le ha
  · simpa only [h_succ, _root_.mul_inv_rev, inv_mul_cancel_right] using h_quot ha ha.le
  · have h := S.mem_vecsOfSize.1 (hp.mulVec_single_eStar_mem_vecsOfSize S hT hη hηg hs hsg
      (a := ⟨a, by omega⟩) ha) i
    rw [mulVec_single_one, col_apply] at h
    exact S.mem_of_le h (by omega)

/-- A Weyl matrix whose parameters `p_a`, `a < l`, and their inverses have size `i` has size
`i`. -/
theorem splitWeylMatrix_mem_matsOfSize {l i : ℕ} {p : Fin ϱ → Aˣ}
    (hp : ∀ a : Fin ϱ, (a : ℕ) < l → (p a : A) ∈ S.ofSize i ∧ (↑(p a)⁻¹ : A) ∈ S.ofSize i) :
    splitWeylMatrix (μ := κ ⊕ Unit) ϱ l p ∈ S.matsOfSize i := by
  refine S.mem_matsOfSize.mpr fun x y ↦ ?_
  rcases x with a | x | a <;> rcases y with b | y | b <;>
    simp only [splitWeylMatrix_inl_inl, splitWeylMatrix_inl_middle, splitWeylMatrix_inl_eStar,
      splitWeylMatrix_middle_inl, splitWeylMatrix_middle_middle, splitWeylMatrix_middle_eStar,
      splitWeylMatrix_eStar_inl, splitWeylMatrix_eStar_middle, splitWeylMatrix_eStar_eStar,
      diagonal_apply, Matrix.one_apply] <;>
    (try split_ifs) <;>
    simp_all [Units.coe_star_inv]

/-! ### The isotropic frame as a flag -/

variable (ϱ κ A) in
/-- The isotropic frame vectors `e_b = Pi.single (.inl b) 1`, `b < ϱ`, of the split form, as a
family indexed by `ℕ`: the flag along which `TauCeti.GramSize.LengthsDifferLe` compares lengths.
For `b ≥ ϱ`, `e_b = 0`. -/
def splitFrameVec (b : ℕ) : BesselIndex ϱ κ → A :=
  if h : b < ϱ then Pi.single (.inl ⟨b, h⟩) 1 else 0

omit [StarRing A] [Fintype κ] in
/-- Below `ϱ`, the frame vector `e_b` is the basis vector at the index `.inl b`. -/
@[simp]
theorem splitFrameVec_of_lt {b : ℕ} (hb : b < ϱ) :
    splitFrameVec A ϱ κ b = Pi.single (.inl ⟨b, hb⟩) 1 :=
  by simp [splitFrameVec, hb]

omit [StarRing A] [Fintype κ] in
/-- From `ϱ` on, the frame vector `e_b` is `0`. -/
@[simp]
theorem splitFrameVec_of_le {b : ℕ} (hb : ϱ ≤ b) : splitFrameVec A ϱ κ b = 0 := by
  simp [splitFrameVec, not_lt.mpr hb]

/-- The pairing with the frame vector `e_b` reads off the coordinate at `e*_b`. -/
theorem star_splitFrameVec_dotProduct_splitGram_mulVec {b : ℕ} (hb : b < ϱ)
    (v : BesselIndex ϱ κ → A) :
    star (splitFrameVec A ϱ κ b) ⬝ᵥ splitGram ϱ T *ᵥ v = v (.inr (.inr ⟨b, hb⟩)) := by
  rw [splitFrameVec_of_lt hb, star_single_inl_dotProduct_splitGram_mulVec]

/-- The frame vectors `e_b` span an isotropic subspace: `⟨e_b, e_c⟩ = 0` for all `b` and `c`. -/
theorem star_splitFrameVec_dotProduct_splitGram_mulVec_splitFrameVec (b c : ℕ) :
    star (splitFrameVec A ϱ κ b) ⬝ᵥ splitGram ϱ T *ᵥ splitFrameVec A ϱ κ c = 0 := by
  obtain hb | hb := lt_or_ge b ϱ
  · rw [star_splitFrameVec_dotProduct_splitGram_mulVec hb]
    obtain hc | hc := lt_or_ge c ϱ
    · simp [splitFrameVec_of_lt hc]
    · simp [splitFrameVec_of_le hc]
  · simp [splitFrameVec_of_le hb]

/-- The basis vector `e*_a` is dual to the frame vector `e_a`: it is orthogonal to the `e_b` with
`b < a`, and `⟨e_a, e*_a⟩ = 1`. -/
theorem star_splitFrameVec_dotProduct_splitGram_mulVec_single_eStar (a : Fin ϱ) :
    (∀ b < (a : ℕ), star (splitFrameVec A ϱ κ b) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) 1 = 0) ∧
      star (splitFrameVec A ϱ κ a) ⬝ᵥ splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) 1 = 1 := by
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · rw [star_splitFrameVec_dotProduct_splitGram_mulVec (hb.trans a.is_lt)]
    simp [Fin.ext_iff, hb.ne]
  · rw [star_splitFrameVec_dotProduct_splitGram_mulVec a.is_lt]
    simp

omit [StarRing A] [Fintype κ] in
/-- A vector supported on the rows `e_c`, `c < l`, lies in the span of the frame vectors `e_c`,
`c < l`. -/
theorem mem_span_splitFrameVec_of_forall [Finite κ] {l : ℕ} {v : BesselIndex ϱ κ → A}
    (hv : ∀ k, v k ≠ 0 → ∃ c : Fin ϱ, (c : ℕ) < l ∧ k = .inl c) :
    v ∈ Submodule.span A (splitFrameVec A ϱ κ '' Set.Iio l) := by
  have := Fintype.ofFinite κ
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hk : v k = 0
  · simp [hk]
  obtain ⟨c, hc, rfl⟩ := hv k hk
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, ?_⟩)
  ext m
  simp [Pi.single_apply, eq_comm]

omit [StarRing A] [Fintype κ] in
/-- A vector in the span of the frame vectors `e_c`, `c < l`, vanishes outside the coordinates at
these `e_c`. -/
theorem apply_eq_zero_of_mem_span_splitFrameVec {l : ℕ}
    {v : BesselIndex ϱ κ → A}
    (hv : v ∈ Submodule.span A (splitFrameVec A ϱ κ '' Set.Iio l)) {i : BesselIndex ϱ κ}
    (hi : ∀ c : Fin ϱ, (c : ℕ) < l → i ≠ .inl c) : v i = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    obtain h | h := lt_or_ge b ϱ
    · rw [splitFrameVec_of_lt h, Pi.single_eq_of_ne (hi ⟨b, h⟩ hb)]
    · simp [splitFrameVec_of_le h]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- An element `u` of `𝒩_{<j}` moves a vector `ω` orthogonal to the `e_b`, `b < j`,
by an element of the span of these `e_b`. -/
theorem mulVec_sub_mem_span_splitFrameVec_of_mem_unipotentBelow {j : ℕ}
    {u : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ unipotentBelow ϱ T j)
    {ω : BesselIndex ϱ κ → A} (hω : ∀ b : Fin ϱ, (b : ℕ) < j → ω (.inr (.inr b)) = 0) :
    ⟪u⟫ *ᵥ ω - ω ∈ Submodule.span A (splitFrameVec A ϱ κ '' Set.Iio j) := by
  refine mem_span_splitFrameVec_of_forall fun k hk ↦ by_contra fun hne ↦ hk ?_
  simp only [not_exists, not_and] at hne
  rw [Pi.sub_apply, sub_eq_zero]
  exact mulVec_apply_of_mem_unipotentBelow hu hω hne

/-- For `v ∈ Q_l` and `a < l`, `v e_a - e_a` lies in the span of the `e_c`, `c < a`. -/
theorem mulVec_splitFrameVec_sub_mem_span_of_mem_partialUnitriangularSubgroup {l : ℕ}
    {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ partialUnitriangularSubgroup ϱ T l) {a : ℕ}
    (hal : a < l) :
    ⟪v⟫ *ᵥ splitFrameVec A ϱ κ a - splitFrameVec A ϱ κ a ∈
      Submodule.span A (splitFrameVec A ϱ κ '' Set.Iio a) := by
  obtain haϱ | haϱ := le_or_gt ϱ a
  · simp [splitFrameVec_of_le haϱ]
  refine mem_span_splitFrameVec_of_forall fun k hk ↦ ?_
  -- At the rows of level at least `a`, the column `e_a` of `v` is that of `1`.
  by_cases hka : a ≤ splitLevel k
  · refine absurd ?_ hk
    have h := apply_besselFrame_of_mem_partialUnitriangularSubgroup hv
      (b := (⟨a, haϱ⟩ : Fin ϱ).castSucc) hal hka
    rw [besselFrame_castSucc] at h
    simp [splitFrameVec_of_lt haϱ, h, Matrix.one_apply, Pi.single_apply]
  · obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt (not_le.mp hka) haϱ.le
    exact ⟨c, by simpa using not_le.mp hka, rfl⟩

/-- The lengths at `1` and at `s⁻¹`, for `s ∈ 𝒩_{<j}`, agree on `Y^(j)` along the frame vectors
`e_b`. -/
theorem lengthsDifferLe_splitFrameVec_one_inv_of_mem_unipotentBelow {j : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ unipotentBelow ϱ T j) :
    S.LengthsDifferLe (splitFrameVec A ϱ κ) j 1 1
      (1 * ((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A)) 0 := by
  refine lengthsDifferLe_iff.mpr fun i ω hω _ ↦ agreesWithLift_iff.mpr ⟨⟪s⁻¹⟫ *ᵥ ω, ?_, ?_⟩
  · have h := mulVec_sub_mem_span_splitFrameVec_of_mem_unipotentBelow (inv_mem hs)
      (ω := ω) fun b hb ↦ by
        simpa [star_splitFrameVec_dotProduct_splitGram_mulVec b.is_lt] using hω b hb
    rw [← neg_sub]
    exact neg_mem h
  · simp [mulVec_mulVec]

/-- If the column `s e*_a` of an isometry `s` has size `d`, then the basis vector `e*_a` is a short
dual of exponent `d + 1` of the frame vector `e_a` for the points `1` and `s⁻¹`. -/
theorem hasShortDual_splitFrameVec_one_inv {s : unitaryGroupOf (splitGram ϱ T)} {a : ℕ}
    (ha : a < ϱ) {d : ℕ} (hcol : ∀ i, ⟪s⟫ i (.inr (.inr ⟨a, ha⟩)) ∈ S.ofSize d) :
    S.HasShortDual (splitFrameVec A ϱ κ) a 1 1
      (1 * ((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A)) (d + 1) := by
  set ζ : BesselIndex ϱ κ → A := Pi.single (.inr (.inr ⟨a, ha⟩)) 1
  have h_dual := star_splitFrameVec_dotProduct_splitGram_mulVec_single_eStar (T := T) (κ := κ)
    (⟨a, ha⟩ : Fin ϱ)
  refine hasShortDual_iff.mpr
    ⟨ζ, h_dual.1, h_dual.2, ?_, agreesWithLift_iff.mpr ⟨ζ, by simp, ?_⟩⟩
  · rw [lengthLeAt_iff, inv_one, Units.val_one, one_mulVec]
    exact S.single_one_mem_vecsOfSize _ _
  · simp only [inv_one, Units.val_one, one_smul, one_mulVec, one_mul]
    rw [← Subgroup.coe_inv, inv_inv, mulVec_single_one]
    exact S.sub_mem_vecsOfSize (S.single_one_mem_vecsOfSize d _)
      (S.mem_vecsOfSize.mpr fun i ↦ by simpa using hcol i)

/-- **Cramer's rule in sizes.** If a square matrix `N` of determinant `1` and the row `x N` have
size `d`, then `x` has size `(d + 1) m`, where `m` is the order of `N`. -/
private theorem mem_vecsOfSize_of_vecMul_mem_vecsOfSize {P : Type*} [Fintype P] [DecidableEq P]
    (hP : Fintype.card P ≤ Fintype.card (BesselIndex ϱ κ) + 1) {N : Matrix P P A} (hN : N.det = 1)
    {d : ℕ} (hNd : N ∈ S.matsOfSize d) {x : P → A} (hx : x ᵥ* N ∈ S.vecsOfSize d) :
    x ∈ S.vecsOfSize ((d + 1) * Fintype.card P) := by
  refine S.mem_vecsOfSize.2 fun b ↦ ?_
  have h : x b = (N.updateRow b (x ᵥ* N)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← mulVec_transpose, mulVec_mulVec,
      adjugate_mul, det_transpose, hN, one_smul, one_mulVec]
  rw [h, mul_comm]
  refine S.det_mem hP (S.mem_matsOfSize.2 fun a c ↦ ?_)
  rw [updateRow_apply]
  split_ifs
  · exact S.mem_vecsOfSize.1 hx c
  · exact S.mem_matsOfSize.1 hNd a c

/-- Outside the rows `e_a` and the columns `e*_b`, for `a, b < j`, an element of `𝒩_{<j}` agrees
with the identity. -/
private theorem apply_eq_one_apply_of_mem_unipotentBelow {j : ℕ}
    {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ unipotentBelow ϱ T j) {i l : BesselIndex ϱ κ}
    (hi : ∀ a, i = .inl a → j ≤ (a : ℕ)) (hl : ∀ b, l = .inr (.inr b) → j ≤ (b : ℕ)) :
    ⟪v⟫ i l = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) i l := by
  refine mem_unipotentBelow.1 hv i l ?_
  rcases i with a | (i | ⟨⟩) | a <;> rcases l with b | (l | ⟨⟩) | b <;>
    simp at hi hl ⊢ <;> split_ifs <;> omega

/-- The block of an element of `𝒩_{<j}` on the rows and columns `e*_c`, `c < j`, is unitriangular,
so it has determinant `1`. -/
private theorem det_submatrix_eStar_eq_one_of_mem_unipotentBelow {j : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ unipotentBelow ϱ T j) :
    (⟪s⟫.submatrix (fun c : {c : Fin ϱ // (c : ℕ) < j} ↦ .inr (.inr c))
      fun c : {c : Fin ϱ // (c : ℕ) < j} ↦ .inr (.inr c)).det = 1 := by
  have hle {c c' : {c : Fin ϱ // (c : ℕ) < j}} (h : c ≤ c') :
      ⟪s⟫ (.inr (.inr c)) (.inr (.inr c')) =
        (1 : Matrix {c : Fin ϱ // (c : ℕ) < j} {c : Fin ϱ // (c : ℕ) < j} A) c c' := by
    have h' : ((c : Fin ϱ) : ℕ) ≤ (c' : Fin ϱ) := h
    rw [mem_unipotentBelow.1 hs]
    · simp [Matrix.one_apply, Subtype.ext_iff]
    · simp only [besselFloor_eStar, c.property, c'.property, ite_true, splitLevel_eStar]
      omega
  rw [det_of_isLowerTriangular]
  · simp [hle]
  · intro c c' h
    have h' : c < c' := h
    rw [submatrix_apply, hle h'.le, Matrix.one_apply_ne h'.ne]

/-- If the columns `s e*_a`, `a < j`, of an element `s ∈ 𝒩_{<j}` have size `d`, then outside the
rows `e_a`, `a < j`, the columns `s⁻¹ e*_a` have size `(d + 1) j`: the identity `s⁻¹ s = 1` is a
linear system for them with a unitriangular matrix. -/
private theorem inv_apply_eStar_mem_ofSize_of_mem_unipotentBelow {j : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ unipotentBelow ϱ T j) {d : ℕ}
    (hcol : ∀ a : Fin ϱ, (a : ℕ) < j → ∀ i, ⟪s⟫ i (.inr (.inr a)) ∈ S.ofSize d)
    {i : BesselIndex ϱ κ} (hi : ∀ a, i = .inl a → j ≤ (a : ℕ)) {b : Fin ϱ} (hb : (b : ℕ) < j) :
    ⟪s⁻¹⟫ i (.inr (.inr b)) ∈ S.ofSize ((d + 1) * j) := by
  let P := {c : Fin ϱ // (c : ℕ) < j}
  let e (c : P) : BesselIndex ϱ κ := .inr (.inr c)
  have he : Function.Injective e := fun c c' h ↦ Subtype.ext (by simpa [e] using h)
  have hcard : Fintype.card P ≤ j := by
    simpa using Fintype.card_le_of_injective (fun c : P ↦ (⟨c, c.property⟩ : Fin j))
      fun c c' h ↦ Subtype.ext (Fin.ext (by simpa using h))
  have hr : (fun c ↦ ⟪s⁻¹⟫ i (e c)) ᵥ* ⟪s⟫.submatrix e e ∈ S.vecsOfSize d := by
    refine S.mem_vecsOfSize.2 fun c ↦ ?_
    have hinv : ⟪s⁻¹⟫ * ⟪s⟫ = 1 := by simp
    have hone {l : BesselIndex ϱ κ} (hl : l ∉ Set.range e) :=
      apply_eq_one_apply_of_mem_unipotentBelow (inv_mem hs) hi
        fun c h ↦ not_lt.1 fun hc ↦ hl ⟨⟨c, hc⟩, h.symm⟩
    -- Rows supported on the indices `e*_c`, `c < j`, may be extended by zero.
    have hsum (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) (hM : ∀ l ∉ Set.range e, M i l = 0)
        (hMe : ∀ c, M i (e c) = ⟪s⁻¹⟫ i (e c)) :
        ((fun c ↦ ⟪s⁻¹⟫ i (e c)) ᵥ* ⟪s⟫.submatrix e e) c = (M * ⟪s⟫) i (e c) :=
      Fintype.sum_of_injective e he _ _ (fun l hl ↦ by simp [hM l hl]) fun c' ↦ by simp [hMe]
    by_cases hir : i ∈ Set.range e
    · rw [hsum ⟪s⁻¹⟫ (fun l hl ↦ by rw [hone hl, Matrix.one_apply_ne (ne_of_mem_of_not_mem hir hl)])
        fun _ ↦ rfl, hinv]
      exact S.mem_matsOfSize.1 (S.one_mem_matsOfSize d) i (e c)
    · have hne (c : P) : i ≠ e c := fun h ↦ hir ⟨c, h.symm⟩
      rw [hsum (⟪s⁻¹⟫ - 1) (fun l hl ↦ by rw [Matrix.sub_apply, hone hl, sub_self])
        fun c ↦ by rw [Matrix.sub_apply, Matrix.one_apply_ne (hne c), sub_zero],
        Matrix.sub_mul, hinv, Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply_ne (hne c),
        zero_sub, S.neg_mem_iff]
      exact hcol c c.property i
  have hP : Fintype.card P ≤ Fintype.card (BesselIndex ϱ κ) + 1 :=
    (Fintype.card_le_of_injective e he).trans (Nat.le_succ _)
  exact S.mem_of_le (S.mem_vecsOfSize.1 (S.mem_vecsOfSize_of_vecMul_mem_vecsOfSize hP
    (det_submatrix_eStar_eq_one_of_mem_unipotentBelow hs)
    (S.mem_matsOfSize.2 fun c c' ↦ hcol c' c'.property (e c)) hr) ⟨b, hb⟩) (by gcongr)

/-- **The inverse of an element of `𝒩_{<j}` with bounded dual columns.** If the columns `s e*_a`,
`a < j`, of an element `s ∈ 𝒩_{<j}` have size `d`, then `s⁻¹` has size `(d + 1) j + d + 2`. -/
theorem inv_mem_matsOfSize_of_mem_unipotentBelow {j : ℕ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ unipotentBelow ϱ T j) {d : ℕ}
    (hcol : ∀ a : Fin ϱ, (a : ℕ) < j → ∀ i, ⟪s⟫ i (.inr (.inr a)) ∈ S.ofSize d) :
    ⟪s⁻¹⟫ ∈ S.matsOfSize ((d + 1) * j + d + 2) := by
  refine S.mem_matsOfSize.2 fun i k ↦ ?_
  by_cases hi : ∃ a : Fin ϱ, (a : ℕ) < j ∧ i = .inl a
  · -- `J * s⁻¹ = star s * J`, so the row `e_a` of `s⁻¹` pairs the column `s e*_a` with `J`.
    obtain ⟨a, ha, rfl⟩ := hi
    have hJ : splitGram ϱ T * ⟪s⁻¹⟫ = star ⟪s⟫ * splitGram ϱ T := by
      simpa using mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf s.property
    rw [← splitGram_mul_apply_eStar (T := T) ⟪s⁻¹⟫, hJ]
    exact S.mem_of_le (S.dotProduct_mem (S.mem_vecsOfSize.2 fun l ↦ S.star_mem_iff.2 (hcol a ha l))
      (S.mem_vecsOfSize.2 fun l ↦ S.gram_mem l k)) (by nlinarith)
  replace hi (a : Fin ϱ) (h : i = .inl a) : j ≤ (a : ℕ) := not_lt.1 fun ha ↦ hi ⟨a, ha, h⟩
  by_cases hk : ∃ b : Fin ϱ, (b : ℕ) < j ∧ k = .inr (.inr b)
  · obtain ⟨b, hb, rfl⟩ := hk
    exact S.mem_of_le (S.inv_apply_eStar_mem_ofSize_of_mem_unipotentBelow hs hcol hi hb) (by omega)
  · rw [apply_eq_one_apply_of_mem_unipotentBelow (inv_mem hs) hi
      fun b h ↦ not_lt.1 fun hb ↦ hk ⟨b, hb, h⟩]
    exact S.mem_matsOfSize.1 (S.one_mem_matsOfSize _) i k

/-! ### Heads keep the point bounded -/

/-- **Heads keep the point bounded.** Let `T` be invertible and `p` a head of length `j`.
If `η w_p⁻¹ g` has size `1` for some `η ∈ Q_j` and `s g` has size `1` for some `s ∈ 𝒩_{<j}`,
then `g` has size `60 (ϱ + 1)²` and `w_p⁻¹ g` has size `99 (ϱ + 1)²`. -/
theorem IsHead.mem_matsOfSize_of_splitWeylElement (hT : IsUnit T) {j : ℕ}
    {p : ℕ → Aˣ} (hp : S.IsHead j p) {g η s : unitaryGroupOf (splitGram ϱ T)}
    (hη : η ∈ partialUnitriangularSubgroup ϱ T j)
    (hηg : ⟪η * (splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g⟫ ∈ S.matsOfSize 1)
    (hs : s ∈ unipotentBelow ϱ T j) (hsg : ⟪s * g⟫ ∈ S.matsOfSize 1) :
    ⟪g⟫ ∈ S.matsOfSize (60 * (ϱ + 1) ^ 2) ∧
      ⟪(splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g⟫ ∈ S.matsOfSize (99 * (ϱ + 1) ^ 2) := by
  wlog hj : j ≤ ϱ generalizing j
  · -- The three groups and the Weyl element do not change from `j = ϱ` on.
    have hj' : ϱ ≤ j := (not_le.1 hj).le
    have hlt (a : Fin ϱ) : (a : ℕ) < j := a.is_lt.trans_le hj'
    have hw : splitWeylElement j (fun a : Fin ϱ ↦ p a) T =
        splitWeylElement ϱ (fun a : Fin ϱ ↦ p a) T := by
      refine Subtype.ext (Units.ext (Matrix.ext fun i k ↦ ?_))
      rcases i with a | i | a <;> rcases k with b | k | b <;> simp [diagonal_apply, hlt]
    rw [hw] at hηg ⊢
    refine this (isHead_iff.2 fun l hl ↦ isHead_iff.1 hp l (hl.trans hj'))
      (partialUnitriangularSubgroup_antitone hj' hη) hηg
      (mem_unipotentBelow.2 fun i k hik ↦ mem_unipotentBelow.1 hs i k ?_) le_rfl
    rcases i with a | (i | ⟨⟩) | a <;> rcases k with b | (k | ⟨⟩) | b <;>
      simp [hlt] at hik ⊢ <;> grind
  have h_entries (a : Fin ϱ) (ha : (a : ℕ) < j) :=
    hp.mem_ofSize_of_splitWeylElement S hT hj hη hηg
      (unipotentBelow_le_partialUnitriangularSubgroup j j hs) hsg ha
  -- `g = s⁻¹ (s g)`, where the dual columns of `s` bound `s⁻¹`.
  have hg : ⟪g⟫ ∈ S.matsOfSize (60 * (ϱ + 1) ^ 2) := by
    have h : ⟪s⁻¹ * (s * g)⟫ ∈ S.matsOfSize _ :=
      S.mul_mem_matsOfSize (S.inv_mem_matsOfSize_of_mem_unipotentBelow hs
        fun a ha i ↦ (h_entries a ha).2.2 i) hsg
    rw [inv_mul_cancel_left] at h
    exact S.mem_matsOfSize_of_le h (by nlinarith)
  -- The entries of `p` and their inverses bound `w_p⁻¹ = w_{star p}`.
  have hw : ⟪(splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹⟫ ∈ S.matsOfSize (10 * (ϱ + 1)) := by
    rw [splitWeylElement_inv, coe_splitWeylElement]
    refine S.splitWeylMatrix_mem_matsOfSize fun a ha ↦ ?_
    simpa [Units.coe_star_inv] using And.intro (h_entries a ha).1 (h_entries a ha).2.1
  have h : ⟪(splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g⟫ ∈ S.matsOfSize _ :=
    S.mul_mem_matsOfSize hw hg
  exact ⟨hg, S.mem_matsOfSize_of_le h (by nlinarith)⟩

/-- Let `T` be invertible, `p` a head of length `ϱ`, `x ∈ H_ϱ`, and
`u, u' ∈ besselU ϱ T`. If `u * y` and `u' * ((w_p * x)⁻¹ * y)` have size `1`, then `y` has size
`60 (ϱ + 1)²`. -/
theorem IsHead.mem_matsOfSize_of_mul_mem_matsOfSize (hT : IsUnit T)
    {p : ℕ → Aˣ} (hp : S.IsHead ϱ p) {x : unitaryGroupOf (splitGram ϱ T)}
    (hx : x ∈ floorFixingSubgroup ϱ T ϱ) {y u u' : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
    (huy : ⟪u * y⟫ ∈ S.matsOfSize 1)
    (hu'y : ⟪u' * ((splitWeylElement ϱ (fun b : Fin ϱ ↦ p b) T * x)⁻¹ * y)⟫ ∈ S.matsOfSize 1) :
    ⟪y⟫ ∈ S.matsOfSize (60 * (ϱ + 1) ^ 2) := by
  have hη : u' * x⁻¹ ∈ partialUnitriangularSubgroup ϱ T ϱ :=
    Subgroup.mul_mem _ (besselU_le_partialUnitriangularSubgroup ϱ hu')
      (floorFixingSubgroup_le_partialUnitriangularSubgroup ϱ (inv_mem hx))
  refine (hp.mem_matsOfSize_of_splitWeylElement S hT hη ?_
    ((unipotentBelow_eq_besselU le_rfl).ge hu) huy).1
  rwa [_root_.mul_inv_rev, ← mul_assoc, ← mul_assoc] at hu'y

end TauCeti.GramSize
