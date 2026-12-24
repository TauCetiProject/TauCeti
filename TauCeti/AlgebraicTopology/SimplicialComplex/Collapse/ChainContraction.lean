/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.ElementaryCollapse
public import Mathlib.Data.Finset.Grade

/-!
# The chain-level contraction of an elementary collapse

Let `(σ, τ)` be a free pair of an abstract simplicial complex `K` with linearly ordered vertices,
so that `τ` adds one vertex to `σ` and the only faces containing `σ` are `σ` and `τ`. On the
ordered simplicial chains of `K` define the degree-raising map `h` by
`h [σ] = ε [τ]`, where `ε = ±1` is the coefficient of `[σ]` in `∂ [τ]`, and `h = 0` on every other
cell; then put `p = id - ∂ h - h ∂`. This file proves, in every degree and over every ring:

* `h ∘ h = 0` (`IsFreePair.chainHomotopy_comp_chainHomotopy`);
* `p` commutes with the boundary (`IsFreePair.boundary_comp_chainRetraction`);
* `p` kills the coefficients of `[σ]` and `[τ]` (`IsFreePair.chainRetraction_apply_lower`,
  `IsFreePair.chainRetraction_apply_upper`), so it lands in the chains of the complex left by the
  collapse;
* `p` is the identity on chains without `[σ]` and `[τ]` (`IsFreePair.chainRetraction_eq_self`).

Thus `p` is a chain retraction onto the chains of the collapsed complex, and `id - p = ∂ h + h ∂`
is an explicit chain homotopy, with `h` given cell by cell; no homotopy is assumed.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Definition 3.31 (chain
  homotopy) and Definition 6.13 (elementary collapse).
-/

public section

noncomputable section

open Finsupp

universe u v

namespace PreAbstractSimplicialComplex.IsFreePair

open _root_.AbstractSimplicialComplex TauCeti TauCeti.OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι} {σ τ : Finset ι}
  (h : IsFreePair K.toPreAbstractSimplicialComplex σ τ) (R : Type v) [Ring R]

omit [LinearOrder ι] in
/-- The upper face `τ`, as a cell one dimension above a cell `d` whose vertex set is `σ`. -/
@[expose] def upperCell {n : ℕ} (d : RealizationCell K n) (hd : d.val.val = σ) :
    RealizationCell K (n + 1) :=
  ⟨⟨τ, h.upper_mem⟩, by
    rw [← (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset h.covBy)), ← hd, d.property]⟩

omit [LinearOrder ι] in
@[simp]
theorem upperCell_val {n : ℕ} (d : RealizationCell K n) (hd : d.val.val = σ) :
    (h.upperCell d hd).val.val = τ :=
  rfl

/-- The only cell one dimension above `σ` with a nonzero boundary coefficient on `σ` is `τ`. -/
theorem eq_upperCell_of_boundaryCell_ne_zero {n : ℕ} {d : RealizationCell K n}
    (hd : d.val.val = σ) {e : RealizationCell K (n + 1)} (he : boundaryCell R e d ≠ 0) :
    e = h.upperCell d hd := by
  by_contra hne
  apply he
  refine boundaryCell_apply_eq_zero_of_not_subset R e d fun hsub => hne ?_
  rcases h.eq_lower_or_eq_upper e.val.property (hd ▸ hsub) with h₁ | h₁
  · have hcard := congrArg Finset.card h₁
    rw [e.property, ← hd, d.property] at hcard
    omega
  · exact RealizationCell.ext h₁

/-- The coefficient `ε` of `σ` in the boundary of `τ` squares to `1`. -/
theorem boundaryCell_upperCell_mul_self {n : ℕ} (d : RealizationCell K n) (hd : d.val.val = σ) :
    boundaryCell R (h.upperCell d hd) d * boundaryCell R (h.upperCell d hd) d = 1 := by
  obtain ⟨j, hj⟩ := ((h.upperCell d hd).exists_face_eq_iff_subset d).mpr
    (by rw [upperCell_val, hd]; exact h.lower_ssubset_upper.subset)
  have hb := boundaryCell_apply_face R (h.upperCell d hd) j
  rw [hj] at hb
  rw [hb, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The coefficient of `σ` in a boundary is `ε` times the coefficient of `τ`. -/
theorem boundary_apply_lower {n : ℕ} (c : OrderedSimplicialChain K R (n + 1))
    (d : RealizationCell K n) (hd : d.val.val = σ) :
    boundary R n c d = c (h.upperCell d hd) * boundaryCell R (h.upperCell d hd) d := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_apply, hx, hy, add_apply, add_mul]
  | single e a =>
    have hsingle : boundary R n (single e a) = a • boundaryCell R e := by
      rw [← smul_single_one, map_smul, boundary_single_one]
    rw [hsingle, smul_apply, smul_eq_mul]
    by_cases he : e = h.upperCell d hd
    · rw [he, single_eq_same]
    · rw [show single e a (h.upperCell d hd) = 0 by simp [he], zero_mul]
      by_cases hb : boundaryCell R e d = 0
      · rw [hb, mul_zero]
      · exact absurd (h.eq_upperCell_of_boundaryCell_ne_zero R hd hb) he

/-- The chain homotopy on one cell: `[σ] ↦ ε [τ]`, and `0` on every other cell. -/
def chainHomotopyCell {n : ℕ} (d : RealizationCell K n) : OrderedSimplicialChain K R (n + 1) :=
  if hd : d.val.val = σ then single (h.upperCell d hd) (boundaryCell R (h.upperCell d hd) d)
  else 0

/-- The chain homotopy `h` of the free pair, raising degree by one. -/
def chainHomotopy (n : ℕ) :
    OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain K R (n + 1) :=
  linearCombination R (h.chainHomotopyCell R)

/-- `h` vanishes on chains with no `[σ]` coefficient. -/
theorem chainHomotopy_eq_zero {n : ℕ} {c : OrderedSimplicialChain K R n}
    (hc : ∀ d : RealizationCell K n, d.val.val = σ → c d = 0) : h.chainHomotopy R n c = 0 := by
  rw [chainHomotopy, linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [chainHomotopyCell]
  split_ifs with hd
  · rw [hc d hd, zero_smul]
  · rw [smul_zero]

/-- The image of `h` only has coefficients on `[τ]`. -/
theorem chainHomotopy_apply_eq_zero {n : ℕ} (c : OrderedSimplicialChain K R n)
    {e : RealizationCell K (n + 1)} (he : e.val.val ≠ τ) : h.chainHomotopy R n c e = 0 := by
  rw [chainHomotopy, linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [chainHomotopyCell]
  split_ifs with hd
  · have hne : h.upperCell d hd ≠ e := fun heq => he (by rw [← heq]; rfl)
    simp [hne]
  · rw [smul_zero, zero_apply]

/-- On a degree containing `σ`, `h` is `c ↦ (c [σ] ε) [τ]`. -/
theorem chainHomotopy_eq_single {n : ℕ} (c : OrderedSimplicialChain K R n)
    (d : RealizationCell K n) (hd : d.val.val = σ) :
    h.chainHomotopy R n c =
      single (h.upperCell d hd) (c d * boundaryCell R (h.upperCell d hd) d) := by
  rw [chainHomotopy, linearCombination_apply]
  refine (Finsupp.sum_eq_single d (fun d' _ hne => ?_) (fun _ => ?_)).trans ?_
  · have hd' : d'.val.val ≠ σ := fun hd' => hne (RealizationCell.ext (hd'.trans hd.symm))
    simp only [chainHomotopyCell, hd', dite_false, smul_zero]
  · rw [zero_smul]
  · simp only [chainHomotopyCell, hd, dite_true, smul_single, smul_eq_mul]

/-- **`h ∘ h = 0`.** -/
theorem chainHomotopy_comp_chainHomotopy (n : ℕ) :
    h.chainHomotopy R (n + 1) ∘ₗ h.chainHomotopy R n = 0 := by
  refine LinearMap.ext fun c => h.chainHomotopy_eq_zero R fun d hd => ?_
  refine h.chainHomotopy_apply_eq_zero R c fun hdτ => ?_
  exact h.lower_ssubset_upper.ne (hd.symm.trans hdτ)

/-- The chain retraction `p = id - ∂ h - h ∂` of the free pair. -/
def chainRetraction : (n : ℕ) → OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain K R n
  | 0 => LinearMap.id - boundary R 0 ∘ₗ h.chainHomotopy R 0
  | n + 1 => LinearMap.id - boundary R (n + 1) ∘ₗ h.chainHomotopy R (n + 1) -
      h.chainHomotopy R n ∘ₗ boundary R n

/-- In degree `0` the chain retraction is `id - ∂ h`. -/
theorem chainRetraction_zero :
    h.chainRetraction R 0 = LinearMap.id - boundary R 0 ∘ₗ h.chainHomotopy R 0 := by
  simp only [chainRetraction]

/-- In positive degree the chain retraction is `id - ∂ h - h ∂`. -/
theorem chainRetraction_succ (n : ℕ) :
    h.chainRetraction R (n + 1) = LinearMap.id - boundary R (n + 1) ∘ₗ h.chainHomotopy R (n + 1) -
      h.chainHomotopy R n ∘ₗ boundary R n := by
  simp only [chainRetraction]

/-- **`p` is a chain map.** -/
theorem boundary_comp_chainRetraction (n : ℕ) :
    boundary R n ∘ₗ h.chainRetraction R (n + 1) = h.chainRetraction R n ∘ₗ boundary R n := by
  have hbb (m : ℕ) (c : OrderedSimplicialChain K R (m + 2)) :
      boundary R m (boundary R (m + 1) c) = 0 :=
    LinearMap.congr_fun (boundary_boundary R m) c
  refine LinearMap.ext fun c => ?_
  cases n with
  | zero =>
    simp only [chainRetraction, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, hbb, sub_zero]
  | succ m =>
    simp only [chainRetraction, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, hbb, map_zero, sub_zero]

/-- **`p` kills `[σ]`.** -/
theorem chainRetraction_apply_lower {n : ℕ} (c : OrderedSimplicialChain K R n)
    (d : RealizationCell K n) (hd : d.val.val = σ) : h.chainRetraction R n c d = 0 := by
  have hmain : boundary R n (h.chainHomotopy R n c) d = c d := by
    cases n with
    | zero => ?_
    | succ m => ?_
    all_goals
      rw [h.boundary_apply_lower R _ d hd, h.chainHomotopy_eq_single R c d hd, single_eq_same,
        mul_assoc, h.boundaryCell_upperCell_mul_self R d hd, mul_one]
  cases n with
  | zero =>
    simp only [chainRetraction, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      sub_apply]
    rw [hmain, sub_self]
  | succ m =>
    simp only [chainRetraction, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      sub_apply]
    rw [hmain, h.chainHomotopy_apply_eq_zero R _ (fun hdτ => h.lower_ssubset_upper.ne
      (hd.symm.trans hdτ)), sub_self, sub_zero]

omit [LinearOrder ι] in
/-- The lower face `σ`, as a cell one dimension below a cell `e` whose vertex set is `τ`. -/
@[expose] def lowerCell {n : ℕ} (e : RealizationCell K (n + 1)) (he : e.val.val = τ) :
    RealizationCell K n :=
  ⟨⟨σ, h.lower_mem⟩, by
    -- The cardinality condition is stated on the underlying finset of the face `⟨σ, _⟩`.
    change σ.card = n + 1
    have hcard := (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset h.covBy))
    rw [← he, e.property] at hcard
    omega⟩

omit [LinearOrder ι] in
@[simp]
theorem lowerCell_val {n : ℕ} (e : RealizationCell K (n + 1)) (he : e.val.val = τ) :
    (h.lowerCell e he).val.val = σ :=
  rfl

omit [LinearOrder ι] in
theorem upperCell_lowerCell {n : ℕ} (e : RealizationCell K (n + 1)) (he : e.val.val = τ) :
    h.upperCell (h.lowerCell e he) rfl = e :=
  RealizationCell.ext he.symm

/-- **`p` kills `[τ]`.** -/
theorem chainRetraction_apply_upper {n : ℕ} (c : OrderedSimplicialChain K R (n + 1))
    (e : RealizationCell K (n + 1)) (he : e.val.val = τ) :
    h.chainRetraction R (n + 1) c e = 0 := by
  have hnone : h.chainHomotopy R (n + 1) c = 0 := h.chainHomotopy_eq_zero R fun d hd => by
    have hcard := (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset h.covBy))
    rw [← he, e.property, ← hd, d.property] at hcard
    omega
  have hmain : h.chainHomotopy R n (boundary R n c) e = c e := by
    rw [h.chainHomotopy_eq_single R _ (h.lowerCell e he) rfl, upperCell_lowerCell, single_eq_same,
      h.boundary_apply_lower R c (h.lowerCell e he) rfl, upperCell_lowerCell, mul_assoc]
    have hε := h.boundaryCell_upperCell_mul_self R (h.lowerCell e he) rfl
    rw [upperCell_lowerCell] at hε
    rw [hε, mul_one]
  simp only [chainRetraction, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    sub_apply, hnone, map_zero, sub_zero, hmain, sub_self]

/-- **`p` is the identity on chains without `[σ]` and `[τ]`**, the chains of the collapsed
complex. -/
theorem chainRetraction_eq_self {n : ℕ} {c : OrderedSimplicialChain K R n}
    (hc : ∀ d : RealizationCell K n, d.val.val = σ ∨ d.val.val = τ → c d = 0) :
    h.chainRetraction R n c = c := by
  have h₁ : h.chainHomotopy R n c = 0 := h.chainHomotopy_eq_zero R fun d hd => hc d (Or.inl hd)
  cases n with
  | zero =>
    simp only [chainRetraction, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      h₁, map_zero, sub_zero]
  | succ m =>
    have h₂ : h.chainHomotopy R m (boundary R m c) = 0 := h.chainHomotopy_eq_zero R fun d hd => by
      rw [h.boundary_apply_lower R c d hd, hc _ (Or.inr rfl), zero_mul]
    simp only [chainRetraction, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      h₁, h₂, map_zero, sub_zero]

/-- **The chain homotopy formula** `id - p = ∂ h + h ∂`, in positive degree. -/
theorem id_sub_chainRetraction (n : ℕ) :
    LinearMap.id - h.chainRetraction R (n + 1) =
      boundary R (n + 1) ∘ₗ h.chainHomotopy R (n + 1) + h.chainHomotopy R n ∘ₗ boundary R n := by
  simp only [chainRetraction]
  abel

/-- `p` is idempotent: it is a retraction onto the chains of the collapsed complex. -/
theorem chainRetraction_chainRetraction {n : ℕ} (c : OrderedSimplicialChain K R n) :
    h.chainRetraction R n (h.chainRetraction R n c) = h.chainRetraction R n c := by
  refine h.chainRetraction_eq_self R fun d hd => ?_
  rcases hd with hd | hd
  · exact h.chainRetraction_apply_lower R c d hd
  · cases n with
    | zero =>
      have hcard := (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset h.covBy))
      have hσ := h.lower_mem
      have hne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
      rw [← hd, d.property] at hcard
      have := hne.card_pos
      omega
    | succ m => exact h.chainRetraction_apply_upper R c d hd

end PreAbstractSimplicialComplex.IsFreePair
