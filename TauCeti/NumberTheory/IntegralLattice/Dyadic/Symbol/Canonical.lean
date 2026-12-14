/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Compartment
import TauCeti.NumberTheory.LegendreSymbol.ZModChar

/-!
# Trains, signways and the canonical `2`-adic symbol

Sign walking moves signs between the constituents of a Conway–Sloane `2`-adic symbol, but not
arbitrarily far. Conway and Sloane cut a symbol into *trains*: there is a train break between the
scales `2 ^ j` and `2 ^ (j + 1)` when neither constituent is of type I, an empty constituent
counting as type II (`TauCeti.DyadicJordanProfile.IsTrainBreak`). Allcock, Gal and Mark observed
that signs cannot always walk along a whole train, and cut the trains further into *signways*:
a compartment `[q ^ {±1} (2q) ^ {±1}]` made of two constituents of rank one, whose compartment
oddity is not `±2`, is cut in the middle (`TauCeti.TwoAdicSymbol.IsSignwayBreak`). The signways are
the maximal runs of scales not separated by a signway break.

A symbol is in *canonical form* (`TauCeti.TwoAdicSymbol.IsCanonical`) when every constituent of
sign `-1` is the first nonempty constituent of its signway: all minus signs have been walked to the
left end of their signway, or cancelled. For symbols whose constituents of rank one have oddities
compatible with their signs (`TauCeti.TwoAdicSymbol.IsRankOneCompatible`), which is the case for
the symbol of every Jordan splitting
(`LinearMap.BilinForm.IsJordanSplitting.isRankOneCompatible_twoAdicSymbol`), the canonical form is
unique: two canonical symbols related by oddity fusion and sign walking have the same signs
(`TauCeti.TwoAdicSymbol.sign_eq_of_eqvGen_move`), and hence the same compartment oddities. So two
forms over `ℤ_[2]` with Jordan splittings whose symbols are canonical are isometric exactly when
the two symbols have the same ranks, types, signs and compartment oddities
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_of_isCanonical`). This is Allcock–Gal–Mark's
Corollary 6.4, which corrects the canonical form of Conway and Sloane, who walked signs along whole
trains.

The canonical form exists: every symbol with oddities compatible with its signs is related by
oddity fusion and sign walking to a canonical symbol with the same property
(`TauCeti.TwoAdicSymbol.exists_isCanonical_eqvGen_move`). So every Jordan splitting over
`ℤ_[2]` has a canonical symbol
(`LinearMap.BilinForm.IsJordanSplitting.exists_isCanonical_eqvGen_move`), and two forms are
isometric exactly when canonical symbols of theirs have the same ranks, types, signs and
compartment oddities
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_of_eqvGen_move_of_isCanonical`).

The uniqueness proof follows the invariants of `TauCeti.TwoAdicSymbol.eqvGen_move_iff`: at every
signway break `2 ^ j`, the parity of the number of minus signs at the scales up to `2 ^ j` is an
invariant. At a train break this is a difference of two partial signed oddities; in the middle of
a cut compartment it needs in addition that the oddities of its two constituents of rank one are
determined by their signs up to the compartment oddity. The existence proof walks the minus signs
down, the highest misplaced one first, each time to the previous nonempty constituent of its
signway. Between adjacent constituents of rank one, the walk is completed by oddity fusion, using
that the compartment oddity is `±2` or that a third constituent of type I lies next to them.

## Main definitions

* `TauCeti.DyadicJordanProfile.IsTrainBreak`: a break between two trains.
* `TauCeti.TwoAdicSymbol.IsSignwayBreak`: a break between two signways.
* `TauCeti.TwoAdicSymbol.IsCanonical`: every minus sign is at the start of its signway.
* `TauCeti.TwoAdicSymbol.IsRankOneCompatible`: the sign of every constituent of rank one is `χ₈`
  of its oddity.

## Main results

* `TauCeti.TwoAdicSymbol.isSignwayBreak_iff_of_eqvGen`: related symbols have the same signways.
* `TauCeti.TwoAdicSymbol.sign_eq_of_eqvGen_move`: related canonical symbols have the same signs.
* `TauCeti.TwoAdicSymbol.eqvGen_move_iff_of_isCanonical`: canonical symbols are related exactly
  when they have the same ranks, types, signs and compartment oddities.
* `TauCeti.TwoAdicSymbol.exists_isCanonical_eqvGen_move`: every symbol with oddities compatible
  with its signs is related to a canonical one.
* `LinearMap.BilinForm.IsJordanSplitting.exists_isCanonical_eqvGen_move`: every Jordan splitting
  over `ℤ_[2]` has a canonical symbol.
* `LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_of_eqvGen_move_of_isCanonical`: the
  canonical symbol is a complete isometry invariant of symmetric bilinear forms over `ℤ_[2]`, and
  `LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_of_isCanonical` is its case for
  splittings whose own symbols are canonical.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.5.
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  L'Enseignement Math. 66 (2020), §6, Lemma 6.1 and Corollary 6.4.
-/

public section

open ZMod

namespace TauCeti

namespace DyadicJordanProfile

variable (P : DyadicJordanProfile)

/-- There is a **train break** between the scales `2 ^ j` and `2 ^ (j + 1)` when neither of their
constituents is of type I; an empty constituent is not of type I. The trains of Conway and Sloane
are the maximal runs of scales not separated by a train break. -/
def IsTrainBreak (j : ℕ) : Prop :=
  j ∉ P.typeI ∧ j + 1 ∉ P.typeI

/-- Unfolding `TauCeti.DyadicJordanProfile.IsTrainBreak`. -/
theorem isTrainBreak_iff {j : ℕ} : P.IsTrainBreak j ↔ j ∉ P.typeI ∧ j + 1 ∉ P.typeI :=
  Iff.rfl

instance (j : ℕ) : Decidable (P.IsTrainBreak j) :=
  decidable_of_iff _ (P.isTrainBreak_iff).symm

/-- Above every scale there is a train break. -/
private theorem exists_le_isTrainBreak (i : ℕ) : ∃ j, i ≤ j ∧ P.IsTrainBreak j := by
  have h (n : ℕ) (hn : i + P.ranks.support.sup id < n) : n ∉ P.typeI := fun hmem ↦ by
    have := Finset.le_sup (f := id) (P.typeI_subset_support hmem)
    simp only [id_eq] at this
    omega
  exact ⟨i + P.ranks.support.sup id + 1, by omega, h _ (by omega), h _ (by omega)⟩

end DyadicJordanProfile

namespace TwoAdicSymbol

variable {S T : TwoAdicSymbol}

/-- There is a **signway break** between the scales `2 ^ j` and `2 ^ (j + 1)` when there is a
train break there, or when the constituents of these two scales form a compartment of two
constituents of rank one whose compartment oddity is not `±2`. The signways of Allcock–Gal–Mark
(§6) are the maximal runs of scales not separated by a signway break: by their Lemma 6.1, a sign
walk between symbols of lattices never crosses one. The calculus `TauCeti.TwoAdicSymbol.Move` on
unconstrained symbols can cross the middle of such a compartment, through symbols that are not
`TauCeti.TwoAdicSymbol.IsRankOneCompatible`. -/
def IsSignwayBreak (S : TwoAdicSymbol) (j : ℕ) : Prop :=
  S.IsTrainBreak j ∨ S.IsCompartment j (j + 1) ∧ S.ranks j = 1 ∧ S.ranks (j + 1) = 1 ∧
    S.compartmentOddity j (j + 1) ≠ 2 ∧ S.compartmentOddity j (j + 1) ≠ -2

/-- Unfolding `TauCeti.TwoAdicSymbol.IsSignwayBreak`. -/
theorem isSignwayBreak_iff {j : ℕ} :
    S.IsSignwayBreak j ↔ S.IsTrainBreak j ∨ S.IsCompartment j (j + 1) ∧ S.ranks j = 1 ∧
      S.ranks (j + 1) = 1 ∧ S.compartmentOddity j (j + 1) ≠ 2 ∧
        S.compartmentOddity j (j + 1) ≠ -2 :=
  Iff.rfl

instance (S : TwoAdicSymbol) (j : ℕ) : Decidable (S.IsSignwayBreak j) :=
  decidable_of_iff _ isSignwayBreak_iff.symm

/-- A train break is a signway break. -/
theorem IsSignwayBreak.of_isTrainBreak {j : ℕ} (h : S.IsTrainBreak j) : S.IsSignwayBreak j :=
  Or.inl h

/-- A `2`-adic symbol is in **canonical form** when every constituent of sign `-1` is the first
nonempty constituent of its signway: every nonempty constituent of smaller scale is separated from
it by a signway break. -/
def IsCanonical (S : TwoAdicSymbol) : Prop :=
  ∀ i, S.sign i = true → ∀ k < i, S.ranks k ≠ 0 → ∃ j, k ≤ j ∧ j < i ∧ S.IsSignwayBreak j

/-- Unfolding `TauCeti.TwoAdicSymbol.IsCanonical`. -/
theorem isCanonical_iff : S.IsCanonical ↔
    ∀ i, S.sign i = true → ∀ k < i, S.ranks k ≠ 0 → ∃ j, k ≤ j ∧ j < i ∧ S.IsSignwayBreak j :=
  Iff.rfl

/-- The constituents of rank one of `S` have **oddities compatible with their signs**: the sign of
each is `χ₈` of its oddity. A constituent `⟨u⟩` of rank one has sign `χ₈ u` and oddity `u`, so the
symbol of every Jordan splitting has this property
(`LinearMap.BilinForm.IsJordanSplitting.isRankOneCompatible_twoAdicSymbol`). -/
def IsRankOneCompatible (S : TwoAdicSymbol) : Prop :=
  ∀ i, S.ranks i = 1 → χ₈ (S.oddity i) = if S.sign i then -1 else 1

/-- Unfolding `TauCeti.TwoAdicSymbol.IsRankOneCompatible`. -/
theorem isRankOneCompatible_iff : S.IsRankOneCompatible ↔
    ∀ i, S.ranks i = 1 → χ₈ (S.oddity i) = if S.sign i then -1 else 1 :=
  Iff.rfl

/-! ### Signs up to a scale and prefix sums of the invariants -/

/-- `4` times the number of minus signs at the scales up to `2 ^ j`, modulo `8`. -/
private def signCount (S : TwoAdicSymbol) (j : ℕ) : ZMod (2 ^ 3) :=
  ∑ i ∈ Finset.range (j + 1), if S.sign i then 4 else 0

private theorem signCount_succ (S : TwoAdicSymbol) (j : ℕ) :
    signCount S (j + 1) = signCount S j + if S.sign (j + 1) then 4 else 0 :=
  Finset.sum_range_succ _ _

private theorem two_mul_signCount (S : TwoAdicSymbol) (j : ℕ) : 2 * signCount S j = 0 := by
  rw [signCount, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> decide

/-- The sum of the oddities and of `signCount` at the scales below `2 ^ n`. Its value at `j + 1`
is the partial signed oddity at `2 ^ j`. -/
private def prefixSum (S : TwoAdicSymbol) (n : ℕ) : ZMod (2 ^ 3) :=
  ∑ i ∈ Finset.range n, (S.oddity i + signCount S i)

private theorem prefixSum_succ (S : TwoAdicSymbol) (n : ℕ) :
    prefixSum S (n + 1) = prefixSum S n + (S.oddity n + signCount S n) :=
  Finset.sum_range_succ _ _

private theorem partialSignedOddity_eq_prefixSum (S : TwoAdicSymbol) (j : ℕ) :
    S.partialSignedOddity j = prefixSum S (j + 1) := by
  induction j with
  | zero => simp [partialSignedOddity_def, prefixSum, signCount]
  | succ j ih =>
    rw [prefixSum_succ, ← ih, partialSignedOddity_def, partialSignedOddity_def,
      ← Nat.range_succ_eq_Iic, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, signCount,
      Finset.sum_range_succ (fun i ↦ if S.sign i then (4 : ZMod (2 ^ 3)) else 0)]
    -- Moving the scale `2 ^ j` one step further away changes the contribution of a sign to a
    -- partial signed oddity by `4`.
    have hstep (n : ℕ) (b : Bool) :
        (if Odd (n + 1) ∧ b = true then (4 : ZMod (2 ^ 3)) else 0) =
          (if Odd n ∧ b = true then 4 else 0) + if b then 4 else 0 := by
      have h : (4 : ZMod (2 ^ 3)) + 4 = 0 := by decide
      cases b <;> by_cases hn : Odd n <;> simp [hn, Nat.odd_add_one, h]
    have hsum : ∑ i ∈ Finset.range (j + 1),
        (S.oddity i + if Odd (j + 1 + 1 - i) ∧ S.sign i = true then 4 else 0) =
        ∑ i ∈ Finset.range (j + 1),
          ((S.oddity i + if Odd (j + 1 - i) ∧ S.sign i = true then 4 else 0) +
            if S.sign i then 4 else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' : j + 1 + 1 - i = j + 1 - i + 1 := by have := Finset.mem_range.mp hi; omega
        rw [hi', hstep, add_assoc]
    rw [hsum, Finset.sum_add_distrib, Nat.add_sub_cancel_left]
    simp only [odd_one, true_and]
    ring

/-- Symbols with the invariants of `eqvGen_move_iff` have the same prefix sums at the scales not of
type I. -/
private theorem prefixSum_eq (hinv : ∀ j, j + 1 ∉ S.typeI →
    S.partialSignedOddity j = T.partialSignedOddity j) {n : ℕ} (hn : n ∉ S.typeI) :
    prefixSum S n = prefixSum T n := by
  rcases n with _ | j
  · simp [prefixSum]
  · rw [← partialSignedOddity_eq_prefixSum, ← partialSignedOddity_eq_prefixSum, hinv j hn]

/-- Twice the prefix sum at the left end of a compartment is an invariant. -/
private theorem two_mul_prefixSum_eq (hinv : ∀ j, j + 1 ∉ S.typeI →
    S.partialSignedOddity j = T.partialSignedOddity j) {c : ℕ}
    (hc : c = 0 ∨ c - 1 ∉ S.typeI) (hcT : c - 1 ∉ S.typeI → c - 1 ∉ T.typeI) :
    2 * prefixSum S c = 2 * prefixSum T c := by
  rcases c with _ | k
  · simp [prefixSum]
  · have hk : k ∉ S.typeI := by simpa using hc
    rw [prefixSum_succ, prefixSum_succ, prefixSum_eq hinv hk,
      S.oddity_eq_zero_of_notMem_typeI k hk,
      T.oddity_eq_zero_of_notMem_typeI k (by simpa using hcT hk)]
    simp only [mul_add, two_mul_signCount]

/-- Twice the oddity of a run of scales is twice the difference of the prefix sums at its ends. -/
private theorem two_mul_compartmentOddity (S : TwoAdicSymbol) {c d : ℕ} (hcd : c ≤ d + 1) :
    2 * S.compartmentOddity c d = 2 * prefixSum S (d + 1) - 2 * prefixSum S c := by
  rw [compartmentOddity_def, ← Finset.Ico_add_one_right_eq_Icc, prefixSum, prefixSum, ← mul_sub,
    ← Finset.sum_Ico_eq_sub _ hcd, Finset.sum_add_distrib]
  simp [mul_add, Finset.mul_sum, Finset.sum_eq_zero fun i _ ↦ two_mul_signCount S i]

/-- **Compartment oddities modulo `4` are invariants.** -/
private theorem two_mul_compartmentOddity_eq (hprofile : S.toDyadicJordanProfile =
    T.toDyadicJordanProfile) (hinv : ∀ j, j + 1 ∉ S.typeI →
    S.partialSignedOddity j = T.partialSignedOddity j) {c d : ℕ} (h : S.IsCompartment c d) :
    2 * S.compartmentOddity c d = 2 * T.compartmentOddity c d := by
  obtain ⟨hcd, -, hc, hd⟩ := (S.isCompartment_iff).mp h
  have htypeI := (DyadicJordanProfile.ext_iff.mp hprofile).2
  rw [two_mul_compartmentOddity S (by omega), two_mul_compartmentOddity T (by omega),
    two_mul_prefixSum_eq hinv hc fun h ↦ htypeI ▸ h, prefixSum_eq hinv hd]

/-- Symbols with the same invariants have the same signway breaks. -/
private theorem isSignwayBreak_iff_of_invariants (hprofile : S.toDyadicJordanProfile =
    T.toDyadicJordanProfile) (hinv : ∀ j, j + 1 ∉ S.typeI →
    S.partialSignedOddity j = T.partialSignedOddity j) (j : ℕ) :
    S.IsSignwayBreak j ↔ T.IsSignwayBreak j := by
  have hranks := (DyadicJordanProfile.ext_iff.mp hprofile).1
  -- In `ZMod 8`, the elements `±2` are those with double `4`.
  have h24 : ∀ x : ZMod (2 ^ 3), x ≠ 2 ∧ x ≠ -2 ↔ 2 * x ≠ 4 := by decide
  rw [isSignwayBreak_iff, isSignwayBreak_iff, h24, h24, ← hprofile, hranks]
  refine or_congr_right ⟨fun ⟨h, h₁⟩ ↦ ⟨h, ?_⟩, fun ⟨h, h₁⟩ ↦ ⟨h, ?_⟩⟩
  · rwa [← two_mul_compartmentOddity_eq hprofile hinv h]
  · rwa [two_mul_compartmentOddity_eq hprofile hinv (hprofile ▸ h)]

/-- At a train break, the number of minus signs up to the break is an invariant modulo `2`. -/
private theorem signCount_eq_of_isTrainBreak (hprofile : S.toDyadicJordanProfile =
    T.toDyadicJordanProfile) (hinv : ∀ j, j + 1 ∉ S.typeI →
    S.partialSignedOddity j = T.partialSignedOddity j) {j : ℕ} (h : S.IsTrainBreak j) :
    signCount S j = signCount T j := by
  obtain ⟨hj, hj₁⟩ := h
  have htypeI := (DyadicJordanProfile.ext_iff.mp hprofile).2
  have h₁ := prefixSum_eq hinv hj₁
  rw [prefixSum_succ, prefixSum_succ, prefixSum_eq hinv hj,
    S.oddity_eq_zero_of_notMem_typeI j hj,
    T.oddity_eq_zero_of_notMem_typeI j (by rwa [← htypeI])] at h₁
  simpa using h₁

/-- The oddities of a compartment of two constituents of rank one with compatible signs and
compartment oddity not `±2` are determined by its signs. -/
private theorem oddity_add_oddity_succ (hS : S.IsRankOneCompatible) {c : ℕ}
    (hc : S.ranks c = 1) (hc₁ : S.ranks (c + 1) = 1) (h2 : S.compartmentOddity c (c + 1) ≠ 2)
    (h2' : S.compartmentOddity c (c + 1) ≠ -2) :
    S.oddity c + S.oddity (c + 1) =
      (if S.sign c then 4 else 0) + if S.sign (c + 1) then 4 else 0 := by
  rw [compartmentOddity_def, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
    Finset.sum_singleton] at h2 h2'
  exact (by decide : ∀ (a b : ZMod (2 ^ 3)) (s t : Bool),
    χ₈ a = (if s then -1 else 1) → χ₈ b = (if t then -1 else 1) → a + b ≠ 2 → a + b ≠ -2 →
      a + b = (if s then 4 else 0) + if t then 4 else 0) _ _ _ _ (hS c hc) (hS (c + 1) hc₁) h2 h2'

/-- In the middle `2 ^ c` of a compartment cut by a signway break, the number of minus signs at the
scales up to `2 ^ c` is an invariant modulo `2`, for symbols with compatible signs. -/
private theorem signCount_eq_of_isCompartment (hS : S.IsRankOneCompatible)
    (hT : T.IsRankOneCompatible) (hprofile : S.toDyadicJordanProfile = T.toDyadicJordanProfile)
    (hinv : ∀ j, j + 1 ∉ S.typeI → S.partialSignedOddity j = T.partialSignedOddity j) {c : ℕ}
    (h : S.IsCompartment c (c + 1)) (hc : S.ranks c = 1) (hc₁ : S.ranks (c + 1) = 1)
    (h2 : S.compartmentOddity c (c + 1) ≠ 2) (h2' : S.compartmentOddity c (c + 1) ≠ -2) :
    signCount S c = signCount T c := by
  have hranks := (DyadicJordanProfile.ext_iff.mp hprofile).1
  have htypeI := (DyadicJordanProfile.ext_iff.mp hprofile).2
  have hT2 : T.compartmentOddity c (c + 1) ≠ 2 ∧ T.compartmentOddity c (c + 1) ≠ -2 := by
    -- In `ZMod 8`, the elements `±2` are those with double `4`, and the doubles agree.
    exact (by decide : ∀ x y : ZMod (2 ^ 3), x ≠ 2 → x ≠ -2 → 2 * x = 2 * y → y ≠ 2 ∧ y ≠ -2)
      _ _ h2 h2' (two_mul_compartmentOddity_eq hprofile hinv h)
  obtain ⟨-, -, hcI, hdI⟩ := (S.isCompartment_iff).mp h
  have h4 (b : Bool) : 2 * (if b then (4 : ZMod (2 ^ 3)) else 0) = 0 := by cases b <;> decide
  -- Across the compartment, the prefix sum gains `4` exactly when the first sign is `-1`.
  have key (U : TwoAdicSymbol) (hU : U.IsRankOneCompatible) (hUc : U.ranks c = 1)
      (hUc₁ : U.ranks (c + 1) = 1) (hU2 : U.compartmentOddity c (c + 1) ≠ 2)
      (hU2' : U.compartmentOddity c (c + 1) ≠ -2) :
      prefixSum U (c + 1 + 1) = prefixSum U c + if U.sign c then 4 else 0 := by
    rw [prefixSum_succ, prefixSum_succ, signCount_succ]
    linear_combination oddity_add_oddity_succ hU hUc hUc₁ hU2 hU2' + two_mul_signCount U c +
      h4 (U.sign (c + 1))
  have hkey := (key S hS hc hc₁ h2 h2').symm.trans ((prefixSum_eq hinv hdI).trans
    (key T hT (hranks ▸ hc) (hranks ▸ hc₁) hT2.1 hT2.2))
  rcases c with _ | k
  · simpa [prefixSum, signCount] using hkey
  · have hk : k ∉ S.typeI := by simpa using hcI
    rw [prefixSum_succ, prefixSum_succ, prefixSum_eq hinv hk,
      S.oddity_eq_zero_of_notMem_typeI k hk,
      T.oddity_eq_zero_of_notMem_typeI k (by rwa [← htypeI])] at hkey
    rw [signCount_succ, signCount_succ]
    linear_combination hkey

/-- At every signway break `2 ^ j`, the number of minus signs at the scales up to `2 ^ j` is an
invariant modulo `2`, for symbols with compatible signs. -/
private theorem signCount_eq_of_isSignwayBreak (hS : S.IsRankOneCompatible)
    (hT : T.IsRankOneCompatible) (hprofile : S.toDyadicJordanProfile = T.toDyadicJordanProfile)
    (hinv : ∀ j, j + 1 ∉ S.typeI → S.partialSignedOddity j = T.partialSignedOddity j) {j : ℕ}
    (h : S.IsSignwayBreak j) : signCount S j = signCount T j := by
  rcases isSignwayBreak_iff.mp h with h | ⟨h, hc, hc₁, h2, h2'⟩
  · exact signCount_eq_of_isTrainBreak hprofile hinv h
  · exact signCount_eq_of_isCompartment hS hT hprofile hinv h hc hc₁ h2 h2'

/-- Canonical symbols with the same ranks and signway breaks, and the same numbers of minus signs
modulo `2` up to every signway break, have the same signs. -/
private theorem sign_eq_of_signCount_eq (hS : S.IsCanonical) (hT : T.IsCanonical)
    (hranks : S.ranks = T.ranks) (hbreak : ∀ j, S.IsSignwayBreak j ↔ T.IsSignwayBreak j)
    (hcount : ∀ j, S.IsSignwayBreak j → signCount S j = signCount T j) : S.sign = T.sign := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
  by_cases hi : S.ranks i = 0
  · rw [S.sign_eq_false_of_ranks_eq_zero i hi, T.sign_eq_false_of_ranks_eq_zero i (hranks ▸ hi)]
  -- The first signway break `2 ^ j` at or above `2 ^ i`.
  have hex : ∃ j, i ≤ j ∧ S.IsSignwayBreak j := by
    obtain ⟨j, hij, hj⟩ := S.exists_le_isTrainBreak i
    exact ⟨j, hij, .of_isTrainBreak hj⟩
  obtain ⟨hij, hj⟩ := Nat.find_spec hex
  -- Above `2 ^ i` and up to that break, a canonical symbol has no minus sign.
  have hfalse (U : TwoAdicSymbol) (hU : U.IsCanonical) (hUi : U.ranks i ≠ 0)
      (hUbreak : ∀ j, U.IsSignwayBreak j → S.IsSignwayBreak j) :
      ∀ k ∈ Finset.Ico (i + 1) (Nat.find hex + 1), U.sign k = false := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    by_contra hne
    obtain ⟨j, hij, hjk, hj⟩ := hU k (by simpa using hne) i (by omega) hUi
    have hjlt : j < Nat.find hex := by omega
    exact Nat.find_min hex hjlt ⟨hij, hUbreak j hj⟩
  -- So the minus signs up to the break are those below `2 ^ i`, and the one at `2 ^ i`.
  have hsplit (U : TwoAdicSymbol)
      (hU : ∀ k ∈ Finset.Ico (i + 1) (Nat.find hex + 1), U.sign k = false) :
      signCount U (Nat.find hex) =
        (∑ k ∈ Finset.range i, if U.sign k then 4 else 0) + if U.sign i then 4 else 0 := by
    have hilt : i < Nat.find hex + 1 := by omega
    rw [signCount, ← Finset.sum_range_add_sum_Ico _ hilt.le, Finset.sum_eq_sum_Ico_succ_bot hilt,
      Finset.sum_eq_zero (s := Finset.Ico (i + 1) (Nat.find hex + 1)) fun k hk ↦ by
        simp [hU k hk], add_zero]
  have h := hcount _ hj
  rw [hsplit S (hfalse S hS hi fun _ ↦ id),
    hsplit T (hfalse T hT (hranks ▸ hi) fun j ↦ (hbreak j).mpr),
    Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)], add_right_inj] at h
  revert h; cases S.sign i <;> cases T.sign i <;> decide

/-- **Related symbols have the same signways.** Oddity fusion and sign walking do not change the
signway breaks: they change neither the ranks nor the types, nor any compartment oddity modulo
`4`. -/
theorem isSignwayBreak_iff_of_eqvGen (h : Relation.EqvGen Move S T) (j : ℕ) :
    S.IsSignwayBreak j ↔ T.IsSignwayBreak j :=
  isSignwayBreak_iff_of_invariants (eqvGen_move_iff.mp h).1 (eqvGen_move_iff.mp h).2 j

/-- **Canonical symbols have invariant signs** (Allcock–Gal–Mark, Corollary 6.4). Two canonical
`2`-adic symbols whose constituents of rank one have oddities compatible with their signs, and
which are related by oddity fusion and sign walking, have the same signs. -/
theorem sign_eq_of_eqvGen_move (hS : S.IsCanonical) (hT : T.IsCanonical)
    (hS₁ : S.IsRankOneCompatible) (hT₁ : T.IsRankOneCompatible) (h : Relation.EqvGen Move S T) :
    S.sign = T.sign := by
  obtain ⟨hprofile, hinv⟩ := eqvGen_move_iff.mp h
  exact sign_eq_of_signCount_eq hS hT (DyadicJordanProfile.ext_iff.mp hprofile).1
    (isSignwayBreak_iff_of_invariants hprofile hinv)
    fun j hj ↦ signCount_eq_of_isSignwayBreak hS₁ hT₁ hprofile hinv hj

/-- **Uniqueness of the canonical symbol** (Allcock–Gal–Mark, Corollary 6.4). Two canonical
`2`-adic symbols whose constituents of rank one have oddities compatible with their signs are
related by oddity fusion and sign walking if and only if they have the same ranks, types and signs
and the same oddity on every compartment. -/
theorem eqvGen_move_iff_of_isCanonical (hS : S.IsCanonical) (hT : T.IsCanonical)
    (hS₁ : S.IsRankOneCompatible) (hT₁ : T.IsRankOneCompatible) :
    Relation.EqvGen Move S T ↔ S.toDyadicJordanProfile = T.toDyadicJordanProfile ∧
      S.sign = T.sign ∧
        ∀ c d, S.IsCompartment c d → S.compartmentOddity c d = T.compartmentOddity c d := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hs, ho⟩ ↦ (eqvGen_move_iff_of_sign_eq hs).mpr ⟨hp, ho⟩⟩
  have hs := sign_eq_of_eqvGen_move hS hT hS₁ hT₁ h
  obtain ⟨hp, ho⟩ := (eqvGen_move_iff_of_sign_eq hs).mp h
  exact ⟨hp, hs, ho⟩

/-! ### Existence of the canonical form -/

/-- The symbol with the ranks and types of `S`, and with the signs `s` and the oddities `t`. -/
private def withSignOddity (S : TwoAdicSymbol) (s : ℕ → Bool) (t : ℕ → ZMod (2 ^ 3))
    (hs : ∀ i, S.ranks i = 0 → s i = false) (ht : ∀ i, i ∉ S.typeI → t i = 0) :
    TwoAdicSymbol where
  toDyadicJordanProfile := S.toDyadicJordanProfile
  sign := s
  oddity := t
  sign_eq_false_of_ranks_eq_zero := hs
  oddity_eq_zero_of_notMem_typeI := ht

/-- Changing the signs of two nonempty constituents keeps the empty constituents of sign `+1`. -/
private theorem flip_eq_false {p l : ℕ} (hp : S.ranks p ≠ 0) (hl : S.ranks l ≠ 0) (i : ℕ)
    (hi : S.ranks i = 0) : (if i = p ∨ i = l then !S.sign i else S.sign i) = false := by
  rw [ite_eq_right (by rintro (rfl | rfl) <;> contradiction)]
  exact S.sign_eq_false_of_ranks_eq_zero i hi


/-- A sign walk between the nonempty constituents of scales `2 ^ p` and `2 ^ l` that adds `4` to
the oddities at the scales satisfying `q`, among them every constituent of rank one of the two,
leads to a symbol with oddities compatible with its signs. -/
private theorem exists_walk (hS : S.IsRankOneCompatible) {p l : ℕ} (q : ℕ → Prop)
    [DecidablePred q] (hp : S.ranks p ≠ 0) (hl : S.ranks l ≠ 0) (hqI : ∀ i, q i → i ∈ S.typeI)
    (hq₁ : ∀ i, i = p ∨ i = l → S.ranks i = 1 → q i) (hq₂ : ∀ i, q i → i = p ∨ i = l)
    (hmove : ∀ T : TwoAdicSymbol, T.toDyadicJordanProfile = S.toDyadicJordanProfile →
      (∀ i, T.sign i = if i = p ∨ i = l then !S.sign i else S.sign i) →
      (∀ i, T.oddity i = S.oddity i + if q i then 4 else 0) → Move S T) :
    ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧
      ∀ i, T.sign i = if i = p ∨ i = l then !S.sign i else S.sign i := by
  refine ⟨S.withSignOddity (fun i ↦ if i = p ∨ i = l then !S.sign i else S.sign i)
    (fun i ↦ S.oddity i + if q i then 4 else 0) (flip_eq_false hp hl) fun i hi ↦ ?_, fun i hi ↦ ?_,
    .rel _ _ (hmove _ rfl (fun _ ↦ rfl) fun _ ↦ rfl), fun _ ↦ rfl⟩
  · rw [ite_eq_right fun h ↦ hi (hqI i h), add_zero]
    exact S.oddity_eq_zero_of_notMem_typeI i hi
  · simp only [withSignOddity] at hi ⊢
    by_cases hpl : i = p ∨ i = l
    · simp only [hpl, hq₁ i hpl hi, ↓reduceIte]
      rw [χ₈_add_four, hS i hi]
      cases S.sign i <;> simp
    · have hq : ¬q i := fun h ↦ hpl (hq₂ i h)
      simp only [hpl, hq, ↓reduceIte, add_zero]
      exact hS i hi

/-- Symbols with the same ranks, types and signs are related by oddity fusion when their oddities
differ only on a set `s` of scales that no scale `2 ^ (j + 1)` not of type I separates, and have
the same sum on `s`. -/
private theorem eqvGen_move_of_sum_oddity_eq {s : Finset ℕ}
    (hprofile : T.toDyadicJordanProfile = S.toDyadicJordanProfile) (hsign : T.sign = S.sign)
    (hs : ∀ j, j + 1 ∉ S.typeI → (∀ i ∈ s, i ≤ j) ∨ ∀ i ∈ s, j < i)
    (hout : ∀ i ∉ s, T.oddity i = S.oddity i)
    (hsum : ∑ i ∈ s, T.oddity i = ∑ i ∈ s, S.oddity i) : Relation.EqvGen Move S T := by
  refine eqvGen_move_iff.mpr ⟨hprofile.symm, fun j hj ↦ ?_⟩
  rw [← sub_eq_zero, partialSignedOddity_def, partialSignedOddity_def, hsign,
    ← Finset.sum_sub_distrib]
  simp only [add_sub_add_right_eq_sub]
  rcases hs j hj with h | h
  · rw [← Finset.sum_subset (fun i hi ↦ Finset.mem_Iic.mpr (h i hi))
      fun i _ hi ↦ by rw [hout i hi, sub_self], Finset.sum_sub_distrib, hsum, sub_self]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hout i fun his ↦ absurd (h i his) (not_lt.mpr (Finset.mem_Iic.mp hi)), sub_self]

/-- A sign walk between adjacent constituents of type I, followed by oddity fusion. Let `s` contain
`p` and `p + 1`, consist of scales of type I, and not be separated by a scale `2 ^ (j + 1)` not of
type I. If the oddities `t` differ from those of `S` only on `s`, have a sum on `s` larger by `4`,
and on the constituents of rank one in `s` have `χ₈` changed exactly at `2 ^ p` and
`2 ^ (p + 1)`, then they are the oddities of a compatible symbol related to `S` with the signs at
`2 ^ p` and `2 ^ (p + 1)` changed. -/
private theorem exists_flip_of_sum (hS : S.IsRankOneCompatible) {p : ℕ} {s : Finset ℕ}
    (hps : p ∈ s) (hps₁ : p + 1 ∈ s) (hsI : ∀ i ∈ s, i ∈ S.typeI)
    (hs : ∀ j, j + 1 ∉ S.typeI → (∀ i ∈ s, i ≤ j) ∨ ∀ i ∈ s, j < i) (t : ℕ → ZMod (2 ^ 3))
    (hout : ∀ i ∉ s, t i = S.oddity i) (hsum : ∑ i ∈ s, t i = ∑ i ∈ s, S.oddity i + 4)
    (hχ : ∀ i ∈ s, S.ranks i = 1 →
      χ₈ (t i) = if i = p ∨ i = p + 1 then -χ₈ (S.oddity i) else χ₈ (S.oddity i)) :
    ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧
      ∀ i, T.sign i = if i = p ∨ i = p + 1 then !S.sign i else S.sign i := by
  have hpI := hsI p hps
  have hp := (S.rank_pos_of_mem_typeI hpI).ne'
  have hp₁ := (S.rank_pos_of_mem_typeI (hsI _ hps₁)).ne'
  -- The sign walk adds `4` to the oddity at `2 ^ p`; oddity fusion then gives the oddities `t`.
  let W := S.withSignOddity (fun i ↦ if i = p ∨ i = p + 1 then !S.sign i else S.sign i)
    (fun i ↦ S.oddity i + if i = p then 4 else 0) (flip_eq_false hp hp₁) fun i hi ↦ by
      rw [ite_eq_right (by rintro rfl; exact hi hpI), add_zero]
      exact S.oddity_eq_zero_of_notMem_typeI i hi
  let T := S.withSignOddity (fun i ↦ if i = p ∨ i = p + 1 then !S.sign i else S.sign i) t
    (flip_eq_false hp hp₁) fun i hi ↦ by
      rw [hout i fun h ↦ hi (hsI i h)]
      exact S.oddity_eq_zero_of_notMem_typeI i hi
  have hW : Move S W := .signWalkSucc p p (Or.inl rfl) hpI rfl (fun _ ↦ rfl) fun _ ↦ rfl
  have hWT : Relation.EqvGen Move W T := eqvGen_move_of_sum_oddity_eq rfl rfl hs
    (fun i hi ↦ by
      simp only [W, T, withSignOddity, hout i hi, show i ≠ p by rintro rfl; exact hi hps,
        ↓reduceIte, add_zero])
    (by simp only [W, T, withSignOddity]; rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left hps])
  refine ⟨T, fun i hi ↦ ?_, .trans _ _ _ (.rel _ _ hW) hWT, fun _ ↦ rfl⟩
  simp only [T, withSignOddity] at hi ⊢
  by_cases his : i ∈ s
  · rw [hχ i his hi, hS i hi]
    by_cases hpl : i = p ∨ i = p + 1 <;> cases S.sign i <;> simp [hpl]
  · have hpl : ¬(i = p ∨ i = p + 1) := by rintro (rfl | rfl) <;> contradiction
    simp only [hout i his, hpl, ↓reduceIte]
    exact hS i hi

/-- The finite computation behind sign walking between two adjacent constituents of rank one with
a third constituent of type I next to them: up to changing the signs of the oddities, the three
oddities can absorb the change of `4` of the walk. -/
private theorem exists_bool_sum_eq : ∀ a b c : ZMod (2 ^ 3), χ₈ a ≠ 0 → χ₈ b ≠ 0 → χ₈ c ≠ 0 →
    ∃ u v w : Bool, (if u then 4 - a else a + 4) + (if v then 4 - b else b + 4) +
      (if w then -c else c) = a + b + c + 4 := by
  decide

/-- Sign walking between adjacent constituents of rank one, next to a further constituent of type
I at the scale `2 ^ q`. -/
private theorem exists_flip_succ_of_mem_typeI (hS : S.IsRankOneCompatible) {p q : ℕ}
    (hp : S.ranks p = 1) (hp₁ : S.ranks (p + 1) = 1) (hqI : q ∈ S.typeI)
    (hq : q + 1 = p ∨ q = p + 2) :
    ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧
      ∀ i, T.sign i = if i = p ∨ i = p + 1 then !S.sign i else S.sign i := by
  have hχ (i : ℕ) (hi : S.ranks i = 1) : χ₈ (S.oddity i) ≠ 0 := by
    rw [hS i hi]; split_ifs <;> decide
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ : ∃ x y z : ZMod (2 ^ 3), χ₈ x = -χ₈ (S.oddity p) ∧
      χ₈ y = -χ₈ (S.oddity (p + 1)) ∧ (S.ranks q = 1 → χ₈ z = χ₈ (S.oddity q)) ∧
      x + y + z = S.oddity p + S.oddity (p + 1) + S.oddity q + 4 := by
    by_cases hq₁ : S.ranks q = 1
    · obtain ⟨u, v, w, h⟩ := exists_bool_sum_eq _ _ _ (hχ p hp) (hχ _ hp₁) (hχ q hq₁)
      exact ⟨_, _, _, by cases u <;> first | exact χ₈_add_four _ | exact χ₈_four_sub _,
        by cases v <;> first | exact χ₈_add_four _ | exact χ₈_four_sub _,
        fun _ ↦ by cases w <;> first | rfl | exact χ₈_neg _, h⟩
    · refine ⟨_, _, S.oddity q + 4, χ₈_add_four _, χ₈_add_four _, fun h ↦ absurd h hq₁, ?_⟩
      linear_combination (by decide : (4 : ZMod (2 ^ 3)) + 4 = 0)
  have hpI : p ∈ S.typeI := S.mem_typeI_of_odd (by rw [hp]; exact odd_one)
  have hp₁I : p + 1 ∈ S.typeI := S.mem_typeI_of_odd (by rw [hp₁]; exact odd_one)
  have hpq : q ≠ p := by omega
  have hp₁q : q ≠ p + 1 := by omega
  refine exists_flip_of_sum hS (s := {p, p + 1, q}) (by simp) (by simp) ?_ ?_
    (fun i ↦ if i = p then x else if i = p + 1 then y else if i = q then z else S.oddity i)
    (fun i hi ↦ ?_) ?_ fun i hi hi₁ ↦ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro i (rfl | rfl | rfl)
    exacts [hpI, hp₁I, hqI]
  · intro j hj
    have h₀ : j + 1 ≠ p := fun h ↦ hj (h ▸ hpI)
    have h₁ : j + 1 ≠ p + 1 := fun h ↦ hj (h ▸ hp₁I)
    have h₂ : j + 1 ≠ q := fun h ↦ hj (h ▸ hqI)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2.1, hi.2.2]
  · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    simp only [Nat.succ_ne_self p, hpq, hp₁q, ↓reduceIte]
    linear_combination hxyz
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp [hx]
    · simp [hy]
    · simp [hpq, hp₁q, hz hi₁]

/-- Sign walking between adjacent constituents of rank one with no further constituent of type I
next to them, and not separated by a signway break: they form a compartment of oddity `±2`. -/
private theorem exists_flip_succ_of_notMem_typeI (hS : S.IsRankOneCompatible) {p : ℕ}
    (hp : S.ranks p = 1) (hp₁ : S.ranks (p + 1) = 1)
    (hq : ∀ q, q + 1 = p ∨ q = p + 2 → q ∉ S.typeI) (hbreak : ¬S.IsSignwayBreak p) :
    ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧
      ∀ i, T.sign i = if i = p ∨ i = p + 1 then !S.sign i else S.sign i := by
  have hpI : p ∈ S.typeI := S.mem_typeI_of_odd (by rw [hp]; exact odd_one)
  have hp₁I : p + 1 ∈ S.typeI := S.mem_typeI_of_odd (by rw [hp₁]; exact odd_one)
  have hc : S.IsCompartment p (p + 1) := by
    refine (S.isCompartment_iff).mpr ⟨by omega, fun i hi ↦ ?_, ?_, hq (p + 2) (Or.inr rfl)⟩
    · obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
      rcases (show i = p ∨ i = p + 1 by omega) with rfl | rfl
      exacts [hpI, hp₁I]
    · rcases p with _ | p
      · exact Or.inl rfl
      · exact Or.inr (hq p (Or.inl rfl))
  -- As there is no signway break, the compartment oddity is `±2`.
  have h2 : S.oddity p + S.oddity (p + 1) = 2 ∨ S.oddity p + S.oddity (p + 1) = -2 := by
    have := hbreak
    rw [isSignwayBreak_iff, compartmentOddity_def, Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_self, Finset.sum_singleton] at this
    tauto
  refine exists_flip_of_sum hS (s := {p, p + 1}) (by simp) (by simp)
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      exacts [hpI, hp₁I]) ?_
    (fun i ↦ if i = p then 4 - S.oddity p else if i = p + 1 then 4 - S.oddity (p + 1)
      else S.oddity i) (fun i hi ↦ ?_) ?_ fun i hi _ ↦ ?_
  · intro j hj
    have h₁ : j + 1 ≠ p + 1 := fun h ↦ hj (h ▸ hp₁I)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2]
  · rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
    simp only [Nat.succ_ne_self p, ↓reduceIte]
    exact (by decide : ∀ a b : ZMod (2 ^ 3), a + b = 2 ∨ a + b = -2 →
      4 - a + (4 - b) = a + b + 4) _ _ h2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [↓reduceIte, true_or]
      exact χ₈_four_sub _
    · simp only [Nat.succ_ne_self, ↓reduceIte, or_true]
      exact χ₈_four_sub _

/-- **Sign walking between adjacent constituents.** If the nonempty constituents of scales `2 ^ p`
and `2 ^ (p + 1)` are not separated by a signway break, the signs of both can be changed by
oddity fusion and sign walking, through to a symbol with oddities compatible with its signs. -/
private theorem exists_flip_succ (hS : S.IsRankOneCompatible) {p : ℕ} (hp : S.ranks p ≠ 0)
    (hp₁ : S.ranks (p + 1) ≠ 0) (hbreak : ¬S.IsSignwayBreak p) :
    ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧
      ∀ i, T.sign i = if i = p ∨ i = p + 1 then !S.sign i else S.sign i := by
  -- A single walk changes the oddity of a constituent of type I if the other has rank other than 1.
  have hwalk (m : ℕ) (hm : m = p ∨ m = p + 1) (hmI : m ∈ S.typeI)
      (ho : ∀ i, i = p ∨ i = p + 1 → i ≠ m → S.ranks i ≠ 1) :
      ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧
        ∀ i, T.sign i = if i = p ∨ i = p + 1 then !S.sign i else S.sign i :=
    exists_walk hS (· = m) hp hp₁ (fun _ h ↦ h ▸ hmI)
      (fun i hi h₁ ↦ by by_contra hne; exact ho i hi hne h₁) (fun _ h ↦ h ▸ hm)
      fun _ h₁ h₂ h₃ ↦ .signWalkSucc p m hm hmI h₁ h₂ h₃
  by_cases hA : p ∈ S.typeI ∧ S.ranks (p + 1) ≠ 1
  · exact hwalk p (Or.inl rfl) hA.1 fun i hi hne ↦ by
      rcases hi with rfl | rfl
      exacts [absurd rfl hne, hA.2]
  by_cases hB : p + 1 ∈ S.typeI ∧ S.ranks p ≠ 1
  · exact hwalk (p + 1) (Or.inr rfl) hB.1 fun i hi hne ↦ by
      rcases hi with rfl | rfl
      exacts [hB.2, absurd rfl hne]
  -- Otherwise both constituents have rank one.
  have hI : p ∈ S.typeI ∨ p + 1 ∈ S.typeI := by
    by_contra h
    exact hbreak (.of_isTrainBreak (not_or.mp h))
  have hodd (i : ℕ) (h : S.ranks i = 1) : i ∈ S.typeI :=
    S.mem_typeI_of_odd (by rw [h]; exact odd_one)
  obtain ⟨h₀, h₁⟩ : S.ranks p = 1 ∧ S.ranks (p + 1) = 1 := by
    rcases hI with hI | hI
    · have h₁ : S.ranks (p + 1) = 1 := not_not.mp fun h ↦ hA ⟨hI, h⟩
      exact ⟨not_not.mp fun h ↦ hB ⟨hodd _ h₁, h⟩, h₁⟩
    · have h₀ : S.ranks p = 1 := not_not.mp fun h ↦ hB ⟨hI, h⟩
      exact ⟨h₀, not_not.mp fun h ↦ hA ⟨hodd _ h₀, h⟩⟩
  by_cases hq : ∃ q, (q + 1 = p ∨ q = p + 2) ∧ q ∈ S.typeI
  · obtain ⟨q, hq, hqI⟩ := hq
    exact exists_flip_succ_of_mem_typeI hS h₀ h₁ hqI hq
  exact exists_flip_succ_of_notMem_typeI hS h₀ h₁ (fun q hq' hqI ↦ hq ⟨q, hq', hqI⟩) hbreak

/-- One step of the normalization: a minus sign at `2 ^ n` sharing its signway with a nonempty
constituent of smaller scale `2 ^ k` walks to the previous nonempty constituent, keeping the signs
above `2 ^ n` and the compatibility of oddities with signs. -/
private theorem exists_walk_down (hS : S.IsRankOneCompatible) {k n : ℕ} (hkn : k < n)
    (hk : S.ranks k ≠ 0) (hn : S.ranks n ≠ 0)
    (hbreak : ∀ j, k ≤ j → j < n → ¬S.IsSignwayBreak j) :
    ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧ T.sign n = !S.sign n ∧
      ∀ i, n < i → T.sign i = S.sign i := by
  classical
  -- The previous nonempty constituent, of scale `2 ^ p`.
  obtain ⟨p, hkp, hp, hpn, hempty⟩ : ∃ p, k ≤ p ∧ S.ranks p ≠ 0 ∧ p < n ∧
      ∀ l, p < l → l < n → S.ranks l = 0 :=
    ⟨Nat.findGreatest (fun l ↦ S.ranks l ≠ 0) (n - 1), Nat.le_findGreatest (by omega) hk,
      Nat.findGreatest_spec (P := fun l ↦ S.ranks l ≠ 0) (by omega) hk,
      (Nat.findGreatest_le (P := fun l ↦ S.ranks l ≠ 0) (n - 1)).trans_lt (by omega),
      fun l hpl hln ↦ not_not.mp (Nat.findGreatest_is_greatest hpl (by omega))⟩
  have htrain (j : ℕ) (hj : p ≤ j) (hjn : j < n) : ¬S.IsTrainBreak j :=
    fun h ↦ hbreak j (by omega) hjn (.of_isTrainBreak h)
  have hnotI (l : ℕ) (hpl : p < l) (hln : l < n) : l ∉ S.typeI :=
    fun h ↦ (S.rank_pos_of_mem_typeI h).ne' (hempty l hpl hln)
  have hres (T : TwoAdicSymbol) (hT : T.IsRankOneCompatible) (hST : Relation.EqvGen Move S T)
      (hsign : ∀ i, T.sign i = if i = p ∨ i = n then !S.sign i else S.sign i) :
      ∃ T, T.IsRankOneCompatible ∧ Relation.EqvGen Move S T ∧ T.sign n = !S.sign n ∧
        ∀ i, n < i → T.sign i = S.sign i :=
    ⟨T, hT, hST, by rw [hsign, ite_eq_left (Or.inr rfl)], fun i hi ↦ by
      rw [hsign, ite_eq_right (by omega)]⟩
  rcases (show n = p + 1 ∨ n = p + 2 ∨ p + 3 ≤ n by omega) with rfl | rfl | h3
  · obtain ⟨T, hT, hST, hsign⟩ := exists_flip_succ hS hp hn (hbreak p hkp (by omega))
    exact hres T hT hST hsign
  · -- The constituent of scale `2 ^ (p + 1)` is empty, so both neighbours are of type I.
    have hpI : p ∈ S.typeI := not_not.mp fun h ↦
      htrain p le_rfl (by omega) ⟨h, hnotI (p + 1) (by omega) (by omega)⟩
    have hp₂I : p + 2 ∈ S.typeI := not_not.mp fun h ↦
      htrain (p + 1) (by omega) (by omega) ⟨hnotI (p + 1) (by omega) (by omega), h⟩
    obtain ⟨T, hT, hST, hsign⟩ := exists_walk hS (fun i ↦ i = p ∨ i = p + 2) hp hn
      (fun i hi ↦ by rcases hi with rfl | rfl <;> assumption) (fun _ hi _ ↦ hi) (fun _ hi ↦ hi)
      fun _ h₁ h₂ h₃ ↦ .signWalkAddTwo p hpI hp₂I h₁ h₂ h₃
    exact hres T hT hST hsign
  · -- Two consecutive empty constituents would form a train break.
    exact absurd ⟨hnotI (p + 1) (by omega) (by omega), hnotI (p + 2) (by omega) (by omega)⟩
      (htrain (p + 1) (by omega) (by omega))

/-- The normalization: a symbol whose minus signs at the scales `2 ^ i` with `n ≤ i` are at the
start of their signways is related to a canonical symbol, through symbols with oddities compatible
with their signs. -/
private theorem exists_isCanonical_of_le (n : ℕ) : ∀ S : TwoAdicSymbol, S.IsRankOneCompatible →
    (∀ i, n ≤ i → S.sign i = true → ∀ k < i, S.ranks k ≠ 0 →
      ∃ j, k ≤ j ∧ j < i ∧ S.IsSignwayBreak j) →
    ∃ T, T.IsCanonical ∧ T.IsRankOneCompatible ∧ Relation.EqvGen Move S T := by
  induction n with
  | zero => exact fun S hS h ↦ ⟨S, fun i ↦ h i (Nat.zero_le i), hS, .refl S⟩
  | succ n ih =>
    intro S hS h
    by_cases hn : S.sign n = true → ∀ k < n, S.ranks k ≠ 0 →
        ∃ j, k ≤ j ∧ j < n ∧ S.IsSignwayBreak j
    · exact ih S hS fun i hi ↦ (Nat.eq_or_lt_of_le hi).elim (fun h' ↦ h' ▸ hn) (h i)
    push Not at hn
    obtain ⟨hsn, k, hkn, hk, hbreak⟩ := hn
    have hrn : S.ranks n ≠ 0 := fun h0 ↦ by simp [S.sign_eq_false_of_ranks_eq_zero n h0] at hsn
    obtain ⟨T, hT, hST, hTn, hT'⟩ := exists_walk_down hS hkn hk hrn hbreak
    -- Above `2 ^ n` the signs, the ranks and the signway breaks of `T` are those of `S`.
    have hranks := (DyadicJordanProfile.ext_iff.mp (eqvGen_move_iff.mp hST).1).1
    obtain ⟨U, hU, hU₁, hTU⟩ := ih T hT fun i hi hsi k hk hrk ↦ by
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · simp [hTn, hsn] at hsi
      obtain ⟨j, hkj, hji, hj⟩ := h i hi (by rwa [← hT' i hi]) k hk (by rwa [hranks])
      exact ⟨j, hkj, hji, (isSignwayBreak_iff_of_eqvGen hST j).mp hj⟩
    exact ⟨U, hU, hU₁, .trans _ _ _ hST hTU⟩

/-- **Existence of the canonical symbol** (Allcock–Gal–Mark, §6). A `2`-adic symbol whose
constituents of rank one have oddities compatible with their signs is related by oddity fusion and
sign walking to a canonical symbol with the same property: every minus sign can be walked to the
start of its signway. -/
theorem exists_isCanonical_eqvGen_move (hS : S.IsRankOneCompatible) :
    ∃ T, T.IsCanonical ∧ T.IsRankOneCompatible ∧ Relation.EqvGen Move S T := by
  refine exists_isCanonical_of_le (S.ranks.support.sup id + 1) S hS fun i hi hsi ↦ absurd hsi ?_
  have hr : S.ranks i = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ by
    have := Finset.le_sup (f := id) hmem
    simp only [id_eq] at this
    omega
  simp [S.sign_eq_false_of_ranks_eq_zero i hr]

end TwoAdicSymbol

end TauCeti

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M]
  [Module.Finite ℤ_[2] M] {B : BilinForm ℤ_[2] M} {N : ℕ → Submodule ℤ_[2] M}

/-- The `2`-adic symbol of a Jordan splitting has oddities compatible with its signs on the
constituents of rank one. -/
theorem IsJordanSplitting.isRankOneCompatible_twoAdicSymbol (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) : (h.twoAdicSymbol hB).IsRankOneCompatible := by
  intro i hi
  rw [twoAdicSymbol_toDyadicJordanProfile, dyadicJordanProfile_ranks, ranks_apply] at hi
  rw [twoAdicSymbol_oddity, twoAdicSymbol_sign, ← h.constituentSign_eq_χ₈_constituentOddity hB hi]
  rcases h.constituentSign_eq_one_or_neg_one i with h1 | h1 <;> simp [h1]

/-- **Every dyadic Jordan splitting has a canonical symbol** (Allcock–Gal–Mark, §6). The `2`-adic
symbol of a Jordan splitting with respect to `2` of a symmetric form on a finite free
`ℤ_[2]`-module is related by oddity fusion and sign walking to a canonical symbol whose
constituents of rank one have oddities compatible with their signs. -/
theorem IsJordanSplitting.exists_isCanonical_eqvGen_move (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) :
    ∃ T : TauCeti.TwoAdicSymbol, T.IsCanonical ∧ T.IsRankOneCompatible ∧
      Relation.EqvGen TauCeti.TwoAdicSymbol.Move (h.twoAdicSymbol hB) T :=
  TauCeti.TwoAdicSymbol.exists_isCanonical_eqvGen_move (h.isRankOneCompatible_twoAdicSymbol hB)

variable {M' : Type*} [AddCommGroup M'] [Module ℤ_[2] M'] [Module.Free ℤ_[2] M']
  [Module.Finite ℤ_[2] M'] {B' : BilinForm ℤ_[2] M'} {N' : ℕ → Submodule ℤ_[2] M'}

/-- **Isometry is equality of canonical symbols** (Allcock–Gal–Mark, Corollary 6.4). Let `N` and
`N'` be Jordan splittings with respect to `2` of symmetric forms `B` and `B'` on finite free
`ℤ_[2]`-modules, and let `T` and `T'` be canonical symbols, with oddities compatible with their
signs on the constituents of rank one, related by oddity fusion and sign walking to the `2`-adic
symbols of `N` and `N'` (they exist by `IsJordanSplitting.exists_isCanonical_eqvGen_move`). Then
`B` and `B'` are isometric if and only if `T` and `T'` have the same ranks, types and signs and the
same oddity on every compartment. -/
theorem IsJordanSplitting.equivalent_iff_of_eqvGen_move_of_isCanonical
    (h : B.IsJordanSplitting 2 N) (h' : B'.IsJordanSplitting 2 N') (hB : B.IsSymm)
    (hB' : B'.IsSymm) {T T' : TauCeti.TwoAdicSymbol} (hT : T.IsCanonical) (hT' : T'.IsCanonical)
    (hT₁ : T.IsRankOneCompatible) (hT₁' : T'.IsRankOneCompatible)
    (hNT : Relation.EqvGen TauCeti.TwoAdicSymbol.Move (h.twoAdicSymbol hB) T)
    (hNT' : Relation.EqvGen TauCeti.TwoAdicSymbol.Move (h'.twoAdicSymbol hB') T') :
    B.Equivalent B' ↔ T.toDyadicJordanProfile = T'.toDyadicJordanProfile ∧ T.sign = T'.sign ∧
      ∀ c d, T.IsCompartment c d → T.compartmentOddity c d = T'.compartmentOddity c d := by
  rw [h.equivalent_iff_eqvGen_move hB h' hB',
    ← TauCeti.TwoAdicSymbol.eqvGen_move_iff_of_isCanonical hT hT' hT₁ hT₁']
  exact ⟨fun e ↦ .trans _ _ _ (.symm _ _ hNT) (.trans _ _ _ e hNT'),
    fun e ↦ .trans _ _ _ hNT (.trans _ _ _ e (.symm _ _ hNT'))⟩

/-- **The canonical `2`-adic symbol is a complete invariant** (Allcock–Gal–Mark, Corollary 6.4).
Let `N` and `N'` be Jordan splittings with respect to `2` of symmetric forms `B` and `B'` on finite
free `ℤ_[2]`-modules, whose `2`-adic symbols are in canonical form. Then `B` and `B'` are isometric
if and only if the two splittings have the same ranks, types and constituent signs and, on every
compartment, the same sum of constituent oddities. -/
theorem IsJordanSplitting.equivalent_iff_of_isCanonical
    (h : B.IsJordanSplitting 2 N) (h' : B'.IsJordanSplitting 2 N') (hB : B.IsSymm)
    (hB' : B'.IsSymm) (hc : (h.twoAdicSymbol hB).IsCanonical)
    (hc' : (h'.twoAdicSymbol hB').IsCanonical) :
    B.Equivalent B' ↔
      h.dyadicJordanProfile hB two_ne_zero PadicInt.not_isUnit_two =
          h'.dyadicJordanProfile hB' two_ne_zero PadicInt.not_isUnit_two ∧
        (∀ i, h.constituentSign i = h'.constituentSign i) ∧
        ∀ c d, (h.dyadicJordanProfile hB two_ne_zero PadicInt.not_isUnit_two).IsCompartment c d →
          ∑ i ∈ Finset.Icc c d, h.constituentOddity hB i =
            ∑ i ∈ Finset.Icc c d, h'.constituentOddity hB' i := by
  rw [h.equivalent_iff_of_eqvGen_move_of_isCanonical h' hB hB' hc hc'
    (h.isRankOneCompatible_twoAdicSymbol hB) (h'.isRankOneCompatible_twoAdicSymbol hB')
    (.refl _) (.refl _)]
  simp [funext_iff, h.constituentSign_eq_iff_constituentSignBool_eq h',
    TauCeti.TwoAdicSymbol.compartmentOddity_def]

end LinearMap.BilinForm
