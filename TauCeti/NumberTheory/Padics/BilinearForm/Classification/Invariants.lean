/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic
public import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Parity
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.Padics.BilinearForm.Unimodular
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.SerreSigns
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Constituent signs and oddities of a dyadic Jordan splitting

For a symmetric bilinear form `B` on a finite free `ℤ_[2]`-module `M` with a Jordan splitting `N`
with respect to `2`, each constituent `N i` has a unique unimodular rescaling `C i` with
`2 ^ i • C i = B.restrict (N i)`
(`LinearMap.BilinForm.IsJordanSplitting.constituentForm`) and two local Conway–Sloane invariants:

* its **sign** `χ₈(det C i) ∈ {1, -1}`
  (`LinearMap.BilinForm.IsJordanSplitting.constituentSign`), independent of the chosen finite
  basis (`constituentSign_eq`), together with its `Bool` encoding `constituentSignBool`;
* its **oddity** `C i w w mod 8` (`LinearMap.BilinForm.IsJordanSplitting.constituentOddity`), where
  `w` is any characteristic vector of `C i` (`constituentOddity_eq`).

## Main definitions and results

* `LinearMap.BilinForm.IsJordanSplitting.constituentForm`, `two_pow_smul_constituentForm`,
  `eq_constituentForm_iff`, `isPerfPair_constituentForm`, `isSymm_constituentForm`,
  `constituentCharVec`, `isCharacteristic_constituentCharVec`: canonical unimodular rescaling and
  characteristic vector for each Jordan constituent.
* `
LinearMap.BilinForm.IsJordanSplitting.equivalent_two_pow_smul_constituentForm_of_forall_ne_eq_bot
  `: the scaled constituent recovers the form when the splitting is supported at one index.
* `
LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_constituentForm_equivalent_of_forall_ne_eq_bot
  `: at a common index, equivalence reduces to equivalence of the unimodular rescalings.
* `LinearMap.BilinForm.IsJordanSplitting.finrank_eq_of_isJordanSplitting_two`,
  `forall_two_mul_pow_dvd_iff_of_isJordanSplitting_two`:
  rank and parity-type invariance across dyadic Jordan splittings of `B`.
* `LinearMap.BilinForm.IsJordanSplitting.constituentSign`, `constituentOddity`,
  `constituentSignBool`, `constituentSign_eq`, `constituentOddity_eq`: definition and independence
  of choices.
* `LinearMap.BilinForm.IsJordanSplitting.constituentSign_eq_one_or_neg_one`,
  `sum_if_constituentSign_eq_neg_one`, `prod_constituentSign_eq_ite`: sign values and products.
* `LinearMap.BilinForm.IsJordanSplitting.constituentSign_eq_of_eq`, `constituentOddity_eq_of_eq`,
  `constituentSignBool_eq_of_eq`,
  `constituentSign_of_eq_bot`, `constituentOddity_of_eq_bot`, `constituentOddity_of_even`:
  agreement on equal constituents, zero constituents, and type-II constituents.
* `LinearMap.BilinForm.IsJordanSplitting.constituentSign_eq_mul_of_isSquare_det`,
  `constituentOddity_eq_add_of_eight_dvd`, `constituentSign_eq_neg_of_isSquare_five_mul_det`:
  transformation under elementary Jordan-splitting moves.
* `LinearMap.BilinForm.compartmentSignedOddity`, `compartmentSignedOddity_constituentSignBool`,
  `compartmentSignedOddity_eq_of_flip_right`: sign-weighted oddity sum
  `∑ i ∈ Finset.Icc c d, (t i + if Odd (d + 1 - i) ∧ s i then 4 else 0)` modulo `8` on
  `Finset.Icc c d`, the compartment part of `IsJordanSplitting.partialSignedOddity d`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open Module ZMod
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] {B : BilinForm ℤ_[2] M}
  {N : ℕ → Submodule ℤ_[2] M}

/-- Canonical unimodular rescaling of the `i`-th constituent of a dyadic Jordan splitting,
satisfying `2 ^ i • h.constituentForm i = B.restrict (N i)`. -/
noncomputable def IsJordanSplitting.constituentForm (h : B.IsJordanSplitting 2 N) (i : ℕ) :
    BilinForm ℤ_[2] (N i) :=
  (isModular_def.mp (h.isModular i)).choose

/-- The `i`-th canonical constituent form rescales by `2 ^ i` to `B.restrict (N i)`. -/
theorem IsJordanSplitting.two_pow_smul_constituentForm (h : B.IsJordanSplitting 2 N) (i : ℕ) :
    (2 : ℤ_[2]) ^ i • h.constituentForm i = B.restrict (N i) :=
  (isModular_def.mp (h.isModular i)).choose_spec.1

/-- If `N` is supported at `i`, the form `B` is isometric to the rescaling
`2 ^ i • h.constituentForm i` on `N i`. -/
theorem IsJordanSplitting.equivalent_two_pow_smul_constituentForm_of_forall_ne_eq_bot
    (h : B.IsJordanSplitting 2 N) {i : ℕ} (hSupport : ∀ j ≠ i, N j = ⊥) :
    B.Equivalent ((2 : ℤ_[2]) ^ i • h.constituentForm i) := by
  rw [h.two_pow_smul_constituentForm]
  exact ⟨B.isometryEquivOfCompLinearEquiv
    (LinearEquiv.ofTop (N i) (h.eq_top_of_forall_ne_eq_bot hSupport))⟩

/-- Two forms with dyadic Jordan splittings supported at the same index `i` are isometric
if and only if their unimodular rescalings `h.constituentForm i` and `h'.constituentForm i`
are isometric. -/
theorem IsJordanSplitting.equivalent_iff_constituentForm_equivalent_of_forall_ne_eq_bot
    {M' : Type*} [AddCommGroup M'] [Module ℤ_[2] M'] {B' : BilinForm ℤ_[2] M'}
    {N' : ℕ → Submodule ℤ_[2] M'} (h : B.IsJordanSplitting 2 N) (h' : B'.IsJordanSplitting 2 N')
    {i : ℕ} (hSupport : ∀ j ≠ i, N j = ⊥) (hSupport' : ∀ j ≠ i, N' j = ⊥) :
    B.Equivalent B' ↔ (h.constituentForm i).Equivalent (h'.constituentForm i) := by
  have e : B.Equivalent ((2 : ℤ_[2]) ^ i • h.constituentForm i) :=
    h.equivalent_two_pow_smul_constituentForm_of_forall_ne_eq_bot hSupport
  have e' : B'.Equivalent ((2 : ℤ_[2]) ^ i • h'.constituentForm i) :=
    h'.equivalent_two_pow_smul_constituentForm_of_forall_ne_eq_bot hSupport'
  calc
    B.Equivalent B' ↔
        ((2 : ℤ_[2]) ^ i • h.constituentForm i).Equivalent
          ((2 : ℤ_[2]) ^ i • h'.constituentForm i) :=
      ⟨fun he ↦ e.symm.trans (he.trans e'), fun he ↦ e.trans (he.trans e'.symm)⟩
    _ ↔ (h.constituentForm i).Equivalent (h'.constituentForm i) :=
      equivalent_smul_iff (IsRegular.pow i (PadicInt.isRegular_natCast_p (p := 2)))

/-- Characterization of the canonical constituent form: `C` equals `h.constituentForm i` iff
`2 ^ i • C = B.restrict (N i)`. -/
theorem IsJordanSplitting.eq_constituentForm_iff (h : B.IsJordanSplitting 2 N) {i : ℕ}
    {C : BilinForm ℤ_[2] (N i)} :
    (2 : ℤ_[2]) ^ i • C = B.restrict (N i) ↔ C = h.constituentForm i :=
  ⟨fun hC ↦ eq_of_smul_eq (PadicInt.isLeftRegular_p_pow i) hC
      (h.two_pow_smul_constituentForm i),
    fun hC ↦ hC ▸ h.two_pow_smul_constituentForm i⟩

/-- The canonical constituent form of a dyadic Jordan splitting is a perfect pairing. -/
theorem IsJordanSplitting.isPerfPair_constituentForm (h : B.IsJordanSplitting 2 N) (i : ℕ) :
    (h.constituentForm i).IsPerfPair :=
  (isModular_def.mp (h.isModular i)).choose_spec.2

/-- The canonical constituent form of a symmetric dyadic Jordan splitting is symmetric. -/
theorem IsJordanSplitting.isSymm_constituentForm (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm)
    (i : ℕ) : (h.constituentForm i).IsSymm :=
  (IsSMulRegular.of_ne_zero (pow_ne_zero i two_ne_zero)).isSymm_smul_iff.mp
    ((h.two_pow_smul_constituentForm i).symm ▸ hB.restrict (N i))

private theorem transport_constituentForm {N' : ℕ → Submodule ℤ_[2] M}
    (h : B.IsJordanSplitting 2 N) {i : ℕ} (hEq : N' i = N i) :
    let f := LinearEquiv.ofEq _ _ hEq
    (2 : ℤ_[2]) ^ i • ((h.constituentForm i).comp f.toLinearMap f.toLinearMap) =
      B.restrict (N' i) := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  simpa using LinearMap.congr_fun₂ (h.two_pow_smul_constituentForm i)
    (LinearEquiv.ofEq _ _ hEq x) (LinearEquiv.ofEq _ _ hEq y)

/-- Two dyadic Jordan splittings of `B` have the same constituent ranks. -/
theorem IsJordanSplitting.finrank_eq_of_isJordanSplitting_two [Module.Finite ℤ_[2] M]
    {N' : ℕ → Submodule ℤ_[2] M} (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N')
    (j : ℕ) : finrank ℤ_[2] (N j) = finrank ℤ_[2] (N' j) :=
  h.finrank_eq h' two_ne_zero PadicInt.not_isUnit_two j

/-- Two dyadic Jordan splittings of `B` have the same constituent parity type at every scale. -/
theorem IsJordanSplitting.forall_two_mul_pow_dvd_iff_of_isJordanSplitting_two
    {N' : ℕ → Submodule ℤ_[2] M} (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N')
    (j : ℕ) :
    (∀ w ∈ N j, 2 * 2 ^ j ∣ B w w) ↔ ∀ w ∈ N' j, 2 * 2 ^ j ∣ B w w :=
  h.forall_two_mul_pow_dvd_iff_of_isJordanSplitting h' (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
    dvd_rfl j

section FreeFinite

variable [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M]

/-- Canonical characteristic vector for the `i`-th canonical constituent form of a symmetric
dyadic Jordan splitting. -/
noncomputable def IsJordanSplitting.constituentCharVec (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) (i : ℕ) : N i :=
  have := h.free i; have := h.isPerfPair_constituentForm i
  ((h.isSymm_constituentForm hB i).exists_isCharacteristic PadicInt.two_dvd_sq_sub_self).choose

/-- `h.constituentCharVec hB i` is characteristic for `h.constituentForm i`. -/
theorem IsJordanSplitting.isCharacteristic_constituentCharVec (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) (i : ℕ) :
    (h.constituentForm i).IsCharacteristic (h.constituentCharVec hB i) :=
  have := h.free i; have := h.isPerfPair_constituentForm i
  ((h.isSymm_constituentForm hB i).exists_isCharacteristic PadicInt.two_dvd_sq_sub_self).choose_spec

/-- The sign `χ₈(det C i) ∈ {1, -1}` of the `i`-th constituent of a dyadic Jordan splitting,
where `C i` is the unimodular rescaling of `B` on `N i`.

By `IsJordanSplitting.constituentSign_eq`, this value is independent of the choice of unimodular
rescaling and finite basis of `N i`. -/
noncomputable def IsJordanSplitting.constituentSign
    (h : B.IsJordanSplitting 2 N) (i : ℕ) : ℤ :=
  have := h.free i; have := h.finite i
  χ₈ (PadicInt.toZModPow 3
    ((h.constituentForm i).toMatrix (Module.finBasis ℤ_[2] (N i))).det)

/-- The oddity modulo `8` of the `i`-th constituent of a dyadic Jordan splitting: the residue
modulo `8` of `C i w w` for any characteristic vector `w` of the unimodular rescaling `C i` of `B`
on `N i`.

By `IsJordanSplitting.constituentOddity_eq`, this value is independent of the choice of unimodular
rescaling and characteristic vector. -/
noncomputable def IsJordanSplitting.constituentOddity
    (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm) (i : ℕ) : ZMod (2 ^ 3) :=
  PadicInt.toZModPow 3 (h.constituentForm i (h.constituentCharVec hB i) (h.constituentCharVec hB i))

/-- `constituentSign` is independent of the choice of unimodular rescaling and finite basis. -/
theorem IsJordanSplitting.constituentSign_eq (h : B.IsJordanSplitting 2 N) {i : ℕ}
    {C : BilinForm ℤ_[2] (N i)} (hC : (2 : ℤ_[2]) ^ i • C = B.restrict (N i))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Basis ι ℤ_[2] (N i)) :
    h.constituentSign i = χ₈ (PadicInt.toZModPow 3 (C.toMatrix d).det) := by
  have := h.free i; have := h.finite i
  rw [h.eq_constituentForm_iff.mp hC]
  unfold IsJordanSplitting.constituentSign; dsimp only
  let d' := d.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis d).symm)
  rw [← det_toMatrix_reindex d (Fintype.equivFinOfCardEq (finrank_eq_card_basis d).symm),
    (h.constituentForm i).χ₈_toZModPow_three_det_toMatrix_eq (Module.finBasis ℤ_[2] (N i)) d']

/-- Every constituent sign of a dyadic Jordan splitting is `1` or `-1`. -/
theorem IsJordanSplitting.constituentSign_eq_one_or_neg_one
    (h : B.IsJordanSplitting 2 N) (i : ℕ) :
    h.constituentSign i = 1 ∨ h.constituentSign i = -1 := by
  have := h.free i; have := h.finite i
  let d := Module.finBasis ℤ_[2] (N i)
  rw [h.constituentSign_eq (h.two_pow_smul_constituentForm i) d]
  exact (by decide : ∀ x : ZMod (2 ^ 3), x * x = 1 → χ₈ x = 1 ∨ χ₈ x = -1) _
    (PadicInt.isUnit_iff_toZModPow_three_mul_self.mp
      (d.isUnit_det_of_isPerfPair d _ (h.isPerfPair_constituentForm i)))

/-- The sum of `4` in `ZMod 8` over constituents in `u` of sign `-1` equals `4` iff the product of
their signs is `-1`. -/
theorem IsJordanSplitting.sum_if_constituentSign_eq_neg_one
    (h : B.IsJordanSplitting 2 N) (u : Finset ℕ) :
    (∑ i ∈ u, if h.constituentSign i = -1 then (4 : ZMod (2 ^ 3)) else 0) =
      if ∏ i ∈ u, h.constituentSign i = -1 then 4 else 0 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    rcases h.constituentSign_eq_one_or_neg_one a with h1 | h1 <;>
      rcases Finset.prod_eq_one_or_neg_one s fun i _ ↦ h.constituentSign_eq_one_or_neg_one i with
        h2 | h2 <;>
      (rw [h1, h2]; decide)

/-- The product of `h.constituentSign` over a finite set `u` is `-1` iff the sum of `4` over the
indices in `u` with sign `-1` equals `4` in `ZMod 8`. -/
theorem IsJordanSplitting.prod_constituentSign_eq_ite
    (h : B.IsJordanSplitting 2 N) (u : Finset ℕ) :
    ∏ i ∈ u, h.constituentSign i =
      if (∑ i ∈ u, if h.constituentSign i = -1 then (4 : ZMod (2 ^ 3)) else 0) = 4
      then -1 else 1 := by
  rw [h.sum_if_constituentSign_eq_neg_one]
  have hpm := Finset.prod_eq_one_or_neg_one u fun i _ ↦ h.constituentSign_eq_one_or_neg_one i
  have h04 : (0 : ZMod (2 ^ 3)) ≠ 4 := by decide
  rcases hpm with hp | hp <;> simp [hp, h04]

/-- `constituentOddity` is independent of the choice of unimodular rescaling and characteristic
vector. -/
theorem IsJordanSplitting.constituentOddity_eq (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm)
    {i : ℕ} {C : BilinForm ℤ_[2] (N i)} (hC : (2 : ℤ_[2]) ^ i • C = B.restrict (N i))
    {w : N i} (hw : C.IsCharacteristic w) :
    h.constituentOddity hB i = PadicInt.toZModPow 3 (C w w) := by
  have := h.free i
  rw [h.eq_constituentForm_iff.mp hC] at hw ⊢
  have := h.isPerfPair_constituentForm i
  exact (PadicInt.eight_dvd_sub_iff_toZModPow_three_eq.mp
    (hw.eight_dvd_apply_self_sub_apply_self (h.isSymm_constituentForm hB i)
      (h.isCharacteristic_constituentCharVec hB i))).symm

/-- Equal constituents of two Jordan splittings of `B` have equal signs. -/
theorem IsJordanSplitting.constituentSign_eq_of_eq {N' : ℕ → Submodule ℤ_[2] M}
    (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N') {i : ℕ} (hEq : N' i = N i) :
    h'.constituentSign i = h.constituentSign i := by
  have := h.free i; have := h.finite i
  let f := LinearEquiv.ofEq _ _ hEq
  let d := Module.finBasis ℤ_[2] (N i)
  have hmat : ((h.constituentForm i).comp f.toLinearMap f.toLinearMap).toMatrix (d.map f.symm) =
      (h.constituentForm i).toMatrix d := by
    ext a b
    simp [toMatrix_apply, comp_apply]
  rw [h'.constituentSign_eq (transport_constituentForm h hEq) (d.map f.symm),
    h.constituentSign_eq (h.two_pow_smul_constituentForm i) d, hmat]

/-- Equal constituents of two Jordan splittings of `B` have equal oddities. -/
theorem IsJordanSplitting.constituentOddity_eq_of_eq {N' : ℕ → Submodule ℤ_[2] M}
    (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N') (hB : B.IsSymm) {i : ℕ}
    (hEq : N' i = N i) : h'.constituentOddity hB i = h.constituentOddity hB i := by
  have := h.free i
  let f := LinearEquiv.ofEq _ _ hEq
  let w := h.constituentCharVec hB i
  have hw := h.isCharacteristic_constituentCharVec hB i
  have hw' : ((h.constituentForm i).comp f.toLinearMap f.toLinearMap).IsCharacteristic (f.symm w) :=
    isCharacteristic_iff.mpr fun x ↦ by simpa using isCharacteristic_iff.mp hw (f x)
  rw [h'.constituentOddity_eq hB (transport_constituentForm h hEq) hw',
    h.constituentOddity_eq hB (h.two_pow_smul_constituentForm i) hw]
  exact congrArg (fun x ↦ PadicInt.toZModPow 3 (h.constituentForm i x x)) (f.apply_symm_apply w)

/-- A zero constituent has sign `1`. -/
@[simp]
theorem IsJordanSplitting.constituentSign_of_eq_bot (h : B.IsJordanSplitting 2 N) {i : ℕ}
    (hbot : N i = ⊥) : h.constituentSign i = 1 := by
  have : Subsingleton (N i) := by rw [hbot]; infer_instance
  let e : Basis Empty ℤ_[2] (N i) := Basis.empty (N i)
  have hdet : ((h.constituentForm i).toMatrix e).det = 1 := Matrix.det_isEmpty
  rw [h.constituentSign_eq (h.two_pow_smul_constituentForm i) e, hdet, map_one, map_one]

/-- A type-II constituent has oddity `0`. -/
theorem IsJordanSplitting.constituentOddity_of_even (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm)
    {i : ℕ} (heven : ∀ v ∈ N i, 2 * 2 ^ i ∣ B v v) : h.constituentOddity hB i = 0 := by
  have hw : (h.constituentForm i).IsCharacteristic 0 :=
    isCharacteristic_zero_iff.mpr
      ((forall_dvd_restrict_iff_of_smul_eq (PadicInt.isLeftRegular_p_pow i)
        (h.two_pow_smul_constituentForm i) 2).mpr heven)
  simp [h.constituentOddity_eq hB (h.two_pow_smul_constituentForm i) hw]

/-- A zero constituent has oddity `0`. -/
@[simp]
theorem IsJordanSplitting.constituentOddity_of_eq_bot (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm)
    {i : ℕ} (hbot : N i = ⊥) : h.constituentOddity hB i = 0 :=
  h.constituentOddity_of_even hB fun v hv ↦ by
    have hv0 : v = 0 := by simpa [hbot] using hv
    simp [hv0]

/-- Multiplying the Gram determinant of a constituent by a unit `c` (up to squares) multiplies its
constituent sign by `χ₈(c)`. -/
theorem IsJordanSplitting.constituentSign_eq_mul_of_isSquare_det {N' : ℕ → Submodule ℤ_[2] M}
    (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N') {k : ℕ} {c : ℤ_[2]}
    (hc : IsUnit c)
    (hsq : ∀ (n : ℕ) (d : Basis (Fin n) ℤ_[2] (N k)) (d' : Basis (Fin n) ℤ_[2] (N' k)),
      IsSquare (c * ((B.restrict (N k)).toMatrix d).det * ((B.restrict (N' k)).toMatrix d').det)) :
    h'.constituentSign k = χ₈ (PadicInt.toZModPow 3 c) * h.constituentSign k := by
  have := h.free k; have := h.finite k; have := h'.free k; have := h'.finite k
  have hrank := h.finrank_eq_of_isJordanSplitting_two h' k
  let d := Module.finBasis ℤ_[2] (N k)
  let d' := (Module.finBasis ℤ_[2] (N' k)).reindex (finCongr hrank.symm)
  have hC := h.two_pow_smul_constituentForm k
  have hC' := h'.two_pow_smul_constituentForm k
  have hdetC : IsUnit ((h.constituentForm k).toMatrix d).det :=
    d.isUnit_det_of_isPerfPair d _ (h.isPerfPair_constituentForm k)
  have hdetC' : IsUnit ((h'.constituentForm k).toMatrix d').det :=
    d'.isUnit_det_of_isPerfPair d' _ (h'.isPerfPair_constituentForm k)
  have h0 := hsq (finrank ℤ_[2] (N k)) d d'
  rw [← hC, ← hC', LinearEquiv.map_smul, LinearEquiv.map_smul, Matrix.det_smul, Matrix.det_smul,
    Fintype.card_fin] at h0
  have hreg : IsRegular (((2 : ℤ_[2]) ^ k) ^ finrank ℤ_[2] (N k)) :=
    isRegular_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))
  have hsqC : IsSquare (c * ((h.constituentForm k).toMatrix d).det *
      ((h'.constituentForm k).toMatrix d').det) :=
    hreg.isSquare_sq_mul_iff.mp (by convert h0 using 1; ring)
  have hmod := (PadicInt.isSquare_mul_iff_toZModPow_three_eq (hc.mul hdetC) hdetC').mp hsqC
  rw [map_mul] at hmod
  rw [h.constituentSign_eq hC d, h'.constituentSign_eq hC' d', ← hmod, map_mul]

/-- Updating `constituentOddity` from a characteristic-vector congruence modulo `8`. -/
theorem IsJordanSplitting.constituentOddity_eq_add_of_eight_dvd {N' : ℕ → Submodule ℤ_[2] M}
    (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N') (hB : B.IsSymm) {k : ℕ}
    {δ : ℤ_[2]}
    (ho : ∀ (C : BilinForm ℤ_[2] (N k)) (C' : BilinForm ℤ_[2] (N' k)) (w : N k) (w' : N' k),
      (2 : ℤ_[2]) ^ k • C = B.restrict (N k) →
      (2 : ℤ_[2]) ^ k • C' = B.restrict (N' k) →
      C.IsCharacteristic w → C'.IsCharacteristic w' → (8 : ℤ_[2]) ∣ C' w' w' - C w w - δ) :
    h'.constituentOddity hB k = h.constituentOddity hB k + PadicInt.toZModPow 3 δ := by
  have h8 := ho _ _ (h.constituentCharVec hB k) (h'.constituentCharVec hB k)
    (h.two_pow_smul_constituentForm k) (h'.two_pow_smul_constituentForm k)
    (h.isCharacteristic_constituentCharVec hB k) (h'.isCharacteristic_constituentCharVec hB k)
  rw [h.constituentOddity_eq hB (h.two_pow_smul_constituentForm k)
      (h.isCharacteristic_constituentCharVec hB k),
    h'.constituentOddity_eq hB (h'.two_pow_smul_constituentForm k)
      (h'.isCharacteristic_constituentCharVec hB k),
    ← map_add]
  exact (PadicInt.eight_dvd_sub_iff_toZModPow_three_eq.mp (by convert h8 using 1; ring)).symm

/-- Multiplying the Gram determinant of a constituent by `5` (up to squares) negates its
constituent sign. -/
theorem IsJordanSplitting.constituentSign_eq_neg_of_isSquare_five_mul_det
    {N' : ℕ → Submodule ℤ_[2] M} (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N')
    {k : ℕ}
    (hdk : ∀ (n : ℕ) (d : Basis (Fin n) ℤ_[2] (N k)) (d' : Basis (Fin n) ℤ_[2] (N' k)),
      IsSquare (5 * ((B.restrict (N k)).toMatrix d).det * ((B.restrict (N' k)).toMatrix d').det)) :
    h'.constituentSign k = -h.constituentSign k := by
  have hsk := h.constituentSign_eq_mul_of_isSquare_det h' TauCeti.isUnit_five_padicInt hdk
  have hχ5 : χ₈ (PadicInt.toZModPow 3 (5 : ℤ_[2])) = -1 := by rw [map_ofNat]; decide
  rwa [hχ5, neg_one_mul] at hsk

/-- Boolean encoding `decide (h.constituentSign i = -1)` of `constituentSign`, used in
`Bool`-valued compartment invariants and finite-state checks. -/
noncomputable def IsJordanSplitting.constituentSignBool (h : B.IsJordanSplitting 2 N) (i : ℕ) :
    Bool :=
  decide (h.constituentSign i = -1)

/-- `h.constituentSignBool i = true` if and only if `h.constituentSign i = -1`. -/
@[simp]
theorem IsJordanSplitting.constituentSignBool_eq_true_iff (h : B.IsJordanSplitting 2 N) (i : ℕ) :
    h.constituentSignBool i = true ↔ h.constituentSign i = -1 :=
  decide_eq_true_iff

/-- Two constituent signs are equal if and only if their boolean encodings agree. -/
theorem IsJordanSplitting.constituentSign_eq_iff_constituentSignBool_eq
    {M' : Type*} [AddCommGroup M'] [Module ℤ_[2] M'] [Module.Free ℤ_[2] M']
    [Module.Finite ℤ_[2] M'] {B' : BilinForm ℤ_[2] M'} {N' : ℕ → Submodule ℤ_[2] M'}
    (h : B.IsJordanSplitting 2 N) (h' : B'.IsJordanSplitting 2 N') (i : ℕ) :
    h.constituentSign i = h'.constituentSign i ↔
      h.constituentSignBool i = h'.constituentSignBool i := by
  unfold IsJordanSplitting.constituentSignBool
  rcases h.constituentSign_eq_one_or_neg_one i with h1 | h1 <;>
    rcases h'.constituentSign_eq_one_or_neg_one i with h2 | h2 <;> simp [h1, h2]

/-- Negating a constituent sign complements `IsJordanSplitting.constituentSignBool`. -/
theorem IsJordanSplitting.constituentSignBool_eq_not_of_constituentSign_eq_neg
    {N' : ℕ → Submodule ℤ_[2] M} (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N')
    {k : ℕ} (hneg : h'.constituentSign k = -h.constituentSign k) :
    h'.constituentSignBool k = !h.constituentSignBool k := by
  unfold IsJordanSplitting.constituentSignBool
  rcases h.constituentSign_eq_one_or_neg_one k with hk | hk <;> simp [hneg, hk]

/-- Equal constituents of two Jordan splittings of `B` have equal boolean signs. -/
theorem IsJordanSplitting.constituentSignBool_eq_of_eq {N' : ℕ → Submodule ℤ_[2] M}
    (h : B.IsJordanSplitting 2 N) (h' : B.IsJordanSplitting 2 N') {i : ℕ} (hEq : N' i = N i) :
    h'.constituentSignBool i = h.constituentSignBool i :=
  (h'.constituentSign_eq_iff_constituentSignBool_eq h i).mp (h.constituentSign_eq_of_eq h' hEq)

end FreeFinite

/-- The sign-weighted oddity sum modulo `8` on `Finset.Icc c d`, defined by
`∑ i ∈ Finset.Icc c d, (t i + if Odd (d + 1 - i) ∧ s i then 4 else 0)` for boolean signs `s`
(`true` for `-1`) and constituent oddities `t : ℕ → ZMod 8`. This is the compartment part of
`IsJordanSplitting.partialSignedOddity d`. -/
def compartmentSignedOddity (s : ℕ → Bool) (t : ℕ → ZMod (2 ^ 3)) (c d : ℕ) : ZMod (2 ^ 3) :=
  ∑ i ∈ Finset.Icc c d, (t i + if Odd (d + 1 - i) ∧ s i then 4 else 0)

/-- Expansion of `LinearMap.BilinForm.compartmentSignedOddity` as a sum over `Finset.Icc c d`. -/
theorem compartmentSignedOddity_def (s : ℕ → Bool) (t : ℕ → ZMod (2 ^ 3)) (c d : ℕ) :
    compartmentSignedOddity s t c d =
      ∑ i ∈ Finset.Icc c d, (t i + if Odd (d + 1 - i) ∧ s i then 4 else 0) :=
  (rfl)

/-- Evaluating `compartmentSignedOddity` at `(h.constituentSignBool, h.constituentOddity hB)`
recovers the sign-weighted oddity sum over `Finset.Icc c d` in terms of `h.constituentSign`. -/
theorem compartmentSignedOddity_constituentSignBool [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M]
    (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm) (c d : ℕ) :
    compartmentSignedOddity h.constituentSignBool (h.constituentOddity hB) c d =
      ∑ i ∈ Finset.Icc c d, (h.constituentOddity hB i +
        if Odd (d + 1 - i) ∧ h.constituentSign i = -1 then 4 else 0) := by
  simp only [compartmentSignedOddity_def, IsJordanSplitting.constituentSignBool_eq_true_iff]

/-- Flipping the boolean sign and shifting the oddity by `4` modulo `8` at the right endpoint `d`
of `Finset.Icc c d` leaves `compartmentSignedOddity` unchanged. -/
theorem compartmentSignedOddity_eq_of_flip_right {s s1 : ℕ → Bool} {t t1 : ℕ → ZMod (2 ^ 3)}
    {c d : ℕ} (hlt : ∀ i < d, s1 i = s i ∧ t1 i = t i)
    (hsd : s1 d = !s d) (htd : t1 d = t d + 4) :
    compartmentSignedOddity s1 t1 c d = compartmentSignedOddity s t c d := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases eq_or_ne i d with rfl | hne
  · have h4 : ∀ b : Bool, (4 : ZMod (2 ^ 3)) + (if !b then 4 else 0) = if b then 4 else 0 := by
      decide
    simp only [Nat.add_sub_cancel_left, odd_one, true_and, hsd, htd, add_assoc, h4]
  · rw [Finset.mem_Icc] at hi
    obtain ⟨hs, ht⟩ := hlt i (lt_of_le_of_ne hi.2 hne)
    rw [hs, ht]

end LinearMap.BilinForm
