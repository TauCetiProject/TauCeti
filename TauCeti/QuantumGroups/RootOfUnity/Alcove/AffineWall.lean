/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.QuantumGroups.RootOfUnity.DotOrbit
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Duality
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.CoxeterNumber
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Minuscule
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.ShiftedDominant
import TauCeti.QuantumGroups.RootOfUnity.Alcove.LowerWall
import TauCeti.QuantumGroups.RootOfUnity.LevelAlcove
import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.HighestRoot
import TauCeti.QuantumGroups.RootOfUnity.ReductiveAlcove.Basic

/-!
# Dominant weights on the affine wall and on lower walls, for every simple type

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field, with a base `b`, Weyl vector `ρ`, a symmetrizer `d` and a level `ℓ > 0`, and let `θ` be the
highest root of the level-`ℓ` pairing. A weight is integral when it pairs to an integer with every
simple coroot, so these are the weights of the simply connected root datum.

* `RootPairing.Base.exists_dominant_coroot'_highestRoot_add_weylVector_eq_iff`: if `ρ` lies in the
  fundamental alcove, the affine wall `⟨x, θ^∨⟩ = ℓ_θ` contains `z + ρ` for some dominant integral
  `z`, except in type `E₈` with `ℓ_θ = 30`.
* `RootPairing.Base.exists_dominant_mem_lowerWall`: apart from this exception, every alcove other
  than the fundamental one which contains `x + ρ` for a dominant integral `x` has a lower wall whose
  open facet contains `y + ρ` for a dominant integral `y`.
* `RootPairing.Base.exists_dominant_forall_lowerWall_ne`: in the exceptional case some such alcove
  has no hyperplane below it containing `y + ρ` for a dominant integral `y`.

If `d = 1` on the short roots, then `ℓ_θ = 30` means `ℓ = 30`, as `E₈` is simply laced. The bound on
`ℓ` is `30` in this type, so the exception is the smallest level that is allowed.

## The argument

The affine wall contains `z + ρ` exactly when `ℓ_θ - ⟨ρ, θ^∨⟩` is a value of `θ^∨` on a dominant
integral weight.

* If the determinant of the Cartan matrix is not `±1`, then `θ^∨` takes the value `1` at a minuscule
  weight.
* If `θ` is the highest root of `P` and there are two root lengths, then `θ^∨` takes the value `1`
  at the highest short root.
* Otherwise `P` has type `E₈`, `F₄` or `G₂`, and `θ` is the highest short root. In type `E₈` the
  coefficients of `θ^∨` are `2, 3, 4, 6, 5, 4, 3, 2`, so every natural number except `1` is a value.
  In type `F₄` the number `ℓ_θ` is odd and `⟨ρ, θ^∨⟩ = 11`, so the difference is even, and
  `⟨θ, θ^∨⟩ = 2`. In type `G₂` the number `ℓ_θ` is not divisible by `3` and `⟨ρ, θ^∨⟩ = 5`, so the
  difference is not `1`, and `θ^∨` takes the values `2` and `3` at the two dominant roots.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Theorem 2 and Lemma 11.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plates I–IX.
-/

public section

open Set TauCeti

namespace RootPairing

namespace Base

/-- The irreducible types whose Cartan matrix has determinant `±1` are `E₈`, `F₄` and `G₂`. -/
private theorem hasCartanType_of_isUnit_det {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    [Nonempty ι] {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) [DecidableEq b.support] (h : IsUnit b.cartanMatrix.det) :
    HasCartanType P b .E8 ∨ HasCartanType P b .F4 ∨ HasCartanType P b .G2 := by
  have ht := hasCartanType_classifiedDynkinType b
  obtain ⟨e, he⟩ := (hasCartanType_iff_reindex b _).mp ht
  rw [← Matrix.det_reindex_self e, he,
    DynkinType.isUnit_det_cartanMatrix_iff _ (valid_classifiedDynkinType b)] at h
  rcases h with h | h | h
  exacts [.inl (h ▸ ht), .inr (.inl (h ▸ ht)), .inr (.inr (h ▸ ht))]

/-- In type `E₈` every coefficient of the highest root is at least `2`, and both `2` and `3`
occur. -/
private theorem rootCoefficients_highestRoot_of_E8 {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    [Nonempty ι] {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    {b : P.Base} (h : HasCartanType P b .E8) :
    (∀ i, 2 ≤ b.rootCoefficients b.highestRoot i) ∧
      (∃ i, b.rootCoefficients b.highestRoot i = 2) ∧
        ∃ i, b.rootCoefficients b.highestRoot i = 3 := by
  obtain ⟨e, he⟩ :=
    DynkinType.hasCartanType_e8SimplyConnectedRootDatum.exists_supportEquiv_cartanMatrix_eq h
  have key (k : Fin 8) := (congrFun ((DynkinType.e8SimplyConnectedBase
    ).rootCoefficients_indexEquivOfCartanMatrixEq b e he
      DynkinType.e8SimplyConnectedBase.highestRoot) (e ⟨DynkinType.e8SimpleIndex k, by simp⟩)).trans
    ((congrArg _ (e.symm_apply_apply _)).trans
      (DynkinType.rootCoefficients_highestRoot_e8SimplyConnectedBase k))
  rw [indexEquivOfCartanMatrixEq_highestRoot] at key
  refine ⟨fun i ↦ ?_, ⟨_, key 0⟩, ⟨_, key 1⟩⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  obtain ⟨k, hk⟩ : ∃ k, DynkinType.e8SimpleIndex k = j :=
    ⟨⟨j, DynkinType.mem_support_e8SimplyConnectedBase.mp j.property⟩, Fin.ext (by simp)⟩
  obtain rfl : (⟨DynkinType.e8SimpleIndex k, by simp⟩ :
    DynkinType.e8SimplyConnectedBase.support) = j := Subtype.ext hk
  rw [key]
  fin_cases k <;> decide

section Ordered

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

omit [P.IsIrreducible] in
/-- The highest root and the highest short root are dominant integral weights. -/
private theorem exists_natCast_eq_coroot'_root {j : ι}
    (hj : j = b.highestRoot ∨ j = b.highestShortRoot) {i : ι} (hi : i ∈ b.support) :
    ∃ n : ℕ, P.coroot' i (P.root j) = n := by
  have h : 0 ≤ P.pairingIn ℤ j i := by
    rcases hj with rfl | rfl
    · exact b.pairingIn_highestRoot_nonneg hi
    · have := P.flip_isReduced
      simpa [highestShortRoot_def] using
        b.flip.pairingIn_highestRoot_right_nonneg (j := i)
          (by simpa using b.isPos_of_mem_support hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  exact ⟨n, by rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, hn]; simp⟩

/-- If there are two root lengths, the coroot of the highest root is `1` at the highest short
root. -/
private theorem pairingIn_highestShortRoot_highestRoot (h : b.highestShortRoot ≠ b.highestRoot) :
    P.pairingIn ℤ b.highestShortRoot b.highestRoot = 1 := by
  refine (b.pairingIn_highestRoot_right_eq_zero_or_eq_one b.isPos_highestShortRoot
    h).resolve_left fun h0 ↦ ?_
  -- `⟨θ, θ_s^∨⟩ ≥ ⟨θ, θ^∨⟩ = 2`
  have h1 := b.coroot'_le_coroot'_highestShortRoot (y := P.root b.highestRoot) (fun i hi ↦ by
    obtain ⟨n, hn⟩ := b.exists_natCast_eq_coroot'_root (.inl rfl) hi
    rw [hn]
    positivity) b.highestRoot
  rw [root_coroot'_eq_pairing, root_coroot'_eq_pairing, pairing_same,
    ← P.algebraMap_pairingIn ℤ b.highestRoot, P.pairingIn_eq_zero_iff.mp h0, map_zero] at h1
  exact two_pos.not_ge h1

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- A dominant integral weight at which `⟨·, αᵢ^∨⟩` is `1` and the other simple coroots vanish takes
at every coroot the coefficient of `αᵢ^∨` in it. -/
private theorem exists_coroot'_eq_rootCoefficients_flip (i : b.flip.support) :
    ∃ u : M, (∀ k ∈ b.support, ∃ n : ℕ, P.coroot' k u = n) ∧
      ∀ j, P.coroot' j u = b.flip.rootCoefficients j i := by
  classical
  obtain ⟨u, hu⟩ := b.flip.exists_forall_root'_eq fun k ↦ if k = i then (1 : K) else 0
  refine ⟨u, fun k hk ↦ ⟨if k = i then 1 else 0, ?_⟩, fun j ↦ ?_⟩
  · rw [← flip_root', hu k (by simpa using hk)]
    split_ifs <;> simp
  · rw [← flip_root', root', ← b.flip.sum_rootCoefficients_smul_root j]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)]
    · rw [← root', hu i i.property, ite_eq_left rfl, zsmul_one]
    · rw [← root', hu k k.property, ite_eq_right (Subtype.coe_ne_coe.mpr hk), smul_zero]

variable [Invertible (2 : K)] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]

omit [Invertible (2 : K)] in
/-- The case of a type with Cartan determinant other than `±1`: the coroot `θ^∨` is `1` at a
minuscule weight. -/
private theorem exists_dominant_coroot'_highestRoot_eq_one [DecidableEq b.flip.support]
    (h : ¬ IsUnit b.flip.cartanMatrix.det) :
    ∃ u : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) ∧
      P.coroot' (b.levelPairing hd ℓ).highestRoot u = 1 := by
  have := P.flip_isReduced
  obtain ⟨u, hu, i, hi, hui⟩ := b.flip.exists_minuscule_of_not_isUnit_det h
  simp only [isPos_flip_iff, flip_root', flip_support] at hu hi hui
  have hdom : ∀ i ∈ b.support, 0 ≤ P.coroot' i u := fun i hi ↦ by
    rcases hu i (b.isPos_of_mem_support hi) with h | h <;> rw [h]
    exact zero_le_one
  refine ⟨u, fun i hi ↦ ?_, (hu _ ((isPos_levelPairing_iff hd ℓ b _).mp
    (b.levelPairing hd ℓ).isPos_highestRoot)).resolve_left fun h0 ↦ ?_⟩
  · rcases hu i (b.isPos_of_mem_support hi) with h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
  · have hl : (0 : K) < rootLevel d ℓ i := Nat.cast_pos.mpr (rootLevel_pos i)
    have h1 := root'_le_root'_highestRoot (P := P.levelPairing hd ℓ) (b := b.levelPairing hd ℓ)
      (x := u) (fun k hk ↦ by
        rw [root'_levelPairing]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hdom k (by simpa using hk))) i
    rw [root'_levelPairing, root'_levelPairing, h0, hui, mul_zero, mul_one] at h1
    exact (inv_pos.mpr hl).not_ge h1

omit [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Invertible (2 : K)] in
/-- If all the numbers `ℓ_β` are equal and `d_i = p d_j` for a prime `p`, then `p` does not divide
`ℓ_β`. -/
private theorem not_dvd_rootLevel {i j : ι} {p : ℕ} (hp : p.Prime)
    (hall : ∀ i, rootLevel d ℓ i = rootLevel d ℓ b.highestShortRoot)
    (h : d i = p * d j) : ¬ p ∣ rootLevel d ℓ b.highestShortRoot := by
  rcases rootLevel_eq_or_eq_mul (ℓ := ℓ) hp h with h' | h'
  · exact hall j ▸ h'.2
  · rw [hall i, hall j] at h'
    have := hp.two_le
    have := rootLevel_pos (d := d) (ℓ := ℓ) b.highestShortRoot
    nlinarith

omit [LinearOrder K] [IsStrictOrderedRing K] [P.IsIrreducible] in
/-- `⟨ρ, θ_s^∨⟩ = h - 1` for the highest short root `θ_s` and the Coxeter number `h`. -/
private theorem coroot'_highestShortRoot_weylVector [CharZero K] {t : DynkinType}
    (h : HasCartanType P.flip b.flip t) (ht : t.Valid) :
    P.coroot' b.highestShortRoot (weylVector P b) = ((t.coxeterNumber - 1 : ℤ) : K) := by
  have := P.flip_isReduced
  rw [coroot'_weylVector_eq_height_flip, highestShortRoot_def,
    eq_sub_of_add_eq (h.height_highestRoot_add_one ht)]

include hd in
omit [Nonempty ι] [NeZero ℓ] [Invertible (2 : K)] in
/-- In type `E₈` the numbers `ℓ_β` are all equal, since a symmetrizer is constant. -/
private theorem rootLevel_eq_of_E8 (h : HasCartanType P b .E8) (i j : ι) :
    rootLevel d ℓ i = rootLevel d ℓ j := by
  have hsl := (h.isSimplyLaced_iff_of_valid DynkinType.valid_E8).mpr DynkinType.isSimplyLaced_E8
  have hd1 : d i = d j := by
    simpa using hd.mul_eq_mul (P.isSymmetrizer_one_of_pairing_comm
      (b.pairing_comm_of_isSimplyLaced hsl)) i j
  rw [rootLevel_def, rootLevel_def, hd1]

/-- Type `E₈`: every `k ≥ ⟨ρ, θ_s^∨⟩ + 2 = 31` is a value of `θ_s^∨` at `z + ρ`. -/
private theorem exists_dominant_of_E8 (h : HasCartanType P b .E8) {k : ℕ} (hk : 31 ≤ k) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' b.highestShortRoot (z + weylVector P b) = k := by
  have := P.flip_isReduced
  obtain ⟨-, ⟨i, hi⟩, j, hj⟩ := rootCoefficients_highestRoot_of_E8 h.flip
  obtain ⟨u, hu, hui⟩ := b.exists_coroot'_eq_rootCoefficients_flip i
  obtain ⟨v, hv, hvj⟩ := b.exists_coroot'_eq_rootCoefficients_flip j
  refine b.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_two_of_eq_three ?_ hu
    (by rw [hui, highestShortRoot_def, hi, Int.cast_ofNat]) hv
    (by rw [hvj, highestShortRoot_def, hj, Int.cast_ofNat])
  rw [b.coroot'_highestShortRoot_weylVector h.flip DynkinType.valid_E8]
  norm_num
  exact_mod_cast hk

/-- Type `E₈`: `⟨z + ρ, θ_s^∨⟩ ≠ 30` for every dominant integral `z`. -/
private theorem coroot'_add_weylVector_ne_of_E8 (h : HasCartanType P b .E8) {z : M}
    (hz : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) :
    P.coroot' b.highestShortRoot (z + weylVector P b) ≠ 30 := by
  have := P.flip_isReduced
  intro h30
  rw [map_add, b.coroot'_highestShortRoot_weylVector h.flip DynkinType.valid_E8] at h30
  have h1 : P.coroot' b.highestShortRoot z = 1 := by
    rw [eq_sub_of_add_eq h30]
    norm_num
  -- some simple coroot is at least `1` at `z`, and its coefficient is at least `2`
  choose! n hn using hz
  have hsum : P.coroot' b.highestShortRoot z =
      ((∑ i : b.flip.support, b.flip.rootCoefficients b.flip.highestRoot i * n i : ℤ) : K) := by
    rw [← flip_root', root', highestShortRoot_def, ← b.flip.sum_rootCoefficients_smul_root,
      map_sum, LinearMap.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, LinearMap.smul_apply, ← root', flip_root', hn i (by simpa using i.property),
      zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [hsum, Int.cast_eq_one] at h1
  have h2 := (rootCoefficients_highestRoot_of_E8 h.flip).1
  have h0 : ∀ i ∈ Finset.univ,
      0 ≤ b.flip.rootCoefficients b.flip.highestRoot i * (n (i : ι) : ℤ) := fun i _ ↦
    mul_nonneg (by linarith [h2 i]) (Int.natCast_nonneg _)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have h3 := Finset.single_le_sum h0 (Finset.mem_univ i)
  rw [h1] at h3
  have h4 : 1 ≤ (n (i : ι) : ℤ) := by
    have := right_ne_zero_of_mul hi
    omega
  nlinarith [h2 i]

include hd in
omit [P.IsIrreducible] in
/-- Type `F₄` with all the numbers `ℓ_β` equal to `k`: then `k` is odd and `⟨ρ, θ_s^∨⟩ = 11`. -/
private theorem exists_dominant_of_F4 (h : HasCartanType P b .F4)
    (hall : ∀ i, rootLevel d ℓ i = rootLevel d ℓ b.highestShortRoot)
    (hlt : P.coroot' b.highestShortRoot (weylVector P b) < rootLevel d ℓ b.highestShortRoot) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' b.highestShortRoot (z + weylVector P b) = rootLevel d ℓ b.highestShortRoot := by
  obtain ⟨e, he⟩ : ∃ e : b.support ≃ Fin 4, ∀ i j,
      b.cartanMatrix i j = CartanMatrix.F₄ (e i) (e j) := by
    obtain ⟨e, he⟩ := (hasCartanType_iff b _).mp h
    exact ⟨e, fun i j ↦ by rw [he i j, DynkinType.cartanMatrix_F4]; rfl⟩
  have hodd : ¬ 2 ∣ rootLevel d ℓ b.highestShortRoot := by
    refine b.not_dvd_rootLevel Nat.prime_two hall (i := e.symm 1) (j := e.symm 2) ?_
    have h1 := hd.mul_pairingIn (e.symm 1) (e.symm 2)
    have h2 : P.pairingIn ℤ (e.symm 2) (e.symm 1) = -1 := by
      simpa [cartanMatrixIn_def, CartanMatrix.F₄] using he (e.symm 2) (e.symm 1)
    have h3 : P.pairingIn ℤ (e.symm 1) (e.symm 2) = -2 := by
      simpa [cartanMatrixIn_def, CartanMatrix.F₄] using he (e.symm 1) (e.symm 2)
    rw [h2, h3] at h1
    omega
  have hρ := b.coroot'_highestShortRoot_weylVector h.flip DynkinType.valid_F4
  simp only [DynkinType.dual_F4, DynkinType.coxeterNumber_F4] at hρ
  rw [show (((12 : ℕ) - 1 : ℤ) : K) = 11 by norm_num] at hρ
  rw [hρ] at hlt
  have hlt' : 11 < rootLevel d ℓ b.highestShortRoot := by exact_mod_cast hlt
  obtain ⟨a, ha⟩ : ∃ a, 11 + 2 * a = rootLevel d ℓ b.highestShortRoot :=
    ⟨(rootLevel d ℓ b.highestShortRoot - 11) / 2, by omega⟩
  have h2 := AddSubmonoid.subset_closure (s := {n : ℕ | ∃ u : M,
    (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) ∧ P.coroot' b.highestShortRoot u = n})
    ⟨P.root b.highestShortRoot, fun i hi ↦ b.exists_natCast_eq_coroot'_root (.inr rfl) hi,
      ((P.root_coroot'_eq_pairing _ _).trans (P.pairing_same _)).trans Nat.cast_ofNat.symm⟩
  refine b.exists_dominant_coroot'_add_weylVector_eq_natCast ?_ (nsmul_mem h2 a)
  rw [hρ, ← ha, smul_eq_mul]
  push_cast
  ring

include hd in
/-- Type `G₂` with all the numbers `ℓ_β` equal to `k`: then `3 ∤ k` and `⟨ρ, θ_s^∨⟩ = 5`. -/
private theorem exists_dominant_of_G2 (h : HasCartanType P b .G2)
    (hall : ∀ i, rootLevel d ℓ i = rootLevel d ℓ b.highestShortRoot)
    (hlt : P.coroot' b.highestShortRoot (weylVector P b) < rootLevel d ℓ b.highestShortRoot) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' b.highestShortRoot (z + weylVector P b) = rootLevel d ℓ b.highestShortRoot := by
  obtain ⟨e, he⟩ : ∃ e : b.support ≃ Fin 2, ∀ i j,
      b.cartanMatrix i j = (!![2, -1; -3, 2] : Matrix (Fin 2) (Fin 2) ℤ) (e i) (e j) := by
    obtain ⟨e, he⟩ := (hasCartanType_iff b _).mp h
    exact ⟨e, fun i j ↦ by rw [he i j, DynkinType.cartanMatrix_G2_eq]; rfl⟩
  have hd3 : d (e.symm 1) = 3 * d (e.symm 0) := by
    have h1 := hd.mul_pairingIn (e.symm 1) (e.symm 0)
    have h2 : P.pairingIn ℤ (e.symm 0) (e.symm 1) = -1 := by
      simpa [cartanMatrixIn_def] using he (e.symm 0) (e.symm 1)
    have h3 : P.pairingIn ℤ (e.symm 1) (e.symm 0) = -3 := by
      simpa [cartanMatrixIn_def] using he (e.symm 1) (e.symm 0)
    rw [h2, h3] at h1
    omega
  have h3 := b.not_dvd_rootLevel Nat.prime_three hall hd3
  -- so `d_θ = 3 d_(θ_s)`, and `⟨θ, θ_s^∨⟩ = 3`
  have hθ : d b.highestRoot = 3 * d b.highestShortRoot := by
    have h1 := hd.apply_eq_or b.highestRoot b.highestShortRoot
    have h2 := hd.apply_highestShortRoot_le b (e.symm 0)
    have h3 := hd.apply_le_apply_highestRoot b (e.symm 1)
    have h4 := hd.pos b.highestShortRoot
    omega
  have hval : P.pairingIn ℤ b.highestRoot b.highestShortRoot = 3 := by
    have h1 := hd.mul_pairingIn b.highestShortRoot b.highestRoot
    have h2 := hd.pos b.highestShortRoot
    have hne : b.highestShortRoot ≠ b.highestRoot := fun h' ↦ by
      rw [← h'] at hθ
      omega
    rw [b.pairingIn_highestShortRoot_highestRoot hne, hθ] at h1
    push_cast at h1
    nlinarith
  have hρ := b.coroot'_highestShortRoot_weylVector h.flip DynkinType.valid_G2
  simp only [DynkinType.dual_G2, DynkinType.coxeterNumber_G2] at hρ
  rw [show (((6 : ℕ) - 1 : ℤ) : K) = 5 by norm_num] at hρ
  refine b.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_two_of_eq_three ?_
    (fun i hi ↦ b.exists_natCast_eq_coroot'_root (.inr rfl) hi) (by simp)
    (fun i hi ↦ b.exists_natCast_eq_coroot'_root (.inl rfl) hi)
    (by rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, hval]; simp)
  rw [hρ] at hlt ⊢
  have hlt' : 5 < rootLevel d ℓ b.highestShortRoot := by exact_mod_cast hlt
  have : 7 ≤ rootLevel d ℓ b.highestShortRoot := by omega
  norm_num
  exact_mod_cast this

/-- **The affine wall carries a dominant weight, except in type `E₈` with `ℓ_θ = 30`.** Let `P` be a
finite, reduced, irreducible, crystallographic root pairing over a linearly ordered field, `d` a
symmetrizer and `ℓ > 0`, and let `θ` be the highest root of `P_ℓ`. If `ρ` lies in the fundamental
alcove of `P_ℓ`, then `⟨z + ρ, θ^∨⟩ = ℓ_θ` for some dominant integral `z` if and only if `P` is not
of type `E₈` or `ℓ_θ ≠ 30`. -/
theorem exists_dominant_coroot'_highestRoot_add_weylVector_eq_iff
    (hρ : weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) :
    (∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' (b.levelPairing hd ℓ).highestRoot (z + weylVector P b) =
        rootLevel d ℓ (b.levelPairing hd ℓ).highestRoot) ↔
      ¬ (HasCartanType P b .E8 ∧ rootLevel d ℓ (b.levelPairing hd ℓ).highestRoot = 30) := by
  classical
  have hlt := ((mem_fundamentalAlcove_levelPairing_iff P hd ℓ b).mp hρ _
    ((isPos_levelPairing_iff hd ℓ b _).mp (b.levelPairing hd ℓ).isPos_highestRoot)).2
  constructor
  · rintro ⟨z, hz, hzθ⟩ ⟨hE, h30⟩
    rw [b.highestRoot_levelPairing_of_forall_rootLevel_eq hd fun i ↦
      b.rootLevel_eq_of_E8 hd hE i _] at hzθ h30
    exact b.coroot'_add_weylVector_ne_of_E8 hE hz (by rw [hzθ, h30, Nat.cast_ofNat])
  · intro hexc
    by_cases hdet : IsUnit b.flip.cartanMatrix.det
    · rcases b.highestRoot_levelPairing_eq_or hd (ℓ := ℓ) with ⟨hθ, hall⟩ | ⟨hθ, hne⟩
      · rw [hθ] at hlt hexc ⊢
        have := P.flip_isReduced
        rcases b.flip.hasCartanType_of_isUnit_det hdet with h | h | h
        · have h' : HasCartanType P b .E8 := h.flip
          have h29 := b.coroot'_highestShortRoot_weylVector h DynkinType.valid_E8
          simp only [DynkinType.coxeterNumber_E8] at h29
          rw [h29] at hlt
          norm_num at hlt
          have : 29 < rootLevel d ℓ b.highestShortRoot := by exact_mod_cast hlt
          have h30 : rootLevel d ℓ b.highestShortRoot ≠ 30 := fun h ↦ hexc ⟨h', h⟩
          exact b.exists_dominant_of_E8 h' (by omega)
        · exact b.exists_dominant_of_F4 hd h.flip hall hlt
        · exact b.exists_dominant_of_G2 hd h.flip hall hlt
      · rw [hθ] at hlt ⊢
        exact b.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_one hlt.le
          (fun i hi ↦ b.exists_natCast_eq_coroot'_root (.inr rfl) hi) (by
            rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ,
              b.pairingIn_highestShortRoot_highestRoot hne, map_one])
    · obtain ⟨u, hu, hu1⟩ := b.exists_dominant_coroot'_highestRoot_eq_one hd (ℓ := ℓ) hdet
      exact b.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_one hlt.le hu hu1

/-- **Every alcove which meets the dominant weights and is not the fundamental one has a lower wall
with a dominant weight, except in type `E₈` with `ℓ_θ = 30`.** Let `P` be a finite, reduced,
irreducible, crystallographic root pairing over a linearly ordered field, `d` a symmetrizer and
`ℓ > 0`, let `θ` be the highest root of `P_ℓ`, and exclude type `E₈` with `ℓ_θ = 30`. Let `x` be
dominant integral with `x + ρ` on no wall of `W_ℓ` and outside the fundamental alcove. Then there
are a dominant integral `y`, a positive root `βⱼ` and `n ≥ 1` such that:
* `⟨y + ρ, βⱼ^∨⟩ = n ℓ_j < ⟨x + ρ, βⱼ^∨⟩`;
* `y + ρ` lies on no other hyperplane `⟨·, βᵢ^∨⟩ = m ℓ_i` with `βᵢ` positive;
* no hyperplane separates `x + ρ` from `y + ρ`. -/
theorem exists_dominant_mem_lowerWall
    (hexc : ¬ (HasCartanType P b .E8 ∧ rootLevel d ℓ (b.levelPairing hd ℓ).highestRoot = 30))
    {x : M} (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j)
    (hxA : x + weylVector P b ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) :
    ∃ y, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧ ∃ (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
      P.coroot' j (y + weylVector P b) = n * rootLevel d ℓ j ∧
      n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) ∧
      (∀ i (m : ℤ), b.IsPos i → P.coroot' i (y + weylVector P b) = m * rootLevel d ℓ i →
        i = j ∧ m = n) ∧
      ∀ i (m : ℤ), (m * rootLevel d ℓ i < P.coroot' i (x + weylVector P b) →
          m * rootLevel d ℓ i ≤ P.coroot' i (y + weylVector P b)) ∧
        (P.coroot' i (x + weylVector P b) < m * rootLevel d ℓ i →
          P.coroot' i (y + weylVector P b) ≤ m * rootLevel d ℓ i) := by
  -- the dot orbit of `x` has a dominant integral point in the alcove, so the alcove contains `ρ`
  obtain ⟨v, ⟨hv, -⟩, -⟩ :=
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd
      (fun i hi ↦ by obtain ⟨n, hn⟩ := hx i hi; exact ⟨n, by rw [hn, Int.cast_natCast]⟩) hreg
  have hρ : weylVector P b ∈
      fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
    simpa using ((mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove hd).mp
      (nonempty_rootLevelAlcove_iff.mp
        ⟨v, (mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove hd).mpr hv⟩)).2
  obtain ⟨z, hz, hzθ⟩ :=
    (b.exists_dominant_coroot'_highestRoot_add_weylVector_eq_iff hd hρ).mpr hexc
  exact b.exists_dominant_coroot'_add_weylVector_eq_mul_rootLevel hd hz hzθ hx hreg hxA

/-- **The exception in `RootPairing.Base.exists_dominant_mem_lowerWall` is necessary.** Let `P` be a
finite, reduced, irreducible, crystallographic root pairing of type `E₈` over a linearly ordered
field, `d` a symmetrizer and `ℓ > 0` with `ℓ_θ = 30`, where `θ` is the highest root of `P_ℓ`. Then
`ρ` lies in the fundamental alcove, and there is a dominant integral `x` with `x + ρ` on no wall of
`W_ℓ` and outside the fundamental alcove, such that no hyperplane `⟨·, βⱼ^∨⟩ = n ℓ_j` below `x + ρ`,
with `βⱼ` positive and `n ≥ 1`, contains `y + ρ` for a dominant integral `y`. -/
theorem exists_dominant_forall_lowerWall_ne (hE : HasCartanType P b .E8)
    (h30 : rootLevel d ℓ (b.levelPairing hd ℓ).highestRoot = 30) :
    weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ∧
    ∃ x : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) ∧
      x + weylVector P b ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ∧
      ∀ y : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) → ∀ (j : ι) (n : ℤ), b.IsPos j →
        1 ≤ n → n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) →
          P.coroot' j (y + weylVector P b) ≠ n * rootLevel d ℓ j := by
  have hρ : weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
    refine (mem_fundamentalAlcove_levelPairing_iff P hd ℓ b).mpr fun j hj ↦ ?_
    have hone : ∀ i ∈ b.support, P.coroot' i (weylVector P b) = 1 := fun i hi ↦
      coroot'_weylVector P b hi
    refine ⟨coroot'_pos_of_mem_posRoots P b ((mem_openDominantChamber P b _).mpr fun i hi ↦ by
      rw [hone i hi]; exact one_pos) ((mem_posRoots P b j).mpr hj), ?_⟩
    refine (b.coroot'_le_coroot'_highestShortRoot (fun i hi ↦ by
      rw [hone i hi]; exact zero_le_one) j).trans_lt ?_
    rw [b.coroot'_highestShortRoot_weylVector hE.flip DynkinType.valid_E8,
      b.rootLevel_eq_of_E8 hd hE j (b.levelPairing hd ℓ).highestRoot, h30]
    norm_num
  refine ⟨hρ, ?_⟩
  by_contra! h
  refine (b.exists_dominant_coroot'_highestRoot_add_weylVector_eq_iff hd hρ).mp
    (b.exists_dominant_coroot'_highestRoot_add_weylVector_eq hd hρ fun x hx hreg hxA ↦ ?_)
    ⟨hE, h30⟩
  obtain ⟨y, hy, j, n, hj, hn, hlt, hyn⟩ := h x hx hreg hxA
  exact ⟨y, hy, j, n, hj, hn, hyn, hlt⟩

end Ordered

end Base

end RootPairing
