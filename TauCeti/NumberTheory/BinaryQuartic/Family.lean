/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.LocallySoluble

/-!
# Soluble binary quartics attached to a family of invariant pairs

In an integral representative of a two-covering, the invariants of the quartic are
`(2⁴ I, 2⁶ J)` for the pair `(I, J)` indexing the curve. We take the family's invariant
set as input. This keeps the local conditions on the pair coupled, even at the prime
two where division by the scaling factors need not be integral.

* `locallySolubleForms`, `padicSolubleForms` and `realSolubleForms` are the global,
  finite-place and real sets used in the weighted orbit count.
* `mem_locallySolubleForms_iff_of_smul_eq` and `mem_padicSolubleForms_iff_of_smul_eq`
  allow changes of variables over the fraction field when both representatives are integral.
* `mem_locallySolubleForms_iff_local` passes from local conditions on invariant pairs
  to local conditions on quartics.

## Reference

M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015),
§§3.2–3.3, especially the sets S(F) and Sₚ(F), pp. 24–26.
-/

public section

open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

section Scaling

section Pairs

variable {R : Type*} [Semiring R] {S : Set (R × R)} {a b : R}

/-- The image of `S` under the invariant scaling for integral two-coverings. -/
def scaledInvariantPairs (S : Set (R × R)) : Set (R × R) :=
  (fun q ↦ (2 ^ 4 * q.1, 2 ^ 6 * q.2)) '' S

theorem mem_scaledInvariantPairs :
    (a, b) ∈ scaledInvariantPairs S ↔
      ∃ I J, (I, J) ∈ S ∧ a = 2 ^ 4 * I ∧ b = 2 ^ 6 * J := by
  simp only [scaledInvariantPairs, Set.mem_image, Prod.exists, Prod.mk.injEq, eq_comm]

/-- The pair `(2⁴a, 2⁶b)` lies in `scaledInvariantPairs S` exactly when `(a, b) ∈ S`. -/
@[simp↓] theorem mul_mem_scaledInvariantPairs_iff [IsLeftCancelMulZero R] [NeZero (2 : R)] :
    (2 ^ 4 * a, 2 ^ 6 * b) ∈ scaledInvariantPairs S ↔ (a, b) ∈ S := by
  rw [mem_scaledInvariantPairs]
  simp [mul_right_inj' (pow_ne_zero _ (two_ne_zero : (2 : R) ≠ 0))]

end Pairs

/-- Integral descent requires both divisibilities before testing the quotient pair. -/
theorem mem_scaledInvariantPairs_int_iff {S : Set (ℤ × ℤ)} {a b : ℤ} :
    (a, b) ∈ scaledInvariantPairs S ↔
      2 ^ 4 ∣ a ∧ 2 ^ 6 ∣ b ∧ (a / 2 ^ 4, b / 2 ^ 6) ∈ S := by
  constructor
  · rw [mem_scaledInvariantPairs]
    rintro ⟨I, J, h, rfl, rfl⟩
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, by
      rwa [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]⟩
  · rintro ⟨ha, hb, h⟩
    exact mem_scaledInvariantPairs.mpr ⟨_, _, h, (Int.mul_ediv_cancel' ha).symm,
      (Int.mul_ediv_cancel' hb).symm⟩

variable {R : Type*} [CommRing R] {S : Set (R × R)} {a b : R}

/-- The discriminant relation in terms of the original curve invariants. -/
theorem disc_relation_of_scaled_invariants {f : BinaryQuartic R}
    (hi : invI f = 2 ^ 4 * a) (hj : invJ f = 2 ^ 6 * b) :
    27 * disc f = 2 ^ 12 * (4 * a ^ 3 - b ^ 2) := by
  rw [disc_relation, hi, hj]
  ring

/-- Nonsingularity of the allowed pairs excludes singular forms, including at 2 and 3
over the corresponding rings of integers. -/
theorem disc_ne_zero_of_mem_scaledInvariantPairs [NoZeroDivisors R] [NeZero (2 : R)]
    (hS : ∀ I J, (I, J) ∈ S → 4 * I ^ 3 - J ^ 2 ≠ 0)
    {f : BinaryQuartic R} (hf : (invI f, invJ f) ∈ scaledInvariantPairs S) :
    disc f ≠ 0 := by
  obtain ⟨I, J, h, hi, hj⟩ := mem_scaledInvariantPairs.mp hf
  have hn : 27 * disc f ≠ 0 := by
    rw [disc_relation_of_scaled_invariants hi hj]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (hS I J h)
  exact right_ne_zero_of_mul hn

end Scaling

private theorem invariants_eq_of_smul_eq {R K : Type*} [CommRing R] [CommRing K]
    {φ : R →+* K} (hinj : Function.Injective φ) {f f' : BinaryQuartic R} {g : PGL(2, K)}
    (h : g • (φ ∘ f) = φ ∘ f') : invI f = invI f' ∧ invJ f = invJ f' := by
  constructor
  · apply hinj
    rw [← invI_comp, ← invI_comp, ← h, invI_smul_projGenLinGroup]
  · apply hinj
    rw [← invJ_comp, ← invJ_comp, ← h, invJ_smul_projGenLinGroup]

section Global

variable {S : Set (ℤ × ℤ)} {f : BinaryQuartic ℤ}

/-- Everywhere locally soluble integral forms with invariants above the family `S`. -/
def locallySolubleForms (S : Set (ℤ × ℤ)) : Set (BinaryQuartic ℤ) :=
  {f | IsEverywhereLocallySoluble (Int.castRingHom ℚ ∘ f) ∧
    (invI f, invJ f) ∈ scaledInvariantPairs S}

theorem mem_locallySolubleForms :
    f ∈ locallySolubleForms S ↔ IsEverywhereLocallySoluble (Int.castRingHom ℚ ∘ f) ∧
      (invI f, invJ f) ∈ scaledInvariantPairs S := Iff.rfl

/-- Membership is constant on the integral representatives of a rational orbit. -/
theorem mem_locallySolubleForms_iff_of_smul_eq {f' : BinaryQuartic ℤ} {g : PGL(2, ℚ)}
    (h : g • (Int.castRingHom ℚ ∘ f) = Int.castRingHom ℚ ∘ f') :
    f ∈ locallySolubleForms S ↔ f' ∈ locallySolubleForms S := by
  obtain ⟨hi, hj⟩ := invariants_eq_of_smul_eq (φ := Int.castRingHom ℚ) Int.cast_injective h
  rw [mem_locallySolubleForms, mem_locallySolubleForms, ← h,
    isEverywhereLocallySoluble_smul_projGenLinGroup_iff, hi, hj]

@[simp] theorem smul_mem_locallySolubleForms_iff (g : PGL(2, ℤ)) :
    g • f ∈ locallySolubleForms S ↔ f ∈ locallySolubleForms S :=
  (mem_locallySolubleForms_iff_of_smul_eq (projGenLinGroup_map_smul_comp f _ g)).symm

end Global

section Real

variable {S : Set (ℝ × ℝ)} {f : BinaryQuartic ℝ}

/-- Real soluble forms satisfying the family's real invariant condition. For sign
conditions the scaling of the invariant pair has no effect. -/
def realSolubleForms (S : Set (ℝ × ℝ)) : Set (BinaryQuartic ℝ) :=
  {f | IsSoluble f ∧ (invI f, invJ f) ∈ S}

theorem mem_realSolubleForms :
    f ∈ realSolubleForms S ↔ IsSoluble f ∧ (invI f, invJ f) ∈ S := Iff.rfl

@[simp] theorem smul_mem_realSolubleForms_iff (g : PGL(2, ℝ)) :
    g • f ∈ realSolubleForms S ↔ f ∈ realSolubleForms S := by
  simp [mem_realSolubleForms]

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {S : Set (ℤ_[p] × ℤ_[p])} {f f' : BinaryQuartic ℤ_[p]}

/-- Integral forms soluble over the p-adic field with scaled invariant pair from `S`. -/
def padicSolubleForms (S : Set (ℤ_[p] × ℤ_[p])) : Set (BinaryQuartic ℤ_[p]) :=
  {f | IsSoluble (algebraMap ℤ_[p] ℚ_[p] ∘ f) ∧ (invI f, invJ f) ∈ scaledInvariantPairs S}

theorem mem_padicSolubleForms :
    f ∈ padicSolubleForms S ↔ IsSoluble (algebraMap ℤ_[p] ℚ_[p] ∘ f) ∧
      (invI f, invJ f) ∈ scaledInvariantPairs S := Iff.rfl

/-- The local condition is constant on the integral representatives of a single
p-adic orbit, even when the change of variables is nonintegral. -/
theorem mem_padicSolubleForms_iff_of_smul_eq {g : PGL(2, ℚ_[p])}
    (h : g • (algebraMap ℤ_[p] ℚ_[p] ∘ f) = algebraMap ℤ_[p] ℚ_[p] ∘ f') :
    f ∈ padicSolubleForms S ↔ f' ∈ padicSolubleForms S := by
  obtain ⟨hi, hj⟩ := invariants_eq_of_smul_eq (IsFractionRing.injective ℤ_[p] ℚ_[p]) h
  rw [mem_padicSolubleForms, mem_padicSolubleForms, ← h, isSoluble_smul_projGenLinGroup_iff,
    hi, hj]

@[simp] theorem smul_mem_padicSolubleForms_iff (g : PGL(2, ℤ_[p])) :
    g • f ∈ padicSolubleForms S ↔ f ∈ padicSolubleForms S :=
  (mem_padicSolubleForms_iff_of_smul_eq (projGenLinGroup_map_smul_comp f _ g)).symm

end Padic

section LocalGlobal

variable {S : Set (ℤ × ℤ)} {U : Set (ℝ × ℝ)}
  {V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])}

/-- A real cone of invariant pairs, for example either discriminant sign, is unchanged
by the two-covering scaling. -/
theorem scaledInvariantPairs_eq_self
    (hU : ∀ t : ℝ, 0 < t → ∀ q ∈ U, (t ^ 2 * q.1, t ^ 3 * q.2) ∈ U) :
    scaledInvariantPairs U = U := by
  ext ⟨a, b⟩
  rw [mem_scaledInvariantPairs]
  constructor
  · rintro ⟨I, J, h, rfl, rfl⟩
    convert hU 4 (by norm_num) (I, J) h using 1
    norm_num
  · intro h
    exact ⟨_, _, hU (1 / 4) (by norm_num) (a, b) h, by ring, by ring⟩

/-- The condition at two alone forces the integral scaling factors. -/
theorem dvd_of_mem_scaledInvariantPairs_two {a b : ℤ} {T : Set (ℤ_[2] × ℤ_[2])}
    (h : ((a : ℤ_[2]), (b : ℤ_[2])) ∈ scaledInvariantPairs T) :
    2 ^ 4 ∣ a ∧ 2 ^ 6 ∣ b := by
  obtain ⟨I, J, _, hi, hj⟩ := mem_scaledInvariantPairs.mp h
  simpa using And.intro
    ((PadicInt.pow_p_dvd_int_iff (p := 2) 4 a).mp ⟨I, by simpa using hi⟩)
    ((PadicInt.pow_p_dvd_int_iff (p := 2) 6 b).mp ⟨J, by simpa using hj⟩)

/-- If the real condition `U` and the p-adic conditions `V p` cut out `S`, an integral
pair belongs to `scaledInvariantPairs S` exactly when its images belong to
`scaledInvariantPairs U` and to `scaledInvariantPairs (V p)` for every prime `p`. -/
theorem mem_scaledInvariantPairs_iff_local
    (hS : ∀ I J : ℤ, (I, J) ∈ S ↔ ((I : ℝ), (J : ℝ)) ∈ U ∧
      ∀ (p : ℕ) [Fact p.Prime], ((I : ℤ_[p]), (J : ℤ_[p])) ∈ V p)
    {a b : ℤ} :
    (a, b) ∈ scaledInvariantPairs S ↔
      ((a : ℝ), (b : ℝ)) ∈ scaledInvariantPairs U ∧
      ∀ (p : ℕ) [Fact p.Prime], ((a : ℤ_[p]), (b : ℤ_[p])) ∈ scaledInvariantPairs (V p) := by
  constructor
  · rw [mem_scaledInvariantPairs]
    rintro ⟨I, J, h, rfl, rfl⟩
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_mem_scaledInvariantPairs_iff]
      using (hS I J).mp h
  · rintro ⟨hu, hv⟩
    obtain ⟨⟨I, rfl⟩, ⟨J, rfl⟩⟩ := dvd_of_mem_scaledInvariantPairs_two (hv 2)
    rw [mul_mem_scaledInvariantPairs_iff, hS]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_mem_scaledInvariantPairs_iff]
      using And.intro hu hv

/-- **Local characterization of the soluble quartics of a family.** If the invariant
pairs are cut out by a real cone and p-adic conditions, an integral form belongs to the
global set exactly when it passes the real test and every p-adic test. -/
theorem mem_locallySolubleForms_iff_local
    (hS : ∀ I J : ℤ, (I, J) ∈ S ↔ ((I : ℝ), (J : ℝ)) ∈ U ∧
      ∀ (p : ℕ) [Fact p.Prime], ((I : ℤ_[p]), (J : ℤ_[p])) ∈ V p)
    (hU : ∀ t : ℝ, 0 < t → ∀ q ∈ U, (t ^ 2 * q.1, t ^ 3 * q.2) ∈ U)
    {f : BinaryQuartic ℤ} :
    f ∈ locallySolubleForms S ↔
      Int.castRingHom ℝ ∘ f ∈ realSolubleForms U ∧
      ∀ (p : ℕ) [Fact p.Prime], Int.castRingHom ℤ_[p] ∘ f ∈ padicSolubleForms (V p) := by
  rw [mem_locallySolubleForms, mem_scaledInvariantPairs_iff_local hS,
    scaledInvariantPairs_eq_self hU]
  simp only [mem_realSolubleForms, mem_padicSolubleForms, invI_comp, invJ_comp]
  simp only [Int.coe_castRingHom, isEverywhereLocallySoluble_intCast_iff, forall_and]
  simp only [Function.comp_def, map_intCast, and_and_and_comm]

end LocalGlobal

end TauCeti.BinaryQuartic
