/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.Algebra.Group.PowerClassGroup.Torsion
public import TauCeti.GroupTheory.Torsion.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Primary.Coprime
import TauCeti.Algebra.Group.Prod
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Multiples

/-!
# Numerical invariants of local Galois abelianizations

The abelianization of the absolute Galois group of a finite extension of `ℚ_p` has a finite
torsion group and a torsion-free quotient of the form `ℤ_p^d × ℤ̂`. The number of power classes
in this quotient singles out `p` and determines the degree `d`. The prime-to-`p` and `p`-primary
parts of the torsion give the residue degree and the base-`p` logarithm of the number of
`p`-power roots of unity, respectively.

Following Hoshi, *Introduction to mono-anabelian geometry*, Lemma 3.4 and Proposition 3.6,
and Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
Proposition 3.1, we define these numbers and the resulting ramification index on the group
alone. All five are invariant even under abstract group isomorphisms.

The prime test uses `ENat.card` so that infinite quotients exceed every finite bound. Inside
integer logarithms we use `Nat.card`, which reads an infinite cardinality as zero. The formulas
on the local-field products below involve only finite counts.
-/

public section

noncomputable section

open CommGroup (torsion)

namespace TauCeti.LocalAnabelian

variable (A : Type*) [CommGroup A]

open Classical in
/-- The unique prime `ℓ` at which the torsion-free quotient has at least `ℓ²` power classes,
or zero if there is no such unique prime. -/
def residuePrime : ℕ :=
  if h : ∃! ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCardModTorsion A ℓ then h.choose else 0

/-- The degree counts the extra dimensions beyond the single procyclic factor. -/
def localDegree : ℕ :=
  Nat.log (residuePrime A) (powerClassCardModTorsion A (residuePrime A)).toNat - 1

theorem localDegree_def :
    localDegree A =
      Nat.log (residuePrime A) (powerClassCardModTorsion A (residuePrime A)).toNat - 1 :=
  (rfl)

/-- The residue degree is the logarithm of one plus the size of the prime-to-`p` torsion.
We count this part by the index of the primary component in the torsion group. -/
def residueDegree : ℕ :=
  Nat.log (residuePrime A)
    ((AddCommGroup.primaryComponent (Additive (torsion A)) (residuePrime A)).index + 1)

theorem residueDegree_def :
    residueDegree A = Nat.log (residuePrime A)
      ((AddCommGroup.primaryComponent (Additive (torsion A)) (residuePrime A)).index + 1) :=
  (rfl)

/-- The residue degree is the logarithm of one plus the number of torsion elements of order
prime to the recovered prime. -/
theorem residueDegree_eq_log_card_coprime :
    residueDegree A = Nat.log (residuePrime A)
      (Nat.card {x : torsion A // (orderOf x).Coprime (residuePrime A)} + 1) := by
  have htor := CommMonoid.torsion.isMulTorsion (G := A)
  rw [CommGroup.torsion_eq_torsion_submonoid] at htor
  have ht : IsAddTorsion (Additive (torsion A)) := fun x ↦
    (isOfFinAddOrder_ofMul_iff (x := x.toMul)).mpr (htor x.toMul)
  rw [residueDegree_def, AddSubgroup.index_eq_card, ← Nat.card_eq_of_bijective _
    (ht.mk_primaryComponent_restrict_coprime_bijective (residuePrime A))]
  exact congrArg (fun m ↦ Nat.log (residuePrime A) (m + 1))
    (Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun x ↦ by
      rw [addOrderOf_ofMul_eq_orderOf])).symm

/-- The base-`p` logarithm of the order of the `p`-primary torsion, for the recovered prime. -/
def logPrimaryTorsion : ℕ :=
  Nat.log (residuePrime A)
    (Nat.card (AddCommGroup.primaryComponent (Additive (torsion A)) (residuePrime A)))

theorem logPrimaryTorsion_def :
    logPrimaryTorsion A = Nat.log (residuePrime A)
      (Nat.card (AddCommGroup.primaryComponent (Additive (torsion A)) (residuePrime A))) :=
  (rfl)

/-- The degree divided by the residue degree, with value zero when the latter is zero. -/
def ramificationIndex : ℚ :=
  (localDegree A : ℚ) / residueDegree A

theorem ramificationIndex_def :
    ramificationIndex A = (localDegree A : ℚ) / residueDegree A :=
  (rfl)

/-- The fallback value occurs exactly when the prime test fails to give a unique answer. -/
theorem residuePrime_eq_zero_iff :
    residuePrime A = 0 ↔ ¬ ∃! ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCardModTorsion A ℓ := by
  unfold residuePrime
  split
  · next h => exact iff_of_false h.choose_spec.1.1.ne_zero (not_not.mpr h)
  · next h => exact iff_of_true rfl h

/-- A nonzero answer is characterized by the power-class test at every prime. -/
theorem residuePrime_eq_iff {p : ℕ} (hp : p ≠ 0) :
    residuePrime A = p ↔
      ∀ ℓ : ℕ, (ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCardModTorsion A ℓ) ↔ ℓ = p := by
  constructor
  · intro h
    have hu := not_not.mp (mt (residuePrime_eq_zero_iff A).mpr (h.symm ▸ hp))
    rw [residuePrime, dite_eq_left hu] at h
    intro ℓ
    rw [← h]
    exact hu.choose_eq_iff.symm.trans eq_comm
  · intro h
    have hu : ∃! ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCardModTorsion A ℓ :=
      ⟨p, (h p).mpr rfl, fun ℓ ↦ (h ℓ).mp⟩
    rw [residuePrime, dite_eq_left hu]
    exact (h _).mp hu.choose_spec.1

section Congruence

variable {A} {B : Type*} [CommGroup B] (e : A ≃* B)

include e

/-- The recovered prime is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.residuePrime_congr : residuePrime A = residuePrime B := by
  by_cases h : residuePrime B = 0
  · rw [h, residuePrime_eq_zero_iff]
    simpa only [e.powerClassCardModTorsion_congr] using (residuePrime_eq_zero_iff B).mp h
  · rw [residuePrime_eq_iff A h]
    simpa only [e.powerClassCardModTorsion_congr] using (residuePrime_eq_iff B h).mp rfl

/-- The recovered degree is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.localDegree_congr : localDegree A = localDegree B := by
  rw [localDegree_def, localDegree_def, e.residuePrime_congr, e.powerClassCardModTorsion_congr]

/-- The recovered residue degree is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.residueDegree_congr : residueDegree A = residueDegree B := by
  let t := (TauCeti.Subgroup.congrOfMapEq e e.map_torsion).toAdditive
  rw [residueDegree_def, residueDegree_def, e.residuePrime_congr,
    ← t.map_primaryComponent, AddSubgroup.index_map_equiv]

/-- Isomorphic groups have the same logarithmic primary torsion count. -/
theorem _root_.MulEquiv.logPrimaryTorsion_congr : logPrimaryTorsion A = logPrimaryTorsion B := by
  let t := (TauCeti.Subgroup.congrOfMapEq e e.map_torsion).toAdditive
  rw [logPrimaryTorsion_def, logPrimaryTorsion_def, e.residuePrime_congr,
    Nat.card_congr (t.primaryComponent (residuePrime B)).toEquiv]

/-- The recovered ramification index is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.ramificationIndex_congr : ramificationIndex A = ramificationIndex B := by
  rw [ramificationIndex_def, ramificationIndex_def, e.localDegree_congr, e.residueDegree_congr]

end Congruence

section Computation

universe u

variable {A} {p d f a : ℕ} [hp : Fact p.Prime]

/-- For a torsion-free quotient `ℤ_p^d × ℤ̂`, the number of classes modulo `n` is
`p^(d v_p(n)) n`. The procyclic factor contributes even when `n` is prime to `p`. -/
theorem _root_.MulEquiv.powerClassCardModTorsion_of_equiv_prod
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u}))
    {n : ℕ} (hn : n ≠ 0) :
    powerClassCardModTorsion A n = ↑((p ^ multiplicity p n) ^ d * n) := by
  have hpi : (nsmulAddMonoidHom (α := Fin d → ℤ_[p]) n).range.index =
      (p ^ multiplicity p n) ^ d := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr
      (QuotientAddGroup.addEquivPiModRangeNSMulAddMonoidHom (fun _ : Fin d ↦ ℤ_[p]) n).toEquiv,
      Nat.card_fun, ← AddSubgroup.index_eq_card, PadicInt.index_range_nsmul hn, Nat.card_fin]
  have hc : Nat.card (powerClassQuotient (A ⧸ torsion A) n) =
      (p ^ multiplicity p n) ^ d * n := by
    rw [powerClassQuotient, ← Subgroup.index_eq_card, powerSubgroup_eq_range_powMonoidHom]
    refine (e.index_range_powMonoidHom n).trans ?_
    simp [AddSubgroup.range_nsmulAddMonoidHom_prod, hpi]
  have : Finite (powerClassQuotient (A ⧸ torsion A) n) :=
    Nat.finite_of_card_ne_zero (by
      rw [hc]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero)) hn)
  rw [powerClassCardModTorsion_def, ENat.card_eq_coe_natCard, hc]

/-- At a prime the class count jumps from `ℓ` to `ℓ^(d+1)` precisely at `p` if `d > 0`. -/
theorem _root_.MulEquiv.powerClassCardModTorsion_prime_of_equiv_prod
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u}))
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    powerClassCardModTorsion A ℓ = if ℓ = p then (p : ℕ∞) ^ (d + 1) else ℓ := by
  rw [e.powerClassCardModTorsion_of_equiv_prod hℓ.ne_zero]
  split
  · next h =>
    subst ℓ
    simp [hp.out.prime.irreducible.multiplicity_self, pow_succ]
  · next h =>
    let : Fact ℓ.Prime := ⟨hℓ⟩
    simp [multiplicity_primes (Ne.symm h)]

/-- The test for detecting the prime includes the boundary case of rank one. -/
theorem _root_.MulEquiv.sq_le_powerClassCardModTorsion_iff_of_equiv_prod
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u}))
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (ℓ : ℕ∞) ^ 2 ≤ powerClassCardModTorsion A ℓ ↔ ℓ = p ∧ 0 < d := by
  rw [e.powerClassCardModTorsion_prime_of_equiv_prod hℓ]
  have hlt : (ℓ : ℕ∞) < (ℓ : ℕ∞) ^ 2 := by
    exact_mod_cast (by simpa using Nat.pow_lt_pow_right hℓ.one_lt (by decide : 1 < 2) :
      ℓ < ℓ ^ 2)
  split
  · next h =>
    subst ℓ
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [not_le.mpr hlt]
    · exact iff_of_true (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)) ⟨rfl, hd⟩
  · next h => simp [h, not_le.mpr hlt]

/-- A nonzero `ℤ_p` rank alongside `ℤ̂` determines the residue prime. -/
theorem _root_.MulEquiv.residuePrime_of_quotientTorsion
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u}))
    (hd : 0 < d) : residuePrime A = p := by
  refine (residuePrime_eq_iff A hp.out.ne_zero).mpr fun ℓ ↦ ?_
  exact ⟨fun ⟨hℓ, h⟩ ↦ ((e.sq_le_powerClassCardModTorsion_iff_of_equiv_prod hℓ).mp h).1,
    fun h ↦ h.symm ▸ ⟨hp.out,
      (e.sq_le_powerClassCardModTorsion_iff_of_equiv_prod hp.out).mpr ⟨rfl, hd⟩⟩⟩

/-- The recovered degree is the rank of the `ℤ_p` factor, including rank zero. -/
theorem _root_.MulEquiv.localDegree_of_quotientTorsion
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u})) :
    localDegree A = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz : residuePrime A = 0 := by
      rw [residuePrime_eq_zero_iff]
      rintro ⟨ℓ, ⟨hℓ, h⟩, -⟩
      exact (Nat.lt_irrefl 0) ((e.sq_le_powerClassCardModTorsion_iff_of_equiv_prod hℓ).mp h).2
    simp [localDegree_def, hz]
  rw [localDegree_def, e.residuePrime_of_quotientTorsion hd,
    e.powerClassCardModTorsion_prime_of_equiv_prod hp.out, ite_eq_left rfl]
  rw [← Nat.cast_pow, ENat.toNat_natCast, Nat.log_pow hp.out.one_lt, Nat.add_sub_cancel]

/-- The torsion count `(p^f - 1) p^a` gives residue degree `f` at the recovered prime. -/
theorem residueDegree_of_card_torsion (h : residuePrime A = p) (hf : 0 < f)
    (ht : Nat.card (torsion A) = (p ^ f - 1) * p ^ a) : residueDegree A = f := by
  have hm := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero hf.ne')
  have hi := (AddCommGroup.primaryComponent (Additive (torsion A)) p).index_mul_card
  have ht' := (Nat.card_congr Additive.toMul).trans ht
  rw [AddCommGroup.natCard_primaryComponent_of_natCard_eq_mul_pow _ hp.out hm ht', ht'] at hi
  rw [residueDegree_def, h, Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos a) hi,
    Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), Nat.log_pow hp.out.one_lt]

/-- If the torsion has order `m * p ^ a` with `p ∤ m`, its primary torsion logarithm is `a`
at the recovered prime `p`. -/
theorem logPrimaryTorsion_of_card_torsion {m : ℕ} (h : residuePrime A = p) (hm : ¬ p ∣ m)
    (ht : Nat.card (torsion A) = m * p ^ a) : logPrimaryTorsion A = a := by
  have ht' := (Nat.card_congr Additive.toMul).trans ht
  rw [logPrimaryTorsion_def, h,
    AddCommGroup.natCard_primaryComponent_of_natCard_eq_mul_pow _ hp.out hm ht',
    Nat.log_pow hp.out.one_lt]

-- In particular, this gives (2, 1, 1, 1, 1) for T = ℤ/2 and (3, 2, 1, 1, 2)
-- for T = ℤ/2 × ℤ/3, with the indicated primes and ranks.
example (T : Type*) [AddCommGroup T] (hd : 0 < d) (hf : 0 < f)
    (ht : Nat.card T = (p ^ f - 1) * p ^ a) :
    let G := Multiplicative (((Fin d → ℤ_[p]) × Additive zHat.{u}) × T)
    (residuePrime G, localDegree G, residueDegree G, logPrimaryTorsion G, ramificationIndex G) =
      (p, d, f, a, (d : ℚ) / f) := by
  intro G
  have : Finite T := Nat.finite_of_card_ne_zero (by
    rw [ht]
    exact mul_ne_zero (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.out.one_lt hf.ne'))
      (pow_ne_zero _ hp.out.ne_zero))
  let e := MulEquiv.refl G
  let q := quotientTorsionMulEquiv (isAddTorsion_of_finite (G := T)) e
  have hpG := q.residuePrime_of_quotientTorsion hd
  have htG := (natCard_torsion_of_mulEquiv isAddTorsion_of_finite e).trans ht
  have hm := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero hf.ne')
  rw [ramificationIndex_def, hpG, q.localDegree_of_quotientTorsion,
    residueDegree_of_card_torsion hpG hf htG, logPrimaryTorsion_of_card_torsion hpG hm htG]

end Computation

end TauCeti.LocalAnabelian
