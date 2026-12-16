/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.GroupTheory.Torsion.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Primary.Coprime
import TauCeti.Algebra.Group.Prod
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Multiples

/-!
# Numerical invariants of local Galois abelianizations

The abelianization of the absolute Galois group of a finite extension of `ℚ_p` has a finite
torsion group and a torsion-free quotient of the form `ℤ_p^d × ℤ̂`. The number of power classes
in this quotient singles out `p` and determines the degree `d`. The prime-to-`p` and `p`-primary
parts of the torsion give the residue degree and the number of `p`-power roots of unity.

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

/-- The number of `n`-th power classes after removing the torsion of `A`. -/
def powerClassCard (n : ℕ) : ℕ∞ :=
  ENat.card (powerClassQuotient (A ⧸ torsion A) n)

theorem powerClassCard_def (n : ℕ) :
    powerClassCard A n = ENat.card (powerClassQuotient (A ⧸ torsion A) n) :=
  (rfl)

open Classical in
/-- The unique prime `ℓ` at which the torsion-free quotient has at least `ℓ²` power classes,
or zero if there is no such unique prime. -/
def residuePrime : ℕ :=
  if h : ∃! ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCard A ℓ then h.exists.choose else 0

/-- The degree counts the extra dimensions beyond the single procyclic factor. -/
def localDegree : ℕ :=
  Nat.log (residuePrime A) (powerClassCard A (residuePrime A)).toNat - 1

theorem localDegree_def :
    localDegree A = Nat.log (residuePrime A) (powerClassCard A (residuePrime A)).toNat - 1 :=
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
  have ht : IsAddTorsion (Additive (torsion A)) := fun x ↦
    (isOfFinAddOrder_ofMul_iff (x := x.toMul)).mpr
      (Submonoid.isOfFinOrder_coe.mp (CommGroup.isOfFinOrder_coe_torsion x.toMul))
  rw [residueDegree_def, AddSubgroup.index_eq_card,
    ← Nat.card_eq_of_bijective _ (ht.bijective_mk_primaryComponent (residuePrime A))]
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
    residuePrime A = 0 ↔ ¬ ∃! ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCard A ℓ := by
  unfold residuePrime
  split
  · next h => exact iff_of_false h.exists.choose_spec.1.ne_zero (not_not.mpr h)
  · next h => exact iff_of_true rfl h

/-- A nonzero answer is characterized by the power-class test at every prime. -/
theorem residuePrime_eq_iff {p : ℕ} (hp : p ≠ 0) :
    residuePrime A = p ↔
      ∀ ℓ : ℕ, (ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCard A ℓ) ↔ ℓ = p := by
  constructor
  · intro h
    have hu := not_not.mp (mt (residuePrime_eq_zero_iff A).mpr (h.symm ▸ hp))
    rw [residuePrime, dite_eq_left hu] at h
    intro ℓ
    rw [← h]
    exact ⟨fun hℓ ↦ hu.unique hℓ hu.exists.choose_spec, fun he ↦ he.symm ▸ hu.exists.choose_spec⟩
  · intro h
    have hu : ∃! ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℕ∞) ^ 2 ≤ powerClassCard A ℓ :=
      ⟨p, (h p).mpr rfl, fun ℓ ↦ (h ℓ).mp⟩
    rw [residuePrime, dite_eq_left hu]
    exact (h _).mp hu.exists.choose_spec

section Congruence

variable {A} {B : Type*} [CommGroup B] (e : A ≃* B)

include e

/-- An isomorphism preserves the count of power classes modulo torsion. -/
theorem _root_.MulEquiv.powerClassCard_congr (n : ℕ) : powerClassCard A n = powerClassCard B n := by
  simp only [powerClassCard_def, powerClassQuotient, powerSubgroup_eq_range_powMonoidHom]
  exact ENat.card_congr (QuotientGroup.congrRangePowMonoidHom
    (QuotientGroup.congr _ _ e e.map_torsion) n).toEquiv

/-- The recovered prime is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.residuePrime_congr : residuePrime A = residuePrime B := by
  by_cases h : residuePrime B = 0
  · rw [h, residuePrime_eq_zero_iff]
    simpa only [e.powerClassCard_congr] using (residuePrime_eq_zero_iff B).mp h
  · rw [residuePrime_eq_iff A h]
    simpa only [e.powerClassCard_congr] using (residuePrime_eq_iff B h).mp rfl

/-- The recovered degree is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.localDegree_congr : localDegree A = localDegree B := by
  rw [localDegree_def, localDegree_def, e.residuePrime_congr, e.powerClassCard_congr]

/-- The recovered residue degree is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.residueDegree_congr : residueDegree A = residueDegree B := by
  let t := ((e.subgroupMap (torsion A)).trans (MulEquiv.subgroupCongr e.map_torsion)).toAdditive
  rw [residueDegree_def, residueDegree_def, e.residuePrime_congr,
    ← t.map_primaryComponent, AddSubgroup.index_map_equiv]

/-- Isomorphic groups have the same logarithmic primary torsion count. -/
theorem _root_.MulEquiv.logPrimaryTorsion_congr : logPrimaryTorsion A = logPrimaryTorsion B := by
  let t := ((e.subgroupMap (torsion A)).trans (MulEquiv.subgroupCongr e.map_torsion)).toAdditive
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
theorem _root_.MulEquiv.powerClassCard_of_quotientTorsion
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u}))
    {n : ℕ} (hn : n ≠ 0) :
    powerClassCard A n = ↑((p ^ multiplicity p n) ^ d * n) := by
  have hpi : (nsmulAddMonoidHom (α := Fin d → ℤ_[p]) n).range.index =
      (p ^ multiplicity p n) ^ d := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr
      (QuotientAddGroup.addEquivPiModRangeNSMulAddMonoidHom (fun _ : Fin d ↦ ℤ_[p]) n).toEquiv,
      Nat.card_fun, ← AddSubgroup.index_eq_card, PadicInt.index_range_nsmul hn, Nat.card_fin]
  have hpow : (powMonoidHom (α := Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u})) n) =
      AddMonoidHom.toMultiplicative (nsmulAddMonoidHom n) := by
    refine MonoidHom.ext fun x ↦ ?_
    apply Multiplicative.toAdd.injective
    simp
  have hc : Nat.card (powerClassQuotient (A ⧸ torsion A) n) =
      (p ^ multiplicity p n) ^ d * n := by
    rw [powerClassQuotient, ← Subgroup.index_eq_card, powerSubgroup_eq_range_powMonoidHom,
      e.index_range_powMonoidHom, hpow, MonoidHom.coe_toMultiplicative_range,
      AddSubgroup.index_toSubgroup, AddSubgroup.range_nsmulAddMonoidHom_prod,
      AddSubgroup.index_prod, hpi, zHat.index_range_nsmul n]
  have : Finite (powerClassQuotient (A ⧸ torsion A) n) :=
    Nat.finite_of_card_ne_zero (by
      rw [hc]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero)) hn)
  rw [powerClassCard_def, ENat.card_eq_coe_natCard, hc]

/-- At a prime the class count jumps from `ℓ` to `ℓ^(d+1)` precisely at `p` if `d > 0`. -/
theorem _root_.MulEquiv.powerClassCard_prime_of_quotientTorsion
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u}))
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    powerClassCard A ℓ = if ℓ = p then (p : ℕ∞) ^ (d + 1) else ℓ := by
  rw [e.powerClassCard_of_quotientTorsion hℓ.ne_zero]
  split
  · next h =>
    subst ℓ
    simp [hp.out.prime.irreducible.multiplicity_self, pow_succ]
  · next h =>
    have hnd : ¬ p ∣ ℓ := mt (Nat.prime_dvd_prime_iff_eq hp.out hℓ).mp (Ne.symm h)
    simp [multiplicity_eq_zero_of_not_dvd hnd]

/-- The test for detecting the prime includes the boundary case of rank one. -/
theorem _root_.MulEquiv.sq_le_powerClassCard_iff_of_quotientTorsion
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u}))
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (ℓ : ℕ∞) ^ 2 ≤ powerClassCard A ℓ ↔ ℓ = p ∧ 0 < d := by
  rw [e.powerClassCard_prime_of_quotientTorsion hℓ]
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
  exact ⟨fun ⟨hℓ, h⟩ ↦ ((e.sq_le_powerClassCard_iff_of_quotientTorsion hℓ).mp h).1,
    fun h ↦ h.symm ▸ ⟨hp.out, (e.sq_le_powerClassCard_iff_of_quotientTorsion hp.out).mpr ⟨rfl, hd⟩⟩⟩

/-- The recovered degree is the rank of the `ℤ_p` factor, including rank zero. -/
theorem _root_.MulEquiv.localDegree_of_quotientTorsion
    (e : A ⧸ torsion A ≃* Multiplicative ((Fin d → ℤ_[p]) × Additive zHat.{u})) :
    localDegree A = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz : residuePrime A = 0 := by
      rw [residuePrime_eq_zero_iff]
      rintro ⟨ℓ, ⟨hℓ, h⟩, -⟩
      exact (Nat.lt_irrefl 0) ((e.sq_le_powerClassCard_iff_of_quotientTorsion hℓ).mp h).2
    simp [localDegree_def, hz]
  rw [localDegree_def, e.residuePrime_of_quotientTorsion hd,
    e.powerClassCard_prime_of_quotientTorsion hp.out, ite_eq_left rfl]
  rw [← Nat.cast_pow, ENat.toNat_natCast, Nat.log_pow hp.out.one_lt, Nat.add_sub_cancel]

/-- For finite torsion of order `(p^f - 1) p^a`, the primary component has order `p^a`. -/
private theorem card_primaryComponent_torsion (hf : 0 < f)
    (ht : Nat.card (torsion A) = (p ^ f - 1) * p ^ a) :
    Nat.card (AddCommGroup.primaryComponent (Additive (torsion A)) p) = p ^ a := by
  have hnd := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero hf.ne')
  have : Finite (torsion A) := Nat.finite_of_card_ne_zero (by
    rw [ht]
    exact mul_ne_zero (fun h ↦ hnd (h ▸ dvd_zero p)) (pow_ne_zero _ hp.out.ne_zero))
  rw [AddCommGroup.natCard_primaryComponent _ hp.out, Nat.card_congr Additive.toMul, ht,
    mul_comm, hp.out.factorization_pow_mul_of_not_dvd a hnd]

/-- The torsion count `(p^f - 1) p^a` gives residue degree `f` at the recovered prime. -/
theorem residueDegree_of_card_torsion (h : residuePrime A = p) (hf : 0 < f)
    (ht : Nat.card (torsion A) = (p ^ f - 1) * p ^ a) : residueDegree A = f := by
  have hi := (AddCommGroup.primaryComponent (Additive (torsion A)) p).index_mul_card
  rw [card_primaryComponent_torsion hf ht, Nat.card_congr Additive.toMul, ht] at hi
  rw [residueDegree_def, h, Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos a) hi,
    Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), Nat.log_pow hp.out.one_lt]

/-- The torsion count `(p^f - 1) p^a` gives primary torsion logarithm `a`. -/
theorem logPrimaryTorsion_of_card_torsion (h : residuePrime A = p) (hf : 0 < f)
    (ht : Nat.card (torsion A) = (p ^ f - 1) * p ^ a) : logPrimaryTorsion A = a := by
  rw [logPrimaryTorsion_def, h, card_primaryComponent_torsion hf ht, Nat.log_pow hp.out.one_lt]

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
  rw [ramificationIndex_def, hpG, q.localDegree_of_quotientTorsion,
    residueDegree_of_card_torsion hpG hf htG, logPrimaryTorsion_of_card_torsion hpG hf htG]

end Computation

end TauCeti.LocalAnabelian
