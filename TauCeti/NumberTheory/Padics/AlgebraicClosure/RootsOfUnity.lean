/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.Topology.Algebra.Valued.RootsOfUnity
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import TauCeti.FieldTheory.Minpoly.MultisetProd
import TauCeti.Algebra.Group.End
import TauCeti.Algebra.Group.Pow
import TauCeti.Data.Nat.GCD
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.RingTheory.RootsOfUnity.LocalRing
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Roots of unity in the algebraic closure of `ℚ_p`

Let `O = 𝒪[PadicAlgCl p]` be the valuation ring of the algebraic closure `PadicAlgCl p` of `ℚ_p`
and `κ = 𝓀[PadicAlgCl p]` its residue field. For `m` prime to `p`, reduction modulo the maximal
ideal identifies the `m`-th roots of unity of `PadicAlgCl p` with those of `κ`:

`μ_m(PadicAlgCl p) ≃* μ_m(κ)`.

This is the general `Valued.rootsOfUnityResidueEquiv`: `O` is henselian
(`PadicAlgCl.instHenselianLocalRingInteger`), and `m` is a unit of `O` because `κ` has
characteristic `p` (`IsLocalRing.isUnit_natCast_iff_not_dvd`).

Specializing the general local-field unramified-extension results in
`TauCeti.NumberTheory.LocalField.Unramified.Existence` to `K = ℚ_[p]` (where
`Nat.card 𝓀[ℚ_[p]] = p`):

* For `k ≠ 0`, every `ℚ_p`-automorphism `σ` of `PadicAlgCl p` admits a single exponent `j < k`
  such that `σ ζ = ζ ^ p ^ j` for all `(p ^ k - 1)`-th roots of unity `ζ`
  (`exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one`).
* For any `m` not divisible by `p`, every `ℚ_p`-automorphism `σ` of `PadicAlgCl p` admits a
  single exponent `j : ℕ` such that `σ ζ = ζ ^ p ^ j` for all `m`-th roots of unity `ζ`
  (`exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`).
* For any `k : ℕ` and any `ζ : PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1`, the degree of `ζ` over
  `ℚ_p` divides `k` (`natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`), and `ζ` is integral
  over `ℤ_[p]` (for `k ≠ 0`) with `(minpoly ℤ_[p] ζ).natDegree ∣ k`.
* For `f ≠ 0`, every `x : PadicAlgCl p` with `‖x‖ = 1` lies within distance `< 1` of a
  `((p ^ f) ^ m - 1)`-th root of unity `ζ` with `‖ζ‖ = 1`
  (`exists_rootOfUnity_norm_sub_lt_one`).

For the `p ^ m`-th roots of unity, `zmodPowToUnits` identifies `ℤ/p^m(1)` with the group of
`p ^ m`-th roots of unity in `PadicAlgCl p`, Galois equivariantly for the cyclotomic character
(`map_zmodPowToUnits`).

## Main definitions and results

* `TauCeti.PadicAlgCl.rootsOfUnityResidueEquiv`: reduction `μ_m(PadicAlgCl p) ≃* μ_m(κ)` for `m`
  prime to `p`.
* `TauCeti.PadicAlgCl.exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one`: for `k ≠ 0`, every
  `σ ∈ Gal(PadicAlgCl p / ℚ_[p])` acts on all `(p ^ k - 1)`-th roots of unity as `ζ ↦ ζ ^ p ^ j`
  for a single `j < k`.
* `TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`: for `¬ p ∣ m`, every
  `σ ∈ Gal(PadicAlgCl p / ℚ_[p])` acts on all `m`-th roots of unity as `ζ ↦ ζ ^ p ^ j` for a
  single `j : ℕ`.
* `TauCeti.PadicAlgCl.natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`: if
  `ζ ^ (p ^ k - 1) = 1`, then `(minpoly ℚ_[p] ζ).natDegree ∣ k`.
* `TauCeti.PadicAlgCl.isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one` and
  `TauCeti.PadicAlgCl.natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one`: if
  `ζ ^ (p ^ k - 1) = 1`, then `ζ` is integral over `ℤ_[p]` (for `k ≠ 0`) and
  `(minpoly ℤ_[p] ζ).natDegree ∣ k`.
* `PadicAlgCl.exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one`:
  any finite set `S` of elements of `PadicAlgCl p` each satisfying `y ^ (p ^ a - 1) = 1` for some
  `1 ≤ a ≤ r` is annihilated by a monic polynomial over `ℤ_[p]` of degree at most `S.card * r`.
* `TauCeti.PadicAlgCl.exists_rootOfUnity_norm_sub_lt_one`: for `f ≠ 0`, every `x` with `‖x‖ = 1`
  lies within distance `< 1` of a `((p ^ f) ^ m - 1)`-th root of unity `ζ` with `‖ζ‖ = 1`.
* `TauCeti.PadicAlgCl.eq_of_pow_eq_one_of_norm_sub_lt_one`: two `n`-th roots of unity in
  `PadicAlgCl p` with `p ∤ n` within norm `< 1` agree.
* `AlgEquiv.pow_apply_eq_self_of_pow_prime_pow_sub_one_eq_one`: for every
  `σ ∈ Gal(PadicAlgCl p / ℚ_[p])`, `σ ^ f` fixes the `(p ^ f - 1)`-th roots of unity.
* `TauCeti.PadicAlgCl.primePowPrimitiveRoot`: a chosen primitive `p ^ m`-th root of unity `ζ`.
* `TauCeti.PadicAlgCl.zmodPowToUnits`: the injective map `ℤ/p^m → (PadicAlgCl p)ˣ`, `k ↦ ζ ^ k`,
  which is Galois equivariant for the cyclotomic character (`map_zmodPowToUnits`).

## Provenance

The Frobenius-action and degree-divisibility statements are adapted from `New.exists_apply_eq_pow`
in `grh/src/Lib/ClassField/Places/TameInertia.lean` and
`New.Selmer.natDegree_minpoly_le_of_pow_eq_one` in
`grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), proved here via the general local-field unramified-extension API
and `minpoly.isIntegrallyClosed_eq_field_fractions'`.
-/

public section

noncomputable section

open IsLocalRing Valued

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- **Roots of unity of prime-to-`p` order reduce isomorphically**: for `m` prime to `p`,
reduction modulo the maximal ideal of `𝒪[PadicAlgCl p]` is an isomorphism from the `m`-th roots of
unity of `PadicAlgCl p` onto those of its residue field. It unfolds to
`Valued.rootsOfUnityResidueEquiv`, whose evaluation lemmas apply to it. -/
abbrev rootsOfUnityResidueEquiv (hm : ¬ p ∣ m) :
    rootsOfUnity m (PadicAlgCl p) ≃* rootsOfUnity m 𝓀[PadicAlgCl p] :=
  Valued.rootsOfUnityResidueEquiv
    (isUnit_natCast_iff_not_dvd.mpr (by rwa [ringChar.eq 𝓀[PadicAlgCl p] p]))

private theorem pow_prime_pow_eq_self {k : ℕ} {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) :
    ζ ^ Nat.card (ResidueField (ValuativeRel.valuation ℚ_[p]).integer) ^ k = ζ := by
  rw [Padic.natCard_residueField]
  exact pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero k (Fact.out : p.Prime).ne_zero) hζ

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` acts on all `(p ^ k - 1)`-th roots of unity
(`k ≠ 0`) as `ζ ↦ ζ ^ p ^ j` for a single `j < k`. -/
theorem exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one {k : ℕ} (hk : k ≠ 0)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j < k, ∀ ζ : PadicAlgCl p, ζ ^ (p ^ k - 1) = 1 → σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hj, hact⟩ :=
    exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self (K := ℚ_[p]) hk σ
  exact ⟨j, hj, fun ζ hζ ↦ by
    simpa only [Padic.natCard_residueField] using hact ζ (pow_prime_pow_eq_self hζ)⟩

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` acts on all `m`-th roots of unity (`¬ p ∣ m`) as
`ζ ↦ ζ ^ p ^ j` for a single `j : ℕ`. -/
theorem exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one (hm : ¬ p ∣ m)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j : ℕ, ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hact⟩ := exists_forall_apply_eq_pow_natCard_pow_of_pow_eq_one (K := ℚ_[p])
    (by rw [Padic.natCard_residueField]; exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm) σ
  exact ⟨j, fun ζ hζ ↦ by simpa only [Padic.natCard_residueField] using hact ζ hζ⟩

/-- An element `ζ` of `PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` has minimal polynomial over `ℚ_p`
of degree dividing `k`. -/
theorem natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one {k : ℕ} {ζ : PadicAlgCl p}
    (hζ : ζ ^ (p ^ k - 1) = 1) : (minpoly ℚ_[p] ζ).natDegree ∣ k :=
  natDegree_minpoly_dvd_of_pow_natCard_pow_eq_self (K := ℚ_[p]) (pow_prime_pow_eq_self hζ)

section IntegralMinpoly

open scoped Polynomial

/-- An element `ζ : PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` (`k ≠ 0`) is integral over `ℤ_[p]`. -/
theorem isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one {k : ℕ} (hk : k ≠ 0)
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) : IsIntegral ℤ_[p] ζ :=
  IsIntegral.of_pow (Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hk))
    (hζ ▸ isIntegral_one)

/-- An element `ζ : PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` has minimal polynomial over `ℤ_[p]` of
degree dividing `k`. -/
theorem natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one {k : ℕ}
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) :
    (minpoly ℤ_[p] ζ).natDegree ∣ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hint := isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one hk hζ
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hint
  have hdeg : (minpoly ℤ_[p] ζ).natDegree = (minpoly ℚ_[p] ζ).natDegree := by
    rw [hmap, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])]
  rw [hdeg]
  exact natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one hζ

/-- **Integral annihilating polynomial of bounded degree for roots of unity.** Any finite set `S`
of elements of `PadicAlgCl p`, each satisfying `y ^ (p ^ a - 1) = 1` for some `1 ≤ a ≤ r`, is
annihilated by a monic polynomial `q ∈ ℤ_[p][X]` of degree at most `S.card * r`. -/
theorem exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one {r : ℕ}
    (S : Finset (PadicAlgCl p))
    (hS : ∀ y ∈ S, ∃ a ∈ Finset.Icc 1 r, y ^ (p ^ a - 1) = 1) :
    ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ S.card * r ∧
      ∀ y ∈ S, Polynomial.aeval y q = 0 := by
  refine minpoly.exists_monic_natDegree_le_mul_aeval_eq_zero (M := S.val) le_rfl
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;> obtain ⟨a, ha, hy_pow⟩ := hS y hy <;>
    have ha_mem := Finset.mem_Icc.mp ha
  · exact isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one (by omega) hy_pow
  · exact (Nat.le_of_dvd (by omega)
      (natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one hy_pow)).trans ha_mem.2

end IntegralMinpoly

section Teichmuller

/-- **Teichmüller approximation in `PadicAlgCl p`.** Every unit `x : PadicAlgCl p` (`‖x‖ = 1`) is
strictly within distance `1` of a `((p ^ f) ^ m - 1)`-th root of unity `ζ` (`m ≠ 0`, `‖ζ‖ = 1`). -/
theorem exists_rootOfUnity_norm_sub_lt_one {f : ℕ} (hf : f ≠ 0) {x : PadicAlgCl p} (hx : ‖x‖ = 1) :
    ∃ (m : ℕ) (ζ : PadicAlgCl p),
      m ≠ 0 ∧ ζ ^ ((p ^ f) ^ m - 1) = 1 ∧ ‖ζ‖ = 1 ∧ ‖x - ζ‖ < 1 := by
  let x₀ : Valued.integer (PadicAlgCl p) := ⟨x, Valued.integer.mem_iff.mpr hx.le⟩
  set y : 𝓀[PadicAlgCl p] := residue _ x₀
  have hy : y ≠ 0 := fun hy0 ↦
    hx.not_lt (Valued.integer.residue_eq_zero_iff_norm_lt_one.mp hy0)
  obtain ⟨m, hm, hym⟩ := TauCeti.exists_mem_frobeniusFixedSubfield 𝓀[PadicAlgCl p] p y
  have hym_eq : y ^ p ^ m = y := mem_frobeniusFixedSubfield.mp hym
  have hne0 : (p ^ f) ^ m - 1 ≠ 0 := by
    rw [← pow_mul]
    exact Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (mul_ne_zero hf hm) (Fact.out : p.Prime).one_lt)
  have hy_root : y ^ ((p ^ f) ^ m - 1) = 1 := mul_right_cancel₀ hy <| by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (pow_pos (Fact.out : p.Prime).pos _)),
      one_mul, ← pow_mul, mul_comm, pow_mul]
    exact pow_pow_eq_self hym_eq f
  have hdiv : ¬p ∣ ((p ^ f) ^ m - 1) := by
    rw [← pow_mul]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (Nat.coprime_pow_sub_one (Fact.out : p.Prime).ne_zero (mul_ne_zero hf hm))
  let ζu : rootsOfUnity ((p ^ f) ^ m - 1) 𝓀[PadicAlgCl p] :=
    ⟨Units.mk0 y hy, by ext; simpa using hy_root⟩
  let ζ : PadicAlgCl p :=
    (((rootsOfUnityResidueEquiv hdiv).symm ζu : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  have hζ_one : ζ ^ ((p ^ f) ^ m - 1) = 1 := by
    have hmem := ((rootsOfUnityResidueEquiv hdiv).symm ζu).property
    rw [mem_rootsOfUnity] at hmem
    simpa only [ζ, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : (PadicAlgCl p)ˣ ↦ (u : PadicAlgCl p)) hmem
  have hζ_norm : ‖ζ‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hne0, hζ_one⟩).norm_eq_one
  let ζ₀ : Valued.integer (PadicAlgCl p) := ⟨ζ, Valued.integer.mem_iff.mpr hζ_norm.le⟩
  have hres_eq : residue _ ζ₀ = y := by
    have : NeZero ((p ^ f) ^ m - 1) := ⟨hne0⟩
    have hval := congrArg (fun u : rootsOfUnity ((p ^ f) ^ m - 1) 𝓀[PadicAlgCl p] ↦
        ((u : (𝓀[PadicAlgCl p])ˣ) : 𝓀[PadicAlgCl p]))
      ((rootsOfUnityResidueEquiv hdiv).apply_symm_apply ζu)
    exact (Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq
      (IsLocalRing.isUnit_natCast_iff_not_dvd.mpr
        (by rwa [ringChar.eq 𝓀[PadicAlgCl p] p]))
      ((rootsOfUnityResidueEquiv hdiv).symm ζu) (x := ζ₀) rfl).symm.trans hval
  exact ⟨m, ζ, hm, hζ_one, hζ_norm,
    Valued.integer.residue_eq_zero_iff_norm_lt_one (x := x₀ - ζ₀) |>.mp
      (by rw [map_sub, hres_eq, sub_self])⟩

/-- Two `n`-th roots of unity in `PadicAlgCl p` with `p ∤ n` that are within norm `< 1` agree. -/
theorem eq_of_pow_eq_one_of_norm_sub_lt_one {n : ℕ} (hndvd : ¬ p ∣ n) {a b : PadicAlgCl p}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (hsub : ‖a - b‖ < 1) : a = b := by
  have hn0 : n ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
  have hnorm {z : PadicAlgCl p} (hz : z ^ n = 1) : ‖z‖ ≤ 1 :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hn0).mp (by rw [← norm_pow, hz, norm_one])).le
  let za : Valued.integer (PadicAlgCl p) := ⟨a, Valued.integer.mem_iff_norm_le_one.mpr (hnorm ha)⟩
  let zb : Valued.integer (PadicAlgCl p) := ⟨b, Valued.integer.mem_iff_norm_le_one.mpr (hnorm hb)⟩
  have hnu : IsUnit (n : Valued.integer (PadicAlgCl p)) :=
    IsLocalRing.isUnit_natCast_iff_not_dvd.mpr (by rwa [ringChar.eq _ p])
  have hres : IsLocalRing.residue _ za = IsLocalRing.residue _ zb :=
    Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.mpr hsub
  exact congrArg Subtype.val
    (TauCeti.eq_of_residue_eq_of_pow_eq_one hnu (Subtype.ext ha) (Subtype.ext hb) hres)

end Teichmuller

end TauCeti.PadicAlgCl

namespace AlgEquiv

variable {p : ℕ} [hp : Fact p.Prime]

/-- For every `σ ∈ Gal(PadicAlgCl p / ℚ_[p])`, `σ ^ f` fixes the `(p ^ f - 1)`-th roots of
unity. -/
theorem pow_apply_eq_self_of_pow_prime_pow_sub_one_eq_one {f : ℕ}
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ f - 1) = 1) :
    (σ ^ f) ζ = ζ := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [pow_zero, AlgEquiv.one_apply]
  -- `σ` raises the roots to a power `p ^ i`, and `ζ ^ p ^ f = ζ`.
  obtain ⟨i, -, hi⟩ :=
    TauCeti.PadicAlgCl.exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one hf σ
  have hζp : ζ ^ p ^ f = ζ :=
    TauCeti.pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero f hp.out.ne_zero) hζ
  have h := TauCeti.iterate_map_pow_eq_pow_pow_mul σ (hi ζ hζ) f 1
  rw [pow_one, mul_one, pow_right_comm, TauCeti.pow_pow_eq_self hζp] at h
  rw [AlgEquiv.coe_pow, h]

end AlgEquiv

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- A primitive `p ^ m`-th root of unity in `PadicAlgCl p`, chosen once and for all. -/
def primePowPrimitiveRoot (m : ℕ) : (PadicAlgCl p)ˣ :=
  have : NeZero ((p ^ m : ℕ) : PadicAlgCl p) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)⟩
  (IsUnit.of_pow_eq_one (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p)
    (p ^ m)).choose_spec.pow_eq_one (pow_ne_zero m (Fact.out : p.Prime).ne_zero)).unit

/-- `primePowPrimitiveRoot p m` is a primitive `p ^ m`-th root of unity. -/
theorem isPrimitiveRoot_primePowPrimitiveRoot (m : ℕ) :
    IsPrimitiveRoot (primePowPrimitiveRoot p m : PadicAlgCl p) (p ^ m) := by
  have : NeZero ((p ^ m : ℕ) : PadicAlgCl p) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)⟩
  rw [primePowPrimitiveRoot, IsUnit.unit_spec]
  exact (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ m)).choose_spec

/-- `primePowPrimitiveRoot p m` has order dividing `p ^ m`. -/
theorem primePowPrimitiveRoot_pow (m : ℕ) : primePowPrimitiveRoot p m ^ (p ^ m) = 1 :=
  Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (isPrimitiveRoot_primePowPrimitiveRoot m).pow_eq_one

variable (p) in
/-- The embedding `ℤ / p ^ m → (PadicAlgCl p)ˣ`, `k ↦ ζ ^ k`, for `ζ = primePowPrimitiveRoot p m`:
`ℤ/p^m(1)` as the group of `p ^ m`-th roots of unity. -/
def zmodPowToUnits (m : ℕ) : ZMod (p ^ m) →+ Additive (PadicAlgCl p)ˣ :=
  ZMod.liftOfNsmulEqZero (Additive.ofMul (primePowPrimitiveRoot p m)) <| by
    rw [← ofMul_pow, primePowPrimitiveRoot_pow, ofMul_one]

/-- `zmodPowToUnits` sends the class of `k : ℤ` to `ζ ^ k`. -/
@[simp]
theorem zmodPowToUnits_intCast (m : ℕ) (k : ℤ) :
    (zmodPowToUnits p m k).toMul = primePowPrimitiveRoot p m ^ k := by
  rw [zmodPowToUnits, ZMod.liftOfNsmulEqZero_intCast, toMul_zsmul, toMul_ofMul]

/-- `zmodPowToUnits` sends the class of `k : ℕ` to `ζ ^ k`. -/
@[simp]
theorem zmodPowToUnits_natCast (m k : ℕ) :
    (zmodPowToUnits p m k).toMul = primePowPrimitiveRoot p m ^ k := by
  rw [← Int.cast_natCast, zmodPowToUnits_intCast, zpow_natCast]

/-- `zmodPowToUnits` is injective. -/
theorem zmodPowToUnits_injective (m : ℕ) : Function.Injective (zmodPowToUnits p m) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
  have h := congrArg Additive.toMul hx
  rw [zmodPowToUnits_natCast, toMul_zero] at h
  have h' := (isPrimitiveRoot_primePowPrimitiveRoot (p := p) m).pow_eq_one_iff_dvd k
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one] at h'
  exact (ZMod.natCast_eq_zero_iff k (p ^ m)).mpr (h'.mp rfl)

/-- `zmodPowToUnits` is Galois equivariant: `σ` acts on `ℤ/p^m(1)` through the cyclotomic
character. -/
theorem map_zmodPowToUnits (σ : PadicAlgCl p ≃+* PadicAlgCl p) (m : ℕ) (x : ZMod (p ^ m)) :
    Units.map σ (zmodPowToUnits p m x).toMul =
      (zmodPowToUnits p m
        (PadicInt.toZModPow m (cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]) * x)).toMul := by
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨c, hc⟩ := ZMod.natCast_zmod_surjective
    (PadicInt.toZModPow m (cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]))
  have hσ : σ (primePowPrimitiveRoot p m : PadicAlgCl p) =
      (primePowPrimitiveRoot p m : PadicAlgCl p) ^ c := by
    rw [cyclotomicCharacter.spec p σ _ (isPrimitiveRoot_primePowPrimitiveRoot m).pow_eq_one,
      ← hc, ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div c (p ^ m), pow_add, pow_mul,
      (isPrimitiveRoot_primePowPrimitiveRoot m).pow_eq_one, one_pow, mul_one]
  rw [← hc, ← Nat.cast_mul, zmodPowToUnits_natCast, zmodPowToUnits_natCast]
  ext
  rw [Units.coe_map, Units.val_pow_eq_pow_val, map_pow, MonoidHom.coe_ofClass, hσ,
    Units.val_pow_eq_pow_val, pow_mul]

end TauCeti.PadicAlgCl
