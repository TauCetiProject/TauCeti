/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# Congruence subgroups: the pair `Γ₁(N) ⊴ Γ₀(N)`, the index of `Γ₀(N)`, and the level

Foundational results about the pair `Γ₁(N) ≤ Γ₀(N)` beyond Mathlib's
`Mathlib.NumberTheory.ModularForms.CongruenceSubgroups`: `Γ₀(N)` normalizes `Γ₁(N)` (also
after mapping to `GL₂(S)`, over any commutative ring `S`), the ratio of two `Γ₀(N)`-elements
with equal lower-right entry lies in `Γ₁(N)`, the lower-right-entry map `Γ₀(N) →* (ZMod N)ˣ`
is surjective, and the
location of `-I`: it always lies in `Γ₀(N)`, with lower-right entry the unit `-1`, and it
lies in `Γ₁(N)` exactly when `N ∣ 2`; and every power of the translation matrix `T` lies in
`Γ₁(N)`, at every level.  The file then computes the index of `Γ₀` at
prime-power levels — the degree count of Shimura, Theorem 3.24 — which lives here because it
is congruence-subgroup arithmetic consumed by, but independent of, the Hecke-ring layer. Strong
approximation makes this index multiplicative in the level, which gives Dedekind's formula
`[SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1/p)` at every level.

A final section records how the *principal* congruence subgroups compose with the arithmetic
of the level: `Γ` is antitone in the level like the other two families, it sits inside those
two at the same level along the chain `Γ(N) ≤ Γ₁(N) ≤ Γ₀(N)`, and the join of two
of them is the principal congruence subgroup of the gcd, `Γ(gcd a b) = Γ(a) ⊔ Γ(b)`. That
identity is Shimura's Lemma 3.28; it is the Chinese remainder theorem for `SL₂`, and it is
what lets a Hecke operator at level `ab` be analysed one prime at a time. It passes to `Γ₁`
as a product decomposition: every matrix of `Γ₁(gcd a b)` is a product of one of `Γ₁(a)` and one
of `Γ₁(b)`, while `Γ₁(lcm a b) = Γ₁(a) ⊓ Γ₁(b)`. Together these match the cosets of
`Γ₁(lcm a b)` in `Γ₁(a)` with those of `Γ₁(b)` in `Γ₁(gcd a b)`, which is how forms of two
levels neither of which divides the other are compared.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GL2/Gamma1Pair.lean`, for the index section
`LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean`, for the level-antitonicity
lemmas `LeanModularForms/HeckeRIngs/GL2/LevelEmbed.lean`, and for the gcd decomposition
`LeanModularForms/HeckeRIngs/GLn/CongruenceHecke/Foundation.lean`, all Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), extracted from
`TauCeti/NumberTheory/ModularForms/DiamondOperators.lean` as congruence-subgroup
infrastructure independent of the diamond operators.

## Main results

* `CongruenceSubgroup.Gamma1_le_Gamma1_of_dvd`, `CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd`,
  `CongruenceSubgroup.Gamma_le_Gamma_of_dvd`: all three families are antitone in the level,
  `Γ(N) ≤ Γ(M)` whenever `M ∣ N`.
* `CongruenceSubgroup.quotientGammaEquiv`, `CongruenceSubgroup.quotientGammaEquiv_mk`,
  `CongruenceSubgroup.index_Gamma`: `(SL₂(ℤ) ⧸ Γ(N)) ≃* SL₂(ℤ/Nℤ)` and hence
  `[SL₂(ℤ) : Γ(N)] = |SL₂(ℤ/Nℤ)|`; in particular `CongruenceSubgroup.index_Gamma_two`:
  `[SL₂(ℤ) : Γ(2)] = 6` and `CongruenceSubgroup.index_Gamma_three`: `[SL₂(ℤ) : Γ(3)] = 24`.
* `CongruenceSubgroup.ker_map_intCast_zmod`, `CongruenceSubgroup.map_eq_one_of_mem_Gamma`,
  `CongruenceSubgroup.mem_Gamma_iff_dvd`: `Γ(N)` is the kernel of reduction modulo `N`, and its
  membership is equivalent to four entrywise integer divisibilities (valid at `N = 0` as well).
* `CongruenceSubgroup.mk'_comp_map_intCast_zmod_surjective`,
  `CongruenceSubgroup.ker_mk'_comp_map_intCast_zmod`: the reduction
  `SL₂(ℤ) → SL₂(ℤ/Nℤ) / ⟨-1⟩` is surjective, with kernel `Γ(N) ⊔ ⟨-1⟩`.
* `CongruenceSubgroup.instNormalGamma`: Mathlib's `CongruenceSubgroup.Gamma_normal` as an
  instance, so quotients by `Γ(N)` and by its intersections with subgroups are groups.
* `CongruenceSubgroup.sq_dvd_two_sub_trace_of_mem_Gamma`,
  `CongruenceSubgroup.sq_sub_two_le_abs_trace_of_mem_Gamma`: the trace of an element of `Γ(N)` is
  congruent to `2` modulo `N²`, so a trace other than `2` has absolute value at least `N² - 2`.
* `CongruenceSubgroup.mem_Gamma0_iff_dvd`: `Γ₀(N)` membership read as the integer divisibility
  `(N : ℤ) ∣ A 1 0` rather than as a `ZMod N` congruence, for a proof that wants to name the
  quotient. Valid at every level, `N = 0` included.
* `CongruenceSubgroup.exists_eq_mul_mul_of_mem_Gamma0`: a matrix in `Γ₀(L)` has lower-left
  entry `M²c`, with `N ∣ Mc`, whenever `NM ∣ L` and `M² ∣ L`.
* `CongruenceSubgroup.mem_Gamma1_iff`: `Γ₁(N)` is cut out inside `Γ₀(N)` by the
  single congruence `d ≡ 1`.
* `CongruenceSubgroup.mem_Gamma1_iff_dvd_lowerRow`: `Γ₁(N)` membership read as the two integer
  divisibilities `(N : ℤ) ∣ c` and `(N : ℤ) ∣ d - 1` on the lower row, the `Γ₁` counterpart of
  `mem_Gamma0_iff_dvd`.
* `CongruenceSubgroup.mul_inv_mem_Gamma1_iff_dvd_sub`: two matrices of `SL(2, ℤ)` lie in one
  right coset of `Γ₁(N)` exactly when their lower rows agree modulo `N`.
* `CongruenceSubgroup.mem_Gamma1_of_mul_eq`: a matrix of `SL(2, ℤ)` carrying an integral matrix
  that is `!![1, *; 0, *]` modulo `N` to another such matrix lies in `Γ₁(N)`.
* `CongruenceSubgroup.isUnit_intCast_apply_zero_zero_of_mem_Gamma0`,
  `CongruenceSubgroup.isUnit_intCast_apply_one_one_of_mem_Gamma0`,
  `CongruenceSubgroup.isCoprime_apply_one_one_of_mem_Gamma0`, and
  `CongruenceSubgroup.odd_apply_one_one_of_mem_Gamma0`: a `Γ₀(N)` matrix has unit diagonal
  entries modulo `N`, lower-right entry coprime to `N`, and odd lower-right entry when `N` is
  even.
* `CongruenceSubgroup.intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0`: modulo its
  level, a `Γ₀(N)` matrix has mutually inverse diagonal entries.
* `CongruenceSubgroup.intCast_add_natCast_mul_of_mem_Gamma0` and
  `CongruenceSubgroup.isUnit_intCast_add_natCast_mul_of_mem_Gamma0`:
  shearing the first column by a natural-number multiple of the lower-left entry changes nothing
  modulo the level, so the sheared entry is a unit too.
* `CongruenceSubgroup.Gamma0Map_apply`: the value of Mathlib's `Gamma0Map`, the lower-right entry
  reduced modulo `N`, as a named rewrite rule.
* `CongruenceSubgroup.mul_inv_mem_Gamma1_iff_Gamma0Map_eq`: two elements of `Γ₀(N)` have
  lower-right entries that agree modulo `N` exactly when their ratio lies in `Γ₁(N)`.
* `CongruenceSubgroup.mem_Gamma1_iff_toHomUnits_eq_one`: inside `Γ₀(N)`, `Γ₁(N)` is the kernel of
  the unit-valued lower-right entry.
* `CongruenceSubgroup.Gamma0_normalizes_Gamma1` and
  `CongruenceSubgroup.Gamma0_le_normalizer_Gamma1`: conjugation by `Γ₀(N)` preserves `Γ₁(N)`.
* `CongruenceSubgroup.Gamma1_map_le_Gamma0_map`: the inclusion `Γ₁(N) ≤ Γ₀(N)` after mapping to
  `GL₂(ℝ)`.
* `CongruenceSubgroup.Gamma1_map_le_Gamma1_map_of_dvd`: the antitonicity `Γ₁(N) ≤ Γ₁(M)` for
  `M ∣ N`, after mapping to `GL₂(ℝ)`.
* `CongruenceSubgroup.instIsFiniteRelIndexMapMapGL`: a finite-index subgroup of `SL(2, ℤ)` has
  finite index in every subgroup of `SL(2, ℤ)` after mapping to `GL₂(ℝ)`.
* `TauCeti.Gamma1_one_map_eq_SL`: at level one, the image of `Γ₁(1)` in `GL₂(ℝ)` is the full
  modular group `𝒮ℒ`.
* `TauCeti.conjJ_mem_Gamma0`, `TauCeti.conjJ_mem_Gamma1`: conjugation by `diag(-1, 1)`
  (`Matrix.SpecialLinearGroup.conjJ`) preserves `Γ₀(N)` and `Γ₁(N)`.
* `CongruenceSubgroup.mapGL_mem_normalizer_Gamma1_map` and
  `CongruenceSubgroup.Gamma1_map_inv_conjAct_eq`:
  `(Gamma1 N).map (mapGL S)` is invariant under conjugation by `Γ₀(N)` elements in `GL₂(S)`,
  over any commutative ring `S`, stated as normalizer membership and — over `ℝ` — as a
  pointwise conjugation. `CongruenceSubgroup.conjAct_mapGL_mul_smul_Gamma1` is the corresponding
  level-transfer rule after multiplying an arbitrary real matrix on the left.
* `CongruenceSubgroup.Gamma_map_inv_conjAct_eq`: `(Gamma N).map (mapGL ℝ)` is invariant under
  conjugation by every element of `SL(2, ℤ)`.
* `CongruenceSubgroup.Gamma0Map_toHomUnits_surjective`: every unit of `ZMod N` is the
  lower-right entry of a matrix in `Γ₀(N)` (via strong approximation for `SL₂`).
* `CongruenceSubgroup.exists_mem_Gamma_map_intCast_zmod_eq`: **strong approximation along a
  coprime level** — for coprime `d` and `d'`, `Γ(d')` still surjects onto `SL₂(ℤ/dℤ)`.
* `CongruenceSubgroup.exists_map_mul_diagonal_eq`: integral partners for conjugation by
  `diag(1, d)` modulo `M`, preserving `Γ(N)` for every divisor `N` of `M`.
* `CongruenceSubgroup.exists_mem_Gamma0_mul_diagonal_eq`: the partner of `γ ∈ Γ₀(N)` for
  conjugation by `diag(1, d)` modulo `N` lies in `Γ₀(N)` and has the same lower right entry.
* `CongruenceSubgroup.gamma0Twist`: an explicit `Γ₀(N)` element whose lower-right entry is any
  natural number coprime to `N`.
* `CongruenceSubgroup.gamma0TwistOfUnit` and
  `CongruenceSubgroup.Gamma0Map_toHomUnits_gamma0TwistOfUnit`: the Bézout twist taken at a
  representative of a unit `u` is a `Γ₀(N)` element whose nebentypus label is exactly `u` — the
  constructive counterpart of `Gamma0Map_toHomUnits_surjective`, which gives no control over the
  entries. Its bottom row is `(N, (u : ZMod N).val)`, by
  `CongruenceSubgroup.gamma0TwistOfUnit_apply_one_zero` and
  `CongruenceSubgroup.gamma0TwistOfUnit_apply_one_one`.
* `CongruenceSubgroup.neg_one_mem_Gamma0` and
  `CongruenceSubgroup.Gamma0Map_toHomUnits_negOne`: `-I ∈ Γ₀(N)`, with lower-right entry the
  unit `-1`; `CongruenceSubgroup.Gamma0.negOne` packages `-I` as an element of `Γ₀(N)`, with the
  simp lemmas `CongruenceSubgroup.Gamma0.coe_negOne`, `CongruenceSubgroup.Gamma0.negOne_inv` and
  `CongruenceSubgroup.Gamma0Map_negOne`;
  `CongruenceSubgroup.neg_one_mem_Gamma1_iff`: `-I ∈ Γ₁(N) ↔ N ∣ 2`, and
  `CongruenceSubgroup.neg_one_mem_Gamma_iff`: `-I ∈ Γ(N) ↔ N ∣ 2`.
* `CongruenceSubgroup.T_zpow_mem_Gamma1`: every integer power of the translation matrix `T` lies
  in `Γ₁(N)`, at every level.
* `CongruenceSubgroup.withCenter_le_Gamma0`: adjoining the centre of `SL₂(ℤ)` to a subgroup of
  `Γ₀(N)` keeps it inside `Γ₀(N)`, since `Γ₀(N)` already contains `-I`.
* `CongruenceSubgroup.Gamma0_zero_index`: `Γ₀(0)` has index `0`, the value recording an infinite
  index.
* `CongruenceSubgroup.Gamma0_one_top`: `Γ₀(1)` is the whole group.
* `CongruenceSubgroup.Gamma0_prime_index`: `[SL₂(ℤ) : Γ₀(p)] = p + 1` for prime `p`.
* `CongruenceSubgroup.Gamma1_prime_index`: `[SL₂(ℤ) : Γ₁(p)] = (p - 1) (p + 1)` for prime `p`.
* `CongruenceSubgroup.Gamma0_relIndex_pow_succ`: `[Γ₀(pᵏ) : Γ₀(p^(k+1))] = p` for `0 < p`
  and `0 < k`.
* `CongruenceSubgroup.Gamma0_prime_power_index`: `[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1) * (p + 1)` for
  prime `p` and `k ≥ 1`.
* `CongruenceSubgroup.Gamma0_four_index`: `[SL₂(ℤ) : Γ₀(4)] = 6`.
* `CongruenceSubgroup.Gamma0_index_dvd_of_dvd`: `M ∣ N` implies
  `[SL₂(ℤ) : Γ₀(M)] ∣ [SL₂(ℤ) : Γ₀(N)]`.
* `CongruenceSubgroup.Gamma_gcd_eq_sup`: `Γ(gcd a b) = Γ(a) ⊔ Γ(b)` — Shimura's Lemma 3.28,
  the Chinese remainder theorem for `SL₂`.
* `CongruenceSubgroup.intCast_mul_apply_one_zero_eq_zero_of_mem_Gamma0_div` and
  `CongruenceSubgroup.intCast_apply_one_one_eq_of_mem_Gamma0_of_eq`: entry congruences for
  elements of `Γ₀`, the shapes the descent factorisations produce.
* `CongruenceSubgroup.Gamma_lcm_eq_inf`: `Γ(lcm a b) = Γ(a) ⊓ Γ(b)`, with the coprime case
  `CongruenceSubgroup.Gamma_mul_eq_inf_of_coprime`; `CongruenceSubgroup.Gamma0_lcm_eq_inf` and
  `CongruenceSubgroup.Gamma0_mul_eq_inf_of_coprime` are the same for `Γ₀`, and
  `CongruenceSubgroup.Gamma1_lcm_eq_inf` for `Γ₁`.
* `CongruenceSubgroup.exists_mul_eq_of_mem_Gamma1_gcd`: every matrix of `Γ₁(gcd a b)` is a product
  of one of `Γ₁(a)` and one of `Γ₁(b)`; in particular `Γ₁(gcd a b) = Γ₁(a) ⊔ Γ₁(b)`
  (`CongruenceSubgroup.Gamma1_gcd_eq_sup`).
* `CongruenceSubgroup.Gamma0_relIndex_Gamma0_of_coprime`: for coprime `a` and `b`,
  `[Γ₀(b) : Γ₀(a) ⊓ Γ₀(b)] = [SL₂(ℤ) : Γ₀(a)]`.
* `CongruenceSubgroup.Gamma0_index_mul_of_coprime`: the index of `Γ₀` is multiplicative in the
  level.
* `CongruenceSubgroup.Gamma0_index_eq_prod_factorization` and
  `CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors`: `[SL₂(ℤ) : Γ₀(N)]` is
  `∏_{pᵏ ∥ N} p^(k-1) (p + 1) = N ∏_{p ∣ N} (1 + 1/p)` for `N ≠ 0`.
* `CongruenceSubgroup.normalClosure_T_pow_le_Gamma`: the normal closure of `T ^ N` lies in `Γ(N)`.
* `CongruenceSubgroup.isCongruenceSubgroup_top`, `CongruenceSubgroup.not_isCongruenceSubgroup_bot`,
  `CongruenceSubgroup.isCongruenceSubgroup_Gamma_iff`,
  `CongruenceSubgroup.isCongruenceSubgroup_Gamma0_iff`,
  `CongruenceSubgroup.isCongruenceSubgroup_Gamma1_iff`,
  `CongruenceSubgroup.IsCongruenceSubgroup.inf`,
  `CongruenceSubgroup.IsCongruenceSubgroup.withCenter`,
  `CongruenceSubgroup.isCongruenceSubgroup_normalCore_iff`,
  `CongruenceSubgroup.iInf_Gamma_ne_zero_eq_bot`,
  `CongruenceSubgroup.iInf_Gamma0_ne_zero_eq_Gamma0_zero`,
  `CongruenceSubgroup.iInf_Gamma1_ne_zero_eq_Gamma1_zero`: elementary lattice and level properties
  of congruence subgroups, and intersections of `Γ(N)`, `Γ₀(N)` and `Γ₁(N)` over `N ≠ 0`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Lemma 3.28 and Theorem 3.24.
* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Exercise 1.2.3, for the
  index of `Γ₀(N)`.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups Pointwise

variable {N : ℕ}

namespace CongruenceSubgroup

/-- `Γ₁` is antitone in the level: if `M ∣ N` then `Γ₁(N) ≤ Γ₁(M)`, since reducing the
congruences `a ≡ d ≡ 1`, `c ≡ 0` modulo `N` along `ZMod N → ZMod M` gives them modulo `M`. -/
theorem Gamma1_le_Gamma1_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro A hA
  rw [Gamma1_mem] at hA ⊢
  exact ⟨by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.1,
    by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.2.1,
    by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.2.2⟩

/-- `Γ` is antitone in the level: if `M ∣ N` then `Γ(N) ≤ Γ(M)`. Reduction modulo `M` factors
through reduction modulo `N`, so a matrix congruent to the identity modulo `N` is congruent to
the identity modulo `M`. `CongruenceSubgroup.Gamma1_le_Gamma1_of_dvd` and
`CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd` are the corresponding statements for the other
two families. -/
theorem Gamma_le_Gamma_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma N ≤ Gamma M := fun A hA ↦
  Gamma_mem'.mpr <| by
    -- `ℤ` is initial, so reduction mod `M` *is* reduction mod `N` followed by `ZMod N → ZMod M`
    rw [show (Int.castRingHom (ZMod M) : ℤ →+* ZMod M) =
        (ZMod.castHom h (ZMod M)).comp (Int.castRingHom (ZMod N)) from Subsingleton.elim _ _,
      ← Matrix.SpecialLinearGroup.map_comp_map, MonoidHom.comp_apply, Gamma_mem'.mp hA, map_one]

/-- A matrix of `Γ(N)` reduces to the identity matrix modulo `N`. -/
theorem map_eq_one_of_mem_Gamma {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
    RingHom.mapMatrix_apply] using congrArg Subtype.val (Gamma_mem'.mp hγ)

/-- The principal congruence subgroup `Γ(N)` is the kernel of entrywise reduction modulo `N`. -/
theorem ker_map_intCast_zmod (N : ℕ) :
    (map (Int.castRingHom (ZMod N)) : SL(2, ℤ) →* SL(2, ZMod N)).ker = Gamma N := (rfl)

/-- The principal congruence subgroup `Γ(N)` is normal in `SL(2, ℤ)`, being the kernel of
reduction modulo `N`; as an instance, it makes `Γ ⧸ (Γ ∩ Γ(N))` a group for every subgroup
`Γ`. -/
instance instNormalGamma (N : ℕ) : (Gamma N).Normal :=
  Gamma_normal N

/-- **Membership in `Γ(N)` as four integer divisibilities**, the principal-subgroup counterpart of
`mem_Gamma0_iff_dvd` and `mem_Gamma1_iff_dvd_lowerRow`. Valid at every `N`, `N = 0` included. -/
theorem mem_Gamma_iff_dvd {N : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ Gamma N ↔
      (N : ℤ) ∣ γ 0 0 - 1 ∧ (N : ℤ) ∣ γ 0 1 ∧ (N : ℤ) ∣ γ 1 0 ∧ (N : ℤ) ∣ γ 1 1 - 1 := by
  rw [Gamma_mem]
  simp only [eq_comm (b := (1 : ZMod N)), ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

section

attribute [local instance] Gamma_normal

/-- **Canonical isomorphism `(SL(2, ℤ) ⧸ Γ(N)) ≃* SL(2, ZMod N)`** induced by entrywise reduction
modulo `N` and strong approximation (`Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`). -/
noncomputable def quotientGammaEquiv (N : ℕ) :
    (SL(2, ℤ) ⧸ Gamma N) ≃* SL(2, ZMod N) :=
  QuotientGroup.liftEquiv (Gamma N)
    Matrix.SpecialLinearGroup.map_intCast_zmod_surjective
    (ker_map_intCast_zmod N).symm

/-- `quotientGammaEquiv N` evaluates on coset representatives by entrywise reduction modulo `N`. -/
@[simp]
theorem quotientGammaEquiv_mk (N : ℕ) (γ : SL(2, ℤ)) :
    quotientGammaEquiv N (QuotientGroup.mk γ) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :=
  QuotientGroup.liftEquiv_mk _ _ _ γ

end

/-- **The index of the principal congruence subgroup** is the order of `SL₂(ℤ/Nℤ)`: `Γ(N)` is
the kernel of reduction modulo `N`, which is surjective by strong approximation
(`Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`). At `N = 0` both sides are `0`. -/
theorem index_Gamma (N : ℕ) : (Gamma N).index = Nat.card SL(2, ZMod N) := by
  let := Gamma_normal N
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientGammaEquiv N).toEquiv]

/-- Reduction `SL₂(ℤ) → SL₂(ℤ/Nℤ) / ⟨-1⟩` is surjective. -/
theorem mk'_comp_map_intCast_zmod_surjective :
    Function.Surjective ((QuotientGroup.mk' (Subgroup.zpowers (-1 : SL(2, ZMod N)))).comp
      (map (Int.castRingHom (ZMod N)))) :=
  (QuotientGroup.mk'_surjective _).comp map_intCast_zmod_surjective

/-- The kernel of the reduction `SL₂(ℤ) → SL₂(ℤ/Nℤ) / ⟨-1⟩` is `Γ(N) ⊔ ⟨-1⟩`. -/
theorem ker_mk'_comp_map_intCast_zmod :
    ((QuotientGroup.mk' (Subgroup.zpowers (-1 : SL(2, ZMod N)))).comp
      (map (Int.castRingHom (ZMod N)))).ker = Gamma N ⊔ Subgroup.zpowers (-1) := by
  have hneg : map (Int.castRingHom (ZMod N)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j
    simp
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hneg, ← MonoidHom.map_zpowers,
    Subgroup.comap_map_eq, ker_map_intCast_zmod, sup_comm]

/-- `Γ(2)` has index `6 = |SL₂(𝔽₂)|` in `SL₂(ℤ)`. -/
theorem index_Gamma_two : (Gamma 2).index = 6 := by
  rw [index_Gamma, Matrix.card_SL_field]
  simp [Fin.prod_univ_two, ZMod.card]

/-- `Γ(3)` has index `24 = |SL₂(𝔽₃)|` in `SL₂(ℤ)`. -/
theorem index_Gamma_three : (Gamma 3).index = 24 := by
  rw [index_Gamma, Matrix.card_SL_field]
  simp [Fin.prod_univ_two, ZMod.card]

/-- **`Γ₀(N)` membership as an integer divisibility.** `CongruenceSubgroup.Gamma0_mem` states it
as a congruence in `ZMod N`; this is the same fact with the congruence already discharged into
`(N : ℤ) ∣ A 1 0`, which is the form a proof needs whenever it wants to name the quotient.

It holds at every level, `N = 0` included, where both sides say `A 1 0 = 0`. -/
theorem mem_Gamma0_iff_dvd {N : ℕ} {A : SL(2, ℤ)} : A ∈ Gamma0 N ↔ (N : ℤ) ∣ A 1 0 :=
  Gamma0_mem.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ N)

/-- A matrix of `Γ₀(L)`, for `N * M ∣ L` and `M * M ∣ L`, has lower-left entry `M * M * c` with
`N ∣ M * c`.

It holds for every `M`, `M = 0` included, where `M * M ∣ L` forces `L = 0`. -/
theorem exists_eq_mul_mul_of_mem_Gamma0 {M N L : ℕ} (hNL : N * M ∣ L)
    (hML : M * M ∣ L) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) :
    ∃ c : ℤ, γ 1 0 = M * M * c ∧ (N : ℤ) ∣ M * c := by
  obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨y, rfl⟩ := hML
  refine ⟨y * x, by rw [hx]; push_cast; ring, ?_⟩
  have hNy : N ∣ M * y := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    have : M * N ∣ M * (M * y) := by simpa [mul_comm N M, mul_assoc] using hNL
    exact (Nat.mul_dvd_mul_iff_left hM).mp this
  have := (Int.natCast_dvd_natCast.mpr hNy).mul_right x
  push_cast at this
  simpa [mul_assoc] using this

/-- `Γ₀` is antitone in the level: if `M ∣ N` then `Γ₀(N) ≤ Γ₀(M)`. -/
theorem Gamma0_le_Gamma0_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA

/-- **`Γ₁(N)` is the fibre of `Gamma0Map` over `1`.** A matrix lies in `Γ₁(N)` exactly when it
lies in `Γ₀(N)` and its lower-right entry is `1` modulo `N`; the congruence `a ≡ 1` that
`CongruenceSubgroup.Gamma1_mem` also asks for is then forced by the determinant. This is the
form in which membership is checked whenever a construction produces a `Γ₀(N)` matrix and
controls only its lower-right entry. -/
theorem mem_Gamma1_iff {γ : SL(2, ℤ)} :
    γ ∈ Gamma1 N ↔ γ ∈ Gamma0 N ∧ ((γ 1 1 : ℤ) : ZMod N) = 1 :=
  ⟨fun h ↦ ⟨Gamma1_le_Gamma0 N h, (Gamma1_mem N γ).mp h |>.2.1⟩,
    fun ⟨h₀, h₁⟩ ↦ (Gamma1_mem N γ).mpr ((Gamma1_to_Gamma0_mem ⟨γ, h₀⟩).mp h₁)⟩

/-- **`Γ₁(N)` membership is exactly two divisibilities on the lower row**, `(N : ℤ) ∣ c` and
`(N : ℤ) ∣ d - 1`: `mem_Gamma1_iff` with both conditions read in `ℤ`, as `mem_Gamma0_iff_dvd` reads
`Gamma0_mem`. The congruence `a ≡ 1` is forced by the determinant, so it is omitted. Integer
divisibilities are the form an explicitly constructed matrix has; `mem_Gamma1_of_dvd_lowerRow` is
the unbundled `mpr`. -/
theorem mem_Gamma1_iff_dvd_lowerRow {γ : SL(2, ℤ)} :
    γ ∈ Gamma1 N ↔ (N : ℤ) ∣ γ 1 0 ∧ (N : ℤ) ∣ γ 1 1 - 1 :=
  mem_Gamma1_iff.trans <| mem_Gamma0_iff_dvd.and <| eq_comm.trans <| by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one]

/-- **`Γ₁(N)` membership from two divisibilities on the lower row**, the `mpr` direction of
`mem_Gamma1_iff_dvd_lowerRow` with the conjunction unbundled — the shape a construction that has
just built an explicit matrix wants to apply. When the two divisibilities arrive as one conjunction,
pass it to `mem_Gamma1_iff_dvd_lowerRow.mpr` directly rather than destructuring it. -/
theorem mem_Gamma1_of_dvd_lowerRow {γ : SL(2, ℤ)} (h10 : (N : ℤ) ∣ γ 1 0)
    (h11 : (N : ℤ) ∣ γ 1 1 - 1) : γ ∈ Gamma1 N :=
  mem_Gamma1_iff_dvd_lowerRow.mpr ⟨h10, h11⟩

/-- **Two matrices lie in one right coset of `Γ₁(N)` exactly when their lower rows agree modulo
`N`**: `A * B⁻¹ ∈ Γ₁(N)` if and only if `(N : ℤ) ∣ c_A - c_B` and `(N : ℤ) ∣ d_A - d_B`. So the
right cosets `Γ₁(N) \ SL(2, ℤ)` are read off from lower rows modulo `N`; at `B = 1` this is
`mem_Gamma1_iff_dvd_lowerRow`. -/
theorem mul_inv_mem_Gamma1_iff_dvd_sub {A B : SL(2, ℤ)} :
    A * B⁻¹ ∈ Gamma1 N ↔ (N : ℤ) ∣ A 1 0 - B 1 0 ∧ (N : ℤ) ∣ A 1 1 - B 1 1 := by
  have hB := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one B
  have h10 : (A * B⁻¹) 1 0 = A 1 0 * B 1 1 - A 1 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    ring
  have h11 : (A * B⁻¹) 1 1 = -(A 1 0 * B 0 1) + A 1 1 * B 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  rw [mem_Gamma1_iff_dvd_lowerRow, h10, h11]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x * B 0 0 + y * B 1 0, ?_⟩, ⟨x * B 0 1 + y * B 1 1, ?_⟩⟩
    · linear_combination B 0 0 * hx + B 1 0 * hy - A 1 0 * hB
    · linear_combination B 0 1 * hx + B 1 1 * hy - A 1 1 * hB
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x * B 1 1 - y * B 1 0, ?_⟩, ⟨y * B 0 0 - x * B 0 1, ?_⟩⟩
    · linear_combination B 1 1 * hx - B 1 0 * hy
    · linear_combination B 0 0 * hy - B 0 1 * hx + hB

/-- If `σ ∈ SL₂(ℤ)` carries an integral matrix that is `!![1, *; 0, *]` modulo `N` to another
such matrix, then `σ ∈ Γ₁(N)`: the first column of `σ B = B'` gives `σ₀₀ ≡ 1` and `σ₁₀ ≡ 0`,
and the determinant then gives `σ₁₁ ≡ 1`. -/
theorem mem_Gamma1_of_mul_eq {σ : SL(2, ℤ)} {B B' : Matrix (Fin 2) (Fin 2) ℤ}
    (hσB : (σ : Matrix (Fin 2) (Fin 2) ℤ) * B = B')
    (hB00 : ((B 0 0 : ℤ) : ZMod N) = 1) (hB10 : ((B 1 0 : ℤ) : ZMod N) = 0)
    (hB'00 : ((B' 0 0 : ℤ) : ZMod N) = 1) (hB'10 : ((B' 1 0 : ℤ) : ZMod N) = 0) :
    σ ∈ Gamma1 N := by
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ ((M 0 0 : ℤ) : ZMod N)) hσB
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ ((M 1 0 : ℤ) : ZMod N)) hσB
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  push_cast at e00 e10
  rw [hB00, hB10, hB'00] at e00
  rw [hB00, hB10, hB'10] at e10
  have hσdet := congrArg (Int.cast : ℤ → ZMod N) σ.fin_two_mul_sub_mul_eq_one
  push_cast at hσdet
  have hσ00 : ((σ 0 0 : ℤ) : ZMod N) = 1 := by simpa using e00
  have hσ10 : ((σ 1 0 : ℤ) : ZMod N) = 0 := by simpa using e10
  exact (Gamma1_mem N σ).mpr ⟨hσ00, by simpa [hσ00, hσ10] using hσdet, hσ10⟩

/-- **The diagonal entries of a `Γ₀(M)` matrix are mutually inverse modulo `M`**: the determinant
identity `ad - bc = 1` with the `bc` term killed by `M ∣ c`. It refines
`CongruenceSubgroup.isUnit_intCast_apply_zero_zero_of_mem_Gamma0` by naming the inverse. -/
theorem intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 {M : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    ((γ 0 0 : ℤ) : ZMod M) * ((γ 1 1 : ℤ) : ZMod M) = 1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have h := congrArg (Int.cast : ℤ → ZMod M) hdet
  push_cast at h
  rw [Gamma0_mem.mp hγ] at h
  linear_combination h

/-- The upper-left entry of a `Γ₀(N)` matrix is a unit modulo `N`: the determinant is one
and the lower-left entry vanishes modulo `N`, so `ad ≡ 1`. -/
theorem isUnit_intCast_apply_zero_zero_of_mem_Gamma0 {N : ℕ} {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 N) :
    IsUnit ((σ.val 0 0 : ℤ) : ZMod N) := by
  have h10 : ((σ.val 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hσ
  have hdet : σ.val 0 0 * σ.val 1 1 - σ.val 0 1 * σ.val 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one σ
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod N)) hdet
  push_cast at hcast
  rw [h10, mul_zero, sub_zero] at hcast
  exact IsUnit.of_mul_eq_one _ hcast

/-- The lower-right entry of a `Γ₀(N)` matrix is a unit modulo `N`, with inverse the upper-left
entry (`intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0`). -/
theorem isUnit_intCast_apply_one_one_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    IsUnit ((γ 1 1 : ℤ) : ZMod N) :=
  IsUnit.of_mul_eq_one_right _ (intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hγ)

/-- The lower-right entry of a `Γ₀(N)` matrix is coprime to `N`: the determinant identity
`ad - bc = 1` combined with `(N : ℤ) ∣ c` gives a Bézout relation for `d` and `N`. -/
theorem isCoprime_apply_one_one_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    IsCoprime (γ 1 1) (N : ℤ) := by
  obtain ⟨q, hq⟩ := mem_Gamma0_iff_dvd.mp hγ
  exact ⟨γ 0 0, -(γ 0 1 * q),
    by linear_combination Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ + γ 0 1 * hq⟩

/-- The lower-right entry of a `Γ₀(N)` matrix at an even level `N` is odd. -/
theorem odd_apply_one_one_of_mem_Gamma0 {N : ℕ} (hN : Even N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) : Odd (γ 1 1) :=
  γ.odd_apply_one_of_even_apply_zero
    (even_iff_two_dvd.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp hN))
      (mem_Gamma0_iff_dvd.mp hγ)))

/-- **The first column of a `Γ₀(N)` matrix collapses under a natural-number shear**:
`a + j c ≡ a` modulo `N` for every `j : ℕ`, because `c ≡ 0`. Stated with the casts already
distributed, since that — not the cast of the sum — is the `simp` normal form. -/
@[simp] theorem intCast_add_natCast_mul_of_mem_Gamma0 {N : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (j : ℕ) :
    ((γ 0 0 : ℤ) : ZMod N) + (j : ZMod N) * ((γ 1 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
  rw [Gamma0_mem.mp hγ, mul_zero, add_zero]

/-- **The sheared entry is still a unit**, for every `j : ℕ`: it *is* the upper-left entry modulo
`N`, which `isUnit_intCast_apply_zero_zero_of_mem_Gamma0` knows to be a unit. -/
theorem isUnit_intCast_add_natCast_mul_of_mem_Gamma0 {N : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (j : ℕ) :
    IsUnit (((γ 0 0 + (j : ℕ) * γ 1 0 : ℤ) : ZMod N)) := by
  have h : ((γ 0 0 + (j : ℕ) * γ 1 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
    push_cast
    exact intCast_add_natCast_mul_of_mem_Gamma0 hγ j
  rw [h]
  exact isUnit_intCast_apply_zero_zero_of_mem_Gamma0 hγ

/-- Conjugation by a `Gamma0 N` element preserves `Gamma1 N`.
This is the foundation for the diamond operator `⟨d⟩` on modular forms. -/
theorem Gamma0_normalizes_Gamma1 (g : ↥(Gamma0 N)) (h : SL(2, ℤ)) (hh : h ∈ Gamma1 N) :
    (g : SL(2, ℤ)) * h * (g : SL(2, ℤ))⁻¹ ∈ Gamma1 N :=
  (Gamma1_mem _ _).mpr <| (Gamma1_to_Gamma0_mem _).mp <|
    (Gamma0Map N).normal_ker.conj_mem ⟨h, Gamma1_le_Gamma0 N hh⟩
      ((Gamma1_to_Gamma0_mem _).mpr ((Gamma1_mem _ _).mp hh)) g

/-- `Γ₀(N)` lies in the normaliser of `Γ₁(N)`: the statement of `Gamma0_normalizes_Gamma1` in
the form the coset combinatorics of the Petersson product consumes. -/
theorem Gamma0_le_normalizer_Gamma1 (N : ℕ) :
    Gamma0 N ≤ Subgroup.normalizer (Gamma1 N : Set SL(2, ℤ)) := fun g hg ↦
  Subgroup.mem_normalizer_iff.mpr fun h ↦
    ⟨Gamma0_normalizes_Gamma1 ⟨g, hg⟩ h, fun hh ↦ by
      simpa [mul_assoc] using
        Gamma0_normalizes_Gamma1 ⟨g⁻¹, (Gamma0 N).inv_mem hg⟩ _ hh⟩

/-- The inclusion `Γ₁(N) ≤ Γ₀(N)`, transported to `GL₂(ℝ)`. -/
theorem Gamma1_map_le_Gamma0_map (N : ℕ) :
    (Gamma1 N).map (mapGL ℝ) ≤ (Gamma0 N).map (mapGL ℝ) :=
  Subgroup.map_mono (Gamma1_le_Gamma0 N)

/-- The antitonicity `Γ₁(N) ≤ Γ₁(M)` for `M ∣ N`, transported to `GL₂(ℝ)`. This is the
inclusion along which a form of level `M` is read as a form of level `N`. -/
theorem Gamma1_map_le_Gamma1_map_of_dvd {M N : ℕ} (h : M ∣ N) :
    (Gamma1 N).map (mapGL ℝ) ≤ (Gamma1 M).map (mapGL ℝ) :=
  Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd h)

/-- The index of a subgroup of `SL(2, ℤ)` equals the number of cosets of its real matrix
image in `𝒮ℒ`. -/
theorem _root_.Subgroup.card_quotient_mapGL_eq_index (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (𝒮ℒ ⧸ (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ) = Γ.index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
    MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right]

/-- A finite-index subgroup of `SL(2, ℤ)` has finite index in every subgroup of `SL(2, ℤ)` after
mapping to `GL₂(ℝ)`, so the trace between the two images is defined. This covers, for instance,
`Γ(N)` in `Γ₁(N)` and `Γ₁(N)` in `Γ₀(N)`. -/
instance instIsFiniteRelIndexMapMapGL (H K : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    (H.map (mapGL ℝ)).IsFiniteRelIndex (K.map (mapGL ℝ)) :=
  Subgroup.IsFiniteRelIndex.map (mapGL ℝ) Subgroup.isFiniteRelIndex_of_finiteIndex

/-- **`Γ₀(N)` normalizes `Γ₁(N)` after mapping to `GL₂(S)`**, for any commutative ring `S`.
This is `Gamma0_normalizes_Gamma1` transported along the monoid homomorphism `mapGL S`: the
conjugate of an integral witness is again one.

The ring is arbitrary because both rings occur: the slash action of a modular form lives over
`ℝ`, while the Hecke triples of `Γ₀(N)` and `Γ₁(N)` live over `ℚ`. -/
theorem mapGL_mem_normalizer_Gamma1_map (S : Type*) [CommRing S] (g : ↥(Gamma0 N)) :
    mapGL S (g : SL(2, ℤ)) ∈
      Subgroup.normalizer (((Gamma1 N).map (mapGL S) : Subgroup (GL (Fin 2) S)) :
        Set (GL (Fin 2) S)) := by
  exact Subgroup.le_normalizer_map (H := Gamma1 N) (mapGL S)
    (Subgroup.mem_map.mpr ⟨g, Gamma0_le_normalizer_Gamma1 N g.property, rfl⟩)

/-- `(Gamma1 N).map (mapGL ℝ)` is invariant under conjugation by `Gamma0 N` elements
in `GL₂(ℝ)`: the pointwise-conjugation form of `mapGL_mem_normalizer_Gamma1_map`. -/
theorem Gamma1_map_inv_conjAct_eq (g : ↥(Gamma0 N)) :
    ConjAct.toConjAct (mapGL ℝ (g : SL(2, ℤ)))⁻¹ •
    (Gamma1 N).map (mapGL ℝ) = (Gamma1 N).map (mapGL ℝ) :=
  Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.inv_mem _ (mapGL_mem_normalizer_Gamma1_map ℝ g))

/-- The real image of `Γ(N)` is invariant under conjugation by every integral determinant-one
matrix, since `Γ(N)` is normal in `SL(2, ℤ)`. -/
theorem Gamma_map_inv_conjAct_eq (N : ℕ) (γ : SL(2, ℤ)) :
    ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Gamma N).map (mapGL ℝ) =
      (Gamma N).map (mapGL ℝ) := by
  apply Subgroup.conjAct_pointwise_smul_eq_self
  apply Subgroup.inv_mem
  exact Subgroup.le_normalizer_map (H := Gamma N) (mapGL ℝ)
    (Subgroup.mem_map.mpr ⟨γ, by simp [Subgroup.normalizer_eq_top], rfl⟩)

/-- Left multiplication by an element of `Γ₀(N)` does not change the conjugated real
`Γ₁(N)`-level. -/
theorem conjAct_mapGL_mul_smul_Gamma1 {A : SL(2, ℤ)} (hA : A ∈ Gamma0 N)
    (x : GL (Fin 2) ℝ) :
    ConjAct.toConjAct (mapGL ℝ A * x)⁻¹ • (Gamma1 N).map (mapGL ℝ) =
      ConjAct.toConjAct x⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
  rw [_root_.mul_inv_rev, map_mul, mul_smul, Gamma1_map_inv_conjAct_eq ⟨A, hA⟩]

/-- If two `Γ₀(N)` elements have equal image under `Gamma0Map`, their ratio
`g₁ · g₂⁻¹` lies in `Γ₁(N)` (as an `SL₂(ℤ)` element). -/
lemma mul_inv_mem_Gamma1_of_Gamma0Map_eq (g₁ g₂ : ↥(Gamma0 N))
    (heq : Gamma0Map N g₁ = Gamma0Map N g₂) :
    ((g₁ : SL(2, ℤ)) * (g₂ : SL(2, ℤ))⁻¹) ∈ Gamma1 N := by
  have hker : g₁ * g₂⁻¹ ∈ (Gamma0Map N).ker := by
    rw [← div_eq_mul_inv]
    exact (MonoidHom.div_mem_ker_iff (Gamma0Map N)).mpr heq
  exact (Gamma1_mem _ _).mpr <| (Gamma1_to_Gamma0_mem _).mp hker

/-- **Two `Γ₀(N)` elements have lower-right entries that agree modulo `N` exactly when their
ratio lies in `Γ₁(N)`.** The `mpr` direction is `mul_inv_mem_Gamma1_of_Gamma0Map_eq`; the converse
reads the membership back through `Gamma1_mem'`, which says that `Gamma0Map N` is trivial on
`Γ₁(N)`. -/
lemma mul_inv_mem_Gamma1_iff_Gamma0Map_eq (g₁ g₂ : ↥(Gamma0 N)) :
    ((g₁ : SL(2, ℤ)) * (g₂ : SL(2, ℤ))⁻¹) ∈ Gamma1 N ↔ Gamma0Map N g₁ = Gamma0Map N g₂ := by
  refine ⟨fun hmem ↦ ?_, mul_inv_mem_Gamma1_of_Gamma0Map_eq g₁ g₂⟩
  have hcoe : ((g₁ * g₂⁻¹ : ↥(Gamma0 N)) : SL(2, ℤ)) ∈ Gamma1 N := by
    rwa [Subgroup.coe_mul, Subgroup.coe_inv]
  have hker : (g₁ * g₂⁻¹ : ↥(Gamma0 N)) ∈ (Gamma0Map N).ker :=
    Gamma1_mem'.mp ((Gamma1_to_Gamma0_mem _).mpr ((Gamma1_mem _ _).mp hcoe))
  rw [← div_eq_mul_inv] at hker
  exact (MonoidHom.div_mem_ker_iff (Gamma0Map N)).mp hker

/-- **The value of Mathlib's `Gamma0Map`**: the lower-right entry of the matrix, reduced mod `N`.

`Gamma0Map` is a bare `MonoidHom.mk`, so this holds definitionally; naming it keeps that one
definitional step out of the `simp` sets that consume it, and gives downstream files a lemma to
rewrite with instead of unfolding the definition. -/
theorem Gamma0Map_apply (g : ↥(Gamma0 N)) :
    Gamma0Map N g = (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) := (rfl)

/-- **An element of `Γ₀(N)` lies in `Γ₁(N)` exactly when its diamond label is `1`**:
`mem_Gamma1_iff` read through the unit-valued lower-right entry `(Gamma0Map N).toHomUnits`. -/
theorem mem_Gamma1_iff_toHomUnits_eq_one (g : ↥(Gamma0 N)) :
    (g : SL(2, ℤ)) ∈ Gamma1 N ↔ (Gamma0Map N).toHomUnits g = 1 := by
  rw [mem_Gamma1_iff, Units.ext_iff, MonoidHom.coe_toHomUnits, Gamma0Map_apply, Units.val_one]
  exact and_iff_right g.property

/-- `(Gamma0Map N).toHomUnits` is surjective: every unit `u ∈ (ZMod N)ˣ` is realized as the
lower-right entry of some `g ∈ Gamma0 N`, by strong approximation for `SL₂`. -/
theorem Gamma0Map_toHomUnits_surjective :
    Function.Surjective ((Gamma0Map N).toHomUnits) := fun u ↦ by
  -- the unit diagonal `diag(u⁻¹, u)` of `SL₂(ZMod N)` lifts to `SL₂(ℤ)`
  let D := Matrix.SpecialLinearGroup.diag2nUnit (one_ne_zero : (1 : Fin 2) ≠ 0) u
  obtain ⟨g, hg⟩ := map_intCast_zmod_surjective D
  have hentry : ∀ i j, ((g i j : ℤ) : ZMod N) = D.val i j := fun i j => by
    have h := congrArg
      (fun A : SpecialLinearGroup (Fin 2) (ZMod N) => (A : Matrix (Fin 2) (Fin 2) (ZMod N)) i j)
      hg
    simpa only [map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
      using h
  have h10 : ((g 1 0 : ℤ) : ZMod N) = 0 := by rw [hentry]; simp [D]
  have h11 : ((g 1 1 : ℤ) : ZMod N) = u := by rw [hentry]; simp [D]
  exact ⟨⟨g, Gamma0_mem.mpr h10⟩, Units.ext (by simpa [Gamma0Map] using h11)⟩

/-- The index of `Γ₁(N)` is the index of `Γ₀(N)` multiplied by the number of units modulo
`N`. This includes level zero, using the natural-cardinality convention for infinite indices. -/
theorem Gamma1_index (N : ℕ) :
    (Gamma1 N).index = Nat.card (ZMod N)ˣ * (Gamma0 N).index := by
  have hker : (Gamma1 N).subgroupOf (Gamma0 N) = (Gamma0Map N).toHomUnits.ker := by
    ext g
    exact mem_Gamma1_iff_toHomUnits_eq_one g
  rw [← Subgroup.relIndex_mul_index (Gamma1_le_Gamma0 N), Subgroup.relIndex, hker,
    Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _
      Gamma0Map_toHomUnits_surjective, Nat.card_congr Subgroup.topEquiv.toEquiv]

/-- A Bézout matrix with bottom row `(N, p)`, for `p` coprime to `N`. -/
noncomputable def gamma0Twist (N p : ℕ) (h : Nat.Coprime p N) : SL(2, ℤ) :=
  ((Nat.isCoprime_iff_coprime.mpr h.symm : IsCoprime (N : ℤ) (p : ℤ)).exists_SL2_row 1).choose

/-- The lower-left entry of the Bézout twist is `N`. -/
@[simp] lemma gamma0Twist_apply_one_zero {p : ℕ} (h : Nat.Coprime p N) :
    gamma0Twist N p h 1 0 = (N : ℤ) := by
  exact ((Nat.isCoprime_iff_coprime.mpr h.symm :
    IsCoprime (N : ℤ) (p : ℤ)).exists_SL2_row 1).choose_spec.1

/-- The lower-right entry of the Bézout twist is `p`. -/
@[simp] lemma gamma0Twist_apply_one_one {p : ℕ} (h : Nat.Coprime p N) :
    gamma0Twist N p h 1 1 = (p : ℤ) := by
  exact ((Nat.isCoprime_iff_coprime.mpr h.symm :
    IsCoprime (N : ℤ) (p : ℤ)).exists_SL2_row 1).choose_spec.2

/-- The Bézout twist lies in `Γ₀(N)`. -/
lemma gamma0Twist_mem_Gamma0 {p : ℕ} (h : Nat.Coprime p N) : gamma0Twist N p h ∈ Gamma0 N := by
  rw [Gamma0_mem, gamma0Twist_apply_one_zero h]
  simp

/-- The unit-valued lower-right entry of the Bézout twist is the residue class of `p`. -/
lemma Gamma0Map_toHomUnits_gamma0Twist {p : ℕ} (h : Nat.Coprime p N) :
    (Gamma0Map N).toHomUnits ⟨gamma0Twist N p h, gamma0Twist_mem_Gamma0 h⟩ =
      ZMod.unitOfCoprime p h :=
  Units.ext (by simp [Gamma0Map_apply, gamma0Twist_apply_one_one h])

/-- The Bézout twist at a representative of a unit: `gamma0Twist` at `p = (u : ZMod N).val`.
Its bottom row is `(N, (u : ZMod N).val)`, which is what `gamma0TwistOfUnit_apply_one_zero` and
`gamma0TwistOfUnit_apply_one_one` record. -/
noncomputable def gamma0TwistOfUnit (u : (ZMod N)ˣ) : SL(2, ℤ) :=
  gamma0Twist N (u : ZMod N).val (ZMod.val_coe_unit_coprime u)

/-- The lower-left entry of the Bézout twist at a unit is `N`. -/
@[simp] lemma gamma0TwistOfUnit_apply_one_zero (u : (ZMod N)ˣ) :
    gamma0TwistOfUnit u 1 0 = (N : ℤ) := by
  rw [gamma0TwistOfUnit, gamma0Twist_apply_one_zero]

/-- The lower-right entry of the Bézout twist at a unit is the chosen representative of `u`. -/
@[simp] lemma gamma0TwistOfUnit_apply_one_one (u : (ZMod N)ˣ) :
    gamma0TwistOfUnit u 1 1 = ((u : ZMod N).val : ℤ) := by
  rw [gamma0TwistOfUnit, gamma0Twist_apply_one_one]

/-- The Bézout twist at a unit lies in `Γ₀(N)`. -/
lemma gamma0TwistOfUnit_mem_Gamma0 (u : (ZMod N)ˣ) : gamma0TwistOfUnit u ∈ Gamma0 N := by
  rw [Gamma0_mem, gamma0TwistOfUnit_apply_one_zero]
  simp

/-- **The Bézout twist at a representative of `u` lifts `u`.** The nebentypus reads the
lower-right entry, and there that entry is `(u : ZMod N).val`.

This is the constructive form of `Gamma0Map_toHomUnits_surjective`: that lemma produces *some*
preimage of `u`, whereas this one names an explicit matrix whose bottom row is `(N, u.val)`, which
is what an argument comparing the entries of two lifts needs. -/
@[simp] lemma Gamma0Map_toHomUnits_gamma0TwistOfUnit [NeZero N] (u : (ZMod N)ˣ) :
    (Gamma0Map N).toHomUnits ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩ = u :=
  Units.ext <| by
    rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply, gamma0TwistOfUnit_apply_one_one,
      Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]

/-- `-I` lies in `Γ₀(N)`: its lower-left entry is `0`. -/
theorem neg_one_mem_Gamma0 : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
  simp

/-- **Adjoining the centre keeps a subgroup of `Γ₀(N)` inside `Γ₀(N)`.** The central factor is
absorbed: the centre of `SL₂(ℤ)` is `{±I}`, and `-I` already lies in `Γ₀(N)`.

`Γ.withCenter` is the enlargement that makes "this subgroup contains `-I`" true, which matters
because `Γ₁(N)` does not contain `-I` once `N ∤ 2`; this lemma says the enlargement is free as
far as `Γ₀(N)` is concerned. -/
theorem withCenter_le_Gamma0 {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma0 N) :
    H.withCenter ≤ Gamma0 N :=
  Subgroup.withCenter_le_iff.mpr ⟨hH, fun _ hγ ↦ by
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hγ with rfl | rfl
    · exact one_mem _
    · exact neg_one_mem_Gamma0⟩

/-- `-I ∈ Γ₀(N)`, packaged as an element of the subgroup. It is the representative through
which the diamond operator at `-1` is computed. -/
def Gamma0.negOne (N : ℕ) : ↥(Gamma0 N) := ⟨-1, neg_one_mem_Gamma0⟩

@[simp]
lemma Gamma0.coe_negOne (N : ℕ) : (Gamma0.negOne N : SL(2, ℤ)) = -1 := (rfl)

/-- `-I ∈ Γ₀(N)` is an involution. -/
@[simp]
lemma Gamma0.negOne_inv (N : ℕ) : (Gamma0.negOne N)⁻¹ = Gamma0.negOne N :=
  Subtype.ext <| by simp

/-- The lower-right entry of `-I ∈ Γ₀(N)` is `-1`. -/
@[simp]
theorem Gamma0Map_negOne : Gamma0Map N (Gamma0.negOne N) = -1 := by
  simp [Gamma0Map_apply, Gamma0.coe_negOne]

/-- The unit-valued lower-right entry of `-I ∈ Γ₀(N)` is the unit `-1`. -/
@[simp]
theorem Gamma0Map_toHomUnits_negOne :
    (Gamma0Map N).toHomUnits (Gamma0.negOne N) = -1 :=
  Units.ext (by simp)

/-- `-I` lies in `Γ₁(N)` exactly when `N ∣ 2`, i.e. for `N ∈ {1, 2}`. This is the degenerate
range in which `Γ₁(N)` contains `-I`, so that all odd-weight forms for it vanish. -/
theorem neg_one_mem_Gamma1_iff : (-1 : SL(2, ℤ)) ∈ Gamma1 N ↔ N ∣ 2 := by
  simp [Gamma1_mem, ZMod.neg_one_eq_one_iff, Nat.dvd_prime Nat.prime_two]

/-- `-I` lies in `Γ(N)` exactly when `N ∣ 2`, i.e. for `N ∈ {1, 2}`: `-I ≡ I` modulo `N`
exactly when `N ∣ 2`. -/
theorem neg_one_mem_Gamma_iff : (-1 : SL(2, ℤ)) ∈ Gamma N ↔ N ∣ 2 := by
  simp [Gamma_mem, ZMod.neg_one_eq_one_iff, Nat.dvd_prime Nat.prime_two]

/-- The trace of an element of `Γ₁(N)` is congruent to `2` modulo `N`. -/
theorem dvd_two_sub_trace_of_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    (N : ℤ) ∣ 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
  obtain ⟨ha, hd, -⟩ := (Gamma1_mem N γ).mp hγ
  simp only [Matrix.trace_fin_two, Int.cast_sub, Int.cast_add, Int.cast_ofNat, ha, hd]
  ring

/-- If a conjugate `γ g γ⁻¹` lies in `Γ₁(N)`, then the trace of `g` is congruent to `2` modulo
`N`, as conjugation preserves the trace. -/
theorem dvd_two_sub_trace_of_conj_mem_Gamma1 {γ g : SL(2, ℤ)} (h : γ * g * γ⁻¹ ∈ Gamma1 N) :
    (N : ℤ) ∣ 2 - (g : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  simpa only [Matrix.SpecialLinearGroup.trace_mul_mul_inv] using dvd_two_sub_trace_of_mem_Gamma1 h

/-- The trace of an element of `Γ(N)` is congruent to `2` modulo `N²`. -/
theorem sq_dvd_two_sub_trace_of_mem_Gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (N : ℤ) ^ 2 ∣ 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_Gamma_iff_dvd.mp hγ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
  have hA : (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 + (N : ℤ) • A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> omega
  have hdet : (1 + (N : ℤ) • A).det = 1 := hA ▸ γ.det_coe
  refine ⟨A.det, ?_⟩
  rw [hA, Matrix.trace_one_add_fin_two_of_det_eq_one hdet, sub_sub_cancel,
    Matrix.det_smul, Fintype.card_fin]

/-- **A trace other than `2` in `Γ(N)` is at least `N² - 2` in absolute value.** The trace is
`2 - k N²` for an integer `k` (`sq_dvd_two_sub_trace_of_mem_Gamma`), and `k ≠ 0` unless the trace
is `2`. In particular every hyperbolic element of `Γ(N)` has `|tr| ≥ N² - 2`. -/
theorem sq_sub_two_le_abs_trace_of_mem_Gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N)
    (htr : (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 2) :
    (N : ℤ) ^ 2 - 2 ≤ |(γ : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  obtain ⟨k, hk⟩ := sq_dvd_two_sub_trace_of_mem_Gamma hγ
  have hk₀ : k ≠ 0 := by
    rintro rfl
    exact htr (by linarith)
  have hN : 0 ≤ (N : ℤ) ^ 2 := sq_nonneg _
  rcases lt_or_gt_of_ne hk₀ with hk' | hk'
  · -- `k ≤ -1`: the trace is at least `2 + N²`
    have : (N : ℤ) ^ 2 * 1 ≤ (N : ℤ) ^ 2 * -k := mul_le_mul_of_nonneg_left (by omega) hN
    exact le_abs.mpr (.inl (by linarith))
  · -- `k ≥ 1`: the trace is at most `2 - N²`
    have : (N : ℤ) ^ 2 * 1 ≤ (N : ℤ) ^ 2 * k := mul_le_mul_of_nonneg_left (by omega) hN
    exact le_abs.mpr (.inr (by linarith))

/-- If a conjugate `γ g γ⁻¹` lies in `Γ(N)`, then `N` divides the lower-left entry of `g`: as
`Γ(N)` is normal, `g` itself lies in `Γ(N)`. -/
theorem dvd_apply_one_zero_of_conj_mem_Gamma {γ g : SL(2, ℤ)} (h : γ * g * γ⁻¹ ∈ Gamma N) :
    (N : ℤ) ∣ g 1 0 := by
  have hg : g ∈ Gamma N := by simpa [mul_assoc] using (Gamma_normal N).conj_mem _ h γ⁻¹
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma_mem.mp hg).2.2.1

/-- **Every power of the translation matrix lies in `Γ₁(N)`, at every level.** `Tⁿ` has diagonal
`(1, 1)` and vanishing lower-left entry, so the three congruences of `Gamma1_mem` hold with no
condition on `n` or `N`. (In particular the width of the cusp `∞` for `Γ₁(N)` is `1`.) -/
theorem T_zpow_mem_Gamma1 (N : ℕ) (n : ℤ) : ModularGroup.T ^ n ∈ Gamma1 N := by
  simp [Gamma1_mem, ModularGroup.coe_T_zpow]

/-- The normal closure of `T ^ N` in `SL(2, ℤ)` is contained in `Γ(N)` for every `N : ℕ`. -/
theorem normalClosure_T_pow_le_Gamma (N : ℕ) :
    Subgroup.normalClosure ({ModularGroup.T ^ N} : Set SL(2, ℤ)) ≤ Gamma N :=
  Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (by simpa using ModularGroup_T_pow_mem_Gamma N N dvd_rfl))

/-! ## The index of `Γ₀(pᵏ)`

The coset representatives of `Γ₀(p)` in `SL₂(ℤ)` are `TʲS` for `0 ≤ j < p` together with the
identity, giving `[SL₂(ℤ) : Γ₀(p)] = p + 1`; the relative index of `Γ₀(p^(k+1))` in `Γ₀(pᵏ)`
is `p` via lower-unitriangular representatives, and the tower multiplies to
`[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1)(p + 1)` for prime `p` and `k ≥ 1` — the degree count of
Shimura, Theorem 3.24. -/

section BaseCase

open ModularGroup

private lemma TjS_00 (j : ℤ) : (T ^ j * S).val 0 0 = j := by
  simp [coe_T_zpow, coe_S]

private lemma TjS_10 (j : ℤ) : (T ^ j * S).val 1 0 = 1 := by
  simp [coe_S]

private lemma TjS_inv_10 (j : ℤ) : ((T ^ j * S)⁻¹).val 1 0 = -1 := by
  rw [inv_apply_one_zero, TjS_10]

private lemma TjS_inv_11 (j : ℤ) : ((T ^ j * S)⁻¹).val 1 1 = j := by
  rw [inv_apply_one_one, TjS_00]

private lemma TjS_inv_mul_10 (j : ℤ) (σ : SL(2, ℤ)) :
    ((T ^ j * S)⁻¹ * σ).val 1 0 = j * σ.val 1 0 - σ.val 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [TjS_inv_10, TjS_inv_11]
  ring

private lemma rep_diff_10 (i j : ℤ) :
    ((T ^ j * S)⁻¹ * (T ^ i * S)).val 1 0 = j - i := by
  rw [TjS_inv_mul_10, TjS_10, TjS_00]
  ring

variable (p : ℕ) (hp : Nat.Prime p)
include hp

private def Gamma0Rep (j : Fin (p + 1)) : SL(2, ℤ) :=
  if j.val < p then T ^ (j.val : ℤ) * S else 1

private lemma Gamma0_prime_index_inj :
    Function.Injective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hf
  rw [QuotientGroup.eq, Gamma0_mem] at hf
  simp only [Gamma0Rep] at hf
  split_ifs at hf with h1 h2
  · rw [rep_diff_10, ZMod.intCast_zmod_eq_zero_iff_dvd] at hf
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
    exact Fin.mk_eq_mk.mpr (by omega)
  · rw [mul_one, TjS_inv_10] at hf
    exact absurd hf (by norm_num)
  · rw [inv_one, one_mul, TjS_10] at hf
    exact absurd hf (by norm_num)
  · exact Fin.mk_eq_mk.mpr (by omega)

private lemma Gamma0_prime_index_surj :
    Function.Surjective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro x
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases h : ((σ.val 1 0 : ℤ) : ZMod p) = 0
  · refine ⟨⟨p, p.lt_succ_self⟩, ?_⟩
    rw [QuotientGroup.eq, Gamma0_mem]
    simpa [Gamma0Rep] using h
  · have hunit : IsUnit ((σ.val 1 0 : ℤ) : ZMod p) := Ne.isUnit h
    obtain ⟨j₀, hj₀⟩ := ZMod.exists_dvd_sub_val_mul p (σ.val 0 0) (σ.val 1 0) hunit
    refine ⟨⟨j₀.val, Nat.lt_succ_of_lt (ZMod.val_lt j₀)⟩, ?_⟩
    rw [QuotientGroup.eq, mem_Gamma0_iff_dvd]
    simp only [Gamma0Rep, ZMod.val_lt j₀, ite_true]
    rwa [TjS_inv_mul_10, dvd_sub_comm]

/-- `[SL₂(ℤ) : Γ₀(p)] = p + 1` for prime `p`. -/
theorem Gamma0_prime_index : (Gamma0 p).index = p + 1 :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨Gamma0_prime_index_inj p hp, Gamma0_prime_index_surj p hp⟩).symm

/-- `[SL₂(ℤ) : Γ₁(p)] = (p - 1) (p + 1)` for prime `p`. -/
theorem Gamma1_prime_index : (Gamma1 p).index = (p - 1) * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Gamma1_index, Gamma0_prime_index p hp, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]

end BaseCase

/-- The upper-triangular subgroup `Γ₀(0)` has infinite index, represented by zero in `ℕ`. -/
@[simp]
theorem Gamma0_zero_index : (Gamma0 0).index = 0 := by
  by_contra h
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (Gamma0 0).index
  have hdvd := Subgroup.index_dvd_of_le (Gamma0_le_Gamma0_of_dvd (dvd_zero p))
  rw [Gamma0_prime_index p hp] at hdvd
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd
  omega

section InductiveStep

variable (p : ℕ)

private def lowerTriRep (k : ℕ) (c : Fin p) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) ((c : ℤ) * (p : ℤ) ^ k)

private lemma lowerTriRep_mem_Gamma0 (k : ℕ) (c : Fin p) :
    lowerTriRep p k c ∈ Gamma0 (p ^ k) := by
  rw [Gamma0_mem]
  simp [lowerTriRep, ← Nat.cast_pow, -Int.natCast_pow]

private lemma lowerTriRep_diff_entry (k : ℕ) (c₁ c₂ : Fin p) :
    ((lowerTriRep p k c₁)⁻¹ * lowerTriRep p k c₂).val 1 0 =
    ((c₂ : ℤ) - (c₁ : ℤ)) * (p : ℤ) ^ k := by
  rw [lowerTriRep, lowerTriRep, Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add]
  simp
  ring

private lemma lowerTriRep_inv_mul_10 (k : ℕ) (c : Fin p) (σ : SL(2, ℤ)) :
    ((lowerTriRep p k c)⁻¹ * σ).val 1 0 = σ.val 1 0 - (c : ℤ) * (p : ℤ) ^ k * σ.val 0 0 := by
  rw [lowerTriRep, Matrix.SpecialLinearGroup.transvection_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def relindexRep (k : ℕ) (c : Fin p) : ↥(Gamma0 (p ^ k)) :=
  ⟨lowerTriRep p k c, lowerTriRep_mem_Gamma0 p k c⟩

variable (hp : 0 < p)
include hp

private lemma Gamma0_relindex_step_inj (k : ℕ) :
    Function.Injective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hf
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_Gamma0_iff_dvd] at hf
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul] at hf
  rw [lowerTriRep_diff_entry p, Nat.cast_pow, pow_succ,
    mul_comm ((↑c₂ : ℤ) - ↑c₁) ((p : ℤ) ^ k),
    mul_dvd_mul_iff_left (pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne'))] at hf
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
  exact Fin.mk_eq_mk.mpr (by omega)

private lemma Gamma0_relindex_step_surj (k : ℕ) (hk : 0 < k) :
    Function.Surjective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro x
  obtain ⟨⟨σ, hσ_K⟩, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨q, hq⟩ : (↑(p ^ k) : ℤ) ∣ σ.val 1 0 := by
    rwa [← mem_Gamma0_iff_dvd]
  push_cast at hq
  have h00_unit : IsUnit ((σ.val 0 0 : ℤ) : ZMod p) :=
    isUnit_intCast_apply_zero_zero_of_mem_Gamma0
      (mem_Gamma0_iff_dvd.mpr (hq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') q))
  obtain ⟨c₀, hc₀⟩ := ZMod.exists_dvd_sub_val_mul p q (σ.val 0 0) h00_unit
  refine ⟨⟨c₀.val, ZMod.val_lt c₀⟩, ?_⟩
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul]
  rw [mem_Gamma0_iff_dvd, lowerTriRep_inv_mul_10, hq, pow_succ]
  push_cast
  calc (p : ℤ) ^ k * (p : ℤ)
      ∣ (p : ℤ) ^ k * (q - ↑c₀.val * σ.val 0 0) := mul_dvd_mul_left _ hc₀
    _ = (p : ℤ) ^ k * q - ↑c₀.val * (p : ℤ) ^ k * σ.val 0 0 := by ring

/-- `[Γ₀(pᵏ) : Γ₀(p^(k+1))] = p` for any positive base `p` and `k ≥ 1`. -/
theorem Gamma0_relIndex_pow_succ (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ (k + 1))).relIndex (Gamma0 (p ^ k)) = p :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨Gamma0_relindex_step_inj p hp k, Gamma0_relindex_step_surj p hp k hk⟩).symm

end InductiveStep

/-- `[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1) * (p + 1)` for prime `p` and `k ≥ 1`. -/
theorem Gamma0_prime_power_index (p : ℕ) (hp : Nat.Prime p) (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ k)).index = p ^ (k - 1) * (p + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using Gamma0_prime_index p hp
  | succ m hm ih =>
    rw [Nat.add_sub_cancel,
      ← Subgroup.relIndex_mul_index (Gamma0_le_Gamma0_of_dvd (pow_dvd_pow p m.le_succ)),
      Gamma0_relIndex_pow_succ p hp.pos m hm, ih, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hm]

/-- `[SL₂(ℤ) : Γ₀(4)] = 2 · 3 = 6`. -/
theorem Gamma0_four_index : (Gamma0 4).index = 6 := by
  simpa using Gamma0_prime_power_index 2 Nat.prime_two 2 (by norm_num)

/-- The index of `Γ₀` is monotone for divisibility of the level: if `M ∣ N`, then
`[SL₂(ℤ) : Γ₀(M)]` divides `[SL₂(ℤ) : Γ₀(N)]`. -/
theorem Gamma0_index_dvd_of_dvd {M N : ℕ} (h : M ∣ N) : (Gamma0 M).index ∣ (Gamma0 N).index :=
  Subgroup.index_dvd_of_le (Gamma0_le_Gamma0_of_dvd h)

/-! ### The Chinese-remainder decomposition `Γ(gcd a b) = Γ(a) ⊔ Γ(b)` -/

/-- Entries of a `Γ(N)` matrix agree with the identity's modulo `N`. -/
private lemma intCast_apply_modEq_one_of_mem_Gamma (N : ℕ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma N) (i j : Fin 2) :
    ((1 : SL(2, ℤ)) i j : ℤ) ≡ (γ i j : ℤ) [ZMOD (N : ℤ)] := by
  rw [Gamma_mem'] at hγ
  have h := congr_fun₂ (congr_arg Subtype.val hγ) i j
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    Matrix.SpecialLinearGroup.coe_one, Int.coe_castRingHom] at h
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [Matrix.one_apply] using h.symm

/-- A lift chosen modulo `lcm a b` reduces correctly modulo any divisor of it. -/
private lemma map_apply_of_dvd_lcm {a b : ℕ}
    (M : Matrix (Fin 2) (Fin 2) ℤ) (β : SL(2, ℤ))
    (hβ : (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (Nat.lcm a b))) β) :
        Matrix (Fin 2) (Fin 2) (ZMod (Nat.lcm a b))) =
      M.map (Int.castRingHom (ZMod (Nat.lcm a b))))
    {m : ℕ} (hm : m ∣ Nat.lcm a b) (i j : Fin 2) :
    (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) β) :
        Matrix (Fin 2) (Fin 2) (ZMod m)) i j = ((M i j : ℤ) : ZMod m) := by
  have hentry : (((β : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (Nat.lcm a b)) =
      ((M i j : ℤ) : ZMod (Nat.lcm a b)) := by
    have := congr_fun₂ hβ i j
    simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom] using this
  have := congr_arg (ZMod.castHom hm (ZMod m)) hentry
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, map_intCast] using this

/-- **A `2 × 2` integer matrix congruent to the identity modulo `a` and to a matrix of
`SL(2, ℤ)` modulo `b` has determinant congruent to `1` modulo `lcm a b`.** -/
private lemma det_fin_two_modEq_one_lcm {a b : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} {γ : SL(2, ℤ)}
    (hMa : ∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)])
    (hMb : ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)]) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 ≡ 1 [ZMOD ↑(Nat.lcm a b)] := by
  -- reduction is a ring map, so it carries determinants to determinants (`RingHom.map_det`),
  -- and every matrix of `SL(2, ℤ)` has determinant `1`; the two moduli then differ only in
  -- which matrix `M` is compared against
  have key : ∀ (n : ℕ) (g : SL(2, ℤ)), (∀ i j, M i j ≡ (g i j : ℤ) [ZMOD (n : ℤ)]) →
      M 0 0 * M 1 1 - M 0 1 * M 1 0 ≡ 1 [ZMOD (n : ℤ)] := by
    intro n g hM
    have hmap : (Int.castRingHom (ZMod n)).mapMatrix M =
        (Int.castRingHom (ZMod n)).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hM i j)
    have hdet := congr_arg Matrix.det hmap
    rw [← RingHom.map_det, ← RingHom.map_det, g.prop] at hdet
    rw [← ZMod.intCast_eq_intCast_iff, ← Matrix.det_fin_two]
    simpa using hdet
  -- `Int.modEq_and_modEq_iff_modEq_lcm` is stated for `Int.lcm`, so the `Nat.lcm` modulus
  -- has to be renamed before it applies.
  have hlcm : (↑(Nat.lcm a b) : ℤ) = ↑(Int.lcm (a : ℤ) (b : ℤ)) := by simp [Int.lcm, Nat.lcm]
  rw [hlcm, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨key a 1 hMa, key b γ hMb⟩

/-- **A lift realising `M` modulo `lcm a b` splits `γ` across the two levels.** If `β` reduces
to `M` modulo `lcm a b`, and `M` is congruent to the identity modulo `a` and to `γ` modulo `b`,
then `β ∈ Γ(a)` and `β⁻¹γ ∈ Γ(b)`. -/
private lemma mem_Gamma_and_inv_mul_mem_Gamma_of_map_eq {a b : ℕ}
    {M : Matrix (Fin 2) (Fin 2) ℤ} {β γ : SL(2, ℤ)}
    (hβ : (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (Nat.lcm a b))) β) :
        Matrix (Fin 2) (Fin 2) (ZMod (Nat.lcm a b))) =
      M.map (Int.castRingHom (ZMod (Nat.lcm a b))))
    (hMa : ∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)])
    (hMb : ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)]) :
    β ∈ Gamma a ∧ β⁻¹ * γ ∈ Gamma b := by
  have hzM : ∀ i j : Fin 2,
      (M i j : ZMod a) = ((1 : SL(2, ℤ)) i j : ZMod a) ∧
      (M i j : ZMod b) = (γ i j : ZMod b) := fun i j =>
    ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr (hMa i j),
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hMb i j)⟩
  refine ⟨?_, ?_⟩
  · rw [Gamma_mem']
    ext i j
    rw [map_apply_of_dvd_lcm M β hβ (Nat.dvd_lcm_left a b) i j, (hzM i j).1]
    simp [Matrix.one_apply]
  · rw [Gamma_mem', map_mul, map_inv]
    have hβ_b : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) β =
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) γ := by
      ext i j
      rw [map_apply_of_dvd_lcm M β hβ (Nat.dvd_lcm_right a b) i j, (hzM i j).2]
      simp
    rw [hβ_b]
    exact inv_mul_cancel _

/-- **The Chinese remainder theorem lifts a matrix of `Γ(gcd a b)` simultaneously.** For
`γ ∈ Γ(gcd a b)` there is an integer matrix congruent to the identity modulo `a` and to `γ`
modulo `b`. -/
private lemma exists_matrix_modEq_one_modEq_of_mem_Gamma_gcd {a b : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma (Nat.gcd a b)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)]) ∧
        ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)] := by
  have hcompat : ∀ i j : Fin 2,
      ((1 : SL(2, ℤ)) i j : ℤ) ≡ (γ i j : ℤ) [ZMOD ↑(Int.gcd (a : ℤ) (b : ℤ))] := by
    -- `Int.gcd` of two casts is the `Nat.gcd` of the naturals; the two spellings of the
    -- modulus are equal but not syntactically interchangeable.
    have hgcd : (↑(Int.gcd (a : ℤ) (b : ℤ)) : ℤ) = ↑(Nat.gcd a b) := by simp [Int.gcd]
    rw [hgcd]
    exact intCast_apply_modEq_one_of_mem_Gamma _ γ hγ
  choose z hza hzb using fun i j => Int.exists_modEq_and_modEq_of_modEq_gcd (hcompat i j)
  exact ⟨Matrix.of z, hza, hzb⟩

/-- **Shimura, Lemma 3.28.** `Γ(gcd a b) = Γ(a) ⊔ Γ(b)`: the join of two principal congruence
subgroups is the principal congruence subgroup of the gcd.

The inclusion `⊇` is antitonicity. For `⊆`, lift `γ ∈ Γ(gcd a b)` entrywise: its entries agree
with the identity's modulo `gcd a b`, so the Chinese remainder theorem supplies a matrix `M`
congruent to `1` modulo `a` and to `γ` modulo `b`. Strong approximation
(`map_intCast_zmod_surjective`) realises `M mod lcm a b` by an actual `β ∈ SL₂(ℤ)`, and then
`β ∈ Γ(a)` while `β⁻¹γ ∈ Γ(b)`, so `γ = β · (β⁻¹γ)`. -/
theorem Gamma_gcd_eq_sup (a b : ℕ) : Gamma (Nat.gcd a b) = Gamma a ⊔ Gamma b := by
  -- a zero level contributes `Γ(0) = ⊥` and drops out of both sides
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Gamma_zero_bot]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Gamma_zero_bot]
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  refine le_antisymm ?_ (sup_le (Gamma_le_Gamma_of_dvd (Nat.gcd_dvd_left a b))
    (Gamma_le_Gamma_of_dvd (Nat.gcd_dvd_right a b)))
  intro γ hγ
  rw [Subgroup.mem_sup_of_normal_left]
  obtain ⟨M, hMa, hMb⟩ := exists_matrix_modEq_one_modEq_of_mem_Gamma_gcd hγ
  have hM_det : (M.map (Int.castRingHom (ZMod (Nat.lcm a b)))).det = 1 := by
    simp only [Matrix.det_fin_two, Matrix.map_apply, Int.coe_castRingHom]
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (det_fin_two_modEq_one_lcm hMa hMb)
    push_cast at h ⊢
    exact_mod_cast h
  obtain ⟨β, hβ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective
    ⟨M.map (Int.castRingHom (ZMod (Nat.lcm a b))), hM_det⟩
  obtain ⟨hβ_a, hβ_b⟩ :=
    mem_Gamma_and_inv_mul_mem_Gamma_of_map_eq (congr_arg Subtype.val hβ) hMa hMb
  exact ⟨β, hβ_a, β⁻¹ * γ, hβ_b, by group⟩

/-- **Strong approximation along a coprime level.** For coprime `d` and `d'`, the principal
congruence subgroup `Γ(d')` still surjects onto `SL₂(ℤ/dℤ)`: imposing a congruence condition at
`d'` costs nothing at `d`. -/
theorem exists_mem_Gamma_map_intCast_zmod_eq {d d' : ℕ} (hcop : Nat.Coprime d d')
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) :
    ∃ γ ∈ Gamma d', Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod d)) γ = A := by
  -- the two-modulus lift at `(A, 1)`: the second component says exactly `γ ∈ Γ(d')`
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop (A, 1)
  rw [MonoidHom.prod_apply, Prod.mk.injEq] at hγ
  exact ⟨γ, Gamma_mem'.mpr hγ.2, hγ.1⟩

/-- Every `γ ∈ SL(2, ℤ)` has a partner `γ'` with `γ' diag(1, d) = diag(1, d) γ` modulo `M`,
which lies in `Γ(N)` when `γ` does, provided `N ∣ M`. -/
theorem exists_map_mul_diagonal_eq {M : ℕ} (hNM : N ∣ M) (d : (ZMod M)ˣ) (γ : SL(2, ℤ)) :
    ∃ γ' : SL(2, ℤ), (γ ∈ Gamma N → γ' ∈ Gamma N) ∧
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ' :
        SL(2, ZMod M)) : Matrix (Fin 2) (Fin 2) (ZMod M)) *
          Matrix.diagonal ![1, (d : ZMod M)] =
        Matrix.diagonal ![1, (d : ZMod M)] *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ) := by
  set red : SL(2, ℤ) →* SL(2, ZMod M) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M))
  obtain ⟨γ', hγ'⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := M)
    (Matrix.SpecialLinearGroup.conjDiagonal d (red γ))
  refine ⟨γ', fun hγ ↦ ?_, (Matrix.SpecialLinearGroup.conjDiagonal_eq_iff d).1 hγ'.symm⟩
  -- reducing modulo `N`, the conjugate of `γ ≡ 1` by `D` is `1`
  let ρ := ZMod.castHom hNM (ZMod N)
  apply Gamma_mem'.2
  calc
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ' =
        Matrix.SpecialLinearGroup.map ρ (red γ') :=
      (Matrix.SpecialLinearGroup.map_intCast_coe ρ γ').symm
    _ = Matrix.SpecialLinearGroup.conjDiagonal (Units.map (ρ : ZMod M →* ZMod N) d)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) := by
      rw [hγ', Matrix.SpecialLinearGroup.map_conjDiagonal,
        Matrix.SpecialLinearGroup.map_intCast_coe]
    _ = 1 := by rw [Gamma_mem'.1 hγ, map_one]

/-- The partner of `γ ∈ Γ₀(N)` under conjugation by `diag(1, d)` modulo `N`: an element `γ'` of
`Γ₀(N)` with `γ' diag(1, d) = diag(1, d) γ` modulo `N` and the same lower right entry modulo
`N`. -/
theorem exists_mem_Gamma0_mul_diagonal_eq (d : (ZMod N)ˣ) (γ : Gamma0 N) :
    ∃ γ' : Gamma0 N, Gamma0Map N γ' = Gamma0Map N γ ∧
      (((γ' : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
          Matrix.diagonal ![1, (d : ZMod N)] =
        Matrix.diagonal ![1, (d : ZMod N)] * ((γ : SL(2, ℤ)) : SL(2, ZMod N)) := by
  obtain ⟨γ', -, h⟩ := exists_map_mul_diagonal_eq (dvd_refl N) d γ
  -- the lower row of `γ' diag(1, d) = diag(1, d) γ` reads `(γ'₁₀, γ'₁₁ d) = (d γ₁₀, d γ₁₁)`
  have hij (i j : Fin 2) := congrFun (congrFun h i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  have h₁₀ : ((γ' 1 0 : ℤ) : ZMod N) = d * ((γ : SL(2, ℤ)) 1 0 : ℤ) := by simpa using hij 1 0
  have h₁₁ : ((γ' 1 1 : ℤ) : ZMod N) * d = d * ((γ : SL(2, ℤ)) 1 1 : ℤ) := by
    simpa using hij 1 1
  rw [mul_comm, Units.mul_right_inj] at h₁₁
  refine ⟨⟨γ', Gamma0_mem.2 ?_⟩, h₁₁, h⟩
  rw [h₁₀, Gamma0_mem.1 γ.property, mul_zero]

/-! ### Entry congruences in `Γ₀` -/

/-- **The level hypothesis of the factorisation at a divided level.** For `δ ∈ Γ₀(N / p)` with
`p ∣ N`, `N = p (N / p)` divides `p δ₁₀`, because `N / p ∣ δ₁₀`. -/
theorem intCast_mul_apply_one_zero_eq_zero_of_mem_Gamma0_div {p N : ℕ} (hpN : p ∣ N) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Gamma0 (N / p)) : (((p : ℤ) * δ 1 0 : ℤ) : ZMod N) = 0 := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_
  have hpNp : (N : ℤ) = (p : ℤ) * ((N / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpN).symm
  rw [hpNp]
  exact mul_dvd_mul_left _ (mem_Gamma0_iff_dvd.mp hδ)

/-- **The entry equation reads as a congruence at any level where `c` vanishes.** If a
factorisation gives `α 1 1 = δ 1 1 - δ 1 0 * k`, then modulo a level `M` with `δ ∈ Γ₀(M)` the
lower-right entry of `α` is that of `δ`. -/
theorem intCast_apply_one_one_eq_of_mem_Gamma0_of_eq {M : ℕ} {δ α : SL(2, ℤ)} (hδ : δ ∈ Gamma0 M)
    {k : ℤ} (h : (α 1 1 : ℤ) = δ 1 1 - δ 1 0 * k) :
    ((α 1 1 : ℤ) : ZMod M) = ((δ 1 1 : ℤ) : ZMod M) := by
  rw [h]
  push_cast
  rw [Gamma0_mem.mp hδ]
  ring
/-- **`Γ(lcm a b) = Γ(a) ⊓ Γ(b)`**: a matrix is congruent to the identity modulo two levels
exactly when it is modulo their least common multiple. -/
theorem Gamma_lcm_eq_inf (a b : ℕ) : Gamma (Nat.lcm a b) = Gamma a ⊓ Gamma b := by
  refine le_antisymm (le_inf (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_left a b))
    (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_right a b))) fun γ hγ ↦ ?_
  obtain ⟨ha, hb⟩ := Subgroup.mem_inf.mp hγ
  rw [Gamma_mem] at ha hb ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 1) (by simpa using ha.1) (by simpa using hb.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 0) (by simpa using ha.2.1)
      (by simpa using hb.2.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 0) (by simpa using ha.2.2.1)
      (by simpa using hb.2.2.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 1) (by simpa using ha.2.2.2)
      (by simpa using hb.2.2.2)

/-- **`Γ(a b) = Γ(a) ⊓ Γ(b)` for coprime `a` and `b`**: `Gamma_lcm_eq_inf` at coprime levels. -/
theorem Gamma_mul_eq_inf_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    Gamma (a * b) = Gamma a ⊓ Gamma b := by
  rw [← hab.lcm_eq_mul, Gamma_lcm_eq_inf]

/-- **`Γ₀(lcm a b) = Γ₀(a) ⊓ Γ₀(b)`**: the lower-left entry is divisible by `lcm a b` exactly
when it is divisible by both `a` and `b`. -/
theorem Gamma0_lcm_eq_inf (a b : ℕ) : Gamma0 (Nat.lcm a b) = Gamma0 a ⊓ Gamma0 b := by
  ext γ
  simp only [Subgroup.mem_inf, mem_Gamma0_iff_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- **`Γ₀(a b) = Γ₀(a) ⊓ Γ₀(b)` for coprime `a` and `b`**: `Gamma0_lcm_eq_inf` at coprime
levels. -/
theorem Gamma0_mul_eq_inf_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    Gamma0 (a * b) = Gamma0 a ⊓ Gamma0 b := by
  rw [← hab.lcm_eq_mul, Gamma0_lcm_eq_inf]

/-- **`Γ₁(lcm a b) = Γ₁(a) ⊓ Γ₁(b)`**: the three congruences cutting out `Γ₁` hold modulo
`lcm a b` exactly when they hold modulo both `a` and `b`. -/
theorem Gamma1_lcm_eq_inf (a b : ℕ) : Gamma1 (Nat.lcm a b) = Gamma1 a ⊓ Gamma1 b := by
  refine le_antisymm (le_inf (Gamma1_le_Gamma1_of_dvd (Nat.dvd_lcm_left a b))
    (Gamma1_le_Gamma1_of_dvd (Nat.dvd_lcm_right a b))) fun γ hγ ↦ ?_
  obtain ⟨ha, hb⟩ := Subgroup.mem_inf.mp hγ
  rw [Gamma1_mem] at ha hb ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 1) (by simpa using ha.1) (by simpa using hb.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 1) (by simpa using ha.2.1)
      (by simpa using hb.2.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 0) (by simpa using ha.2.2)
      (by simpa using hb.2.2)

/-- **Every matrix of `Γ₁(gcd a b)` is a product of one of `Γ₁(a)` and one of `Γ₁(b)`.** The
subgroup `Γ₁(a)` is not normal, so this product decomposition is stronger than the equality of
subgroups `Gamma1_gcd_eq_sup`; it is what identifies the cosets of `Γ₁(lcm a b)` in `Γ₁(a)` with
those of `Γ₁(b)` in `Γ₁(gcd a b)`. -/
theorem exists_mul_eq_of_mem_Gamma1_gcd {a b : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 (Nat.gcd a b)) : ∃ α ∈ Gamma1 a, ∃ β ∈ Gamma1 b, α * β = γ := by
  -- dividing `γ` on the left by `Tⁿ`, `n` its upper-right entry, lands in
  -- `Γ(gcd a b) = Γ(a) ⊔ Γ(b)`, where `Γ(a)` is normal; and `Tⁿ` lies in every `Γ₁`
  have hδ : ModularGroup.T ^ (-(γ 0 1)) * γ ∈ Gamma (Nat.gcd a b) := by
    obtain ⟨h00, h11, h10⟩ := (Gamma1_mem _ _).mp hγ
    rw [Gamma_mem]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow, h00, h11, h10]
  rw [Gamma_gcd_eq_sup, Subgroup.mem_sup_of_normal_left] at hδ
  obtain ⟨y, hy, z, hz, hyz⟩ := hδ
  refine ⟨ModularGroup.T ^ (γ 0 1) * y,
    mul_mem (T_zpow_mem_Gamma1 a _) (Gamma_le_Gamma1 a hy), z, Gamma_le_Gamma1 b hz, ?_⟩
  rw [mul_assoc, hyz, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, _root_.zpow_zero, one_mul]

/-- **`Γ₁(gcd a b) = Γ₁(a) ⊔ Γ₁(b)`**, the `Γ₁` counterpart of `Gamma_gcd_eq_sup`. -/
theorem Gamma1_gcd_eq_sup (a b : ℕ) : Gamma1 (Nat.gcd a b) = Gamma1 a ⊔ Gamma1 b := by
  refine le_antisymm (fun γ hγ ↦ ?_) (sup_le (Gamma1_le_Gamma1_of_dvd (Nat.gcd_dvd_left a b))
    (Gamma1_le_Gamma1_of_dvd (Nat.gcd_dvd_right a b)))
  obtain ⟨α, hα, β, hβ, rfl⟩ := exists_mul_eq_of_mem_Gamma1_gcd hγ
  exact mul_mem (Subgroup.mem_sup_left hα) (Subgroup.mem_sup_right hβ)

/-! ### The index of `Γ₀(N)` at every level -/

/-- At level one every matrix lies in `Γ₀(1)`. -/
@[simp]
theorem Gamma0_one_top : Gamma0 1 = ⊤ :=
  eq_top_iff.mpr fun γ _ ↦ mem_Gamma0_iff_dvd.mpr (by simp)

/-- For coprime levels `a` and `b`, `Γ₀(a)` has the same index in `Γ₀(b)` as in `SL₂(ℤ)`:
`[Γ₀(b) : Γ₀(a) ⊓ Γ₀(b)] = [SL₂(ℤ) : Γ₀(a)]`. -/
theorem Gamma0_relIndex_Gamma0_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 a).relIndex (Gamma0 b) = (Gamma0 a).index := by
  -- a zero level forces the other level to be `1`, where `Γ₀(1) = ⊤`
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := Nat.coprime_zero_left _ |>.mp hab
    simp
  have : NeZero a := ⟨ha⟩
  -- `Γ(a) ⊔ Γ(b) = Γ(1) = ⊤` and `Γ(a) ≤ Γ₀(a)`, so `Γ₀(a)` and `Γ(b)` generate everything
  have hsup : Gamma0 a ⊔ Gamma b = ⊤ := top_unique <| by
    rw [← Gamma_one_top, ← hab.gcd_eq_one, Gamma_gcd_eq_sup]
    exact sup_le_sup_right (Gamma_le_Gamma0 a) _
  have hΓ : (Gamma0 a).relIndex (Gamma b) = (Gamma0 a).index := by
    rw [← Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal, hsup,
      Subgroup.relIndex_top_right]
  have hne : (Gamma0 a).relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top hne
  · rw [← hΓ]
    exact Subgroup.relIndex_le_of_le_right (Gamma_le_Gamma0 b)
      (Subgroup.relIndex_ne_zero_trans hne (by simp))

/-- **The index of `Γ₀` is multiplicative in the level.** For coprime `a` and `b`,
`[SL₂(ℤ) : Γ₀(a b)] = [SL₂(ℤ) : Γ₀(a)] · [SL₂(ℤ) : Γ₀(b)]`. -/
theorem Gamma0_index_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 (a * b)).index = (Gamma0 a).index * (Gamma0 b).index := by
  rw [Gamma0_mul_eq_inf_of_coprime hab, Subgroup.index_inf,
    Gamma0_relIndex_Gamma0_of_coprime hab]

/-- **The index of `Γ₀(N)`**, as a product over the prime factorization of the level:
`[SL₂(ℤ) : Γ₀(N)] = ∏_{pᵏ ∥ N} p^(k-1) (p + 1)` for `N ≠ 0`.

The proof is adapted from Mathlib's `Nat.totient_eq_prod_factorization`. -/
theorem Gamma0_index_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    (Gamma0 N).index = N.factorization.prod fun p k ↦ p ^ (k - 1) * (p + 1) := by
  rw [Nat.multiplicative_factorization (fun n ↦ (Gamma0 n).index)
    (fun _ _ ↦ Gamma0_index_mul_of_coprime) (by simp) hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  exact Gamma0_prime_power_index p (Nat.prime_of_mem_primeFactors hp) _
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

/-- **Dedekind's formula for the index of `Γ₀(N)`**:
`[SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1/p)`, with the denominators cleared.

At level zero both sides vanish, since `Γ₀(0)` has infinite index.
The proof is adapted from Mathlib's `Nat.totient_mul_prod_primeFactors`. -/
theorem Gamma0_index_mul_prod_primeFactors {N : ℕ} :
    (Gamma0 N).index * ∏ p ∈ N.primeFactors, p = N * ∏ p ∈ N.primeFactors, (p + 1) := by
  by_cases hN : N = 0
  · simp [hN]
  rw [Gamma0_index_eq_prod_factorization hN]
  conv_rhs => arg 1; rw [← Nat.prod_factorization_pow_eq_self hN]
  simp only [Nat.prod_primeFactors_prod_factorization, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr (M := ℕ) (N := ℕ) fun p hp ↦ ?_
  rw [Finsupp.mem_support_iff, ← pos_iff_ne_zero] at hp
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]

/-! ### Lattice and level properties of `IsCongruenceSubgroup` -/

/-- `SL(2, ℤ)` is a congruence subgroup. -/
@[simp]
theorem isCongruenceSubgroup_top : IsCongruenceSubgroup ⊤ :=
  Gamma_one_top ▸ Gamma_is_cong_sub 1

/-- The trivial subgroup of `SL(2, ℤ)` is not a congruence subgroup. -/
@[simp]
theorem not_isCongruenceSubgroup_bot : ¬ IsCongruenceSubgroup ⊥ :=
  fun h ↦ (isCongruenceSubgroup_trans _ _ bot_le h).finiteIndex.index_ne_zero Gamma0_zero_index

/-- `Γ(N)` is a congruence subgroup if and only if `N ≠ 0`. -/
@[simp]
theorem isCongruenceSubgroup_Gamma_iff {N : ℕ} :
    IsCongruenceSubgroup (Gamma N) ↔ N ≠ 0 :=
  ⟨fun h hN ↦ (isCongruenceSubgroup_trans _ _ (Gamma_le_Gamma0 0)
      (hN ▸ h)).finiteIndex.index_ne_zero Gamma0_zero_index,
    fun h ↦
      letI : NeZero N := ⟨h⟩
      Gamma_is_cong_sub N⟩

/-- `Γ₀(N)` is a congruence subgroup if and only if `N ≠ 0`. -/
@[simp]
theorem isCongruenceSubgroup_Gamma0_iff {N : ℕ} :
    IsCongruenceSubgroup (Gamma0 N) ↔ N ≠ 0 :=
  ⟨fun h hN ↦ (hN ▸ h).finiteIndex.index_ne_zero Gamma0_zero_index, fun h ↦
    letI : NeZero N := ⟨h⟩
    Gamma0_is_congruence N⟩

/-- `Γ₁(N)` is a congruence subgroup if and only if `N ≠ 0`. -/
@[simp]
theorem isCongruenceSubgroup_Gamma1_iff {N : ℕ} :
    IsCongruenceSubgroup (Gamma1 N) ↔ N ≠ 0 :=
  ⟨fun h hN ↦ (isCongruenceSubgroup_trans _ _ (Gamma1_le_Gamma0 0)
      (hN ▸ h)).finiteIndex.index_ne_zero Gamma0_zero_index,
    fun h ↦
      letI : NeZero N := ⟨h⟩
      Gamma1_is_congruence N⟩

/-- The intersection of two congruence subgroups is a congruence subgroup. -/
theorem IsCongruenceSubgroup.inf {Γ₁ Γ₂ : Subgroup SL(2, ℤ)}
    (h₁ : IsCongruenceSubgroup Γ₁) (h₂ : IsCongruenceSubgroup Γ₂) :
    IsCongruenceSubgroup (Γ₁ ⊓ Γ₂) := by
  obtain ⟨N₁, hN₁, hle₁⟩ := h₁
  obtain ⟨N₂, hN₂, hle₂⟩ := h₂
  exact ⟨Nat.lcm N₁ N₂, Nat.lcm_ne_zero hN₁ hN₂,
    Gamma_lcm_eq_inf N₁ N₂ ▸ inf_le_inf hle₁ hle₂⟩

/-- Adjoining `{±I}` to a congruence subgroup produces a congruence subgroup. -/
theorem IsCongruenceSubgroup.withCenter {Γ : Subgroup SL(2, ℤ)}
    (h : IsCongruenceSubgroup Γ) : IsCongruenceSubgroup Γ.withCenter :=
  isCongruenceSubgroup_trans _ _ Γ.le_withCenter h

/-- A subgroup of `SL(2, ℤ)` is a congruence subgroup if and only if its normal core is. -/
@[simp]
theorem isCongruenceSubgroup_normalCore_iff {Γ : Subgroup SL(2, ℤ)} :
    IsCongruenceSubgroup Γ.normalCore ↔ IsCongruenceSubgroup Γ :=
  ⟨isCongruenceSubgroup_trans _ _ Γ.normalCore_le, fun ⟨N, hN, hle⟩ ↦
    ⟨N, hN, Subgroup.normal_le_normalCore.mpr hle⟩⟩

/-- The intersection of all principal congruence subgroups `Γ(N)` (`N ≠ 0`) is trivial:
`SL(2, ℤ)` is residually finite with respect to principal congruence subgroups. -/
@[simp]
theorem iInf_Gamma_ne_zero_eq_bot : (⨅ (N : ℕ) (_ : N ≠ 0), Gamma N) = ⊥ := by
  refine eq_bot_iff.mpr fun γ hγ ↦ ?_
  rw [Subgroup.mem_bot]
  ext i j
  set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) i j - (if i = j then 1 else 0)
  have hmem : γ ∈ Gamma (d.natAbs + 1) :=
    Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hγ (d.natAbs + 1)) (Nat.succ_ne_zero _)
  rw [← ker_map_intCast_zmod] at hmem
  have hd0 : d = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((mem_ker_map_intCast_zmod_iff.mp hmem) i j)
      (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  have h1 : ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j = if i = j then 1 else 0 := by
    simp [Matrix.one_apply]
  linarith

/-- The intersection of `Γ₀(N)` over all `N ≠ 0` is `Γ₀(0)`. -/
@[simp]
theorem iInf_Gamma0_ne_zero_eq_Gamma0_zero : (⨅ (N : ℕ) (_ : N ≠ 0), Gamma0 N) = Gamma0 0 := by
  refine le_antisymm (fun γ hγ ↦ ?_) (le_iInf₂ fun N _ ↦ Gamma0_le_Gamma0_of_dvd (dvd_zero N))
  rw [mem_Gamma0_iff_dvd, Nat.cast_zero, zero_dvd_iff]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (mem_Gamma0_iff_dvd.mp
      (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hγ ((γ 1 0).natAbs + 1)) (Nat.succ_ne_zero _)))
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)

/-- The intersection of `Γ₁(N)` over all `N ≠ 0` is `Γ₁(0)`. -/
@[simp]
theorem iInf_Gamma1_ne_zero_eq_Gamma1_zero : (⨅ (N : ℕ) (_ : N ≠ 0), Gamma1 N) = Gamma1 0 := by
  refine le_antisymm (fun γ hγ ↦ ?_) (le_iInf₂ fun N _ ↦ Gamma1_le_Gamma1_of_dvd (dvd_zero N))
  rw [mem_Gamma1_iff_dvd_lowerRow, Nat.cast_zero, zero_dvd_iff, zero_dvd_iff]
  have h10 : γ 1 0 = 0 := by
    have h0 : γ ∈ Gamma0 0 := iInf_Gamma0_ne_zero_eq_Gamma0_zero ▸
      iInf₂_mono (fun N _ ↦ Gamma1_le_Gamma0 N) hγ
    simpa [mem_Gamma0_iff_dvd] using h0
  have h11 : γ 1 1 - 1 = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (mem_Gamma1_iff_dvd_lowerRow.mp
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hγ ((γ 1 1 - 1).natAbs + 1))
          (Nat.succ_ne_zero _))).2
      (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  exact ⟨h10, h11⟩

end CongruenceSubgroup

namespace TauCeti

/-- At level one, the real general-linear image of `Γ₁(1)` is the full modular group. -/
@[simp]
theorem Gamma1_one_map_eq_SL : (CongruenceSubgroup.Gamma1 1).map (mapGL ℝ) = 𝒮ℒ := by
  have h : CongruenceSubgroup.Gamma1 1 = ⊤ :=
    top_unique (CongruenceSubgroup.Gamma_one_top ▸ CongruenceSubgroup.Gamma_le_Gamma1 1)
  simp [h, MonoidHom.range_eq_map]

/-- Conjugation by `diag(-1, 1)` negates the off-diagonal entries, so it preserves `Γ₀(N)`. -/
lemma conjJ_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    conjJ γ ∈ CongruenceSubgroup.Gamma0 N := by
  simpa [CongruenceSubgroup.Gamma0_mem] using hγ

/-- Conjugation by `diag(-1, 1)` negates the off-diagonal entries, so it preserves `Γ₁(N)`. -/
lemma conjJ_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    conjJ γ ∈ CongruenceSubgroup.Gamma1 N := by
  simpa [CongruenceSubgroup.Gamma1_mem] using hγ

end TauCeti
