/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.Topology.Algebra.Valued.RootsOfUnity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SeparableDegree
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Roots of unity of prime-to-`p` order in the algebraic closure of `ℚ_p`

Let `O = 𝒪[PadicAlgCl p]` be the valuation ring of the algebraic closure `PadicAlgCl p` of `ℚ_p`
and `κ = 𝓀[PadicAlgCl p]` its residue field. For `m` prime to `p`, reduction modulo the maximal
ideal identifies the `m`-th roots of unity of `PadicAlgCl p` with those of `κ`:

`μ_m(PadicAlgCl p) ≃* μ_m(κ)`.

This is the general `Valued.rootsOfUnityResidueEquiv`: `O` is henselian
(`PadicAlgCl.instHenselianLocalRingInteger`), and `m` is a unit of `O` because `κ` has
characteristic `p` (`IsLocalRing.isUnit_natCast_iff_not_dvd`).

Every `ℚ_p`-automorphism `σ` of `PadicAlgCl p` preserves the spectral norm (`AlgEquiv.norm_apply`),
so it induces an automorphism of `κ` fixing `𝔽_p = ZMod p`. On roots of unity of order dividing
`p ^ k - 1` (and hence on all prime-to-`p` roots of unity, by Euler's theorem), `σ` therefore acts
as a power of Frobenius `ζ ↦ ζ ^ p ^ j` (`exists_algEquiv_apply_eq_pow_prime_pow`), which bounds
the degree of `ζ` over `ℚ_p` by `k` (`natDegree_minpoly_le_of_pow_prime_pow_sub_one`).

## Main definitions and results

* `TauCeti.PadicAlgCl.rootsOfUnityResidueEquiv`: reduction `μ_m(PadicAlgCl p) ≃* μ_m(κ)` for `m`
  prime to `p`.
* `TauCeti.PadicAlgCl.exists_algEquiv_apply_eq_pow_prime_pow_of_pow_eq_one`: if
  `ζ ^ (p ^ k - 1) = 1` with `k ≠ 0`, every `σ ∈ Gal(ℚ̄_p / ℚ_p)` sends `ζ` to `ζ ^ p ^ j` for
  some `j < k`.
* `TauCeti.PadicAlgCl.exists_algEquiv_apply_eq_pow_prime_pow`: if `ζ ^ m = 1` with `¬ p ∣ m`,
  every `σ ∈ Gal(ℚ̄_p / ℚ_p)` sends `ζ` to `ζ ^ p ^ j` for some `j : ℕ`.
* `TauCeti.PadicAlgCl.natDegree_minpoly_le_of_pow_prime_pow_sub_one`: if `ζ ^ (p ^ k - 1) = 1` with
  `k ≠ 0`, then `(minpoly ℚ_[p] ζ).natDegree ≤ k`.

## Provenance

The Frobenius-action and degree-bound statements are adapted from `New.exists_apply_eq_pow` in
`grh/src/Lib/ClassField/Places/TameInertia.lean` and `New.Selmer.natDegree_minpoly_le_of_pow_eq_one`
in `grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), proved directly via `rootsOfUnityResidueEquiv` and Frobenius
invariance in `𝓀[PadicAlgCl p]`.
-/

public section

noncomputable section

open IsLocalRing Polynomial Valued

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

/-- In a field `K` of prime characteristic `p`, an element satisfying `c ^ p = c` lies in the
prime subfield `ZMod p`. -/
private theorem mem_range_algebraMap_zmod_of_pow_eq_self {K : Type*} [Field K]
    [Algebra (ZMod p) K] {c : K} (hc : c ^ p = c) :
    c ∈ Set.range (algebraMap (ZMod p) K) := by
  classical
  have hne : (X ^ p - X : K[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun q : K[X] ↦ q.coeff p) h0
    simp [coeff_X, (Fact.out : p.Prime).ne_one.symm] at this
  have hsub : (Finset.univ.image (algebraMap (ZMod p) K)).val ≤ (X ^ p - X : K[X]).roots := by
    refine (Multiset.le_iff_subset (Finset.nodup _)).mpr fun a ha ↦ ?_
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨b, -, rfl⟩ := ha
    rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hcard : (Finset.univ.image (algebraMap (ZMod p) K)).val.card = p := by
    rw [Finset.card_val, Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ,
      ZMod.card]
  have hdeg : (X ^ p - X : K[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [(Fact.out : p.Prime).one_lt]
  have hle : (X ^ p - X : K[X]).roots.card ≤ p := (card_roots' (X ^ p - X : K[X])).trans_eq hdeg
  have heq : (X ^ p - X : K[X]).roots = (Finset.univ.image (algebraMap (ZMod p) K)).val :=
    (Multiset.eq_of_le_of_card_le hsub (hle.trans_eq hcard.symm)).symm
  have hmem : c ∈ (X ^ p - X : K[X]).roots := by
    rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, hc, sub_self]
  rw [heq, Finset.mem_val, Finset.mem_image] at hmem
  obtain ⟨b, -, rfl⟩ := hmem
  exact ⟨b, rfl⟩

/-- Any ring automorphism of a field of prime characteristic `p` sends an element `z` with
`z ^ p ^ k = z` (`k ≠ 0`) to `z ^ p ^ j` for some `j < k`. -/
private theorem exists_ringEquiv_apply_eq_pow_prime_pow {K : Type*} [Field K] [CharP K p]
    [Algebra (ZMod p) K] {k : ℕ} (hk : k ≠ 0) {z : K} (hz : z ^ p ^ k = z)
    (τ : K ≃+* K) : ∃ j < k, τ z = z ^ p ^ j := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have : NeZero k := ⟨hk⟩
  let g : K[X] := ∏ j : Fin k, (X - C (z ^ p ^ j.val))
  have hg_frob : g.map (frobenius K p) = g := by
    simp only [g, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      frobenius_def]
    let e : Fin k ≃ Fin k := Equiv.addRight (⟨1 % k, Nat.mod_lt 1 hk_pos⟩ : Fin k)
    refine Finset.prod_equiv e (by simp) fun j _ ↦ ?_
    congr 2
    rw [← pow_mul, ← pow_succ]
    by_cases hj : j.val + 1 < k
    · have hej : (e j).val = j.val + 1 := by
        change (j + ⟨1 % k, Nat.mod_lt 1 hk_pos⟩).val = j.val + 1
        rw [Fin.val_add]
        simp only [Nat.add_mod_mod, Nat.mod_eq_of_lt hj]
      rw [hej]
    · have hj_eq : j.val + 1 = k := by omega
      have hej : (e j).val = 0 := by
        change (j + ⟨1 % k, Nat.mod_lt 1 hk_pos⟩).val = 0
        rw [Fin.val_add]
        simp only [Nat.add_mod_mod, hj_eq, Nat.mod_self]
      rw [hj_eq, hej, hz, pow_zero, pow_one]
  have hg_zmod : ∀ n : ℕ, g.coeff n ∈ Set.range (algebraMap (ZMod p) K) := fun n ↦ by
    refine mem_range_algebraMap_zmod_of_pow_eq_self (p := p) ?_
    have := congrArg (fun q : K[X] ↦ q.coeff n) hg_frob
    simpa [Polynomial.coeff_map, frobenius_def] using this
  have hg_map : g.map τ.toRingHom = g := by
    ext n
    obtain ⟨c, hc⟩ := hg_zmod n
    rw [Polynomial.coeff_map, ← hc]
    have hτ : τ.toRingHom.comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K :=
      Subsingleton.elim _ _
    exact RingHom.congr_fun hτ c
  have hz_root : g.eval z = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk_pos⟩) (by simp)
  have hτz_root : g.eval (τ z) = 0 := by
    have := Polynomial.eval_map_apply τ.toRingHom z (p := g)
    rw [hg_map, hz_root, map_zero] at this
    exact this
  rw [eval_prod, Finset.prod_eq_zero_iff] at hτz_root
  obtain ⟨j, -, hj⟩ := hτz_root
  exact ⟨j.val, j.isLt, sub_eq_zero.mp (by simpa using hj)⟩

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` sends a `(p ^ k - 1)`-th root of unity (`k ≠ 0`)
to its `p ^ j`-th power for some `j < k`. -/
theorem exists_algEquiv_apply_eq_pow_prime_pow_of_pow_eq_one {k : ℕ} (hk : k ≠ 0)
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j < k, σ ζ = ζ ^ p ^ j := by
  have hm : ¬ p ∣ p ^ k - 1 := by
    intro hdvd
    have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    have h1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp <| by
      rw [Nat.sub_add_cancel hp1]
      exact dvd_pow_self p hk
    exact (Fact.out : p.Prime).not_dvd_one h1
  have hm_pos : 0 < p ^ k - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hk)
  have : NeZero (p ^ k - 1) := ⟨hm_pos.ne'⟩
  -- Restrict `σ` to the valuation ring `𝒪[PadicAlgCl p]` and pass to its residue field.
  let σO : 𝒪[PadicAlgCl p] ≃+* 𝒪[PadicAlgCl p] :=
    { toFun := fun x ↦ ⟨σ x, Valued.integer.mem_iff.2 (by simpa using Valued.integer.norm_le_one x)⟩
      invFun := fun x ↦ ⟨σ.symm x, Valued.integer.mem_iff.2
        (by simpa using Valued.integer.norm_le_one x)⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply (x : PadicAlgCl p))
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply (x : PadicAlgCl p))
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ (x : PadicAlgCl p) (y : PadicAlgCl p))
      map_add' := fun x y ↦ Subtype.ext (map_add σ (x : PadicAlgCl p) (y : PadicAlgCl p)) }
  let τ : 𝓀[PadicAlgCl p] ≃+* 𝓀[PadicAlgCl p] := IsLocalRing.ResidueField.mapEquiv σO
  have hζ_norm : ‖ζ‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k - 1, hm_pos, hζ⟩).norm_eq_one
  let ζO : 𝒪[PadicAlgCl p] := ⟨ζ, Valued.integer.mem_iff.2 hζ_norm.le⟩
  let u : rootsOfUnity (p ^ k - 1) (PadicAlgCl p) :=
    ⟨Units.mk0 ζ (norm_ne_zero_iff.mp (by simp [hζ_norm])), by
      ext; simpa using hζ⟩
  have hres_frob : (residue 𝒪[PadicAlgCl p] ζO) ^ p ^ k = residue 𝒪[PadicAlgCl p] ζO := by
    have hpow : ζO ^ (p ^ k - 1) = 1 := Subtype.ext hζ
    rw [← map_pow, ← Nat.sub_add_cancel (Nat.one_le_pow k p (Fact.out : p.Prime).pos), pow_succ,
      hpow, one_mul]
  obtain ⟨j, hj, hτ⟩ := exists_ringEquiv_apply_eq_pow_prime_pow (p := p) hk hres_frob τ
  refine ⟨j, hj, ?_⟩
  let uσ : rootsOfUnity (p ^ k - 1) (PadicAlgCl p) :=
    ⟨Units.mk0 (σ ζ) (norm_ne_zero_iff.mp (by simp [hζ_norm])), by
      ext; simpa [← map_pow] using congrArg σ hζ⟩
  have h_eq : rootsOfUnityResidueEquiv (p := p) hm uσ =
      rootsOfUnityResidueEquiv (p := p) hm (u ^ p ^ j) := by
    ext
    rw [rootsOfUnityResidueEquiv,
      Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq _ uσ (x := σO ζO) rfl,
      map_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
      Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq _ u (x := ζO) rfl]
    simpa [τ, IsLocalRing.ResidueField.mapEquiv, IsLocalRing.ResidueField.map_residue] using hτ
  have hu := (rootsOfUnityResidueEquiv (p := p) hm).injective h_eq
  simpa [u, uσ] using congrArg (fun w : rootsOfUnity (p ^ k - 1) (PadicAlgCl p) ↦
    ((w : (PadicAlgCl p)ˣ) : PadicAlgCl p)) hu

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` sends a prime-to-`p` root of unity `ζ` to
`ζ ^ p ^ j` for some `j : ℕ`. -/
theorem exists_algEquiv_apply_eq_pow_prime_pow (hm : ¬ p ∣ m) {ζ : PadicAlgCl p}
    (hζ : ζ ^ m = 1) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j : ℕ, σ ζ = ζ ^ p ^ j := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (h0 ▸ dvd_zero p)
  have hcop : Nat.Coprime p m := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm
  have htot_ne : m.totient ≠ 0 := (Nat.totient_pos.mpr hm_pos).ne'
  have hdvd : m ∣ p ^ m.totient - 1 := by
    have hmod := Nat.ModEq.pow_totient hcop
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).mp hmod.symm
  obtain ⟨q, hq⟩ := hdvd
  have hζ' : ζ ^ (p ^ m.totient - 1) = 1 := by rw [hq, pow_mul, hζ, one_pow]
  obtain ⟨j, -, hj⟩ := exists_algEquiv_apply_eq_pow_prime_pow_of_pow_eq_one htot_ne hζ' σ
  exact ⟨j, hj⟩

/-- An element `ζ` of `PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` (`k ≠ 0`) has minimal polynomial
of degree at most `k` over `ℚ_p`. -/
theorem natDegree_minpoly_le_of_pow_prime_pow_sub_one {k : ℕ} (hk : k ≠ 0) {ζ : PadicAlgCl p}
    (hζ : ζ ^ (p ^ k - 1) = 1) : (minpoly ℚ_[p] ζ).natDegree ≤ k := by
  have h_roots : (minpoly ℚ_[p] ζ).rootSet (PadicAlgCl p) ⊆
      Set.range fun j : Fin k ↦ ζ ^ p ^ j.val := by
    intro y hy
    obtain ⟨σ, rfl⟩ : ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ζ = y :=
      minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic ζ)
        (aeval_eq_zero_of_mem_rootSet hy)
    obtain ⟨j, hj, hσ⟩ := exists_algEquiv_apply_eq_pow_prime_pow_of_pow_eq_one hk hζ σ
    exact ⟨⟨j, hj⟩, hσ.symm⟩
  calc (minpoly ℚ_[p] ζ).natDegree
      = ((minpoly ℚ_[p] ζ).rootSet (PadicAlgCl p)).ncard := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
            card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable _ ζ) (IsAlgClosed.splits _)]
    _ ≤ (Set.range fun j : Fin k ↦ ζ ^ p ^ j.val).ncard := Set.ncard_le_ncard h_roots
    _ ≤ k := by
          simpa [Nat.card_coe_set_eq] using Finite.card_range_le fun j : Fin k ↦ ζ ^ p ^ j.val

end TauCeti.PadicAlgCl
