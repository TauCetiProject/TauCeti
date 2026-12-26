/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal

import TauCeti.Algebra.Group.Pow
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Unramified extensions of `ℚ_p` inside `PadicAlgCl p`

This file collects metric properties of the unramified extensions of `ℚ_p` and of their union
`ℚ_p^{ur}`, for the norm of the algebraic closure `PadicAlgCl p`. The integers of an unramified
extension `K` have a basis of powers of a root of unity of order prime to `p`, whose conjugates are
distinct modulo the maximal ideal. Hence the trace pairing of `K / ℚ_p` is perfect on integers, `p`
generates the maximal ideal, and every integral element is a `p`-th power modulo `p`.

The trace pairing and the bound for the normalized trace in
`TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace` give Tate's theorem over `ℚ_p^{ur}`
(`TauCeti.NumberTheory.Padics.Complex.Unramified.TateTwist`). The approximate `p`-th roots show that
the Frobenius is surjective modulo `p` on the integers of the completion of `ℚ_p^{ur}`
(`TauCeti.NumberTheory.Padics.Complex.Unramified.FixedPoints`).

## Main results

* `PadicAlgCl.exists_norm_mul_normalizedTrace_mul_eq`: the trace pairing of an unramified
  extension of `ℚ_p` is perfect.
* `PadicAlgCl.norm_le_inv_of_mem_unramifiedExtension`: an element of norm less than one of an
  unramified extension of `ℚ_p` has norm at most `p⁻¹`.
* `PadicAlgCl.exists_norm_sub_pow_le`: integral elements of `ℚ_p^{ur}` are `p`-th powers modulo `p`.

## References

* J.-P. Serre, *Local fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter III, §5.
-/

public section

open Algebra IntermediateField TauCeti

namespace PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

local notation "U" => maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)

/-- **The trace pairing of an unramified extension is perfect.** Let `K` be the unramified extension
of `ℚ_p` of degree `f ≠ 0`. For every `x ∈ K` some `a ∈ K` of norm at most one satisfies
`‖Tr(x a)‖ = ‖x‖`, where `Tr = f T` is the trace of `K / ℚ_p`, for the normalized trace `T`. -/
theorem exists_norm_mul_normalizedTrace_mul_eq {f : ℕ} (hf : f ≠ 0) {x : PadicAlgCl p}
    (hx : x ∈ TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) f) :
    ∃ a ∈ TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) f, ‖a‖ ≤ 1 ∧
      ‖(f : ℚ_[p]) * normalizedTrace ℚ_[p] (PadicAlgCl p) (x * a)‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, zero_mem _, by simp⟩
  set K := TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) f
  obtain ⟨ζ, hζ⟩ :=
    TauCeti.exists_isPrimitiveRoot_natCard_pow_sub_one (K := ℚ_[p]) (PadicAlgCl p) hf
  have hK : K = ℚ_[p]⟮ζ⟯ := TauCeti.unramifiedExtension_eq_adjoin_simple hf hζ
  have hζK : ζ ∈ K := hK ▸ mem_adjoin_simple_self _ _
  rw [Padic.natCard_residueField] at hζ
  have hn : ¬p ∣ p ^ f - 1 :=
    hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero hf)
  have hn0 : p ^ f - 1 ≠ 0 := fun h ↦ hn (h ▸ dvd_zero p)
  have hroot {z : PadicAlgCl p} (hz : z ^ (p ^ f - 1) = 1) : ‖z‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hn0, hz⟩).norm_eq_one
  -- The conjugates of `ζ` are distinct roots of unity of order prime to `p`.
  let u (σ : Gal(K/ℚ_[p])) : PadicAlgCl p := σ ⟨ζ, hζK⟩
  have hu1 (σ) : u σ ^ (p ^ f - 1) = 1 := by
    have h : (⟨ζ, hζK⟩ : K) ^ (p ^ f - 1) = 1 := Subtype.ext hζ.pow_eq_one
    rw [← SubmonoidClass.coe_pow, ← map_pow, h, map_one, OneMemClass.coe_one]
  have hinj : Function.Injective u := by
    refine fun σ τ h ↦ AlgEquiv.coe_toAlgHom_injective (algHom_ext_of_eq_adjoin _ hK ?_)
    rintro _ rfl
    exact Subtype.ext h
  -- The conjugates of `x` have the norm of `x`.
  have hσx (σ : Gal(K/ℚ_[p])) : ‖(σ ⟨x, hx⟩ : PadicAlgCl p) / x‖ = 1 := by
    have h : σ.liftNormal (PadicAlgCl p) x = (σ ⟨x, hx⟩ : PadicAlgCl p) :=
      σ.liftNormal_commutes (PadicAlgCl p) ⟨x, hx⟩
    rw [← h, norm_div, AlgEquiv.norm_apply, div_self (norm_ne_zero_iff.mpr hx0)]
  obtain ⟨k, hk⟩ := IsUltrametricDist.exists_norm_sum_mul_pow_eq_one hσx
    (fun σ ↦ (hroot (hu1 σ)).le) fun σ τ h ↦ not_lt.mp fun hlt ↦ h <| hinj <|
      TauCeti.PadicAlgCl.eq_of_pow_eq_one_of_norm_sub_lt_one hn (hu1 σ) (hu1 τ) hlt
  refine ⟨ζ ^ k, pow_mem hζK k, by rw [norm_pow, hroot hζ.pow_eq_one, one_pow], ?_⟩
  have h : (f : ℚ_[p]) * normalizedTrace ℚ_[p] (PadicAlgCl p) (x * ζ ^ k) =
      Algebra.trace ℚ_[p] K (⟨x, hx⟩ * ⟨ζ, hζK⟩ ^ k) := by
    have := normalizedTrace_intermediateField ℚ_[p] (PadicAlgCl p) (⟨x, hx⟩ * ⟨ζ, hζK⟩ ^ k : K)
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
    rw [this, normalizedTrace_eq_of_finiteDimensional_apply,
      TauCeti.finrank_unramifiedExtension hf, smul_eq_mul,
      mul_inv_cancel_left₀ (by exact_mod_cast hf)]
  have hsum : algebraMap ℚ_[p] (PadicAlgCl p) (Algebra.trace ℚ_[p] K (⟨x, hx⟩ * ⟨ζ, hζK⟩ ^ k)) =
      x * ∑ σ, (σ ⟨x, hx⟩ : PadicAlgCl p) / x * u σ ^ k := by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p), trace_eq_sum_automorphisms, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, map_pow, map_mul, map_pow, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, ← mul_assoc, mul_div_cancel₀ _ hx0]
  rw [h, ← PadicAlgCl.norm_extends, hsum, norm_mul, hk, mul_one]

/-- **`p` is a uniformizer of `ℚ_p^{ur}`.** An element of an unramified extension of `ℚ_p` of norm
less than one has norm at most `‖p‖ = p⁻¹`. -/
theorem norm_le_inv_of_mem_unramifiedExtension {f : ℕ} {x : PadicAlgCl p}
    (hx : x ∈ TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) f) (hx1 : ‖x‖ < 1) :
    ‖x‖ ≤ (p : ℝ)⁻¹ := by
  -- For `f = 0` the unramified extension is `ℚ_p`, the one of degree `1`.
  obtain ⟨g, hg, hx⟩ : ∃ g ≠ 0, x ∈ TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) g := by
    rcases eq_or_ne f 0 with rfl | hf
    · rw [TauCeti.unramifiedExtension_zero] at hx
      exact ⟨1, one_ne_zero, (bot_le : ⊥ ≤ TauCeti.unramifiedExtension _ _ 1) hx⟩
    · exact ⟨f, hf, hx⟩
  obtain ⟨a, -, -, h⟩ := exists_norm_mul_normalizedTrace_mul_eq hg hx
  rw [← h] at hx1 ⊢
  rw [← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero]
  exact hx1

/-- **Approximate `p`-th roots in `ℚ_p^{ur}`.** Every integral element of `ℚ_p^{ur}` is congruent
modulo `p` to the `p`-th power of an integral element. Indeed it is congruent to `0` or to a root of
unity of order prime to `p`, and `p` generates the maximal ideal of the integers of `ℚ_p^{ur}`. -/
theorem exists_norm_sub_pow_le {u : PadicAlgCl p} (hu : u ∈ U) (hu1 : ‖u‖ ≤ 1) :
    ∃ y ∈ U, ‖y‖ ≤ 1 ∧ ‖u - y ^ p‖ ≤ (p : ℝ)⁻¹ := by
  have key {v : PadicAlgCl p} (hv : v ∈ U) (hv1 : ‖v‖ < 1) : ‖v‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨f, -, hv⟩ := mem_maximalUnramifiedExtension_iff.mp hv
    exact norm_le_inv_of_mem_unramifiedExtension hv hv1
  rcases hu1.lt_or_eq with hu1 | hu1
  · exact ⟨0, zero_mem _, by simp, by simpa [hp.out.ne_zero] using key hu hu1⟩
  obtain ⟨m, ζ, hm, hζ, hζ1, hlt⟩ :=
    TauCeti.PadicAlgCl.exists_rootOfUnity_norm_sub_lt_one one_ne_zero hu1
  rw [pow_one] at hζ
  have hζU : ζ ∈ U := mem_maximalUnramifiedExtension_of_pow_natCard_pow_sub_one_eq_one hm
    (by rwa [Padic.natCard_residueField])
  refine ⟨ζ ^ p ^ (m - 1), pow_mem hζU _, by rw [norm_pow, hζ1, one_pow], ?_⟩
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm),
    pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero m hp.out.ne_zero) hζ]
  exact key (sub_mem hu hζU) hlt

end PadicAlgCl
