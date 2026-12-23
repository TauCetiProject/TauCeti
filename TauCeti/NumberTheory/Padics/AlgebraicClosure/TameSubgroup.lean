/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity

/-!
# The tame subgroup of `Gal(PadicAlgCl p / ℚ_[p])`

For `f : ℕ` and `ϖ : PadicAlgCl p`, `tameSubgroup f ϖ` is the subgroup of
`Gal(PadicAlgCl p / ℚ_[p])` fixing the `(p ^ f - 1)`-th roots of unity and `ϖ`: the Galois group
over `ℚ_p(μ_{p^f - 1}, ϖ)`. It is open for `f ≠ 0`. If `ϖ ^ e = p` for a divisor `e` of
`p ^ f - 1`, it is normal, and if moreover `p ∤ f`, its index is prime to `p`.

## Main results

* `TauCeti.PadicAlgCl.tameSubgroup`, `TauCeti.PadicAlgCl.mem_tameSubgroup`: the subgroup and its
  elements.
* `TauCeti.PadicAlgCl.isOpen_tameSubgroup`: it is open, for `f ≠ 0`.
* `TauCeti.PadicAlgCl.tameSubgroup_normal`: it is normal if `ϖ ^ e = p` and `e ∣ p ^ f - 1`.
* `TauCeti.PadicAlgCl.pow_mem_tameSubgroup`: under the same conditions, it contains
  `σ ^ (f * (p ^ f - 1))` for every `σ`.
* `TauCeti.PadicAlgCl.index_tameSubgroup_coprime`: if moreover `p ∤ f`, its index is prime to `p`.

## Provenance

Adapted from `New.Lift.exists_normal_fixer_index_coprime`
(`src/New/Congruences/Lifting/TameCharts.lean`) of leanprover-community/riemann-hypothesis at
commit `bc0e48a9c6`, which descends from grh-lean (https://github.com/lsernau/grh-lean), Apache 2.0,
Copyright 2026 Anthropic, PBC.
-/

public section

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- The subgroup of `Gal(PadicAlgCl p / ℚ_[p])` fixing the `(p ^ f - 1)`-th roots of unity and
`ϖ`. -/
noncomputable def tameSubgroup (f : ℕ) (ϖ : PadicAlgCl p) :
    Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
  fixingSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ({ζ | ζ ^ (p ^ f - 1) = 1} ∪ {ϖ})

/-- `tameSubgroup f ϖ` is the fixing subgroup of the `(p ^ f - 1)`-th roots of unity and `ϖ`. -/
theorem tameSubgroup_def (f : ℕ) (ϖ : PadicAlgCl p) :
    tameSubgroup f ϖ =
      fixingSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ({ζ | ζ ^ (p ^ f - 1) = 1} ∪ {ϖ}) :=
  (rfl)

/-- An automorphism lies in `tameSubgroup f ϖ` exactly when it fixes the `(p ^ f - 1)`-th roots of
unity and `ϖ`. -/
theorem mem_tameSubgroup {f : ℕ} {ϖ : PadicAlgCl p}
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} :
    σ ∈ tameSubgroup f ϖ ↔ (∀ ζ : PadicAlgCl p, ζ ^ (p ^ f - 1) = 1 → σ ζ = ζ) ∧ σ ϖ = ϖ := by
  rw [and_comm]
  simp [tameSubgroup_def, mem_fixingSubgroup_iff, AlgEquiv.smul_def, or_imp, forall_and]

/-- The subgroup `tameSubgroup f ϖ` is open, for `f ≠ 0`. -/
theorem isOpen_tameSubgroup {f : ℕ} (hf : f ≠ 0) (ϖ : PadicAlgCl p) :
    IsOpen (tameSubgroup f ϖ : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) := by
  classical
  have hN : 0 < p ^ f - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hf hp.out.one_lt)
  let S : Set (PadicAlgCl p) :=
    ((Polynomial.nthRoots (p ^ f - 1) (1 : PadicAlgCl p)).toFinset : Set (PadicAlgCl p)) ∪ {ϖ}
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_)
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin ℚ_[p] S))
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  refine mem_tameSubgroup.mpr ⟨fun ζ hζ ↦ hσ ζ (IntermediateField.subset_adjoin _ _ (Or.inl ?_)),
    hσ ϖ (IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_singleton ϖ)))⟩
  simp [Polynomial.mem_nthRoots hN, hζ]

/-- An element `ϖ` of `PadicAlgCl p` with `ϖ ^ e = p` is nonzero. -/
theorem ne_zero_of_pow_eq_prime {ϖ : PadicAlgCl p} {e : ℕ} (hϖ : ϖ ^ e = p) : ϖ ≠ 0 := by
  rintro rfl
  rcases eq_or_ne e 0 with rfl | he
  · rw [pow_zero] at hϖ
    exact hp.out.one_lt.ne (by exact_mod_cast hϖ)
  · rw [zero_pow he] at hϖ
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hϖ.symm

/-- If `ϖ ^ e = p` for a divisor `e` of `p ^ f - 1`, then `x / ϖ` is a `(p ^ f - 1)`-th root of
unity for every `x` with `x ^ e = p`. -/
theorem div_pow_prime_pow_sub_one_eq_one {f e : ℕ} (he : e ∣ p ^ f - 1) {ϖ x : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) (hx : x ^ e = p) : (x / ϖ) ^ (p ^ f - 1) = 1 := by
  obtain ⟨c, hc⟩ := he
  rw [hc, pow_mul, div_pow, hx, hϖ, div_self (by simp [hp.out.ne_zero]), one_pow]

/-- If `ϖ ^ e = p` for a divisor `e` of `p ^ f - 1`, the subgroup `tameSubgroup f ϖ` is normal. -/
theorem tameSubgroup_normal {f e : ℕ} (he : e ∣ p ^ f - 1) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : (tameSubgroup f ϖ).Normal := by
  -- An element of the subgroup fixes every `e`-th root `x` of `p`, as `x / ϖ` is a root of unity.
  have hroot {n : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hn : n ∈ tameSubgroup f ϖ)
      {x : PadicAlgCl p} (hx : x ^ e = p) : n x = x := by
    rw [mem_tameSubgroup] at hn
    have h1 := hn.1 _ (div_pow_prime_pow_sub_one_eq_one he hϖ hx)
    rw [map_div₀, hn.2] at h1
    exact (div_left_inj₀ (ne_zero_of_pow_eq_prime hϖ)).mp h1
  refine ⟨fun n hn g ↦ mem_tameSubgroup.mpr ⟨fun ζ hζ ↦ ?_, ?_⟩⟩
  · have h1 : (g⁻¹ ζ) ^ (p ^ f - 1) = 1 := by rw [← map_pow, hζ, map_one]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_tameSubgroup.mp hn).1 _ h1,
      AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  · have h1 : (g⁻¹ ϖ) ^ e = p := by rw [← map_pow, hϖ, map_natCast]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hroot hn h1, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]

/-- Let `ϖ ^ e = p` for a divisor `e` of `p ^ f - 1`. Then `σ ^ (f * (p ^ f - 1))` lies in
`tameSubgroup f ϖ` for every `σ ∈ Gal(PadicAlgCl p / ℚ_[p])`. -/
theorem pow_mem_tameSubgroup {f e : ℕ} (he : e ∣ p ^ f - 1) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    σ ^ (f * (p ^ f - 1)) ∈ tameSubgroup f ϖ := by
  rw [pow_mul]
  set h := σ ^ f
  have hfix {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ f - 1) = 1) : h ζ = ζ :=
    σ.pow_apply_eq_self_of_pow_prime_pow_sub_one_eq_one hζ
  -- `h` multiplies `ϖ` by the root of unity `c = h ϖ / ϖ`, which it fixes.
  have hq : (h ϖ / ϖ) ^ (p ^ f - 1) = 1 :=
    div_pow_prime_pow_sub_one_eq_one he hϖ (by rw [← map_pow, hϖ, map_natCast])
  have hϖc : h ϖ = ϖ * (h ϖ / ϖ) := by rw [mul_div_cancel₀ _ (ne_zero_of_pow_eq_prime hϖ)]
  refine mem_tameSubgroup.mpr ⟨fun ζ hζ ↦ ?_, ?_⟩
  · rw [AlgEquiv.coe_pow]
    exact Function.IsFixedPt.iterate (hfix hζ) _
  · rw [h.pow_apply_eq_mul_pow (hfix hq) hϖc, hq, mul_one]

/-- Let `f` be prime to `p` and `ϖ ^ e = p` for a divisor `e` of `p ^ f - 1`. Then the index of
`tameSubgroup f ϖ` is prime to `p`. -/
theorem index_tameSubgroup_coprime {f e : ℕ} (hpf : ¬p ∣ f) (he : e ∣ p ^ f - 1)
    {ϖ : PadicAlgCl p} (hϖ : ϖ ^ e = p) : (tameSubgroup f ϖ).index.Coprime p := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact hpf (dvd_zero p)
  have : IsGalois ℚ_[p] (PadicAlgCl p) := IsGalois.mk
  have : CompactSpace (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    (InfiniteGalois.continuousMulEquivToLimit ℚ_[p] (PadicAlgCl p)).toHomeomorph.symm.compactSpace
  have : Finite ((PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ⧸ tameSubgroup f ϖ) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_tameSubgroup hf ϖ)
  have : (tameSubgroup f ϖ).Normal := tameSubgroup_normal he hϖ
  -- The finite quotient is killed by `f * (p ^ f - 1)`, which is prime to `p`.
  have hpow (x : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ⧸ tameSubgroup f ϖ) :
      x ^ (f * (p ^ f - 1)) = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_mem_tameSubgroup he hϖ g
  have hpn : ¬p ∣ f * (p ^ f - 1) := fun h ↦ (hp.out.dvd_mul.mp h).elim hpf
    (hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero hf))
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, Subgroup.index_eq_card]
  exact Group.not_dvd_natCard_of_pow_eq_one hp.out hpn hpow

end TauCeti.PadicAlgCl
