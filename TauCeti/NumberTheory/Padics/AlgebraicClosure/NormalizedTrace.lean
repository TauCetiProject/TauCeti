/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.LocalField.Unramified.Existence

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.NumberTheory.Padics.NormedAlgebra
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.RootsOfUnity.Ultrametric
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Tate's bound for the normalized trace on `ℚ_p(μ_{p^∞})`

Let `T = Algebra.normalizedTrace ℚ_[p] (PadicAlgCl p)` be the normalized trace from the algebraic
closure of `ℚ_p` to `ℚ_p`: on a finite extension `L` of `ℚ_p` it is `[L : ℚ_p]⁻¹ Tr_{L/ℚ_p}`.
On the full cyclotomic extension `ℚ_p(μ_{p^∞}) = TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)`
it is bounded: `‖T z‖ ≤ p ‖z‖`. This is the first case of Tate's normalized traces `R_n`, the
retraction `R_0` of the cyclotomic tower of `ℚ_p` onto its base. It is the analytic input of
Tate's theorem that `ℂ_p` has no nonzero invariants in a nonzero Tate twist.

The proof is elementary. The normalized trace of a root of unity of `p`-power order has norm at
most one: it is `1` for `ζ = 1`, `-(p - 1)⁻¹` in order `p`, and `0` in higher order, read off
from the cyclotomic polynomial, which is the minimal polynomial over `ℚ_p`. An element `z` of
`ℚ_p(μ_{p^{n+1}})` is a `ℚ_p`-combination `∑ aᵢ πⁱ` of the powers below `e = φ(p^{n+1})` of the
uniformizer `π = ζ - 1`. Since `‖π‖ ^ e = ‖p‖`, the nonzero terms have distinct norms, so each is
at most `‖z‖`, and `‖aᵢ‖ ≤ p ‖aᵢ πⁱ‖ ≤ p ‖z‖`. Expanding `πⁱ` binomially, `‖T πⁱ‖ ≤ 1`.

## Main results

* `PadicAlgCl.norm_normalizedTrace_le_one_of_pow_eq_one`: the normalized trace of a root of unity
  of `p`-power order has norm at most one.
* `PadicAlgCl.norm_normalizedTrace_le`: Tate's bound `‖T z‖ ≤ p ‖z‖` on `ℚ_p(μ_{p^∞})`.
* `PadicAlgCl.norm_finrank_mul_normalizedTrace_le`: the bound `‖[K : ℚ_p] T x‖ ≤ p ‖x‖` on
  `K(μ_{p^∞})`, for `K` finite Galois over `ℚ_p`.
* `PadicAlgCl.exists_norm_mul_normalizedTrace_mul_eq`: the trace pairing of an unramified
  extension of `ℚ_p` is perfect.
* `PadicAlgCl.norm_le_inv_of_mem_unramifiedExtension`: an element of norm less than one of an
  unramified extension of `ℚ_p` has norm at most `p⁻¹`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §1.4 and §4.3.

The bound and its proof through the expansion in powers of `ζ - 1` are adapted from
`New.Period.exists_norm_normalizedTrace_le` in `src/Lib/PadicHodge/TateSen.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which proves
the bound with an inexplicit constant.
-/

public section

open Polynomial Algebra IntermediateField

namespace PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- The normalized trace to `ℚ_p` of a root of unity of `p`-power order has norm at most one: it
is `1` at `1`, `-(p - 1)⁻¹` on a root of order `p`, and `0` on a root of higher order. -/
theorem norm_normalizedTrace_le_one_of_pow_eq_one {ζ : PadicAlgCl p} {n : ℕ}
    (hζ : ζ ^ p ^ n = 1) : ‖normalizedTrace ℚ_[p] (PadicAlgCl p) ζ‖ ≤ 1 := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hζ)
  have hprim : IsPrimitiveRoot ζ (p ^ k) := hk ▸ IsPrimitiveRoot.orderOf ζ
  rcases k with _ | m
  · rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hprim
    subst hprim
    have h1 : normalizedTrace ℚ_[p] (PadicAlgCl p) 1 = 1 := by
      simpa using normalizedTrace_algebraMap_apply ℚ_[p] ℚ_[p] (PadicAlgCl p) 1
    simp [h1]
  rw [normalizedTrace_minpoly, ← hprim.minpoly_eq_cyclotomic_of_irreducible
    (TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p _), nextCoeff_cyclotomic_prime_pow p,
    natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]
  split_ifs with hm
  · subst hm
    have hcop : p.Coprime (p - 1) :=
      (Nat.coprime_self_sub_right hp.out.one_le).mpr (Nat.coprime_one_right _)
    simp [Padic.norm_natCast_eq_one_iff.mpr hcop]
  · simp

/-- The normalized traces of the powers of `ζ - 1`, for a root of unity `ζ` of `p`-power order,
have norm at most one: by the binomial theorem, `(ζ - 1) ^ i` is an integral combination of powers
of `ζ`. -/
theorem norm_normalizedTrace_sub_one_pow_le_one {ζ : PadicAlgCl p} {n : ℕ} (hζ : ζ ^ p ^ n = 1)
    (i : ℕ) : ‖normalizedTrace ℚ_[p] (PadicAlgCl p) ((ζ - 1) ^ i)‖ ≤ 1 := by
  rw [sub_pow, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  have hj : (ζ ^ j) ^ p ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h_eq : (-1) ^ (j + i) * ζ ^ j * 1 ^ (i - j) * (i.choose j : PadicAlgCl p) =
      ((((-1) ^ (j + i) * i.choose j : ℤ) : ℚ_[p]) • ζ ^ j) := by
    rw [Algebra.smul_def]; push_cast; ring
  rw [h_eq, map_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (norm_normalizedTrace_le_one_of_pow_eq_one hj)

/-- An element of `ℚ_p(μ_{p^{n+1}})` is a `ℚ_p`-combination of the powers `(ζ - 1) ^ i` with `i`
below `φ(p ^ (n + 1))`, for a primitive root `ζ` of order `p ^ (n + 1)`: the monic polynomial
`Φ(X + 1)` of that degree kills `ζ - 1`, and `ζ - 1` generates the field. -/
private theorem exists_sum_smul_sub_one_pow_eq {n : ℕ} {ζ z : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hz : z ∈ IntermediateField.adjoin ℚ_[p] {y : PadicAlgCl p | y ^ p ^ (n + 1) = 1}) :
    ∃ a : ℕ → ℚ_[p], ∑ i ∈ Finset.range (p ^ (n + 1)).totient, a i • (ζ - 1) ^ i = z := by
  classical
  have hζmem : ζ ∈ ℚ_[p]⟮ζ - 1⟯ := by
    simpa using add_mem (mem_adjoin_simple_self ℚ_[p] (ζ - 1)) (one_mem ℚ_[p]⟮ζ - 1⟯)
  have h_mem : z ∈ ℚ_[p]⟮ζ - 1⟯ := by
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    intro y (hy : y ^ p ^ (n + 1) = 1)
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
    exact pow_mem hζmem k
  have hf : ((cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + C 1)).Monic :=
    (cyclotomic.monic _ ℚ_[p]).comp_X_add_C 1
  have hroot : aeval (ζ - 1) ((cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + C 1)) = 0 := by
    rw [aeval_comp, hζ.minpoly_eq_cyclotomic_of_irreducible
      (TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p _)]
    simp
  have h_span := Submodule.span_range_natDegree_eq_adjoin hf hroot
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic] at h_span
  rw [← Submodule.mem_span_image_finset_iff_exists_fun', ← Finset.coe_image, h_span,
    Subalgebra.mem_toSubmodule, ← adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
  exact h_mem

/-- **Tate's bound for the normalized trace.** On the full cyclotomic extension `ℚ_p(μ_{p^∞})`,
the normalized trace to `ℚ_p` satisfies `‖T z‖ ≤ p ‖z‖`. -/
theorem norm_normalizedTrace_le {z : PadicAlgCl p}
    (hz : z ∈ TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)) :
    ‖normalizedTrace ℚ_[p] (PadicAlgCl p) z‖ ≤ p * ‖z‖ := by
  classical
  obtain ⟨n, hn⟩ := TauCeti.mem_cyclotomicTower_iff.mp hz
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  obtain ⟨a, rfl⟩ := exists_sum_smul_sub_one_pow_eq hζ
    (TauCeti.monotone_adjoin_pow_eq_one p ℚ_[p] (PadicAlgCl p) n.le_succ hn)
  set e := (p ^ (n + 1)).totient
  -- `π = ζ - 1` has `‖π‖ ^ e = p⁻¹`.
  have hπe : ‖ζ - 1‖ ^ e = (p : ℝ)⁻¹ := by
    rw [hζ.norm'_sub_one_pow_totient_prime_pow, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      PadicAlgCl.norm_extends, Padic.norm_p]
  have hπ1 : ‖ζ - 1‖ < 1 := by
    by_contra! h
    have := one_le_pow₀ (n := e) h
    rw [hπe] at this
    exact absurd this (not_le.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
  rw [← Finset.sum_filter_ne_zero, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  have hie : i ≤ e := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
  calc ‖normalizedTrace ℚ_[p] (PadicAlgCl p) (a i • (ζ - 1) ^ i)‖ ≤ ‖a i‖ := by
        rw [map_smul, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_normalizedTrace_sub_one_pow_le_one hζ.pow_eq_one i)
    _ = p * (‖a i‖ * ‖ζ - 1‖ ^ e) := by
        rw [hπe, mul_left_comm, mul_inv_cancel₀ (by exact_mod_cast hp.out.ne_zero), mul_one]
    _ ≤ p * ‖a i • (ζ - 1) ^ i‖ := by
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg _) hπ1.le hie) (norm_nonneg _)) (by positivity)
    _ ≤ p * ‖∑ j ∈ Finset.range e with a j • (ζ - 1) ^ j ≠ 0, a j • (ζ - 1) ^ j‖ := by
        gcongr
        rw [IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩
          (TauCeti.pairwise_norm_smul_pow_ne hπe fun j hj ↦ ?_)]
        · exact Finset.le_sup' (fun j ↦ ‖a j • (ζ - 1) ^ j‖) hi
        obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
        exact ⟨Finset.mem_range.mp hj, fun h0 ↦ hj0 (by simp [h0])⟩

/-- **Tate's bound over a finite Galois extension.** Let `K` be a finite Galois extension of `ℚ_p`
inside `PadicAlgCl p`. On `K(μ_{p^∞})`, the normalized trace `T` to `ℚ_p` satisfies
`‖[K : ℚ_p] T x‖ ≤ p ‖x‖`: up to an integer factor, `[K : ℚ_p] T x` is the normalized trace of the
trace of `x` to `ℚ_p(μ_{p^∞})`. -/
theorem norm_finrank_mul_normalizedTrace_le {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] [IsGalois ℚ_[p] K] {x : PadicAlgCl p}
    (hx : x ∈ K ⊔ TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)) :
    ‖(Module.finrank ℚ_[p] K : ℚ_[p]) * normalizedTrace ℚ_[p] (PadicAlgCl p) x‖ ≤ p * ‖x‖ := by
  set F := TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)
  let N := K ⊔ F
  let A : IntermediateField ℚ_[p] N := K.restrict le_sup_left
  let B : IntermediateField ℚ_[p] N := F.restrict le_sup_right
  have hAB : A ⊔ B = ⊤ := by
    rw [← lift_inj, lift_top, lift_sup, lift_restrict le_sup_left, lift_restrict le_sup_right]
  let e : K ≃ₐ[ℚ_[p]] A := restrictAlgEquiv le_sup_left
  have : IsGalois ℚ_[p] A := IsGalois.of_algEquiv e
  have : FiniteDimensional ℚ_[p] A := e.toLinearEquiv.finiteDimensional
  have : IsGalois B N := IsGalois.sup_right A B hAB
  have hinj := restrictRestrictAlgEquivMapHom_injective A B hAB
  have : Finite Gal(N/B) := Finite.of_injective _ hinj
  have : FiniteDimensional B N := IsGalois.finiteDimensional_of_finite B N
  obtain ⟨c, hc⟩ : Nat.card Gal(N/B) ∣ Module.finrank ℚ_[p] K := by
    rw [e.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank]
    exact Subgroup.card_dvd_of_injective _ hinj
  -- Every automorphism of `N` over `F` preserves the norm and the normalized trace.
  have hσ (σ : Gal(N/B)) : ∃ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ z : N, g z = σ z := by
    let f : N →ₐ[ℚ_[p]] PadicAlgCl p := N.val.comp (σ.toAlgHom.restrictScalars ℚ_[p])
    exact ⟨(Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ_[p] (PadicAlgCl p)).symm
      (f.liftNormal (PadicAlgCl p)), fun a ↦ f.liftNormal_commutes (PadicAlgCl p) a⟩
  choose g hg using hσ
  let y : PadicAlgCl p := ∑ σ, g σ x
  have hy : y ∈ F := by
    have h : ((algebraMap B N (Algebra.trace B N ⟨x, hx⟩) : N) : PadicAlgCl p) = y := by
      rw [trace_eq_sum_automorphisms, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun σ _ ↦ (hg σ _).symm
    exact h ▸ mem_restrict _ _ |>.mp (Algebra.trace B N ⟨x, hx⟩).property
  have hTy : normalizedTrace ℚ_[p] (PadicAlgCl p) y =
      Nat.card Gal(N/B) * normalizedTrace ℚ_[p] (PadicAlgCl p) x := by
    have h (σ : Gal(N/B)) : normalizedTrace ℚ_[p] (PadicAlgCl p) (g σ x) =
        normalizedTrace ℚ_[p] (PadicAlgCl p) x := by
      simpa only [AlgEquiv.coe_toAlgHom] using
        normalizedTrace_map ℚ_[p] (PadicAlgCl p) (g σ).toAlgHom x
    simp [y, h, Nat.card_eq_fintype_card]
  calc _ = ‖(c : ℚ_[p])‖ * ‖normalizedTrace ℚ_[p] (PadicAlgCl p) y‖ := by
        rw [hTy, hc, ← norm_mul]; push_cast; ring_nf
    _ ≤ p * ‖y‖ := by
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_normalizedTrace_le hy)
        exact IsUltrametricDist.norm_natCast_le_one _ _
    _ ≤ p * ‖x‖ := by
        gcongr
        exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun σ _ ↦
          (AlgEquiv.norm_apply (g σ) x).le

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

end PadicAlgCl

namespace TauCeti

/-- Tate's normalized-trace bound, stated intrinsically on the algebraic cyclotomic tower. -/
theorem norm_normalizedTrace_cyclotomicTower_le (p : ℕ) [Fact p.Prime]
    (x : cyclotomicTower p ℚ_[p] (PadicAlgCl p)) :
    ‖Algebra.normalizedTrace ℚ_[p] (cyclotomicTower p ℚ_[p] (PadicAlgCl p)) x‖ ≤ p * ‖x‖ := by
  simpa [← Algebra.normalizedTrace_intermediateField ℚ_[p] (PadicAlgCl p) x] using
    PadicAlgCl.norm_normalizedTrace_le x.property

end TauCeti
