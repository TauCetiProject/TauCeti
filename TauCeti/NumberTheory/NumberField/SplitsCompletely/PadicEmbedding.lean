/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.TotallySplit
import TauCeti.Analysis.Normed.Module.Finite.Dual
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.NumberFieldEmbedding
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.TotallySplit

/-!
# Embeddings into `ℚ_[p]` at a completely split prime

Let `K` be a number field and `p` a prime number. The embeddings `K → ℚ_[p]` correspond to the
primes of `𝓞 K` above `p` of ramification index and residue degree one. If `p` splits completely,
that is if there are `[K : ℚ]` primes above `p`, then there are `[K : ℚ]` embeddings, so
`ℚ_[p] ⊗[ℚ] K` is the product of copies of `ℚ_[p]` indexed by the embeddings
(`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi`).

The ring of integers is dense in the product of the unit balls: for any `p`, the `ℤ_[p]`-span of the
vectors `(φ a)_φ` with `a ∈ 𝓞 K` consists of all vectors with entries in `ℤ_[p]`. This is the
Chinese remainder theorem, as different embeddings have different primes.

## Main results

* `NumberField.card_algHom_padic_eq_finrank`: if `p` splits completely in `K`, there are `[K : ℚ]`
  embeddings of `K` into `ℚ_[p]`.
* `NumberField.isFiniteSplit_padic_tensorProduct`: then `ℚ_[p] ⊗[ℚ] K` is a finite split algebra
  over `ℚ_[p]`.
* `NumberField.mem_span_range_algHom_padic_iff`: the span of the vectors `(φ a)_φ` for `a ∈ 𝓞 K`.
-/

public section

open IsDedekindDomain Module
open scoped NumberField TensorProduct

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- **A completely split prime has the maximal number of embeddings into `ℚ_[p]`.** If there are
`[K : ℚ]` primes of `𝓞 K` above `p`, then there are `[K : ℚ]` embeddings of `K` into `ℚ_[p]`. -/
theorem card_algHom_padic_eq_finrank
    (h : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    Nat.card (K →ₐ[ℚ] ℚ_[p]) = finrank ℚ K := by
  rw [← h, ← Nat.card_coe_set_eq, ← Nat.card_congr (RingHom.equivRatAlgHom K ℚ_[p])]
  refine Nat.card_congr (.ofBijective (fun φ ↦ ⟨(φ.padicPrime p).asIdeal,
    (φ.padicPrime p).isPrime, φ.liesOver_span_padicPrime p⟩) ⟨fun φ ψ hφψ ↦ ?_, fun P ↦ ?_⟩)
  · exact RingHom.padicPrime_injective (HeightOneSpectrum.ext (congrArg Subtype.val hφψ))
  · obtain ⟨P, hP, hPp⟩ := P
    have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simpa using (Fact.out : p.Prime).ne_zero
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P⟩
    have hv : v.asIdeal.LiesOver
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal := by
      have hgen := Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, Fact.out⟩
      rw [Rat.HeightOneSpectrum.liesOver_asIdeal_iff Ideal.IsPrime.ne_top', hgen]
      exact (TauCeti.NumberField.liesOver_span_natCast_iff Ideal.IsPrime.ne_top').mp hPp
    obtain ⟨he, hf⟩ :=
      Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        (Ideal.span {(p : ℤ)}) P (by rwa [RingOfIntegers.rank])
    obtain ⟨φ, hφ⟩ := (HeightOneSpectrum.exists_padicPrime_eq_iff (p := p) v).mpr
      ⟨(Ideal.ramificationIdx_ringOfIntegers_rat_eq_int P).trans he,
        (Ideal.inertiaDeg_ringOfIntegers_rat_eq_int P).trans hf⟩
    exact ⟨φ, Subtype.ext (congrArg HeightOneSpectrum.asIdeal hφ)⟩

/-- **A number field is split over `ℚ_[p]` at a completely split prime**: `ℚ_[p] ⊗[ℚ] K` is a finite
product of copies of `ℚ_[p]`. -/
theorem isFiniteSplit_padic_tensorProduct
    (h : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    Algebra.IsFiniteSplit ℚ_[p] (ℚ_[p] ⊗[ℚ] K) :=
  .of_finrank_le_card_algHom <| by
    rw [finrank_baseChange, ← card_algHom_padic_eq_finrank h]
    exact (Nat.card_congr (Algebra.TensorProduct.liftEquivRight ℚ ℚ_[p] K ℚ_[p])).le

/-- A vector with entries in `ℤ_[p]` is the combination of the standard basis vectors with its
entries as coefficients. -/
private theorem sum_lift_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℚ_[p]}
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∑ i, Padic.lift (x i) (hx i) • (Pi.single i 1 : ι → ℚ_[p]) = x := by
  ext j
  simp [Finset.sum_apply, Algebra.smul_def, PadicInt.algebraMap_apply, Pi.single_apply]

/-- The standard basis vectors are in the span of the vectors `(φ a)_φ` for `a ∈ 𝓞 K`, by Nakayama's
lemma and the Chinese remainder theorem. -/
private theorem single_mem_span_range_algHom_padic [DecidableEq (K →ₐ[ℚ] ℚ_[p])]
    (φ : K →ₐ[ℚ] ℚ_[p]) : Pi.single φ 1 ∈ Submodule.span ℤ_[p]
      (Set.range fun (a : 𝓞 K) (φ : K →ₐ[ℚ] ℚ_[p]) ↦ φ (a : K)) := by
  have := Fintype.ofFinite (K →ₐ[ℚ] ℚ_[p])
  -- it suffices to generate the standard lattice modulo `p`
  suffices h : Submodule.span ℤ_[p]
      (Set.range fun φ : K →ₐ[ℚ] ℚ_[p] ↦ (Pi.single φ 1 : (K →ₐ[ℚ] ℚ_[p]) → ℚ_[p])) ≤ _ from
    h (Submodule.subset_span ⟨φ, rfl⟩)
  refine Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal ℤ_[p])
    (Submodule.fg_span (Set.finite_range _))
    (IsLocalRing.ringJacobson_eq_maximalIdeal (R := ℤ_[p])).ge (Submodule.span_le.mpr ?_)
  rintro _ ⟨φ, rfl⟩
  have hcop : Pairwise (Function.onFun IsCoprime fun ψ : K →ₐ[ℚ] ℚ_[p] ↦
      ((ψ : K →+* ℚ_[p]).padicPrime p).asIdeal) := fun ψ ψ' hne ↦ by
    have := ((ψ : K →+* ℚ_[p]).padicPrime p).isMaximal
    have := ((ψ' : K →+* ℚ_[p]).padicPrime p).isMaximal
    exact Ideal.isCoprime_of_isMaximal fun h ↦ hne <| AlgHom.toRingHom_injective <|
      RingHom.padicPrime_injective (HeightOneSpectrum.ext h)
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hcop (Pi.single φ (1 : 𝓞 K))
  set e : (K →ₐ[ℚ] ℚ_[p]) → ℚ_[p] := Pi.single φ 1 with he
  let v : (K →ₐ[ℚ] ℚ_[p]) → ℚ_[p] := fun ψ ↦ ψ (a : K)
  have hlt (ψ : K →ₐ[ℚ] ℚ_[p]) : ‖(e - v) ψ‖ < 1 := by
    have h := (RingHom.mem_padicPrime_iff _ _).mp (ha ψ)
    rw [Pi.sub_apply, norm_sub_rev, he]
    rcases eq_or_ne ψ φ with rfl | hne
    · simpa using h
    · simpa [Pi.single_eq_of_ne hne] using h
  refine Submodule.mem_sup.mpr ⟨_, Submodule.subset_span ⟨a, rfl⟩, e - v, ?_,
    add_sub_cancel _ _⟩
  rw [← sum_lift_smul_single fun ψ ↦ (hlt ψ).le]
  exact Submodule.sum_mem _ fun ψ _ ↦ Submodule.smul_mem_smul
    ((IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.mem_nonunits.mpr (hlt ψ)))
    (Submodule.subset_span ⟨ψ, rfl⟩)

/-- **The ring of integers spans the product of the unit balls.** For a number field `K` and any
prime `p`, the `ℤ_[p]`-span of the vectors `(φ a)_φ` for `a ∈ 𝓞 K`, indexed by the embeddings
`φ : K →ₐ[ℚ] ℚ_[p]`, consists of the vectors with all entries in `ℤ_[p]`. -/
theorem mem_span_range_algHom_padic_iff {x : (K →ₐ[ℚ] ℚ_[p]) → ℚ_[p]} :
    x ∈ Submodule.span ℤ_[p]
        (Set.range fun (a : 𝓞 K) (φ : K →ₐ[ℚ] ℚ_[p]) ↦ φ (a : K)) ↔ ∀ φ, ‖x φ‖ ≤ 1 := by
  classical
  have := Fintype.ofFinite (K →ₐ[ℚ] ℚ_[p])
  constructor
  · intro hx φ
    refine (LinearMap.proj φ : ((K →ₐ[ℚ] ℚ_[p]) → ℚ_[p]) →ₗ[ℤ_[p]] ℚ_[p]).norm_apply_le_of_mem_span
      PadicInt.norm_algebraMap_le_one zero_le_one ?_ hx
    rintro _ ⟨a, rfl⟩
    exact (φ : K →+* ℚ_[p]).norm_apply_ringOfIntegers_le_one a
  · intro hx
    rw [← sum_lift_smul_single hx]
    exact Submodule.sum_mem _ fun φ _ ↦
      Submodule.smul_mem _ _ (single_mem_span_range_algHom_padic φ)

end NumberField
