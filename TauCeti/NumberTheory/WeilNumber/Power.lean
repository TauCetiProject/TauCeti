/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Weight.Decomposition
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition

import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Weights under a finite extension of the base field

Let `F` be an endomorphism of a finite-dimensional vector space `V` over a field `K` of
characteristic zero, `q ≥ 0` a real number and `r ≥ 1`. Passing from a finite field `𝔽_q` to its
extension of degree `r` replaces the geometric Frobenius `F` by `F ^ r` and `q` by `q ^ r`; at a
closed point of degree `r`, the local Frobenius `F ^ r` is measured against `q ^ r`. This file
shows that this substitution changes no weight.

The characteristic roots of `F ^ r` are the `r`-th powers of those of `F`, with multiplicity, and
`α` is a Weil `q`-number of weight `n` exactly when `α ^ r` is a Weil `q ^ r`-number of weight `n`.
So `F` is pure of weight `n` relative to `q` exactly when `F ^ r` is pure of weight `n` relative
to `q ^ r`. Purity is reflected even when taking `r`-th powers merges distinct characteristic
roots, as for the roots `± √q` of `X ^ 2 - q`, whose squares agree. Likewise, for a field
embedding `ι` into `ℂ`, the `ι`-weights of the characteristic roots of `F ^ r` relative to `q ^ r`
are those of `F` relative to `q`, with multiplicity. Finally the weight decomposition itself does
not change: the weight-`n` part of `F ^ r` relative to `q ^ r` is the weight-`n` part of `F`
relative to `q`.

## Main results

* `TauCeti.isPure_pow_iff`: `F ^ r` is pure of weight `n` relative to `q ^ r` exactly when `F` is
  pure of weight `n` relative to `q`.
* `TauCeti.isPure_zero_of_pow_eq_one`: an endomorphism of finite order is pure of weight `0`.
* `TauCeti.map_iotaWeight_aroots_charpoly_pow`: the `ι`-weights of the characteristic roots of
  `F ^ r` relative to `q ^ r` are those of `F` relative to `q`, with multiplicity.
* `TauCeti.forall_isIotaPure_aroots_charpoly_pow_iff`: the characteristic roots of `F ^ r` are all
  `ι`-pure of weight `β` relative to `q ^ r` exactly when those of `F` are relative to `q`.
* `TauCeti.weightPart_pow`: the weight-`n` part of `F ^ r` relative to `q ^ r` is the weight-`n`
  part of `F` relative to `q`.
* `TauCeti.iotaWeightPart_pow`: the same for the `ι`-weight-`β` parts, if the characteristic
  polynomial of `F` splits.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §1, (1.5.1).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.1, (1.1.13).
-/

public section

open Module Polynomial

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : End K V} {r : ℕ}

section Pure

variable [Algebra ℚ K] {q : ℝ} {n : ℤ}

/-- For `r ≠ 0` and `q ≥ 0`, the endomorphism `F ^ r` is pure of weight `n` relative to `q ^ r`
exactly when `F` is pure of weight `n` relative to `q`: replacing a finite base field by a finite
extension does not change the weight. This holds even when distinct characteristic roots of `F`
have the same `r`-th power. -/
theorem isPure_pow_iff (hr : r ≠ 0) (hq : 0 ≤ q) : IsPure (q ^ r) n (F ^ r) ↔ IsPure q n F := by
  simp only [isPure_iff_forall_mem_aroots (AlgebraicClosure K),
    LinearMap.aroots_charpoly_pow F (IsAlgClosed.splits _),
    Multiset.forall_mem_map_iff, isWeilNumber_pow_iff hr hq]

/-- An endomorphism of finite order is pure of weight `0` relative to every `q > 1`: its
characteristic roots are roots of unity. -/
theorem isPure_zero_of_pow_eq_one (hq : 1 < q) (hr : r ≠ 0) (hF : F ^ r = 1) : IsPure q 0 F := by
  rw [← isPure_pow_iff hr (zero_le_one.trans hq.le), hF]
  simpa using isPure_smul_one (V := V) (isWeilNumber_one (K := K) (one_lt_pow₀ hq hr))

/-- For `r ≠ 0` and `q ≥ 0`, the weight-`n` part of `F ^ r` relative to `q ^ r` is the weight-`n`
part of `F` relative to `q`. -/
theorem weightPart_pow (hr : r ≠ 0) (hq : 0 ≤ q) :
    weightPart (q ^ r) n (F ^ r) = weightPart q n F := by
  refine le_antisymm ?_ ?_
  · -- The weight-`n` part of `F ^ r` is `F`-stable, and `F` restricted to it is pure of weight `n`
    -- relative to `q` because its `r`-th power is pure of weight `n` relative to `q ^ r`.
    have hc : (F ^ r) ∘ₗ F = F ∘ₗ (F ^ r) := by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, pow_mul_comm']
    have hU := Submodule.map_le_iff_le_comap.1 (F.map_weightPart_le (q := q ^ r) (n := n) hc)
    refine le_weightPart_of_isPure hU ((isPure_pow_iff hr hq).1 ?_)
    rw [Module.End.pow_restrict]
    exact isPure_restrict_weightPart
  · -- `F` restricted to its weight-`n` part is pure of weight `n`, so its `r`-th power, the
    -- restriction of `F ^ r`, is pure of weight `n` relative to `q ^ r`.
    have h := (isPure_pow_iff hr hq).2 (isPure_restrict_weightPart (q := q) (n := n) (F := F))
    rw [Module.End.pow_restrict] at h
    exact le_weightPart_of_isPure _ h

end Pure

section IotaWeight

variable {Ω : Type*} [Field Ω] [Algebra K Ω] (ι : Ω →+* ℂ)

/-- If the characteristic polynomial of `F` splits over `Ω`, then for every field embedding
`ι : Ω → ℂ` and `r ≠ 0`, the `ι`-weights relative to `q ^ r` of the characteristic roots of `F ^ r`
in `Ω` are the `ι`-weights relative to `q` of those of `F`, with multiplicity. -/
theorem map_iotaWeight_aroots_charpoly_pow (hF : (F.charpoly.map (algebraMap K Ω)).Splits)
    (hr : r ≠ 0) (q : ℝ) :
    ((F ^ r).charpoly.aroots Ω).map (iotaWeight ι (q ^ r)) =
      (F.charpoly.aroots Ω).map (iotaWeight ι q) := by
  rw [LinearMap.aroots_charpoly_pow F hF, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ ↦ iotaWeight_pow_pow α hr

variable {ι}

/-- If the characteristic polynomial of `F` splits over `Ω` and `r ≠ 0`, every characteristic root
of `F ^ r` in `Ω` is `ι`-pure of weight `β` relative to `q ^ r` exactly when every characteristic
root of `F` in `Ω` is `ι`-pure of weight `β` relative to `q`. -/
theorem forall_isIotaPure_aroots_charpoly_pow_iff (hF : (F.charpoly.map (algebraMap K Ω)).Splits)
    (hr : r ≠ 0) {q β : ℝ} :
    (∀ μ ∈ (F ^ r).charpoly.aroots Ω, IsIotaPure ι (q ^ r) β μ) ↔
      ∀ μ ∈ F.charpoly.aroots Ω, IsIotaPure ι q β μ := by
  simp only [LinearMap.aroots_charpoly_pow F hF, Multiset.forall_mem_map_iff,
    isIotaPure_pow_pow_iff hr]

/-- If the characteristic polynomial of `F` splits and `r ≠ 0`, the `ι`-weight-`β` part of `F ^ r`
relative to `q ^ r` is the `ι`-weight-`β` part of `F` relative to `q`. -/
theorem iotaWeightPart_pow {ι : K →+* ℂ} (hF : F.charpoly.Splits) (hr : r ≠ 0) (q β : ℝ) :
    iotaWeightPart ι (q ^ r) β (F ^ r) = iotaWeightPart ι q β F := by
  have hs {U : Submodule K V} (hU : U ≤ U.comap F) : (F.restrict hU).charpoly.Splits :=
    hF.of_dvd F.charpoly_monic.ne_zero
      (LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp _ _ U.subtype U.injective_subtype
        (by ext; simp))
  have hiff {U : Submodule K V} (hU : U ≤ U.comap F) :
      (∀ α ∈ ((F.restrict hU) ^ r).charpoly.roots, IsIotaPure ι (q ^ r) β α) ↔
        ∀ α ∈ (F.restrict hU).charpoly.roots, IsIotaPure ι q β α := by
    simpa using forall_isIotaPure_aroots_charpoly_pow_iff (Ω := K) (ι := ι) (F := F.restrict hU)
      (by simpa using hs hU) hr
  -- Both parts are `F`-stable, and the characteristic roots on them are compared by `hiff`.
  have hc : (F ^ r) ∘ₗ F = F ∘ₗ (F ^ r) := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, pow_mul_comm']
  have hU := Submodule.map_le_iff_le_comap.1 (F.map_iotaWeightPart_le (ι := ι) (q := q ^ r)
    (β := β) hc)
  refine le_antisymm (le_iotaWeightPart hU (hs hU) ((hiff hU).1 ?_)) ?_
  · rw [Module.End.pow_restrict]
    exact fun α ↦ isIotaPure_of_mem_roots_charpoly_restrict_iotaWeightPart
  · have h := (hiff iotaWeightPart_le_comap).2 fun α ↦
      isIotaPure_of_mem_roots_charpoly_restrict_iotaWeightPart (ι := ι) (q := q) (β := β) (F := F)
    have hs' := LinearMap.splits_map_charpoly_aeval (S := K) (F.restrict iotaWeightPart_le_comap)
      (by simpa only [Algebra.algebraMap_self, Polynomial.map_id] using
        hs (iotaWeightPart_le_comap (ι := ι) (q := q) (β := β))) (X ^ r)
    simp only [map_pow, aeval_X, Algebra.algebraMap_self, Polynomial.map_id] at hs'
    rw [Module.End.pow_restrict] at h hs'
    exact le_iotaWeightPart _ hs' h

end IotaWeight

end TauCeti
