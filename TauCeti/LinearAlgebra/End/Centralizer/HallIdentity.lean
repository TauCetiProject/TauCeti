/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.LinearAlgebra.End.Centralizer.Count
public import TauCeti.RingTheory.QCalculus.Series
import TauCeti.Analysis.SpecialFunctions.QPochhammer.PowerSeries
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.DedekindDomain.HallIdentity
import TauCeti.RingTheory.Polynomial.HallIdentity

/-!
# The sum of the inverse centralizer orders of a primary type

Let `F` be a field with `q` elements and `f` a monic irreducible polynomial over `F` of degree `d`.
For a partition `μ`, the number `c_f(μ)` (`TauCeti.Polynomial.MonicIrreducible.centralizerCount`)
is the order of the centralizer of a matrix whose `F[X]`-module is `⨁ m ∈ μ, F[X] ⧸ (f ^ m)`. Over
the partitions `μ` of `k` these numbers satisfy Stanley's Lemma 1.10.9,

`∑_{μ ⊢ k} 1 / c_f(μ) = q ^ (d (k choose 2)) / ∏_{i=1}^{k} (q ^ (d i) - 1) = uᵏ / (u; u)ₖ`,

where `u = q ^ (-d)`. This is Hall's identity over the principal ideal domain `F[X]`
(`Irreducible.sum_inv_natCard_linearEquiv_polynomial`) read in terms of `c_f`. Summed over `k`, it
says that `∑_μ X ^ |μ| / c_f(μ)` is the series `U_u(u X)`, for `U_u = ∑ₖ Xᵏ / (u; u)ₖ` the formal
reciprocal `u`-Pochhammer series, and by Euler's product this is `∏_{r ≥ 1} (1 - uʳ X)⁻¹` over every
normed field of characteristic zero in which `|q| > 1`, such as `ℝ`.

These sums are the factors of the cycle index of the matrix algebra over `F` when the weights depend
only on the size of the partition, in particular for the nilpotent matrices (`f = X`).

## Main results

* `TauCeti.Polynomial.MonicIrreducible.sum_inv_centralizerCount`: Stanley's Lemma 1.10.9.
* `TauCeti.Polynomial.MonicIrreducible.sum_inv_centralizerCount_eq_qPochhammer`: the same sum as
  `uᵏ / (u; u)ₖ`.
* `TauCeti.Polynomial.MonicIrreducible.mk_sum_inv_centralizerCount`: the generating series is
  `U_u(u X)`.
* `TauCeti.Polynomial.MonicIrreducible.hasProd_inv_one_sub_pow_mul_X_sum_inv_centralizerCount`:
  the generating series is `∏_{r ≥ 1} (1 - uʳ X)⁻¹`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Lemma 1.10.9 and its proof.
* C. Defant, `hasProd_inv_centralizerCount` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0): the product form over `ℝ`.
-/

public section

open Finset PowerSeries
open scoped Polynomial
open scoped PowerSeries.WithPiTopology

namespace TauCeti.Polynomial.MonicIrreducible

variable {F : Type*} [Field F]

/-- `c_f(μ)` counts the automorphisms of the product of the `F[X] ⧸ (f ^ m)` indexed by the
positions of the parts `m` of `μ` in a list, the form of Hall's identity. -/
private theorem centralizerCount_eq_natCard_linearEquiv_pi_toList (f : MonicIrreducible F)
    {k : ℕ} (μ : k.Partition) :
    f.centralizerCount ⟨k, μ⟩ = Nat.card
      ((Π i : Fin μ.parts.toList.length, F[X] ⧸ Ideal.span {f.val ^ μ.parts.toList.get i}) ≃ₗ[F[X]]
        Π i : Fin μ.parts.toList.length, F[X] ⧸ Ideal.span {f.val ^ μ.parts.toList.get i}) :=
  f.centralizerCount_eq_natCard_linearEquiv_pi ⟨k, μ⟩ _ <| by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- The residue field `F[X] ⧸ (f)` has `q ^ deg f` elements. -/
private theorem natCard_quotient_span (f : MonicIrreducible F) :
    Nat.card (F[X] ⧸ Ideal.span {f.val}) = Nat.card F ^ f.val.natDegree :=
  (Nat.card_congr (Polynomial.quotientSpanAlgEquivAdjoinRoot f.val).toEquiv).trans
    (AdjoinRoot.natCard_eq_pow_natDegree_of_monic f.property.1)

variable [Finite F]

/-- **The generating series of the inverse centralizer orders of a primary type.** For a monic
irreducible polynomial `f` of degree `d` over a field with `q` elements, the series
`∑_k (∑_{μ ⊢ k} 1 / c_f(μ)) Xᵏ` is `U_u(u X)` with `u = q ^ (-d)`, where
`U_u = ∑ₖ Xᵏ / (u; u)ₖ` is the formal reciprocal `u`-Pochhammer series. -/
theorem mk_sum_inv_centralizerCount (f : MonicIrreducible F) :
    PowerSeries.mk (fun k ↦ ∑ μ : k.Partition, (f.centralizerCount ⟨k, μ⟩ : ℚ)⁻¹) =
      rescale ((Nat.card F : ℚ) ^ f.val.natDegree)⁻¹
        (qPochhammerInvSeries ((Nat.card F : ℚ) ^ f.val.natDegree)⁻¹) := by
  have : Finite (F[X] ⧸ Ideal.span {f.val}) := AdjoinRoot.finite_of_ne_zero f.property.1.ne_zero
  simp only [centralizerCount_eq_natCard_linearEquiv_pi_toList]
  rw [f.property.2.mk_sum_inv_natCard_linearEquiv, natCard_quotient_span, Nat.cast_pow]

/-- **The sum of the inverse centralizer orders of a primary type**, as a quotient of
`q`-Pochhammer symbols: for a monic irreducible polynomial `f` of degree `d` over a field with `q`
elements, `∑_{μ ⊢ k} 1 / c_f(μ) = uᵏ / (u; u)ₖ` with `u = q ^ (-d)`. -/
theorem sum_inv_centralizerCount_eq_qPochhammer (f : MonicIrreducible F) (k : ℕ) :
    ∑ μ : k.Partition, (f.centralizerCount ⟨k, μ⟩ : ℚ)⁻¹ =
      ((Nat.card F : ℚ) ^ f.val.natDegree)⁻¹ ^ k /
        qPochhammer ((Nat.card F : ℚ) ^ f.val.natDegree)⁻¹
          ((Nat.card F : ℚ) ^ f.val.natDegree)⁻¹ k := by
  have h := congrArg (coeff k) f.mk_sum_inv_centralizerCount
  rwa [coeff_mk, coeff_rescale, coeff_qPochhammerInvSeries, Ring.inverse_eq_inv',
    ← div_eq_mul_inv] at h

/-- **The sum of the inverse centralizer orders of a primary type** (Stanley, Lemma 1.10.9): for a
monic irreducible polynomial `f` of degree `d` over a field with `q` elements,
`∑_{μ ⊢ k} 1 / c_f(μ) = q ^ (d (k choose 2)) / ∏_{i=1}^{k} (q ^ (d i) - 1)`. -/
theorem sum_inv_centralizerCount (f : MonicIrreducible F) (k : ℕ) :
    ∑ μ : k.Partition, (f.centralizerCount ⟨k, μ⟩ : ℚ)⁻¹ =
      (Nat.card F : ℚ) ^ (f.val.natDegree * k.choose 2) /
        ∏ i ∈ range k, ((Nat.card F : ℚ) ^ (f.val.natDegree * (i + 1)) - 1) := by
  simp only [centralizerCount_eq_natCard_linearEquiv_pi_toList]
  exact f.property.2.sum_inv_natCard_linearEquiv_polynomial k

/-- **The product form of the generating series of the inverse centralizer orders** (Stanley,
proof of Lemma 1.10.9): for a monic irreducible polynomial `f` of degree `d` over a field with `q`
elements, `∑_μ X ^ |μ| / c_f(μ) = ∏_{r ≥ 1} (1 - q ^ (-r d) X)⁻¹` in `𝕜⟦X⟧`, for a normed field `𝕜`
of characteristic zero with `‖q⁻¹‖ < 1`, the product converging coefficientwise. The factors are
indexed by `r - 1`. -/
theorem hasProd_inv_one_sub_pow_mul_X_sum_inv_centralizerCount (f : MonicIrreducible F)
    {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜] (hq : ‖(Nat.card F : 𝕜)⁻¹‖ < 1) :
    HasProd (fun r : ℕ ↦ (1 - C (((Nat.card F : 𝕜) ^ f.val.natDegree)⁻¹ ^ (r + 1)) * X : 𝕜⟦X⟧)⁻¹)
      (PowerSeries.mk fun k ↦ ∑ μ : k.Partition, (f.centralizerCount ⟨k, μ⟩ : 𝕜)⁻¹) := by
  have hu : ‖((Nat.card F : 𝕜) ^ f.val.natDegree)⁻¹‖ < 1 := by
    rw [← inv_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq f.property.2.natDegree_pos.ne'
  convert hasProd_inv_one_sub_pow_mul_X hu using 1
  -- Map the identity over `ℚ` coefficientwise into `𝕜`.
  ext k
  have h := congrArg (algebraMap ℚ 𝕜) (f.sum_inv_centralizerCount_eq_qPochhammer k)
  simp only [map_sum, map_inv₀, map_natCast, map_div₀, map_pow, map_qPochhammer] at h
  rw [coeff_mk, h, coeff_rescale, coeff_qPochhammerInvSeries, Ring.inverse_eq_inv', div_eq_mul_inv]

end TauCeti.Polynomial.MonicIrreducible
