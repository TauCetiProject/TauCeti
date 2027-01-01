/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Analysis.Normed.Module.TypeCotype.ChangeLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Projection.Cotype
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Law

/-!
# K-convexity does not depend on the coefficient law

Let `ν` be a probability law on `𝕜 = ℝ` or `ℂ` that is invariant under multiplication by scalars of
modulus one and has second absolute moment one. For a Banach space `E` and `1 < p < ∞` consider the
projections of `Lᵖ(E)` onto the random sums `∑ i, z i • x i` with `n` independent coordinates of law
`ν`. Boundedness of their norms uniformly in `n` is *K-convexity* of `E` with respect to `ν`.

If `ν` has finite moments of all orders, this property depends neither on `ν` nor on `p`
(`TauCeti.TypeCotype.iSup_enorm_truncation_lt_top_iff`). The laws covered include random signs over
`ℝ`, uniform phases over `ℂ`, and standard Gaussian laws over both fields. In one direction the
initial law needs only the moments at `p` and its conjugate exponent required by biorthogonality,
while the law of the conclusion has all finite moments
(`TauCeti.TypeCotype.iSup_enorm_truncation_lt_top_of_symmetricLaw`).

Suppose the projections for `ν` at `p` are bounded.

1. The projections at `p` for the unit law `u` (signs or phases) are bounded, by Jensen's
   inequality.
2. The projections of `L^{p'}(E⋆)` for `u` at the conjugate exponent are bounded, by duality.
3. Both `E` and `E⋆` have finite cotype
   (`TauCeti.TypeCotype.exists_cot_lt_top_of_enorm_truncation_le`).
4. At finite cotype, random sums with a symmetric law of sufficiently high moments are dominated by
   those with the unit law (`TauCeti.TypeCotype.exists_lawNorm_le_mul_of_cot_lt_top`), and the
   moments of the latter are equivalent by the Kahane–Khintchine inequality. Use this in `E` and in
   `E⋆` to pass from `u` at `p` to the second law and exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.18–7.4.20, pp. 121–123.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ν ν' : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {p p' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ p')]

/-- **Change of law for K-convexity, one direction.** Let `ν` and `ν'` be probability laws invariant
under scalars of modulus one, and let `p, p' ∈ (1, ∞)`. If the projections of `Lᵖ(E)` onto the sums
`∑ i, z i • x i` in finitely many independent coordinates of law `ν` are uniformly bounded, and `ν'`
has finite moments of all orders, then the projections of `L^{p'}(E)` for `ν'` are uniformly
bounded. The only moments of `ν` needed are those at `p` and its conjugate exponent, as
required by biorthogonality. -/
theorem iSup_enorm_truncation_lt_top_of_symmetricLaw (hν : SymmetricLaw 𝕜 id ν)
    (hν' : SymmetricLaw 𝕜 id ν') (hm' : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp id r ν')
    (hp : p ∈ Set.Ioo 1 ∞) (hp' : p' ∈ Set.Ioo 1 ∞)
    (h : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν))
    (h' : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p'
      (Measure.pi fun _ ↦ ν'))
    (hK : (⨆ n, ‖(h n).truncation E Finset.univ‖ₑ) < ∞) :
    (⨆ n, ‖(h' n).truncation E Finset.univ‖ₑ) < ∞ := by
  obtain ⟨u, _, hu⟩ := exists_isUnitLaw (𝕜 := 𝕜)
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hq : p.conjExponent ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one _ p).2 hp.1.ne'
  have hq' : p'.conjExponent ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one _ p').2 hp'.1.ne'
  have hU (s : ℝ≥0∞) (n : ℕ) := hu.biorthogonalAt_eval (ι := Fin n) s
  -- The projections for the unit law at `p` are bounded, since `ν` is not concentrated at zero.
  have hν₁ : eLpNorm id 1 ν ≠ 0 := by
    rw [← eLpNorm_comp_measurePreserving aestronglyMeasurable_id
      (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0)]
    exact eLpNorm_ne_zero_of_integral_mul_conj_eq_one (p := 1) (q := ∞)
      ((h 1).integral_mul_conj_self 0)
  have iid (v : Measure 𝕜) [IsProbabilityMeasure v] (n : ℕ) :=
    (v.isIndependentIdenticallyDistributed_eval_pi (ι := Fin n)).precomp
      (Subtype.val_injective (p := (· ∈ (Finset.univ : Finset (Fin n)))))
  have hPu (n : ℕ) : ‖(hU p n).truncation E Finset.univ‖ₑ ≤
      (⨆ n, ‖(h n).truncation E Finset.univ‖ₑ) / eLpNorm id 1 ν ^ 2 :=
    (ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero 2 hν₁)) (.inr hK.ne)).2 <|
      (mul_comm _ _).trans_le <|
        ((h n).eLpNorm_one_sq_mul_enorm_truncation_le (iid ν n).iIndepFun
          (iid ν n).hasLaw hν (hU p n) (iid u n).iIndepFun (iid u n).hasLaw hu rfl).trans
            (le_iSup (fun n ↦ ‖(h n).truncation E Finset.univ‖ₑ) n)
  have hC : (⨆ n, ‖(h n).truncation E Finset.univ‖ₑ) / eLpNorm id 1 ν ^ 2 ≠ ∞ :=
    ENNReal.div_ne_top hK.ne (pow_ne_zero 2 hν₁)
  -- So `E` and `E⋆` have finite cotype, and sums for `ν'` are dominated by unit sums in both.
  obtain ⟨A, hA⟩ := exists_lawNorm_le_mul_lawNorm hν' hm' hu
    (exists_cot_lt_top_of_enorm_truncation_le hu hp.2.ne (hU p) hPu hC) hp'.2.ne
    (zero_lt_one.trans hp.1).ne'
  obtain ⟨B, hB⟩ := exists_lawNorm_le_mul_lawNorm (s := p.conjExponent) hν' hm' hu
    (exists_cot_lt_top_of_enorm_truncation_le (E := StrongDual 𝕜 E) hu hq (hU p.conjExponent)
      (fun n ↦ ((hU p n).enorm_truncation_strongDual_le_of_map_star_eq (hU p.conjExponent n)
        (iid u n).iIndepFun (iid u n).hasLaw hu.map_star_eq).trans (hPu n)) hC)
    hq' (zero_lt_one.trans_le Fact.out).ne'
  refine (iSup_le fun n ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := A))
      (ENNReal.coe_lt_top (r := B))) hC.lt_top)
  refine ((hU p n).enorm_truncation_le_mul_mul_of_forall_lawNorm_le (iid u n).iIndepFun
    (iid u n).hasLaw (h' n) (iid ν' n).iIndepFun (iid ν' n).hasLaw
    (.refl _) (.refl _) hA fun y ↦ ?_).trans (by gcongr; exact hPu n)
  rw [hν'.map_star_eq, hu.map_star_eq]
  exact hB y

/-- **K-convexity does not depend on the law or the exponent.** Let `ν` and `ν'` be probability laws
on `ℝ` or `ℂ`, invariant under scalars of modulus one and with finite moments of all orders, and let
`p, p' ∈ (1, ∞)`. The projections of `Lᵖ(E)` onto the sums `∑ i, z i • x i` in finitely many
independent coordinates of law `ν` are uniformly bounded if and only if those of `L^{p'}(E)` for
`ν'` are. The normalization `∫ ‖z‖² = 1` of the laws is part of the biorthogonality of the
coordinates. For example, `ν` may be a standard Gaussian law and `ν'` a unit law. -/
theorem iSup_enorm_truncation_lt_top_iff (hν : SymmetricLaw 𝕜 id ν)
    (hm : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp id r ν) (hν' : SymmetricLaw 𝕜 id ν')
    (hm' : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp id r ν')
    (hp : p ∈ Set.Ioo 1 ∞) (hp' : p' ∈ Set.Ioo 1 ∞)
    (h : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν))
    (h' : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (fun i z ↦ z i) p'
      (Measure.pi fun _ ↦ ν')) :
    (⨆ n, ‖(h n).truncation E Finset.univ‖ₑ) < ∞ ↔
      (⨆ n, ‖(h' n).truncation E Finset.univ‖ₑ) < ∞ :=
  ⟨iSup_enorm_truncation_lt_top_of_symmetricLaw hν hν' hm' hp hp' h h',
    iSup_enorm_truncation_lt_top_of_symmetricLaw hν' hν hm hp' hp h' h⟩

end TauCeti.TypeCotype
