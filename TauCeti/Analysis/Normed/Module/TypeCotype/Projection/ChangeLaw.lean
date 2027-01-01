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
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Basic
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Law

/-!
# K-convexity does not depend on the coefficient law

Let `ν` be a probability law on `𝕜 = ℝ` or `ℂ` that is invariant under multiplication by scalars of
modulus one and has second absolute moment one. For a Banach space `E` and `1 < p < ∞` consider the
projections of `Lᵖ(E)` onto the random sums `∑ i, z i • x i` with `n` independent coordinates of law
`ν`. Boundedness of their norms uniformly in `n` is *K-convexity* of `E` with respect to `ν`.

If `ν` has finite moments of all orders, this property depends neither on `ν` nor on `p`
(`TauCeti.TypeCotype.iSup_enorm_truncation_lt_top_iff`). The laws covered include random signs over
`ℝ`, uniform phases over `ℂ`, and standard Gaussian laws over both fields. In one direction only the
law of the conclusion needs the higher moments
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

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]

/-- At finite cotype, random sums with a symmetric law with all moments are dominated by unit sums,
for any two exponents. -/
private theorem exists_lawNorm_le_mul_lawNorm [NormedSpace 𝕜 E] {ν u : Measure 𝕜}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure u] (hν : SymmetricLaw 𝕜 id ν)
    (hm : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp id r ν) (hu : IsUnitLaw u)
    (hE : ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E u q q < ∞) {p s : ℝ≥0∞} (hp : p ≠ ∞) (hs : s ≠ 0) :
    ∃ A : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E), lawNorm ν p x ≤ A * lawNorm u s x := by
  obtain ⟨q, hq₂, hq, hC⟩ := hE
  obtain ⟨r, -, hr, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 (max_lt hq hp.lt_top)
  obtain ⟨A, hA⟩ := exists_lawNorm_le_mul_of_cot_lt_top hν hu (one_le_two.trans hq₂) hC
    ((le_max_left q p).trans_lt hr) (hm _ ENNReal.ofReal_ne_top) ((le_max_right q p).trans hr.le)
  obtain ⟨K, hK⟩ := hu.exists_momentBound (E := E) hp hs
  refine ⟨A * K, fun n x ↦ (hA x).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  simpa only [lawNorm_def] using momentBound_iff.1 hK n x

variable [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]

section Coordinates

variable {ι : Type*} [Fintype ι] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- The coordinates with index in `Finset.univ` of a product space are independent. -/
private theorem iIndepFun_eval_univ :
    iIndepFun (fun (i : (Finset.univ : Finset ι)) (z : ι → 𝕜) ↦ z i) (Measure.pi fun _ ↦ ν) :=
  (iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id).precomp Subtype.val_injective

/-- A coordinate of a product space has the law of its factor. -/
private theorem hasLaw_eval (ν : Measure 𝕜) [IsProbabilityMeasure ν] (i : ι) :
    HasLaw (fun z : ι → 𝕜 ↦ z i) ν (Measure.pi fun _ ↦ ν) :=
  (measurePreserving_eval (fun _ ↦ ν) i).hasLaw

/-- The coordinates for the unit law are their own biorthogonal tests at every exponent. -/
private theorem _root_.MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_eval (hν : IsUnitLaw ν)
    (p : ℝ≥0∞) : BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν) :=
  hν.biorthogonalAt_self (fun _ _ hij ↦ (iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z)
    fun _ ↦ aemeasurable_id).indepFun hij) (hasLaw_eval ν) p

/-- A law whose independent coordinates are their own biorthogonal tests is not concentrated at
zero. -/
private theorem eLpNorm_id_one_ne_zero {p : ℝ≥0∞} (i : ι)
    (h : BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν)) : eLpNorm id 1 ν ≠ 0 := fun h₀ ↦ by
  have hz : ∀ᵐ z ∂ν, z = 0 := (eLpNorm_eq_zero_iff one_ne_zero).1 h₀
  refine one_ne_zero ((h.integral_mul_conj_self i).symm.trans (integral_eq_zero_of_ae ?_))
  filter_upwards [(measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hz]
    with z hz
  have hz' : z i = 0 := hz
  simp [hz']

/-- For a law invariant under conjugation, the projection for independent coordinates on the dual
space at the conjugate exponent has at most the norm of the projection on `E`. Both laws of
coordinates, `ν` and its conjugate, give the same norm, and the bound for the conjugated coordinates
is `BiorthogonalAt.jointSumNorm_integral_smul_le`. -/
private theorem enorm_truncation_strongDual_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hν : ν.map star = ν)
    (h : BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) p (Measure.pi fun _ ↦ ν))
    (h' : BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) q
      (Measure.pi fun _ ↦ ν)) :
    ‖h'.truncation (StrongDual 𝕜 E) Finset.univ‖ₑ ≤ ‖h.truncation E Finset.univ‖ₑ := by
  have hstar : MeasurePreserving (star : 𝕜 → 𝕜) ν ν := ⟨continuous_star.measurable, hν⟩
  have hc : BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ conj (z i)) (fun i z ↦ conj (z i)) q
      (Measure.pi fun _ ↦ ν) :=
    ⟨fun i ↦ (h'.memLp_left i).star, fun i ↦ (h'.memLp_right i).star,
      fun i ↦ by simpa only [RCLike.conj_conj, mul_comm] using h'.integral_mul_conj_self i,
      fun i j hij ↦ by
        simpa only [RCLike.conj_conj, mul_comm] using h'.integral_mul_conj_of_ne hij.symm⟩
  rw [h'.enorm_truncation_eq_of_card_eq iIndepFun_eval_univ
    (fun i ↦ hasLaw_eval ν i.val) hc
    ((iIndepFun_pi (X := fun _ : ι ↦ (star : 𝕜 → 𝕜)) fun _ ↦ hstar.aemeasurable).precomp
      Subtype.val_injective)
    (fun i ↦ (hstar.comp (measurePreserving_eval (fun _ ↦ ν) i.val)).hasLaw) rfl]
  obtain rfl : p.conjExponent = q := ENNReal.HolderConjugate.conjExponent_eq
  refine ContinuousLinearMap.opENorm_le_bound _ fun g ↦ ?_
  rw [hc.enorm_truncation_apply (.refl _), Lp.eNorm_def]
  simpa only [RCLike.conj_conj] using h.jointSumNorm_integral_smul_le (.refl _)
    (.inr fun s hs h0 ↦ ⟨s, subset_rfl, hs, h0, measure_lt_top _ s⟩) (Lp.memLp g)

end Coordinates

variable {ν ν' : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {p p' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ p')]

/-- **Change of law for K-convexity, one direction.** Let `ν` and `ν'` be probability laws invariant
under scalars of modulus one, and let `p, p' ∈ (1, ∞)`. If the projections of `Lᵖ(E)` onto the sums
`∑ i, z i • x i` in finitely many independent coordinates of law `ν` are uniformly bounded, and `ν'`
has finite moments of all orders, then the projections of `L^{p'}(E)` for `ν'` are uniformly
bounded. No higher moments of `ν` are needed. -/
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
  have hν₁ : eLpNorm id 1 ν ≠ 0 := eLpNorm_id_one_ne_zero 0 (h 1)
  have hPu (n : ℕ) : ‖(hU p n).truncation E Finset.univ‖ₑ ≤
      (⨆ n, ‖(h n).truncation E Finset.univ‖ₑ) / eLpNorm id 1 ν ^ 2 :=
    (ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero 2 hν₁)) (.inr hK.ne)).2 <|
      (mul_comm _ _).trans_le <|
        ((h n).eLpNorm_one_sq_mul_enorm_truncation_le iIndepFun_eval_univ
          (fun i ↦ hasLaw_eval ν i.val) hν (hU p n) iIndepFun_eval_univ
          (fun i ↦ hasLaw_eval u i.val) hu rfl).trans
            (le_iSup (fun n ↦ ‖(h n).truncation E Finset.univ‖ₑ) n)
  have hC : (⨆ n, ‖(h n).truncation E Finset.univ‖ₑ) / eLpNorm id 1 ν ^ 2 ≠ ∞ :=
    ENNReal.div_ne_top hK.ne (pow_ne_zero 2 hν₁)
  -- So `E` and `E⋆` have finite cotype, and sums for `ν'` are dominated by unit sums in both.
  obtain ⟨A, hA⟩ := exists_lawNorm_le_mul_lawNorm hν' hm' hu
    (exists_cot_lt_top_of_enorm_truncation_le hu hp.2.ne (hU p) hPu hC) hp'.2.ne
    (zero_lt_one.trans hp.1).ne'
  obtain ⟨B, hB⟩ := exists_lawNorm_le_mul_lawNorm (s := p.conjExponent) hν' hm' hu
    (exists_cot_lt_top_of_enorm_truncation_le (E := StrongDual 𝕜 E) hu hq (hU p.conjExponent)
      (fun n ↦ (enorm_truncation_strongDual_le hu.map_star_eq (hU p n) (hU _ n)).trans (hPu n)) hC)
    hq' (zero_lt_one.trans_le Fact.out).ne'
  refine (iSup_le fun n ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := A))
      (ENNReal.coe_lt_top (r := B))) hC.lt_top)
  let e : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  refine ((hU p n).enorm_truncation_le_mul_mul_of_forall_lawNorm_le iIndepFun_eval_univ
    (fun i ↦ hasLaw_eval u i.val) (h' n) iIndepFun_eval_univ (fun i ↦ hasLaw_eval ν' i.val) e e
    (hA n) fun y ↦ ?_).trans (by gcongr; exact hPu n)
  rw [hν'.map_star_eq, hu.map_star_eq]
  exact hB n y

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
