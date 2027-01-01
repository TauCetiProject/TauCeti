/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Bidual
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The exact norm of a finite coordinate projection

Let `a i ∈ Lᵖ(μ)` be scalar coordinates with biorthogonal tests `b i ∈ L^{p'}(μ)`, `1 ≤ p ≤ ∞`, and
let `t` be a finite set of indices. The truncation `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) • f` of
`Lᵖ(μ; E)` (`TauCeti.BiorthogonalAt.truncation`) is the projection onto the coefficient sums with
indices in `t`. We compute its norm from finite tuples of vectors alone.

For a tuple `x` in `E` let `N x = ‖∑ i ∈ t, a i • x i‖_p` be the norm of its coefficient sum, and
let the *dual test* `D x` be the supremum of `|∑ i ∈ t, y i (x i)|` over the tuples `y` in `E⋆` with
`‖∑ i ∈ t, conj (b i) • y i‖_{p'} ≤ 1`. In terms of `TauCeti.jointSumNorm` and
`TauCeti.jointDualNorm`, `D x` is the joint dual norm of the image of `x` in `E⋆⋆` for the
coordinates `conj (b i)`. Hölder's inequality gives `D x ≤ N x`
(`TauCeti.BiorthogonalAt.jointDualNorm_inclusionInDoubleDual_le_jointSumNorm`).

* The norm of the truncation is the best constant `K` in the converse inequality `N x ≤ K * D x`,
  that is, the supremum of the ratios `N x / D x`
  (`TauCeti.BiorthogonalAt.enorm_truncation_eq_iSup`).
  The two halves are `TauCeti.BiorthogonalAt.jointSumNorm_le_enorm_truncation_mul_jointDualNorm`
  and `TauCeti.BiorthogonalAt.enorm_truncation_le_of_forall_jointSumNorm_le`.
* In the upper bound for `N x` the tests `y` may be restricted to a linear subspace of `E⋆` that
  norms `E` (`TauCeti.BiorthogonalAt.jointSumNorm_le_enorm_truncation_mul`), for example to `X`
  itself if `E = X⋆`.
* If the coefficient sums of one system are at most `A` times those of another for vectors in `E`,
  and the sums of the conjugated tests at most `B` times those of the other for functionals in `E⋆`,
  then the norm of the truncation for the first system is at most `A * B` times that for the second
  (`TauCeti.BiorthogonalAt.enorm_truncation_le_mul_mul_of_forall_jointSumNorm_le`). The measure
  spaces and the exponents of the two systems may be different.

* The truncation of `L^{p'}(μ; E⋆)` for the exchanged system, with coordinates `conj (b i)` and
  tests `conj (a i)`, has at most the norm of the truncation of `Lᵖ(μ; E)`
  (`TauCeti.BiorthogonalAt.enorm_truncation_strongDual_le`). Here `μ` is assumed to be semifinite
  only for `p = 1`.

For `1 < p < ∞` the measure space is arbitrary. At the endpoints the bounds for `N x`, and hence the
exact formula, need a condition on `μ`: it is assumed to be semifinite, that is, every measurable
set of nonzero measure contains one of finite nonzero measure. In the comparison of two systems this
condition concerns only the system whose truncation gives the upper bound. The bound
`TauCeti.BiorthogonalAt.enorm_truncation_le_of_forall_jointSumNorm_le` does not need it.

The tuples are indexed by any finite type `κ` with an equivalence `κ ≃ t`, such as `t` itself,
`Fin t.card`, or the full index type if `t = Finset.univ`.

For the upper bound, test the coefficient sum of `x` against a simple function `g` with values in
the norming subspace. The pairing is `∑ i, y i (x i)` for the moments `y i = ∫ a i • g`. These lie
in the subspace, and `∑ i, conj (b i) • y i` represents the functional `f ↦ ∫ g (P f)`, where `P` is
the truncation, so its norm is at most `‖P‖ ‖g‖_{p'}`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.1–7.4.6, pp. 109–113, and pp. 121–122.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace TauCeti.BiorthogonalAt

variable {Ω ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜} {t : Finset ι}

omit [Fintype κ] [Fact (1 ≤ p)] in
/-- The coordinates and tests with indices in `t`, reindexed by `e`, are biorthogonal. -/
private theorem comp_coe_equiv (h : BiorthogonalAt a b p μ) (e : κ ≃ t) :
    BiorthogonalAt (fun k ↦ a (e k)) (fun k ↦ b (e k)) p μ :=
  h.comp_injective (Subtype.val_injective.comp e.injective)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The norm of the truncation of `f` is the norm of the coefficient sum of the coefficients
`∫ conj (b i) • f` with `i ∈ t`. -/
theorem enorm_truncation_apply (h : BiorthogonalAt a b p μ) (e : κ ≃ t) (f : Lp E p μ) :
    ‖h.truncation E t f‖ₑ =
      jointSumNorm (fun k ↦ a (e k)) p μ (fun k ↦ ∫ ω, conj (b (e k) ω) • f ω ∂μ) := by
  rw [truncation_apply, eNorm_sum_chaosTerm, jointSumNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(ae_ball_iff t.countable_toSet).2 fun i _ ↦ h.coeFn_coord i] with ω hω
  rw [← Finset.sum_coe_sort t, ← e.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hω _ (e k).property]

/-- **The projection on the dual side.** For `g ∈ L^{p'}(μ; E⋆)`, the norm in `L^{p'}(μ; E⋆)` of
the sum of the moments `∫ a i • g` with the coordinates `conj (b i)`, `i ∈ t`, is at most the norm
of the truncation of `Lᵖ(μ; E)` times the norm of `g`. For `p = 1` the measure is assumed to be
semifinite. -/
theorem jointSumNorm_integral_smul_le (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    (hp : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    {g : Ω → StrongDual 𝕜 E} (hg : MemLp g p.conjExponent μ) :
    jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ
        (fun k ↦ ∫ ω, a (e k) ω • g ω ∂μ) ≤
      ‖h.truncation E t‖ₑ * eLpNorm g p.conjExponent μ := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  set y : κ → StrongDual 𝕜 E := fun k ↦ ∫ ω, a (e k) ω • g ω ∂μ
  have hG : MemLp (fun ω ↦ ∑ k, conj (b (e k) ω) • y k) p.conjExponent μ :=
    memLp_sum_smul_const (fun k ↦ (h.memLp_right (e k)).star) y
  have hnorm {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate p] (G : Lp (StrongDual 𝕜 E) q μ) :
      ‖bochnerDualMap 𝕜 E μ p q G‖ = ‖G‖ := by
    rcases eq_or_ne p 1 with rfl | hp1
    · obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
      exact norm_bochnerDualMap_one (hp.resolve_left (· rfl)) G
    · exact norm_bochnerDualMap_of_ne_top ((ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1) G
  -- The sum represents the functional `f ↦ ∫ g (P f)`, where `P` is the truncation.
  rw [jointSumNorm_def, ← Lp.eNorm_toLp hG, ← ofReal_norm, ← hnorm, ofReal_norm]
  refine opENorm_le_bound _ fun f ↦ ?_
  rw [bochnerDualMap_apply_of_ae_eq hG.coeFn_toLp .rfl,
    ← sum_apply_integral_smul (a := fun k ω ↦ conj (b (e k) ω)) (p := p.conjExponent) (q := p)
      (fun k ↦ (h.memLp_right (e k)).star) (Lp.memLp f),
    sum_integral_smul_apply (fun k ↦ h.memLp_left (e k)) hg, mul_right_comm, mul_comm]
  calc _ ≤ eLpNorm g p.conjExponent μ * ‖h.truncation E t f‖ₑ := by
        rw [h.enorm_truncation_apply e, jointSumNorm_def]
        exact enorm_integral_clm_apply_le
    _ ≤ _ := by gcongr; exact (h.truncation E t).le_opENorm f

/-- **Truncations on the dual space.** Let `a` and `b` be biorthogonal at `p`. The truncation of
`L^{p'}(μ; E⋆)` for the coordinates `conj (b i)` and the tests `conj (a i)` has at most the norm of
the truncation of `Lᵖ(μ; E)` for `a` and `b`. For `p = 1` the measure is assumed to be
semifinite. -/
theorem enorm_truncation_strongDual_le {p' : ℝ≥0∞} [Fact (1 ≤ p')] [p.HolderConjugate p']
    (h : BiorthogonalAt a b p μ)
    (h' : BiorthogonalAt (fun i ω ↦ conj (b i ω)) (fun i ω ↦ conj (a i ω)) p' μ)
    (hp : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞) :
    ‖h'.truncation (StrongDual 𝕜 E) t‖ₑ ≤ ‖h.truncation E t‖ₑ := by
  obtain rfl : p.conjExponent = p' := ENNReal.HolderConjugate.conjExponent_eq
  refine opENorm_le_bound _ fun g ↦ ?_
  rw [h'.enorm_truncation_apply (.refl _), Lp.eNorm_def]
  simpa only [RCLike.conj_conj] using h.jointSumNorm_integral_smul_le (.refl _) hp (Lp.memLp g)

/-- **Testing coefficient sums on a norming subspace.** Let `Y` be a linear subspace of `E⋆` that
norms `E`, not necessarily closed. If `|∑ k, y k (x k)| ≤ C * ‖∑ k, conj (b k) • y k‖_{p'}` for all
tuples `y` in `Y`, then `‖∑ k, a k • x k‖_p` is at most `C` times the norm of the truncation. The
measure is assumed to be semifinite for `p = 1` and for `p = ∞`. -/
theorem jointSumNorm_le_enorm_truncation_mul (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    (hμ : p ≠ 1 ∧ p ≠ ∞ ∨
      ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    {Y : Submodule 𝕜 (StrongDual 𝕜 E)}
    (hY : ∀ x : E, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {x : κ → E} {C : ℝ≥0∞}
    (hC : ∀ y : κ → StrongDual 𝕜 E, (∀ k, y k ∈ Y) → ‖∑ k, y k (x k)‖ₑ ≤
      C * jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ y) :
    jointSumNorm (fun k ↦ a (e k)) p μ x ≤ ‖h.truncation E t‖ₑ * C := by
  have ha (k : κ) : MemLp (a (e k)) p μ := h.memLp_left (e k)
  have hx : MemLp (fun ω ↦ ∑ k, a (e k) ω • x k) p μ := memLp_sum_smul_const ha x
  rw [jointSumNorm_def]
  -- It suffices to test the sum against integrable simple functions with values in `Y`.
  have key (g : SimpleFunc Ω (StrongDual 𝕜 E)) (hgY : ∀ ω, g ω ∈ Y) (hg : Integrable g μ) :
      ‖∫ ω, g ω (∑ k, a (e k) ω • x k) ∂μ‖ₑ ≤
        ‖h.truncation E t‖ₑ * C * eLpNorm g p.conjExponent μ := by
    have hg' : MemLp g p.conjExponent μ := SimpleFunc.memLp_of_integrable hg _
    rw [← sum_integral_smul_apply ha hg']
    refine (hC _ fun k ↦ ?_).trans ?_
    · -- The moments of `g` lie in the finite-dimensional span of its range.
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range g)) :=
        FiniteDimensional.span_of_finite 𝕜 g.finite_range
      exact Submodule.span_le.2 (Set.range_subset_iff.2 hgY) <|
        integral_mem_of_isClosed (Submodule.isClosed_of_finiteDimensional _) <|
          .of_forall fun ω ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ω, rfl⟩)
    · rw [mul_comm _ C, mul_assoc]
      gcongr
      exact h.jointSumNorm_integral_smul_le e (hμ.imp_left And.left) hg'
  rcases eq_or_ne p ∞ with rfl | hp
  · have h1 : (∞ : ℝ≥0∞).conjExponent = 1 := ENNReal.HolderConjugate.conjExponent_eq
    simp only [h1] at key
    exact hx.aestronglyMeasurable
      |>.eLpNorm_top_le_of_forall_enorm_integral_apply_le_of_semifinite
        (hμ.resolve_left fun hp ↦ hp.2 rfl) hY key
  · exact hx.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top hY hp key

/-- **The norm of the truncation bounds coefficient sums by their dual tests.** The norm of the
coefficient sum of `x` is at most the norm of the truncation times the dual test of `x`. The measure
is assumed to be semifinite for `p = 1` and for `p = ∞`. -/
theorem jointSumNorm_le_enorm_truncation_mul_jointDualNorm (h : BiorthogonalAt a b p μ)
    (e : κ ≃ t)
    (hμ : p ≠ 1 ∧ p ≠ ∞ ∨
      ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    (x : κ → E) :
    jointSumNorm (fun k ↦ a (e k)) p μ x ≤ ‖h.truncation E t‖ₑ *
      jointDualNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ
        (fun k ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (x k)) := by
  refine h.jointSumNorm_le_enorm_truncation_mul e hμ (Y := ⊤) (fun x r hr ↦ ?_) fun y _ ↦ ?_
  · obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' 𝕜 x
    exact ⟨φ, trivial, hφ, by simpa [hφx] using hr⟩
  · simpa only [NormedSpace.dual_def] using enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm
      (f := fun k ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (x k))
      ((h.comp_coe_equiv e).jointDualNorm_conj_ne_top _)
      (jointSumNorm_ne_top (fun k ↦ (h.memLp_right (e k)).star) y)

/-- If the norm of every coefficient sum is at most `C` times the dual test of its vectors, then the
truncation has norm at most `C`. -/
theorem enorm_truncation_le_of_forall_jointSumNorm_le (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    {C : ℝ≥0∞} (hC : ∀ x : κ → E, jointSumNorm (fun k ↦ a (e k)) p μ x ≤
      C * jointDualNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ
        (fun k ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (x k))) :
    ‖h.truncation E t‖ₑ ≤ C := by
  refine opENorm_le_bound _ fun f ↦ ?_
  rw [h.enorm_truncation_apply e]
  refine (hC _).trans ?_
  gcongr
  -- The dual test of the coefficients of `f` is at most `‖f‖`, by Hölder's inequality.
  refine jointDualNorm_le_iff.2 fun y hy ↦ ?_
  simp only [NormedSpace.dual_def]
  rw [jointSumNorm_def] at hy
  rw [sum_apply_integral_smul (a := fun k ω ↦ conj (b (e k) ω)) (p := p.conjExponent) (q := p)
    (fun k ↦ (h.memLp_right (e k)).star) (Lp.memLp f), Lp.eNorm_def]
  exact enorm_integral_clm_apply_le.trans (mul_le_of_le_one_left' hy)

/-- **The exact norm of a truncation.** The projection of `Lᵖ(μ; E)` onto the coefficient sums with
indices in `t` has norm equal to the supremum, over the tuples `x` of vectors, of the ratio of the
norm of the coefficient sum of `x` and the dual test of `x`. Ratios `0 / 0` count as `0`. The
measure is assumed to be semifinite for `p = 1` and for `p = ∞`. -/
theorem enorm_truncation_eq_iSup (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    (hμ : p ≠ 1 ∧ p ≠ ∞ ∨
      ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞) :
    ‖h.truncation E t‖ₑ = ⨆ x : κ → E, jointSumNorm (fun k ↦ a (e k)) p μ x /
      jointDualNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ
        (fun k ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (x k)) := by
  have hle := h.jointSumNorm_le_enorm_truncation_mul_jointDualNorm (E := E) e hμ
  refine le_antisymm (h.enorm_truncation_le_of_forall_jointSumNorm_le e fun x ↦ ?_)
    (iSup_le fun x ↦ ENNReal.div_le_of_le_mul (hle x))
  refine (ENNReal.div_mul_cancel' (fun h0 ↦ ?_) fun hx ↦
    absurd hx ((h.comp_coe_equiv e).jointDualNorm_conj_ne_top fun k ↦
      NormedSpace.inclusionInDoubleDual 𝕜 E (x k))).ge.trans ?_
  · simpa [h0] using hle x
  · gcongr
    exact le_iSup (fun x : κ → E ↦ jointSumNorm (fun k ↦ a (e k)) p μ x /
      jointDualNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ
        (fun k ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (x k))) x

/-- **Comparison of truncations of two biorthogonal systems.** Let `(a, b)` at `p` on `μ` and
`(a', b')` at `p'` on `μ'` be biorthogonal systems, and let `t` and `t'` be sets of equally many
indices. If the coefficient sums of the second system are at most `A` times those of the first for
vectors in `E`, and the sums of its conjugated tests are at most `B` times those of the first for
functionals in `E⋆`, then the norm of the second truncation is at most `A * B` times that of the
first. The measure `μ` of the first system is assumed to be semifinite for `p = 1` and for `p = ∞`;
nothing is assumed about `μ'`. -/
theorem enorm_truncation_le_mul_mul_of_forall_jointSumNorm_le {Ω' ι' : Type*}
    [MeasurableSpace Ω'] {μ' : Measure Ω'} {p' : ℝ≥0∞} [Fact (1 ≤ p')] {a' b' : ι' → Ω' → 𝕜}
    {t' : Finset ι'} (h : BiorthogonalAt a b p μ) (h' : BiorthogonalAt a' b' p' μ')
    (e : κ ≃ t) (e' : κ ≃ t')
    (hμ : p ≠ 1 ∧ p ≠ ∞ ∨
      ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    {A B : ℝ≥0∞}
    (hA : ∀ x : κ → E, jointSumNorm (fun k ↦ a' (e' k)) p' μ' x ≤
      A * jointSumNorm (fun k ↦ a (e k)) p μ x)
    (hB : ∀ y : κ → StrongDual 𝕜 E,
      jointSumNorm (fun k ω ↦ conj (b' (e' k) ω)) p'.conjExponent μ' y ≤
        B * jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ y) :
    ‖h'.truncation E t'‖ₑ ≤ A * B * ‖h.truncation E t‖ₑ := by
  refine h'.enorm_truncation_le_of_forall_jointSumNorm_le e' fun x ↦ ?_
  have hD := jointDualNorm_le_mul_jointDualNorm
    ((h'.comp_coe_equiv e').jointDualNorm_conj_ne_top
      fun k ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (x k))
    (jointSumNorm_ne_top fun k ↦ (h'.memLp_right (e' k)).star) hB
  calc jointSumNorm (fun k ↦ a' (e' k)) p' μ' x
      ≤ A * (‖h.truncation E t‖ₑ * (B * _)) := (hA x).trans <| by
        gcongr
        exact (h.jointSumNorm_le_enorm_truncation_mul_jointDualNorm e hμ x).trans (by gcongr)
    _ = A * B * ‖h.truncation E t‖ₑ * _ := by ring

end TauCeti.BiorthogonalAt
