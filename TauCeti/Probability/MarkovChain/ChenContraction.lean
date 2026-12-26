/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.MarkovChain.AbsoluteSpectralGap
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Stochastic

/-!
# Chen's theorem: Wasserstein contraction and the absolute spectral gap

Let `κ` be a Markov kernel on a space `S` carrying an extended pseudometric, and suppose that one
step contracts the `p`-Wasserstein distance between rows by a factor `θ : ℝ≥0` for some `1 ≤ p`:

```text
W_p (κ x, κ y) ≤ θ * edist x y    for all x, y : S.
```

Then the Markov operator `f ↦ (fun x ↦ ∫ y, f y ∂κ x)` multiplies the Lipschitz constant of any
`κ`-integrable Lipschitz map into a real normed space by at most `θ`
(`ProbabilityTheory.Kernel.lipschitzWith_integral_of_wassersteinEDist_le`).

When `S` is a finite metric space, every complex eigenvalue `z ≠ 1` of the transition matrix
`κ.transitionMatrix` has a nonconstant eigenvector `φ`, which attains a strictly positive optimal
Lipschitz constant `L > 0`. Applying the Lipschitz contraction to `φ` yields
`‖z‖ * L ≤ θ * L`, and hence `‖z‖ ≤ θ` (**Chen's theorem**,
`ProbabilityTheory.Kernel.norm_le_of_wassersteinEDist_le`). Consequently, the absolute spectral gap
satisfies `1 - θ ≤ κ.absSpectralGap`
(`ProbabilityTheory.Kernel.one_sub_le_absSpectralGap_of_wassersteinEDist_le`), and is strictly
positive whenever `θ < 1`.

Unlike the statement in Levin–Peres, no assumption `θ < 1` is needed for the eigenvalue and gap
bounds, and the finite-metric-space results require no `MeasurableSingletonClass S` assumption:
the diagonal condition `W_p (κ x, κ x) ≤ 0` already forces every row `κ x` to assign zero mass to
every non-singleton measurable atom.

## Main statements

* `ProbabilityTheory.Kernel.lipschitzWith_integral_of_wassersteinEDist_le`: one step of a
  `W_p`-contracting Markov kernel (`1 ≤ p`) multiplies the Lipschitz constant of a `κ`-integrable
  map into a real normed space by at most `θ`.
* `ProbabilityTheory.Kernel.lipschitzWith_transitionMatrix_mulVec` and
  `ProbabilityTheory.Kernel.lipschitzWith_transitionMatrix_map_mulVec`: transition-matrix forms for
  real and complex functions on a finite extended pseudometric space with measurable singletons.
* `ProbabilityTheory.Kernel.norm_le_of_wassersteinEDist_le`: **Chen's theorem** — if
  `W_p (κ x, κ y) ≤ θ * edist x y` for `1 ≤ p` on a finite metric space, then every complex
  eigenvalue `z ≠ 1` of `κ.transitionMatrix` satisfies `‖z‖ ≤ θ`.
* `ProbabilityTheory.Kernel.abs_le_of_wassersteinEDist_le`: the real-eigenvalue specialization
  `|r| ≤ θ`.
* `ProbabilityTheory.Kernel.one_sub_le_absSpectralGap_of_wassersteinEDist_le`: the absolute
  spectral gap satisfies `1 - θ ≤ κ.absSpectralGap`.
* `ProbabilityTheory.Kernel.absSpectralGap_pos_of_wassersteinEDist_le`: if `θ < 1`, then
  `0 < κ.absSpectralGap`.

## References

* M.-F. Chen, *Eigenvalues, Inequalities, and Ergodic Theory*, Springer, 2005.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Theorem 13.1 (Section 13.1, p. 180).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal Matrix NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-! ### Lipschitz contraction of one-step expectations -/

section Lipschitz

variable [PseudoEMetricSpace S]

/-- For a coupling `γ` of `μ` and `ν`, the extended norm of the difference of expectations of a
`K`-Lipschitz function is at most `K` times the `L¹(γ)` displacement. -/
private theorem enorm_integral_sub_integral_le_of_isCoupling {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {f : S → E} (hf : LipschitzWith K f) {μ ν : Measure S}
    (hμ : Integrable f μ) (hν : Integrable f ν) {γ : Measure (S × S)} (hγ : IsCoupling γ μ ν) :
    ‖∫ a, f a ∂μ - ∫ b, f b ∂ν‖ₑ ≤ K * eLpNorm (fun z : S × S ↦ edist z.fst z.snd) 1 γ := by
  rw [← hγ.integral_comp_fst hμ.aestronglyMeasurable,
    ← hγ.integral_comp_snd hν.aestronglyMeasurable,
    ← integral_sub (hγ.integrable_comp_fst hμ) (hγ.integrable_comp_snd hν)]
  have hle : ∫⁻ z, edist z.fst z.snd ∂γ ≤ eLpNorm (fun z : S × S ↦ edist z.fst z.snd) 1 γ := by
    by_cases hmeas : AEStronglyMeasurable (fun z : S × S ↦ edist z.fst z.snd) γ
    · rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
      simp only [eNorm_eq_self, le_rfl]
    · rw [eLpNorm_of_not_aestronglyMeasurable hmeas]
      exact le_top
  calc ‖∫ z, (f z.fst - f z.snd) ∂γ‖ₑ
      ≤ ∫⁻ z, ‖f z.fst - f z.snd‖ₑ ∂γ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, (K : ℝ≥0∞) * edist z.fst z.snd ∂γ :=
        lintegral_mono fun z ↦ by
          rw [← eDist_eq_eNorm_sub]
          exact hf.edist_le_mul z.fst z.snd
    _ = K * ∫⁻ z, edist z.fst z.snd ∂γ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ K * eLpNorm (fun z : S × S ↦ edist z.fst z.snd) 1 γ := by gcongr

/-- **Vector-valued weak Kantorovich–Rubinstein bound.** For probability measures `μ` and `ν`, the
extended distance between the expectations of an integrable `K`-Lipschitz map is at most
`K * W₁(μ, ν)`. -/
private theorem edist_integral_le_mul_wassersteinEDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {f : S → E} (hf : LipschitzWith K f) {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable f μ) (hν : Integrable f ν) :
    edist (∫ a, f a ∂μ) (∫ b, f b ∂ν) ≤ K * wassersteinEDist 1 μ ν := by
  rw [eDist_eq_eNorm_sub]
  rcases eq_or_ne K 0 with rfl | hK
  · have h := enorm_integral_sub_integral_le_of_isCoupling hf hμ hν (isCoupling_prod μ ν)
    simpa using h
  · have hK0 : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hK
    by_contra hbound
    have hlt : wassersteinEDist 1 μ ν < ‖∫ a, f a ∂μ - ∫ b, f b ∂ν‖ₑ / K :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hK0) (Or.inl ENNReal.coe_ne_top)).2
        (by simpa only [mul_comm] using lt_of_not_ge hbound)
    obtain ⟨γ, hγ, hγlt⟩ := wassersteinEDist_lt_iff.1 hlt
    have hobj : (K : ℝ≥0∞) * eLpNorm (fun z : S × S ↦ edist z.fst z.snd) 1 γ <
        ‖∫ a, f a ∂μ - ∫ b, f b ∂ν‖ₑ := by
      simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hγlt
    exact (enorm_integral_sub_integral_le_of_isCoupling hf hμ hν hγ).not_gt hobj

/-- **Lipschitz contraction of a Markov kernel.** On an extended pseudometric space, if the rows
of a Markov kernel `κ` satisfy `W_p (κ x, κ y) ≤ θ * edist x y` for some `1 ≤ p` and `θ : ℝ≥0`,
then one step `x ↦ ∫ y, f y ∂κ x` multiplies the Lipschitz constant of any `κ`-integrable
Lipschitz map `f` into a real normed space by at most `θ`. -/
theorem lipschitzWith_integral_of_wassersteinEDist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Kernel S S} [IsMarkovKernel κ] {p : ℝ≥0∞} (hp : 1 ≤ p) {θ K : ℝ≥0}
    (hθ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ θ * edist x y) {f : S → E}
    (hf : LipschitzWith K f) (hint : ∀ x, Integrable f (κ x)) :
    LipschitzWith (θ * K) fun x ↦ ∫ y, f y ∂κ x := by
  intro x y
  have h1 : wassersteinEDist 1 (κ x) (κ y) ≤ θ * edist x y :=
    (wassersteinEDist_mono_exponent hp (κ x) (κ y)).trans (hθ x y)
  calc edist (∫ a, f a ∂κ x) (∫ b, f b ∂κ y)
      ≤ K * wassersteinEDist 1 (κ x) (κ y) :=
        edist_integral_le_mul_wassersteinEDist hf (hint x) (hint y)
    _ ≤ K * (θ * edist x y) := by gcongr
    _ = ((θ * K : ℝ≥0) : ℝ≥0∞) * edist x y := by
        rw [ENNReal.coe_mul]
        ring

/-- On a finite extended pseudometric space with measurable singletons, a `W_p`-contracting Markov
kernel (`1 ≤ p`) multiplies the Lipschitz constant of a real function by at most `θ` under its
transition matrix. -/
theorem lipschitzWith_transitionMatrix_mulVec [Fintype S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {p : ℝ≥0∞} (hp : 1 ≤ p) {θ K : ℝ≥0}
    (hθ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ θ * edist x y) {f : S → ℝ}
    (hf : LipschitzWith K f) :
    LipschitzWith (θ * K) (κ.transitionMatrix *ᵥ f) := by
  rw [transitionMatrix_mulVec]
  exact lipschitzWith_integral_of_wassersteinEDist_le hp hθ hf fun _ ↦ Integrable.of_finite

/-- On a finite extended pseudometric space with measurable singletons, a `W_p`-contracting Markov
kernel (`1 ≤ p`) multiplies the Lipschitz constant of a complex function by at most `θ` under its
complexified transition matrix. -/
theorem lipschitzWith_transitionMatrix_map_mulVec [Fintype S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {p : ℝ≥0∞} (hp : 1 ≤ p) {θ K : ℝ≥0}
    (hθ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ θ * edist x y) {f : S → ℂ}
    (hf : LipschitzWith K f) :
    LipschitzWith (θ * K) (κ.transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ f) := by
  have heq : κ.transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ f = fun x ↦ ∫ y, f y ∂κ x := by
    funext x
    simp [Matrix.mulVec, dotProduct, integral_fintype Integrable.of_finite, Complex.real_smul]
  rw [heq]
  exact lipschitzWith_integral_of_wassersteinEDist_le hp hθ hf fun _ ↦ Integrable.of_finite

end Lipschitz

/-! ### Measurable atoms on a finite metric space -/

section Atoms

/-- The measurable atom of `a`: the intersection of all measurable sets containing `a`. -/
private def measurableAtom (a : S) : Set S :=
  ⋂₀ {s : Set S | MeasurableSet s ∧ a ∈ s}

private theorem mem_measurableAtom (a : S) : a ∈ measurableAtom a :=
  Set.mem_sInter.2 fun _ hs ↦ hs.right

private theorem measurableSet_measurableAtom [Finite S] (a : S) :
    MeasurableSet (measurableAtom a) :=
  MeasurableSet.sInter (Set.toFinite _).countable fun _ hs ↦ hs.left

private theorem measurableAtom_subset_of_mem {a : S} {s : Set S} (hs : MeasurableSet s)
    (ha : a ∈ s) : measurableAtom a ⊆ s :=
  Set.sInter_subset_of_mem ⟨hs, ha⟩

private theorem measurableAtom_eq_of_mem [Finite S] {a b : S} (hb : b ∈ measurableAtom a) :
    measurableAtom b = measurableAtom a := by
  refine subset_antisymm (measurableAtom_subset_of_mem (measurableSet_measurableAtom a) hb) ?_
  refine measurableAtom_subset_of_mem (measurableSet_measurableAtom b) ?_
  by_contra ha
  have hsub : measurableAtom a ⊆ (measurableAtom b)ᶜ :=
    measurableAtom_subset_of_mem (measurableSet_measurableAtom b).compl ha
  exact hsub hb (mem_measurableAtom b)

/-- On a finite metric space, if `edist` is a.e. strongly measurable for a measure `π` on `S × S`,
then `π` assigns zero mass to the square of any non-singleton measurable atom. -/
private theorem measure_prod_measurableAtom_eq_zero [Finite S] [MetricSpace S]
    {π : Measure (S × S)}
    (hmeas : AEStronglyMeasurable (fun z : S × S ↦ edist z.fst z.snd) π) {a b : S}
    (hb : b ∈ measurableAtom a) (hab : a ≠ b) :
    π (measurableAtom a ×ˢ measurableAtom a) = 0 := by
  obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null hmeas.ae_eq_mk
  refine measure_mono_null (fun z hz ↦ ?_) hN0
  by_contra hzN
  have hs₁ : MeasurableSet {u : S | (u, z.snd) ∉ N} :=
    (hNm.preimage (measurable_id.prodMk measurable_const)).compl
  have hay : (a, z.snd) ∉ N := by
    have h1 : measurableAtom z.fst ⊆ {u : S | (u, z.snd) ∉ N} :=
      measurableAtom_subset_of_mem hs₁ hzN
    rw [measurableAtom_eq_of_mem hz.left] at h1
    exact h1 (mem_measurableAtom a)
  have hs₂ : MeasurableSet {v : S | (a, v) ∉ N} :=
    (hNm.preimage (measurable_const.prodMk measurable_id)).compl
  have h2 : measurableAtom a ⊆ {v : S | (a, v) ∉ N} := by
    rw [← measurableAtom_eq_of_mem hz.right]
    exact measurableAtom_subset_of_mem hs₂ hay
  have haa : edist a a = hmeas.mk _ (a, a) := by
    by_contra hne
    exact h2 (mem_measurableAtom a) (hsubN hne)
  have hab_eq : edist a b = hmeas.mk _ (a, b) := by
    by_contra hne
    exact h2 hb (hsubN hne)
  have hg : Measurable fun v : S ↦ hmeas.mk (fun p : S × S ↦ edist p.fst p.snd) (a, v) :=
    hmeas.measurable_mk.comp (measurable_const.prodMk measurable_id)
  have hconst : hmeas.mk (fun p : S × S ↦ edist p.fst p.snd) (a, b) =
      hmeas.mk (fun p : S × S ↦ edist p.fst p.snd) (a, a) := by
    have hs₃ : MeasurableSet {v : S |
        hmeas.mk (fun p : S × S ↦ edist p.fst p.snd) (a, v) =
          hmeas.mk (fun p : S × S ↦ edist p.fst p.snd) (a, a)} :=
      hg (measurableSet_singleton _)
    exact measurableAtom_subset_of_mem hs₃ rfl hb
  have hzero : edist a b = 0 := by rw [hab_eq, hconst, ← haa, edist_self]
  exact hab (edist_eq_zero.1 hzero)

/-- On a finite metric space, a measure `μ` with `W₁(μ, μ) = 0` gives mass zero to every
non-singleton measurable atom. -/
private theorem measure_measurableAtom_eq_zero_of_wassersteinEDist_self [Finite S]
    [MetricSpace S] {μ : Measure S} (h0 : wassersteinEDist 1 μ μ = 0) {a b : S}
    (hb : b ∈ measurableAtom a) (hab : a ≠ b) : μ (measurableAtom a) = 0 := by
  classical
  have := Fintype.ofFinite S
  by_contra hpos
  let off : Finset (S × S) := Finset.univ.offDiag
  have hoff : off.Nonempty := ⟨(a, b), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
    hab⟩⟩
  let δ : ℝ≥0∞ := off.inf' hoff fun z ↦ edist z.fst z.snd
  have hδpos : 0 < δ := (Finset.lt_inf'_iff hoff).2 fun z hz ↦
    edist_pos.2 (Finset.mem_offDiag.1 hz).right.right
  have hεpos : 0 < min (δ * μ (measurableAtom a)) 1 :=
    lt_min (ENNReal.mul_pos hδpos.ne' hpos) zero_lt_one
  obtain ⟨π, hπ, hπlt⟩ := wassersteinEDist_lt_iff.1 (h0.trans_lt hεpos)
  have hmeas : AEStronglyMeasurable (fun z : S × S ↦ edist z.fst z.snd) π := by
    by_contra hnm
    rw [eLpNorm_of_not_aestronglyMeasurable hnm] at hπlt
    exact (lt_of_lt_of_le hπlt (min_le_right _ _)).not_ge le_top
  have hdiag : π (measurableAtom a ×ˢ measurableAtom a) = 0 :=
    measure_prod_measurableAtom_eq_zero hmeas hb hab
  have hcov : μ (measurableAtom a) ≤ π (measurableAtom a ×ˢ (measurableAtom a)ᶜ) := by
    rw [← hπ.measure_prod_univ (measurableSet_measurableAtom a)]
    have hsub : measurableAtom a ×ˢ univ ⊆
        (measurableAtom a ×ˢ measurableAtom a) ∪ (measurableAtom a ×ˢ (measurableAtom a)ᶜ) := by
      intro z hz
      by_cases h2 : z.snd ∈ measurableAtom a
      · exact Or.inl ⟨hz.left, h2⟩
      · exact Or.inr ⟨hz.left, h2⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hdiag, zero_add]))
  have hlb : δ * μ (measurableAtom a) ≤ eLpNorm (fun z : S × S ↦ edist z.fst z.snd) 1 π := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
    simp only [eNorm_eq_self]
    calc δ * μ (measurableAtom a)
        ≤ δ * π (measurableAtom a ×ˢ (measurableAtom a)ᶜ) := by gcongr
      _ = ∫⁻ _ in measurableAtom a ×ˢ (measurableAtom a)ᶜ, δ ∂π :=
          (MeasureTheory.setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in measurableAtom a ×ˢ (measurableAtom a)ᶜ, edist z.fst z.snd ∂π := by
          refine setLIntegral_mono'
            ((measurableSet_measurableAtom a).prod (measurableSet_measurableAtom a).compl)
            fun z hz ↦ Finset.inf'_le (f := fun p : S × S ↦ edist p.fst p.snd) ?_
          exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
            fun heq ↦ hz.right (heq ▸ hz.left)⟩
      _ ≤ ∫⁻ z, edist z.fst z.snd ∂π := setLIntegral_le_lintegral _ _
  exact (hπlt.trans_le (min_le_left _ _)).not_ge hlb

/-- On a finite metric space, a measure `μ` with `W₁(μ, μ) = 0` vanishes outside the set of points
whose singletons are measurable. -/
private theorem measure_compl_measurableSingletons_eq_zero [Finite S] [MetricSpace S]
    {μ : Measure S} (h0 : wassersteinEDist 1 μ μ = 0) :
    μ {a : S | MeasurableSet ({a} : Set S)}ᶜ = 0 := by
  let G : Set S := {a : S | MeasurableSet ({a} : Set S)}
  have hnull (a : S) (ha : a ∉ G) : μ (measurableAtom a) = 0 := by
    have hne : measurableAtom a ≠ {a} := fun h ↦ by
      have hm : MeasurableSet ({a} : Set S) := h ▸ measurableSet_measurableAtom a
      exact ha hm
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ measurableAtom a, a ≠ b := by
      by_contra hall
      push Not at hall
      refine hne (subset_antisymm (fun x hx ↦ ?_)
        (Set.singleton_subset_iff.2 (mem_measurableAtom a)))
      exact Set.mem_singleton_iff.2 (hall x hx).symm
    exact measure_measurableAtom_eq_zero_of_wassersteinEDist_self h0 hb hab
  refine measure_mono_null (fun a ha ↦ Set.mem_biUnion ha (mem_measurableAtom a)) ?_
  exact (measure_biUnion_null_iff (Set.toFinite Gᶜ).countable).2 hnull

/-- On a finite metric space, if `μ` is finite and `W₁(μ, μ) = 0`, then every function into a real
normed space is `μ`-integrable and integrates to `∑ y, μ.real {y} • f y`. -/
private theorem integrable_and_integral_eq_sum_of_wassersteinEDist_self [Fintype S]
    [MetricSpace S] {μ : Measure S} [IsFiniteMeasure μ] (h0 : wassersteinEDist 1 μ μ = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : S → E) :
    Integrable f μ ∧ ∫ y, f y ∂μ = ∑ y, μ.real {y} • f y := by
  classical
  let G : Set S := {a : S | MeasurableSet ({a} : Set S)}
  have hGc : μ Gᶜ = 0 := measure_compl_measurableSingletons_eq_zero h0
  have hae : f =ᵐ[μ] G.indicator f := by
    filter_upwards [compl_mem_ae_iff.2 hGc] with x hx
    have hx' : x ∈ G := by simpa using hx
    exact (Set.indicator_of_mem hx' f).symm
  have hsum_ind : G.indicator f =
      fun x ↦ ∑ a ∈ G.toFinset, ({a} : Set S).indicator (fun _ ↦ f a) x := by
    funext x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx, Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 (Ne.symm hax))]
      · intro hx'
        exact absurd (Set.mem_toFinset.2 hx) hx'
    · rw [Set.indicator_of_notMem hx]
      refine (Finset.sum_eq_zero fun a ha ↦ ?_).symm
      have hxa : x ≠ a := fun h ↦ hx (h ▸ Set.mem_toFinset.1 ha)
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hxa)]
  have hint_term (a : S) (ha : a ∈ G.toFinset) :
      Integrable (({a} : Set S).indicator (fun _ ↦ f a)) μ :=
    (integrable_const (f a)).indicator (Set.mem_toFinset.1 ha)
  have hintG : Integrable (G.indicator f) μ := by
    rw [hsum_ind]
    exact integrable_finsetSum _ hint_term
  refine ⟨hintG.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hsum_ind, integral_finsetSum _ hint_term]
  have hcalc : ∑ a ∈ G.toFinset, ∫ x, ({a} : Set S).indicator (fun _ ↦ f a) x ∂μ =
      ∑ a ∈ G.toFinset, μ.real {a} • f a :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [integral_indicator_const _ (Set.mem_toFinset.1 ha)]
  rw [hcalc]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  have haGc : a ∈ Gᶜ := by simpa [Set.mem_toFinset] using ha
  have hma : μ {a} = 0 := measure_mono_null (Set.singleton_subset_iff.2 haGc) hGc
  simp [measureReal_def, hma]

/-- On a finite metric space, a Markov kernel whose rows satisfy `W₁(κ x, κ x) = 0` has a
row-stochastic transition matrix, even without `MeasurableSingletonClass S`. -/
private theorem transitionMatrix_mem_rowStochastic_of_wassersteinEDist_self [Fintype S]
    [DecidableEq S] [MetricSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    (h0 : ∀ x, wassersteinEDist 1 (κ x) (κ x) = 0) :
    κ.transitionMatrix ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y ↦ κ.transitionMatrix_nonneg x y, fun x ↦ ?_⟩
  have h := (integrable_and_integral_eq_sum_of_wassersteinEDist_self (h0 x)
    (fun _ : S ↦ (1 : ℝ))).right
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  simpa [transitionMatrix_apply] using h.symm

end Atoms

/-! ### Chen's theorem and the absolute spectral gap -/

section Chen

variable [Fintype S] [DecidableEq S] [MetricSpace S]

/-- Every nonconstant map from a finite metric space to a normed group attains a strictly positive
optimal Lipschitz constant at some pair of distinct points. -/
private theorem exists_pos_lipschitzWith_attained {S : Type*} [Finite S] [MetricSpace S]
    {E : Type*} [NormedAddCommGroup E] {v : S → E} (hnc : ∃ x y, v x ≠ v y) :
    ∃ (L : ℝ≥0) (x y : S), 0 < L ∧ x ≠ y ∧ LipschitzWith L v ∧ ‖v x - v y‖ = L * dist x y := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨x₀, y₀, hxy₀⟩ := hnc
  have hne₀ : x₀ ≠ y₀ := fun h ↦ hxy₀ (congrArg v h)
  let off : Finset (S × S) := Finset.univ.offDiag
  have hoff : off.Nonempty := ⟨(x₀, y₀), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
    hne₀⟩⟩
  let r : S × S → ℝ≥0 := fun p ↦ ‖v p.fst - v p.snd‖₊ / nnDist p.fst p.snd
  have hnnpos {a b : S} (hab : a ≠ b) : 0 < nnDist a b :=
    NNReal.coe_pos.1 (by simpa [coe_nnDist] using dist_pos.2 hab)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hoff r
  let L : ℝ≥0 := off.sup' hoff r
  have hLpos : 0 < L :=
    (div_pos (nnNorm_pos.2 (sub_ne_zero.2 hxy₀)) (hnnpos hne₀)).trans_le
      (Finset.le_sup' (b := (x₀, y₀)) r
        (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne₀⟩))
  have hpne : p.fst ≠ p.snd := (Finset.mem_offDiag.1 hp).right.right
  have hLip : LipschitzWith L v := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rcases eq_or_ne a b with rfl | hab
    · simp
    · have hle : r (a, b) ≤ L :=
        Finset.le_sup' r (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩)
      have hmul : ‖v a - v b‖₊ ≤ L * nnDist a b := (div_le_iff₀ (hnnpos hab)).1 hle
      simpa only [dist_eq_norm, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnDist]
        using hmul
  have hatt : ‖v p.fst - v p.snd‖ = (L : ℝ) * dist p.fst p.snd := by
    have hmul : ‖v p.fst - v p.snd‖₊ = L * nnDist p.fst p.snd := by
      rw [show L = r p from hmax, div_mul_cancel₀ _ (hnnpos hpne).ne']
    simpa only [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_mul, coe_nnDist] using hmul
  exact ⟨L, p.fst, p.snd, hLpos, hpne, hLip, hatt⟩

/-- **Chen's theorem.** Let `κ` be a Markov kernel on a finite metric space `S`, and suppose
`W_p (κ x, κ y) ≤ θ * edist x y` for all `x, y : S`, with `1 ≤ p` and `θ : ℝ≥0`. Then every
complex eigenvalue `z ≠ 1` of the transition matrix `κ.transitionMatrix` satisfies `‖z‖ ≤ θ`. -/
theorem norm_le_of_wassersteinEDist_le {κ : Kernel S S} [IsMarkovKernel κ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {θ : ℝ≥0} (hθ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ θ * edist x y) {z : ℂ}
    (hz : z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ))) (hz1 : z ≠ 1) :
    ‖z‖ ≤ θ := by
  have h0 (x : S) : wassersteinEDist 1 (κ x) (κ x) = 0 :=
    nonpos_iff_eq_zero.1 <| ((wassersteinEDist_mono_exponent hp (κ x) (κ x)).trans
      (hθ x x)).trans_eq (by simp)
  have hP : κ.transitionMatrix ∈ Matrix.rowStochastic ℝ S :=
    transitionMatrix_mem_rowStochastic_of_wassersteinEDist_self h0
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
  have hnc : ∃ x y, v x ≠ v y := by
    by_contra hall
    push Not at hall
    exact hz1 (Matrix.eq_one_of_map_mulVec_eq_smul_of_apply_eq hP hv hzv hall)
  obtain ⟨L, x, y, hLpos, hxy, hLip, hatt⟩ := exists_pos_lipschitzWith_attained hnc
  have hint (a : S) : Integrable v (κ a) :=
    (integrable_and_integral_eq_sum_of_wassersteinEDist_self (h0 a) v).left
  have hstep (a : S) : ∫ b, v b ∂κ a = z * v a := by
    have hsum := (integrable_and_integral_eq_sum_of_wassersteinEDist_self (h0 a) v).right
    have heig := congrFun hzv a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, transitionMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at heig
    simpa only [Complex.real_smul] using hsum.trans heig
  have hLip' := (lipschitzWith_integral_of_wassersteinEDist_le hp hθ hLip hint).dist_le_mul x y
  rw [hstep x, hstep y, dist_eq_norm, ← mul_sub, norm_mul, hatt, NNReal.coe_mul, mul_assoc] at hLip'
  exact le_of_mul_le_mul_right hLip' (mul_pos hLpos (dist_pos.2 hxy))

/-- **Chen's theorem for real eigenvalues.** Under `W_p (κ x, κ y) ≤ θ * edist x y` (`1 ≤ p`) on a
finite metric space, every real eigenvalue `r ≠ 1` of `κ.transitionMatrix` satisfies `|r| ≤ θ`. -/
theorem abs_le_of_wassersteinEDist_le {κ : Kernel S S} [IsMarkovKernel κ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {θ : ℝ≥0} (hθ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ θ * edist x y) {r : ℝ}
    (hr : r ∈ spectrum ℝ κ.transitionMatrix) (hr1 : r ≠ 1) :
    |r| ≤ θ := by
  simpa using norm_le_of_wassersteinEDist_le hp hθ
    (Matrix.algebraMap_mem_spectrum_map_iff.2 hr) (by simpa using hr1)

/-- **Spectral-gap lower bound from Wasserstein contraction.** If a Markov kernel `κ` on a finite
metric space satisfies `W_p (κ x, κ y) ≤ θ * edist x y` for `1 ≤ p` and `θ : ℝ≥0`, then its
absolute spectral gap satisfies `1 - θ ≤ κ.absSpectralGap`. -/
theorem one_sub_le_absSpectralGap_of_wassersteinEDist_le {κ : Kernel S S} [IsMarkovKernel κ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {θ : ℝ≥0}
    (hθ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ θ * edist x y) :
    1 - (θ : ℝ) ≤ κ.absSpectralGap := by
  rw [absSpectralGap_def]
  have hsup : sSup (norm '' (spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) \ {1})) ≤ θ :=
    Real.sSup_le (fun _ ⟨z, ⟨hz, hz1⟩, h⟩ ↦ h ▸ norm_le_of_wassersteinEDist_le hp hθ hz hz1)
      θ.coe_nonneg
  linarith

/-- Strict `W_p` contraction (`1 ≤ p`, `θ < 1`) of a Markov kernel on a finite metric space forces
its absolute spectral gap to be strictly positive. -/
theorem absSpectralGap_pos_of_wassersteinEDist_le {κ : Kernel S S} [IsMarkovKernel κ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {θ : ℝ≥0} (hθ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ θ * edist x y)
    (hθ1 : θ < 1) :
    0 < κ.absSpectralGap :=
  lt_of_lt_of_le (sub_pos.2 (by exact_mod_cast hθ1))
    (one_sub_le_absSpectralGap_of_wassersteinEDist_le hp hθ)

end Chen

/-! ### Attainment and sharpness examples -/

section Examples

/-- The discrete metric on `Bool` (`dist false true = 1`), carrying the standard discrete topology
on `Bool`. -/
@[instance_reducible]
private def boolDiscreteMetric : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun a ↦ by simp) (fun a b ↦ by cases a <;> cases b <;> simp)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
        by_cases hxy : x = y
        · exact hxy ▸ hx
        · simp [hxy] at hy⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

private theorem edist_boolDiscrete (a b : Bool) :
    @edist Bool boolDiscreteMetric.toEDist a b = if a = b then 0 else 1 := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  change edist a b = _
  rw [edist_dist]
  change ENNReal.ofReal (if a = b then 0 else 1) = _
  cases a <;> cases b <;> simp

/-- Helper: on `Bool`, the swap kernel `false ↔ true` has complex eigenvalue `-1`. -/
private theorem neg_one_mem_spectrum_swapBool :
    (-1 : ℂ) ∈ spectrum ℂ ((Kernel.deterministic (fun b : Bool ↦ !b)
      (measurable_of_countable _)).transitionMatrix.map (algebraMap ℝ ℂ)) := by
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
    ⟨fun b ↦ if b then (-1 : ℂ) else 1, fun h ↦ by simpa using congrFun h false, funext fun b ↦ ?_⟩
  cases b <;> simp [Matrix.mulVec, dotProduct, Kernel.deterministic_apply]

/-- The symmetric two-state Markov kernel with matrix `[[3/4, 1/4], [1/4, 3/4]]`. -/
private def lazySwapBool : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun b ↦
    if b then ENNReal.ofReal (1 / 4) • Measure.dirac false +
        ENNReal.ofReal (3 / 4) • Measure.dirac true
    else ENNReal.ofReal (3 / 4) • Measure.dirac false +
        ENNReal.ofReal (1 / 4) • Measure.dirac true

private theorem isMarkovKernel_lazySwapBool : IsMarkovKernel lazySwapBool := by
  have hsum1 : ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsum2 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 4) = 1 := by
    rw [add_comm, hsum1]
  refine ⟨fun b ↦ ⟨?_⟩⟩
  cases b
  · simpa [lazySwapBool, Kernel.ofFunOfCountable] using hsum1
  · simpa [lazySwapBool, Kernel.ofFunOfCountable] using hsum2

private theorem half_mem_spectrum_lazySwapBool :
    (1 / 2 : ℂ) ∈ spectrum ℂ (lazySwapBool.transitionMatrix.map (algebraMap ℝ ℂ)) := by
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
    ⟨fun b ↦ if b then (-1 : ℂ) else 1, fun h ↦ by simpa using congrFun h false, funext fun b ↦ ?_⟩
  cases b <;>
    simp [lazySwapBool, Kernel.ofFunOfCountable, Matrix.mulVec, dotProduct, measureReal_def] <;>
    norm_num

/-- Optimal coupling of the two rows of `lazySwapBool`. -/
private def lazySwapCoupling : Measure (Bool × Bool) :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (false, false) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (true, true) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (false, true)

private theorem isCoupling_lazySwapCoupling :
    IsCoupling lazySwapCoupling (lazySwapBool false) (lazySwapBool true) := by
  have h34 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) = ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  constructor <;> ext s hs
  · rw [Measure.fst_apply hs, lazySwapCoupling, lazySwapBool]
    simp only [Kernel.ofFunOfCountable, Kernel.coe_mk, Bool.false_eq_true, ↓reduceIte,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs,
      Set.indicator]
    by_cases h1 : false ∈ s <;> by_cases h2 : true ∈ s
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, Pi.one_apply, mul_one]; rw [← h34]; ring
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, add_zero]
      exact h34
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, add_zero,
        zero_add]
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, mul_zero, add_zero]
  · rw [Measure.snd_apply hs, lazySwapCoupling, lazySwapBool]
    simp only [Kernel.ofFunOfCountable, Kernel.coe_mk, ↓reduceIte, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.preimage measurable_snd), Measure.dirac_apply' _ hs,
      Set.indicator]
    by_cases h1 : false ∈ s <;> by_cases h2 : true ∈ s
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, Pi.one_apply, mul_one]; rw [← h34]; ring
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, add_zero]
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, zero_add]
      exact h34
    · simp only [Set.mem_preimage, h1, h2, ↓reduceIte, mul_zero, add_zero]

/-- Attainment at `θ = 0` and necessity of `z ≠ 1`: the constant kernel `κ _ = δ_false` on `Bool`
contracts `W₁` with factor `θ = 0`, attaining `κ.absSpectralGap = 1`, while its eigenvalue `z = 1`
has `‖(1 : ℂ)‖ = 1 > 0`. -/
example :
    let _ : MetricSpace Bool := boolDiscreteMetric
    let κ : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
    (∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (0 : ℝ≥0) * edist x y) ∧
      κ.absSpectralGap = 1 ∧
      ((1 : ℂ) ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) ∧
        (0 : ℝ≥0) < ‖(1 : ℂ)‖) := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  let κ : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
  have hθ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (0 : ℝ≥0) * edist x y := fun x y ↦ by
    simp [κ]
  have hgap : κ.absSpectralGap = 1 :=
    le_antisymm absSpectralGap_le_one (by
      simpa using one_sub_le_absSpectralGap_of_wassersteinEDist_le le_rfl hθ)
  have h1 : (1 : ℂ) ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h false), by
        simpa using Matrix.map_mulVec_const_of_mem_rowStochastic
          (𝕜 := ℂ) κ.transitionMatrix_mem_rowStochastic 1⟩
  exact ⟨hθ, hgap, h1, by simp⟩

/-- Attainment at `θ = 1`: the swap kernel on `Bool` contracts `W₁` with factor `θ = 1`, has
eigenvalue `-1` of modulus `1`, and attains `κ.absSpectralGap = 0 = 1 - 1`. -/
example :
    let _ : MetricSpace Bool := boolDiscreteMetric
    let κ : Kernel Bool Bool := Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)
    (∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (1 : ℝ≥0) * edist x y) ∧
      κ.absSpectralGap = 0 := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  let κ : Kernel Bool Bool := Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)
  have hθ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (1 : ℝ≥0) * edist x y := fun x y ↦ by
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      wassersteinEDist_dirac_dirac one_ne_zero]
    change @edist Bool boolDiscreteMetric.toEDist (!x) (!y) ≤
      (1 : ℝ≥0) * @edist Bool boolDiscreteMetric.toEDist x y
    rw [edist_boolDiscrete, edist_boolDiscrete]
    cases x <;> cases y <;> simp
  have hle : κ.absSpectralGap ≤ 0 := by
    have h := norm_le_one_sub_absSpectralGap neg_one_mem_spectrum_swapBool (by norm_num)
    simp only [norm_neg, norm_one] at h
    linarith
  exact ⟨hθ, le_antisymm hle absSpectralGap_nonneg⟩

/-- Attainment at `θ = 1 / 2`: for `lazySwapBool` on `(Bool, boolDiscreteMetric)`, `W₁` contracts
with factor `θ = 1 / 2` and attains `lazySwapBool.absSpectralGap = 1 / 2`. -/
example :
    let _ : MetricSpace Bool := boolDiscreteMetric
    (∀ x y, wassersteinEDist 1 (lazySwapBool x) (lazySwapBool y) ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist x y) ∧
      lazySwapBool.absSpectralGap = 1 / 2 := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  have : IsMarkovKernel lazySwapBool := isMarkovKernel_lazySwapBool
  have hft1 : wassersteinEDist 1 (lazySwapBool false) (lazySwapBool true) ≤
      ENNReal.ofReal (1 / 2) := by
    refine (wassersteinEDist_le isCoupling_lazySwapCoupling 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable]
    simp [lazySwapCoupling, edist_boolDiscrete]
  have hθ1 : ∀ x y, wassersteinEDist 1 (lazySwapBool x) (lazySwapBool y) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist x y := fun x y ↦ by
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    cases x <;> cases y
    · simp
    · simpa [hcoe, edist_boolDiscrete] using hft1
    · rw [wassersteinEDist_comm (measurable_of_countable _)]
      simpa [hcoe, edist_boolDiscrete] using hft1
    · simp
  refine ⟨hθ1, le_antisymm ?_ ?_⟩
  · have h := norm_le_one_sub_absSpectralGap half_mem_spectrum_lazySwapBool (by norm_num)
    norm_num at h
    linarith
  · have h := one_sub_le_absSpectralGap_of_wassersteinEDist_le le_rfl hθ1
    norm_num at h
    linarith

/-- Sharpness of `1 ≤ p` at `p = 1 / 2`: for `lazySwapBool` on `(Bool, boolDiscreteMetric)`,
`W_{1/2}` contracts with factor `θ = 1 / 4`, yet `1 / 2 ≠ 1` is an eigenvalue with
`‖(1 / 2 : ℂ)‖ = 1 / 2 > 1 / 4`. -/
example :
    let _ : MetricSpace Bool := boolDiscreteMetric
    (∀ x y, wassersteinEDist (1 / 2) (lazySwapBool x) (lazySwapBool y) ≤
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) * edist x y) ∧
      (1 / 2 : ℂ) ∈ spectrum ℂ (lazySwapBool.transitionMatrix.map (algebraMap ℝ ℂ)) ∧
      (1 / 2 : ℂ) ≠ 1 ∧ ((1 / 4 : ℝ≥0) : ℝ) < ‖(1 / 2 : ℂ)‖ := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hft : wassersteinEDist (1 / 2) (lazySwapBool false) (lazySwapBool true) ≤
      ENNReal.ofReal (1 / 4) := by
    have hpow := wassersteinEDist_rpow_le_lintegral (measurable_of_countable _) (p := 1 / 2)
      (ENNReal.div_ne_zero.2 ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) isCoupling_lazySwapCoupling
    rw [hhalf] at hpow
    have hlint : ∫⁻ z, edist z.fst z.snd ^ (1 / 2 : ℝ) ∂lazySwapCoupling =
        ENNReal.ofReal (1 / 2) := by
      simp only [lazySwapCoupling, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul, edist_boolDiscrete, Bool.false_eq_true, ↓reduceIte,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.one_rpow, mul_zero,
        mul_one, zero_add]
    rw [hlint] at hpow
    have hsq := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    refine hsq.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
      Real.rpow_two]
    norm_num
  have hθ : ∀ x y, wassersteinEDist (1 / 2) (lazySwapBool x) (lazySwapBool y) ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) * edist x y := fun x y ↦ by
    have hcoe : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    cases x <;> cases y
    · simp
    · simpa [hcoe, edist_boolDiscrete] using hft
    · rw [wassersteinEDist_comm (measurable_of_countable _)]
      simpa [hcoe, edist_boolDiscrete] using hft
    · simp
  exact ⟨hθ, half_mem_spectrum_lazySwapBool, by norm_num, by norm_num⟩

/-- Necessity of `IsMarkovKernel κ`: on `Unit`, the sub-Markov kernel `κ _ = (1 / 2) • δ_()`
satisfies `W₁(κ x, κ y) ≤ 0 * edist x y`, yet `1 / 2 ≠ 1` is an eigenvalue of modulus `1 / 2 > 0`.
-/
example :
    let κ : Kernel Unit Unit := Kernel.const Unit ((1 / 2 : ℝ≥0∞) • Measure.dirac ())
    (∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (0 : ℝ≥0) * edist x y) ∧
      ((1 / 2 : ℂ) ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) ∧
        (1 / 2 : ℂ) ≠ 1 ∧ ((0 : ℝ≥0) : ℝ) < ‖(1 / 2 : ℂ)‖) := by
  let κ : Kernel Unit Unit := Kernel.const Unit ((1 / 2 : ℝ≥0∞) • Measure.dirac ())
  have hθ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (0 : ℝ≥0) * edist x y := fun x y ↦ by
    simp [κ]
  have hspec : (1 / 2 : ℂ) ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) := by
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h ()), funext fun _ ↦ ?_⟩
    simp [κ, Matrix.mulVec, dotProduct, measureReal_def]
  exact ⟨hθ, hspec, by norm_num, by norm_num⟩

/-- Necessity of `MetricSpace S` (separation of points): on `Bool` with the indiscrete pseudometric
`dist _ _ = 0`, the swap kernel satisfies `W₁(κ x, κ y) ≤ 0 * edist x y`, yet `-1 ≠ 1` is an
eigenvalue of modulus `1 > 0`. -/
example :
    let _ : PseudoMetricSpace Bool := PseudoMetricSpace.induced (fun _ : Bool ↦ ()) inferInstance
    let κ : Kernel Bool Bool := Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)
    (∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (0 : ℝ≥0) * edist x y) ∧
      (-1 : ℂ) ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) ∧
      (-1 : ℂ) ≠ 1 ∧ ((0 : ℝ≥0) : ℝ) < ‖(-1 : ℂ)‖ := by
  let _ : PseudoMetricSpace Bool := PseudoMetricSpace.induced (fun _ : Bool ↦ ()) inferInstance
  let κ : Kernel Bool Bool := Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)
  have hθ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ (0 : ℝ≥0) * edist x y := fun x y ↦ by
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      wassersteinEDist_dirac_dirac one_ne_zero, edist_dist]
    change ENNReal.ofReal (dist () ()) ≤ _
    simp
  exact ⟨hθ, neg_one_mem_spectrum_swapBool, by norm_num, by simp⟩

/-- Extended metric on `Bool` assigning distance `∞` to distinct points. -/
@[instance_reducible]
private def boolInfEMetric : EMetricSpace Bool :=
  { edist := fun a b ↦ if a = b then 0 else ∞
    edist_self := fun a ↦ by simp
    edist_comm := fun a b ↦ by by_cases h : a = b <;> simp [h, eq_comm]
    edist_triangle := fun a b c ↦ by
      by_cases hab : a = b <;> by_cases hbc : b = c <;> simp_all
    eq_of_edist_eq_zero := fun {a b} h ↦ by
      by_contra hab
      simp [hab] at h }

private theorem edist_boolInf (a b : Bool) :
    @edist Bool boolInfEMetric.toEDist a b = if a = b then 0 else ∞ :=
  rfl

/-- Necessity of finite distances (`MetricSpace S` vs `EMetricSpace S`): on `Bool` with the
extended metric `edist false true = ∞`, the swap kernel satisfies `W₁(κ x, κ y) ≤ (1 / 2) * edist`
for all `x, y`, yet `-1 ≠ 1` is an eigenvalue with `‖-1‖ = 1 > 1 / 2`. -/
example :
    let _ : EMetricSpace Bool := boolInfEMetric
    let κ : Kernel Bool Bool := Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)
    (∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist x y) ∧
      (-1 : ℂ) ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) ∧
      (-1 : ℂ) ≠ 1 ∧ ((1 / 2 : ℝ≥0) : ℝ) < ‖(-1 : ℂ)‖ := by
  let _ : EMetricSpace Bool := boolInfEMetric
  let κ : Kernel Bool Bool := Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)
  have hθ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      wassersteinEDist_dirac_dirac one_ne_zero]
    change @edist Bool boolInfEMetric.toEDist (!x) (!y) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * @edist Bool boolInfEMetric.toEDist x y
    rw [edist_boolInf, edist_boolInf]
    cases x <;> cases y <;> simp
  exact ⟨hθ, neg_one_mem_spectrum_swapBool, by norm_num, by norm_num⟩

end Examples

end ProbabilityTheory.Kernel
