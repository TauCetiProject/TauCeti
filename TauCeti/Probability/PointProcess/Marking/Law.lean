/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Marking.Optional
public import TauCeti.Probability.RandomMeasure.Intensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.LocallyFinite
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Markings of a random measure, as a property of laws

Let `N` be a random measure on `X` and `K : Kernel X Y` a Markov kernel. A random measure `M` on
`X × Y` is a *`K`-marking* of `N`, `TauCeti.Probability.IsMarking P N M K`, if

`𝔼[e^{-∫ g dM}; N ∈ C] = 𝔼[exp(-∫ m_g dN); N ∈ C]`, `e^{-m_g(x)} = ∫ e^{-g(x, y)} K(x, dy)`,

for all measurable sets `C` of measures and all measurable `g ≥ 0`. For finite `P` and
a point process `N = ∑ₙ δ_{Xₙ}` the right side is
`𝔼[∏ₙ ∫ e^{-g(Xₙ, y)} K(Xₙ, dy); N ∈ C]`, so the condition says
that given `N` the marks are independent with laws `K(x, ·)`. It only involves the joint law of
`N` and `M`: no enumeration of the points and no construction of the marks enters.

Two constructions of marks satisfy it: the independent marking of an optional occurrence
enumeration by `ProbabilityTheory.Kernel.optionalTupleMarking`
(`TauCeti.Probability.isMarking_compProd_optionalTupleMarking`), and marks attached to
an enumerated point process that are conditionally independent given the points
(`TauCeti.Probability.isMarking_of_condDistrib`).

## Main definitions

* `TauCeti.Probability.markExponent K g`: the function `m_g`.
* `TauCeti.Probability.IsMarking P N M K`: `M` is a `K`-marking of `N` under `P`.

## Main statements

* `TauCeti.Probability.isMarking_of_map_eq_compProd`: a random measure whose conditional law, given
  an enumeration of `N`, is that of independent marks is a marking of `N`.
* `TauCeti.Probability.isMarking_compProd_optionalTupleMarking`,
  `TauCeti.Probability.isMarking_of_condDistrib`: the two constructions.
* `TauCeti.Probability.IsMarking.of_identDistrib`, `TauCeti.Probability.IsMarking.congr`: being a
  marking depends only on the joint law of `N` and `M`.
* `TauCeti.Probability.IsMarking.identDistrib`: for finite `P`, the law of `N` and the kernel `K`
  determine the joint law of `N` and its marking.
* `TauCeti.Probability.isMarking_deterministic`: the image of `N` under `x ↦ (x, h x)` is a
  marking of `N` for the deterministic kernel `δ_{h(x)}`.
* `TauCeti.Probability.IsMarking.ae_lintegral_fst_eq`,
  `TauCeti.Probability.IsMarking.ae_map_fst_apply`: a marking recovers `N`, since almost surely
  `∫ f(x) M(dx, dy) = ∫ f dN` for each measurable `f ≥ 0`, and `M (A × Y) = N A` for each
  measurable `A`.
* `TauCeti.Probability.IsMarking.laplaceFunctional_eq`: the Laplace functional of a marking.
* `TauCeti.Probability.IsMarking.intensity_eq`: the intensity of a marking is `𝔼 N ⊗ K`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Definition 5.3, p. 40, and Proposition 5.5, p. 42.
* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Theorem 3.2, p. 75.

The law of independent marks of an enumerated sequence is also computed, for the marking theorem of
an enumerated Poisson process, in `MSSS/PointProcesses/Poisson.lean`
(`MSSS.isPoissonRandomMeasure_marking_of_map_eq_compProd`) of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω} {N : Ω → Measure X} {M : Ω → Measure (X × Y)} {K : Kernel X Y}

/-! ### The exponent of a mark -/

/-- The exponent `m_g(x) = -log ∫ e^{-g(x, y)} K(x, dy)` that a point at `x` contributes to the
conditional Laplace functional of a `K`-marking. It is `∞` when the integral vanishes. -/
def markExponent (K : Kernel X Y) (g : X × Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (-ENNReal.log (∫⁻ y, (ENNReal.expNeg (g (x, y)) : ℝ≥0∞) ∂K x)).toENNReal

/-- The defining formula of `markExponent`. -/
theorem markExponent_def (K : Kernel X Y) (g : X × Y → ℝ≥0∞) (x : X) :
    markExponent K g x =
      (-ENNReal.log (∫⁻ y, (ENNReal.expNeg (g (x, y)) : ℝ≥0∞) ∂K x)).toENNReal := (rfl)

/-- The exponent of a mark is a measurable function of the location. -/
@[fun_prop]
theorem measurable_markExponent [IsSFiniteKernel K] {g : X × Y → ℝ≥0∞} (hg : Measurable g) :
    Measurable (markExponent K g) := by
  simp only [funext (markExponent_def K g)]
  fun_prop

/-- The exponential `e^{-m_g(x)}` is the integral `∫ e^{-g(x, y)} K(x, dy)`. -/
theorem coe_expNeg_markExponent [IsZeroOrMarkovKernel K] (g : X × Y → ℝ≥0∞) (x : X) :
    (ENNReal.expNeg (markExponent K g x) : ℝ≥0∞) =
      ∫⁻ y, (ENNReal.expNeg (g (x, y)) : ℝ≥0∞) ∂K x := by
  rw [markExponent_def]
  exact ENNReal.coe_expNeg_toENNReal_neg_log (lintegral_coe_expNeg_le_one fun y ↦ g (x, y))

/-- For deterministic marks `K(x) = δ_{h(x)}`, the exponent of a mark is `g(x, h(x))`. -/
@[simp]
theorem markExponent_deterministic {h : X → Y} (hh : Measurable h) {g : X × Y → ℝ≥0∞}
    (hg : Measurable g) (x : X) :
    markExponent (Kernel.deterministic h hh) g x = g (x, h x) := by
  rw [markExponent_def, Kernel.deterministic_apply, lintegral_dirac' _ (by fun_prop),
    ENNReal.log_coe_expNeg, neg_neg, EReal.toENNReal_coe]

/-- For a test that ignores the mark, the exponent of a mark is the test itself. -/
@[simp]
theorem markExponent_comp_fst [IsMarkovKernel K] (f : X → ℝ≥0∞) (x : X) :
    markExponent K (fun z ↦ f z.1) x = f x := by
  simp only [markExponent_def, lintegral_const, measure_univ, mul_one, ENNReal.log_coe_expNeg,
    neg_neg, EReal.toENNReal_coe]

/-! ### Markings -/

/-- `M` is a **`K`-marking** of the random measure `N` under `P`: both are measurable, and on every
event `{N ∈ C}` the integral of `e^{-∫ g dM}` is that of `exp(-∫ m_g dN)`, for every measurable
`g ≥ 0`. For finite `P`, a Markov kernel `K` and a point process `N`, this says that given `N`
the marks are independent with laws `K(x, ·)`. -/
def IsMarking (P : Measure Ω) (N : Ω → Measure X) (M : Ω → Measure (X × Y)) (K : Kernel X Y) :
    Prop :=
  Measurable N ∧ Measurable M ∧
    ∀ C : Set (Measure X), MeasurableSet C → ∀ g : X × Y → ℝ≥0∞, Measurable g →
      ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) ∂P

/-- The definition of a marking, unfolded. -/
theorem isMarking_iff : IsMarking P N M K ↔ Measurable N ∧ Measurable M ∧
    ∀ C : Set (Measure X), MeasurableSet C → ∀ g : X × Y → ℝ≥0∞, Measurable g →
      ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) ∂P :=
  Iff.rfl

/-- The random measure that is marked is measurable. -/
theorem IsMarking.measurable_left (hM : IsMarking P N M K) : Measurable N := hM.1

/-- A marking is measurable. -/
theorem IsMarking.measurable_right (hM : IsMarking P N M K) : Measurable M := hM.2.1

/-- **The defining identity of a marking**: on every event `{N ∈ C}`, the integral of
`e^{-∫ g dM}` is that of `exp(-∫ m_g dN)`. -/
theorem IsMarking.setLIntegral_expNeg_eq (hM : IsMarking P N M K) {C : Set (Measure X)}
    (hC : MeasurableSet C) {g : X × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) ∂P :=
  hM.2.2 C hC g hg

/-- **Being a marking is a property of the joint law** of `N` and `M`: it passes to random
measures `N'`, `M'` on another probability space with the same joint law. -/
theorem IsMarking.of_identDistrib [IsSFiniteKernel K] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {N' : Ω' → Measure X} {M' : Ω' → Measure (X × Y)}
    (hM : IsMarking P N M K) (hN' : Measurable N') (hM' : Measurable M')
    (h : IdentDistrib (fun ω ↦ (N ω, M ω)) (fun ω ↦ (N' ω, M' ω)) P P') :
    IsMarking P' N' M' K := by
  refine ⟨hN', hM', fun C hC g hg ↦ ?_⟩
  have key (F : Measure X × Measure (X × Y) → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ ω in N' ⁻¹' C, F (N' ω, M' ω) ∂P' = ∫⁻ ω in N ⁻¹' C, F (N ω, M ω) ∂P := by
    have h₁ := setLIntegral_map (μ := P') (hC.prod .univ) hF (hN'.prodMk hM')
    have h₂ := setLIntegral_map (μ := P) (hC.prod .univ) hF
      (hM.measurable_left.prodMk hM.measurable_right)
    simp only [mk_preimage_prod, preimage_univ, inter_univ] at h₁ h₂
    rw [← h₁, ← h₂, h.map_eq]
  calc _ = ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) ∂P :=
        key (fun p ↦ ENNReal.expNeg (∫⁻ z, g z ∂p.2)) (by fun_prop)
    _ = _ := hM.setLIntegral_expNeg_eq hC hg
    _ = _ := (key (fun p ↦ ENNReal.expNeg (∫⁻ x, markExponent K g x ∂p.1)) (by fun_prop)).symm

/-- Equally distributed random measures marked by the same kernel have the same joint law
with their markings. Finiteness of the first base measure suffices. -/
theorem IsMarking.identDistrib [IsFiniteMeasure P] [IsSFiniteKernel K]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {N' : Ω' → Measure X} {M' : Ω' → Measure (X × Y)}
    (hM : IsMarking P N M K) (hM' : IsMarking P' N' M' K) (h : IdentDistrib N N' P P') :
    IdentDistrib (fun ω ↦ (N ω, M ω)) (fun ω ↦ (N' ω, M' ω)) P P' := by
  have hm := hM.measurable_left.prodMk hM.measurable_right
  have hm' := hM'.measurable_left.prodMk hM'.measurable_right
  refine ⟨hm.aemeasurable, hm'.aemeasurable, Measure.ext_prod ?_⟩
  intro C D hC hD
  have hN : IdentDistrib N N' (P.restrict (N ⁻¹' C)) (P'.restrict (N' ⁻¹' C)) := by
    refine ⟨hM.measurable_left.aemeasurable, hM'.measurable_left.aemeasurable, ?_⟩
    rw [← Measure.restrict_map hM.measurable_left hC,
      ← Measure.restrict_map hM'.measurable_left hC, h.map_eq]
  have heq : (P.restrict (N ⁻¹' C)).map M = (P'.restrict (N' ⁻¹' C)).map M' := by
    apply Measure.map_eq_of_laplaceFunctional_eq hM.measurable_right.aemeasurable
      hM'.measurable_right.aemeasurable
    intro g hg
    rw [Measure.laplaceFunctional_def, Measure.laplaceFunctional_def,
      hM.setLIntegral_expNeg_eq hC hg, hM'.setLIntegral_expNeg_eq hC hg]
    simpa only [Measure.laplaceFunctional_def] using
      hN.laplaceFunctional_eq (measurable_markExponent (K := K) hg)
  rw [Measure.map_apply hm (hC.prod hD), Measure.map_apply hm' (hC.prod hD),
    mk_preimage_prod, mk_preimage_prod, inter_comm, inter_comm (N' ⁻¹' C),
    ← Measure.restrict_apply (hM.measurable_right hD),
    ← Measure.restrict_apply (hM'.measurable_right hD),
    ← Measure.map_apply hM.measurable_right hD, ← Measure.map_apply hM'.measurable_right hD, heq]

/-- A marking stays a marking when `N` and `M` are replaced by measurable versions that agree with
them almost surely. -/
theorem IsMarking.congr {N' : Ω → Measure X} {M' : Ω → Measure (X × Y)} (hM : IsMarking P N M K)
    (hN' : Measurable N') (hM' : Measurable M') (hN : N =ᵐ[P] N') (hMM : M =ᵐ[P] M') :
    IsMarking P N' M' K := by
  refine ⟨hN', hM', fun C hC g hg ↦ ?_⟩
  have hs : N' ⁻¹' C =ᵐ[P] N ⁻¹' C := by
    filter_upwards [hN] with ω hω
    exact iff_of_eq (congrArg (· ∈ C) hω.symm)
  rw [setLIntegral_congr hs, setLIntegral_congr hs]
  calc _ = ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) ∂P :=
        lintegral_congr_ae (ae_restrict_of_ae (hMM.mono fun ω h ↦ by dsimp only; rw [h]))
    _ = _ := hM.setLIntegral_expNeg_eq hC hg
    _ = _ := lintegral_congr_ae (ae_restrict_of_ae (hN.mono fun ω h ↦ by dsimp only; rw [h]))

/-- The defining identity of a marking, with a nonnegative measurable function `φ` of `N` in place
of the event `{N ∈ C}`. -/
theorem IsMarking.lintegral_expNeg_mul_eq [IsSFiniteKernel K] (hM : IsMarking P N M K)
    {g : X × Y → ℝ≥0∞} (hg : Measurable g) {φ : Measure X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) * φ (N ω) ∂P =
      ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) * φ (N ω) ∂P := by
  have hN := hM.measurable_left
  have hM' := hM.measurable_right
  have hu : Measurable fun ω ↦ (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) := by fun_prop
  have hv : Measurable fun ω ↦ (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) := by
    fun_prop
  -- the laws of `N` under the two weighted measures agree on every measurable set
  have hmap : (P.withDensity fun ω ↦ (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞)).map N =
      (P.withDensity fun ω ↦
        (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞)).map N := by
    ext C hC
    rw [Measure.map_apply hN hC, Measure.map_apply hN hC, withDensity_apply _ (hN hC),
      withDensity_apply _ (hN hC), hM.setLIntegral_expNeg_eq hC hg]
  have h := congrArg (fun μ ↦ ∫⁻ ν, φ ν ∂μ) hmap
  simp only [lintegral_map hφ hN] at h
  exact (lintegral_withDensity_eq_lintegral_mul _ hu (hφ.comp hN)).symm.trans
    (h.trans (lintegral_withDensity_eq_lintegral_mul _ hv (hφ.comp hN)))

/-- **A marking recovers the integrals against the marked measure**: a test that ignores the mark
has almost surely the same integral against `M` as against `N`. -/
theorem IsMarking.ae_lintegral_fst_eq [IsFiniteMeasure P] [IsMarkovKernel K]
    (hM : IsMarking P N M K) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∫⁻ z, f z.1 ∂M ω = ∫⁻ x, f x ∂N ω := by
  have hN := hM.measurable_left
  have hM' := hM.measurable_right
  have hf' : Measurable fun z : X × Y ↦ f z.1 := by fun_prop
  let u (ω : Ω) : NNReal := ENNReal.expNeg (∫⁻ z, f z.1 ∂M ω)
  let v (ω : Ω) : NNReal := ENNReal.expNeg (∫⁻ x, f x ∂N ω)
  have hu : Measurable u := by fun_prop
  have hv : Measurable v := by fun_prop
  -- `𝔼 u v = 𝔼 v²`, by the marking identity for the test `f`
  have huv : ∫⁻ ω, (u ω : ℝ≥0∞) * v ω ∂P = ∫⁻ ω, (v ω : ℝ≥0∞) * v ω ∂P := by
    simpa only [markExponent_comp_fst] using hM.lintegral_expNeg_mul_eq hf'
      (φ := fun ν ↦ (ENNReal.expNeg (∫⁻ x, f x ∂ν) : ℝ≥0∞)) (by fun_prop)
  -- `𝔼 u² = 𝔼 v²`, by the marking identity for the test `2 f`
  have huu : ∫⁻ ω, (u ω : ℝ≥0∞) * u ω ∂P = ∫⁻ ω, (v ω : ℝ≥0∞) * v ω ∂P := by
    have h := hM.lintegral_expNeg_mul_eq (hf'.add hf') (φ := 1) measurable_const
    have hm : markExponent K (fun z : X × Y ↦ f z.1 + f z.1) = fun x ↦ f x + f x :=
      funext fun x ↦ markExponent_comp_fst (fun x ↦ f x + f x) x
    simpa only [Pi.one_apply, mul_one, Pi.add_def, hm, lintegral_add_left hf',
      lintegral_add_left hf, ENNReal.expNeg_add, ENNReal.coe_mul] using h
  have hfin : ∫⁻ ω, (v ω : ℝ≥0∞) * v ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P univ) <| by
      simpa using lintegral_mono (μ := P) (g := 1) fun ω ↦ mul_le_one
        (ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one (∫⁻ x, f x ∂N ω)))
        (ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one (∫⁻ x, f x ∂N ω)))
  filter_upwards [ae_eq_of_lintegral_mul_eq hu.coe_nnreal_ennreal.aemeasurable
    hv.coe_nnreal_ennreal.aemeasurable hfin huu huv rfl] with ω hω
  exact ENNReal.expNeg_injective (ENNReal.coe_injective hω)

/-- **The ground projection of a marking is the marked measure**: for each measurable set `A`,
almost surely `M (A × Y) = N A`. -/
theorem IsMarking.ae_map_fst_apply [IsFiniteMeasure P] [IsMarkovKernel K]
    (hM : IsMarking P N M K) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, (M ω).map Prod.fst A = N ω A := by
  have h1 : Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hA
  filter_upwards [hM.ae_lintegral_fst_eq h1] with ω hω
  rwa [← lintegral_map h1 measurable_fst, lintegral_indicator_one hA,
    lintegral_indicator_one hA] at hω

/-- **Deterministic marks**: the image of `N` under `x ↦ (x, h x)` is a marking of `N` with the
deterministic kernel `K(x) = δ_{h(x)}`. No enumeration of the points of `N` is needed. -/
theorem isMarking_deterministic (hN : Measurable N) {h : X → Y} (hh : Measurable h) :
    IsMarking P N (fun ω ↦ (N ω).map fun x ↦ (x, h x)) (Kernel.deterministic h hh) := by
  have hg' : Measurable fun x ↦ (x, h x) := measurable_id.prodMk hh
  refine ⟨hN, (Measure.measurable_map _ hg').comp hN, fun C _ g hg ↦ ?_⟩
  simp only [markExponent_deterministic hh hg, lintegral_map hg hg']

/-- **The Laplace functional of a marking** of `N` at `g` is that of `N` at the exponent `m_g`. -/
theorem IsMarking.laplaceFunctional_eq (hM : IsMarking P N M K) {g : X × Y → ℝ≥0∞}
    (hg : Measurable g) :
    P.laplaceFunctional M g = P.laplaceFunctional N (markExponent K g) := by
  simpa [Measure.laplaceFunctional_def] using hM.setLIntegral_expNeg_eq .univ hg

/-- **Conditionally independent marks of an enumeration form a marking.** Let `e` enumerate the
points of `N` almost surely. If, given `e`, the random measure `M` has the law of the points of `e`
with independent marks from `K`, then `M` is a `K`-marking of `N`. -/
theorem isMarking_of_map_eq_compProd {ι : Type*} [Countable ι] [IsMarkovKernel K]
    (hN : Measurable N) (hM : Measurable M) {e : Ω → ι → Option X} (he : AEMeasurable e P)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum fun i ↦ (e ω i).elim 0 Measure.dirac)
    (hlaw : P.map (fun ω ↦ (e ω, M ω)) = P.map e ⊗ₘ K.optionalTupleMarking ι) :
    IsMarking P N M K := by
  let e' := he.mk e
  have he' : Measurable e' := he.measurable_mk
  have hpair : (fun ω ↦ (e ω, M ω)) =ᵐ[P] fun ω ↦ (e' ω, M ω) :=
    he.ae_eq_mk.prodMk (EventuallyEq.refl _ _)
  rw [Measure.map_congr hpair, Measure.map_congr he.ae_eq_mk] at hlaw
  replace hae : ∀ᵐ ω ∂P, N ω = Measure.sum fun i ↦ (e' ω i).elim 0 Measure.dirac := by
    filter_upwards [hae, he.ae_eq_mk] with ω hω h
    rw [h] at hω
    exact hω
  refine ⟨hN, hM, fun C hC g hg ↦ ?_⟩
  by_cases hs : SFinite (P.map e')
  swap
  · rw [Measure.compProd_of_not_sfinite _ _ hs,
      Measure.map_eq_zero_iff (he'.prodMk hM).aemeasurable] at hlaw
    simp [hlaw]
  set S : (ι → Option X) → Measure X := fun x ↦ Measure.sum fun i ↦ (x i).elim 0 Measure.dirac
  have hS : Measurable S := TauCeti.MeasureTheory.measurable_sum_elim_dirac
  have hC' : N ⁻¹' C =ᵐ[P] e' ⁻¹' (S ⁻¹' C) := by
    filter_upwards [hae] with ω hω
    exact iff_of_eq (congrArg (· ∈ C) hω)
  have hR : ∀ᵐ ω ∂P.restrict (e' ⁻¹' (S ⁻¹' C)),
      (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) =
        ENNReal.expNeg (∫⁻ x, markExponent K g x ∂S (e' ω)) :=
    ae_restrict_of_ae (hae.mono fun ω hω ↦ by rw [hω])
  have hg' : Measurable fun μ : Measure (X × Y) ↦ (ENNReal.expNeg (∫⁻ z, g z ∂μ) : ℝ≥0∞) := by
    fun_prop
  rw [setLIntegral_congr hC', setLIntegral_congr hC', lintegral_congr_ae hR,
    ← setLIntegral_map (g := e') (f := fun x ↦
      (ENNReal.expNeg (∫⁻ y, markExponent K g y ∂S x) : ℝ≥0∞)) (hS hC) (by fun_prop) he']
  have h := setLIntegral_map (μ := P) (g := fun ω ↦ (e' ω, M ω))
    (f := fun z ↦ (ENNReal.expNeg (∫⁻ y, g y ∂z.2) : ℝ≥0∞)) ((hS hC).prod .univ)
    (hg'.comp (f := Prod.snd) measurable_snd) (he'.prodMk hM)
  rw [hlaw, Measure.setLIntegral_compProd (f := fun z ↦ (ENNReal.expNeg (∫⁻ y, g y ∂z.2) : ℝ≥0∞))
    (hg'.comp (f := Prod.snd) measurable_snd) (hS hC) .univ] at h
  simp only [mk_preimage_prod, preimage_univ, inter_univ, Measure.restrict_univ,
    K.lintegral_expNeg_optionalTupleMarking_eq_expNeg_lintegral _ hg, ← markExponent_def] at h
  exact h.symm

/-- **Independent marking of an occurrence enumeration is a marking.** If `e` enumerates the points
of `N` almost surely, then the configuration drawn from `K.optionalTupleMarking ι` at `e ω` is a
`K`-marking of `N`. -/
theorem isMarking_compProd_optionalTupleMarking {ι : Type*} [Countable ι]
    [IsMarkovKernel K] (hN : Measurable N) {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum fun i ↦ (e ω i).elim 0 Measure.dirac) :
    IsMarking (P ⊗ₘ (K.optionalTupleMarking ι).comap e he) (fun z ↦ N z.1) Prod.snd K := by
  by_cases hs : SFinite P
  swap
  · rw [Measure.compProd_of_not_sfinite _ _ hs]
    exact ⟨hN.comp measurable_fst, measurable_snd, by simp⟩
  refine isMarking_of_map_eq_compProd (e := fun z ↦ e z.1) (hN.comp measurable_fst)
    measurable_snd (he.comp measurable_fst).aemeasurable
    ((Measure.quasiMeasurePreserving_fst_compProd P _).ae hae) ?_
  have h := Measure.map_prodMap_compProd_comap P (K.optionalTupleMarking ι) he
  rw [← Function.comp_def e Prod.fst, ← Measure.map_map he measurable_fst, ← Measure.fst,
    Measure.fst_compProd]
  exact h

/-- A random measure on a standard Borel space admits a realization-level marking kernel
if it is almost surely integer-valued and finite on each member of a countable measurable
cover. The marked realization projects back to the original measure almost surely. -/
theorem exists_isMarkovKernel_isMarking_of_cover [StandardBorelSpace X] (hN : Measurable N)
    (hint : ∀ᵐ ν ∂P.map N, ν.IsIntegerValued) (s : ℕ → Set X)
    (hs : ∀ n, MeasurableSet (s n)) (hcover : ⋃ n, s n = univ)
    (hfin : ∀ n, ∀ᵐ ν ∂P.map N, ν (s n) ≠ ∞) (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ η : Kernel (Measure X) (Measure (X × Y)), IsMarkovKernel η ∧
      IsMarking (P ⊗ₘ η.comap N hN) (fun z ↦ N z.1) Prod.snd K ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN), z.2.map Prod.fst = N z.1 := by
  obtain ⟨e, he, hae⟩ := measurable_id.aemeasurable.exists_ae_occurrence_enumeration_of_cover
    hint s hs hcover hfin
  have haeN : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e (N ω) i).elim 0 Measure.dirac) :=
    ae_of_ae_map hN.aemeasurable hae
  refine ⟨(K.optionalTupleMarking ℕ).comap e he, inferInstance, ?_, ?_⟩
  · rw [← Kernel.comap_comp_right]
    exact isMarking_compProd_optionalTupleMarking hN (he.comp hN) haeN
  · rw [← Kernel.comap_comp_right]
    exact K.ae_map_fst_compProd_optionalTupleMarking (he.comp hN) haeN hs hcover
      (fun n ↦ ae_of_ae_map hN.aemeasurable (hfin n))

/-- An enumerated process with marks is a marking if their joint law factors through a
kernel giving independent marks with the prescribed laws at the enumerated points. -/
theorem isMarking_sum_ite_dirac_of_map_eq_compProd [SFinite P]
    (K : Kernel X Y) [IsMarkovKernel K] (κ : Ω → ℕ∞) (Xs : Ω → ℕ → X) (Ys : Ω → ℕ → Y)
    (hm : Measurable fun ω ↦ (κ ω, Xs ω)) (hY : Measurable Ys)
    {η : Kernel (ℕ∞ × (ℕ → X)) (ℕ → Y)} [IsSFiniteKernel η]
    (hlaw : P.map (fun ω ↦ ((κ ω, Xs ω), Ys ω)) = (P.map fun ω ↦ (κ ω, Xs ω)) ⊗ₘ η)
    (hmark : ∀ᵐ ω ∂P, η (κ ω, Xs ω) =
      Measure.infinitePi fun n ↦ K (Xs ω n)) :
    IsMarking P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (Xs ω n) else 0)
      (fun ω ↦ Measure.sum fun n : ℕ ↦
        if (n : ℕ∞) < κ ω then Measure.dirac (Xs ω n, Ys ω n) else 0) K := by
  let e (z : ℕ∞ × (ℕ → X)) (n : ℕ) : Option X := if (n : ℕ∞) < z.1 then some (z.2 n) else none
  let G (p : (ℕ∞ × (ℕ → X)) × (ℕ → Y)) : Measure (X × Y) :=
    Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < p.1.1 then Measure.dirac (p.1.2 n, p.2 n) else 0
  have hlt (n : ℕ) : MeasurableSet {k : ℕ∞ | (n : ℕ∞) < k} := .of_discrete
  have he : Measurable e := Measurable.of_eval fun n ↦ Measurable.ite
    (measurable_fst (hlt n)) (by fun_prop) measurable_const
  have hG : Measurable G := MeasureTheory.measurable_sum_ite_dirac
    (X := fun p : (ℕ∞ × (ℕ → X)) × (ℕ → Y) ↦ fun n ↦ (p.1.2 n, p.2 n))
    measurable_fst.fst (fun n ↦ by fun_prop)
  refine isMarking_of_map_eq_compProd ?_ (hG.comp (hm.prodMk hY)) (he.comp hm).aemeasurable ?_ ?_
  · exact MeasureTheory.measurable_sum_ite_dirac hm.fst
      (fun n ↦ (measurable_pi_apply n).comp hm.snd)
  · refine ae_of_all _ fun ω ↦ congrArg Measure.sum (funext fun n ↦ ?_)
    by_cases h : (n : ℕ∞) < κ ω <;> simp [e, h]
  · refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have hmeas : Measurable fun p ↦ f (e p.1, G p) :=
      hf.comp ((he.comp measurable_fst).prodMk hG)
    have hker : Measurable fun x ↦ ∫⁻ μ, f (x, μ) ∂K.optionalTupleMarking ℕ x := by fun_prop
    have hjoint : Measurable fun ω ↦ (e (κ ω, Xs ω), G ((κ ω, Xs ω), Ys ω)) :=
      (he.comp hm).prodMk (hG.comp (hm.prodMk hY))
    refine (lintegral_map hf hjoint).trans ?_
    rw [Measure.lintegral_compProd hf, lintegral_map hker (he.comp hm)]
    trans ∫⁻ p, f (e p.1, G p) ∂P.map fun ω ↦ ((κ ω, Xs ω), Ys ω)
    · rw [lintegral_map hmeas (hm.prodMk hY)]
    rw [hlaw, Measure.lintegral_compProd hmeas, lintegral_map (by fun_prop) hm]
    refine lintegral_congr_ae (hmark.mono fun ω hω ↦ ?_)
    dsimp only
    have hmap := K.map_infinitePi_eq_optionalTupleMarking (e (κ ω, Xs ω))
      (fun n ↦ K (Xs ω n)) (by
        intro n a ha
        obtain ⟨_, rfl⟩ : (n : ℕ∞) < κ ω ∧ Xs ω n = a := by simpa [e] using ha
        rfl)
    have heq : (fun y ↦ Measure.sum fun n ↦
        (e (κ ω, Xs ω) n).elim 0 fun a ↦ Measure.dirac (a, y n)) =
        fun y : ℕ → Y ↦ G ((κ ω, Xs ω), y) := by
      funext y
      refine congrArg Measure.sum (funext fun n ↦ ?_)
      dsimp only [G, e]
      split_ifs <;> rfl
    rw [hω, Function.comp_apply, ← hmap, heq, lintegral_map (by fun_prop) (by fun_prop)]

/-- **Independent marks of an enumerated point process form a marking.** Let `N = ∑_{n < κ} δ_{Xₙ}`,
and let the marks `Yₙ` be, given `(κ, X)`, independent with laws `K(Xₙ, ·)`. Then
`∑_{n < κ} δ_{(Xₙ, Yₙ)}` is a `K`-marking of `N`. -/
theorem isMarking_of_condDistrib [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure P]
    (K : Kernel X Y) [IsMarkovKernel K] (κ : Ω → ℕ∞) (Xs : Ω → ℕ → X) (Ys : Ω → ℕ → Y)
    (hm : Measurable fun ω ↦ (κ ω, Xs ω)) (hY : Measurable Ys)
    (hmark : ∀ᵐ ω ∂P, condDistrib Ys (fun ω ↦ (κ ω, Xs ω)) P (κ ω, Xs ω) =
      Measure.infinitePi fun n ↦ K (Xs ω n)) :
    IsMarking P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (Xs ω n) else 0)
      (fun ω ↦ Measure.sum fun n : ℕ ↦
        if (n : ℕ∞) < κ ω then Measure.dirac (Xs ω n, Ys ω n) else 0) K := by
  exact isMarking_sum_ite_dirac_of_map_eq_compProd K κ Xs Ys hm hY
    (compProd_map_condDistrib hm.aemeasurable hY.aemeasurable).symm hmark

/-! ### The intensity of a marking -/

/-- The exponent of a mark for the test `t 1_D`, between multiples of `k(x) = K(x, D_x)`: with
`s = 1 - e^{-t}`, `s k ≤ m ≤ e^t s k`. -/
private theorem markExponent_indicator_bounds [IsMarkovKernel K] {D : Set (X × Y)}
    (hD : MeasurableSet D) {t : ℝ≥0∞} (ht : t ≠ ∞) (x : X) :
    (1 - (ENNReal.expNeg t : ℝ≥0∞)) * K x (Prod.mk x ⁻¹' D) ≤
        markExponent K (D.indicator fun _ ↦ t) x ∧
      markExponent K (D.indicator fun _ ↦ t) x ≤
        (ENNReal.expNeg t : ℝ≥0∞)⁻¹ * (1 - (ENNReal.expNeg t : ℝ≥0∞)) *
          K x (Prod.mk x ⁻¹' D) := by
  set m := markExponent K (D.indicator fun _ ↦ t) x
  have hDx : MeasurableSet (Prod.mk x ⁻¹' D) := measurable_prodMk_left hD
  have hle (u : ℝ≥0∞) : (ENNReal.expNeg u : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one u)
  have hm : (ENNReal.expNeg m : ℝ≥0∞) =
      ∫⁻ y, (ENNReal.expNeg (D.indicator (fun _ ↦ t) (x, y)) : ℝ≥0∞) ∂K x :=
    coe_expNeg_markExponent _ x
  have hsum : (1 - (ENNReal.expNeg t : ℝ≥0∞)) * K x (Prod.mk x ⁻¹' D) +
      ENNReal.expNeg m = 1 := by
    rw [hm, ← lintegral_indicator_const hDx, ← lintegral_add_left (measurable_const.indicator hDx)]
    trans ∫⁻ _, 1 ∂K x
    · refine lintegral_congr fun y ↦ ?_
      by_cases hy : (x, y) ∈ D <;> simp [hy, tsub_add_cancel_of_le (hle t)]
    · simp
  have hone : 1 - (ENNReal.expNeg m : ℝ≥0∞) =
      (1 - (ENNReal.expNeg t : ℝ≥0∞)) * K x (Prod.mk x ⁻¹' D) := by
    exact ENNReal.sub_eq_of_eq_add ENNReal.coe_ne_top hsum.symm
  refine ⟨hone ▸ ENNReal.one_sub_expNeg_le m, ?_⟩
  have hlow : (ENNReal.expNeg t : ℝ≥0∞) ≤ ENNReal.expNeg m := by
    rw [hm]
    calc (ENNReal.expNeg t : ℝ≥0∞) = ∫⁻ _, (ENNReal.expNeg t : ℝ≥0∞) ∂K x := by simp
      _ ≤ _ := lintegral_mono fun y ↦ ENNReal.coe_le_coe.2
        (ENNReal.antitone_expNeg (indicator_le_self' (fun _ _ ↦ zero_le) _))
  have he₀ : (ENNReal.expNeg t : ℝ≥0∞) ≠ 0 := by simpa using ht
  rw [mul_assoc, ← hone, ← ENNReal.mul_le_iff_le_inv he₀ ENNReal.coe_ne_top, mul_comm]
  exact (mul_le_mul_right hlow m).trans (ENNReal.mul_expNeg_le_one_sub_expNeg m)

/-- **The intensity of a marking** (Last–Penrose, Proposition 5.5) of a random measure `N` with
s-finite intensity is the composition product `𝔼 N ⊗ K`. No point structure of `N` is assumed. -/
theorem IsMarking.intensity_eq [IsFiniteMeasure P] [SFinite (P.intensity N)]
    [IsMarkovKernel K] (hM : IsMarking P N M K) : P.intensity M = P.intensity N ⊗ₘ K := by
  ext D hD
  have hk : Measurable fun x ↦ K x (Prod.mk x ⁻¹' D) := Kernel.measurable_kernel_prodMk_left hD
  have hb : Measurable fun ω ↦ M ω D := (Measure.measurable_coe hD).comp hM.measurable_right
  have ha : Measurable fun ω ↦ ∫⁻ x, K x (Prod.mk x ⁻¹' D) ∂N ω :=
    (Measure.measurable_lintegral hk).comp hM.measurable_left
  rw [Measure.intensity_apply hM.measurable_right.aemeasurable hD, Measure.compProd_apply hD,
    Measure.lintegral_intensity hM.measurable_left.aemeasurable hk.aemeasurable]
  let t (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  let s (n : ℕ) : ℝ≥0∞ := 1 - (ENNReal.expNeg (t n) : ℝ≥0∞)
  let r (n : ℕ) : ℝ≥0∞ := (ENNReal.expNeg (t n) : ℝ≥0∞)⁻¹
  have ht₀ (n : ℕ) : t n ≠ 0 := by simp [t]
  have ht₁ (n : ℕ) : t n ≠ ∞ := by simp [t]
  have ht : Tendsto t atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hs₀ (n : ℕ) : s n ≠ 0 := (tsub_pos_of_lt (ENNReal.expNeg_lt_one (ht₀ n))).ne'
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      fun n ↦ ENNReal.one_sub_expNeg_le (t n)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa using (ENNReal.tendsto_coe.2
      (ENNReal.continuous_expNeg.continuousAt.tendsto.comp ht)).inv
  have hL (n : ℕ) : ∫⁻ ω, (ENNReal.expNeg (t n * M ω D) : ℝ≥0∞) ∂P =
      ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, markExponent K (D.indicator fun _ ↦ t n) x ∂N ω) : ℝ≥0∞) ∂P := by
    rw [← Measure.laplaceFunctional_indicator_const P M hD,
      hM.laplaceFunctional_eq (measurable_const.indicator hD), Measure.laplaceFunctional_def]
  apply le_antisymm
  · refine lintegral_le_of_lintegral_expNeg_le (T := fun n ↦ r n * s n)
      ha.aemeasurable hb.aemeasurable
      (.of_forall ht₀) ht hr (.of_forall fun n ↦ by gcongr; exact ENNReal.one_sub_expNeg_le (t n))
      (.of_forall fun n ↦ ?_)
    rw [hL]
    refine lintegral_mono fun ω ↦ ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
    rw [← lintegral_const_mul _ hk]
    exact lintegral_mono fun x ↦ (markExponent_indicator_bounds hD (ht₁ n) x).2
  · refine lintegral_le_of_lintegral_expNeg_le (T := t) hb.aemeasurable ha.aemeasurable
      (.of_forall hs₀) hs hr
      (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_)
    · rw [← ENNReal.mul_le_iff_le_inv (by simpa using ht₁ n) ENNReal.coe_ne_top, mul_comm]
      exact ENNReal.mul_expNeg_le_one_sub_expNeg (t n)
    · rw [hL]
      refine lintegral_mono fun ω ↦ ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
      rw [← lintegral_const_mul _ hk]
      exact lintegral_mono fun x ↦ (markExponent_indicator_bounds hD (ht₁ n) x).1

end TauCeti.Probability
