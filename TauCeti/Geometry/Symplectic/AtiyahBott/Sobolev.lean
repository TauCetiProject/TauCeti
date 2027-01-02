/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Gauge.Velocity
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SmoothAction
public import TauCeti.Geometry.Symplectic.AtiyahBott.StabilizerMoment
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Associated.AdPairing
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.SectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral.TopForm
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The Atiyah–Bott form and the stabilizer moment map on Sobolev spaces

Let `P → Σ` be a principal `G`-bundle over a closed oriented surface, and `κ` an `Ad`-invariant
bilinear form on the Lie algebra `𝔤`. For `s > 1`, products of sections of class `H^s` are of class
`H^s`. So the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` on smooth `ad(P)`-valued one-forms extends
to a continuous bilinear form on the Sobolev space `H^s(T^*Σ ⊗ ad P)`, in which the space of
connections of class `H^s` is modelled.

If `κ` is symmetric and `Θ` is a connection form on `P`, then the moment map `m` of the stabilizer
of `Θ` (`TauCeti.PrincipalBundle.stabilizerMoment`) extends as well. For a parallel section `ξ` of
`ad(P)`, the component `⟨m, ξ⟩` is the quadratic function `a ↦ ½ Ω(T a, a)`, where `T a = -[a, ξ]`
is the infinitesimal action of `ξ` on the connections `Θ + a`. Its derivative at `a` is `Ω(T a, ·)`:
this is the moment map equation on the space of connections of class `H^s`.

The linear map `T`, the quadratic function `½ Ω(T a, a)` and the formula for its derivative make
sense for every smooth section `ξ`, and they are defined and proved here in that generality. Only
for a parallel `ξ` do they describe the action on connections and its moment map.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm`: the Atiyah–Bott form on `H^s`.
* `TauCeti.AssociatedBundle.sobolevStabilizerMoment`: the quadratic function `½ Ω(-[a, ξ], a)` on
  `H^s`, which is the component `⟨m, ξ⟩` of the moment map if `ξ` is parallel.

## Main results

* `TauCeti.AssociatedBundle.eq_sobolevAtiyahBottForm`: the form is the unique continuous extension
  of the form on smooth one-forms.
* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm_inclusion`: the form does not depend on the order
  of the Sobolev space.
* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm_self`: the form is alternating.
* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm_sobolevGaugeTransform`: the stabilizer of a
  connection form preserves the form.
* `TauCeti.AssociatedBundle.sobolevStabilizerMoment_ofContMDiffSection`: for parallel `ξ`, the
  quadratic function extends the component `⟨m, ξ⟩` of the moment map on smooth forms.
* `TauCeti.AssociatedBundle.sobolevAtiyahBottForm_sobolevInfinitesimalAction_comm`: the linear map
  `a ↦ -[a, ξ]` is infinitesimally symplectic.
* `TauCeti.AssociatedBundle.hasFDerivAt_sobolevStabilizerMoment`: the derivative of the quadratic
  function, which for parallel `ξ` is the moment map equation.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9 and §14.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Module
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2))

local notation "I₀" => 𝓘(ℝ, E)

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
  (B : SquareChartPartition ι 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) {s : ℝ} (hs : finrank ℝ E < 2 * s)

include hs in
private theorem exists_sobolevAtiyahBottForm :
    ∃ L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] ℝ, ∀ η η' : adTensorialForms G P I₀ IG 1,
      L (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η')) =
        atiyahBottForm hκ o η η' := by
  obtain ⟨n, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E))
    (F := (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)
  refine ⟨ContinuousLinearMap.compL ℝ _ _ _ (A.sobolevIntegralTopFormL s o) ∘L
    B.sobolevBilinOfFinrankLtTwoMulL B A (wedgeOneSection (adPairingSection P I₀ κ hκ)) hs,
      fun η η' ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply,
    SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    SquareChartPartition.sobolevIntegralTopFormL_ofContMDiffSection, atiyahBottForm_apply]
  refine congrArg (integralTopForm o) (funext fun x ↦ ?_)
  rw [adPairing_val_apply, ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_apply]

/-- The **Atiyah–Bott form on one-forms of class `H^s`**, for `dim Σ < 2 s`: the continuous bilinear
form on `H^s(T^*Σ ⊗ ad P)` that extends `(a, b) ↦ ∫_Σ κ(a ∧ b)`
(`TauCeti.AssociatedBundle.sobolevAtiyahBottForm_ofContMDiffSection`). -/
def sobolevAtiyahBottForm : B.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] ℝ :=
  (exists_sobolevAtiyahBottForm hκ o B hs).choose

/-- On smooth one-forms, the Atiyah–Bott form on `H^s` is the Atiyah–Bott form. -/
@[simp]
theorem sobolevAtiyahBottForm_ofContMDiffSection (η η' : adTensorialForms G P I₀ IG 1) :
    sobolevAtiyahBottForm hκ o B hs
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η')) =
      atiyahBottForm hκ o η η' :=
  (exists_sobolevAtiyahBottForm hκ o B hs).choose_spec η η'

variable {hκ o B hs} in
/-- **Uniqueness of the Atiyah–Bott form on `H^s`.** A continuous bilinear form on `H^s` which is
the Atiyah–Bott form on smooth one-forms is the Atiyah–Bott form on `H^s`. -/
theorem eq_sobolevAtiyahBottForm {L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] ℝ}
    (hL : ∀ η η' : adTensorialForms G P I₀ IG 1,
      L (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η')) =
        atiyahBottForm hκ o η η') :
    L = sobolevAtiyahBottForm hκ o B hs := by
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦
    B.eq_of_forall_ofContMDiffSection B (f := fun a b ↦ L a b)
      (f' := fun a b ↦ sobolevAtiyahBottForm hκ o B hs a b) (by fun_prop) (by fun_prop)
      (fun σ τ ↦ ?_) a b
  obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective σ
  obtain ⟨η', rfl⟩ := adTensorialOneFormsEquivSection.surjective τ
  exact (hL η η').trans (sobolevAtiyahBottForm_ofContMDiffSection hκ o B hs η η').symm

-- Not `@[simp]`: both sides apply a bilinear map to two vectors, and the attribute times out
-- comparing the instances in their types.
/-- The Atiyah–Bott form does not depend on the order of the Sobolev space. -/
theorem sobolevAtiyahBottForm_inclusion {r : ℝ} (hr : finrank ℝ E < 2 * r) (hrs : r ≤ s)
    (a b : B.sobolevSpace s) :
    sobolevAtiyahBottForm hκ o B hr (B.inclusion hrs a) (B.inclusion hrs b) =
      sobolevAtiyahBottForm hκ o B (hr.trans_le (by linarith)) a b := by
  have hs : finrank ℝ E < 2 * s := hr.trans_le (by linarith)
  let L : B.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] ℝ :=
    (sobolevAtiyahBottForm hκ o B hr).bilinearComp (B.inclusion hrs) (B.inclusion hrs)
  have h : L = sobolevAtiyahBottForm hκ o B hs := eq_sobolevAtiyahBottForm fun η η' ↦ by
    rw [ContinuousLinearMap.bilinearComp_apply, SquareChartPartition.inclusion_ofContMDiffSection,
      SquareChartPartition.inclusion_ofContMDiffSection, sobolevAtiyahBottForm_ofContMDiffSection]
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- For a symmetric `κ`, the Atiyah–Bott form on `H^s` is alternating. -/
@[simp]
theorem sobolevAtiyahBottForm_self (hκs : ∀ u v, κ u v = κ v u) (a : B.sobolevSpace s) :
    sobolevAtiyahBottForm hκ o B hs a a = 0 := by
  refine congrFun ((denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection B s).equalizer
    (g := fun a ↦ sobolevAtiyahBottForm hκ o B hs a a) (h := 0) (by fun_prop) (by fun_prop)
      (funext fun η ↦ ?_)) a
  rw [Function.comp_apply, sobolevAtiyahBottForm_ofContMDiffSection]
  exact atiyahBottForm_isAlt hκ o hκs η

/-- For a symmetric `κ`, the Atiyah–Bott form on `H^s` is antisymmetric. -/
theorem sobolevAtiyahBottForm_swap (hκs : ∀ u v, κ u v = κ v u) (a b : B.sobolevSpace s) :
    sobolevAtiyahBottForm hκ o B hs a b = -sobolevAtiyahBottForm hκ o B hs b a :=
  ((LinearMap.IsAlt.neg (B := (sobolevAtiyahBottForm hκ o B hs).toLinearMap₁₂)
    fun x ↦ sobolevAtiyahBottForm_self hκ o B hs hκs x) b a).symm

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (hκs : ∀ u v, κ u v = κ v u)

/-- **The stabilizer of `Θ` preserves the Atiyah–Bott form on `H^s`**: for an `Ad`-invariant
bilinear form `κ`, the gauge action of a gauge transformation fixing `Θ` leaves the bilinear form
`∫_Σ κ(a ∧ b)` invariant, as it does on smooth one-forms
(`TauCeti.PrincipalBundle.atiyahBottForm_gaugePullback`). If `κ` is symmetric and nondegenerate,
this says that the gauge action is symplectic. -/
theorem sobolevAtiyahBottForm_sobolevGaugeTransform {u : gaugeGroup G P I₀ IG}
    (hu : u ∈ gaugeStabilizer Θ) (a b : B.sobolevSpace s) :
    sobolevAtiyahBottForm hκ o B hs (sobolevGaugeTransform hΘ B s u a)
      (sobolevGaugeTransform hΘ B s u b) = sobolevAtiyahBottForm hκ o B hs a b := by
  -- The form is gauge invariant on smooth one-forms, which are dense.
  have hc := continuous_sobolevGaugeTransform hΘ B s u
  refine B.eq_of_forall_ofContMDiffSection B
    (f := fun a b ↦ sobolevAtiyahBottForm hκ o B hs (sobolevGaugeTransform hΘ B s u a)
      (sobolevGaugeTransform hΘ B s u b))
    (f' := fun a b ↦ sobolevAtiyahBottForm hκ o B hs a b)
    (by fun_prop) (by fun_prop) (fun σ τ ↦ ?_) a b
  obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective σ
  obtain ⟨η', rfl⟩ := adTensorialOneFormsEquivSection.surjective τ
  simp only [sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s hu,
    sobolevAtiyahBottForm_ofContMDiffSection, atiyahBottForm_gaugePullback]

omit [IG.Boundaryless] in
/-- The quadratic function `a ↦ ½ Ω(-[a, ξ], a)` on `H^s(T^*Σ ⊗ ad P)`, for a smooth section `ξ` of
`ad(P)`. For a connection form `Θ` and a `Θ`-parallel section `ξ`, it extends the component `⟨m, ξ⟩`
of the moment map of the stabilizer of `Θ`
(`TauCeti.AssociatedBundle.sobolevStabilizerMoment_ofContMDiffSection`). -/
def sobolevStabilizerMoment (ξ : adTensorialForms G P I₀ IG 0) (a : B.sobolevSpace s) : ℝ :=
  2⁻¹ * sobolevAtiyahBottForm hκ o B hs (sobolevInfinitesimalAction B hs ξ a) a

/-- The function `sobolevStabilizerMoment` unfolds as `½ Ω(-[a, ξ], a)`. -/
theorem sobolevStabilizerMoment_def (ξ : adTensorialForms G P I₀ IG 0) (a : B.sobolevSpace s) :
    sobolevStabilizerMoment hκ o B hs ξ a =
      2⁻¹ * sobolevAtiyahBottForm hκ o B hs (sobolevInfinitesimalAction B hs ξ a) a :=
  (rfl)

/-- The function `½ Ω(-[a, ξ], a)` does not depend on the order of the Sobolev space. -/
@[simp]
theorem sobolevStabilizerMoment_inclusion {r : ℝ} (hr : finrank ℝ E < 2 * r) (hrs : r ≤ s)
    (ξ : adTensorialForms G P I₀ IG 0) (a : B.sobolevSpace s) :
    sobolevStabilizerMoment hκ o B hr ξ (B.inclusion hrs a) =
      sobolevStabilizerMoment hκ o B (hr.trans_le (by linarith)) ξ a := by
  rw [sobolevStabilizerMoment_def, sobolevStabilizerMoment_def,
    sobolevInfinitesimalAction_inclusion, sobolevAtiyahBottForm_inclusion]

/-- The function `½ Ω(-[a, ξ], a)` on `H^s` is additive in the section `ξ`. -/
@[simp]
theorem sobolevStabilizerMoment_add_left (ξ ξ' : adTensorialForms G P I₀ IG 0)
    (a : B.sobolevSpace s) :
    sobolevStabilizerMoment hκ o B hs (ξ + ξ') a =
      sobolevStabilizerMoment hκ o B hs ξ a + sobolevStabilizerMoment hκ o B hs ξ' a := by
  rw [sobolevStabilizerMoment_def, sobolevStabilizerMoment_def, sobolevStabilizerMoment_def,
    sobolevInfinitesimalAction_add, _root_.add_apply, ContinuousLinearMap.map_add,
    _root_.add_apply, mul_add]

/-- The function `½ Ω(-[a, ξ], a)` on `H^s` is homogeneous in the section `ξ`. -/
@[simp]
theorem sobolevStabilizerMoment_smul_left (c : ℝ) (ξ : adTensorialForms G P I₀ IG 0)
    (a : B.sobolevSpace s) :
    sobolevStabilizerMoment hκ o B hs (c • ξ) a = c * sobolevStabilizerMoment hκ o B hs ξ a := by
  rw [sobolevStabilizerMoment_def, sobolevStabilizerMoment_def, sobolevInfinitesimalAction_smul,
    _root_.smul_apply, ContinuousLinearMap.map_smul, _root_.smul_apply, smul_eq_mul,
    mul_left_comm]

/-- The function `½ Ω(-[a, ξ], a)` on `H^s` vanishes for the zero section `ξ = 0`. -/
@[simp]
theorem sobolevStabilizerMoment_zero_left (a : B.sobolevSpace s) :
    sobolevStabilizerMoment hκ o B hs (0 : adTensorialForms G P I₀ IG 0) a = 0 := by
  simpa using sobolevStabilizerMoment_smul_left hκ o B hs 0 0 a

/-- The function `½ Ω(-[a, ξ], a)` on `H^s` changes sign with the section `ξ`. -/
@[simp]
theorem sobolevStabilizerMoment_neg_left (ξ : adTensorialForms G P I₀ IG 0)
    (a : B.sobolevSpace s) :
    sobolevStabilizerMoment hκ o B hs (-ξ) a = -sobolevStabilizerMoment hκ o B hs ξ a := by
  simpa using sobolevStabilizerMoment_smul_left hκ o B hs (-1) ξ a

/-- The function `½ Ω(-[a, ξ], a)` on `H^s` is homogeneous of degree two in `a`. -/
@[simp]
theorem sobolevStabilizerMoment_smul_right (c : ℝ) (ξ : adTensorialForms G P I₀ IG 0)
    (a : B.sobolevSpace s) :
    sobolevStabilizerMoment hκ o B hs ξ (c • a) =
      c ^ 2 * sobolevStabilizerMoment hκ o B hs ξ a := by
  simpa only [sobolevStabilizerMoment_def, ContinuousLinearMap.comp_apply, smul_eq_mul] using
    (sobolevAtiyahBottForm hκ o B hs ∘L
      sobolevInfinitesimalAction B hs ξ).inv_two_smul_apply_self_smul c a

/-- The function `½ Ω(-[a, ξ], a)` on `H^s` vanishes at the zero form `a = 0`. -/
@[simp]
theorem sobolevStabilizerMoment_zero_right (ξ : adTensorialForms G P I₀ IG 0) :
    sobolevStabilizerMoment hκ o B hs ξ 0 = 0 := by
  simpa using sobolevStabilizerMoment_smul_right hκ o B hs 0 ξ 0

/-- The function `½ Ω(-[a, ξ], a)` on `H^s` is analytic in `a`: it is quadratic. -/
@[fun_prop]
theorem contDiff_sobolevStabilizerMoment (ξ : adTensorialForms G P I₀ IG 0) :
    ContDiff ℝ ω (sobolevStabilizerMoment hκ o B hs ξ) := by
  unfold sobolevStabilizerMoment
  fun_prop

/-- **The moment map on `H^s` extends the moment map on smooth one-forms.** For a `Θ`-parallel
section `ξ`, the function `½ Ω(-[a, ξ], a)` on `H^s` agrees on smooth one-forms with the component
`⟨m, ξ⟩` of the moment map of the stabilizer of `Θ`. -/
theorem sobolevStabilizerMoment_ofContMDiffSection
    (ξ : LinearMap.ker (adCovariantDeriv (G := G) (P := P) (IB := I₀) hβ hΘ))
    (η : adTensorialForms G P I₀ IG 1) :
    sobolevStabilizerMoment hκ o B hs ξ
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      stabilizerMoment hβ hΘ hκ o hκs η ξ := by
  rw [sobolevStabilizerMoment_def,
    sobolevInfinitesimalAction_ofContMDiffSection_of_parallel hβ hΘ B hs
      (LinearMap.mem_ker.1 ξ.property),
    sobolevAtiyahBottForm_ofContMDiffSection]
  -- Both sides are half of the derivative of `t ↦ ⟨m((1 + t) η), ξ⟩` at `t = 0`.
  have h := hasDerivAt_stabilizerMoment_add_smul hβ hΘ hκ o hκs η η ξ
  have h' : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 * stabilizerMoment hβ hΘ hκ o hκs η ξ)
      (2 * stabilizerMoment hβ hΘ hκ o hκs η ξ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
      (stabilizerMoment hβ hΘ hκ o hκs η ξ)
  have heq : (fun t : ℝ ↦ stabilizerMoment hβ hΘ hκ o hκs (η + t • η) ξ) =
      fun t ↦ (1 + t) ^ 2 * stabilizerMoment hβ hΘ hκ o hκs η ξ := by
    funext t
    rw [show η + t • η = (1 + t) • η by rw [add_smul, one_smul], stabilizerMoment_smul,
      LinearMap.smul_apply, smul_eq_mul]
  rw [heq] at h
  rw [h.unique h']
  ring

omit [IG.Boundaryless] in
/-- On a smooth one-form `η` the map `a ↦ -[a, ξ]` of `H^s` is `-ζ`, for the tensorial one-form `ζ`
which is the pointwise bracket `[η, ξ]`. -/
private theorem exists_sobolevInfinitesimalAction_eq_neg (ξ : adTensorialForms G P I₀ IG 0)
    (η : adTensorialForms G P I₀ IG 1) :
    ∃ ζ : adTensorialForms G P I₀ IG 1,
      sobolevInfinitesimalAction B hs ξ
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
        -B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) ∧
      ∀ x u, adTensorialOneFormsEquivSection ζ x u =
        ⁅adTensorialOneFormsEquivSection η x u, adTensorialZeroFormsEquivSection ξ x⁆ := by
  refine ⟨adTensorialOneFormsEquivSection.symm _,
    (sobolevInfinitesimalAction_ofContMDiffSection B hs ξ η).trans
      (congrArg (fun σ ↦ -B.ofContMDiffSection s σ) (LinearEquiv.apply_symm_apply _ _).symm),
    fun x u ↦ ?_⟩
  rw [LinearEquiv.apply_symm_apply, ContMDiffSection.clmApply_apply,
    ContMDiffSection.clmApply_apply, oneFormAction_apply, infinitesimalAction_adjointModule_apply]

/-- **The bracket with a section of `ad(P)` is infinitesimally symplectic on `H^s`.** For the linear
map `T a = -[a, ξ]` given by a smooth section `ξ`, the form `Ω(T a, b)` is symmetric in `a` and `b`.
When `κ` is symmetric, `Ω` is antisymmetric, and this says `Ω(T a, b) + Ω(a, T b) = 0`. -/
theorem sobolevAtiyahBottForm_sobolevInfinitesimalAction_comm
    (ξ : adTensorialForms G P I₀ IG 0) (a b : B.sobolevSpace s) :
    sobolevAtiyahBottForm hκ o B hs (sobolevInfinitesimalAction B hs ξ a) b =
      sobolevAtiyahBottForm hκ o B hs (sobolevInfinitesimalAction B hs ξ b) a := by
  refine B.eq_of_forall_ofContMDiffSection B
    (f := fun a b ↦ sobolevAtiyahBottForm hκ o B hs (sobolevInfinitesimalAction B hs ξ a) b)
    (f' := fun a b ↦ sobolevAtiyahBottForm hκ o B hs (sobolevInfinitesimalAction B hs ξ b) a)
    (by fun_prop) (by fun_prop) (fun σ τ ↦ ?_) a b
  obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective σ
  obtain ⟨η', rfl⟩ := adTensorialOneFormsEquivSection.surjective τ
  obtain ⟨ζ, h, hζ⟩ := exists_sobolevInfinitesimalAction_eq_neg B hs ξ η
  obtain ⟨ζ', h', hζ'⟩ := exists_sobolevInfinitesimalAction_eq_neg B hs ξ η'
  rw [h, h', ContinuousLinearMap.map_neg₂, ContinuousLinearMap.map_neg₂,
    sobolevAtiyahBottForm_ofContMDiffSection, sobolevAtiyahBottForm_ofContMDiffSection,
    atiyahBottForm_apply, atiyahBottForm_apply]
  -- The integrands agree at every point, since `κ` is invariant under the bracket.
  refine congrArg (fun σ ↦ -integralTopForm o σ) (funext fun x ↦ ContinuousAlternatingMap.ext
    fun u ↦ ?_)
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [adPairing_val_apply, adPairing_val_apply, hu, wedgeOneSection_apply_apply,
    wedgeOneSection_apply_apply, hζ, hζ, hζ', hζ',
    adPairingSection_lie_swap hκ (adTensorialOneFormsEquivSection η x (u 0)),
    adPairingSection_lie_swap hκ (adTensorialOneFormsEquivSection η x (u 1))]
  ring

/-- For a smooth section `ξ` of `ad(P)` and the linear map `T a = -[a, ξ]`, the derivative at `a` of
the quadratic function `a ↦ ½ Ω(T a, a)` on `H^s` is the contraction `Ω(T a, ·)` of the Atiyah–Bott
form. **If `ξ` is parallel for a connection form `Θ`, this is the moment map equation** for the
stabilizer of `Θ`: the function is then the component `⟨m, ξ⟩` of its moment map
(`TauCeti.AssociatedBundle.sobolevStabilizerMoment_ofContMDiffSection`), and `T a` is the
infinitesimal action of `ξ` at the connection `Θ + a`
(`TauCeti.AssociatedBundle.sobolevInfinitesimalAction_ofContMDiffSection_of_parallel`). -/
theorem hasFDerivAt_sobolevStabilizerMoment (ξ : adTensorialForms G P I₀ IG 0)
    (a : B.sobolevSpace s) :
    HasFDerivAt (sobolevStabilizerMoment hκ o B hs ξ)
      (sobolevAtiyahBottForm hκ o B hs (sobolevInfinitesimalAction B hs ξ a)) a := by
  have h := (sobolevAtiyahBottForm hκ o B hs ∘L
    sobolevInfinitesimalAction B hs ξ).hasFDerivAt_inv_two_smul_apply_self_of_symm (fun b c ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        sobolevAtiyahBottForm_sobolevInfinitesimalAction_comm hκ o B hs]) a
  rw [ContinuousLinearMap.comp_apply] at h
  refine h.congr_of_eventuallyEq (.of_forall fun b ↦ ?_)
  beta_reduce
  rw [sobolevStabilizerMoment_def, ContinuousLinearMap.comp_apply, smul_eq_mul]

end TauCeti.AssociatedBundle
