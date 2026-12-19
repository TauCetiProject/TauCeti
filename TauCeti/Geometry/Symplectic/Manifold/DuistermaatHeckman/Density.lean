/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Parametrization
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Section
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# The Duistermaat–Heckman density as a reduced volume

Let a connected commutative Lie group `G`, such as a torus, with `n = dim G`, act smoothly on a
manifold `M` of dimension `2 (r + n)`, preserving a two-form `σ`, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and let `s : 𝔤* × ℝ^{2r} → M` be a smooth section
of the moment map over an open set `U`, `μ (s (c, b)) = c`, with free orbits through its values,
meeting every orbit at most once. By
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`, the
Duistermaat–Heckman measure of the saturation `{g • s p | p ∈ U}` is `(2π)ⁿ` times the image under
`(a, b) ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure weighted by the fibre volume density
`J(c, b) = (σ^r / r!)_(s (c, b))(∂_b₁ s, …, ∂_b₂ᵣ s)`
(`TauCeti.SmoothTwoForm.fiberVolumeDensity`), for a basis `B` of `𝔤*` dual to a basis of the
period lattice. This file identifies the integral of `J` over each level with a reduced volume.

Suppose that for each value `c` a two-form `τ_c` on a manifold `X_c` of dimension `2 r` and a map
`q_c : ℝ^{2r} → X_c` read the slice `b ↦ s (c, b)` in `X_c`: the slice and `q_c` pull `σ` and `τ_c`
back to the same form. The model case is the reduced space `X_c = μ⁻¹(c) / G` with its reduced
form, characterized by `π^* τ_c = ι^* σ` for the orbit projection `π` and the inclusion `ι` of the
level, and `q_c = π ∘ s (c, ·)`. Then:

* **Pointwise**, the fibre volume density is the coefficient of the reduced volume form `τ_c^r / r!`
  on the images of the standard basis under `dq_c`
  (`TauCeti.SmoothTwoForm.fiberVolumeDensity_eq_volumeForm_mfderiv`);
* **on each level**, if `q_c` is differentiable and injective on the open slice domain
  `V_c = {b | (c, b) ∈ U}`, the integral of `|J(c, ·)|` over `V_c` is the Liouville volume
  `|τ_c^r / r!|` of the slice image `q_c(V_c)`
  (`TauCeti.SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image`);
* **the Duistermaat–Heckman measure** of the saturation is therefore, in the coordinates
  `a ↦ ∑ⱼ aⱼ Bⱼ` of `𝔤*`, Lebesgue measure weighted by `(2π)ⁿ` times the reduced Liouville volume
  of the slice image at the level `c = ∑ⱼ aⱼ Bⱼ`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`).

This is the local form of the theorem of Duistermaat and Heckman that over regular values with
free action the Duistermaat–Heckman measure has density `(2π)ⁿ vol(μ⁻¹(c) / G)` with respect to
Lebesgue measure normalized by the weight lattice: the factor `(2π)ⁿ` is the volume of the orbits
in angle coordinates of period `2π`, and the reduced volume is the contribution of the slice. When
the slice image is all of the reduced space, up to a null set, the density is `(2π)ⁿ` times the
full reduced volume.

## Main results

* `TauCeti.SmoothTwoForm.fiberVolumeDensity_eq_volumeForm_mfderiv`: the fibre volume density is
  the reduced volume density.
* `TauCeti.SmoothTwoForm.map_withDensity_fiberVolumeDensity_eq_liouvilleMeasure_restrict_image`:
  the slice reading carries the weighted Lebesgue measure on a level to the reduced Liouville
  measure of the slice image.
* `TauCeti.SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image`: its integral over
  a level is the reduced Liouville volume of the slice.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`: the
  Duistermaat–Heckman measure of the saturation of a section has density `(2π)ⁿ` times the reduced
  volume of the slice.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`:
  the same for the part of the saturation in a measurable invariant set, with density the integral
  of the fibre volume density over the corresponding part of each level.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3 and its proof).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E'' H''} {r : ℕ}

/-- **The fibre volume density is the reduced volume density.** If the slice `b ↦ s (c, b)` and a
map `q` into a manifold `X` pull the two-forms `σ` and `τ` back to the same form at `b`, then the
fibre volume density of `s` at `(c, b)` is the coefficient of the volume form `τ^r / r!` at `q b` on
the images under `dq_b` of the standard basis of `ℝ^{2r}`. -/
theorem fiberVolumeDensity_eq_volumeForm_mfderiv {X : Type*} [TopologicalSpace X]
    [ChartedSpace H'' X] [IsManifold J ∞ X] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {τ : SmoothTwoForm J X} {s : F × (Fin (2 * r) → ℝ) → M} {q : (Fin (2 * r) → ℝ) → X} {c : F}
    {b : Fin (2 * r) → ℝ} (hs : MDifferentiableAt 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b))
    (hτ : TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q τ.val b) :
    σ.fiberVolumeDensity r s (c, b) =
      (τ.volumeForm r).val (q b) fun l ↦ mfderiv 𝓘(ℝ, Fin (2 * r) → ℝ) J q b (Pi.single l 1) := by
  -- The parameter directions of `s` at `(c, b)` are the directions of the slice at `b`.
  have hinr : HasMFDerivAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, F × (Fin (2 * r) → ℝ))
      (fun b' : Fin (2 * r) → ℝ ↦ (c, b')) b (ContinuousLinearMap.inr ℝ F (Fin (2 * r) → ℝ)) :=
    ((hasFDerivAt_const c b).prodMk (hasFDerivAt_id b)).hasMFDerivAt
  have hd (v : Fin (2 * r) → ℝ) :
      mfderiv 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b) (0, v) =
        mfderiv 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b' ↦ s (c, b')) b v := by
    have h := (hs.hasMFDerivAt.comp b hinr).mfderiv
    exact (DFunLike.congr_fun h v).symm
  -- Pullback commutes with the volume form, so the hypothesis passes to the volume forms.
  have hvol : TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b' ↦ s (c, b'))
      (σ.volumeForm r).val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q (τ.volumeForm r).val b := by
    rw [mpullback_volumeForm_apply, mpullback_volumeForm_apply, hτ]
  rw [fiberVolumeDensity_apply]
  refine ((congrArg ((σ.volumeForm r).val (s (c, b))) (funext fun l ↦ hd _)).trans
    (TauCeti.mpullback_apply (fun b' ↦ s (c, b')) (σ.volumeForm r).val b
      fun l ↦ Pi.single l 1).symm).trans ?_
  rw [hvol]
  exact TauCeti.mpullback_apply q (τ.volumeForm r).val b _

variable [FiniteDimensional ℝ E''] [Fact (finrank ℝ E'' = 2 * r)]

/-- **The fibre volume density is carried to the reduced Liouville measure.** Let `V` be an open
set of parameters `b` of the level `c`, and let `q : ℝ^{2r} → X`, differentiable and injective on
`V`, pull a two-form `τ` on `X` back to the form that the slice `b ↦ s (c, b)` pulls `σ` back to.
Then `q` carries Lebesgue measure on `V`, weighted by the absolute value of the fibre volume density
of `s`, to the Liouville measure `|τ^r / r!|` restricted to the slice image `q(V)`. -/
theorem map_withDensity_fiberVolumeDensity_eq_liouvilleMeasure_restrict_image {X : Type*}
    [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M} {τ : SmoothTwoForm J X}
    {s : F × (Fin (2 * r) → ℝ) → M} {q : (Fin (2 * r) → ℝ) → X} {c : F}
    {V : Set (Fin (2 * r) → ℝ)} (hV : IsOpen V)
    (hs : ∀ b ∈ V, MDifferentiableAt 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b))
    (hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J q V) (hinj : InjOn q V)
    (hτ : ∀ b ∈ V, TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q τ.val b) :
    ((volume.restrict V).withDensity fun b ↦
        ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)|).map q =
      (τ.liouvilleMeasure r).restrict (q '' V) := by
  rw [liouvilleMeasure_def, ← RoughForm.map_withDensity_restrict_eq_restrict_image _
    (Pi.basisFun ℝ (Fin (2 * r))) hV hq hinj, Basis.addHaar_basisFun]
  refine congrArg _ (withDensity_congr_ae ((ae_restrict_iff' hV.measurableSet).2
    (Filter.Eventually.of_forall fun b hb ↦ ?_)))
  simp_rw [Pi.basisFun_apply, fiberVolumeDensity_eq_volumeForm_mfderiv (hs b hb) (hτ b hb)]

/-- **The fibre volume density integrates to the reduced volume.** Let `V` be an open set of
parameters `b` of the level `c`, and let `q : ℝ^{2r} → X`, differentiable and injective on `V`,
pull a two-form `τ` on `X` back to the form that the slice `b ↦ s (c, b)` pulls `σ` back to. Then
the integral over `V` of the absolute value of the fibre volume density of `s` is the Liouville
volume `|τ^r / r!|` of the slice image `q(V)`. -/
theorem lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image {X : Type*} [TopologicalSpace X]
    [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M} {τ : SmoothTwoForm J X}
    {s : F × (Fin (2 * r) → ℝ) → M} {q : (Fin (2 * r) → ℝ) → X} {c : F}
    {V : Set (Fin (2 * r) → ℝ)} (hV : IsOpen V)
    (hs : ∀ b ∈ V, MDifferentiableAt 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b))
    (hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J q V) (hinj : InjOn q V)
    (hτ : ∀ b ∈ V, TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q τ.val b) :
    ∫⁻ b in V, ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)| =
      τ.liouvilleMeasure r (q '' V) := by
  have hΦ : AEMeasurable q ((volume.restrict V).withDensity fun b ↦
      ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)|) :=
    (hq.continuousOn.aemeasurable hV.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have h := congrArg (fun ν : Measure X ↦ ν univ)
    (map_withDensity_fiberVolumeDensity_eq_liouvilleMeasure_restrict_image hV hs hq hinj hτ)
  simpa only [Measure.map_apply_of_aemeasurable hΦ MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] using h

end SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {n r : ℕ} {R : Fin n → E} {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The part of a family of sections over `U` landing in a measurable set `D`, read in action
coordinates, is measurable, and the absolute fibre volume density, extended by zero off it, is
almost everywhere measurable. -/
private theorem measurableSet_and_aemeasurable_indicator [MeasurableSpace M] [BorelSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {D : Set M} (hD : MeasurableSet D) :
    MeasurableSet {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
        (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ D} ∧
      AEMeasurable ({q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
        (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ D}.indicator
          fun q ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, q.1 j • B j, q.2)|) volume := by
  have hK : Continuous fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (∑ j, q.1 j • B j, q.2) := by
    fun_prop
  have hV : IsOpen {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) | (∑ j, q.1 j • B j, q.2) ∈ U} :=
    hU.preimage hK
  have hW : MeasurableSet {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
      (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ D} := by
    convert (hs.continuousOn.comp hK.continuousOn fun _ hq ↦ hq).measurableSet_preimage_inter
      hV.measurableSet hD using 1
    ext q
    exact and_comm
  refine ⟨hW, (aemeasurable_indicator_iff hW).2 ?_⟩
  exact (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
    (((σ.continuousOn_fiberVolumeDensity hU (hs.of_le (by simp))).comp hK.continuousOn
      fun _ hq ↦ hq).aemeasurable hV.measurableSet |>.mono_measure
        (Measure.restrict_mono (fun _ ↦ And.left) le_rfl))

/-- The integral of the fibre volume density over a slice of a measurable set `W` of action
coordinates is the integral over the whole slice of its extension by zero off `W`. -/
private theorem lintegral_setOf_mem_eq_lintegral_indicator {m : ℕ}
    {W : Set ((Fin n → ℝ) × (Fin m → ℝ))} (hW : MeasurableSet W)
    (f : (Fin n → ℝ) × (Fin m → ℝ) → ENNReal) (a : Fin n → ℝ) :
    ∫⁻ b in {b | (a, b) ∈ W}, f (a, b) = ∫⁻ b, W.indicator f (a, b) := by
  have hWa : MeasurableSet {b | (a, b) ∈ W} := measurable_prodMk_left hW
  rw [← lintegral_indicator hWa]
  exact lintegral_congr fun b ↦ Set.indicator_comp_right (Prod.mk a) (x := b)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The slice integrals of the fibre volume density are measurable.** For a smooth family of
sections `s` over an open set `U` and a measurable set `D`, the integral of the absolute fibre
volume density of `s` over the parameters `b` with `(c, b) ∈ U` and `s (c, b) ∈ D` depends almost
everywhere measurably on the coordinates `a` of `c = ∑ⱼ aⱼ Bⱼ`. -/
theorem aemeasurable_lintegral_fiberVolumeDensity [MeasurableSpace M] [BorelSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {D : Set M} (hD : MeasurableSet D) :
    AEMeasurable (fun a : Fin n → ℝ ↦
      ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U ∧ s (∑ j, a j • B j, b) ∈ D},
        ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, a j • B j, b)|) volume := by
  obtain ⟨hW, hf⟩ := measurableSet_and_aemeasurable_indicator (σ := σ) B hU hs hD
  rw [Measure.volume_eq_prod] at hf
  exact hf.lintegral_prod_right'.congr (Filter.Eventually.of_forall fun a ↦
    (lintegral_setOf_mem_eq_lintegral_indicator hW _ a).symm)

/-- **The Duistermaat–Heckman measure of an invariant part of a saturation.** In the setting of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity`, let `D`
be a measurable `G`-invariant set. The pushforward along the moment map of the Liouville measure of
the part of the saturation `{g • s p | p ∈ U}` in `D` is the image under `a ↦ ∑ⱼ aⱼ Bⱼ` of
Lebesgue measure with density `(2π)ⁿ` times the integral of the absolute fibre volume density of `s`
over the parameters `b` with `(c, b) ∈ U` and `s (c, b) ∈ D`, at `c = ∑ⱼ aⱼ Bⱼ`. -/
theorem map_liouvilleMeasure_restrict_inter_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {D : Set M} (hD : MeasurableSet D)
    (hDG : ∀ (g : G) (x : M), g • x ∈ D ↔ x ∈ D) :
    ((σ.liouvilleMeasure N).restrict ({x | ∃ g : G, ∃ p ∈ U, g • s p = x} ∩ D)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U ∧ s (∑ j, a j • B j, b) ∈ D},
            ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, a j • B j, b)|).map
          fun a ↦ ∑ j, a j • B j := by
  rw [h.map_liouvilleMeasure_restrict_inter_eq B hU hs hμs hfree hinj hexp hRB hper hlat hN hD hDG]
  obtain ⟨hW, hf⟩ := measurableSet_and_aemeasurable_indicator (σ := σ) B hU hs hD
  have hL : Continuous fun a : Fin n → ℝ ↦ ∑ j, a j • B j := by fun_prop
  -- The first marginal of the weighted measure integrates the weight over the slices.
  have hF := Measure.fst_withDensity_prod (μ := (volume : Measure (Fin n → ℝ)))
    (ν := (volume : Measure (Fin (2 * r) → ℝ))) (by rw [← Measure.volume_eq_prod]; exact hf)
  rw [Measure.fst, ← Measure.volume_eq_prod, withDensity_indicator hW] at hF
  rw [show (fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ ∑ j, q.1 j • B j) =
      (fun a ↦ ∑ j, a j • B j) ∘ Prod.fst from rfl,
    ← Measure.map_map hL.measurable measurable_fst, hF]
  congr 3
  funext a
  exact (lintegral_setOf_mem_eq_lintegral_indicator hW _ a).symm

end SmoothTwoForm.HamiltonianTorusData

/-- **The Duistermaat–Heckman measure of the saturation of a section has density `(2π)ⁿ` times
the reduced volume of the slice.** In the setting of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`, suppose that for
each level `c` a map `q_c : ℝ^{2r} → X_c` into a manifold of dimension `2 r` with a two-form `τ_c`
is differentiable and injective on the slice domain `V_c = {b | (c, b) ∈ U}`, and that on `V_c`
the slice `b ↦ s (c, b)` and `q_c` pull `σ` and `τ_c` back to the same form, as for the reduced
space `μ⁻¹(c) / G` with its reduced form. Then the pushforward along the moment map of the
Liouville measure of the saturation `{g • s p | p ∈ U}` is the image under `a ↦ ∑ⱼ aⱼ Bⱼ` of
Lebesgue measure with density `(2π)ⁿ |τ_c^r / r!|(q_c(V_c))` at `c = ∑ⱼ aⱼ Bⱼ`. -/
theorem SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)]
    {τ : ∀ c, SmoothTwoForm J (X c)} {q : ∀ c, (Fin (2 * r) → ℝ) → X c}
    (hq : ∀ c, MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (q c) {b | (c, b) ∈ U})
    (hqinj : ∀ c, InjOn (q c) {b | (c, b) ∈ U})
    (hτ : ∀ p ∈ U,
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (p.1, b)) σ.val p.2 =
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (q p.1) (τ p.1).val p.2) :
    ((σ.liouvilleMeasure N).restrict {x | ∃ g : G, ∃ p ∈ U, g • s p = x}).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          (τ (∑ j, a j • B j)).liouvilleMeasure r
            (q (∑ j, a j • B j) '' {b | (∑ j, a j • B j, b) ∈ U})).map
          fun a ↦ ∑ j, a j • B j := by
  rw [← inter_univ {x | ∃ g : G, ∃ p ∈ U, g • s p = x},
    h.map_liouvilleMeasure_restrict_inter_eq_withDensity B hU hs hμs hfree hinj hexp hRB hper hlat
      hN MeasurableSet.univ fun _ _ ↦ Iff.rfl]
  congr 3
  funext a
  simp only [mem_univ, and_true]
  exact SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image
    (hU.preimage (by fun_prop))
    (fun b hb ↦ (hs.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp)) (hq _) (hqinj _)
    fun b hb ↦ hτ (_, b) hb

end TauCeti
