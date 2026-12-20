/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Parametrization
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Section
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
* `TauCeti.SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image`: its integral over
  a level is the reduced Liouville volume of the slice;
  `TauCeti.SmoothTwoForm.setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image` integrates it
  over a measurable part of the slice domain.
* `TauCeti.SmoothTwoForm.setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image_comp`: the same
  for a slice read through a map into a level and a projection identifying only points of one
  orbit, such as the orbit projection to the reduced space.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`: the
  Duistermaat–Heckman measure of the saturation of a section has density `(2π)ⁿ` times the reduced
  volume of the slice.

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
open scoped ContDiff Manifold Topology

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

/-- **The fibre volume density integrates to the reduced volume.** Let `V` be an open set of
parameters `b` of the level `c`, and let `q : ℝ^{2r} → X`, differentiable and injective on `V`,
pull a two-form `τ` on `X` back to the form that the slice `b ↦ s (c, b)` pulls `σ` back to. Then
for every measurable `W ⊆ V` the integral over `W` of the absolute value of the fibre volume
density of `s` is the Liouville volume `|τ^r / r!|` of the slice image `q(W)`. -/
theorem setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image {X : Type*}
    [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M} {τ : SmoothTwoForm J X}
    {s : F × (Fin (2 * r) → ℝ) → M} {q : (Fin (2 * r) → ℝ) → X} {c : F}
    {V W : Set (Fin (2 * r) → ℝ)} (hV : IsOpen V) (hW : MeasurableSet W) (hWV : W ⊆ V)
    (hs : ∀ b ∈ V, MDifferentiableAt 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b))
    (hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J q V) (hinj : InjOn q V)
    (hτ : ∀ b ∈ V, TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q τ.val b) :
    ∫⁻ b in W, ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)| =
      τ.liouvilleMeasure r (q '' W) := by
  rw [liouvilleMeasure_def, ← RoughForm.setLIntegral_ofReal_abs_apply_mfderiv_eq_measure_image _
    (Pi.basisFun ℝ (Fin (2 * r))) hV hW hWV hq hinj, Basis.addHaar_basisFun]
  exact setLIntegral_congr_fun hW fun b hb ↦ by
    simp_rw [Pi.basisFun_apply, fiberVolumeDensity_eq_volumeForm_mfderiv (hs b (hWV hb))
      (hτ b (hWV hb))]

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
      τ.liouvilleMeasure r (q '' V) :=
  setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image hV hV.measurableSet subset_rfl hs hq
    hinj hτ

/-- **The fibre volume of a section is the reduced volume of its slice image.** Let `π` read
points `ι z` of `M`, such as the points of a level `μ⁻¹(c)`, in a manifold `X` with a two-form `τ`,
identifying two of them only if they lie in one `G`-orbit. Let `s` be smooth at the points
`(a, b)` with `b` in an open set `V`, no two of which lie in one orbit, and let `t` read the slice
`b ↦ s (a, b)`: `ι (t b) = s (a, b)` on `V`, and wherever `ι ∘ t` is smooth the composite
`π ∘ t` is differentiable and pulls `τ` back to the pullback of `σ` along `ι ∘ t`. Then for every
measurable `W ⊆ V` the image `(π ∘ t)(W)` is measurable, and its Liouville volume `|τ^r / r!|` is
the integral over `W` of the absolute value of the fibre volume density of `s`. -/
theorem setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image_comp {X : Type*}
    [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M} {τ : SmoothTwoForm J X}
    {G : Type*} [SMul G M] {Z : Type*} {ι : Z → M} {π : Z → X}
    (hπ : ∀ z z', π z = π z' → ∃ g : G, g • ι z = ι z') {s : F × (Fin (2 * r) → ℝ) → M} {a : F}
    {V W : Set (Fin (2 * r) → ℝ)} (hV : IsOpen V) (hW : MeasurableSet W) (hWV : W ⊆ V)
    (hs : ∀ b ∈ V, ContMDiffAt 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s (a, b))
    (hinj : ∀ b ∈ V, ∀ b' ∈ V, ∀ g : G, g • s (a, b) = s (a, b') → b = b')
    {t : (Fin (2 * r) → ℝ) → Z} (ht : ∀ b ∈ V, ι (t b) = s (a, b))
    (hτ : ∀ b, ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b ↦ ι (t b)) b →
      MDifferentiableAt 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) b ∧
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ ι (t b)) σ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) τ.val b) :
    MeasurableSet ((π ∘ t) '' W) ∧
      ∫⁻ b in W, ENNReal.ofReal |σ.fiberVolumeDensity r s (a, b)| =
        τ.liouvilleMeasure r ((π ∘ t) '' W) := by
  -- Near each point of `V`, `ι ∘ t` is the smooth slice of `s`.
  have heq (b : Fin (2 * r) → ℝ) (hb : b ∈ V) : (fun b' ↦ ι (t b')) =ᶠ[𝓝 b] fun b' ↦ s (a, b') :=
    Filter.eventually_of_mem (hV.mem_nhds hb) fun b' hb' ↦ ht b' hb'
  have hslice (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :
      ContMDiffAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b' ↦ s (a, b')) b :=
    (hs b hb).comp b (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hread (b : Fin (2 * r) → ℝ) (hb : b ∈ V) :=
    hτ b ((hslice b hb).congr_of_eventuallyEq (heq b hb))
  have hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ t) V := fun b hb ↦
    (hread b hb).1.mdifferentiableWithinAt
  -- Two slice parameters with the same reading lie in one orbit, hence are equal.
  have hqinj : InjOn (π ∘ t) V := by
    intro b hb b' hb' hbb'
    obtain ⟨g, hg⟩ := hπ (t b) (t b') hbb'
    rw [ht b hb, ht b' hb'] at hg
    exact hinj b hb b' hb' g hg
  refine ⟨hW.image_of_continuousOn_injOn (hq.continuousOn.mono hWV) (hqinj.mono hWV),
    setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_image hV hW hWV
      (fun b hb ↦ (hs b hb).mdifferentiableAt (by simp)) hq hqinj fun b hb ↦ ?_⟩
  rw [← (heq b hb).mpullback_eq]
  exact (hread b hb).2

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
  rw [h.map_liouvilleMeasure_restrict_eq B hU hs hμs hfree hinj hexp hRB hper hlat hN]
  set L : (Fin n → ℝ) → StrongDual ℝ E := fun a ↦ ∑ j, a j • B j
  have hL : Continuous L := by fun_prop
  set W := {p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) | (L p.1, p.2) ∈ U}
  have hK : Continuous fun p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (L p.1, p.2) := by fun_prop
  have hW : IsOpen W := hU.preimage hK
  have hf : AEMeasurable (fun p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦
      ENNReal.ofReal |σ.fiberVolumeDensity r s (L p.1, p.2)|) (volume.restrict W) :=
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
      (((σ.continuousOn_fiberVolumeDensity hU (hs.of_le (by simp))).comp hK.continuousOn
        fun _ hp ↦ hp).aemeasurable hW.measurableSet)
  -- The first marginal of the weighted measure integrates the weight over the slices of `W`.
  have hfst : ((volume.restrict W).withDensity fun p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦
        ENNReal.ofReal |σ.fiberVolumeDensity r s (L p.1, p.2)|).map Prod.fst =
      volume.withDensity fun a ↦ ∫⁻ b in {b | (L a, b) ∈ U},
        ENNReal.ofReal |σ.fiberVolumeDensity r s (L a, b)| := by
    have hF := Measure.fst_withDensity_prod (μ := (volume : Measure (Fin n → ℝ)))
      (ν := (volume : Measure (Fin (2 * r) → ℝ)))
      (by rw [← Measure.volume_eq_prod]; exact (aemeasurable_indicator_iff hW.measurableSet).2 hf)
    rw [Measure.fst, ← Measure.volume_eq_prod, withDensity_indicator hW.measurableSet] at hF
    rw [hF]
    refine congrArg _ (funext fun a ↦ ?_)
    have hWa : MeasurableSet {b | (L a, b) ∈ U} :=
      (hW.preimage (by fun_prop : Continuous fun b : Fin (2 * r) → ℝ ↦ (a, b))).measurableSet
    rw [← lintegral_indicator hWa]
    exact lintegral_congr fun b ↦ (Set.indicator_comp_right (Prod.mk a) (x := b)).symm
  -- The image along `(a, b) ↦ L a` factors through the first projection.
  rw [show (fun p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ ∑ j, p.1 j • B j) = L ∘ Prod.fst from rfl,
    ← Measure.map_map hL.measurable measurable_fst, hfst]
  congr 3
  funext a
  exact SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image (c := L a)
    (hU.preimage (by fun_prop))
    (fun b hb ↦ (hs.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp)) (hq _) (hqinj _)
    fun b hb ↦ hτ (L a, b) hb

end TauCeti
