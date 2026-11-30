/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.ChangeOfVariables
public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Pullback
public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Pushforward
public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Submersion
public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.SmoothMap
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.ProjectionGraph

/-!
# Continuity of the pullback and the pushforward along a smooth map in the normal topology

Let `f` be smooth on an open set `Ω` of a finite-dimensional real inner product space `E`, with
values in an open set `Ω'` of `E'`, and let `Γ` be a cone of nonzero covectors over `Ω'`, closed in
`Ω' × (E' \ {0})`, which does not meet the normal set of `f`: no `(f x, η) ∈ Γ` with `x ∈ Ω` has
`Df(x)ᵀ η = 0`. Every distribution `T` with wave front set in `Γ` then has a pullback `f^* T`
(`Distribution.pullback`), whose wave front set lies in the fixed cone

`f^* Γ = {(x, Df(x)ᵀ η) | x ∈ Ω, (f x, η) ∈ Γ}` (`TauCeti.covectorPullback`).

This file proves that the pullback is continuous for the normal topologies of Hörmander's spaces
(`TauCeti.WaveFrontSpace.pullbackCLM`):

`f^* : 𝓓'_Γ(Ω') →L[ℂ] 𝓓'_{f^* Γ}(Ω)`

(Brouder, Dang and Hélein, Theorem 6.3). It is assembled from the continuity of the pullback to
`E × {0}`, along surjective linear maps and along changes of variables.

## The argument

The pullback is `f^* T = ι^* (g^* T)`, where `g (x, y) = f x + y` (`TauCeti.addSnd`) is a
submersion on the open set `W = {(x, y) | x ∈ Ω, f x + y ∈ Ω'}` and `ι x = (x, 0)`
(`Distribution.pullback_eq_pullbackInl`). The submersion factors as `g = π ∘ Φ` through the shear
`Φ (x, y) = (x, f x + y)`, a smooth change of variables of `E × E'` over `Ω` with inverse
`(x, z) ↦ (x, z - f x)` (the inverse of the graph chart
`ContinuousLinearMap.projectionGraphChart`), and the projection `π (x, z) = z`. So `g^* = Φ^* π^*`
(`Distribution.compCLMOfSubmersion_comp`), and `f^*` is the composition of three maps already known
to be continuous in the normal topology, with fixed cones in between:

* `π^* : 𝓓'_Γ(Ω') →L[ℂ] 𝓓'_{πᵀ Γ}(E × Ω')` (`TauCeti.WaveFrontSpace.pullbackLinearCLM`);
* `Φ^* : 𝓓'_{πᵀ Γ}(E × Ω') →L[ℂ] 𝓓'_{Φ^* πᵀ Γ}(W)`
  (`TauCeti.WaveFrontSpace.compCLMOfOpenPartialHomeomorph`), with
  `Φ^* πᵀ Γ ⊆ g^* Γ` by the chain rule;
* `ι^* : 𝓓'_{g^* Γ}(W) →L[ℂ] 𝓓'_{ιᵀ g^* Γ}(Ω)` (`TauCeti.WaveFrontSpace.pullbackInlCLM`), with
  `ιᵀ g^* Γ ⊆ f^* Γ`.

Each step needs its source cone closed. A pulled-back cone is closed when the transposed
derivatives have continuous left inverses (`TauCeti.isOpen_diff_covectorPullback_of_leftInverse`).
For `πᵀ Γ` this holds for every surjective linear map (`TauCeti.isOpen_diff_pullbackLinearCone`).
For `g^* Γ` it holds since `Dg(x, y)ᵀ η = (Df(x)ᵀ η, η)` recovers `η` as the second component.
The restriction `ι^*` also needs `g^* Γ` to contain no conormal covector `((x, 0), (0, η))` of
`E × {0}`: such a covector comes from some `(f x, η) ∈ Γ` with `Df(x)ᵀ η = 0`, which the hypothesis
on the normal set of `f` excludes (`TauCeti.notMem_covectorPullback_addSnd`).

## The pushforward

Now let `Φ` be smooth on `Ω`, with values in `E'`, let `χ` be a test function on `Ω`, and let `Γ`
be a cone of nonzero covectors over `Ω`, closed in `Ω × (E \ {0})`. The pushforward
`Φ_* (χ T) : g ↦ T (χ (g ∘ Φ))` (`Distribution.cutoffPushforwardCLM`) of a distribution `T` with
wave front set in `Γ` has wave front set in the fixed set

`Φ_* Γ = {(Φ x, η) | x ∈ supp χ, η ≠ 0, (x, DΦ(x)ᵀ η) ∈ Γ ∪ (supp χ × {0})}`
(`TauCeti.covectorPushforward`)

(`Distribution.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`). This file also
proves that the pushforward is continuous for the normal topologies
(`TauCeti.WaveFrontSpace.cutoffPushforwardCLM`):

`Φ_* (χ ·) : 𝓓'_Γ(Ω) →L[ℂ] 𝓓'_{Φ_* Γ}(Ω')`.

The argument dualizes the one for the pullback. The map factors as `Φ = π ∘ S ∘ ι` through
`ι x = (x, 0)`, the shear `S (x, y) = (x, Φ x + y)` above (for `f = Φ`) and `π (x, z) = z`. The
shear has unit Jacobian, so pushing forward along `S` is pulling back along `S⁻¹`. With a test
function `χ'` on `Ω × E'` equal to one near the graph `S (supp χ × {0})` of `Φ` over `supp χ`,
`Φ_* (χ T) = π_* (χ' (S⁻¹)^* (ι_* (χ T)))`, a composition of three maps already known to be
continuous in the normal topology:

* `ι_* (χ ·) : 𝓓'_Γ(Ω) →L[ℂ] 𝓓'_{ι_* Γ}(Ω × E')`
  (`TauCeti.WaveFrontSpace.cutoffPushforwardLinearCLM`);
* `(S⁻¹)^* : 𝓓'_{ι_* Γ}(Ω × E') →L[ℂ] 𝓓'_{(S⁻¹)^* ι_* Γ}(Ω × E')`
  (`TauCeti.WaveFrontSpace.compCLMOfOpenPartialHomeomorph`), which needs `ι_* Γ` closed: it is,
  since `supp χ` is compact (`TauCeti.isOpen_diff_pushforwardCone`);
* `π_* (χ' ·) : 𝓓'_{(S⁻¹)^* ι_* Γ}(Ω × E') →L[ℂ] 𝓓'_{π_* (S⁻¹)^* ι_* Γ}(Ω')`, again
  `TauCeti.WaveFrontSpace.cutoffPushforwardLinearCLM`, with `π_* (S⁻¹)^* ι_* Γ ⊆ Φ_* Γ` by the
  chain rule: a covector `(0, η)` over `(x, Φ x)` comes from `(DΦ(x)ᵀ η, η)` over `(x, 0)`.

## Main declarations

* `TauCeti.WaveFrontSpace.pullbackCLM`: the pullback `f^* : 𝓓'_Γ(Ω') →L[ℂ] 𝓓'_{f^* Γ}(Ω)`.
* `TauCeti.WaveFrontSpace.toDistribution_pullbackCLM`: it is `Distribution.pullback`.
* `TauCeti.WaveFrontSpace.cutoffPushforwardCLM`: the pushforward
  `Φ_* (χ ·) : 𝓓'_Γ(Ω) →L[ℂ] 𝓓'_{Φ_* Γ}(Ω')`.
* `TauCeti.WaveFrontSpace.toDistribution_cutoffPushforwardCLM`: it is
  `Distribution.cutoffPushforwardCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 (the pullback and its sequential continuity on `𝓓'_Γ`) and
  Theorem 8.2.13 (the wave front set of a pushforward).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 6.3 (continuity of the pullback in the normal topology).
-/

public section

noncomputable section

open Function Set TopologicalSpace MeasureTheory WithLp ContinuousLinearMap
open scoped Distributions ContDiff InnerProduct

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-! ### The shear `(x, y) ↦ (x, f x + y)` -/

section Shear

variable {Ω : Opens E} {Ω' : Opens E'} {f : E → E'}

private theorem differentiableAt_of_mem (hf : ContDiffOn ℝ ∞ f Ω) {x : E} (hx : x ∈ Ω) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)

/-- The displacement `(x, y) ↦ (0, f x)` of the shear is continuous where `x ∈ Ω`. -/
private theorem continuousOn_shearDisp (hf : ContinuousOn f Ω) :
    ContinuousOn (fun p : WithLp 2 (E × E') ↦ inrL2 ℝ E E' (f p.fst))
      ((inlL2 ℝ E E' ∘L fstL 2 ℝ E E').range ∩ fstL 2 ℝ E E' ⁻¹' Ω) :=
  (inrL2 ℝ E E').continuous.comp_continuousOn
    (hf.comp (fstL 2 ℝ E E').continuous.continuousOn fun _ hp ↦ hp.2)

/-- The shear `Φ (x, y) = (x, f x + y)` over `Ω`, with inverse `(x, z) ↦ (x, z - f x)`: the inverse
of the chart straightening the graph of `x ↦ (0, f x)` over the range `E × {0}` of the projection
`(x, y) ↦ (x, 0)`. It factors the submersion `g (x, y) = f x + y` as `g = π ∘ Φ`. -/
private def shear (hf : ContinuousOn f Ω) :
    OpenPartialHomeomorph (WithLp 2 (E × E')) (WithLp 2 (E × E')) :=
  ((inlL2 ℝ E E' ∘L fstL 2 ℝ E E').projectionGraphChart (fun p ↦ inrL2 ℝ E E' (f p.fst))
    (Ω.isOpen.preimage (fstL 2 ℝ E E').continuous) (continuousOn_shearDisp hf)
    fun _ _ ↦ by simp).symm

private theorem shear_apply (hf : ContinuousOn f Ω) (p : WithLp 2 (E × E')) :
    shear hf p = p + inrL2 ℝ E E' (f p.fst) := by
  simp [shear]

private theorem mem_shear_source {hf : ContinuousOn f Ω} {p : WithLp 2 (E × E')} :
    p ∈ (shear hf).source ↔ p.fst ∈ Ω := by
  simp [shear]

private theorem mem_shear_target {hf : ContinuousOn f Ω} {p : WithLp 2 (E × E')} :
    p ∈ (shear hf).target ↔ p.fst ∈ Ω := by
  simp [shear]

/-- The displacement `(x, y) ↦ (0, f x)` is smooth at points with `x ∈ Ω`. -/
private theorem contDiffAt_shearDisp (hf : ContDiffOn ℝ ∞ f Ω) {p : WithLp 2 (E × E')}
    (hp : p.fst ∈ Ω) :
    ContDiffAt ℝ ∞ (fun q : WithLp 2 (E × E') ↦ inrL2 ℝ E E' (f q.fst)) p :=
  (inrL2 ℝ E E').contDiff.contDiffAt.comp p
    ((hf.contDiffAt (Ω.isOpen.mem_nhds hp)).comp p (fstL 2 ℝ E E').contDiff.contDiffAt)

private theorem contDiffOn_shear (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (shear hf.continuousOn) (shear hf.continuousOn).source := fun p hp ↦
  (ContinuousLinearMap.contDiffAt_projectionGraphChart_symm _ _ _ _ _
    (contDiffAt_shearDisp hf (by simpa using mem_shear_source.1 hp))).contDiffWithinAt

private theorem contDiffOn_shear_symm (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (shear hf.continuousOn).symm (shear hf.continuousOn).target :=
  fun p hp ↦ (ContinuousLinearMap.contDiffAt_projectionGraphChart _ _ _ _ _
    (contDiffAt_shearDisp hf (by simpa using mem_shear_target.1 hp))).contDiffWithinAt

/-- The derivative of the displacement `(x, y) ↦ (0, f x)` is `(u, v) ↦ (0, Df(x) u)`. -/
private theorem hasFDerivAt_shearDisp (hf : ContDiffOn ℝ ∞ f Ω) {p : WithLp 2 (E × E')}
    (hp : p.fst ∈ Ω) :
    HasFDerivAt (fun q : WithLp 2 (E × E') ↦ inrL2 ℝ E E' (f q.fst))
      (inrL2 ℝ E E' ∘L fderiv ℝ f p.fst ∘L fstL 2 ℝ E E') ((inlL2 ℝ E E' ∘L fstL 2 ℝ E E') p) := by
  have hfd : HasFDerivAt f (fderiv ℝ f p.fst) ((inlL2 ℝ E E' ∘L fstL 2 ℝ E E') p).fst := by
    simpa using (differentiableAt_of_mem hf hp).hasFDerivAt
  exact (inrL2 ℝ E E').hasFDerivAt.comp _ (hfd.comp _ (fstL 2 ℝ E E').hasFDerivAt)

/-- The derivative of the shear is `(u, v) ↦ (u, Df(x) u + v)`. -/
private theorem hasFDerivAt_shear (hf : ContDiffOn ℝ ∞ f Ω) {p : WithLp 2 (E × E')}
    (hp : p.fst ∈ Ω) :
    HasFDerivAt (shear hf.continuousOn)
      (ContinuousLinearMap.id ℝ _ + inrL2 ℝ E E' ∘L fderiv ℝ f p.fst ∘L fstL 2 ℝ E E') p :=
  ((inlL2 ℝ E E' ∘L fstL 2 ℝ E E').hasFDerivAt_projectionGraphChart_symm _ _ _ _
    (hasFDerivAt_shearDisp hf hp)).congr_fderiv (by ext; simp)

private theorem surjective_fderiv_shear (hf : ContDiffOn ℝ ∞ f Ω) {p : WithLp 2 (E × E')}
    (hp : p.fst ∈ Ω) : Surjective (fderiv ℝ (shear hf.continuousOn) p) := fun w ↦
  ⟨w - inrL2 ℝ E E' (fderiv ℝ f p.fst w.fst), by
    rw [(hasFDerivAt_shear hf hp).fderiv]
    simp⟩

/-- The submersion `g (x, y) = f x + y` is the projection `(x, z) ↦ z` after the shear. -/
private theorem sndL_comp_shear (hf : ContinuousOn f Ω) :
    ⇑(sndL 2 ℝ E E') ∘ shear hf = addSnd f := by
  ext p
  simp [shear_apply, add_comm]

/-- The open set `E × Ω'` on which `(x, z) ↦ z` maps into `Ω'`. -/
private def sndPreimage (Ω' : Opens E') : Opens (WithLp 2 (E × E')) :=
  ⟨sndL 2 ℝ E E' ⁻¹' Ω', Ω'.isOpen.preimage (sndL 2 ℝ E E').continuous⟩

@[simp]
private theorem mem_sndPreimage {p : WithLp 2 (E × E')} :
    p ∈ sndPreimage Ω' ↔ sndL 2 ℝ E E' p ∈ Ω' :=
  Iff.rfl

private theorem mapsTo_sndL_sndPreimage :
    MapsTo (sndL 2 ℝ E E') (sndPreimage (E := E) Ω') Ω' := fun _ hp ↦ mem_sndPreimage.1 hp

private theorem addSndDomain_subset_shear_source (hf : ContinuousOn f Ω) :
    (addSndDomain hf Ω' : Set (WithLp 2 (E × E'))) ⊆ (shear hf).source := fun _ hp ↦
  mem_shear_source.2 (mem_addSndDomain.1 hp).1

private theorem mapsTo_shear_addSndDomain (hf : ContinuousOn f Ω) :
    MapsTo (shear hf) (addSndDomain hf Ω')
      (sndPreimage (E := E) Ω' : Set (WithLp 2 (E × E'))) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_sndPreimage, ← comp_apply (f := ⇑(sndL 2 ℝ E E')), sndL_comp_shear]
  exact mapsTo_addSnd hf hp

/-- The inverse shear is `(x, z) ↦ (x, z - f x)`. -/
private theorem shear_symm_apply (hf : ContinuousOn f Ω) (p : WithLp 2 (E × E')) :
    (shear hf).symm p = p - inrL2 ℝ E E' (f p.fst) := by
  simp [shear]

/-- The derivative of the inverse shear is `(u, w) ↦ (u, w - Df(x) u)`. -/
private theorem hasFDerivAt_shear_symm (hf : ContDiffOn ℝ ∞ f Ω) {p : WithLp 2 (E × E')}
    (hp : p.fst ∈ Ω) :
    HasFDerivAt (shear hf.continuousOn).symm
      (ContinuousLinearMap.id ℝ _ - inrL2 ℝ E E' ∘L fderiv ℝ f p.fst ∘L fstL 2 ℝ E E') p :=
  ((inlL2 ℝ E E' ∘L fstL 2 ℝ E E').hasFDerivAt_projectionGraphChart _ _ _ _
    (hasFDerivAt_shearDisp hf hp)).congr_fderiv (by ext; simp)

/-- **The shear preserves volume**: its derivative `(u, v) ↦ (u, Df(x) u + v)` has
determinant `1`. -/
private theorem det_fderiv_shear [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : ContDiffOn ℝ ∞ f Ω) {p : WithLp 2 (E × E')} (hp : p.fst ∈ Ω) :
    (fderiv ℝ (shear hf.continuousOn) p).det = 1 :=
  (inlL2 ℝ E E' ∘L fstL 2 ℝ E E').det_fderiv_projectionGraphChart_symm _ _ _ _
    (hasFDerivAt_shearDisp hf hp) (by ext; simp)

/-- The inverse shear is smooth on its source. -/
private theorem contDiffOn_shear_symm_source (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (shear hf.continuousOn).symm (shear hf.continuousOn).symm.source := by
  simpa using contDiffOn_shear_symm hf

/-- The inverse of the inverse shear is smooth on its target. -/
private theorem contDiffOn_shear_symm_symm (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (shear hf.continuousOn).symm.symm
      (shear hf.continuousOn).symm.target := by
  simpa using contDiffOn_shear hf

/-- The open set `Ω × E'` of `(x, z)` with `x ∈ Ω`, the source and the target of the shear. -/
private def fstPreimage (Ω : Opens E) : Opens (WithLp 2 (E × E')) :=
  ⟨fstL 2 ℝ E E' ⁻¹' Ω, Ω.isOpen.preimage (fstL 2 ℝ E E').continuous⟩

@[simp]
private theorem mem_fstPreimage {p : WithLp 2 (E × E')} :
    p ∈ fstPreimage (E' := E') Ω ↔ fstL 2 ℝ E E' p ∈ Ω :=
  Iff.rfl

private theorem fstPreimage_subset_shear_symm_source (hf : ContinuousOn f Ω) :
    (fstPreimage (E' := E') Ω : Set (WithLp 2 (E × E'))) ⊆ (shear hf).symm.source := fun _ hp ↦
  (mem_shear_target (hf := hf)).2 (by simpa using hp)

private theorem mapsTo_shear_symm_fstPreimage (hf : ContinuousOn f Ω) :
    MapsTo (shear hf).symm (fstPreimage (E' := E') Ω) (fstPreimage (E' := E') Ω) :=
  fun p hp ↦ by simpa [shear_symm_apply] using hp

end Shear

/-! ### The cone `g^* Γ` of the submersion `(x, y) ↦ f x + y` -/

section AddSndCone

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {Ω : Opens E} {Ω' : Opens E'}
  {f : E → E'} {Γ : Set (E' × E')}

/-- The second component `(x, y) ↦ y` recovers `η` from `Dg(x, y)ᵀ η = (Df(x)ᵀ η, η)`. -/
private theorem sndL_adjoint_fderiv_addSnd (hf : ContDiffOn ℝ ∞ f Ω) {p : WithLp 2 (E × E')}
    (hp : p ∈ addSndDomain hf.continuousOn Ω') (η : E') :
    sndL 2 ℝ E E' ((fderiv ℝ (addSnd f) p).adjoint η) = η := by
  simp [adjoint_fderiv_addSnd_apply (differentiableAt_of_mem hf (mem_addSndDomain.1 hp).1)]

/-- **The cone `g^* Γ` is closed** in `W × ((E × E') \ {0})`, since the transpose of
`Dg(x, y)` has the continuous left inverse `(x, y) ↦ y`. -/
private theorem isOpen_diff_covectorPullback_addSnd (hf : ContDiffOn ℝ ∞ f Ω)
    (hΓ : IsOpen (((Ω' : Set E') ×ˢ {0}ᶜ) \ Γ)) :
    IsOpen (((addSndDomain hf.continuousOn Ω' : Set (WithLp 2 (E × E'))) ×ˢ {0}ᶜ) \
      covectorPullback (addSnd f) (addSndDomain hf.continuousOn Ω') Γ) :=
  isOpen_diff_covectorPullback_of_leftInverse (addSndDomain hf.continuousOn Ω').isOpen
    (mapsTo_addSnd hf.continuousOn) (contDiffOn_addSnd hf).continuousOn
    ((contDiffOn_addSnd hf).continuousOn_fderiv_of_isOpen (addSndDomain _ _).isOpen (by simp))
    (fun _ ↦ sndL 2 ℝ E E') continuousOn_const (fun _ hp ↦ sndL_adjoint_fderiv_addSnd hf hp) hΓ

/-- The cone `g^* Γ` contains no zero covector, since the transpose of `Dg(x, y)` is injective. -/
private theorem ne_zero_of_mem_covectorPullback_addSnd (hf : ContDiffOn ℝ ∞ f Ω)
    (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) {q : WithLp 2 (E × E') × WithLp 2 (E × E')}
    (hq : q ∈ covectorPullback (addSnd f) (addSndDomain hf.continuousOn Ω') Γ) : q.2 ≠ 0 :=
  ne_zero_of_mem_covectorPullback
    (fun _ hp ↦ LeftInverse.injective (sndL_adjoint_fderiv_addSnd hf hp)) hΓ0 hq

/-- **The chain rule for the cones.** Pulling `Γ` back along the projection `π (x, z) = z` and
then along the shear `Φ` gives covectors of `g^* Γ`, since `g = π ∘ Φ`. -/
private theorem covectorPullback_shear_subset (hf : ContDiffOn ℝ ∞ f Ω) :
    covectorPullback (shear hf.continuousOn) (addSndDomain hf.continuousOn Ω')
        (pullbackLinearCone (sndL 2 ℝ E E') Γ) ⊆
      covectorPullback (addSnd f) (addSndDomain hf.continuousOn Ω') Γ := by
  rintro ⟨p, ζ⟩ hmem
  obtain ⟨hp, ζ₁, hζ₁, hζ₁ζ⟩ := mem_covectorPullback.1 hmem
  obtain ⟨η, hη, hηζ₁⟩ := mem_pullbackLinearCone.1 hζ₁
  have hpΩ := (mem_addSndDomain.1 hp).1
  have hg : sndL 2 ℝ E E' (shear hf.continuousOn p) = addSnd f p :=
    congrFun (sndL_comp_shear hf.continuousOn) p
  have hd : fderiv ℝ (addSnd f) p = sndL 2 ℝ E E' ∘L fderiv ℝ (shear hf.continuousOn) p := by
    rw [← sndL_comp_shear hf.continuousOn, fderiv_comp p (sndL 2 ℝ E E').differentiableAt
      (hasFDerivAt_shear hf hpΩ).differentiableAt, ContinuousLinearMap.fderiv]
  refine mem_covectorPullback.2 ⟨hp, η, by rwa [← hg], ?_⟩
  rw [hd, adjoint_comp, ContinuousLinearMap.comp_apply, hηζ₁, hζ₁ζ]

/-- Restricting `g^* Γ` to `E × {0}` gives covectors of `f^* Γ`, since
`Dg(x, 0)ᵀ η = (Df(x)ᵀ η, η)`. -/
private theorem pullbackInlCone_covectorPullback_addSnd_subset (hf : ContDiffOn ℝ ∞ f Ω) :
    pullbackInlCone (covectorPullback (addSnd f) (addSndDomain hf.continuousOn Ω') Γ) ⊆
      covectorPullback f Ω Γ := by
  rintro ⟨x, ξ⟩ hmem
  obtain ⟨η, hη⟩ := mem_pullbackInlCone.1 hmem
  have hxΩ : x ∈ Ω := by simpa using (mem_addSndDomain.1 (mem_covectorPullback.1 hη).1).1
  obtain ⟨-, hΓ, hξ⟩ := (mem_covectorPullback_addSnd_iff (p := toLp 2 (x, 0))
    (differentiableAt_of_mem hf hxΩ)).1 hη
  exact mem_covectorPullback.2 ⟨hxΩ, η, by simpa using hΓ, by simpa using hξ⟩

end AddSndCone

/-! ### The pullback as a composition -/

section Measurable

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] {Ω : Opens E} {Ω' : Opens E'} {f : E → E'}
  {Γ : Set (E' × E')}

/-- **The submersion `g` factors through the shear.** The pullback along `g (x, y) = f x + y` is
the pullback along the projection `π (x, z) = z` followed by the pullback along the shear
`Φ (x, y) = (x, f x + y)`. -/
private theorem addSndPullback_eq (hf : ContDiffOn ℝ ∞ f Ω) (T : 𝓓'(Ω', ℂ)) :
    Distribution.addSndPullback hf T =
      Distribution.compCLMOfOpenPartialHomeomorph (shear hf.continuousOn) (contDiffOn_shear hf)
        (contDiffOn_shear_symm hf) (addSndDomain_subset_shear_source hf.continuousOn)
        (mapsTo_shear_addSndDomain hf.continuousOn)
        (Distribution.compCLMOfSubmersion volume volume (sndL 2 ℝ E E')
          (sndL 2 ℝ E E').contDiff.contDiffOn mapsTo_sndL_sndPreimage
          (fun x _ ↦ surjective_fderiv_of_surjective (sndL_surjective ℝ E E') x) T) := by
  have hg := sndL_comp_shear hf.continuousOn
  have hgf : ContDiffOn ℝ ∞ (sndL 2 ℝ E E' ∘ shear hf.continuousOn)
      (addSndDomain hf.continuousOn Ω') := hg ▸ contDiffOn_addSnd hf
  have hgfΩ : MapsTo (sndL 2 ℝ E E' ∘ shear hf.continuousOn) (addSndDomain hf.continuousOn Ω')
      Ω' := hg ▸ mapsTo_addSnd hf.continuousOn
  have hgfsurj : ∀ p ∈ addSndDomain hf.continuousOn Ω',
      Surjective (fderiv ℝ (sndL 2 ℝ E E' ∘ shear hf.continuousOn) p) :=
    hg ▸ surjective_fderiv_addSnd _ (hf.differentiableOn (by simp))
  rw [← Distribution.compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume
      (hsurj := fun p hp ↦ surjective_fderiv_shear hf (mem_addSndDomain.1 hp).1),
    ← Distribution.compCLMOfSubmersion_comp volume volume (ρ := volume) (hgf := hgf)
      (hgfΩ := hgfΩ) (hgfsurj := hgfsurj),
    Distribution.addSndPullback_eq_compCLMOfSubmersion]
  exact DFunLike.congr_fun (Distribution.compCLMOfSubmersion_congr volume volume hgf hgfΩ hgfsurj
    fun p _ ↦ congrFun hg p) T

end Measurable

/-! ### The pullback as a continuous linear map -/

namespace WaveFrontSpace

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] {Ω : Opens E} {Ω' : Opens E'} {Γ : Set (E' × E')}

/-- **Continuity of the pullback along a smooth map in the normal topology.** Let `f` be smooth on
`Ω`, mapping `Ω` into `Ω'`, and let `Γ` be a cone of nonzero covectors over `Ω'`, closed in
`Ω' × (E' \ {0})`, which does not meet the normal set of `f`: no `(f x, η) ∈ Γ` with `x ∈ Ω` has
`Df(x)ᵀ η = 0`. Then the pullback `f^* T` (`Distribution.pullback`) is a continuous linear map from
`𝓓'_Γ(Ω')` to `𝓓'_{f^* Γ}(Ω)`, where `f^* Γ = {(x, Df(x)ᵀ η) | x ∈ Ω, (f x, η) ∈ Γ}`
(`TauCeti.covectorPullback`) (Brouder, Dang and Hélein, Theorem 6.3). -/
def pullbackCLM (f : E → E') (hf : ContDiffOn ℝ ∞ f Ω) (hfΩ : MapsTo f Ω Ω')
    (hΓ : IsOpen (((Ω' : Set E') ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (hN : ∀ x ∈ Ω, ∀ η, (f x, η) ∈ Γ → (fderiv ℝ f x).adjoint η ≠ 0) :
    WaveFrontSpace Ω' Γ →L[ℂ] WaveFrontSpace Ω (covectorPullback f Ω Γ) :=
  inclusionCLM (pullbackInlCone_covectorPullback_addSnd_subset hf) ∘L
    pullbackInlCLM (mapsTo_inl_addSndDomain hf.continuousOn hfΩ)
      (isOpen_diff_covectorPullback_addSnd hf hΓ)
      (fun _ hp _ ht ↦ smul_mem_covectorPullback hcone hp ht)
      (fun _ hp ↦ ne_zero_of_mem_covectorPullback_addSnd hf hΓ0 hp)
      (fun x hx η _ ↦
        notMem_covectorPullback_addSnd (differentiableAt_of_mem hf hx) (hN x hx) η) ∘L
    inclusionCLM (covectorPullback_shear_subset hf) ∘L
    compCLMOfOpenPartialHomeomorph (shear hf.continuousOn) (contDiffOn_shear hf)
      (contDiffOn_shear_symm hf) (addSndDomain_subset_shear_source hf.continuousOn)
      (mapsTo_shear_addSndDomain hf.continuousOn)
      (isOpen_diff_pullbackLinearCone (sndPreimage Ω').isOpen mapsTo_sndL_sndPreimage
        (sndL_surjective ℝ E E') hΓ)
      (fun _ hp _ ht ↦ smul_mem_pullbackLinearCone hcone hp ht)
      (fun _ hp ↦ ne_zero_of_mem_pullbackLinearCone (sndL_surjective ℝ E E') hΓ0 hp) ∘L
    pullbackLinearCLM (sndL 2 ℝ E E') mapsTo_sndL_sndPreimage (sndL_surjective ℝ E E') hΓ hcone hΓ0

@[simp]
theorem toDistribution_pullbackCLM {f : E → E'} (hf : ContDiffOn ℝ ∞ f Ω)
    (hfΩ : MapsTo f Ω Ω') (hΓ : IsOpen (((Ω' : Set E') ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (hN : ∀ x ∈ Ω, ∀ η, (f x, η) ∈ Γ → (fderiv ℝ f x).adjoint η ≠ 0)
    (u : WaveFrontSpace Ω' Γ) :
    (pullbackCLM f hf hfΩ hΓ hcone hΓ0 hN u).toDistribution =
      u.toDistribution.pullback f hf hfΩ fun x hx η hη ↦
        hN x hx η (u.waveFrontSet_toDistribution_subset hη) := by
  simp only [pullbackCLM, ContinuousLinearMap.comp_apply, toDistribution_inclusionCLM,
    toDistribution_pullbackInlCLM, toDistribution_compCLMOfOpenPartialHomeomorph,
    toDistribution_pullbackLinearCLM]
  rw [Distribution.pullback_eq_pullbackInl hf hfΩ _ (addSndPullback_eq hf _)]

end WaveFrontSpace

/-! ### The pushforward along a smooth map -/

section Pushforward

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {Ω : Opens E} {Ω' : Opens E'}
  {Φ : E → E'} {Γ : Set (E × E)}

/-- A test function on `Ω × E'` equal to one near the graph `{(x, Φ x) | x ∈ supp χ}`, the image
of `supp χ × {0}` under the shear. -/
private theorem exists_graphCutoff (hΦ : ContDiffOn ℝ ∞ Φ Ω) (χ : 𝓓(Ω, ℝ)) :
    ∃ χ' : 𝓓(fstPreimage (E' := E') Ω, ℝ),
      ∀ x ∈ tsupport χ, χ' (shear hΦ.continuousOn (inlL2 ℝ E E' x)) = 1 := by
  have hK : IsCompact (shear hΦ.continuousOn ∘ inlL2 ℝ E E' '' tsupport χ) :=
    χ.hasCompactSupport.isCompact.image_of_continuousOn
      ((shear hΦ.continuousOn).continuousOn.comp (inlL2 ℝ E E').continuous.continuousOn
        fun x hx ↦ mem_shear_source.2 (by simpa using χ.tsupport_subset hx))
  obtain ⟨χ', hχ', -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hK (by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_fstPreimage.2 (by simpa [shear_apply] using χ.tsupport_subset hx))
  exact ⟨χ', fun x hx ↦ hχ'.self_of_nhdsSet _ ⟨x, hx, rfl⟩⟩

/-- The cutoff of `TauCeti.exists_graphCutoff`. -/
private def graphCutoff (hΦ : ContDiffOn ℝ ∞ Φ Ω) (χ : 𝓓(Ω, ℝ)) :
    𝓓(fstPreimage (E' := E') Ω, ℝ) :=
  (exists_graphCutoff hΦ χ).choose

private theorem graphCutoff_shear_inlL2 (hΦ : ContDiffOn ℝ ∞ Φ Ω) {χ : 𝓓(Ω, ℝ)} {x : E}
    (hx : x ∈ tsupport χ) :
    graphCutoff (E' := E') hΦ χ (shear hΦ.continuousOn (inlL2 ℝ E E' x)) = 1 :=
  (exists_graphCutoff hΦ χ).choose_spec x hx

/-- **The pushforward along `Φ` factors through the shear.** Write `Φ = π ∘ S ∘ ι` with
`ι x = (x, 0)`, the shear `S (x, y) = (x, Φ x + y)` and `π (x, z) = z`. Pushing `χ T` forward
along `ι`, then along `S`, which is the pullback along `S⁻¹` since `S` preserves volume, and
then along `π`, with a cutoff `χ'` equal to one near the graph of `Φ` over `supp χ`, gives
`Φ_* (χ T)`. -/
private theorem cutoffPushforwardCLM_graphCutoff_comp (hΦ : ContDiffOn ℝ ∞ Φ Ω) (χ : 𝓓(Ω, ℝ))
    (T : 𝓓'(Ω, ℂ)) :
    Distribution.cutoffPushforwardCLM (Ω' := Ω') (graphCutoff hΦ χ) (sndL 2 ℝ E E')
        (sndL 2 ℝ E E').contDiff.contDiffOn
        (Distribution.compCLMOfOpenPartialHomeomorph (shear hΦ.continuousOn).symm
          (contDiffOn_shear_symm_source hΦ) (contDiffOn_shear_symm_symm hΦ)
          (fstPreimage_subset_shear_symm_source hΦ.continuousOn)
          (mapsTo_shear_symm_fstPreimage hΦ.continuousOn)
          (Distribution.cutoffPushforwardCLM χ (inlL2 ℝ E E') (inlL2 ℝ E E').contDiff.contDiffOn
            T)) =
      Distribution.cutoffPushforwardCLM χ Φ hΦ T := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  rw [Distribution.cutoffPushforwardCLM_apply, Distribution.compCLMOfOpenPartialHomeomorph_apply,
    Distribution.cutoffPushforwardCLM_apply, Distribution.cutoffPushforwardCLM_apply]
  congr 1
  ext x
  rw [TestFunction.cutoffCompCLM_apply, TestFunction.cutoffCompCLM_apply]
  by_cases hx : x ∈ tsupport χ
  · have hxΩ : (inlL2 ℝ E E' x).fst ∈ Ω := by simpa using χ.tsupport_subset hx
    have hxt : inlL2 ℝ E E' x ∈ (shear hΦ.continuousOn).symm.target := by
      rw [OpenPartialHomeomorph.symm_target]
      exact mem_shear_source.2 hxΩ
    rw [TestFunction.pushforwardCLM_apply_of_mem _ hxt,
      OpenPartialHomeomorph.symm_symm, det_fderiv_shear hΦ hxΩ, abs_one, one_smul,
      TestFunction.cutoffCompCLM_apply, graphCutoff_shear_inlL2 hΦ hx, one_smul]
    simp [shear_apply]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

/-- **The chain rule for the cones.** Pushing `Γ` forward along `ι x = (x, 0)`, then along the
shear `S` and then along `π (x, z) = z` gives covectors of `Φ_* Γ`: a covector `(0, η)` over
`(x, Φ x)` comes from the covector `(DΦ(x)ᵀ η, η)` over `(x, 0)`, which restricts to
`DΦ(x)ᵀ η` on `E × {0}`. -/
private theorem pushforwardCone_covectorPullback_shear_symm_subset (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (χ : 𝓓(Ω, ℝ)) (K : Set (WithLp 2 (E × E'))) :
    pushforwardCone K (sndL 2 ℝ E E')
        (covectorPullback (shear hΦ.continuousOn).symm (fstPreimage (E' := E') Ω)
          (pushforwardCone (tsupport χ) (inlL2 ℝ E E') Γ)) ⊆
      covectorPushforward (tsupport χ) Φ Γ := by
  rintro ⟨y, η⟩ hp
  obtain ⟨q, -, rfl, h | ⟨hη, h0⟩⟩ := mem_pushforwardCone.1 hp
  swap
  · -- The transpose `η ↦ (0, η)` of the projection is injective.
    exact absurd (by simpa using h0) hη
  obtain ⟨hq, ζ, hζ', hζη⟩ := mem_covectorPullback.1 h
  obtain ⟨x, hx, hxq, hζ⟩ := mem_pushforwardCone.1 hζ'
  dsimp only at hq hxq hζη
  have hqΩ : q.fst ∈ Ω := by simpa using hq
  -- The base point: `(x, 0) = (q.fst, q.snd - Φ q.fst)`.
  rw [shear_symm_apply] at hxq
  have hxq₁ : x = q.fst := by simpa using congrArg (fstL 2 ℝ E E') hxq
  subst hxq₁
  have hxq₂ : Φ q.fst = q.snd := by
    have h : (0 : E') = q.snd - Φ q.fst := by simpa using congrArg (sndL 2 ℝ E E') hxq
    exact (sub_eq_zero.1 h.symm).symm
  -- The covector: `(u, w) ↦ (u, w - DΦ(x) u)` transposes `ζ` to `(0, η)`, so `ζ = (DΦ(x)ᵀ η, η)`.
  rw [(hasFDerivAt_shear_symm hΦ hqΩ).fderiv] at hζη
  simp only [map_sub, adjoint_comp, adjoint_id, adjoint_inrL2, adjoint_fstL, adjoint_sndL,
    _root_.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply] at hζη
  have hζ₂ : ζ.snd = η := by simpa using congrArg (sndL 2 ℝ E E') hζη
  have hζ₁ : ζ.fst = ((fderiv ℝ Φ q.fst)†) η := by
    simpa [hζ₂, sub_eq_zero] using congrArg (fstL 2 ℝ E E') hζη
  simp only [adjoint_inlL2, fstL_apply, hζ₁] at hζ
  refine mem_covectorPushforward.2 ⟨q.fst, hx, hxq₂, hζ.imp id fun h ↦ ⟨fun hη0 ↦ h.1 ?_, h.2⟩⟩
  replace hη0 : η = 0 := hη0
  rw [hη0, map_zero, sub_eq_zero] at hζη
  rw [hζη, sndL_apply, hζ₂, hη0]
  simp

namespace WaveFrontSpace

/-- **Continuity of the pushforward along a smooth map in the normal topology.** Let `Φ` be smooth
on `Ω`, let `χ` be a test function on `Ω`, and let `Γ` be a cone of nonzero covectors over `Ω`,
closed in `Ω × (E \ {0})`. Then the pushforward `T ↦ Φ_* (χ T)`, `f ↦ T (χ (f ∘ Φ))`
(`Distribution.cutoffPushforwardCLM`), is a continuous linear map from `𝓓'_Γ(Ω)` to `𝓓'_{Γ'}(Ω')`
for the fixed cone `Γ' = covectorPushforward (supp χ) Φ Γ` of the nonzero covectors `(Φ x, η)`,
`x ∈ supp χ`, with `(x, DΦ(x)ᵀ η) ∈ Γ ∪ (supp χ × {0})`, which contains the wave front set of
every such pushforward by Hörmander's bound (Hörmander, Theorem 8.2.13). When `χ` is equal to one
near the support of `T`, `Φ_* (χ T)` is the pushforward `Φ_* T`. -/
def cutoffPushforwardCLM (χ : 𝓓(Ω, ℝ)) (Φ : E → E') (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) :
    WaveFrontSpace Ω Γ →L[ℂ] WaveFrontSpace Ω' (covectorPushforward (tsupport χ) Φ Γ) :=
  inclusionCLM (pushforwardCone_covectorPullback_shear_symm_subset hΦ χ _) ∘L
    cutoffPushforwardLinearCLM (graphCutoff hΦ χ) (sndL 2 ℝ E E') ∘L
    compCLMOfOpenPartialHomeomorph (shear hΦ.continuousOn).symm
      (contDiffOn_shear_symm_source hΦ) (contDiffOn_shear_symm_symm hΦ)
      (fstPreimage_subset_shear_symm_source hΦ.continuousOn)
      (mapsTo_shear_symm_fstPreimage hΦ.continuousOn)
      (isOpen_diff_pushforwardCone χ.hasCompactSupport.isCompact χ.tsupport_subset _ hΓ
        (fstPreimage Ω).isOpen)
      (fun _ hp _ ht ↦ smul_mem_pushforwardCone hcone hp ht)
      (fun _ hp ↦ ne_zero_of_mem_pushforwardCone hΓ0 hp) ∘L
    cutoffPushforwardLinearCLM (Ω' := fstPreimage Ω) χ (inlL2 ℝ E E')

@[simp]
theorem toDistribution_cutoffPushforwardCLM (χ : 𝓓(Ω, ℝ)) {Φ : E → E'} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (u : WaveFrontSpace Ω Γ) :
    (cutoffPushforwardCLM (Ω' := Ω') χ Φ hΦ hΓ hcone hΓ0 u).toDistribution =
      Distribution.cutoffPushforwardCLM χ Φ hΦ u.toDistribution := by
  rw [cutoffPushforwardCLM]
  simp only [ContinuousLinearMap.comp_apply, toDistribution_inclusionCLM,
    toDistribution_cutoffPushforwardLinearCLM]
  rw [toDistribution_compCLMOfOpenPartialHomeomorph, toDistribution_cutoffPushforwardLinearCLM]
  exact cutoffPushforwardCLM_graphCutoff_comp hΦ χ _

end WaveFrontSpace

end Pushforward

end TauCeti
