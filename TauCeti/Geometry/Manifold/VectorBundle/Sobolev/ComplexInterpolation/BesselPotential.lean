/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.OrderInterpolation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Complex interpolation of the Bessel-potential spaces of a vector bundle

Let `A` be a square chart partition of a smooth real vector bundle `V → M`
(`TauCeti.SquareChartPartition`): finitely many charts `cᵢ` with frames `tᵢ` over their sources and
cutoffs `χᵢ` with `∑ᵢ χᵢ² = 1`. A real functional `T` on the bundle tests of `V`, for instance a
distributional section of a bundle whose dual density bundle is `V`, has localizations `χᵢ Tᵢⱼ`
(`TauCeti.SquareChartPartition.localization`), tempered distributions on the model space `E`, and
the Bessel-potential space `H^{s,p}` of `A` (`TauCeti.SquareChartPartition.besselPotentialSpace`)
is the real Banach space of the tuples of localizations lying in `H^{s,p}(E, ℂ)`.

Calderón's complex method interpolates complex Banach spaces, so it applies to the
complexifications of these spaces. A *complex* functional `T₁ + i T₂` on the bundle tests, given by
two real functionals, has the localizations `χᵢ T₁ᵢⱼ + i χᵢ T₂ᵢⱼ`, and the **complex
Bessel-potential space** `H^{s,p}_ℂ` of `A`
(`TauCeti.SquareChartPartition.complexBesselPotentialSpace`) is the complex subspace of the tuples
in `∏ᵢⱼ H^{s,p}(E, ℂ)` of this form
(`TauCeti.SquareChartPartition.mem_complexBesselPotentialSpace_iff_exists_localization`). For
`1 < p < ∞` it is the complexification `H^{s,p} + i H^{s,p}` of `H^{s,p}`
(`TauCeti.SquareChartPartition.mem_complexBesselPotentialSpace_iff_exists_besselPotentialSpace`).

This file proves that these spaces form a scale for the complex method: for real orders `s₀`,
`s₁`, exponents `1 < p₀, p₁ < ∞` and `0 < θ < 1`,

`[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ = H^{s_θ,p_θ}_ℂ`, `s_θ = (1 - θ) s₀ + θ s₁`,
`1 / p_θ = (1 - θ) / p₀ + θ / p₁`,

with equivalent norms
(`TauCeti.SquareChartPartition.complexBesselPotentialCoupleComplexMethodEquiv`). Here
`(H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ)` is the compatible couple of both spaces embedded in the tuples of
tempered distributions on `E` (`TauCeti.SquareChartPartition.complexBesselPotentialCouple`), and the
isomorphism keeps the tuple of tempered distributions. In membership form: an element of
`H^{s₀,p₀}_ℂ + H^{s₁,p₁}_ℂ` lies in `[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ` exactly when its localizations
lie in `H^{s_θ,p_θ}(E, ℂ)`
(`TauCeti.SquareChartPartition.exists_complexMethodSpace_toSum_eq_iff_memSobolev`). Through the
interpolation of operators (`TauCeti.CompatibleCouple.ComplexMethodSpace.map`), bounds for an
operator at two pairs `(s, p)` pass to every intermediate pair.

## The argument

This is the Euclidean identity `[H^{s₀,p₀}(E, ℂ), H^{s₁,p₁}(E, ℂ)]_θ = H^{s_θ,p_θ}(E, ℂ)`
(`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodContinuousLinearEquiv`, Bergh–Löfström,
Theorem 6.4.5 (7)) transported along the localizations and reconstructions, as in Triebel's
construction of function spaces on manifolds (Bergh–Löfström, Theorem 6.4.2, for retracts).

* The complex functional `T₁ + i T₂` is recovered from its localizations `v` as
  `T₁ = Re ∑ᵢⱼ vᵢⱼ(sᵢⱼ)` and `T₂ = Im ∑ᵢⱼ vᵢⱼ(sᵢⱼ)`, that is, as the reconstructions of `v` and of
  `-i v` (`TauCeti.SquareChartPartition.reconstruction`), because the pairing of a localization of
  a real functional with the localization of a bundle test is real
  (`TauCeti.SquareChartPartition.reconstruction_I_smul_localization`). Localizing these two
  reconstructions again is a complex-linear projection of the tuples of tempered distributions
  (`TauCeti.SquareChartPartition.complexProjection`) whose fixed points are the localizations of
  complex functionals.
* For `1 < p < ∞` the real reconstruction maps `∏ᵢⱼ H^{s,p}(E, ℂ)` boundedly into `H^{s,p}`
  (`TauCeti.SquareChartPartition.besselPotentialReconstruction`), so this projection is a bounded
  retraction `∏ᵢⱼ H^{s,p}(E, ℂ) → H^{s,p}_ℂ`
  (`TauCeti.SquareChartPartition.complexBesselPotentialReconstruction`). It is given by one map
  of tempered distributions for all `(s, p)`, so it is compatible with every couple.
* Taking the `k`-th component is a morphism from the couple of `A` to the Euclidean couple, and
  reconstructing from the `k`-th slot alone a morphism back. An element `u` of
  `[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ` goes to the tuple of the Euclidean interpolations of its
  components, an element of `H^{s_θ,p_θ}_ℂ`; conversely the reconstructions from the single slots
  of a tuple of `H^{s_θ,p_θ}_ℂ` add up to an element of the interpolation space. Both maps keep the
  tuple of tempered distributions, so they are inverse to each other.

## Main declarations

* `TauCeti.SquareChartPartition.complexProjection`: the projection of the tuples of tempered
  distributions onto the tuples of localizations of complex functionals on bundle tests.
* `TauCeti.SquareChartPartition.complexBesselPotentialSpace`: the complex Bessel-potential space
  `H^{s,p}_ℂ` of `A`, a closed complex subspace of `∏ᵢⱼ H^{s,p}(E, ℂ)`.
* `TauCeti.SquareChartPartition.complexBesselPotentialReconstruction`: the bounded retraction
  `∏ᵢⱼ H^{s,p}(E, ℂ) → H^{s,p}_ℂ`, for `1 < p < ∞`.
* `TauCeti.SquareChartPartition.complexBesselPotentialCouple`: the couple
  `(H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ)`.
* `TauCeti.SquareChartPartition.complexBesselPotentialCoupleComplexMethodEquiv`: the isomorphism
  `[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ ≃L[ℂ] H^{s_θ,p_θ}_ℂ`.
* `TauCeti.SquareChartPartition.exists_complexMethodSpace_toSum_eq_iff_memSobolev`: membership in
  `[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ` is `H^{s_θ,p_θ}` regularity of the localizations.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 6.4.2 (interpolation of retracts) and Theorem 6.4.5 (7).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts, and their interpolation).
-/

public section

noncomputable section

open Bundle Set Complex TemperedDistribution TauCeti.CompatibleCouple
open scoped Manifold ContDiff Distributions SchwartzMap CompactConvergenceCLM ENNReal
  BesselPotentialSpace

namespace TauCeti

namespace SquareChartPartition

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Tempered distributions of tuples of Bessel-potential functions -/

section ToDistrPi

variable [MeasurableSpace E] [BorelSpace E] {J : Type*} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (s p) in
/-- The tempered distributions of the components of a tuple of elements of `H^{s,p}(E, ℂ)`. -/
private def toDistrPi : (J → H^{s, p}(E, ℂ)) →L[ℂ] (J → 𝓢'(E, ℂ)) :=
  ContinuousLinearMap.pi fun k ↦
    BesselPotentialSpace.toDistrCLM E ℂ s p ∘L ContinuousLinearMap.proj k

private theorem toDistrPi_apply (u : J → H^{s, p}(E, ℂ)) :
    toDistrPi s p u = fun k ↦ (u k).toDistr :=
  funext fun _ ↦ BesselPotentialSpace.toDistrCLM_apply _

private theorem toDistrPi_injective : Function.Injective (toDistrPi (E := E) (J := J) s p) :=
  fun u u' h ↦ funext fun k ↦ BesselPotentialSpace.ext <| by
    simpa [toDistrPi_apply] using congrFun h k

private theorem toDistrPi_single [DecidableEq J] (k : J) (x : H^{s, p}(E, ℂ)) :
    toDistrPi s p (Pi.single k x) = Pi.single k x.toDistr := by
  rw [toDistrPi_apply]
  ext1 l
  rcases eq_or_ne l k with rfl | hl
  · simp
  · simp [hl]

end ToDistrPi

variable {ι : Type*} [Fintype ι]
  {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (A : SquareChartPartition ι I F V)

/-! ### Localizations of complex functionals -/

section Projection

/-- The localizations of the complex functional reconstructed from a tuple `v` of tempered
distributions: the localizations of the real reconstructions of `v` and of `-i v`, combined as
`χᵢ T₁ᵢⱼ + i χᵢ T₂ᵢⱼ`. Before it is shown complex-linear, this is a real-linear map. -/
private def complexProjectionAux :
    (ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)) →ₗ[ℝ] (ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ))
    where
  toFun v k := A.localization k.1 k.2 (A.reconstruction v) +
    Complex.I • A.localization k.1 k.2 (A.reconstruction (-Complex.I • v))
  map_add' v w := by
    ext1 k
    simp only [smul_add, map_add, Pi.add_apply]
    abel
  map_smul' a v := by
    ext1 k
    simp only [smul_comm (-Complex.I) a v, map_smul, Pi.smul_apply, RingHom.id_apply, smul_add,
      smul_comm Complex.I a]

private theorem complexProjectionAux_apply (v : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ))
    (k : ι × Fin (Module.finrank ℝ F)) :
    A.complexProjectionAux v k = A.localization k.1 k.2 (A.reconstruction v) +
      Complex.I • A.localization k.1 k.2 (A.reconstruction (-Complex.I • v)) :=
  (rfl)

private theorem complexProjectionAux_I_smul (v : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)) :
    A.complexProjectionAux (Complex.I • v) = Complex.I • A.complexProjectionAux v := by
  ext1 k
  have h : -Complex.I • v = -(Complex.I • v) := neg_smul Complex.I v
  simp only [complexProjectionAux_apply, Pi.smul_apply, smul_smul, h, map_neg, smul_add]
  simp
  abel

/-- The **projection onto the localizations of complex functionals**: a tuple `v` of tempered
distributions, one for each chart and each basis vector of the model fibre, goes to the tuple of
localizations `χᵢ T₁ᵢⱼ + i χᵢ T₂ᵢⱼ` of the complex functional `T₁ + i T₂` on bundle tests, where
`T₁` and `T₂` are the reconstructions of `v` and of `-i v`
(`TauCeti.SquareChartPartition.complexProjection_apply`). It fixes exactly the tuples of
localizations of complex functionals
(`TauCeti.SquareChartPartition.complexProjection_eq_self_iff`). -/
def complexProjection :
    (ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)) →ₗ[ℂ] (ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)) :=
  A.complexProjectionAux.complexOfMapISmul A.complexProjectionAux_I_smul

theorem complexProjection_apply (v : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ))
    (k : ι × Fin (Module.finrank ℝ F)) :
    A.complexProjection v k = A.localization k.1 k.2 (A.reconstruction v) +
      Complex.I • A.localization k.1 k.2 (A.reconstruction (-Complex.I • v)) := by
  rw [complexProjection, LinearMap.coe_complexOfMapISmul, complexProjectionAux_apply]

/-- The projection fixes the localizations `χᵢ T₁ᵢⱼ + i χᵢ T₂ᵢⱼ` of a complex functional
`T₁ + i T₂`: the reconstructions of this tuple and of `-i` times it are `T₁` and `T₂`. -/
@[simp]
theorem complexProjection_localization (T₁ T₂ : BundleTest I F V →L_c[ℝ] ℝ) :
    A.complexProjection (fun k : ι × Fin (Module.finrank ℝ F) ↦
        A.localization k.1 k.2 T₁ + Complex.I • A.localization k.1 k.2 T₂) =
      fun k ↦ A.localization k.1 k.2 T₁ + Complex.I • A.localization k.1 k.2 T₂ := by
  set L₁ : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ) := fun k ↦ A.localization k.1 k.2 T₁
  set L₂ : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ) := fun k ↦ A.localization k.1 k.2 T₂
  have hL : (fun k : ι × Fin (Module.finrank ℝ F) ↦
      A.localization k.1 k.2 T₁ + Complex.I • A.localization k.1 k.2 T₂) = L₁ + Complex.I • L₂ :=
    rfl
  have r₁ : A.reconstruction L₁ = T₁ := A.reconstruction_localization T₁
  have r₂ : A.reconstruction L₂ = T₂ := A.reconstruction_localization T₂
  have z₁ : A.reconstruction (Complex.I • L₁) = 0 := A.reconstruction_I_smul_localization T₁
  have z₂ : A.reconstruction (Complex.I • L₂) = 0 := A.reconstruction_I_smul_localization T₂
  have h₁ : A.reconstruction (L₁ + Complex.I • L₂) = T₁ := by
    rw [map_add, r₁, z₂, add_zero]
  have h₂ : A.reconstruction (-Complex.I • (L₁ + Complex.I • L₂)) = T₂ := by
    rw [smul_add, neg_I_smul_I_smul L₂, neg_smul Complex.I L₁, map_add, map_neg, z₁, neg_zero,
      zero_add, r₂]
  rw [hL]
  ext1 k
  rw [complexProjection_apply, h₁, h₂]
  rfl

/-- The projection is idempotent. -/
@[simp]
theorem complexProjection_complexProjection (v : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)) :
    A.complexProjection (A.complexProjection v) = A.complexProjection v := by
  have h : A.complexProjection v = fun k ↦ A.localization k.1 k.2 (A.reconstruction v) +
      Complex.I • A.localization k.1 k.2 (A.reconstruction (-Complex.I • v)) :=
    funext (A.complexProjection_apply v)
  rw [h, complexProjection_localization]

/-- The projection fixes exactly the tuples of localizations `χᵢ T₁ᵢⱼ + i χᵢ T₂ᵢⱼ` of complex
functionals `T₁ + i T₂` on bundle tests. -/
theorem complexProjection_eq_self_iff {v : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)} :
    A.complexProjection v = v ↔ ∃ T₁ T₂ : BundleTest I F V →L_c[ℝ] ℝ,
      v = fun k ↦ A.localization k.1 k.2 T₁ + Complex.I • A.localization k.1 k.2 T₂ := by
  refine ⟨fun h ↦ ⟨_, _, h.symm.trans (funext (A.complexProjection_apply v))⟩, ?_⟩
  rintro ⟨T₁, T₂, rfl⟩
  exact A.complexProjection_localization T₁ T₂

end Projection

variable [MeasurableSpace E] [BorelSpace E]

/-! ### The complex Bessel-potential spaces -/

section ComplexBesselPotentialSpace

variable (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The **complex Bessel-potential space `H^{s,p}_ℂ`** of the square chart partition `A`: the
complex subspace of the tuples `(uᵢⱼ)` in the product of copies of `H^{s,p}(E, ℂ)` fixed by the
projection `TauCeti.SquareChartPartition.complexProjection`, that is, the tuples of localizations
`χᵢ T₁ᵢⱼ + i χᵢ T₂ᵢⱼ` of complex functionals `T₁ + i T₂` on bundle tests
(`TauCeti.SquareChartPartition.mem_complexBesselPotentialSpace_iff_exists_localization`). For
`1 < p < ∞` it is the complexification `H^{s,p} + i H^{s,p}` of the Bessel-potential space of `A`
(`TauCeti.SquareChartPartition.mem_complexBesselPotentialSpace_iff_exists_besselPotentialSpace`).
It is closed (`TauCeti.SquareChartPartition.isClosed_complexBesselPotentialSpace`), hence complete,
with the norm `maxᵢⱼ ‖uᵢⱼ‖_{H^{s,p}}` of the product. -/
def complexBesselPotentialSpace : Submodule ℂ (ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) :=
  LinearMap.eqLocus
    (A.complexProjection ∘ₗ (toDistrPi (J := ι × Fin (Module.finrank ℝ F)) s p).toLinearMap)
    (toDistrPi (J := ι × Fin (Module.finrank ℝ F)) s p).toLinearMap

variable {s p}

theorem mem_complexBesselPotentialSpace {u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)} :
    u ∈ A.complexBesselPotentialSpace s p ↔
      A.complexProjection (fun l ↦ (u l).toDistr) = fun l ↦ (u l).toDistr := by
  rw [complexBesselPotentialSpace, LinearMap.mem_eqLocus, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, toDistrPi_apply]

/-- The complex Bessel-potential space consists of the tuples of localizations
`χᵢ T₁ᵢⱼ + i χᵢ T₂ᵢⱼ` of complex functionals `T₁ + i T₂` on bundle tests. -/
theorem mem_complexBesselPotentialSpace_iff_exists_localization
    {u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)} :
    u ∈ A.complexBesselPotentialSpace s p ↔ ∃ T₁ T₂ : BundleTest I F V →L_c[ℝ] ℝ,
      ∀ k, (u k).toDistr = A.localization k.1 k.2 T₁ + Complex.I • A.localization k.1 k.2 T₂ := by
  rw [mem_complexBesselPotentialSpace, complexProjection_eq_self_iff]
  simp only [funext_iff]

variable (s p)

/-- The complex Bessel-potential spaces of `A` are closed in the product of copies of
`H^{s,p}(E, ℂ)`. -/
theorem isClosed_complexBesselPotentialSpace :
    IsClosed (A.complexBesselPotentialSpace s p :
      Set (ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ))) := by
  have hv (c : ℂ) (k : ι × Fin (Module.finrank ℝ F)) (ψ : 𝓢(E, ℂ)) :
      Continuous fun u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ) ↦
        (c • fun l ↦ (u l).toDistr) k ψ :=
    (ContinuousEvalConst.continuous_eval_const (F := 𝓢'(E, ℂ)) ψ).comp
      ((BesselPotentialSpace.continuous_toDistr.comp
        (continuous_apply (A := fun _ : ι × Fin (Module.finrank ℝ F) ↦ H^{s, p}(E, ℂ))
          k)).const_smul c)
  have h : (A.complexBesselPotentialSpace s p :
      Set (ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ))) =
      ⋂ k, ⋂ ψ : 𝓢(E, ℂ), {u | A.complexProjection (fun l ↦ (u l).toDistr) k ψ =
        (u k).toDistr ψ} := by
    ext u
    simp only [SetLike.mem_coe, mem_complexBesselPotentialSpace, mem_iInter, Set.mem_ofPred_eq,
      funext_iff]
    exact forall_congr' fun k ↦ DFunLike.ext_iff
  rw [h]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun ψ ↦ isClosed_eq ?_ ?_
  · have h₁ := A.continuous_localization_reconstruction_apply
      (fun u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ) ↦ (1 : ℂ) • fun l ↦ (u l).toDistr)
      (hv 1) k ψ
    have h₂ := A.continuous_localization_reconstruction_apply
      (fun u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ) ↦ -Complex.I • fun l ↦ (u l).toDistr)
      (hv (-Complex.I)) k ψ
    have e : (fun u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ) ↦
        A.complexProjection (fun l ↦ (u l).toDistr) k ψ) = fun u ↦
          A.localization k.1 k.2 (A.reconstruction ((1 : ℂ) • fun l ↦ (u l).toDistr)) ψ +
            Complex.I * A.localization k.1 k.2
              (A.reconstruction (-Complex.I • fun l ↦ (u l).toDistr)) ψ := by
      funext u
      rw [complexProjection_apply, one_smul]
      rfl
    rw [e]
    exact h₁.add (continuous_const.mul h₂)
  · simpa using hv 1 k ψ

instance : CompleteSpace (A.complexBesselPotentialSpace s p) :=
  (A.isClosed_complexBesselPotentialSpace s p).completeSpace_coe

end ComplexBesselPotentialSpace

/-! ### The reconstruction as a bounded retraction -/

section Reconstruction

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

/-- The real reconstruction `∏ᵢⱼ H^{s,p}(E, ℂ) → H^{s,p}`, followed by the inclusion of `H^{s,p}`
in the product. -/
private abbrev realReconstruction :
    (ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) →L[ℝ]
      (ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) :=
  (A.besselPotentialSpace s p).subtypeL ∘L A.besselPotentialReconstruction s hp hp_top

private theorem toDistrPi_realReconstruction
    (w : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) :
    toDistrPi s p (A.realReconstruction s hp hp_top w) =
      fun k ↦ A.localization k.1 k.2 (A.reconstruction (toDistrPi s p w)) := by
  rw [toDistrPi_apply, toDistrPi_apply]
  ext1 k
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [← localization_besselPotentialToDistribution,
    besselPotentialToDistribution_besselPotentialReconstruction]

/-- The tuple `w + i w'` built from the real reconstructions `w` and `w'` of `u` and of `-i u`. -/
private def complexReconstructionAux (u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) :
    ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ) :=
  A.realReconstruction s hp hp_top u + Complex.I • A.realReconstruction s hp hp_top (-Complex.I • u)

private theorem toDistrPi_complexReconstructionAux
    (u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) :
    toDistrPi s p (A.complexReconstructionAux s hp hp_top u) =
      A.complexProjection (toDistrPi s p u) := by
  ext1 k
  rw [complexReconstructionAux, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    toDistrPi_realReconstruction, toDistrPi_realReconstruction, map_smul, complexProjection_apply]

/-- The **complex reconstruction**, for `1 < p < ∞`: the bounded operator
`∏ᵢⱼ H^{s,p}(E, ℂ) → H^{s,p}_ℂ` sending a tuple `u` to the localizations of the complex functional
reconstructed from it, `T₁ + i T₂` with `T₁` and `T₂` the reconstructions of `u` and of `-i u`
(`TauCeti.SquareChartPartition.toDistr_complexBesselPotentialReconstruction_apply`). It fixes the
elements of `H^{s,p}_ℂ` (`TauCeti.SquareChartPartition.complexBesselPotentialReconstruction_coe`),
so it is a bounded projection of the product onto `H^{s,p}_ℂ`. -/
def complexBesselPotentialReconstruction :
    (ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) →L[ℂ] A.complexBesselPotentialSpace s p where
  toFun u := ⟨A.complexReconstructionAux s hp hp_top u, by
    rw [complexBesselPotentialSpace, LinearMap.mem_eqLocus, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, toDistrPi_complexReconstructionAux,
      complexProjection_complexProjection]⟩
  map_add' u u' := Subtype.ext <| toDistrPi_injective <| by
    simp only [Submodule.coe_add, map_add, toDistrPi_complexReconstructionAux]
  map_smul' c u := Subtype.ext <| toDistrPi_injective <| by
    simp only [Submodule.coe_smul, map_smul, toDistrPi_complexReconstructionAux, RingHom.id_apply]
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact (A.realReconstruction s hp hp_top).continuous.add
      (((A.realReconstruction s hp hp_top).continuous.comp
        (continuous_const_smul (-Complex.I))).const_smul Complex.I)

/-- The complex reconstruction of `u` is the tuple of localizations of the complex functional
reconstructed from `u`. -/
@[simp]
theorem toDistr_complexBesselPotentialReconstruction_apply
    (u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)) (k : ι × Fin (Module.finrank ℝ F)) :
    ((A.complexBesselPotentialReconstruction s hp hp_top u).val k).toDistr =
      A.complexProjection (fun l ↦ (u l).toDistr) k := by
  have h := congrFun (A.toDistrPi_complexReconstructionAux s hp hp_top u) k
  rwa [toDistrPi_apply, toDistrPi_apply] at h

/-- The complex reconstruction fixes the elements of the complex Bessel-potential space. -/
@[simp]
theorem complexBesselPotentialReconstruction_coe (u : A.complexBesselPotentialSpace s p) :
    A.complexBesselPotentialReconstruction s hp hp_top u = u :=
  Subtype.ext <| funext fun k ↦ BesselPotentialSpace.ext <| by
    rw [toDistr_complexBesselPotentialReconstruction_apply,
      (A.mem_complexBesselPotentialSpace).1 u.property]

include hp hp_top in
/-- **`H^{s,p}_ℂ` is the complexification of `H^{s,p}`.** For `1 < p < ∞`, a tuple lies in the
complex Bessel-potential space of `A` exactly when it is `a + i b` for elements `a`, `b` of the
Bessel-potential space of `A`. -/
theorem mem_complexBesselPotentialSpace_iff_exists_besselPotentialSpace
    {u : ι × Fin (Module.finrank ℝ F) → H^{s, p}(E, ℂ)} :
    u ∈ A.complexBesselPotentialSpace s p ↔
      ∃ a ∈ A.besselPotentialSpace s p, ∃ b ∈ A.besselPotentialSpace s p,
        u = a + Complex.I • b := by
  refine ⟨fun hu ↦ ⟨_, (A.besselPotentialReconstruction s hp hp_top u).property, _,
    (A.besselPotentialReconstruction s hp hp_top (-Complex.I • u)).property, ?_⟩, ?_⟩
  · exact (congrArg Subtype.val
      (A.complexBesselPotentialReconstruction_coe s hp hp_top ⟨u, hu⟩)).symm
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine (A.mem_complexBesselPotentialSpace_iff_exists_localization).2
      ⟨A.besselPotentialToDistribution s p ⟨a, ha⟩, A.besselPotentialToDistribution s p ⟨b, hb⟩,
        fun k ↦ ?_⟩
    rw [localization_besselPotentialToDistribution, localization_besselPotentialToDistribution]
    rfl

end Reconstruction

/-! ### The couple `(H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ)` -/

section Couple

variable (s₀ s₁ : ℝ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The embedding of the complex Bessel-potential space `H^{s,p}_ℂ` of `A` in the tuples of
tempered distributions on the model space. -/
private def complexBesselPotentialEmbed (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    A.complexBesselPotentialSpace s p →L[ℂ] (ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)) :=
  toDistrPi s p ∘L (A.complexBesselPotentialSpace s p).subtypeL

private theorem complexBesselPotentialEmbed_apply (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : A.complexBesselPotentialSpace s p) :
    A.complexBesselPotentialEmbed s p u = toDistrPi s p u.val :=
  (rfl)

/-- The **compatible couple `(H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ)`** of the complex Bessel-potential spaces of
the square chart partition `A`, both embedded in the tuples of tempered distributions on the model
space: an element is sent to the tempered distributions of its components
(`TauCeti.SquareChartPartition.complexBesselPotentialCouple_embed₀_apply`). -/
def complexBesselPotentialCouple :
    CompatibleCouple ℂ (A.complexBesselPotentialSpace s₀ p₀) (A.complexBesselPotentialSpace s₁ p₁)
      (ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)) where
  embed₀ := A.complexBesselPotentialEmbed s₀ p₀
  embed₁ := A.complexBesselPotentialEmbed s₁ p₁
  embed₀_injective _ _ h := Subtype.ext (toDistrPi_injective h)
  embed₁_injective _ _ h := Subtype.ext (toDistrPi_injective h)

variable {s₀ s₁ p₀ p₁}

@[simp]
theorem complexBesselPotentialCouple_embed₀_apply (u : A.complexBesselPotentialSpace s₀ p₀)
    (k : ι × Fin (Module.finrank ℝ F)) :
    (A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).embed₀ u k = (u.val k).toDistr :=
  congrFun (toDistrPi_apply u.val) k

@[simp]
theorem complexBesselPotentialCouple_embed₁_apply (u : A.complexBesselPotentialSpace s₁ p₁)
    (k : ι × Fin (Module.finrank ℝ F)) :
    (A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).embed₁ u k = (u.val k).toDistr :=
  congrFun (toDistrPi_apply u.val) k

/-- The elements of the sum space `H^{s₀,p₀}_ℂ + H^{s₁,p₁}_ℂ` of `A` are tuples of localizations of
complex functionals: they are fixed by the projection onto these tuples. -/
@[simp]
theorem complexProjection_sumSpaceEmbed_complexBesselPotentialCouple
    (u : (A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).SumSpace) :
    A.complexProjection ((A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).sumSpaceEmbed u) =
      (A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).sumSpaceEmbed u := by
  obtain ⟨x₀, x₁, rfl⟩ :=
    (A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).exists_fstToSum_add_sndToSum_eq u
  have h₀ : (A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).embed₀ x₀ = fun l ↦ (x₀.val l).toDistr :=
    funext (A.complexBesselPotentialCouple_embed₀_apply x₀)
  have h₁ : (A.complexBesselPotentialCouple s₀ s₁ p₀ p₁).embed₁ x₁ = fun l ↦ (x₁.val l).toDistr :=
    funext (A.complexBesselPotentialCouple_embed₁_apply x₁)
  simp only [map_add, CompatibleCouple.sumSpaceEmbed_fstToSum,
    CompatibleCouple.sumSpaceEmbed_sndToSum, h₀, h₁]
  rw [(A.mem_complexBesselPotentialSpace).1 x₀.property,
    (A.mem_complexBesselPotentialSpace).1 x₁.property]

end Couple

/-! ### Components and reconstructions from single slots as morphisms of couples -/

section Morphisms

variable {s₀ s₁ : ℝ} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

local notation "𝓒" => A.complexBesselPotentialCouple s₀ s₁ p₀ p₁
local notation "𝓗" => CompatibleCouple.besselPotentialSpace E ℂ s₀ p₀ s₁ p₁

/-- The `k`-th component of an element of `H^{s,p}_ℂ`. -/
private def component (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ι × Fin (Module.finrank ℝ F)) :
    A.complexBesselPotentialSpace s p →L[ℂ] H^{s, p}(E, ℂ) :=
  ContinuousLinearMap.proj k ∘L (A.complexBesselPotentialSpace s p).subtypeL

private theorem component_apply (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ι × Fin (Module.finrank ℝ F)) (u : A.complexBesselPotentialSpace s p) :
    A.component s p k u = u.val k :=
  (rfl)

private theorem component_compatible (k : ι × Fin (Module.finrank ℝ F)) (x : (𝓒).inter) :
    (𝓗).fstToSum (A.component s₀ p₀ k ((𝓒).interFst x)) =
      (𝓗).sndToSum (A.component s₁ p₁ k ((𝓒).interSnd x)) :=
  (𝓗).sumSpace_ext <| by simpa [component_apply] using congrFun ((𝓒).embed₀_interFst x) k

/-- Taking the `k`-th component of an element of the sum space of `A` keeps its tempered
distribution. -/
private theorem sumSpaceEmbed_sumLift_component (k : ι × Fin (Module.finrank ℝ F))
    (u : (𝓒).SumSpace) :
    (𝓗).sumSpaceEmbed ((𝓒).sumLift ((𝓗).fstToSum ∘L A.component s₀ p₀ k)
      ((𝓗).sndToSum ∘L A.component s₁ p₁ k) (A.component_compatible k) u) =
        (𝓒).sumSpaceEmbed u k := by
  obtain ⟨x₀, x₁, rfl⟩ := (𝓒).exists_fstToSum_add_sndToSum_eq u
  rw [map_add, (𝓒).sumLift_fstToSum ((𝓗).fstToSum ∘L A.component s₀ p₀ k)
    ((𝓗).sndToSum ∘L A.component s₁ p₁ k) (A.component_compatible k),
    (𝓒).sumLift_sndToSum ((𝓗).fstToSum ∘L A.component s₀ p₀ k)
    ((𝓗).sndToSum ∘L A.component s₁ p₁ k) (A.component_compatible k)]
  simp [component_apply]

/-- The element of `H^{s,p}_ℂ` reconstructed from a single entry `x ∈ H^{s,p}(E, ℂ)` in the slot
`k`. -/
private def single [DecidableEq ι] (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (k : ι × Fin (Module.finrank ℝ F)) :
    H^{s, p}(E, ℂ) →L[ℂ] A.complexBesselPotentialSpace s p :=
  A.complexBesselPotentialReconstruction s hp hp_top ∘L
    ContinuousLinearMap.single ℂ (fun _ ↦ H^{s, p}(E, ℂ)) k

private theorem toDistrPi_single_apply [DecidableEq ι] (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (k : ι × Fin (Module.finrank ℝ F))
    (x : H^{s, p}(E, ℂ)) :
    toDistrPi s p (A.single s hp hp_top k x).val = A.complexProjection (Pi.single k x.toDistr) := by
  rw [← toDistrPi_single, toDistrPi_apply, toDistrPi_apply]
  ext1 l
  exact A.toDistr_complexBesselPotentialReconstruction_apply s hp hp_top _ l

variable (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ (∞ : ℝ≥0∞)) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ (∞ : ℝ≥0∞))

private theorem single_compatible [DecidableEq ι] (k : ι × Fin (Module.finrank ℝ F))
    (y : (𝓗).inter) :
    (𝓒).fstToSum (A.single s₀ hp₀ hp₀_top k ((𝓗).interFst y)) =
      (𝓒).sndToSum (A.single s₁ hp₁ hp₁_top k ((𝓗).interSnd y)) := by
  refine (𝓒).sumSpace_ext ?_
  have hy : ((𝓗).interFst y).toDistr = ((𝓗).interSnd y).toDistr := by
    simpa using (𝓗).embed₀_interFst y
  rw [CompatibleCouple.sumSpaceEmbed_fstToSum, CompatibleCouple.sumSpaceEmbed_sndToSum]
  change A.complexBesselPotentialEmbed s₀ p₀ _ = A.complexBesselPotentialEmbed s₁ p₁ _
  rw [complexBesselPotentialEmbed_apply, complexBesselPotentialEmbed_apply,
    toDistrPi_single_apply, toDistrPi_single_apply, hy]

/-- Reconstructing from the slot `k` an element of the Euclidean sum space gives, in the tuples of
tempered distributions, the projection of its distribution placed in the slot `k`. -/
private theorem sumSpaceEmbed_sumLift_single [DecidableEq ι] (k : ι × Fin (Module.finrank ℝ F))
    (z : (𝓗).SumSpace) :
    (𝓒).sumSpaceEmbed ((𝓗).sumLift ((𝓒).fstToSum ∘L A.single s₀ hp₀ hp₀_top k)
      ((𝓒).sndToSum ∘L A.single s₁ hp₁ hp₁_top k)
      (A.single_compatible hp₀ hp₀_top hp₁ hp₁_top k) z) =
        A.complexProjection (Pi.single k ((𝓗).sumSpaceEmbed z)) := by
  obtain ⟨a, b, rfl⟩ := (𝓗).exists_fstToSum_add_sndToSum_eq z
  rw [map_add, (𝓗).sumLift_fstToSum ((𝓒).fstToSum ∘L A.single s₀ hp₀ hp₀_top k)
    ((𝓒).sndToSum ∘L A.single s₁ hp₁ hp₁_top k) (A.single_compatible hp₀ hp₀_top hp₁ hp₁_top k),
    (𝓗).sumLift_sndToSum ((𝓒).fstToSum ∘L A.single s₀ hp₀ hp₀_top k)
    ((𝓒).sndToSum ∘L A.single s₁ hp₁ hp₁_top k) (A.single_compatible hp₀ hp₀_top hp₁ hp₁_top k)]
  simp only [map_add, ContinuousLinearMap.comp_apply, CompatibleCouple.sumSpaceEmbed_fstToSum,
    CompatibleCouple.sumSpaceEmbed_sndToSum, CompatibleCouple.besselPotentialSpace_embed₀_apply,
    CompatibleCouple.besselPotentialSpace_embed₁_apply, Pi.single_add]
  change A.complexBesselPotentialEmbed s₀ p₀ _ + A.complexBesselPotentialEmbed s₁ p₁ _ = _
  rw [complexBesselPotentialEmbed_apply, complexBesselPotentialEmbed_apply,
    toDistrPi_single_apply, toDistrPi_single_apply]

end Morphisms

/-! ### Complex interpolation -/

section Interpolation

variable {s₀ s₁ θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ (∞ : ℝ≥0∞)) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ (∞ : ℝ≥0∞))
  (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

local notation "𝓒" => A.complexBesselPotentialCouple s₀ s₁ p₀ p₁
local notation "𝓗" => CompatibleCouple.besselPotentialSpace E ℂ s₀ p₀ s₁ p₁
local notation "𝓔" => besselPotentialSpaceComplexMethodContinuousLinearEquiv E ℂ s₀ s₁ p₀ p₁ hp₀
  hp₀_top hp₁ hp₁_top hθ hp

/-- The tuple of the Euclidean interpolations of the components of an element of
`[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ`, in `∏ᵢⱼ H^{s_θ,p_θ}(E, ℂ)`. -/
private def toTuple :
    (𝓒).ComplexMethodSpace θ →L[ℂ]
      (ι × Fin (Module.finrank ℝ F) → H^{(1 - θ) * s₀ + θ * s₁, p}(E, ℂ)) :=
  ContinuousLinearMap.pi fun k ↦ ((𝓔 : (𝓗).ComplexMethodSpace θ →L[ℂ] _)) ∘L
    ComplexMethodSpace.map θ (A.component s₀ p₀ k) (A.component s₁ p₁ k) (A.component_compatible k)

private theorem toDistrPi_toTuple (u : (𝓒).ComplexMethodSpace θ) :
    toDistrPi _ p (A.toTuple hp₀ hp₀_top hp₁ hp₁_top hθ hp u) =
      (𝓒).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  rw [toDistrPi_apply]
  ext1 k
  rw [toTuple, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,
    toDistr_besselPotentialSpaceComplexMethodContinuousLinearEquiv_apply,
    ComplexMethodSpace.toSum_map, sumSpaceEmbed_sumLift_component]

private theorem toTuple_mem (u : (𝓒).ComplexMethodSpace θ) :
    A.toTuple hp₀ hp₀_top hp₁ hp₁_top hθ hp u ∈
      A.complexBesselPotentialSpace ((1 - θ) * s₀ + θ * s₁) p := by
  rw [mem_complexBesselPotentialSpace, ← toDistrPi_apply, toDistrPi_toTuple,
    complexProjection_sumSpaceEmbed_complexBesselPotentialCouple]

/-- The sum over the slots `k` of the reconstructions from the slot `k` of the Euclidean
interpolations of the components of a tuple in `∏ᵢⱼ H^{s_θ,p_θ}(E, ℂ)`, in
`[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ`. -/
private def ofTuple [DecidableEq ι] :
    (ι × Fin (Module.finrank ℝ F) → H^{(1 - θ) * s₀ + θ * s₁, p}(E, ℂ)) →L[ℂ]
      (𝓒).ComplexMethodSpace θ :=
  ∑ k, ComplexMethodSpace.map θ (A.single s₀ hp₀ hp₀_top k) (A.single s₁ hp₁ hp₁_top k)
      (A.single_compatible hp₀ hp₀_top hp₁ hp₁_top k) ∘L
    (((𝓔).symm : H^{(1 - θ) * s₀ + θ * s₁, p}(E, ℂ) →L[ℂ] (𝓗).ComplexMethodSpace θ)) ∘L
      ContinuousLinearMap.proj k

private theorem sumSpaceEmbed_toSum_ofTuple [DecidableEq ι]
    (w : ι × Fin (Module.finrank ℝ F) → H^{(1 - θ) * s₀ + θ * s₁, p}(E, ℂ)) :
    (𝓒).sumSpaceEmbed (ComplexMethodSpace.toSum (A.ofTuple hp₀ hp₀_top hp₁ hp₁_top hθ hp w)) =
      A.complexProjection (toDistrPi _ p w) := by
  simp only [ofTuple, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    ContinuousLinearEquiv.coe_coe,
    ComplexMethodSpace.toSum_map, sumSpaceEmbed_sumLift_single,
    sumSpaceEmbed_toSum_besselPotentialSpaceComplexMethodContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.proj_apply]
  rw [← map_sum, toDistrPi_apply, ← Finset.univ_sum_single fun k ↦ (w k).toDistr]

/-- **Complex interpolation of the Bessel-potential spaces of a vector bundle.** Let
`1 < p₀, p₁ < ∞`, `0 < θ < 1`, `s_θ = (1 - θ) s₀ + θ s₁` and
`1 / p_θ = (1 - θ) / p₀ + θ / p₁`. The complex interpolation space of the couple
`(H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ)` of complex Bessel-potential spaces of the square chart partition `A`
is isomorphic to `H^{s_θ,p_θ}_ℂ`, by an isomorphism keeping the tuple of tempered distributions
(`TauCeti.SquareChartPartition.toDistr_complexBesselPotentialCoupleComplexMethodEquiv_apply`). -/
def complexBesselPotentialCoupleComplexMethodEquiv :
    (𝓒).ComplexMethodSpace θ ≃L[ℂ] A.complexBesselPotentialSpace ((1 - θ) * s₀ + θ * s₁) p :=
  haveI := Classical.decEq ι
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((A.toTuple hp₀ hp₀_top hp₁ hp₁_top hθ hp).codRestrict _
      (A.toTuple_mem hp₀ hp₀_top hp₁ hp₁_top hθ hp))
    (A.ofTuple hp₀ hp₀_top hp₁ hp₁_top hθ hp ∘L
      (A.complexBesselPotentialSpace ((1 - θ) * s₀ + θ * s₁) p).subtypeL)
    (ContinuousLinearMap.ext fun v ↦ Subtype.ext <| toDistrPi_injective <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_codRestrict_apply,
        toDistrPi_toTuple, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        sumSpaceEmbed_toSum_ofTuple, ContinuousLinearMap.id_apply, toDistrPi_apply]
      exact (A.mem_complexBesselPotentialSpace).1 v.property)
    (ContinuousLinearMap.ext fun u ↦ ComplexMethodSpace.ext <| (𝓒).sumSpace_ext <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, ContinuousLinearMap.coe_codRestrict_apply,
        sumSpaceEmbed_toSum_ofTuple, toDistrPi_toTuple,
        complexProjection_sumSpaceEmbed_complexBesselPotentialCouple,
        ContinuousLinearMap.id_apply])

/-- The isomorphism `[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ ≃L[ℂ] H^{s_θ,p_θ}_ℂ` keeps the tuple of tempered
distributions. -/
@[simp]
theorem toDistr_complexBesselPotentialCoupleComplexMethodEquiv_apply
    (u : (𝓒).ComplexMethodSpace θ) (k : ι × Fin (Module.finrank ℝ F)) :
    ((A.complexBesselPotentialCoupleComplexMethodEquiv hp₀ hp₀_top hp₁ hp₁_top hθ hp u).val
      k).toDistr = (𝓒).sumSpaceEmbed (ComplexMethodSpace.toSum u) k := by
  rw [← A.toDistrPi_toTuple hp₀ hp₀_top hp₁ hp₁_top hθ hp u, toDistrPi_apply]
  rfl

/-- The inverse of the isomorphism `[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ ≃L[ℂ] H^{s_θ,p_θ}_ℂ` sends `v` to
the element of the interpolation space with the tempered distributions of the components of `v`.
-/
@[simp]
theorem sumSpaceEmbed_toSum_complexBesselPotentialCoupleComplexMethodEquiv_symm_apply
    (v : A.complexBesselPotentialSpace ((1 - θ) * s₀ + θ * s₁) p) :
    (𝓒).sumSpaceEmbed (ComplexMethodSpace.toSum
      ((A.complexBesselPotentialCoupleComplexMethodEquiv hp₀ hp₀_top hp₁ hp₁_top hθ hp).symm v)) =
        fun k ↦ (v.val k).toDistr := by
  ext1 k
  rw [← A.toDistr_complexBesselPotentialCoupleComplexMethodEquiv_apply hp₀ hp₀_top hp₁ hp₁_top hθ
    hp, ContinuousLinearEquiv.apply_symm_apply]

include hp₀ hp₀_top hp₁ hp₁_top hθ hp in
/-- **Complex interpolation of the Bessel-potential spaces of a vector bundle**, membership form.
Let `1 < p₀, p₁ < ∞`, `0 < θ < 1`, `s_θ = (1 - θ) s₀ + θ s₁` and
`1 / p_θ = (1 - θ) / p₀ + θ / p₁`. An element `u` of the sum space `H^{s₀,p₀}_ℂ + H^{s₁,p₁}_ℂ` of
the square chart partition `A` lies in the complex interpolation space
`[H^{s₀,p₀}_ℂ, H^{s₁,p₁}_ℂ]_θ` exactly when its localizations lie in `H^{s_θ,p_θ}(E, ℂ)`. -/
theorem exists_complexMethodSpace_toSum_eq_iff_memSobolev (u : (𝓒).SumSpace) :
    (∃ v : (𝓒).ComplexMethodSpace θ, ComplexMethodSpace.toSum v = u) ↔
      ∀ k, ((𝓒).sumSpaceEmbed u k).MemSobolev ((1 - θ) * s₀ + θ * s₁) p := by
  classical
  constructor
  · rintro ⟨v, rfl⟩ k
    rw [← A.toDistr_complexBesselPotentialCoupleComplexMethodEquiv_apply hp₀ hp₀_top hp₁ hp₁_top
      hθ hp]
    exact BesselPotentialSpace.memSobolev_toDistr _
  · intro hu
    have hw : toDistrPi _ p (fun k ↦ (hu k).toBesselPotentialSpace) = (𝓒).sumSpaceEmbed u := by
      rw [toDistrPi_apply]
      exact funext fun k ↦ MemSobolev.toBesselPotentialSpace_toDistr (hu k)
    refine ⟨A.ofTuple hp₀ hp₀_top hp₁ hp₁_top hθ hp fun k ↦ (hu k).toBesselPotentialSpace,
      (𝓒).sumSpace_ext ?_⟩
    rw [sumSpaceEmbed_toSum_ofTuple, hw,
      complexProjection_sumSpaceEmbed_complexBesselPotentialCouple]

end Interpolation

end SquareChartPartition

end TauCeti
