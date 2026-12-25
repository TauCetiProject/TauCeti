/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Unitarization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Smooth
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.SmoothFrame
import TauCeti.LinearAlgebra.Complex.LinearPart
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.VectorBundle.Section

/-!
# Unitary trivializations of the tangent bundle along maps from contractible spaces

Let `σ` be a smooth two-form on a manifold `M` modelled on a finite-dimensional space `E`, and `J`
a smooth almost complex structure compatible with `σ`, so that `σ(·, J ·)` is a Riemannian metric
and `(TM, J)` is a complex vector bundle. Let `G` be a complex inner product space with
`dim_ℝ E = 2 dim_ℂ G`, such as `ℂⁿ`. Along a continuous map `f : Y → M` from a contractible
paracompact R₁ space `Y`, for instance a disc or the domain of a cap of a loop, this file
constructs a **unitary frame** of `TM`
(`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame`): real-linear isomorphisms
`φ y : G ≃ T_(f y) M`, continuous into the tangent bundle, with

* `φ y (i v) = J (φ y v)`: each `φ y` is complex linear;
* `σ(φ y v, J φ y w) = Re ⟪v, w⟫`: each `φ y` is an isometry for the metric of `J`;
* `σ(φ y v, φ y w) = Im ⟪v, w⟫`: each `φ y` carries the standard symplectic form of `G` to `σ`.

So `f^* TM` has a symplectic trivialization, compatible with `J`. In Hamiltonian Floer theory this
is the trivialization of the tangent bundle over a cap of a contractible orbit in which the
linearized flow along the orbit becomes a path of symplectic matrices, the path whose
Conley–Zehnder index grades the capped orbit. Any two unitary frames of a tangent space differ by
a unitary automorphism of `G`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_unitary_frame_change`), and two `Cⁿ` unitary frames
along a map from a manifold differ by a `Cⁿ` family of them
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffAt_unitary_frame_change`).

More generally every frame of the complex vector bundle `(TM, J)` along a continuous map from any
space is normalized fibrewise to a unitary frame, which only depends on the frame at each point
(`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame_of_frame`). The normalization
works as well for a family of compatible complex structures `K y` that depends on the parameter `y`
and not only on the point `f y`, such as the pullbacks of a complex structure on the vertical
bundle of a mapping torus to its fibres
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_frame`). Along maps
from contractible spaces, such families have unitary frames whenever they carry continuous families
of tangent vectors to continuous families
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_family`): the
complex-linear part for `K` of a frame of `(TM, J)` is a complex frame for `K`. Along a path
with a seam map `D` from its start to its end, preserving `σ` and complex linear for these
structures, this gives a unitary frame carried along the seam by `D`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_seam`): a complex frame
along the path, corrected by a path of complex automorphisms from the identity to its defect along
the seam, normalized fibrewise. For a loop and the identity seam map it is a unitary frame that
closes up (`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame_loop`). This is a
periodic unitary trivialization along a reference loop, in which the Conley–Zehnder indices of the
orbits graded through cylinders to that loop are read.

Along a map from any space, such a family has a unitary frame as soon as `(TM, J)` has a complex
frame for one compatible `J`
(`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame_of_family`).

The construction starts from a frame of the complex vector bundle `(TM, J)` along `f`
(`TauCeti.ContMDiffAlmostComplexStructure.exists_continuous_frame`), which exists because `Y` is
contractible, and normalizes it
fibrewise by the unitarization of `TauCeti.SymplecticForm.unitarization`: the metric change
transport of the metric it pulls back to `G`. That metric depends continuously on `y`, since `σ`
evaluated on continuous families of tangent vectors is continuous
(`TauCeti.IsSmoothForm.continuous_apply`), and the transport depends continuously on the metric
(`ContinuousLinearMap.continuousOn_metricChangeTransport`).

**Smoothness.** Along a map `f : Y → M` from a manifold, if the frame `φ₀` is `Cⁿ` into the
tangent bundle as a function of `(y, v) ∈ Y × G`, `n ≤ ∞`, then so is its unitarization
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_unitary_frame_of_frame`,
`TauCeti.SmoothTwoForm.Compatible.exists_contMDiff_unitary_frame_of_frame`). The metric pulled back
by `φ₀` is `σ` evaluated on the `Cⁿ` families `φ₀ y v` and `φ₀ y (i w)`
(`TauCeti.SmoothBundleForm.contMDiffAt_eval₂`), and the transport depends smoothly on the metric
(`ContinuousLinearMap.contDiffOn_metricChangeTransport`). A continuous complex frame which is
already `Cⁿ` near a closed set, and unitary on it, can be replaced by a `Cⁿ` unitary frame without
changing it on that set
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_unitary_frame_eqOn_of_frame`).
These frames are intended as input to
the frame readings of the linearized Floer operator, although those results do not take a frame
along `f` as stated here. At a stationary cylinder the operator is read as `∂s + i (∂t - S_t)` in
any family `Ψ : ℝ → (F →L[ℝ] E)` that is differentiable and invertible at the time considered and
whose image under the linearized flow is complex linear there, with no unitarity required
(`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff`, in the
namespace `TauCeti.SmoothTwoForm`), and the index of a real Cauchy–Riemann operator on the
cylinder is unchanged by a `C²` periodic loop of invertible linear maps `Φ_t : V → W`
(`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff_trivializedCoeff`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford (2017),
  Section 2.6 (symplectic vector bundles and their unitary trivializations).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (trivializations over caps and the Conley–Zehnder grading).
-/

public section

noncomputable section

open Bundle Filter Module Topology
open scoped ContDiff Manifold InnerProductSpace

-- The real inner product `Re ⟪·, ·⟫` of the model fibre, for which the frames are normalized.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {Y : Type*} [TopologicalSpace Y] {f : Y → M}

omit [FiniteDimensional ℝ E] in
/-- The unitarization of a frame of the tangent space at a point only depends on the point and on
the frame there. -/
private theorem unitarization_apply_congr (hJ : σ.Compatible J) {a b : M} (hab : a = b)
    {L : G ≃L[ℝ] TangentSpace I a} {L' : G ≃L[ℝ] TangentSpace I b} (hL : ∀ v, L v = L' v)
    (v : G) :
    (hJ.isNondegenerate.symplecticFormAt a).unitarization (J.almostComplexStructureAt a)
        (L : G →ₗ[ℝ] TangentSpace I a) v =
      (hJ.isNondegenerate.symplecticFormAt b).unitarization (J.almostComplexStructureAt b)
        (L' : G →ₗ[ℝ] TangentSpace I b) v := by
  subst hab
  obtain rfl : L = L' := ContinuousLinearEquiv.ext (funext hL)
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] in
/-- **Two unitary frames of a tangent space differ by a unitary automorphism.** If `φ` and `ψ` are
real-linear isomorphisms `G ≃ T_x M`, complex linear for a complex structure `K` on `T_x M` and
carrying `Im ⟪·, ·⟫` to `σ`, then `φ = ψ ∘ k` for a unitary automorphism `k` of `G`. -/
theorem IsNondegenerate.exists_unitary_frame_change (h : σ.IsNondegenerate) {x : M}
    {K : AlmostComplexStructure (TangentSpace I x)} {φ ψ : G ≃L[ℝ] TangentSpace I x}
    (hφK : ∀ v, φ (Complex.I • v) = K (φ v)) (hψK : ∀ v, ψ (Complex.I • v) = K (ψ v))
    (hφσ : ∀ v w, σ.eval₂ x (φ v) (φ w) = (inner ℂ v w).im)
    (hψσ : ∀ v w, σ.eval₂ x (ψ v) (ψ w) = (inner ℂ v w).im) :
    ∃ k : G ≃ₗᵢ[ℂ] G, ∀ v, φ v = ψ (k v) := by
  -- On a unitary frame the metric of `(σ, K)` is `Re ⟪·, ·⟫`.
  have hre {χ : G ≃L[ℝ] TangentSpace I x} (hχK : ∀ v, χ (Complex.I • v) = K (χ v))
      (hχσ : ∀ v w, σ.eval₂ x (χ v) (χ w) = (inner ℂ v w).im) (v w : G) :
      h.symplecticFormAt x (χ v) (K (χ w)) = (inner ℂ v w).re := by
    rw [IsNondegenerate.symplecticFormAt_apply, ← hχK, hχσ, inner_smul_right, Complex.I_mul_im]
  have hcomm (v : G) : φ.trans ψ.symm (Complex.I • v) = Complex.I • φ.trans ψ.symm v :=
    ψ.injective (by simp [hφK, hψK])
  let k : G ≃L[ℂ] G := (φ.trans ψ.symm).complexOfMapISmul hcomm
  have hk (v : G) : k v = ψ.symm (φ v) := ContinuousLinearEquiv.complexOfMapISmul_apply _ hcomm v
  refine ⟨⟨k.toLinearEquiv, fun v ↦ ?_⟩, fun v ↦
    ((congrArg ψ (hk v)).trans (ψ.apply_symm_apply (φ v))).symm⟩
  have hkv : inner ℂ (k v) (k v) = inner ℂ v v := by
    rw [hk]
    exact SymplecticForm.inner_symm_apply_symm_apply_of_unitary (J := K)
      (ψ₁ := (φ : G →ₗ[ℝ] TangentSpace I x)) (ψ₂ := ψ.toLinearEquiv) (hre hφK hφσ)
      (fun v w ↦ (h.symplecticFormAt_apply _ _ _).trans (hφσ v w)) (hre hψK hψσ)
      (fun v w ↦ (h.symplecticFormAt_apply _ _ _).trans (hψσ v w)) v v
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) v, ← hkv]
  exact norm_eq_sqrt_re_inner (𝕜 := ℂ) (k v)

omit [FiniteDimensional ℝ E] in
/-- **The unitarization of a complex frame for a family of complex structures.** Let `σ` be a
fiberwise nondegenerate two-form on `M`, `G` a complex inner product space, `f : Y → M` a
continuous map and `K y` a complex structure on `T_(f y) M` compatible with `σ` for every `y`,
which may depend on `y` and not only on the point `f y`. Every frame `φ₀` along `f`, continuous
into the tangent bundle, with every `φ₀ y` complex linear for `K y`, is normalized fibrewise to
real-linear isomorphisms `φ y : G ≃ T_(f y) M`, continuous into the tangent bundle, which are
complex linear for `K y` and carry the Hermitian inner product of `G` to the one of `(σ, K y)`: the
metric `σ(·, K y ·)` restricts to `Re ⟪·, ·⟫` and `σ` to the standard symplectic form
`Im ⟪·, ·⟫`. Each `φ y` is the unitarization of `φ₀ y` for `σ` and `K y`. -/
theorem IsNondegenerate.exists_continuous_unitary_frame_of_frame (h : σ.IsNondegenerate)
    (hf : Continuous f) {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : ∀ y, (h.symplecticFormAt (f y)).Compatible (K y))
    {φ₀ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hφ₀K : ∀ y v, φ₀ y (Complex.I • v) = K y (φ₀ y v)) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = K y (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (K y (φ y w)) = (inner ℂ v w).re) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im) ∧
      ∀ y v, φ y v = (h.symplecticFormAt (f y)).unitarization (K y)
        (φ₀ y : G →ₗ[ℝ] TangentSpace I (f y)) v := by
  -- Normalize `φ₀ y` by the transport `T y` of the metric `k y` it pulls back to `G`.
  let k : Y → G →L[ℝ] G →L[ℝ] ℝ := fun y ↦
    (h.symplecticFormAt (f y)).frameMetric (K y) (φ₀ y : G →ₗ[ℝ] TangentSpace I (f y))
  have hk (y : Y) := (hK y).isStrictlyPositive_frameMetric (φ₀ y).injective
  -- The metrics `k y`, hence their transports, depend continuously on `y`.
  have hkc : Continuous k := by
    refine continuous_clm_apply.2 fun v ↦ continuous_clm_apply.2 fun w ↦ ?_
    have hσ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
    refine (hσ.continuous_apply (v := fun y ↦ ![φ₀ y v, φ₀ y (Complex.I • w)]) hf fun j ↦ ?_).congr
      fun y ↦ ?_
    · fin_cases j
      exacts [hφ₀.comp (Continuous.prodMk_left v), hφ₀.comp (Continuous.prodMk_left _)]
    · simp [k, hφ₀K, SmoothBundleForm.eval₂_apply]
  have hTc : Continuous fun y ↦ (k y).metricChangeTransport :=
    ContinuousLinearMap.continuousOn_metricChangeTransport.comp_continuous hkc hk
  -- Each normalized frame is the unitarization of `φ₀ y`.
  have hφ (y : Y) (v : G) : ((k y).metricChangeEquiv (hk y)).trans (φ₀ y) v =
      (h.symplecticFormAt (f y)).unitarization (K y)
        (φ₀ y : G →ₗ[ℝ] TangentSpace I (f y)) v := by
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearMap.metricChangeEquiv_apply,
      SymplecticForm.unitarization_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, k]
  refine ⟨fun y ↦ ((k y).metricChangeEquiv (hk y)).trans (φ₀ y), ?_, fun y v ↦ ?_,
    fun y v w ↦ ?_, fun y v w ↦ ?_, hφ⟩
  · exact (hφ₀.comp (continuous_fst.prodMk ((hTc.comp continuous_fst).clm_apply
      continuous_snd))).congr fun q ↦ by
        simp only [Function.comp_apply, ContinuousLinearEquiv.trans_apply,
          ContinuousLinearMap.metricChangeEquiv_apply]
  · rw [hφ, hφ, (hK y).unitarization_I_smul (φ₀ y).injective (hφ₀K y)]
  · rw [hφ, hφ, ← IsNondegenerate.symplecticFormAt_apply h]
    exact (hK y).apply_unitarization_apply_unitarization (φ₀ y).injective v w
  · rw [hφ, hφ, ← IsNondegenerate.symplecticFormAt_apply h]
    exact (hK y).apply_unitarization_unitarization (φ₀ y).injective (hφ₀K y) v w

omit [FiniteDimensional ℝ E] in
/-- **The unitarization of a complex frame.** Let `σ` be a smooth two-form on `M` with a
compatible smooth almost complex structure `J`, and `G` a complex inner product space of half the
real dimension of `M`. Along a continuous map `f : Y → M`, every frame `φ₀` of the complex vector
bundle `(TM, J)`, continuous into the tangent bundle and complex linear, is normalized fibrewise
to real-linear isomorphisms `φ y : G ≃ T_(f y) M`, continuous into the tangent bundle, which are
complex linear and carry the Hermitian inner product of `G` to the one of `(σ, J)`: the metric
`σ(·, J ·)` restricts to `Re ⟪·, ·⟫` and `σ` to the standard symplectic form `Im ⟪·, ·⟫`. Each
`φ y` only depends on the point `f y` and on `φ₀ y`: wherever `f` and `φ₀` take the same values,
so does `φ`. -/
theorem Compatible.exists_continuous_unitary_frame_of_frame (hJ : σ.Compatible J)
    (hf : Continuous f) {φ₀ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hφ₀J : ∀ y v, φ₀ y (Complex.I • v) = J (f y) (φ₀ y v)) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = J (f y) (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (J (f y) (φ y w)) = (inner ℂ v w).re) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im) ∧
      ∀ y y', f y = f y' → (∀ v, φ₀ y v = φ₀ y' v) → ∀ v, φ y v = φ y' v := by
  obtain ⟨φ, hφc, hφJ, hφg, hφσ, hφ⟩ := hJ.isNondegenerate.exists_continuous_unitary_frame_of_frame
    hf (K := fun y ↦ J.almostComplexStructureAt (f y)) (fun y ↦ hJ.compatibleAt (f y)) hφ₀
    (by simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hφ₀J)
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hφJ hφg
  exact ⟨φ, hφc, hφJ, hφg, hφσ, fun y y' hy hφy v ↦ by
    rw [hφ, hφ]
    exact unitarization_apply_congr hJ hy hφy v⟩

/-- **Unitary trivializations along maps from contractible spaces.** Let `σ` be a smooth two-form
on `M` with a compatible smooth almost complex structure `J`, and `G` a complex inner product space
of half the real dimension of `M`. Along a continuous map `f` from a contractible paracompact R₁
space, there are real-linear isomorphisms `φ y : G ≃ T_(f y) M`, continuous into the tangent bundle,
which are complex linear and carry the Hermitian inner product of `G` to the one of `(σ, J)`: the
metric `σ(·, J ·)` restricts to `Re ⟪·, ·⟫` and `σ` to the standard symplectic form `Im ⟪·, ·⟫`. -/
theorem Compatible.exists_continuous_unitary_frame [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y] (hJ : σ.Compatible J)
    (hf : Continuous f) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = J (f y) (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (J (f y) (φ y w)) = (inner ℂ v w).re) ∧
      ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im := by
  obtain ⟨φ₀, hφ₀, hφ₀J⟩ := (J.toContMDiff 0).exists_continuous_frame (G := G) hf
  obtain ⟨φ, hφ, hφJ, hφg, hφσ, -⟩ := hJ.exists_continuous_unitary_frame_of_frame hf hφ₀
    fun y v ↦ (hφ₀J y v).trans (J.toContMDiff_apply 0 (f y) _)
  exact ⟨φ, hφ, hφJ, hφg, hφσ⟩

/-- **Unitary frames for a family of complex structures from a complex frame.** Let `σ` be a
two-form on `M` with a compatible almost complex structure `J`, let `f : Y → M` be continuous, and
let `K y` be a complex structure on `T_(f y) M` compatible with `σ` for every `y`, which may depend
on `y` and not only on `f y`, and which carries continuous families of tangent vectors along `f` to
continuous families. If `(TM, J)` has a continuous complex frame `L` along `f`, then so has the
family `K`: there are real-linear isomorphisms `φ y : G ≃ T_(f y) M`, continuous into the tangent
bundle, which are complex linear for `K y` and carry the Hermitian inner product of `G` to the one
of `(σ, K y)`. -/
theorem Compatible.exists_continuous_unitary_frame_of_family (hJ : σ.Compatible J)
    (hf : Continuous f) {L : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hLc : Continuous fun q : Y × G ↦ (⟨f q.1, L q.1 q.2⟩ : TangentBundle I M))
    (hLJ : ∀ y v, L y (Complex.I • v) = J (f y) (L y v))
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : ∀ y, (hJ.isNondegenerate.symplecticFormAt (f y)).Compatible (K y))
    (hKc : ∀ {v : ∀ q : Y × G, TangentSpace I (f q.1)},
      (Continuous fun q ↦ (⟨f q.1, v q⟩ : TangentBundle I M)) →
        Continuous fun q ↦ (⟨f q.1, K q.1 (v q)⟩ : TangentBundle I M)) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = K y (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (K y (φ y w)) = (inner ℂ v w).re) ∧
      ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im := by
  -- The frames are the unitarization of the complex-linear part for `K y` of the frame `L`.
  -- The complex-linear part `A y = ½ (L y - K y ∘ L y ∘ i)` of `L y` for `i` and `K y`.
  let A (y : Y) : G →ₗ[ℝ] TangentSpace I (f y) :=
    complexLinearPart (Complex.smulIEquiv G).toLinearEquiv.toLinearMap (K y).toLinearMap
      (L y).toLinearMap
  have hA (y : Y) (v : G) : A y v = (2⁻¹ : ℝ) • (L y v - K y (L y (Complex.I • v))) := by
    simp [A, Complex.smulIEquiv_apply]
  have hAK (y : Y) (v : G) : A y (Complex.I • v) = K y (A y v) := by
    have := (isComplexLinear_complexLinearPart
      (J := (Complex.smulIEquiv G).toLinearEquiv.toLinearMap)
      (LinearMap.ext fun w ↦ by simp [smul_smul]) (K y).square_neg (L y).toLinearMap).apply v
    simpa only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      Complex.smulIEquiv_apply] using this
  -- `A y` is injective: `L v = K (J (L v))` forces `K w = -J w` for `w = L v`, while `J + K` is
  -- injective since `J` and `K` are both tamed by `σ`.
  have hAinj (y : Y) : Function.Injective (A y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ (L y).map_eq_zero_iff.1 ?_
    rw [hA, smul_eq_zero_iff_right (by norm_num), sub_eq_zero, hLJ] at hv
    have hKw : K y (L y v) = -J (f y) (L y v) := by
      conv_lhs => rw [hv]
      rw [AlmostComplexStructure.apply_apply]
    exact SymplecticForm.Tames.injective_add (hJ.compatibleAt (f y)).tames (hK y).tames
      (by simp [hKw])
  have hAbij (y : Y) : Function.Bijective (A y) :=
    ⟨hAinj y, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (L y).toLinearEquiv.finrank_eq).1 (hAinj y)⟩
  let θ (y : Y) : G ≃L[ℝ] TangentSpace I (f y) :=
    (LinearEquiv.ofBijective (A y) (hAbij y)).toContinuousLinearEquiv
  have hθ (y : Y) (v : G) :
      θ y v = L y ((2⁻¹ : ℝ) • v) - K y (L y (Complex.I • (2⁻¹ : ℝ) • v)) := by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply, hA, smul_sub,
      ← map_smul, ← map_smul, ← map_smul, smul_comm]
  have hθc : Continuous fun q : Y × G ↦ (⟨f q.1, θ q.1 q.2⟩ : TangentBundle I M) := by
    simp only [hθ]
    exact (hLc.comp (f := fun q : Y × G ↦ (q.1, (2⁻¹ : ℝ) • q.2)) (by fun_prop)).sub_totalSpace ℝ
      (hKc (hLc.comp (f := fun q : Y × G ↦ (q.1, Complex.I • (2⁻¹ : ℝ) • q.2)) (by fun_prop)))
  obtain ⟨φ, hφc, hφK, hφg, hφσ, -⟩ :=
    hJ.isNondegenerate.exists_continuous_unitary_frame_of_frame hf hK hθc fun y v ↦ hAK y v
  exact ⟨φ, hφc, hφK, hφg, hφσ⟩

/-- **Unitary frames for a family of complex structures along maps from contractible spaces.** Let
`σ` be a fiberwise nondegenerate two-form on `M`, `G` a complex inner product space of half the real
dimension of `M`, `f` a continuous map from a contractible paracompact R₁ space `Y`, and `K y` a
complex structure on `T_(f y) M` compatible with `σ` for every `y`, which may depend on `y` and not
only on `f y`, and which carries continuous families of tangent vectors along `f` to continuous
families. Then there are real-linear isomorphisms `φ y : G ≃ T_(f y) M`, continuous into the
tangent bundle, which are complex linear for `K y` and carry the Hermitian inner product of `G` to
the one of `(σ, K y)`. -/
theorem IsNondegenerate.exists_continuous_unitary_frame_of_family [T2Space M]
    [SigmaCompactSpace M] [Fact (finrank ℝ E = 2 * finrank ℂ G)] [R1Space Y] [ParacompactSpace Y]
    [ContractibleSpace Y] (h : σ.IsNondegenerate) (hf : Continuous f)
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : ∀ y, (h.symplecticFormAt (f y)).Compatible (K y))
    (hKc : ∀ {v : ∀ q : Y × G, TangentSpace I (f q.1)},
      (Continuous fun q ↦ (⟨f q.1, v q⟩ : TangentBundle I M)) →
        Continuous fun q ↦ (⟨f q.1, K q.1 (v q)⟩ : TangentBundle I M)) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = K y (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (K y (φ y w)) = (inner ℂ v w).re) ∧
      ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im := by
  obtain ⟨J, hJ⟩ := h.exists_compatible
  obtain ⟨L, hLc, hLJ⟩ := (J.toContMDiff 0).exists_continuous_frame (G := G) hf
  exact hJ.exists_continuous_unitary_frame_of_family hf hLc
    (fun y v ↦ (hLJ y v).trans (J.toContMDiff_apply 0 (f y) _)) hK hKc

omit [FiniteDimensional ℝ E] in
/-- **Seamed unitary frames along paths.** Let `σ` be a fiberwise nondegenerate two-form on `M`,
`G` a complex inner product space, `f : [0, 1] → M` a continuous path, `K t` complex structures on
the tangent spaces `T_(f t) M` compatible with `σ`, and `D : T_(f 0) M ≃ T_(f 1) M` a seam map
preserving `σ` and complex linear from `K 0` to `K 1`. Every frame `φ₀` along `f`, continuous into
the tangent bundle and complex linear for `K`, gives a unitary frame `φ` along `f`, as in
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_frame`, which is carried
along the seam by `D`: `φ 1 = D ∘ φ 0`. -/
theorem IsNondegenerate.exists_continuous_unitary_frame_seam (h : σ.IsNondegenerate)
    {f : unitInterval → M} (hf : Continuous f)
    {K : ∀ t, AlmostComplexStructure (TangentSpace I (f t))}
    (hK : ∀ t, (h.symplecticFormAt (f t)).Compatible (K t))
    {D : TangentSpace I (f 0) ≃L[ℝ] TangentSpace I (f 1)}
    (hDσ : ∀ v w, σ.eval₂ (f 1) (D v) (D w) = σ.eval₂ (f 0) v w)
    (hDK : ∀ v, D (K 0 v) = K 1 (D v)) {φ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (f t)}
    (hφ₀ : Continuous fun q : unitInterval × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hφ₀K : ∀ t v, φ₀ t (Complex.I • v) = K t (φ₀ t v)) :
    ∃ φ : ∀ t, G ≃L[ℝ] TangentSpace I (f t),
      Continuous (fun q : unitInterval × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ t v, φ t (Complex.I • v) = K t (φ t v)) ∧
      (∀ t v w, σ.eval₂ (f t) (φ t v) (K t (φ t w)) = (inner ℂ v w).re) ∧
      (∀ t v w, σ.eval₂ (f t) (φ t v) (φ t w) = (inner ℂ v w).im) ∧
      ∀ v, φ 1 v = D (φ 0 v) := by
  -- The frame is the unitarization of `φ₀`, corrected by a path of complex automorphisms of `G`
  -- from the identity to the defect `Δ = φ₀(1)⁻¹ D φ₀(0)` along the seam, which is a complex
  -- automorphism, joined to the identity by a path `P`.
  let Δ : G ≃L[ℂ] G := (((φ₀ 0).trans D).trans (φ₀ 1).symm).complexOfMapISmul
    (trans_symm_apply_map_of_intertwine rfl (K := fun _ ↦ K 1)
      (fun w ↦ by simp only [ContinuousLinearEquiv.trans_apply, hφ₀K, hDK]) (hφ₀K 1))
  obtain ⟨P, hPc, hP₀, hP₁⟩ := ContinuousLinearEquiv.exists_continuous_path_refl Δ
  -- The frame `φ₀ ∘ P` is carried along the seam by `D`.
  let φp : ∀ t, G ≃L[ℝ] TangentSpace I (f t) := fun t ↦ ((P t).restrictScalars ℝ).trans (φ₀ t)
  have hPc' : Continuous fun t ↦ ((P t : G →L[ℂ] G).restrictScalars ℝ : G →L[ℝ] G) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ G G ℝ ℝ).continuous.comp hPc
  have hφp : Continuous fun q : unitInterval × G ↦ (⟨f q.1, φp q.1 q.2⟩ : TangentBundle I M) :=
    hφ₀.comp (continuous_fst.prodMk ((hPc'.comp continuous_fst).clm_apply continuous_snd))
  have hφpK (t : unitInterval) (v : G) : φp t (Complex.I • v) = K t (φp t v) := by
    simp only [φp, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.restrictScalars_apply,
      map_smul, hφ₀K]
  have hφp₁ : (φp 1 : G →ₗ[ℝ] TangentSpace I (f 1)) =
      (D : TangentSpace I (f 0) →ₗ[ℝ] TangentSpace I (f 1)) ∘ₗ (φp 0 : G →ₗ[ℝ] _) := by
    ext v
    simp only [φp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.restrictScalars_apply, hP₀, hP₁, ContinuousLinearEquiv.refl_apply, Δ,
      ContinuousLinearEquiv.complexOfMapISmul_apply]
    exact (φ₀ 1).apply_symm_apply _
  obtain ⟨φ, hφc, hφK, hφg, hφσ, hφ⟩ := h.exists_continuous_unitary_frame_of_frame hf hK hφp hφpK
  refine ⟨φ, hφc, hφK, hφg, hφσ, fun v ↦ ?_⟩
  -- The unitarization is natural for the seam map, which carries `σ` and `K 0` to `σ` and `K 1`.
  rw [hφ, hφ, hφp₁]
  exact SymplecticForm.unitarization_comp (D : TangentSpace I (f 0) →ₗ[ℝ] TangentSpace I (f 1))
    (fun a b ↦ by simp only [IsNondegenerate.symplecticFormAt_apply]; exact hDσ a b) hDK _ v

/-- **Periodic unitary frames along loops.** Let `σ` be a smooth two-form on `M` with a compatible
smooth almost complex structure `J`, and `G` a complex inner product space of half the real
dimension of `M`. Along every continuous loop `f : [0, 1] → M`, `f 0 = f 1`, there is a unitary
frame of the tangent bundle, as in
`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame`, that takes the same value at
the two ends of the loop. It is the seamed unitary frame
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_seam`) of a frame of the
complex vector bundle `(TM, J)` along the loop, for the identity seam map. -/
theorem Compatible.exists_continuous_unitary_frame_loop [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    (hJ : σ.Compatible J) {f : unitInterval → M} (hf : Continuous f) (hf₀₁ : f 0 = f 1) :
    ∃ φ : ∀ t, G ≃L[ℝ] TangentSpace I (f t),
      Continuous (fun q : unitInterval × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ t v, φ t (Complex.I • v) = J (f t) (φ t v)) ∧
      (∀ t v w, σ.eval₂ (f t) (φ t v) (J (f t) (φ t w)) = (inner ℂ v w).re) ∧
      (∀ t v w, σ.eval₂ (f t) (φ t v) (φ t w) = (inner ℂ v w).im) ∧
      ∀ v, φ 0 v = φ 1 v := by
  obtain ⟨φc, hφc, hφcJ⟩ := (J.toContMDiff 0).exists_continuous_frame (G := G) hf
  -- The identity seam map: the tangent spaces at the two ends are both the model space.
  obtain ⟨φ, hφ, hφJ, hφg, hφσ, hφ₀₁⟩ := hJ.isNondegenerate.exists_continuous_unitary_frame_seam hf
    (K := fun t ↦ J.almostComplexStructureAt (f t)) (fun t ↦ hJ.compatibleAt (f t))
    (D := ContinuousLinearEquiv.refl ℝ (TangentSpace I (f 0)))
    (fun v w ↦ by
      -- `refl` is typed `T_(f 0) M ≃ T_(f 0) M` but used as `T_(f 0) M ≃ T_(f 1) M`, so
      -- `ContinuousLinearEquiv.refl_apply` does not rewrite it; unfold it by `change` instead.
      change σ.eval₂ (f 1) v w = σ.eval₂ (f 0) v w
      rw [hf₀₁])
    (fun v ↦ by
      simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact J.apply_congr hf₀₁ v)
    hφc fun t v ↦ by
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact (hφcJ t v).trans (J.toContMDiff_apply 0 (f t) _)
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hφJ hφg
  exact ⟨φ, hφ, hφJ, hφg, hφσ, fun v ↦ (hφ₀₁ v).symm⟩

section Smooth

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY Y] {n : WithTop ℕ∞} [ENat.LEInfty n]

omit [FiniteDimensional ℝ E] in
/-- **The unitarization of a smooth complex frame is smooth.** Let `σ` be a smooth fiberwise
nondegenerate two-form on `M`, `G` a complex inner product space, `f : Y → M` a map from a manifold
and `K y` a complex structure on `T_(f y) M` compatible with `σ` for every `y`. Every frame `φ₀`
along `f` that is `Cⁿ` into the tangent bundle as a function of `(y, v) ∈ Y × G`, `n ≤ ∞`, with
every `φ₀ y` complex linear for `K y`, is normalized fibrewise to real-linear isomorphisms
`φ y : G ≃ T_(f y) M`, again `Cⁿ` into the tangent bundle, which are complex linear for `K y` and
carry the Hermitian inner product of `G` to the one of `(σ, K y)`. Each `φ y` is the unitarization
of `φ₀ y` for `σ` and `K y`, as in the continuous version
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_frame`. No regularity of
`K` is needed: on the frame, `K y` is multiplication by `i`. -/
theorem IsNondegenerate.exists_contMDiff_unitary_frame_of_frame (h : σ.IsNondegenerate)
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : ∀ y, (h.symplecticFormAt (f y)).Compatible (K y))
    {φ₀ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ₀ : ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
      fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hφ₀K : ∀ y v, φ₀ y (Complex.I • v) = K y (φ₀ y v)) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
        (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = K y (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (K y (φ y w)) = (inner ℂ v w).re) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im) ∧
      ∀ y v, φ y v = (h.symplecticFormAt (f y)).unitarization (K y)
        (φ₀ y : G →ₗ[ℝ] TangentSpace I (f y)) v := by
  have hf : Continuous f := (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
    (hφ₀.continuous.comp (continuous_id.prodMk continuous_const) : Continuous fun y ↦
      (⟨f y, φ₀ y 0⟩ : TangentBundle I M))
  obtain ⟨φ, -, hφK, hφg, hφσ, hφ⟩ :=
    h.exists_continuous_unitary_frame_of_frame hf hK hφ₀.continuous hφ₀K
  refine ⟨φ, ?_, hφK, hφg, hφσ, hφ⟩
  -- The metric `k y` pulled back by `φ₀ y` is `Cⁿ` in `y`, since it is `σ` evaluated on the
  -- `Cⁿ` families `φ₀ y v` and `K y (φ₀ y w) = φ₀ y (i w)`.
  let k : Y → G →L[ℝ] G →L[ℝ] ℝ := fun y ↦
    (h.symplecticFormAt (f y)).frameMetric (K y) (φ₀ y : G →ₗ[ℝ] TangentSpace I (f y))
  have hφ₀v (v : G) : ContMDiff IY I.tangent n fun y ↦ (⟨f y, φ₀ y v⟩ : TangentBundle I M) :=
    hφ₀.comp (contMDiff_id.prodMk contMDiff_const)
  have hk : ContMDiff IY 𝓘(ℝ, G →L[ℝ] G →L[ℝ] ℝ) n k := fun y ↦
    contMDiffAt_clm_apply.2 fun v ↦ contMDiffAt_clm_apply.2 fun w ↦
      (Bundle.Trivial.contMDiffAt_mk_iff.1
        (σ.contMDiffAt_eval₂ (hφ₀v v y) (hφ₀v (Complex.I • w) y))).2.congr_of_eventuallyEq
        (.of_forall fun y ↦ by
          simp [k, hφ₀K, IsNondegenerate.symplecticFormAt_apply])
  -- Hence so is its metric change transport `T y`, and `φ y = φ₀ y ∘ T y`.
  have hT : ContMDiff IY 𝓘(ℝ, G →L[ℝ] G) n fun y ↦ (k y).metricChangeTransport :=
    ContinuousLinearMap.contDiffOn_metricChangeTransport.contMDiffOn.comp_contMDiff hk fun y ↦
      (hK y).isStrictlyPositive_frameMetric (φ₀ y).injective
  refine (hφ₀.comp (contMDiff_fst.prodMk ((hT.comp contMDiff_fst).clm_apply
    contMDiff_snd))).congr fun q ↦ ?_
  simp only [Function.comp_apply, hφ, SymplecticForm.unitarization_apply, k,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]

omit [FiniteDimensional ℝ E] in
/-- **Smooth unitary frames from smooth complex frames.** Let `σ` be a smooth two-form on `M` with
a compatible smooth almost complex structure `J`, and `G` a complex inner product space. Along a
map `f : Y → M` from a manifold, every frame `φ₀` of the complex vector bundle `(TM, J)` that is
`Cⁿ` into the tangent bundle as a function of `(y, v) ∈ Y × G`, `n ≤ ∞`, and complex linear, is
normalized fibrewise to real-linear isomorphisms `φ y : G ≃ T_(f y) M`, again `Cⁿ` into the
tangent bundle, which are complex linear and carry the Hermitian inner product of `G` to the one
of `(σ, J)`. Each `φ y` only depends on the point `f y` and on `φ₀ y`. This is the smooth version
of `TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame_of_frame`. -/
theorem Compatible.exists_contMDiff_unitary_frame_of_frame (hJ : σ.Compatible J)
    {φ₀ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ₀ : ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
      fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hφ₀J : ∀ y v, φ₀ y (Complex.I • v) = J (f y) (φ₀ y v)) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
        (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = J (f y) (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (J (f y) (φ y w)) = (inner ℂ v w).re) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im) ∧
      ∀ y y', f y = f y' → (∀ v, φ₀ y v = φ₀ y' v) → ∀ v, φ y v = φ y' v := by
  obtain ⟨φ, hφc, hφJ, hφg, hφσ, hφ⟩ := hJ.isNondegenerate.exists_contMDiff_unitary_frame_of_frame
    (K := fun y ↦ J.almostComplexStructureAt (f y)) (fun y ↦ hJ.compatibleAt (f y)) hφ₀
    (by simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hφ₀J)
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hφJ hφg
  exact ⟨φ, hφc, hφJ, hφg, hφσ, fun y y' hy hφy v ↦ by
    rw [hφ, hφ]
    exact unitarization_apply_congr hJ hy hφy v⟩

omit [FiniteDimensional ℝ E] in
/-- **Two `Cⁿ` unitary frames differ by a `Cⁿ` family of unitary automorphisms.** Let `σ` be a
fiberwise nondegenerate two-form on `M`, `f : Y → M` a map from a manifold, and `K y` complex
structures on `T_(f y) M`. Two frames `φ` and `ψ` along `f` which are `Cⁿ` over an open set `V` of
`Y`, complex linear for `K` and carry `Im ⟪·, ·⟫` to `σ` there differ over `V` by unitary
automorphisms `k y` of `G`, `φ y = ψ y ∘ k y`, which depend in a `Cⁿ` way on `y ∈ V`. -/
theorem IsNondegenerate.exists_contMDiffAt_unitary_frame_change {n : ℕ∞} (h : σ.IsNondegenerate)
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))} {V : Set Y} (hV : IsOpen V)
    {φ ψ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ : ContMDiffOn (IY.prod 𝓘(ℝ, G)) I.tangent n
      (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) (V ×ˢ Set.univ))
    (hφK : ∀ y ∈ V, ∀ v, φ y (Complex.I • v) = K y (φ y v))
    (hφσ : ∀ y ∈ V, ∀ v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im)
    (hψ : ContMDiffOn (IY.prod 𝓘(ℝ, G)) I.tangent n
      (fun q : Y × G ↦ (⟨f q.1, ψ q.1 q.2⟩ : TangentBundle I M)) (V ×ˢ Set.univ))
    (hψK : ∀ y ∈ V, ∀ v, ψ y (Complex.I • v) = K y (ψ y v))
    (hψσ : ∀ y ∈ V, ∀ v w, σ.eval₂ (f y) (ψ y v) (ψ y w) = (inner ℂ v w).im) :
    ∃ k : Y → G ≃ₗᵢ[ℂ] G, (∀ y ∈ V, ∀ v, φ y v = ψ y (k y v)) ∧
      ∀ y ∈ V, ∀ v, ContMDiffAt IY 𝓘(ℝ, G) n (fun y ↦ k y v) y := by
  have hk (y : Y) : ∃ k : G ≃ₗᵢ[ℂ] G, y ∈ V → ∀ v, φ y v = ψ y (k v) := by
    by_cases hy : y ∈ V
    · obtain ⟨k, hk⟩ := h.exists_unitary_frame_change (hφK y hy) (hψK y hy) (hφσ y hy) (hψσ y hy)
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨.refl ℂ G, fun h ↦ absurd h hy⟩
  choose k hk using hk
  refine ⟨k, hk, fun y hy v ↦ ?_⟩
  -- Near `y`, `k` is the transition `ψ⁻¹ ∘ φ` between the two `Cⁿ` frames.
  have hframe {χ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)} (hχ : ContMDiffOn (IY.prod 𝓘(ℝ, G))
      I.tangent n (fun q : Y × G ↦ (⟨f q.1, χ q.1 q.2⟩ : TangentBundle I M)) (V ×ˢ Set.univ))
      (v : G) : ContMDiffAt IY I.tangent n (fun y ↦ (⟨f y, χ y v⟩ : TangentBundle I M)) y :=
    (hχ.contMDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hy, Set.mem_univ v⟩)).comp y
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hK := contMDiffAt_trans_symm_of_contMDiffAt_frame (F := E)
    (E := (TangentSpace I : M → Type _)) (f := f) (φ := φ) (ψ := ψ) (hframe hφ) (hframe hψ)
  refine (hK.clm_apply (contMDiffAt_const (c := v))).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hy] with y' hy'
  exact ((ψ y').symm_apply_eq.2 (hk y' hy' v)).symm

/-- **Smoothing a unitary frame for a family of complex structures, relative to a closed set.** Let
`σ` be a smooth fiberwise nondegenerate two-form on `M`, `f : Y → M` a `Cⁿ` map from a σ-compact
Hausdorff manifold with finite-dimensional model, and `K y` complex structures on `T_(f y) M`
compatible with `σ` which depend in a `Cⁿ` way on `y`. Let `φ₀` be a frame along `f`, continuous
into the tangent bundle and complex linear for `K`, which is `Cⁿ` over an open set `U` and carries
`Im ⟪·, ·⟫` to `σ` over a closed subset `S` of `U`. Then there is a `Cⁿ` frame `φ` along `f` which
is complex linear for `K`, carries `Im ⟪·, ·⟫` to `σ` everywhere, and agrees with `φ₀` over `S`. -/
theorem IsNondegenerate.exists_contMDiff_unitary_frame_eqOn_of_frame {n : ℕ∞}
    [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    (h : σ.IsNondegenerate) (hf : ContMDiff IY I n f)
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : ∀ y, (h.symplecticFormAt (f y)).Compatible (K y))
    (hKs : ContMDiff IY (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (f y) (K y).toLinearMap.toContinuousLinearMap)
    {φ₀ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hφ₀K : ∀ y v, φ₀ y (Complex.I • v) = K y (φ₀ y v))
    {U S : Set Y} (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U)
    (hφ₀U : ContMDiffOn (IY.prod 𝓘(ℝ, G)) I.tangent n
      (fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M)) (U ×ˢ Set.univ))
    (hφ₀σ : ∀ y ∈ S, ∀ v w, σ.eval₂ (f y) (φ₀ y v) (φ₀ y w) = (inner ℂ v w).im) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
        (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = K y (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im) ∧
      ∀ y ∈ S, φ y = φ₀ y := by
  obtain ⟨φ₁, hφ₁, hφ₁K, -, hφ₁S⟩ := exists_contMDiff_complex_frame_eventuallyEq_of_frame hf hKs
    hφ₀ hφ₀K hU hS hSU hφ₀U one_pos
  obtain ⟨φ, hφ, hφK, -, hφσ, hφu⟩ := h.exists_contMDiff_unitary_frame_of_frame hK hφ₁ hφ₁K
  refine ⟨φ, hφ, hφK, hφσ, fun y hy ↦ ContinuousLinearEquiv.ext (funext fun v ↦ ?_)⟩
  -- Over `S` the smoothed frame `φ₁` is `φ₀`, which is unitary, hence its own unitarization.
  have h₁ : φ₁ y = φ₀ y := hφ₁S.self_of_nhdsSet y hy
  rw [hφu, h₁, SymplecticForm.unitarization_eq_self fun v w ↦ ?_]
  · rfl
  · have hw : K y (φ₀ y w) = φ₀ y (Complex.I • w) := (hφ₀K y w).symm
    rw [IsNondegenerate.symplecticFormAt_apply]
    refine (congrArg (σ.eval₂ (f y) (φ₀ y v)) hw).trans ((hφ₀σ y hy v _).trans ?_)
    rw [inner_smul_right, Complex.I_mul_im]

end Smooth

end TauCeti.SmoothTwoForm
