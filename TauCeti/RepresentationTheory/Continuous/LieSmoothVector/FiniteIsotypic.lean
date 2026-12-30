/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.IsotypicProjector.Basic
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import TauCeti.RepresentationTheory.WeightSpace
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Banach
import TauCeti.RepresentationTheory.Continuous.Integrated.Garding
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Finite-dimensional isotypic parts consist of smooth vectors

Let `π` be a strongly continuous representation of a real Lie group `G` on a complex Banach space
`V`, and let `K` be a compact group with a continuous homomorphism `j : K → G`, such as a compact
subgroup of `G`. If the isotypic part `V(σ)` of an irreducible representation `σ` of `K` is
finite-dimensional, then every vector of `V(σ)` is smooth for `G`. So if all isotypic parts are
finite-dimensional, then every `K`-finite vector is smooth.

The averages `∫ c(k) π(j k) v dk` of a smooth vector `v` are smooth, so the isotypic projector maps
the smooth vectors, which are dense by Gårding's theorem, to a dense subspace of `V(σ)` consisting
of smooth vectors. When `V(σ)` is finite-dimensional, this subspace is all of it.

## Main results

* `ContRepresentation.IsLieSmoothVector.integral_smul_apply`: the average `∫ c(t) π(j t) v dt` of a
  smooth vector over a compact space, with continuous `j` and `c`, is smooth.
* `ContRepresentation.locallyConvexIsotypicRange_le_lieSmoothVectors`: a finite-dimensional isotypic
  part consists of smooth vectors.
* `ContRepresentation.gFiniteSubmodule_restrict_le_lieSmoothVectors`: if all isotypic parts are
  finite-dimensional, every `K`-finite vector is smooth.
* `ContRepresentation.weightSpace_restrict_le_lieSmoothVectors`: a finite-dimensional weight space
  of `K` consists of smooth vectors.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §§2 and 4.1.
-/

public section

noncomputable section

open Manifold MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V}

/-- **Averages of smooth vectors are smooth.** For a smooth vector `v`, continuous maps `j : T → G`
and `c : T → ℂ` on a compact space and a finite measure `ν` on `T`, the vector
`∫ t, c t • π (j t) v ∂ν` is smooth. -/
theorem IsLieSmoothVector.integral_smul_apply {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [T2Space G] [MeasurableSpace T] [OpensMeasurableSpace T] (ν : Measure T)
    [IsFiniteMeasure ν]
    {j : T → G} (hj : Continuous j) {c : T → ℂ} (hc : Continuous c) {v : V}
    (hv : IsLieSmoothVector I π v) : IsLieSmoothVector I π (∫ t, c t • π (j t) v ∂ν) := by
  have hv' : ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ π g v := (isLieSmoothVector_iff I π).1 hv
  have hint : Integrable (fun t ↦ c t • π (j t) v) ν :=
    (hc.smul (hv'.continuous.comp hj)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- the integrand of the orbit map, as a function of `x ∈ G` and of the values of `j` and `c`
  let Φ : G → G × ℂ → V := fun x p ↦ p.2 • π (x * p.1) v
  have hΦ : ContMDiff (I.prod (I.prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, V) ∞ (Function.uncurry Φ) :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := V)).contMDiff.comp
      ((contMDiff_snd.comp contMDiff_snd).prodMk_space
        (hv'.comp (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd))))
  refine (isLieSmoothVector_iff I π).2 fun x₀ ↦ ?_
  have h := isCompact_univ.contMDiffAt_parametric_setIntegral_comp (measure_ne_top ν Set.univ)
    (q := fun t ↦ (j t, c t)) (hj.prodMk hc).continuousOn fun t _ ↦ hΦ.contMDiffAt (x := (x₀, _))
  refine h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
  beta_reduce
  rw [setIntegral_univ, ← (π x).integral_comp_comm hint]
  simp only [Φ, map_smul, map_mul, mul_apply_eq_comp]

/-- Let `P` be a continuous operator that preserves the smooth vectors, takes values in a
finite-dimensional subspace `W` and is the identity on `W`. Then every vector of `W` is smooth:
the image under `P` of the dense subspace of smooth vectors is dense in `W`. -/
theorem le_lieSmoothVectors_of_finiteDimensional [T2Space G] [FiniteDimensional ℝ E]
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (P : V →L[ℂ] V) (hP : ∀ v, IsLieSmoothVector I π v → IsLieSmoothVector I π (P v))
    {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hPW : ∀ v, P v ∈ W) (hW : ∀ w ∈ W, P w = w) :
    W ≤ lieSmoothVectors I π := by
  intro w hw
  let S : Submodule ℂ V := (lieSmoothVectors I π).map P.toLinearMap
  have hSW : S ≤ W := by
    rintro _ ⟨v, -, rfl⟩
    exact hPW v
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSW
  have hmem : P w ∈ closure (P '' (lieSmoothVectors I π : Set V)) :=
    image_closure_subset_closure_image P.continuous ⟨w, dense_lieSmoothVectors π hπ w, rfl⟩
  obtain ⟨v, hv, hvw⟩ : P w ∈ S := S.isClosed_of_finiteDimensional.closure_subset hmem
  rw [← hW w hw, ← hvw]
  exact (mem_lieSmoothVectors I π).2 (hP v ((mem_lieSmoothVectors I π).1 hv))

/-- The action of `K` through a continuous homomorphism to `G` is jointly continuous. -/
theorem continuous_restrict_apply_prod {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] {j : K →* G} (hπ : ∀ v, Continuous fun g ↦ π g v) (hj : Continuous j) :
    Continuous fun p : K × V ↦ π.restrict j p.1 p.2 :=
  continuous_apply_prod fun v ↦ (hπ v).comp hj

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] {j : K →* G}

section Integrated

variable [T2Space G]
variable [MeasurableSpace K] [BorelSpace K]

/-- The integrated operators of `K` preserve the vectors that are smooth for `G`. -/
theorem IsLieSmoothVector.locallyConvexIntegratedOperator_restrict_apply
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hj : Continuous j) (f : C(K, ℂ)) {v : V}
    (hv : IsLieSmoothVector I π v) :
    IsLieSmoothVector I π (locallyConvexIntegratedOperator (π.restrict j)
      (continuous_restrict_apply_prod hπ hj) f v) := by
  rw [locallyConvexIntegratedOperator_apply_eq_integral]
  exact hv.integral_smul_apply _ hj f.continuous

variable [FiniteDimensional ℝ E]

/-- **A finite-dimensional isotypic part consists of smooth vectors**: if the isotypic part of an
irreducible representation `σ` of the compact group `K` is finite-dimensional, its vectors are
smooth for `G`. -/
theorem locallyConvexIsotypicRange_le_lieSmoothVectors (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hj : Continuous j) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (σ : ContRepresentation ℂ K W) (hσ : Continuous σ)
    (hirr : Representation.IsIrreducible σ.toRepresentation)
    [FiniteDimensional ℂ (locallyConvexIsotypicRange (π.restrict j)
      (continuous_restrict_apply_prod hπ hj) σ hσ)] :
    locallyConvexIsotypicRange (π.restrict j) (continuous_restrict_apply_prod hπ hj) σ hσ ≤
      lieSmoothVectors I π := by
  refine le_lieSmoothVectors_of_finiteDimensional hπ
    (locallyConvexIntegratedOperator (π.restrict j) (continuous_restrict_apply_prod hπ hj)
      (isotypicKernel σ hσ)) (fun v hv ↦ hv.locallyConvexIntegratedOperator_restrict_apply hπ hj _)
    (fun v ↦ ?_) fun w hw ↦ ?_
  · rw [← locallyConvexIsotypicProjector_apply]
    exact locallyConvexIsotypicProjector_apply_mem_locallyConvexIsotypicRange _ _ σ hσ v
  · rw [← locallyConvexIsotypicProjector_apply]
    exact (mem_locallyConvexIsotypicRange_iff_apply_eq_self _ _ σ hσ hirr).1 hw

/-- **The `K`-finite vectors of an admissible representation are smooth.** If the isotypic parts of
all irreducible representations of the compact group `K` are finite-dimensional, every `K`-finite
vector is smooth for `G`. -/
theorem gFiniteSubmodule_restrict_le_lieSmoothVectors (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hj : Continuous j) {ι : Type*} {models : ι → IrrepModel ℂ K} (h : IsIrrepSkeleton models)
    [∀ i, FiniteDimensional ℂ (locallyConvexIsotypicRange (π.restrict j)
      (continuous_restrict_apply_prod hπ hj) (models i).rep (models i).continuous_rep)] :
    (π.restrict j).toRepresentation.gFiniteSubmodule ≤ lieSmoothVectors I π :=
  (gFiniteSubmodule_le_iSup_locallyConvexIsotypicRange _
    (continuous_restrict_apply_prod hπ hj) h).trans <| iSup_le fun i ↦
      locallyConvexIsotypicRange_le_lieSmoothVectors hπ hj _ _ (models i).isIrreducible

end Integrated

variable [T2Space G] [FiniteDimensional ℝ E]

/-- **A finite-dimensional weight space consists of smooth vectors**: if the vectors on which the
compact group `K` acts through the character `χ` form a finite-dimensional space, they are smooth
for `G`. -/
theorem weightSpace_restrict_le_lieSmoothVectors (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hj : Continuous j) (χ : K →* ℂ)
    [FiniteDimensional ℂ ((π.restrict j).toRepresentation.weightSpace χ)] :
    (π.restrict j).toRepresentation.weightSpace χ ≤ lieSmoothVectors I π := by
  have hmem {v : V} : v ∈ (π.restrict j).toRepresentation.weightSpace χ ↔
      ∀ k, π (j k) v = χ k • v := Representation.mem_weightSpace
  rcases eq_or_ne ((π.restrict j).toRepresentation.weightSpace χ) ⊥ with hbot | hbot
  · exact hbot ▸ bot_le
  -- the character of a nonzero weight space is a matrix coefficient, so it is continuous
  obtain ⟨v₀, hv₀, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv₀0
  have hχ : Continuous χ :=
    (f.continuous.comp ((hπ v₀).comp hj)).congr fun k ↦ by simp [hmem.1 hv₀ k, hf]
  borelize K
  refine le_lieSmoothVectors_of_finiteDimensional hπ
    (locallyConvexIntegratedOperator (π.restrict j) (continuous_restrict_apply_prod hπ hj)
      ⟨fun k ↦ χ k⁻¹, hχ.comp continuous_inv⟩)
    (fun v hv ↦ hv.locallyConvexIntegratedOperator_restrict_apply hπ hj _)
    (fun v ↦ hmem.2 fun k ↦ ?_) fun w hw ↦ ?_
  · refine (apply_locallyConvexIntegratedOperator (π.restrict j) _ _ k v).trans ?_
    rw [← smul_apply, ← locallyConvexIntegratedOperator_smul]
    congr 2
    ext k'
    simp [mul_comm]
  · rw [locallyConvexIntegratedOperator_apply_eq_integral]
    have hint (k : K) : χ k⁻¹ • π.restrict j k w = w := by
      rw [restrict_apply, hmem.1 hw, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    simp only [ContinuousMap.coe_mk, hint]
    simp

end ContRepresentation
