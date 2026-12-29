/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Global unitary frames and their matching with a given frame

Let `σ` be a nondegenerate two-form on a manifold `M`, let `f : Y → M` be a map from a manifold, and
let `K y` be complex structures on `T_(f y) M` compatible with `σ`, which may depend on `y` and not
only on `f y`. A **unitary frame** along `f` is a family of real-linear isomorphisms
`φ y : G ≃ T_(f y) M`, for a complex inner product space `G`, with `φ y (i v) = K y (φ y v)` and
`σ(φ y v, φ y w) = Im ⟪v, w⟫`.

* If `Y` is contractible, there is a `Cⁿ` unitary frame along all of `f`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_unitary_frame_of_contractible`).
* A second unitary frame `ψ`, given only over an open set `V`, differs from it there by unitary
  automorphisms `k y` of `G`, `φ y = ψ y ∘ k y`. Given a `Cⁿ` self-map `r` of `V` which is the
  identity near the boundary of `V`, the frame `φ` can be changed inside `V` to `ψ y ∘ k (r y)`
  (`TauCeti.SmoothTwoForm.exists_contMDiffOn_unitary_frame_eq_comp`).

The second statement is used on a surface with a cylindrical end `V`, with `r` the retraction of the
end which moves every point beyond a certain height down to that height. The frame then differs from
`ψ` far out by a loop of unitary automorphisms, depending only on the angular coordinate. The loop
cannot be avoided in general: the winding number of its determinant is the obstruction to joining
`ψ` far out to `φ` outside `V`. On the plane, whose only end is `V`, it is the obstruction to
extending `ψ` over the whole plane.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Appendix C, on complex vector bundles over surfaces and their trivializations.
-/

public section

open Bundle Filter Module Set Topology
open scoped ContDiff Manifold

-- The real inner product `Re ⟪·, ·⟫` of the model fibre, for which the frames are normalized.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  {f : Y → M} {n : ℕ∞}

/-- **Smooth unitary frames along maps from contractible manifolds.** Let `σ` be a nondegenerate
two-form on `M`, `G` a complex inner product space of half the real dimension of `M`, `f : Y → M` a
map from a contractible manifold, and `K y` complex structures on `T_(f y) M` compatible with `σ`
which form a `Cⁿ` map into the endomorphism bundle, so that `f` is `Cⁿ`. Then there are real-linear
isomorphisms `φ y : G ≃ T_(f y) M`, `Cⁿ` into the tangent bundle, which are complex linear for `K y`
and carry `Im ⟪·, ·⟫` to `σ`. -/
theorem IsNondegenerate.exists_contMDiff_unitary_frame_of_contractible [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y]
    [SigmaCompactSpace Y] [ContractibleSpace Y] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    (h : σ.IsNondegenerate) {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : ∀ y, (h.symplecticFormAt (f y)).Compatible (K y))
    (hKs : ContMDiff IY (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (f y) (K y).toLinearMap.toContinuousLinearMap) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
        (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = K y (φ y v)) ∧
      ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im := by
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional IY
  have hf : Continuous f := (FiberBundle.continuous_proj (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)).comp hKs.continuous
  obtain ⟨φ₀, hφ₀, hφ₀K, -, -⟩ := h.exists_continuous_unitary_frame_of_family (G := G) hf hK
    fun {v} hv ↦ by
      have hK₀ := (hKs.of_le (m := 0) (by simp)).comp
        (contMDiff_fst (I := IY) (J := 𝓘(ℝ, G)) (M := Y) (N := G))
      exact (hK₀.clm_bundle_apply (contMDiff_zero_iff.2 hv)).continuous
  obtain ⟨φ, hφ, hφK, hφσ, -⟩ := h.exists_contMDiff_unitary_frame_eqOn_of_frame hK hKs hφ₀ hφ₀K
    isOpen_empty isClosed_empty subset_rfl (by simp) (by simp)
  exact ⟨φ, hφ, hφK, hφσ⟩

/-- **Matching a unitary frame with a given one through a retraction.** Let `K y` be complex
structures on the tangent spaces along `f : Y → M`, let `φ` be a `Cⁿ` unitary frame along `f` over
`Ω`, and `ψ` one over an open subset `V` of `Ω`. Let `r` be a `Cⁿ` map of `V` into itself which is
the identity outside a subset `C` of `V` with `Ω \ C` open. Then there are unitary automorphisms
`k y` of `G`, `Cⁿ` in `y ∈ V`, with `φ y = ψ y ∘ k y` over `V`, and a `Cⁿ` unitary frame `χ` over
`Ω` which is `φ` outside `C` and `χ y = ψ y ∘ k (r y)` over `V`. -/
theorem exists_contMDiffOn_unitary_frame_eq_comp
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))} {Ω V C : Set Y}
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hCV : C ⊆ V) (hΩC : IsOpen (Ω \ C))
    {φ ψ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ : ContMDiffOn (IY.prod 𝓘(ℝ, G)) I.tangent n
      (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) (Ω ×ˢ univ))
    (hφK : ∀ y ∈ Ω, ∀ v, φ y (Complex.I • v) = K y (φ y v))
    (hφσ : ∀ y ∈ Ω, ∀ v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im)
    (hψ : ContMDiffOn (IY.prod 𝓘(ℝ, G)) I.tangent n
      (fun q : Y × G ↦ (⟨f q.1, ψ q.1 q.2⟩ : TangentBundle I M)) (V ×ˢ univ))
    (hψK : ∀ y ∈ V, ∀ v, ψ y (Complex.I • v) = K y (ψ y v))
    (hψσ : ∀ y ∈ V, ∀ v w, σ.eval₂ (f y) (ψ y v) (ψ y w) = (inner ℂ v w).im)
    {r : Y → Y} (hr : ContMDiffOn IY IY n r V) (hrV : MapsTo r V V)
    (hrC : ∀ y ∈ V \ C, r y = y) :
    ∃ (χ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)) (k : Y → G ≃ₗᵢ[ℂ] G),
      ContMDiffOn (IY.prod 𝓘(ℝ, G)) I.tangent n
        (fun q : Y × G ↦ (⟨f q.1, χ q.1 q.2⟩ : TangentBundle I M)) (Ω ×ˢ univ) ∧
      (∀ y ∈ Ω, ∀ v, χ y (Complex.I • v) = K y (χ y v)) ∧
      (∀ y ∈ Ω, ∀ v w, σ.eval₂ (f y) (χ y v) (χ y w) = (inner ℂ v w).im) ∧
      (∀ y ∈ V, ∀ v, φ y v = ψ y (k y v)) ∧
      (∀ y ∈ V, ∀ v, ContMDiffAt IY 𝓘(ℝ, G) n (fun y ↦ k y v) y) ∧
      (∀ y, y ∉ C → χ y = φ y) ∧ ∀ y ∈ V, ∀ v, χ y v = ψ y (k (r y) v) := by
  classical
  obtain ⟨k, hk, hkn⟩ := exists_contMDiffAt_unitary_frame_change hV
    (hφ.mono (prod_mono_left hVΩ)) (fun y hy ↦ hφK y (hVΩ hy)) (fun y hy ↦ hφσ y (hVΩ hy))
    hψ hψK hψσ
  let χ (y : Y) : G ≃L[ℝ] TangentSpace I (f y) :=
    if y ∈ C then ((k (r y)).toContinuousLinearEquiv.restrictScalars' ℝ).trans (ψ y) else φ y
  have hχφ (y : Y) (hy : y ∉ C) : χ y = φ y := ite_eq_right hy
  have hχψ (y : Y) (hy : y ∈ V) (v : G) : χ y v = ψ y (k (r y) v) := by
    by_cases hyC : y ∈ C
    · simp [χ, hyC]
    · rw [hχφ y hyC, hrC y ⟨hy, hyC⟩, hk y hy]
  refine ⟨χ, k, ?_, fun y hy v ↦ ?_, fun y hy v w ↦ ?_, hk, hkn, hχφ, hχψ⟩
  · rintro ⟨y, v⟩ ⟨hy, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hyC : y ∈ C
    · -- Inside `V` the frame is the composite of `ψ` with the `Cⁿ` family `k ∘ r`.
      have hyV := hCV hyC
      have hkr : ContMDiffAt IY 𝓘(ℝ, G →L[ℝ] G) n (fun y ↦
          ((k (r y)).toContinuousLinearEquiv.restrictScalars' ℝ : G →L[ℝ] G)) y :=
        contMDiffAt_clm_apply.2 fun w ↦ by
          simpa [Function.comp_def] using
            (hkn (r y) (hrV hyV) w).comp y (hr.contMDiffAt (hV.mem_nhds hyV))
      refine ((hψ.contMDiffAt (x := (y, k (r y) v))
        (prod_mem_nhds (hV.mem_nhds hyV) univ_mem)).comp_of_eq (contMDiffAt_fst.prodMk
          ((hkr.comp (y, v) contMDiffAt_fst).clm_apply contMDiffAt_snd))
            (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds (hV.mem_nhds hyV) univ_mem] with q hq
      simp [hχψ q.1 hq.1]
    · have hW := hΩC.mem_nhds ⟨hy, hyC⟩
      refine (hφ.contMDiffAt (prod_mem_nhds (mem_of_superset hW sdiff_subset)
        univ_mem)).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds hW univ_mem] with q hq
      rw [hχφ q.1 hq.1.2]
  · by_cases hyC : y ∈ C
    · rw [hχψ y (hCV hyC), hχψ y (hCV hyC), map_smul, hψK y (hCV hyC)]
    · rw [hχφ y hyC, hφK y hy]
  · by_cases hyC : y ∈ C
    · rw [hχψ y (hCV hyC), hχψ y (hCV hyC), hψσ y (hCV hyC), LinearIsometryEquiv.inner_map_map]
    · rw [hχφ y hyC, hφσ y hy]

end TauCeti.SmoothTwoForm
