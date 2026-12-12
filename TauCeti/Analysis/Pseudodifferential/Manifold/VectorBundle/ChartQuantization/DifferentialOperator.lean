/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section

/-!
# A local identity in a chart, pulled back to `ℂ ⊗ V`

Let `V` be a real vector bundle over a manifold `M` modelled on `ℝⁿ`, `b` a basis of its model
fibre, and `P : Γ(V) → Γ(V)` a real differential operator of order at most `m`, acting on the
sections of the complexification `ℂ ⊗ V` by complexification. Let `e` be a chart, `t` a frame of
`V` over its source, `ψ`, `θ` cutoffs in the chart with `θ = 1` on the support of `ψ`, and `p` the
matrix symbol of the compressions of `P` by `θ` in the frame along `b`. A local identity
`Op(p) w - z w = h` in the chart, for `w` supported in the support of `ψ`, pulls back through `θ`
to `M`: the real and imaginary parts of `Op(p) w` are `θ` times the frame coefficients of `P`
applied to the real and imaginary parts of the pullback of `w`, and `P` is local. Seeley's
resolvent parametrix on `V` and the action of `P` on chart quantizations both use this.

## Main results

* `TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq`: a local identity
  `Op(p) w - z w = h` in a chart, for the matrix symbol `p` of the compressions of `P` and `w`
  supported where `θ = 1`, pulls back through `θ` to `P g - z g = (the pullback of h)` on `M`.
-/

public section

noncomputable section

open Bundle Set OpenPartialHomeomorph TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]

namespace TauCeti

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F) {m : ℕ}
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ m}

/-- The matrix of the compressions of `P` by `θ` to the chart `e`, in the frame `t` along the
basis `b` and the dual basis of coordinate functionals. -/
local notation "𝔭" θ => ClassicalSymbol.ofDifferentialOperatorMatrix fun i j ↦
  e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
    (LinearMap.toContinuousLinearMap (b.coord i)) (b j) m P

/-- The smooth functions on `ℝⁿ` with values in `ℂ^ι`. -/
local notation "𝒞ℂ" =>
  C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ι → ℂ), ι → ℂ⟯

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The chart identity read through `P`: the image under `ℓ` of the `i`-th component of
`Op(p) w` at `y`, for the matrix symbol `p` of the compressions of `P` by `θ`, is `θ(y)` times the
coefficient along `b i` of `P (sectionFrameCutoffPullback θ ℓ w)` at `e⁻¹ y`. -/
private theorem map_quantizeSchwartzValue_eq_sectionFrameCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (w : 𝓢(CoordinateSpace n, ι → ℂ))
    (y : CoordinateSpace n) (i : ι) :
    ℓ (quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w y i) =
      θ y * b.coord i (t.continuousLinearMapAt ℝ (e.symm y) (P.val
        (e.sectionFrameCutoffPullback he t ht b θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤)))
          (e.symm y))) := by
  have h :=
    ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression
    he θ θ t ht t ht P (fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)) b ℓ w y i
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  refine h.trans (congrArg (fun s ↦ θ y * b.coord i (t.continuousLinearMapAt ℝ (e.symm y)
    (P.val s (e.symm y)))) ?_)
  -- The component functions `y ↦ ℓ (w y j)` of the chart identity are the post-compositions of
  -- `w` with `ℓ ∘ proj j` in `sectionFrameCutoffPullback`.
  rw [e.sectionFrameCutoffPullback_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (ContMDiffMap.ext fun y ↦ ?_)
  rw [ContMDiffMap.compLeftLinearMap_apply, ContMDiffMap.coe_ofContDiff,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  -- The anonymous constructor of the chart identity elaborates to a bare subtype, whose coercion
  -- `ContMDiffMap.coeFn_mk` evaluates up to unfolding the coercion instance.
  exact congrFun (ContMDiffMap.coeFn_mk _ _) y

omit [FiniteDimensional ℝ F] [DecidableEq ι] in
/-- Off `e⁻¹(supp ψ)`, `sectionFrameCutoffPullback θ ℓ w` and its image under `P` vanish, if `w` is
supported in the support of `ψ`, since differential operators are local. -/
private theorem apply_sectionFrameCutoffPullback_eq_zero {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) {w : 𝓢(CoordinateSpace n, ι → ℂ)}
    (hwψ : tsupport w ⊆ tsupport ψ) {x : M} (hx : x ∉ e.symm '' tsupport ψ) :
    P.val (e.sectionFrameCutoffPullback he t ht b θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) x =
        0 ∧
      e.sectionFrameCutoffPullback he t ht b θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) x =
        0 := by
  have h := e.eventually_sectionFrameCutoffPullback_apply_eq_zero he t ht b θ ℓ (ψ := ψ)
    (h := ContMDiffMap.ofContDiff w (w.smooth ⊤)) (fun y hy ↦ by
      simpa [ContMDiffMap.coe_ofContDiff] using
        image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hwψ h')) hx
  exact ⟨differentialOperators_section_apply_eq_zero_of_eventuallyEq P.property h, h.self_of_nhds⟩

/-- Off `e⁻¹(supp ψ)`, a local identity `Op(p) w - z w = h` in the chart, with `w` supported in
the support of `ψ`, forces `h = 0`: there `w = 0`, and `Op(p) w = 0` since `P` is local. -/
private theorem apply_eq_zero_of_quantizeSchwartzValue_sub_smul_eq
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {w : 𝓢(CoordinateSpace n, ι → ℂ)}
    (hwψ : tsupport w ⊆ tsupport ψ) {z : ℂ} {h : 𝒞ℂ}
    (hloc : ∀ x, quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w x - z • w x = h x) {x : M}
    (hx : x ∈ e.source) (hxK : x ∉ e.symm '' tsupport ψ) : h (e x) = 0 := by
  have hy : e x ∉ tsupport ψ := fun hy ↦ hxK ⟨e x, hy, e.left_inv hx⟩
  rw [← hloc, image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hwψ h'), smul_zero, sub_zero]
  -- Every real functional on `ℂ`, in particular the real and the imaginary part, kills the
  -- components of `Op(p) w` at `e x`.
  have hℓ (ℓ : ℂ →L[ℝ] ℝ) (i : ι) :
      ℓ (quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w (e x) i) = 0 := by
    rw [map_quantizeSchwartzValue_eq_sectionFrameCutoffPullback, e.left_inv hx,
      (apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ ℓ hwψ hxK).1]
    simp
  exact funext fun i ↦ Complex.ext (by simpa using hℓ Complex.reCLM i)
    (by simpa using hℓ Complex.imCLM i)

section Complexification

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F] [DecidableEq ι] in
open ContMDiffSection in
/-- `P - z` on the pullback of `h`, through the real sections `sectionFrameCutoffPullback θ Re h`
and `sectionFrameCutoffPullback θ Im h` of its real and imaginary parts. -/
private theorem complexifyLinearMap_sub_smul_sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (z : ℂ) (h : 𝒞ℂ) :
    complexifyLinearMap P.val (e.sectionComplexCutoffPullback he t ht b θ h) -
        z • e.sectionComplexCutoffPullback he t ht b θ h =
      oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (P.val (e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h) -
            (z.re • e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h -
              z.im • e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h)) +
        ITmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (P.val (e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h) -
            (z.re • e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h +
              z.im • e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h)) := by
  ext x
  refine complexification_ext ?_ ?_
  · simp [e.sectionComplexCutoffPullback_apply, complexifyLinearMap_apply, sub_eq_add_neg]
  · rw [add_comm (z.re • _)]
    simp [e.sectionComplexCutoffPullback_apply, complexifyLinearMap_apply]

/-- **A local identity in a chart, pulled back to `ℂ ⊗ V`.** Let `w` be a Schwartz function with
values in `ℂ^ι` supported in the support of `ψ`, with `θ = 1` on the support of `ψ`, and suppose
that in the chart `Op(p) w - z w = h` for the matrix symbol `p` of the compressions of `P` by `θ`.
Then the pullbacks through `θ` satisfy `P g - z g = (the pullback of h)` on `M`, with `g` the
pullback of `w` and `P` acting on `ℂ ⊗ V` by complexification. -/
theorem complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    {w : 𝓢(CoordinateSpace n, ι → ℂ)} (hwψ : tsupport w ⊆ tsupport ψ) {z : ℂ} {h : 𝒞ℂ}
    (hloc : ∀ x, quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w x - z • w x = h x) :
    ContMDiffSection.complexifyLinearMap P.val
        (e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) -
      z • e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) =
      e.sectionComplexCutoffPullback he t ht b θ h := by
  have hh := fun x hx hxK ↦ apply_eq_zero_of_quantizeSchwartzValue_sub_smul_eq he t ht b hwψ hloc
    (x := x) hx hxK
  -- On `e⁻¹(supp ψ)`, where `θ = 1`, the coefficients of both sides are those of `hloc`.
  have hcoef (y : CoordinateSpace n) (hy : y ∈ tsupport ψ) (i : ι) (ℓ : ℂ →L[ℝ] ℝ) :
      b.repr (t.continuousLinearMapAt ℝ (e.symm y) (P.val (e.sectionFrameCutoffPullback he t ht b
          θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) (e.symm y))) i =
        ℓ (h y i) + ℓ (z * w y i) ∧
      ∀ ℓ' : ℂ →L[ℝ] ℝ, b.repr (t.continuousLinearMapAt ℝ (e.symm y)
          (e.sectionFrameCutoffPullback he t ht b θ ℓ' (ContMDiffMap.ofContDiff w (w.smooth ⊤))
            (e.symm y))) i = ℓ' (w y i) := by
    have hx : e.symm y ∈ e.source := e.map_target (ψ.tsupport_subset hy)
    refine ⟨?_, fun ℓ' ↦ ?_⟩
    · have hA :=
        map_quantizeSchwartzValue_eq_sectionFrameCutoffPullback he t ht b (P := P) θ ℓ w y i
      rw [hθψ y hy, one_mul, Module.Basis.coord_apply] at hA
      rw [← hA, ← hloc y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub]
      ring
    · rw [e.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b θ ℓ' _ hx,
        e.right_inv (ψ.tsupport_subset hy), hθψ y hy, one_mul, ContMDiffMap.coe_ofContDiff]
  -- Off `e⁻¹(supp ψ)`, the real sections and their images under `P` vanish.
  have h0 (ℓ : ℂ →L[ℝ] ℝ) {x : M} (hxK : x ∉ e.symm '' tsupport ψ) :=
    apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ ℓ hwψ hxK
  rw [complexifyLinearMap_sub_smul_sectionComplexCutoffPullback,
    e.sectionComplexCutoffPullback_apply]
  congr 2
  · refine e.eq_sectionFrameCutoffPullback he t ht b hθψ Complex.reCLM (fun y hy i ↦ ?_)
      (fun x hxK ↦ ?_) hh
    · simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply,
        map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        (hcoef y hy i _).1, (hcoef y hy i Complex.reCLM).2, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.mul_re]
      ring
    · simp [(h0 Complex.reCLM hxK).1, (h0 Complex.reCLM hxK).2, (h0 Complex.imCLM hxK).2]
  · refine e.eq_sectionFrameCutoffPullback he t ht b hθψ Complex.imCLM (fun y hy i ↦ ?_)
      (fun x hxK ↦ ?_) hh
    · simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_add, ContMDiffSection.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_sub, map_add, map_smul, Finsupp.sub_apply,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, (hcoef y hy i _).1,
        (hcoef y hy i Complex.reCLM).2, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im]
      ring
    · simp [(h0 Complex.imCLM hxK).1, (h0 Complex.reCLM hxK).2, (h0 Complex.imCLM hxK).2]

end Complexification

end TauCeti
