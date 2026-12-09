/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Differential
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev.Complexification
public import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# A differential operator after a chart quantization on a vector bundle

Let `V` be a real vector bundle over a manifold `M` modelled on `ℝⁿ`, `b` a basis of its model
fibre, and `P : Γ(V) → Γ(V)` a real differential operator of order at most `m`, acting on the
sections of the complexification `ℂ ⊗ V` by complexification. Let `e` be a chart, `t` a frame of
`V` over its source, `ψ`, `θ` cutoffs in the chart with `θ = 1` on the support of `ψ`, and `p'` the
symbol of a differential operator on `ℝⁿ` with values in the matrices on `ℂ^ι` that agrees near
the support of `ψ` with the matrix of compressions of `P` in the frame along `b`. For a matrix
symbol `c` vanishing outside the support of `ψ`, the function `Op(c) f` is supported there, so
applying `P` to its pullback to the sections of `ℂ ⊗ V` is exactly the pullback of `Op(p' # c) f`,
with the composition symbol `p' # c` (`TauCeti.Symbol.sharp`) and no remainder, since
`Op(p' # c) = Op(p') Op(c)` and `P` is local. By density of the smooth sections the same holds on
the Sobolev scale of `ℂ ⊗ V`. This is the bundle form of
`TauCeti.chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization` for
functions; it lets the symbols of `P` act on chart quantizations, as in the passage from one
negative power of an operator of Laplace type to the next. Its first step pulls a local identity
`Op(p) w - z w = h` in a chart back to `M` through the real and imaginary parts of the frame
coefficients, which Seeley's resolvent parametrix on `V` uses as well.

## Main results

* `TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq`: a local identity
  `Op(p) w - z w = h` in a chart, for the matrix symbol `p` of the compressions of `P` and `w`
  supported where `θ = 1`, pulls back through `θ` to `P g - z g = (the pullback of h)` on `M`.
* `TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp`: in one
  chart, `P` applied to the pullback of `Op(c) f` is the pullback of `Op(p' # c) f`.
* `TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevQuantization`: on the Sobolev scale
  of `ℂ ⊗ V`, `P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`, up to inclusions of Sobolev spaces.
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]

namespace TauCeti

/-! ### A local identity in a chart, pulled back to `ℂ ⊗ V` -/

section ChartIdentity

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

end ChartIdentity

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F) {m : ℕ}
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ m}

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

/-! ### `P` after a chart quantization -/

/-- **`P` after a chart quantization, in one chart.** Let `e` be a chart, `t` a trivialization of
`V` over its source, `b` a basis of the model fibre, `ψ`, `θ` cutoffs in the chart target with
`θ = 1` on the support of `ψ`, and `p'` the classical symbol of a differential operator of order at
most `m` on `ℝⁿ` with values in the matrices on `ℂ^ι` whose symbol equals, near the support of `ψ`,
that of the matrix of compressions of `P` by `θ` in the frame `t` along `b`. For a matrix symbol `c`
vanishing at the positions outside the support of `ψ` and a Schwartz function `f` with values in
`ℂ^ι`, the pullback `g` through `θ` of `Op(c) f` to the sections of `ℂ ⊗ V` satisfies
`P g = (the pullback through θ of Op(p' # c) f)`, with the composition symbol `p' # c` and no
remainder. -/
theorem complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    {κ : Type*} {k' : κ → ℕ} {s' : Finset κ} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
    {b' : κ → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
    (hk' : ∀ α ∈ s', k' α ≤ m)
    (heq : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, differentialSymbol s' v' b' (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
        e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
          (LinearMap.toContinuousLinearMap (b.coord j)) (b l) m P).toSymbol.coefficient (x, ξ))
    {a : ℝ} {c : Symbol n (ι → ℂ) (ι → ℂ) a} (hc : c.HasCompactSpatialSupport)
    (hcψ : ∀ x ∉ tsupport ψ, ∀ ξ, c.coefficient (x, ξ) = 0) (f : 𝓢(CoordinateSpace n, ι → ℂ)) :
    ContMDiffSection.complexifyLinearMap P.val (e.sectionComplexCutoffPullback he t ht b θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue c.coefficient f)
          (Symbol.contDiff_quantizeSchwartzValue _ _))) =
      e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
        ((ClassicalSymbol.ofDifferentialSymbol m s' v' b' hb' hk').toSymbol.sharp c
          hc).coefficient f) (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  -- `w = Op(c) f`, as a Schwartz function supported in the support of `ψ`.
  set w := (hc.hasCompactSupport_quantizeSchwartzValue f).toSchwartzMap
    (c.contDiff_quantizeSchwartzValue f) with hw_def
  have hw : ⇑w = quantizeSchwartzValue c.coefficient f :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hwψ : tsupport w ⊆ tsupport ψ := by
    refine closure_minimal (Function.support_subset_iff'.2 fun x hx ↦ ?_) (isClosed_tsupport _)
    rw [hw, quantizeSchwartzValue_congr_left (b := 0) (hcψ x hx), quantizeSchwartzValue_zero_left]
  have hgw : ContMDiffMap.ofContDiff (quantizeSchwartzValue c.coefficient f)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext y
    simp [hw]
  rw [hgw]
  -- In the chart, `Op(p) w = Op(p' # c) f` for the matrix symbol `p` of the compressions of `P`.
  have h := complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq he t ht b (P := P) hθψ hwψ
    (z := 0) (h := ContMDiffMap.ofContDiff (quantizeSchwartzValue
      ((ClassicalSymbol.ofDifferentialSymbol m s' v' b' hb' hk').toSymbol.sharp c hc).coefficient
        f) (Symbol.contDiff_quantizeSchwartzValue _ _)) fun y ↦ ?_
  · simpa using h
  rw [zero_smul, sub_zero, ContMDiffMap.coe_ofContDiff,
    Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hc, ← hw_def]
  -- Near the support of `ψ` the two symbols agree; away from it both operators vanish on `w`.
  obtain ⟨U, -, hψU, hUeq⟩ := mem_nhdsSet_iff_exists.1 heq
  by_cases hy : y ∈ U
  · refine quantizeSchwartzValue_congr_left (fun ξ ↦ ?_) w
    rw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol, hUeq hy ξ]
  · have h0 (g : CoordinateSpace n → ι → ℂ) (hg : Function.support g ⊆ tsupport w) : g y = 0 :=
      Function.notMem_support.1 fun h ↦ hy (hψU (hwψ (hg h)))
    rw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol,
      ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol,
      h0 _ (support_quantizeSchwartzValue_differentialSymbol_subset _ _ _ w),
      h0 _ (support_quantizeSchwartzValue_differentialSymbol_subset _ _ _ w)]
variable {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {κ' : Type*} {k' : γ → κ' → ℕ} {s' : γ → Finset κ'}
  {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
  {b' : γ → κ' → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)}

/-- **`P` after a chart quantization, on the Sobolev scale of `ℂ ⊗ V`.** Read the Sobolev spaces
`H^r(M; ℂ ⊗ V)` through chart and frame data whose cutoffs add up to `1`, with the complexified
basis `b_ℂ`. Let `eᵢ` be charts over whose sources `V` has frames `tᵢ`, `φᵢ`, `ψᵢ`, `θᵢ` cutoffs
with `θᵢ = 1` on the support of `ψᵢ`, `ρᵢ` supported in the base set of `tᵢ` and equal to `1` on
`eᵢ⁻¹(supp θᵢ)` and `eᵢ⁻¹(supp φᵢ)`, and `p'ᵢ` as in
`TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp` in each
chart. For matrix symbols `cᵢ` of order `a` vanishing outside the supports of the `ψᵢ`, the
extension `H^s(M; ℂ ⊗ V) → H^q(M; ℂ ⊗ V)` of `P`, composed with the chart quantization
`H^r(M; ℂ ⊗ V) → H^{r - a}(M; ℂ ⊗ V)` of the `cᵢ` through the `θᵢ`, the `φᵢ` and the complexified
frames, is the chart quantization `H^r(M; ℂ ⊗ V) → H^{r - (m + a)}(M; ℂ ⊗ V)` of the compositions
`p'ᵢ # cᵢ`, up to the inclusions of Sobolev spaces:
`P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevQuantization
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ m)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
      differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) m
            P).toSymbol.coefficient (x, ξ))
    {a : ℝ} {c : γ → Symbol n (ι → ℂ) (ι → ℂ) a} (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0) {r s q : ℝ}
    (hs : s ≤ r - a) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification (ContMDiffSection.complexifyLinearMap P.val) s q ∘L
      sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hs ∘L
      sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (c i).map Φ)
        (fun i ↦ (hc i).map Φ) r =
      sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
        (by linarith : q ≤ r - (m + a)) ∘L
      sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ ((ClassicalSymbol.ofDifferentialSymbol m (s' i) (v' i) (b' i) (hb' i)
          (hk' i)).toSymbol.sharp (c i) (hc i)).map Φ)
        (fun i ↦ (ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp (hb' i)
          (hk' i) (hc i) (ψ i).hasCompactSupport.isCompact (hcψ i)).map Φ) r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  simp only [ContinuousLinearMap.comp_apply]
  rw [sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ φ hρθ hρφ c hc,
    sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ φ hρθ hρφ _ fun i ↦
        ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp (hb' i) (hk' i) (hc i)
          (ψ i).hasCompactSupport.isCompact (hcψ i),
    LinearMap.rangeClosureMap_toRangeClosure, LinearMap.rangeClosureMap_toRangeClosure,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hφ₀ hρ₀φ₀ hq, map_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦
    complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp b (he i) (t i)
      (ht i) (hθψ i) (hb' i) (hk' i) (heq i) (hc i) (hcψ i) _

end TauCeti
