/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Local
public import TauCeti.Topology.ContinuousMap.ConstProd
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Topology.ContinuousMap.MkD

/-!
# Superposition on continuous maps with an outer map depending on a parameter

Let `K` be a compact space and let `f (a, y)` depend on a parameter `a` in a normed space `P` and a
point `y` of a normed space `E`. The superposition operator `(a, h) ↦ (t ↦ f (a, h t))` on
`P × C(K, E)`, totalized by `ContinuousMap.mkD`, is as regular in the parameter and the map together
as `f` is near the values `(a, h t)` (`ContinuousMap.contDiffAt_mkD_comp_prodMk`), and its
derivative is pointwise (`ContinuousMap.hasFDerivAt_mkD_comp_prodMk`). In particular the values of a
map `f ((a, t), y)` along the graphs of `w + e x`, over a compact set of points `t`, are as regular
in `(x, a)` as `f` (`ContinuousMap.contDiffAt_mkD_comp_graph`), when `e` embeds a space of
increments `x` in the bounded continuous functions, as a Sobolev embedding does.
Its derivative in `x` is again pointwise (`ContinuousMap.fderiv_mkD_comp_graph_apply_mk_zero`).
For a family `f a` of maps of `(t, y)`, the same holds for the difference of the values of `f a` and
of a fixed member `f a₀` along these graphs (`ContinuousMap.contDiffAt_mkD_sub_comp_graph`).

The pairing `(a, h) ↦ (t ↦ (a, h t))` is continuous and linear (`ContinuousMap.constProdCLM`), so
this follows from the superposition theorem `ContinuousMap.contDiffAt_mkD_comp` for a fixed outer
map. A family of outer maps indexed by the points of `K` is treated in
`TauCeti.Analysis.Calculus.ContinuousMap.Family`.
-/

public section

open Set
open scoped ContDiff BoundedContinuousFunction Topology

noncomputable section

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Superposition with parameters.** If `f` is `C^n` on an open subset of `P × E`, the totalized
operator `(a, h) ↦ mkD (fun t ↦ f (a, h t)) default` is `C^n` on `P × C(K, E)`, at every pair
`(a, g)` whose values `(a, g t)` lie in that set. No derivative of `f` is lost, although the outer
map `f (a, ·)` varies together with `h`. -/
theorem contDiffAt_mkD_comp_prodMk (n : ℕ∞) {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {f : P × E → F} {s : Set (P × E)} (hs : IsOpen s) (hf : ContDiffOn 𝕜 (n : ℕ∞ω) f s) {a : P}
    {g : C(K, E)} (hg : ∀ t, (a, g t) ∈ s) (default : C(K, F)) :
    ContDiffAt 𝕜 (n : ℕ∞ω)
      (fun q : P × C(K, E) ↦ mkD (fun t ↦ f (q.1, q.2 t)) default) (a, g) :=
  ((contDiffAt_mkD_comp n hs hf (g := constProdCLM 𝕜 (a, g)) (by simpa using hg)
    default).comp (a, g) (ContinuousLinearMap.contDiff (𝕜 := 𝕜) _).contDiffAt).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp)

/-- **The derivative of superposition with parameters.** If `f` is `C¹` on an open subset of
`P × E` containing the values `(a, g t)`, the derivative of
`(a, h) ↦ mkD (fun t ↦ f (a, h t)) default` at `(a, g)` sends `(b, k)` to
`t ↦ f'(a, g t) (b, k t)`. -/
theorem hasFDerivAt_mkD_comp_prodMk {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {f : P × E → F} {s : Set (P × E)} (hs : IsOpen s) (hf : ContDiffOn 𝕜 1 f s) {a : P}
    {g : C(K, E)} (hg : ∀ t, (a, g t) ∈ s) (default : C(K, F)) :
    HasFDerivAt (fun q : P × C(K, E) ↦ mkD (fun t ↦ f (q.1, q.2 t)) default)
      ((applyContinuousLinearMap
        ⟨fun t ↦ fderiv 𝕜 f (a, g t),
          (hf.fderiv_of_isOpen hs (m := 0) (by simp)).continuousOn.comp_continuous
            (by fun_prop) hg⟩).comp (constProdCLM 𝕜 (P := P))) (a, g) := by
  have hg' : ∀ t, constProdCLM 𝕜 (a, g) t ∈ s := by simpa using hg
  refine (((hasFDerivAt_of_eventually_apply_eq hs hf hg'
    (eventually_mkD_comp_apply hs hf.continuousOn hg' default)).comp (a, g)
    (ContinuousLinearMap.hasFDerivAt (𝕜 := 𝕜) _)).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp)).congr_fderiv ?_
  congr 2
  exact ContinuousMap.ext fun t ↦ by simp

/-- **Superposition along graphs.** Let `e` assign bounded continuous maps `E₀ → E` linearly and
continuously to the elements of `X`, let `w` be continuous on the compact set `S ⊆ E₀`, and let `f`
be `C^n` on an open subset of `(P × E₀) × E` that contains the points `((a, t), w t + e x t)` for
`t ∈ S`. Then `(x, a) ↦ (t ↦ f ((a, t), w t + e x t))` is `C^n` at `(x, a)`, as a map to
`C(S, F)`. -/
theorem contDiffAt_mkD_comp_graph (n : ℕ∞) {P E₀ X : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {S : Set E₀} [CompactSpace S] {f : (P × E₀) × E → F} {s : Set ((P × E₀) × E)}
    (hs : IsOpen s) (hf : ContDiffOn 𝕜 (n : ℕ∞ω) f s) {w : E₀ → E} (hw : ContinuousOn w S)
    (e : X →L[𝕜] (E₀ →ᵇ E)) {r : X × P} (hr : ∀ t : S, ((r.2, (t : E₀)), w t + e r.1 t) ∈ s)
    (default : C(S, F)) :
    ContDiffAt 𝕜 (n : ℕ∞ω)
      (fun r : X × P ↦ mkD (fun t : S ↦ f ((r.2, (t : E₀)), w t + e r.1 t)) default) r := by
  -- The graph of `w + e x` over `S` is an affine continuous function of `x`.
  let g₀ : C(S, E₀ × E) := ⟨fun t ↦ (t, w t), continuous_subtypeVal.prodMk hw.domRestrict⟩
  let G : X →L[𝕜] C(S, E₀ × E) :=
    ((ContinuousLinearMap.inr 𝕜 E₀ E).compLeftContinuous 𝕜 S).comp
      (((linearIsometryBoundedOfCompact S E 𝕜).symm.toContinuousLinearEquiv :
        (S →ᵇ E) →L[𝕜] C(S, E)).comp
        ((BoundedContinuousFunction.compContinuousCLM E 𝕜
          ⟨Subtype.val, continuous_subtypeVal⟩).comp e))
  have hG (x : X) (t : S) : (g₀ + G x) t = ((t : E₀), w t + e x t) := by
    simp [g₀, G]
  let φ : P × (E₀ × E) → (P × E₀) × E := fun q ↦ ((q.1, q.2.1), q.2.2)
  have hφ : ContDiff 𝕜 (n : ℕ∞ω) φ := by fun_prop
  have h := contDiffAt_mkD_comp_prodMk n (hs.preimage hφ.continuous)
    (hf.comp hφ.contDiffOn (Set.mapsTo_preimage φ s)) (a := r.2) (g := g₀ + G r.1)
    (fun t ↦ by simpa only [Set.mem_preimage, φ, hG] using hr t) default
  have hi : ContDiff 𝕜 (n : ℕ∞ω) fun r : X × P ↦ (r.2, g₀ + G r.1) :=
    contDiff_snd.prodMk ((contDiff_const (c := g₀)).add (G.contDiff.comp contDiff_fst))
  refine (ContDiffAt.comp r h hi.contDiffAt).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  simp only [Function.comp_apply, φ, hG]

/-- **Differences of a family along graphs.** Let `e` assign bounded continuous maps `E₀ → E`
linearly and continuously to the elements of `X`, let `w` be continuous on the compact set `S`, and
let the family `f a : E₀ → E → F` be `C^n` jointly over `O × U × E`, where `O` and `U ⊇ S` are open
and `a₀ ∈ O`. Then `(x, a) ↦ (t ↦ f a t (w t + e x t) - f a₀ t (w t + e x t))` is `C^n` at `(x, a)`
for `a ∈ O`, as a map to `C(S, F)`. The difference is continuous on `S`, so it is the value of
`ContinuousMap.mkD`. -/
theorem contDiffAt_mkD_sub_comp_graph (n : ℕ∞) {P E₀ X : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {S : Set E₀} [CompactSpace S] {f : P → E₀ → E → F} {O : Set P} {U : Set E₀}
    (hO : IsOpen O) (hU : IsOpen U)
    (hf : ContDiffOn 𝕜 (n : ℕ∞ω) (Function.uncurry (Function.uncurry f)) ((O ×ˢ U) ×ˢ univ))
    {a₀ : P} (ha₀ : a₀ ∈ O) (hS : S ⊆ U) {w : E₀ → E} (hw : ContinuousOn w S)
    (e : X →L[𝕜] (E₀ →ᵇ E)) {r : X × P} (hr : r.2 ∈ O) (default : C(S, F)) :
    ContDiffAt 𝕜 (n : ℕ∞ω) (fun r : X × P ↦
        mkD (fun t : S ↦ f r.2 t (w t + e r.1 t) - f a₀ t (w t + e r.1 t)) default) r ∧
      Continuous fun t : S ↦ f r.2 t (w t + e r.1 t) - f a₀ t (w t + e r.1 t) := by
  have hd : ContDiffOn 𝕜 (n : ℕ∞ω)
      (fun y : (P × E₀) × E ↦ f y.1.1 y.1.2 y.2 - f a₀ y.1.2 y.2) ((O ×ˢ U) ×ˢ univ) :=
    hf.sub ((hf.comp_prodMap_prodMk_right fun _ hz ↦ ⟨ha₀, hz⟩).comp_prodMap_snd O)
  have hmem (t : S) : ((r.2, (t : E₀)), w t + e r.1 t) ∈ (O ×ˢ U) ×ˢ (univ : Set E) :=
    ⟨⟨hr, hS t.property⟩, mem_univ _⟩
  exact ⟨contDiffAt_mkD_comp_graph n ((hO.prod hU).prod isOpen_univ) hd hw e hmem default,
    hd.continuousOn.comp_continuous ((continuous_const.prodMk continuous_subtypeVal).prodMk
      (hw.domRestrict.add ((e r.1).continuous.comp continuous_subtypeVal))) hmem⟩

/-- **The derivative of superposition along graphs.** Under the hypotheses of
`ContinuousMap.contDiffAt_mkD_comp_graph`, with `f` of class `C¹`, the derivative of
`(x, a) ↦ (t ↦ f ((a, t), w t + e x t))` in the direction `(k, 0)` is the continuous function
`t ↦ ∂_y f ((a, t), w t + e x t) (e k t)`. -/
theorem fderiv_mkD_comp_graph_apply_mk_zero {P E₀ X : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {S : Set E₀} [CompactSpace S] {f : (P × E₀) × E → F} {s : Set ((P × E₀) × E)}
    (hs : IsOpen s) (hf : ContDiffOn 𝕜 1 f s) {w : E₀ → E} (hw : ContinuousOn w S)
    (e : X →L[𝕜] (E₀ →ᵇ E)) {r : X × P} (hr : ∀ t : S, ((r.2, (t : E₀)), w t + e r.1 t) ∈ s)
    (default : C(S, F)) (k : X) (t : S) :
    fderiv 𝕜 (fun r : X × P ↦ mkD (fun t : S ↦ f ((r.2, (t : E₀)), w t + e r.1 t)) default) r
        (k, 0) t = fderiv 𝕜 (fun y ↦ f ((r.2, (t : E₀)), y)) (w t + e r.1 t) (e k t) := by
  have hc : Continuous fun q : X × S ↦ ((r.2, (q.2 : E₀)), w q.2 + e q.1 q.2) :=
    (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd)).prodMk
      ((hw.domRestrict.comp continuous_snd).add (continuous_eval.comp
        ((e.continuous.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))))
  -- Compare the two ways of differentiating `x ↦ f ((r.2, t), w t + e x t)` at `r.1`.
  have h₁ := ((evalCLM 𝕜 t : C(S, F) →L[𝕜] F).hasFDerivAt.comp r
    ((contDiffAt_mkD_comp_graph 1 hs hf hw e hr default).differentiableAt
      one_ne_zero).hasFDerivAt).comp r.1 (hasFDerivAt_prodMk_left r.1 r.2)
  have hd : DifferentiableAt 𝕜 (fun y ↦ f ((r.2, (t : E₀)), y)) (w t + e r.1 t) :=
    ((hf.contDiffAt (hs.mem_nhds (hr t))).differentiableAt one_ne_zero).comp _
      (f := fun y : E ↦ ((r.2, (t : E₀)), y)) (by fun_prop)
  have h₂ := hd.hasFDerivAt.comp r.1
    (((BoundedContinuousFunction.evalCLM 𝕜 (t : E₀)).comp e).hasFDerivAt.const_add (w t))
  -- For `x` near `r.1` the whole graph stays in `s`, so the values of `mkD` are those of `f`.
  have hev : ∀ᶠ x in 𝓝 r.1, ∀ t ∈ (Set.univ : Set S), ((r.2, (t : E₀)), w t + e x t) ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦
      hc.continuousAt.eventually (hs.mem_nhds (hr t))
  refine congr($(h₁.unique (h₂.congr_of_eventuallyEq (hev.mono fun x hx ↦ ?_))) k)
  exact mkD_apply_of_continuous (hf.continuousOn.comp_continuous
    (f := fun t : S ↦ ((r.2, (t : E₀)), w t + e x t)) (hc.comp (Continuous.prodMk_right x))
      fun t ↦ hx t trivial)

end ContinuousMap
