/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Bounded.CompLeft
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Compactification.StoneCech
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter

/-!
# Superposition on bounded continuous functions with an outer map depending on a parameter

Let `f (a, y)` depend on a parameter `a` in a normed space `P`, possibly infinite-dimensional, and
on a point `y` of a proper normed space `E`. If `f` is jointly `C^n`, the superposition operator
`(a, g) ↦ (t ↦ f (a, g t))` is `C^n` on `P × (α →ᵇ E)`, for the sup norm, on every topological space
`α` (`BoundedContinuousFunction.contDiff_compLeft_prodMk`). No uniformity in `y` is assumed: a
bounded function with values in a proper space takes its values in a compact set. The parameter
space needs no compactness, which is what a perturbation varying in an infinite-dimensional Banach
space requires; for example `f (a, y) = a(y)` for `a` in a Banach space of smooth functions.

The proof reduces to a compact domain, `ContinuousMap.contDiffAt_mkD_comp_prodMk`: a bounded
continuous function with values in a proper space extends to the Stone–Čech compactification, and
the extension is a continuous linear map `BoundedContinuousFunction.stoneCechExtendCLM`.
-/

public section

open Metric
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace BoundedContinuousFunction

variable {α 𝕜 E : Type*} [TopologicalSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E]

/-- A bounded continuous function with values in a proper space extends continuously to the
Stone–Čech compactification, with values bounded by its norm. -/
private theorem exists_stoneCech_extension (g : α →ᵇ E) :
    ∃ G : C(StoneCech α, E), (∀ t, G (stoneCechUnit t) = g t) ∧ ∀ s, ‖G s‖ ≤ ‖g‖ := by
  have : CompactSpace (closedBall (0 : E) ‖g‖) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 ‖g‖)
  have hg : Continuous fun t ↦ (⟨g t, mem_closedBall_zero_iff.2 (g.norm_coe_le_norm t)⟩ :
      closedBall (0 : E) ‖g‖) := g.continuous.subtype_mk _
  let G : StoneCech α → closedBall (0 : E) ‖g‖ := stoneCechExtend hg
  exact ⟨⟨fun s ↦ G s, continuous_subtypeVal.comp (continuous_stoneCechExtend hg)⟩,
    fun t ↦ congrArg Subtype.val (congrFun (stoneCechExtend_extends hg) t),
    fun s ↦ mem_closedBall_zero_iff.1 (G s).property⟩

omit [NormedSpace 𝕜 E] [ProperSpace E] in
/-- Two continuous functions on the Stone–Čech compactification that agree on `α` are equal. -/
private theorem ext_stoneCech {G G' : C(StoneCech α, E)}
    (h : ∀ t, G (stoneCechUnit t) = G' (stoneCechUnit t)) : G = G' :=
  DFunLike.coe_injective (stoneCech_hom_ext G.continuous G'.continuous (funext h))

variable (α 𝕜 E) in
/-- The extension of bounded continuous functions with values in a proper normed space to the
Stone–Čech compactification, as a continuous linear map. -/
def stoneCechExtendCLM : (α →ᵇ E) →L[𝕜] C(StoneCech α, E) :=
  LinearMap.mkContinuous
    { toFun g := (exists_stoneCech_extension g).choose
      map_add' g g' := ext_stoneCech fun t ↦ by
        rw [_root_.add_apply, (exists_stoneCech_extension _).choose_spec.1,
          (exists_stoneCech_extension _).choose_spec.1,
          (exists_stoneCech_extension _).choose_spec.1, add_apply]
      map_smul' c g := ext_stoneCech fun t ↦ by
        rw [_root_.smul_apply, (exists_stoneCech_extension _).choose_spec.1,
          (exists_stoneCech_extension _).choose_spec.1, smul_apply, RingHom.id_apply] } 1 fun g ↦ by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg g)).2 (exists_stoneCech_extension g).choose_spec.2

/-- The extension of `g` to the Stone–Čech compactification restricts to `g`. -/
@[simp]
theorem stoneCechExtendCLM_apply_stoneCechUnit (g : α →ᵇ E) (t : α) :
    stoneCechExtendCLM α 𝕜 E g (stoneCechUnit t) = g t :=
  (exists_stoneCech_extension g).choose_spec.1 t

/-- **Superposition with parameters on bounded continuous functions.** Let `f : P × E → F` be
`C^n`, for a normed space `P` of parameters and a proper space `E`. Then the superposition operator
`(a, g) ↦ (t ↦ f (a, g t))` is `C^n` on `P × (α →ᵇ E)`, for the sup norm. -/
theorem contDiff_compLeft_prodMk [IsRCLikeNormedField 𝕜] {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞} {f : P × E → F}
    (hf : ContDiff 𝕜 n f) :
    ContDiff 𝕜 n fun q : P × (α →ᵇ E) ↦ compLeft (fun y ↦ f (q.1, y)) q.2 := by
  -- The restriction of functions on the compactification to `α`.
  let R : C(StoneCech α, F) →L[𝕜] α →ᵇ F :=
    LinearMap.mkContinuous
      { toFun G := (mkOfCompact G).compContinuous ⟨stoneCechUnit, continuous_stoneCechUnit⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl } 1 fun G ↦ by
      rw [one_mul]
      exact (norm_le (norm_nonneg G)).2 fun t ↦ G.norm_coe_le_norm _
  have hN : ContDiff 𝕜 n fun q : P × C(StoneCech α, E) ↦
      ContinuousMap.mkD (fun s ↦ f (q.1, q.2 s)) 0 := contDiff_iff_contDiffAt.2 fun _ ↦
    ContinuousMap.contDiffAt_mkD_comp_prodMk n isOpen_univ hf.contDiffOn (fun _ ↦ Set.mem_univ _) 0
  convert R.contDiff.comp (hN.comp
    (contDiff_fst.prodMk ((stoneCechExtendCLM α 𝕜 E).contDiff.comp contDiff_snd))) using 1
  refine funext fun q ↦ ext fun t ↦ ?_
  have hc : Continuous fun y ↦ f (q.1, y) := hf.continuous.comp (Continuous.prodMk_right _)
  rw [compLeft_apply_of_isCompact (isCompact_closedBall (0 : E) ‖q.2‖) hc.continuousOn
    fun t ↦ mem_closedBall_zero_iff.2 (q.2.norm_coe_le_norm t)]
  have hG : Continuous fun s ↦ f (q.1, stoneCechExtendCLM α 𝕜 E q.2 s) :=
    hc.comp (stoneCechExtendCLM α 𝕜 E q.2).continuous
  change _ = ContinuousMap.mkD (fun s ↦ f (q.1, stoneCechExtendCLM α 𝕜 E q.2 s)) 0 (stoneCechUnit t)
  rw [ContinuousMap.mkD_apply_of_continuous hG, stoneCechExtendCLM_apply_stoneCechUnit]

end BoundedContinuousFunction
