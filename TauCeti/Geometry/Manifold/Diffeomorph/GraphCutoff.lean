/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff

/-!
# Moving a graph by a compactly supported cutoff map

Let `b, b' : E → F` be two maps, thought of as graph presentations `y = b x` and `y = b' x` of two
nearby submanifolds of `E × F`. A cutoff `χ : E × F → ℝ` turns the vertical displacement
`b' - b` into the **graph cutoff map**

`h (x, y) = (x, y + χ (x, y) • (b' x - b x))` (`TauCeti.graphCutoffMap χ (b' - b)`).

It preserves the vertical fibres `{x} × F`, it is the identity wherever `χ` vanishes, and it carries
the point `(x, b x)` of the first graph to the point `(x, b' x)` of the second wherever
`χ (x, b x) = 1` (`TauCeti.graphCutoffMap_sub_of_eq_one`), so it carries the part of the first
graph over a set `K` on which `χ = 1` onto the part of the second
(`TauCeti.image_graphCutoffMap_graphOn`). The displacement is controlled by that of the graphs:
`‖h z - z‖ = |χ z| ‖b' x - b x‖` (`TauCeti.norm_graphCutoffMap_sub_self`).

The map `h` only involves `b` and `b'` where `χ ≠ 0`, so they need only be defined on an open set
`U` containing the projection of the closed support of `χ`. When `χ` is `C^n` and `d = b' - b` is
`C^n` on such a `U`, the map `h` is `C^n` on all of `E × F` (`TauCeti.contDiff_graphCutoffMap`).
Its displacement `h - id` is `c`-Lipschitz as soon as `‖Dχ‖ ‖d‖ + |χ| ‖Dd‖ ≤ c` on the closed
support of `χ` (`TauCeti.lipschitzWith_graphCutoffMap_sub_self`), and for `c < 1` and `1 ≤ n`
the map `h` is then a `C^n` diffeomorphism of `E × F`
(`TauCeti.exists_diffeomorph_coe_eq_graphCutoffMap`), being a Lipschitz-small perturbation of the
identity (`LipschitzWith.idAddDiffeomorph`).

This is how a displacement of a compact piece of a `C^n` submanifold, written in graph coordinates,
is extended to an ambient diffeomorphism without a tubular projection of the submanifold, which
for a `C^n` submanifold would only be `C^(n-1)`. In finite dimensions, for a `C^n` graph `b` over an
open set `U`, a compact core `K ⊆ U` and an open neighbourhood `W` of the graph of `b` over `K`,
`TauCeti.exists_cutoff_forall_graphCutoffMap` supplies one smooth cutoff `χ` with compact closed
support in `W`, equal to `1` on the graph over `K`, and a threshold `δ > 0`: for every `C^n` map
`b'` on `U` which is `δ`-close to `b` in `C¹` over the projection of the closed support of `χ`,
the graph cutoff map is a `C^n` diffeomorphism whose displacement is `ε`-Lipschitz, for a
prescribed `ε > 0`. So a `C¹`-small change of the graph gives a `C¹`-small ambient diffeomorphism,
supported in `W` and moving the graph of `b` over `K` onto that of `b'`. Such a diffeomorphism
close to the identity is in turn realized by an isotopy through the displacement isotopy
`TauCeti.displacementIsotopy`, whose hypothesis is exactly the Lipschitz bound on `h - id`.

## Main declarations

* `TauCeti.graphCutoffMap`: the map `(x, y) ↦ (x, y + χ (x, y) • d x)`.
* `TauCeti.image_graphCutoffMap_graphOn`: it moves one graph onto the other where `χ = 1`.
* `TauCeti.contDiff_graphCutoffMap`, `TauCeti.lipschitzWith_graphCutoffMap_sub_self`: its
  smoothness and the Lipschitz bound on its displacement.
* `TauCeti.exists_diffeomorph_coe_eq_graphCutoffMap`: it is a diffeomorphism when its displacement
  is Lipschitz with constant less than one.
* `TauCeti.exists_cutoff_forall_graphCutoffMap`: a cutoff adapted to a compact piece of a graph,
  for which every `C¹`-close graph gives a `C¹`-close diffeomorphism.
-/

public section

noncomputable section

open Set Function Filter Topology
open scoped NNReal ContDiff Manifold

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **graph cutoff map** `(x, y) ↦ (x, y + χ (x, y) • d x)` of a cutoff `χ` and a vertical
displacement `d : E → F`. For `d = b' - b` it moves the graph of `b` onto the graph of `b'` where
`χ = 1`, and it is the identity where `χ = 0`. -/
def graphCutoffMap (χ : E × F → ℝ) (d : E → F) (z : E × F) : E × F :=
  (z.1, z.2 + χ z • d z.1)

variable {χ : E × F → ℝ} {d : E → F} {z : E × F}

theorem graphCutoffMap_apply (χ : E × F → ℝ) (d : E → F) (z : E × F) :
    graphCutoffMap χ d z = (z.1, z.2 + χ z • d z.1) :=
  (rfl)

/-- The graph cutoff map preserves the vertical fibres. -/
@[simp]
theorem fst_graphCutoffMap : (graphCutoffMap χ d z).1 = z.1 :=
  (rfl)

@[simp]
theorem snd_graphCutoffMap : (graphCutoffMap χ d z).2 = z.2 + χ z • d z.1 :=
  (rfl)

/-- The graph cutoff map is the identity where the cutoff vanishes. -/
theorem graphCutoffMap_of_eq_zero (hz : χ z = 0) : graphCutoffMap χ d z = z := by
  simp [graphCutoffMap_apply, hz]

/-- Where the cutoff is `1` at a point `(x, b x)` of the graph of `b`, the graph cutoff map of
`b' - b` sends it to the point `(x, b' x)` of the graph of `b'`. -/
theorem graphCutoffMap_sub_of_eq_one {b b' : E → F} {x : E} (hx : χ (x, b x) = 1) :
    graphCutoffMap χ (b' - b) (x, b x) = (x, b' x) := by
  simp [graphCutoffMap_apply, hx]

/-- If the cutoff is `1` on the graph of `b` over `K`, the graph cutoff map of `b' - b` carries
this graph onto the graph of `b'` over `K`. -/
theorem image_graphCutoffMap_graphOn {b b' : E → F} {K : Set E}
    (hK : ∀ x ∈ K, χ (x, b x) = 1) :
    graphCutoffMap χ (b' - b) '' K.graphOn b = K.graphOn b' := by
  rw [Set.graphOn, Set.graphOn, image_image]
  exact image_congr fun x hx ↦ graphCutoffMap_sub_of_eq_one (hK x hx)

section Normed

variable [NormedAddCommGroup E]

/-- The displacement of the graph cutoff map is vertical. -/
@[simp]
theorem graphCutoffMap_sub_self (χ : E × F → ℝ) (d : E → F) (z : E × F) :
    graphCutoffMap χ d z - z = (0, χ z • d z.1) := by
  ext <;> simp

theorem norm_graphCutoffMap_sub_self : ‖graphCutoffMap χ d z - z‖ = |χ z| * ‖d z.1‖ := by
  rw [graphCutoffMap_sub_self, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs]
  exact max_eq_right (by positivity)

variable [NormedSpace ℝ E]

/-- The graph cutoff map of a `C^n` cutoff `χ` and a displacement `d` which is `C^n` on an open
set `U` is `C^n` on the whole space, provided `U` contains the projection of the closed support
of `χ`. -/
theorem contDiff_graphCutoffMap {n : WithTop ℕ∞} {U : Set E} (hχ : ContDiff ℝ n χ)
    (hd : ContDiffOn ℝ n d U) (hU : IsOpen U) (hχU : tsupport χ ⊆ Prod.fst ⁻¹' U) :
    ContDiff ℝ n (graphCutoffMap χ d) := by
  have hw : ContDiff ℝ n fun z : E × F ↦ χ z • d z.1 :=
    contDiffOn_univ.1 <| contDiffOn_smul_of_tsupport_subset hχ.contDiffOn
      ((hd.comp contDiffOn_fst (mapsTo_preimage _ _)).mono inter_subset_right)
      (hU.preimage continuous_fst) hχU
  rw [show graphCutoffMap χ d = fun z ↦ (z.1, z.2 + χ z • d z.1) from
    funext (graphCutoffMap_apply χ d)]
  exact contDiff_fst.prodMk (contDiff_snd.add hw)

/-- **The displacement of the graph cutoff map is Lipschitz.** If `χ` is differentiable, `d` is
differentiable on an open set `U` containing the projection of the closed support of `χ`, and
`‖Dχ‖ ‖d‖ + |χ| ‖Dd‖ ≤ c` on that closed support, then `z ↦ h z - z` is `c`-Lipschitz for the
graph cutoff map `h`. -/
theorem lipschitzWith_graphCutoffMap_sub_self {U : Set E} {c : ℝ≥0} (hχ : Differentiable ℝ χ)
    (hd : DifferentiableOn ℝ d U) (hU : IsOpen U) (hχU : tsupport χ ⊆ Prod.fst ⁻¹' U)
    (hc : ∀ z ∈ tsupport χ, ‖fderiv ℝ χ z‖ * ‖d z.1‖ + |χ z| * ‖fderiv ℝ d z.1‖ ≤ c) :
    LipschitzWith c fun z ↦ graphCutoffMap χ d z - z := by
  -- The graph cutoff map is the cutoff perturbation of the vertical shift `f z = z + (0, d z.1)`.
  set f : E × F → E × F := fun z ↦ z + (0, d z.1)
  have hh : (fun z ↦ graphCutoffMap χ d z - z) = fun z ↦ (z + χ z • (f z - z)) - z := by
    ext z <;> simp [f]
  -- Over `U` the shift differs from the identity by `(0, Dd)`, of norm `‖Dd‖`.
  have hf : ∀ z : E × F, z.1 ∈ U → HasFDerivAt f (ContinuousLinearMap.id ℝ (E × F) +
      (0 : E × F →L[ℝ] E).prod ((fderiv ℝ d z.1).comp (ContinuousLinearMap.fst ℝ E F))) z :=
    fun z hz ↦ (hasFDerivAt_id z).add <| (hasFDerivAt_const 0 z).prodMk <|
      (hd.differentiableAt (hU.mem_nhds hz)).hasFDerivAt.comp z hasFDerivAt_fst
  have hdiff : Differentiable ℝ fun z ↦ z + χ z • (f z - z) := fun z ↦ by
    by_cases hz : z ∈ tsupport χ
    · exact differentiableAt_id.add
        ((hχ z).smul ((hf z (hχU hz)).differentiableAt.sub differentiableAt_id))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      simp [hw]
  rw [hh]
  refine lipschitzWith_of_nnNorm_fderiv_le (hdiff.fun_sub differentiable_fun_id) fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, fderiv_fun_sub (hdiff z) differentiableAt_fun_id,
    fderiv_fun_id]
  by_cases hz : z ∈ tsupport χ
  · refine ((hχ z).norm_fderiv_cutoff_perturbation_sub_id_le
      (hf z (hχU hz)).differentiableAt).trans (le_trans ?_ (hc z hz))
    rw [(hf z (hχU hz)).fderiv, add_sub_cancel_left, ContinuousLinearMap.opNorm_prod, add_comm]
    simp only [f, add_sub_cancel_left, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      max_eq_right (norm_nonneg _)]
    gcongr
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E F))
  · rw [fderiv_cutoff_perturbation_eq_id_of_notMem_tsupport hz, sub_self, norm_zero]
    exact c.coe_nonneg

/-- **The graph cutoff map is a diffeomorphism.** Let `χ` be `C^n`, `1 ≤ n`, and let `d` be `C^n`
on an open set `U` containing the projection of the closed support of `χ`, on Banach spaces. If
`‖Dχ‖ ‖d‖ + |χ| ‖Dd‖ ≤ c < 1` on the closed support of `χ`, the graph cutoff map is a `C^n`
diffeomorphism of `E × F`; like the map, its inverse preserves the vertical fibres. -/
theorem exists_diffeomorph_coe_eq_graphCutoffMap [CompleteSpace E] [CompleteSpace F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {U : Set E} {c : ℝ≥0} (hχ : ContDiff ℝ n χ)
    (hd : ContDiffOn ℝ n d U) (hU : IsOpen U) (hχU : tsupport χ ⊆ Prod.fst ⁻¹' U)
    (hc : ∀ z ∈ tsupport χ, ‖fderiv ℝ χ z‖ * ‖d z.1‖ + |χ z| * ‖fderiv ℝ d z.1‖ ≤ c)
    (hc1 : c < 1) :
    ∃ h : (E × F) ≃ₘ^n⟮𝓘(ℝ, E × F), 𝓘(ℝ, E × F)⟯ (E × F),
      ⇑h = graphCutoffMap χ d ∧ ∀ z, (h.symm z).1 = z.1 := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hlip := lipschitzWith_graphCutoffMap_sub_self (hχ.differentiable hn0)
    (hd.differentiableOn hn0) hU hχU hc
  have hu : ContDiff ℝ n fun z ↦ graphCutoffMap χ d z - z :=
    (contDiff_graphCutoffMap hχ hd hU hχU).sub contDiff_id
  set h := hlip.idAddDiffeomorph hc1 hu hn
  have hh : ⇑h = graphCutoffMap χ d := by
    ext1 z
    simp only [h, LipschitzWith.coe_idAddDiffeomorph, add_sub_cancel]
  refine ⟨h, hh, fun z ↦ ?_⟩
  conv_rhs => rw [← h.apply_symm_apply z, hh]
  simp

/-- **A cutoff adapted to a compact piece of a graph.** Let `b` be `C^n`, `1 ≤ n`, on an open set
`U` of a finite-dimensional space `E`, let `K ⊆ U` be compact, and let `W` be an open
neighbourhood of the graph of `b` over `K` in `E × F`, with `F` finite-dimensional. There is a
smooth cutoff `χ` with values in `[0, 1]` and compact closed support in `W`, lying over `U`, equal
to `1` on the graph of `b` over `K`, such that for every `ε > 0` some `δ > 0` has the following
property: for every `b'` which is `C^n` on `U` and `δ`-close to `b` in `C¹` over the projection of
the closed support of `χ`, the graph cutoff map of `b' - b` is a `C^n` diffeomorphism of `E × F`
whose displacement is `ε`-Lipschitz.

By `TauCeti.image_graphCutoffMap_graphOn` this diffeomorphism carries the graph of `b` over `K`
onto the graph of `b'` over `K`; it preserves the vertical fibres and is the identity off the
closed support of `χ`. -/
theorem exists_cutoff_forall_graphCutoffMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {n : ℕ∞} (hn : 1 ≤ n) {U : Set E} {K : Set E} {W : Set (E × F)} {b : E → F}
    (hU : IsOpen U) (hb : ContDiffOn ℝ n b U) (hK : IsCompact K) (hKU : K ⊆ U) (hW : IsOpen W)
    (hKW : K.graphOn b ⊆ W) :
    ∃ χ : E × F → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ W ∩ Prod.fst ⁻¹' U ∧ (∀ x ∈ K, χ (x, b x) = 1) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ δ > 0, ∀ b' : E → F, ContDiffOn ℝ n b' U →
        (∀ x ∈ Prod.fst '' tsupport χ, ‖b' x - b x‖ ≤ δ ∧ ‖fderiv ℝ b' x - fderiv ℝ b x‖ ≤ δ) →
        ∃ h : (E × F) ≃ₘ^n⟮𝓘(ℝ, E × F), 𝓘(ℝ, E × F)⟯ (E × F),
          ⇑h = graphCutoffMap χ (b' - b) ∧ LipschitzWith ε fun z ↦ h z - z := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hUW : IsOpen (W ∩ Prod.fst ⁻¹' U) := hW.inter (hU.preimage continuous_fst)
  have hG : IsCompact (K.graphOn b) :=
    hK.image_of_continuousOn (continuousOn_id.prodMk (hb.continuousOn.mono hKU))
  have hGW : K.graphOn b ⊆ W ∩ Prod.fst ⁻¹' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hKW ⟨x, hx, rfl⟩, hKU hx⟩
  obtain ⟨χ, hχ, hrange, h1, hcs, hsupp⟩ := hG.exists_contDiff_cutoff_eventuallyEq_one hUW hGW
  have hχ1 : ∀ x ∈ K, χ (x, b x) = 1 := fun x hx ↦ (h1 _ ⟨x, hx, rfl⟩).self_of_nhds
  refine ⟨χ, hχ, hrange, hcs, hsupp, hχ1, fun ε hε ↦ ?_⟩
  -- A bound `A` for the derivative of the compactly supported cutoff.
  obtain ⟨A, hA⟩ := hχ.lipschitzWith_of_hasCompactSupport hcs (by simp)
  have hDχ : ∀ z, ‖fderiv ℝ χ z‖ ≤ A := fun z ↦ norm_fderiv_le_of_lipschitz ℝ hA
  -- The Lipschitz constant `c = min ε (1 / 2) < 1` and the threshold `δ = c / (A + 1)`.
  set c : ℝ≥0 := min ε (1 / 2)
  have hc1 : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hA1 : (0 : ℝ) < A + 1 := by positivity
  refine ⟨c / (A + 1), div_pos (lt_min hε (by norm_num)) hA1, fun b' hb' hclose ↦ ?_⟩
  have hd : ContDiffOn ℝ n (b' - b) U := hb'.sub hb
  have hbound : ∀ z ∈ tsupport χ,
      ‖fderiv ℝ χ z‖ * ‖(b' - b) z.1‖ + |χ z| * ‖fderiv ℝ (b' - b) z.1‖ ≤ c := by
    intro z hz
    have hz1 : z.1 ∈ U := (hsupp hz).2
    obtain ⟨h0, h1⟩ := hclose z.1 ⟨z, hz, rfl⟩
    have hχz : |χ z| ≤ 1 := by
      obtain ⟨h0, h1⟩ := hrange (mem_range_self z)
      rw [abs_of_nonneg h0]
      exact h1
    rw [Pi.sub_apply, fderiv_sub ((hb'.differentiableOn hn0).differentiableAt (hU.mem_nhds hz1))
      ((hb.differentiableOn hn0).differentiableAt (hU.mem_nhds hz1))]
    calc ‖fderiv ℝ χ z‖ * ‖b' z.1 - b z.1‖ + |χ z| * ‖fderiv ℝ b' z.1 - fderiv ℝ b z.1‖
        ≤ A * (c / (A + 1)) + 1 * (c / (A + 1)) := by
          gcongr
          exact hDχ z
      _ = c := by field_simp
  obtain ⟨h, hh, -⟩ := exists_diffeomorph_coe_eq_graphCutoffMap (by exact_mod_cast hn)
    (hχ.of_le (by exact_mod_cast le_top)) hd hU (fun z hz ↦ (hsupp hz).2) hbound hc1
  refine ⟨h, hh, ?_⟩
  rw [hh]
  exact (lipschitzWith_graphCutoffMap_sub_self (hχ.differentiable (by simp))
    (hd.differentiableOn hn0) hU (fun z hz ↦ (hsupp hz).2) hbound).weaken (min_le_left _ _)

end Normed

end TauCeti
