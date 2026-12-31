/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
public import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Topology.MetricSpace.Antilipschitz.Basic

/-!
# A map with upper semi-Fredholm derivative is proper near the point

A continuous map between infinite-dimensional Banach spaces need not be proper: a Fredholm linear
map with nonzero kernel has a noncompact fibre over zero. A map whose derivative at a point `a` is
closed-range with finite-dimensional complemented kernel — in particular, a **Fredholm**
operator — is nonetheless proper on a neighbourhood of `a`:

`∃ N ∈ 𝓝 a, ∀ L compact, N ∩ f ⁻¹' L is compact`.

This is Smale's local properness lemma, the geometric half of the input to the Sard--Smale theorem
(Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866;
McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix A). Its consequence
recorded here is that the preimage `f ⁻¹' L` of a compact set — in particular a level set
`f ⁻¹' {c}`, as occurs for moduli spaces defined by Fredholm equations — is a
**locally compact** space, even when its ambient Banach space is not locally compact.

The proof is quantitative rather than chart-theoretic. The a priori estimate
`ContinuousLinearMap.exists_projection_norm_le` supplies a continuous projection `P`
of `E` onto `ker f'` and a constant `C > 0` with `‖x‖ ≤ C * ‖f' x‖ + ‖P x‖`. On a small enough
closed ball `N` around `a`, strict differentiability turns this into the two-sided bound

`‖x - y‖ ≤ 2 * (C * ‖f x - f y‖) + 2 * ‖P x - P y‖`  for `x, y ∈ N`,

so the map `x ↦ (f x, P x)` is anti-Lipschitz on `N`. Its second component takes values in the
finite-dimensional space `ker f'`, where bounded sets have compact closure, so `x ↦ (f x, P x)`
sends `N ∩ f ⁻¹' L` into a compact box; being anti-Lipschitz, it reflects total boundedness, and
`N ∩ f ⁻¹' L` is totally bounded and closed, hence compact.

## Main declarations

* `HasStrictFDerivAt.exists_mem_nhds_forall_isCompact_inter_preimage`: local properness.
* `HasStrictFDerivAt.exists_mem_nhds_isCompact_inter_preimage_singleton`: an arbitrary fibre is
  compact near the point of differentiation.
* `IsCompact.exists_mem_nhdsSet_forall_isCompact_inter_preimage`: properness on arbitrarily small
  neighbourhoods of a compact set of such points.
* `TauCeti.locallyCompactSpace_preimage` and `TauCeti.locallyCompactSpace_preimage_singleton`: the
  preimage of a compact set, and in particular a level set, along which the derivative is Fredholm
  is locally compact.
* `ContinuousLinearMap.tendsto_subseq_of_isBounded`: for an upper semi-Fredholm operator, a bounded
  sequence with convergent image has a convergent subsequence.

At a regular point, the zero set of a Fredholm map is a manifold of dimension its index;
`TauCeti.Analysis.Fredholm.LevelSet.Basic` supplies those charts. Local properness complements
this description at singular points and makes the critical values of a Fredholm map locally
closed in the Sard--Smale argument.
-/

public section

namespace TauCeti

open Filter Metric Set Submodule Topology
open scoped NNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
variable {f : E → F} {f' : E →L[𝕜] F} {a : E}

/-- **Local properness of a map with upper semi-Fredholm derivative.** If `f` is strictly
differentiable at `a` and its derivative there has closed range and finite-dimensional
complemented kernel, then `f` is proper on a neighbourhood `N` of `a`: the part of the preimage of
any compact set lying in `N` is compact.

Compare `ContinuousLinearMap.exists_projection_norm_le`, the linear estimate this is read off
from: the kernel direction, in which `f'` loses all control, is finite-dimensional, so the loss of
compactness it causes is harmless. -/
theorem _root_.HasStrictFDerivAt.exists_mem_nhds_forall_isCompact_inter_preimage
    (hf : HasStrictFDerivAt f f' a) (hclosed : IsClosed (f'.range : Set F))
    (hfinite : FiniteDimensional 𝕜 f'.ker) (hcompl : f'.ker.ClosedComplemented) :
    ∃ N ∈ 𝓝 a, ∀ L : Set F, IsCompact L → IsCompact (N ∩ f ⁻¹' L) := by
  obtain ⟨P, C, hC, _hPidemp, hPrange, hest⟩ :=
    f'.exists_projection_norm_le hclosed hcompl
  have hCpos : (0 : ℝ) < 2 * C := by linarith
  set ε : ℝ≥0 := ⟨(2 * C)⁻¹, inv_nonneg.2 hCpos.le⟩
  have hεcoe : (ε : ℝ) = (2 * C)⁻¹ := rfl
  have hεpos : 0 < ε := by
    rw [← NNReal.coe_pos, hεcoe]
    exact inv_pos.2 hCpos
  obtain ⟨s, hs, happ⟩ := hf.approximates_deriv_on_nhds (Or.inr hεpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  set N : Set E := Metric.closedBall a (δ / 2)
  have hNs : N ⊆ s :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have happN : ApproximatesLinearOn f f' N ε := happ.mono_set hNs
  have hcontOn : ContinuousOn f N := happN.continuousOn
  have hPmem : ∀ x, P x ∈ f'.ker := by
    intro x
    rw [← hPrange]
    exact ⟨x, rfl⟩
  let _ : FiniteDimensional 𝕜 f'.ker := hfinite
  have : ProperSpace f'.ker := FiniteDimensional.proper 𝕜 f'.ker
  let Pker : E →L[𝕜] f'.ker := P.codRestrict f'.ker hPmem
  -- the two-sided bound on `N`
  have hCε : C * (ε : ℝ) = 1 / 2 := by rw [hεcoe]; field_simp
  have key : ∀ x ∈ N, ∀ y ∈ N,
      ‖x - y‖ ≤ 2 * (C * ‖f x - f y‖) + 2 * ‖Pker x - Pker y‖ := by
    intro x hx y hy
    have h := happN.one_sub_mul_norm_sub_le (P := P) hC.le (fun z _ ↦ hest z) hx hy
    rw [hCε] at h
    have hP : ‖Pker x - Pker y‖ = ‖P x - P y‖ := by
      -- `Pker` coerces back to `P`, since it is `P` with its codomain restricted to `f'.ker`
      simp only [Pker, ← Submodule.norm_coe, Submodule.coe_sub,
        ContinuousLinearMap.coe_codRestrict_apply]
    rw [hP]
    linarith
  refine ⟨N, Metric.closedBall_mem_nhds a (by linarith), fun L hL => ?_⟩
  -- the compact box the projection lands in
  let Kp := closure (Pker '' N)
  have hKpc : IsCompact Kp :=
    (Pker.lipschitzWith.isBounded_image Metric.isBounded_closedBall).isCompact_closure
  have hPN : ∀ x ∈ N, Pker x ∈ Kp := fun x hx => subset_closure ⟨x, hx, rfl⟩
  -- the anti-Lipschitz coordinate on `N`
  have hind : IsUniformInducing fun x : N => (f (x : E), Pker (x : E)) := by
    have hC2 : ((2 * C).toNNReal : ℝ) = 2 * C := Real.coe_toNNReal _ hCpos.le
    refine (AntilipschitzWith.prodMk_of_dist_le (f := N.domRestrict f) (g := N.domRestrict Pker)
      (A := (2 * C).toNNReal) (B := 2) fun x y ↦ ?_).isUniformInducing
      (happN.lipschitzWith.uniformContinuous.prodMk
        (Pker.lipschitzWith.uniformContinuous.comp uniformContinuous_subtypeVal))
    simpa only [Subtype.dist_eq, Set.domRestrict_apply, dist_eq_norm, hC2, NNReal.coe_ofNat,
      mul_assoc] using key x x.property y y.property
  -- total boundedness, then compactness
  have htb : TotallyBounded
      ((Subtype.val : N → E) '' (Subtype.val : N → E) ⁻¹' (f ⁻¹' L)) := by
    refine TotallyBounded.image ?_ uniformContinuous_subtypeVal
    refine (totallyBounded_preimage hind (hL.prod hKpc).totallyBounded).subset ?_
    exact fun x hx => ⟨hx, hPN (x : E) x.property⟩
  rw [Subtype.image_preimage_coe] at htb
  exact htb.isCompact_of_isClosed
    (hcontOn.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hL.isClosed)

/-- An arbitrary fibre of `f` is compact near a point where the derivative has closed range and
finite-dimensional complemented kernel. This is the case `L = {c}` of local properness, and it is
the local compactness statement that a moduli space of a Fredholm problem inherits before any
global energy bound is imposed. -/
theorem _root_.HasStrictFDerivAt.exists_mem_nhds_isCompact_inter_preimage_singleton
    (hf : HasStrictFDerivAt f f' a) (hclosed : IsClosed (f'.range : Set F))
    (hfinite : FiniteDimensional 𝕜 f'.ker) (hcompl : f'.ker.ClosedComplemented) (c : F) :
    ∃ N ∈ 𝓝 a, IsCompact (N ∩ f ⁻¹' {c}) := by
  obtain ⟨N, hN, hprop⟩ :=
    hf.exists_mem_nhds_forall_isCompact_inter_preimage hclosed hfinite hcompl
  exact ⟨N, hN, hprop {c} isCompact_singleton⟩

/-- **Properness near a compact set.** If `f` is strictly differentiable at each point of a compact
set `Z`, with derivatives there of closed range and finite-dimensional complemented kernel, then
every neighbourhood `U` of `Z` contains a neighbourhood `N` of `Z` on which `f` is proper: the part
in `N` of the preimage of any compact set is compact. -/
theorem _root_.IsCompact.exists_mem_nhdsSet_forall_isCompact_inter_preimage
    {D : E → E →L[𝕜] F} {Z U : Set E}
    (hZ : IsCompact Z) (hU : U ∈ 𝓝ˢ Z) (hf : ∀ x ∈ Z, HasStrictFDerivAt f (D x) x)
    (hclosed : ∀ x ∈ Z, IsClosed ((D x).range : Set F))
    (hfinite : ∀ x ∈ Z, FiniteDimensional 𝕜 (D x).ker)
    (hcompl : ∀ x ∈ Z, (D x).ker.ClosedComplemented) :
    ∃ N ∈ 𝓝ˢ Z, N ⊆ U ∧ ∀ L : Set F, IsCompact L → IsCompact (N ∩ f ⁻¹' L) := by
  refine hZ.induction_on (p := fun s ↦ ∃ N ∈ 𝓝ˢ s, N ⊆ U ∧ ∀ L : Set F, IsCompact L →
    IsCompact (N ∩ f ⁻¹' L)) ⟨∅, by simp, empty_subset U, by simp⟩ ?_ ?_ fun x hx ↦ ?_
  · rintro s t hst ⟨N, hN, h⟩
    exact ⟨N, nhdsSet_mono hst hN, h⟩
  · rintro s t ⟨N, hN, hNU, hNL⟩ ⟨N', hN', hNU', hNL'⟩
    refine ⟨N ∪ N', union_mem_nhdsSet hN hN', union_subset hNU hNU', fun L hL ↦ ?_⟩
    rw [union_inter_distrib_right]
    exact (hNL L hL).union (hNL' L hL)
  · -- Near `x`, cut the neighbourhood of local properness down by a closed one inside `U`.
    obtain ⟨N, hN, hprop⟩ := (hf x hx).exists_mem_nhds_forall_isCompact_inter_preimage
      (hclosed x hx) (hfinite x hx) (hcompl x hx)
    obtain ⟨C, hC, hCc, hCU⟩ :=
      exists_mem_nhds_isClosed_subset (mem_nhdsSet_iff_forall.1 hU x hx)
    refine ⟨interior (N ∩ C), mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (inter_mem hN hC)),
      N ∩ C, subset_interior_iff_mem_nhdsSet.1 subset_rfl, inter_subset_right.trans hCU,
      fun L hL ↦ ?_⟩
    rw [inter_right_comm]
    exact (hprop L hL).inter_right hCc

/-- **The preimage of a compact set under a map with upper semi-Fredholm derivative is locally
compact.** If `f` is strictly differentiable at each point of `f ⁻¹' L`, its derivative there has
closed range and finite-dimensional complemented kernel, and `L` is compact, then `f ⁻¹' L`, with
the topology induced from `E`, is a locally compact space.

No compactness is assumed of the ambient Banach space, and none is available: the point is that
the hypotheses confine the failure of local compactness to the finite-dimensional kernel
direction, which is itself locally compact and is controlled by the kernel projection. -/
theorem locallyCompactSpace_preimage {D : E → E →L[𝕜] F} {L : Set F} (hL : IsCompact L)
    (hf : ∀ x ∈ f ⁻¹' L, HasStrictFDerivAt f (D x) x)
    (hclosed : ∀ x ∈ f ⁻¹' L, IsClosed ((D x).range : Set F))
    (hfinite : ∀ x ∈ f ⁻¹' L, FiniteDimensional 𝕜 (D x).ker)
    (hcompl : ∀ x ∈ f ⁻¹' L, (D x).ker.ClosedComplemented) :
    LocallyCompactSpace (f ⁻¹' L) := by
  have : WeaklyLocallyCompactSpace (f ⁻¹' L) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨N, hN, hprop⟩ :=
      (hf x x.property).exists_mem_nhds_forall_isCompact_inter_preimage
        (hclosed x x.property) (hfinite x x.property) (hcompl x x.property)
    refine ⟨(Subtype.val : (f ⁻¹' L) → E) ⁻¹' N, ?_, ?_⟩
    · rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        Set.inter_comm]
      exact hprop L hL
    · exact continuous_subtypeVal.continuousAt.preimage_mem_nhds hN
  infer_instance

/-- **A level set of a map with upper semi-Fredholm derivative is locally compact**: the case
`L = {c}` of `TauCeti.locallyCompactSpace_preimage`, and the shape every moduli space of a Fredholm
problem takes. -/
theorem locallyCompactSpace_preimage_singleton {D : E → E →L[𝕜] F} {c : F}
    (hf : ∀ x ∈ f ⁻¹' {c}, HasStrictFDerivAt f (D x) x)
    (hclosed : ∀ x ∈ f ⁻¹' {c}, IsClosed ((D x).range : Set F))
    (hfinite : ∀ x ∈ f ⁻¹' {c}, FiniteDimensional 𝕜 (D x).ker)
    (hcompl : ∀ x ∈ f ⁻¹' {c}, (D x).ker.ClosedComplemented) :
    LocallyCompactSpace (f ⁻¹' {c}) :=
  locallyCompactSpace_preimage isCompact_singleton hf hclosed hfinite hcompl

/-- **Upper semi-Fredholm operators are proper on bounded sets.** If `T` has closed range and
finite-dimensional complemented kernel, then every bounded sequence `x` along which `T x`
converges has a convergent subsequence. Equivalently, `T` admits no singular sequence: a bounded
sequence with `T x → 0` and no convergent subsequence, such as a sequence of approximate kernel
elements escaping to infinity, rules out the Fredholm property. -/
theorem _root_.ContinuousLinearMap.tendsto_subseq_of_isBounded {T : E →L[𝕜] F}
    (hclosed : IsClosed (T.range : Set F)) (hfinite : FiniteDimensional 𝕜 T.ker)
    (hcompl : T.ker.ClosedComplemented) {x : ℕ → E} (hx : Bornology.IsBounded (range x))
    {b : F} (hb : Tendsto (fun n => T (x n)) atTop (𝓝 b)) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  obtain ⟨N, hN, hK⟩ :=
    (T.hasStrictFDerivAt (x := 0)).exists_mem_nhds_forall_isCompact_inter_preimage
      hclosed hfinite hcompl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨C, hC, hxC⟩ := hx.exists_pos_norm_le
  -- Shrink the sequence into the neighbourhood `N` on which `T` is proper.
  obtain ⟨t, ht, htδ⟩ := NormedField.exists_norm_lt 𝕜 (div_pos hδ hC)
  have hy (n : ℕ) : t • x n ∈ N ∩ T ⁻¹' insert (t • b) (range fun n => T (t • x n)) := by
    refine ⟨hball (mem_ball_zero_iff.2 ?_), Or.inr ⟨n, rfl⟩⟩
    calc ‖t • x n‖ = ‖t‖ * ‖x n‖ := norm_smul t (x n)
      _ ≤ ‖t‖ * C := by gcongr; exact hxC _ ⟨n, rfl⟩
      _ < δ / C * C := by gcongr
      _ = δ := div_mul_cancel₀ δ hC.ne'
  have hTy : Tendsto (fun n => T (t • x n)) atTop (𝓝 (t • b)) := by
    simpa only [map_smul] using hb.const_smul t
  obtain ⟨a, -, φ, hφ, ha⟩ := (hK _ hTy.isCompact_insert_range).tendsto_subseq hy
  refine ⟨t⁻¹ • a, φ, hφ, ?_⟩
  have ht0 : t ≠ 0 := norm_pos_iff.1 ht
  simpa [Function.comp_def, smul_smul, inv_mul_cancel₀ ht0] using ha.const_smul t⁻¹

end TauCeti
