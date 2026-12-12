/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Norm
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Sobolev.Local.ChainRule.Bound.Higher
import TauCeti.Analysis.Sobolev.Local.ChainRule.Bound.Supercritical
import TauCeti.Analysis.Sobolev.Local.Multiplication.HalfDisc.Bound
import TauCeti.Analysis.Sobolev.Local.Multiplication.HalfDisc.Bound.Supercritical
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Local bounds for composition on half-discs at every order

Let `p > 2`, let `Ω` be an open planar domain and write `Ω⁺ = Ω ∩ {0 ≤ im}` for the relatively
open set of the closed upper half-plane. Let `F` and `G` be finite-dimensional real normed
spaces, let `g : F → G` be `C^{k+1}` on an open set `W` and let `L ⊆ W` be compact. For a set `U`
whose closure is compact and contained in `Ω`, write `U⁺ = U ∩ {0 ≤ im}`; `U` may meet the real
axis. There is a constant `C`, depending on `g`, `L`, `U`, `Ω`, `p` and `k`, such that

`‖g ∘ u‖_{W^{k+1,p}(U⁺)} ≤ C (1 + ‖u‖_{W^{k+1,p}(Ω⁺)})^{k+1}`

for every `u` continuous on `Ω⁺` with `u(Ω⁺) ⊆ L`
(`TauCeti.exists_eLpNormWkp_succ_comp_le_halfPlane`). The same estimate holds uniformly for
outer maps with a common bound on their derivatives through order `k + 1` along `u(Ω⁺)`
(`TauCeti.exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane`). Along graphs `z ↦ (z, u z)`,
for `Ω` with compact closure, one constant bounds `‖g(z, u z)‖_{W^{k+1,p}(U⁺)}` for all `u` with
`‖u‖_{W^{k+1,p}(Ω⁺)} ≤ M` (`TauCeti.exists_eLpNormWkp_comp_graph_le_halfPlane`).
This is the local bound that accompanies `TauCeti.MemWkpLoc.contDiffOn_comp_succ_halfPlane`.
It is the half-disc form of `TauCeti.exists_eLpNormWkp_succ_comp_le`.

For `1 < p` and `k p > 2`, which includes `p ≤ 2` for `k ≥ 2`, the same bound
`‖g ∘ u‖_{W^{k,p}(U⁺)} ≤ C (1 + ‖u‖_{W^{k,p}(Ω⁺)})^k` holds for `g` of class `Cᵏ`
(`TauCeti.exists_eLpNormWkp_comp_le_of_two_lt_mul_halfPlane`), the half-disc form of
`TauCeti.exists_eLpNormWkp_comp_le_of_two_lt_mul`.

## Proof

Composition does not commute with the higher reflections across the real axis. The induction
in `TauCeti.exists_eLpNormWkp_succ_comp_le_of_norm_le_of_shape` is specialized to half-discs.
The set `Ω⁺` agrees almost everywhere with its interior, the open upper half of
`Ω`, so its norms are realized by weak derivatives there
(`TauCeti.exists_hasWeakFDerivOn_interior_eLpNormWkp_succ_eq_of_ne_top`).
The inductive step is
`TauCeti.eLpNormWkp_succ_succ_comp_le_of_le`, with the half-disc product bound
`TauCeti.exists_eLpNormWkp_succ_compL_le_halfPlane` in place of the interior one.

For `kp > 2` the induction of `TauCeti.exists_eLpNormWkp_comp_le_of_two_lt_mul` is stated for a
domain shape in `TauCeti.exists_eLpNormWkp_comp_le_of_two_lt_mul_of_shape`. The half-disc bound
is its case `U ↦ U ∩ {0 ≤ im}`, with the half-disc product bounds
`TauCeti.exists_eLpNormWkp_bilin_le_of_two_lt_add_sub_mul_halfPlane`.

## Main declarations

* `TauCeti.exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane`: the uniform bound over
  outer maps with derivatives bounded along the inner map.
* `TauCeti.exists_eLpNormWkp_succ_comp_le_halfPlane`: the local bound for `g ∘ u` in
  `W^{k+1,p}` on half-discs.
* `TauCeti.exists_eLpNormWkp_comp_graph_le_halfPlane`: the uniform bound along graphs
  `z ↦ (z, u z)` of maps with bounded `W^{k+1,p}` norm.
* `TauCeti.exists_eLpNormWkp_comp_le_of_two_lt_mul_halfPlane`: the local bound for `g ∘ u` in
  `W^{k,p}` on half-discs for `kp > 2`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (composition in local Sobolev spaces).
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

universe uF uG

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens ℂ} {p : ℝ≥0}

variable {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Uniform composition bound on half-discs.** The local
`W^{k+1,p}` bound on `U ∩ {0 ≤ im}` holds for all outer maps `g` of class `C^{k+1}` on an open
neighborhood of `u(Ω ∩ {0 ≤ im})`. The constant depends on `g` only through `B`, a common bound
on its derivatives through order `k + 1` along that image. The closure of `U` is compact
and contained in `Ω`. -/
theorem exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane (hp : 2 < p) (k : ℕ) (B : ℝ≥0)
    {U : Set ℂ} (hU : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ (g : F → G) (W : Set F) (u : ℂ → F), IsOpen W → ContDiffOn ℝ (k + 1) g W →
      ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      MapsTo u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) W →
      (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i g (u z)‖ ≤ B) →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => g (u z)) ≤
        C * (1 + eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) ^ (k + 1) :=
  exists_eLpNormWkp_succ_comp_le_of_norm_le_of_shape (· ∩ {z | 0 ≤ z.im})
    (fun _ => inter_subset_left) closure_inter_setOf_im_nonneg_subset
    inter_setOf_im_nonneg_ae_eq_interior
    (by
      intro H _ _ _ j A W hAc hAW
      exact exists_eLpNormWkp_succ_compL_le_halfPlane hp (one_lt_two.trans hp) le_rfl j hAc hAW)
    k B hU hUΩ

/-- **Uniform composition bound along graphs on half-discs.** Let `p > 2`, let `Ω` have compact
closure and let `U` have compact closure contained in `Ω`. There is a constant `C`, depending on
`B`, `M`, `p`, `m`, `U` and `Ω`, such that `‖g(z, u z)‖_{W^{m+1,p}(U ∩ {0 ≤ im})} ≤ C` for every
`g : ℂ × V → G` of class `C^{m+1}` on an open set `W` and every `u` continuous on
`Ω ∩ {0 ≤ im}` whose graph lies in `W`, provided the derivatives of `g` of orders `0` through
`m + 1` have norm at most `B` at the points `(z, u z)` with `z ∈ Ω ∩ {0 ≤ im}` and
`‖u‖_{W^{m+1,p}(Ω ∩ {0 ≤ im})} ≤ M`. -/
theorem exists_eLpNormWkp_comp_graph_le_halfPlane {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hp : 2 < p)
    (m : ℕ) (hΩc : IsCompact (closure (Ω : Set ℂ)))
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) (B M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (g : ℂ × V → G) (W : Set (ℂ × V)) (u : ℂ → V),
      IsOpen W → ContDiffOn ℝ (m + 1 : ℕ) g W →
      ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, (z, u z) ∈ W) →
      (∀ z ∈ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), ∀ i ≤ m + 1,
      ‖iteratedFDeriv ℝ i g (z, u z)‖ ≤ B) →
      eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1) u ≤ M →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (m + 1) (fun z => g (z, u z)) ≤ C := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast one_le_two.trans hp.le
  have hHalf : IsCompact (closure ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) :=
    hΩc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane (F := ℂ × V) (G := G)
    (Ω := Ω) hp m B hUc hUΩ
  exact exists_eLpNormWkp_comp_graph_le_of_comp_le hp' hHalf m B M hC

/-- **Local bound for composition with a `C^{k+1}` map on half-discs.** Let `p > 2`, let
`g : F → G` be `C^{k+1}` on an open set `W`, let `L ⊆ W` be compact and let `U` have compact
closure contained in `Ω`. There is a constant `C` such that, with `U⁺ = U ∩ {0 ≤ im}` and
`Ω⁺ = Ω ∩ {0 ≤ im}`, `‖g ∘ u‖_{W^{k+1,p}(U⁺)} ≤ C (1 + ‖u‖_{W^{k+1,p}(Ω⁺)})^{k+1}` for every `u`
continuous on `Ω⁺` with `u(Ω⁺) ⊆ L`. This is the bound that accompanies
`TauCeti.MemWkpLoc.contDiffOn_comp_succ_halfPlane`; the set `U` may meet the real axis. -/
theorem exists_eLpNormWkp_succ_comp_le_halfPlane (hp : 2 < p) (k : ℕ) {g : F → G} {W L : Set F}
    (hW : IsOpen W) (hg : ContDiffOn ℝ (k + 1) g W) (hL : IsCompact L) (hLW : L ⊆ W) {U : Set ℂ}
    (hU : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ u : ℂ → F, ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      MapsTo u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) L →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => g (u z)) ≤
        C * (1 + eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) ^ (k + 1) := by
  obtain ⟨B, hB₀, hB⟩ := hg.exists_nonneg_bound_iteratedFDeriv_of_isOpen hW hL hLW
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane (F := F) (G := G) hp k
    B.toNNReal hU hUΩ
  exact ⟨C, fun u huc huL => hC g W u hW hg huc (huL.mono_right hLW) fun z hz i hi => by
    rw [Real.coe_toNNReal B hB₀]
    exact hB i hi _ (huL hz)⟩

/-- **Local bound for composition on half-discs for `kp > 2`.** Let `1 < p` and `k p > 2`, let
`g : F → G` be `Cᵏ` on an open set `W`, let `L ⊆ W` be compact and let `U` have compact closure
contained in `Ω`. There is a constant `C` such that, with `U⁺ = U ∩ {0 ≤ im}` and
`Ω⁺ = Ω ∩ {0 ≤ im}`, `‖g ∘ u‖_{W^{k,p}(U⁺)} ≤ C (1 + ‖u‖_{W^{k,p}(Ω⁺)})^k` for every `u`
continuous on `Ω⁺` with `u(Ω⁺) ⊆ L`. This includes `p ≤ 2` for `k ≥ 2`; the set `U` may meet the
real axis. It is the case `U ↦ U ∩ {0 ≤ im}` of
`TauCeti.exists_eLpNormWkp_comp_le_of_two_lt_mul_of_shape`. -/
theorem exists_eLpNormWkp_comp_le_of_two_lt_mul_halfPlane (hp : 1 < p) {k : ℕ}
    (hkp : 2 < (k : ℝ≥0) * p) {g : F → G} {W L : Set F} (hW : IsOpen W)
    (hg : ContDiffOn ℝ k g W) (hL : IsCompact L) (hLW : L ⊆ W) {U : Set ℂ}
    (hU : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ u : ℂ → F, ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      MapsTo u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) L →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) k (fun z => g (u z)) ≤
        C * (1 + eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k u) ^ k :=
  exists_eLpNormWkp_comp_le_of_two_lt_mul_of_shape (· ∩ {z | 0 ≤ z.im})
    inter_setOf_im_nonneg_ae_eq_interior closure_inter_setOf_im_nonneg_subset
    (fun _ => inter_subset_left) hp
    (fun _ _ _ _ _ _ _ _ _ _ _ hca hcb habc _ _ hU hUΩ =>
      exists_eLpNormWkp_bilin_le_of_two_lt_add_sub_mul_halfPlane hp hca hcb habc hU hUΩ)
    hkp hW hg hL hLW hU hUΩ

/-- The bound at `p = 4/3` and `k = 2`, where `kp = 8/3 > 2` while `p < 2`: on the upper half of
the disc of radius `1/2`, up to the real axis, the `W^{2,4/3}` norm of `g ∘ u` is controlled by
the norm of `u` on the upper half of the unit disc, for `g` of class `C²`. -/
example {g : F → G} (hg : ContDiff ℝ 2 g) {L : Set F} (hL : IsCompact L) :
    ∃ C : ℝ≥0, ∀ u : ℂ → F, ContinuousOn u (Metric.ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im}) →
      MapsTo u (Metric.ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im}) L →
      eLpNormWkp (4 / 3 : ℝ≥0) (Metric.ball (0 : ℂ) (1 / 2) ∩ {z | 0 ≤ z.im}) 2
          (fun z => g (u z)) ≤
        C * (1 + eLpNormWkp (4 / 3 : ℝ≥0) (Metric.ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im}) 2 u) ^ 2 :=
  exists_eLpNormWkp_comp_le_of_two_lt_mul_halfPlane (Ω := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩)
    (by norm_num) (by norm_num) isOpen_univ (by exact_mod_cast hg.contDiffOn) hL
    (subset_univ L)
    ((isCompact_closedBall 0 (1 / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall)
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)))

end TauCeti
