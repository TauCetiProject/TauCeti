/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Sobolev.Local.Norm
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.HigherOrder.Estimate
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.HalfPlane
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Sobolev.Local.ChainRule.Bound.HalfDisc
import TauCeti.Data.ENNReal.Holder

/-!
# Uniform nonlinear Cauchy–Riemann estimates up to the real axis

For finite `p > 2`, uniform `W^{1,p}` bounds and bounds on the data through order `k` give
uniform `W^{k+1,p}` bounds on smaller sets up to the seam. The estimates apply to a family of
weak solutions for domain-dependent complex structures and inhomogeneous terms. The target
seam is the fixed space of a linear isometric involution, with which the principal coefficient
anticommutes at the seam.

The induction chooses two intermediate opens whose closures are compactly contained. The
uniform half-plane composition estimate bounds the two coefficients along the solution
graphs. The rough linear boundary estimate on the inner open then gives the next bound. The
last two theorems specialize to concentric balls and families eventually defined on a common
open target.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 (uniform estimates at a totally real boundary).
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Complex Filter Function
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Composition along the solution graphs on a smaller half-domain. -/
private theorem exists_eLpNormWkp_comp_graph_le_halfPlane {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {p : ℝ≥0} (hp : 2 < p)
    (m : ℕ) {Ω : Opens ℂ} (hΩc : IsCompact (closure (Ω : Set ℂ)))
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
  let D := eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1) (id : ℂ → ℂ)
  have hHalf : IsCompact (closure ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) :=
    hΩc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hId : MemWkpLoc p univ (m + 1) (id : ℂ → ℂ) := contDiff_id.memWkpLoc
  have hD : D ≠ ⊤ := ne_top_of_le_ne_top (hId.eLpNormWkp_ne_top_of_isCompact (subset_univ _) hHalf)
    (eLpNormWkp_mono_set subset_closure)
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane (F := ℂ × V) (G := G)
    (Ω := Ω) hp m B hUc hUΩ
  refine ⟨C * (1 + D.toNNReal + M) ^ (m + 1), fun g W u hW hg huc huW hgB hu => ?_⟩
  refine (hC g W _ hW hg (continuousOn_id.prodMk huc) huW hgB).trans ?_
  push_cast
  rw [ENNReal.coe_toNNReal hD, add_assoc]
  gcongr
  exact (eLpNormWkp_prodMk_le (f := id) hp').trans (add_le_add le_rfl hu)

/-- The rough linear estimate for the coefficients evaluated on the graph of a weak solution. -/
private theorem exists_eLpNormWkp_succ_le_of_frozen {p : ℝ≥0} (hp : 2 < p) (m : ℕ)
    {Ω : Opens ℂ} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (R : V ≃ₗᵢ[ℝ] V) (hR : Involutive R) (Cₐ Cη M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (J : ℂ → V → V →L[ℝ] V) (η : ℂ → V → V) (u : ℂ → V)
      (W : Set (ℂ × V)), IsOpen W →
      ContDiffOn ℝ 1 (fun x : ℂ × V => J x.1 x.2) W →
      (∀ z ∈ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), (z, u z) ∈ W) →
      (∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z (u z) * J z (u z) = -1) →
      IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J η u →
      (∀ s : ℝ, (s : ℂ) ∈ Ω → R (u s) = u s) →
      (∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s (u s) v) = -J s (u s) (R v)) →
      eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1) (fun z => J z (u z)) ≤ Cₐ →
      eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1) (fun z => η z (u z)) ≤ Cη →
      eLpNorm u p (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) ≤ M →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (m + 2) u ≤ C := by
  have hp' : (2 : ℝ≥0∞) < p := by exact_mod_cast hp
  let Λ : Submodule ℝ V := LinearMap.eqLocus (R : V →ₗ[ℝ] V) LinearMap.id
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_of_isWeakCRSolutionHalf_of_hasWeakFDerivOn
    (R := R) hR (Λ := Λ) hΩ (fun v hv => hv) hp
    (ENNReal.inv_add_inv_lt_one_of_two_lt hp') le_rfl (m + 1) hUc hUΩ Cₐ
  refine ⟨C * (Cη + M), fun J η u W hW hJ huW hJ2 hu huR hJR hA hf hu₀ => ?_⟩
  let A (z : ℂ) := J z (u z)
  let f (z : ℂ) := η z (u z)
  have hΛ (s : ℝ) (hs : (s : ℂ) ∈ Ω) (v : V) (hv : v ∈ Λ) : ⟪v, A s (u s)⟫_ℝ = 0 :=
    R.toLinearIsometry.inner_apply_eq_zero_of_anticomm (hJR s hs) hv (huR s hs)
  obtain ⟨DA, hDA, -, hsol⟩ := exists_isWeakCRSolutionHalf_of_isWeakCauchyRiemannOn hp'
    ENNReal.coe_ne_top hW (hJ.mono inter_subset_left) huW hΛ hu
  rw [← Opens.interior_inter_setOf_im_nonneg_eq_upperHalf] at hDA
  have hAc : ContinuousOn A ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
    hJ.continuousOn.comp (continuousOn_id.prodMk hu.continuousOn) huW
  have hAm : eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (max (m + 1) 1) A ≤ Cₐ := by
    rwa [max_eq_left (by omega)]
  have hfMem := memWkpLoc_of_eLpNormWkp_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hf)
  have hEst := hC A 0 DA u f hsol hDA hAc hJR hJ2 hAm (by simp [eLpNormWkp_zero_fun]) hfMem
  refine hEst.trans ?_
  push_cast
  exact mul_le_mul' le_rfl (add_le_add hf hu₀)

/-- Choose the intermediate open, then raise a given bound there by one Sobolev order.
The domain and bound can be chosen before the coefficient and solution maps. -/
private theorem exists_eLpNormWkp_add_two_le_halfPlane {p : ℝ≥0} (hp : 2 < p) (m : ℕ) {Ω : Opens ℂ}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (R : V ≃ₗᵢ[ℝ] V) (hR : Involutive R)
    (B : ℝ≥0) {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ V₁ : Opens ℂ, IsCompact (closure (V₁ : Set ℂ)) ∧ closure (V₁ : Set ℂ) ⊆ Ω ∧
      ∀ M : ℝ≥0, ∃ C : ℝ≥0, ∀ (J : ℂ → V → V →L[ℝ] V) (η : ℂ → V → V) (u : ℂ → V)
        (W : Set (ℂ × V)), IsOpen W →
        ContDiffOn ℝ (m + 1 : ℕ) (fun x : ℂ × V => J x.1 x.2) W →
        ContDiffOn ℝ (m + 1 : ℕ) (fun x : ℂ × V => η x.1 x.2) W →
        (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, (z, u z) ∈ W) →
        (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ i ≤ m + 1,
          ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J x.1 x.2) (z, u z)‖ ≤ B) →
        (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ i ≤ m + 1,
          ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η x.1 x.2) (z, u z)‖ ≤ B) →
        (∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z (u z) * J z (u z) = -1) →
        IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J η u →
        (∀ s : ℝ, (s : ℂ) ∈ Ω → R (u s) = u s) →
        (∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s (u s) v) = -J s (u s) (R v)) →
        eLpNormWkp p ((V₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1) u ≤ M →
        eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (m + 2) u ≤ C := by
  obtain ⟨V₁, hV₁conj, hUV₁, hV₁Ω, hV₁c⟩ :=
    exists_mapsTo_conj_between_and_isCompact_closure hUc hΩ hUΩ
  obtain ⟨V₂, hV₂conj, hUV₂, hV₂V₁, hV₂c⟩ :=
    exists_mapsTo_conj_between_and_isCompact_closure hUc hV₁conj hUV₁
  have hV₁le : (V₁ : Set ℂ) ⊆ Ω := subset_closure.trans hV₁Ω
  have hV₂le : (V₂ : Set ℂ) ⊆ V₁ := subset_closure.trans hV₂V₁
  have h₁ : ((V₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) ⊆ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
    inter_subset_inter_left _ hV₁le
  have h₂ : ((V₂ : Set ℂ) ∩ {z | 0 ≤ z.im}) ⊆ ((V₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
    inter_subset_inter_left _ hV₂le
  refine ⟨V₁, hV₁c, hV₁Ω, fun M => ?_⟩
  obtain ⟨Cₐ, hCₐ⟩ := exists_eLpNormWkp_comp_graph_le_halfPlane (V := V) (G := V →L[ℝ] V)
    hp m hV₁c hV₂c hV₂V₁ B M
  obtain ⟨Cη, hCη⟩ := exists_eLpNormWkp_comp_graph_le_halfPlane (V := V) (G := V)
    hp m hV₁c hV₂c hV₂V₁ B M
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_of_frozen hp m hV₂conj hUc hUV₂ R hR Cₐ Cη M
  refine ⟨C, fun J η u W hW hJ hη hg hBJ hBη hJ2 hu huR hJR hM => ?_⟩
  have huc : ContinuousOn u ((V₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) := hu.continuousOn.mono h₁
  have hg' (z : ℂ) (hz : z ∈ (V₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) := hg z (h₁ hz)
  have hJ1 : ContDiffOn ℝ 1 (fun x : ℂ × V => J x.1 x.2) W :=
    hJ.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))
  exact hC J η u W hW hJ1 (fun z hz => hg' z (h₂ hz))
    (ae_restrict_of_ae_restrict_of_subset (h₂.trans h₁) hJ2) (hu.mono (h₂.trans h₁))
    (fun s hs => huR s (hV₁le (hV₂le hs))) (fun s hs => hJR s (hV₁le (hV₂le hs)))
    (hCₐ _ W u hW hJ huc hg' (fun z hz => hBJ z (h₁ hz)) hM)
    (hCη _ W u hW hη huc hg' (fun z hz => hBη z (h₁ hz)) hM)
    (eLpNorm_le_eLpNormWkp.trans ((eLpNormWkp_mono_set h₂).trans hM))

/-- **Uniform nonlinear estimates up to the real axis.** Let `Ω` be invariant under conjugation
and let `U` have compact closure in `Ω`. For finite `p > 2`, one bound for the
`W^{k+1,p}(U ∩ {0 ≤ im})` norm works for all weak solutions with `W¹,p` bound `M₀` and data
derivatives of orders `0, …, k` bounded by `B` along their graphs. The solutions are fixed by
`R` at the seam, where the principal coefficient anticommutes with `R`. -/
theorem exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn_halfPlane
    {p : ℝ≥0} (hp : 2 < p) (k : ℕ) {Ω : Opens ℂ}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (R : V ≃ₗᵢ[ℝ] V) (hR : Involutive R) (B M₀ : ℝ≥0)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ M : ℝ≥0, ∀ (J : ℂ → V → V →L[ℝ] V) (η : ℂ → V → V) (u : ℂ → V)
      (W : Set (ℂ × V)), IsOpen W →
      ContDiffOn ℝ k (fun x : ℂ × V => J x.1 x.2) W →
      ContDiffOn ℝ k (fun x : ℂ × V => η x.1 x.2) W →
      (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, (z, u z) ∈ W) →
      (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J x.1 x.2) (z, u z)‖ ≤ B) →
      (∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η x.1 x.2) (z, u z)‖ ≤ B) →
      (∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z (u z) * J z (u z) = -1) →
      IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J η u →
      (∀ s : ℝ, (s : ℂ) ∈ Ω → R (u s) = u s) →
      (∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s (u s) v) = -J s (u s) (R v)) →
      eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u ≤ M₀ →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (k + 1) u ≤ M := by
  induction k generalizing U with
  | zero =>
    refine ⟨M₀, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBase => ?_⟩
    exact (eLpNormWkp_mono_set (inter_subset_inter_left _
      (subset_closure.trans hUΩ))).trans hBase
  | succ m ih =>
    obtain ⟨V₁, hV₁c, hV₁Ω, hStep⟩ :=
      exists_eLpNormWkp_add_two_le_halfPlane hp m hΩ R hR B hUc hUΩ
    obtain ⟨M, hM⟩ := ih hV₁c hV₁Ω
    obtain ⟨C, hC⟩ := hStep M
    refine ⟨C, fun J η u W hW hJ hη hg hBJ hBη hJ2 hu huR hJR hBase => ?_⟩
    have hm : (m : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
    exact hC J η u W hW hJ hη hg hBJ hBη hJ2 hu huR hJR
      (hM J η u W hW (hJ.of_le hm) (hη.of_le hm) hg
        (fun z hz i hi => hBJ z hz i (hi.trans (Nat.le_succ m)))
        (fun z hz i hi => hBη z hz i (hi.trans (Nat.le_succ m))) hJ2 hu huR hJR hBase)

/-- Uniform finite-order Sobolev estimates on the closed upper half of a smaller ball.
The centre lies on the real axis and the larger ball contains the closed smaller ball. For
`2 < p < ∞`, one bound on the data through order `ℓ - 1` gives a common `W^{ℓ,p}` bound and
native local Sobolev membership on the closed half-ball. -/
theorem exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_closedHalfBall
    {p : ℝ≥0∞} (hp : 2 < p) (hpfin : p ≠ ⊤) (ℓ : ℕ)
    (x : ℝ) {radius r : ℝ} (hr : r < radius) (R : V ≃ₗᵢ[ℝ] V) (hR : Involutive R)
    {W : Set (ℂ × V)} (hW : IsOpen W) (B M₀ : ℝ≥0)
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiffOn ℝ (ℓ - 1 : ℕ) (fun x : ℂ × V => J n x.1 x.2) W)
    (hη : ∀ n, ContDiffOn ℝ (ℓ - 1 : ℕ) (fun x : ℂ × V => η n x.1 x.2) W)
    (hg : ∀ n z, z ∈ ball (x : ℂ) radius ∩ {z | 0 ≤ z.im} → (z, u n z) ∈ W)
    (hBJ : ∀ n z, z ∈ ball (x : ℂ) radius ∩ {z | 0 ≤ z.im} → ∀ i ≤ ℓ - 1,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) (z, u n z)‖ ≤ B)
    (hBη : ∀ n z, z ∈ ball (x : ℂ) radius ∩ {z | 0 ≤ z.im} → ∀ i ≤ ℓ - 1,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) (z, u n z)‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict (ball (x : ℂ) radius ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p (ball (x : ℂ) radius ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n (s : ℝ), (s : ℂ) ∈ ball (x : ℂ) radius → R (u n s) = u n s)
    (hJR : ∀ n (s : ℝ), (s : ℂ) ∈ ball (x : ℂ) radius → ∀ v,
      R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hBase : ∀ n, eLpNormWkp p (ball (x : ℂ) radius ∩ {z | 0 ≤ z.im}) 1 (u n) ≤ M₀) :
    ∃ M : ℝ≥0, ∀ n,
      MemWkpLoc p (closedBall (x : ℂ) r ∩ {z | 0 ≤ z.im}) ℓ (u n) ∧
      eLpNormWkp p (closedBall (x : ℂ) r ∩ {z | 0 ≤ z.im}) ℓ (u n) ≤ M := by
  lift p to ℝ≥0 using hpfin
  have hp' : 2 < p := by exact_mod_cast hp
  let Ω : Opens ℂ := ⟨ball (x : ℂ) radius, isOpen_ball⟩
  have hΩ : MapsTo (starRingEnd ℂ) Ω Ω := fun _ hz => conj_mem_ball_of_im_eq_zero (by simp) hz
  have hc : IsCompact (closure (closedBall (x : ℂ) r)) := by
    rw [isClosed_closedBall.closure_eq]
    exact isCompact_closedBall _ _
  have hsub : closure (closedBall (x : ℂ) r) ⊆ Ω := by
    rw [isClosed_closedBall.closure_eq]
    exact closedBall_subset_ball hr
  obtain ⟨M, hM⟩ := exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn_halfPlane hp' (ℓ - 1)
    hΩ R hR B M₀ hc hsub
  refine ⟨M, fun n => ?_⟩
  have hn := hM (J n) (η n) (u n) W hW (hJ n) (hη n) (hg n) (hBJ n) (hBη n)
    (hJ2 n) (hu n) (huR n) (hJR n) (hBase n)
  have h := (eLpNormWkp_mono_order (show ℓ ≤ ℓ - 1 + 1 by omega)).trans hn
  exact ⟨memWkpLoc_of_eLpNormWkp_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top h), h⟩

/-- For a family eventually satisfying the uniform weak boundary hypotheses on one open
`T`, choose a single positive radius at the real point `x ∈ T`. The closed upper half of that
ball is contained in the input region, and one `W^{ℓ,p}` bound applies throughout the tail. -/
theorem exists_pos_eventually_eLpNormWkp_le_of_isWeakCauchyRiemannOn_closedHalfBall
    {p : ℝ≥0∞} (hp : 2 < p) (hpfin : p ≠ ⊤) (ℓ : ℕ)
    {T : Set ℂ} (hT : IsOpen T) {x : ℝ} (hx : (x : ℂ) ∈ T)
    (R : V ≃ₗᵢ[ℝ] V) (hR : Involutive R)
    {W : Set (ℂ × V)} (hW : IsOpen W) (B M₀ : ℝ≥0)
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hFamily : ∀ᶠ n in atTop,
      ContDiffOn ℝ (ℓ - 1 : ℕ) (fun x : ℂ × V => J n x.1 x.2) W ∧
      ContDiffOn ℝ (ℓ - 1 : ℕ) (fun x : ℂ × V => η n x.1 x.2) W ∧
      (∀ z ∈ (T ∩ {z | 0 ≤ z.im}), (z, u n z) ∈ W) ∧
      (∀ z ∈ (T ∩ {z | 0 ≤ z.im}), ∀ i ≤ ℓ - 1,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) (z, u n z)‖ ≤ B) ∧
      (∀ z ∈ (T ∩ {z | 0 ≤ z.im}), ∀ i ≤ ℓ - 1,
        ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) (z, u n z)‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict (T ∩ {z | 0 ≤ z.im}), J n z (u n z) * J n z (u n z) = -1) ∧
      IsWeakCauchyRiemannOn p (T ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n) ∧
      (∀ s : ℝ, (s : ℂ) ∈ T → R (u n s) = u n s) ∧
      (∀ s : ℝ, (s : ℂ) ∈ T → ∀ v, R (J n s (u n s) v) = -J n s (u n s) (R v)) ∧
      eLpNormWkp p (T ∩ {z | 0 ≤ z.im}) 1 (u n) ≤ M₀) :
    ∃ r > 0, closedBall (x : ℂ) r ⊆ T ∧ ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      MemWkpLoc p (closedBall (x : ℂ) r ∩ {z | 0 ≤ z.im}) ℓ (u n) ∧
      eLpNormWkp p (closedBall (x : ℂ) r ∩ {z | 0 ≤ z.im}) ℓ (u n) ≤ M := by
  obtain ⟨radius, hradius, hb⟩ := Metric.mem_nhds_iff.1 (hT.mem_nhds hx)
  let r := radius / 2
  have hr : 0 < r := half_pos hradius
  have hrr : r < radius := half_lt_self hradius
  have hHalf : (ball (x : ℂ) radius ∩ {z | 0 ≤ z.im}) ⊆ (T ∩ {z | 0 ≤ z.im}) :=
    inter_subset_inter_left _ hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 hFamily
  have ht := fun n : ℕ => hN (N + n) (Nat.le_add_right N n)
  simp only [forall_and] at ht
  obtain ⟨hJ, hη, hg, hBJ, hBη, hJ2, hu, huR, hJR, hBase⟩ := ht
  obtain ⟨M, hM⟩ := exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_closedHalfBall hp hpfin ℓ
    x hrr R hR hW B M₀ (J := fun n => J (N + n)) (η := fun n => η (N + n)) (u := fun n => u (N + n))
    hJ hη
    (fun n z hz => hg n z (hHalf hz))
    (fun n z hz => hBJ n z (hHalf hz))
    (fun n z hz => hBη n z (hHalf hz))
    (fun n => ae_restrict_of_ae_restrict_of_subset hHalf (hJ2 n))
    (fun n => (hu n).mono hHalf)
    (fun n s hs => huR n s (hb hs))
    (fun n s hs => hJR n s (hb hs))
    (fun n => (eLpNormWkp_mono_set hHalf).trans (hBase n))
  refine ⟨r, hr, (closedBall_subset_ball hrr).trans hb, M, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hM m

end TauCeti
