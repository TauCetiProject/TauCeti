/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.LinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.Wkp.HolderRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Hölder derivatives up to the boundary

Let `Ω` be a bounded open subset of a finite-dimensional real inner product space of dimension
`n`, whose image under a linear isometry onto the model space `WithLp 2 (ℝ × E)` is a Lipschitz
domain, and let `n < p < ∞`. Every `u ∈ W^{j+1,p}(Ω)` agrees almost everywhere on `Ω` with a
function `g` that is `Cʲ` on `Ω` and whose derivatives of every order `i ≤ j` are bounded and
Hölder of exponent `1 - n/p` on `Ω`, with bounds linear in the norm of `u`. Since they are
uniformly continuous, all these derivatives extend continuously to `closure Ω`. In the plane this
is the `C^{j,1-2/p}` regularity up to the boundary of members of `W^{j+1,p}` with `p > 2`, on
discs and half-discs (`TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Planar`).

## Method

Each derivative is controlled by Morrey's embedding at exponent `q = p`, which applies to
`W^{k+1,p}(Ω)` for every `k`. This gives the exponent `1 - n/p` at every order, which the Hölder
embedding `W^{k,p} → C^{0,1-n/(k p)}` would not. The induction on `j` uses only the existence of
these embeddings, and is the domain-independent
`TauCeti.Wkp.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_forall_holderSpaceL`
(`TauCeti.Analysis.Sobolev.Wkp.HolderRepresentative`).

## Main declarations

* `TauCeti.Wkp.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_isLipschitzDomainWith_image`:
  `W^{j+1,p}(Ω) ⊆ C^{j,1-n/p}` for `n < p`, on isometric copies of bounded Lipschitz domains.
* `TauCeti.Wkp.contDiffOn_of_value_ae_eq_of_isLipschitzDomainWith_image`: hence every
  representative of `u ∈ W^{j+1,p}(Ω)` that is continuous on `Ω` is `Cʲ` there.
* `TauCeti.Wkp.contDiffOn_of_forall_exists_value_ae_eq`: the interior form, on balls, for a
  continuous function that lies in `W^{j+1,p}` near each point of an open set, with no regularity
  of its boundary.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12, Part II.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Theorem B.1.11.
-/

public section

noncomputable section

namespace TauCeti

open Bornology MeasureTheory Module TopologicalSpace
open scoped ENNReal NNReal ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

namespace Wkp

/-- **Hölder derivatives up to the boundary of a Lipschitz domain.** Let
`e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)` be a linear isometry and `Ω ⊆ F` a bounded open set of dimension
`n` whose image `e '' Ω` is a Lipschitz domain, and let `n < p < ∞`. There is a constant `K` such
that every `u ∈ W^{j+1,p}(Ω)` agrees almost everywhere on `Ω` with a function `g` that is `Cʲ` on
`Ω`, and whose derivatives of order `i ≤ j` are bounded by `K ‖u‖` and Hölder of exponent
`1 - n/p` with constant `K ‖u‖` on `Ω`. In particular they extend continuously to `closure Ω`. -/
theorem exists_contDiffOn_holderOnWith_iteratedFDeriv_of_isLipschitzDomainWith_image
    {L : ℝ≥0} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E))
    {Ω : Opens F} (hΩ : (e '' (Ω : Set F)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set F))
    (hp : (finrank ℝ F : ℝ≥0) < p) (j : ℕ) :
    ∃ K : ℝ≥0, ∀ u : Wkp volume Ω p (j + 1), ∃ g : F → ℝ, ContDiffOn ℝ j g Ω ∧
      (value (j + 1) u : F → ℝ) =ᵐ[volume.restrict Ω] g ∧ ∀ i ≤ j,
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ i g x‖ ≤ K * ‖u‖) ∧
          HolderOnWith (K * ‖u‖₊) (1 - finrank ℝ F / p) (iteratedFDeriv ℝ i g) Ω :=
  exists_contDiffOn_holderOnWith_iteratedFDeriv_of_forall_holderSpaceL
    (tsub_pos_of_lt ((div_lt_one (pos_of_gt hp)).2 hp))
    (fun k => exists_morreyEmbeddingL_of_isLipschitzDomainWith_image e hΩ hb k hp le_self_add
      le_rfl) j

/-- **Continuous representatives are `Cʲ`.** Let `e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)` be a linear
isometry and `Ω ⊆ F` a bounded open set of dimension `n` whose image `e '' Ω` is a Lipschitz
domain, and let `n < p < ∞`. If the value of `u ∈ W^{j+1,p}(Ω)` agrees almost everywhere on `Ω`
with a function `g` continuous on `Ω`, then `g` is `Cʲ` on `Ω`. -/
theorem contDiffOn_of_value_ae_eq_of_isLipschitzDomainWith_image {L : ℝ≥0} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) {Ω : Opens F}
    (hΩ : (e '' (Ω : Set F)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set F))
    (hp : (finrank ℝ F : ℝ≥0) < p) {j : ℕ} (u : Wkp volume Ω p (j + 1)) {g : F → ℝ}
    (hg : ContinuousOn g Ω) (hug : (value (j + 1) u : F → ℝ) =ᵐ[volume.restrict Ω] g) :
    ContDiffOn ℝ j g Ω := by
  obtain ⟨K, hK⟩ := exists_contDiffOn_holderOnWith_iteratedFDeriv_of_isLipschitzDomainWith_image
    e hΩ hb hp j
  obtain ⟨g', hg', hug', -⟩ := hK u
  exact hg'.congr (Measure.eqOn_open_of_ae_eq (hug.symm.trans hug') Ω.isOpen hg
    hg'.continuousOn)

/-- **Continuous representatives of local Sobolev functions are `Cʲ`.** Let `F` be a real inner
product space of dimension `n`, linearly isometric to the model space `WithLp 2 (ℝ × E)`, and let
`n < p < ∞`. Let `g` be continuous on a set `s`, and suppose that every point of `s` has an open
neighbourhood `V ⊆ s` on which `g` agrees almost everywhere with the value of some
`v ∈ W^{j+1,p}(V)`. Then `g` is `Cʲ` on `s`. -/
theorem contDiffOn_of_forall_exists_value_ae_eq {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (hp : (finrank ℝ F : ℝ≥0) < p) {j : ℕ} {s : Set F}
    {g : F → ℝ} (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, ∃ V : Opens F, x ∈ V ∧ (V : Set F) ⊆ s ∧ ∃ v : Wkp volume V p (j + 1),
      (value (j + 1) v : F → ℝ) =ᵐ[volume.restrict V] g) :
    ContDiffOn ℝ j g s := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  obtain ⟨V, hxV, hVs, v, hv⟩ := h x hx
  -- On a ball `B ⊆ V` about `x`, whose image under `e` is a ball and so a Lipschitz domain, `g`
  -- agrees almost everywhere with the value of the restriction of `v`.
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 V.isOpen x hxV
  let B : Opens F := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  have hBV : B ≤ V := hrV
  have hB : (e '' (B : Set F)).IsLipschitzDomainWith 1 := by
    simpa only [B, Opens.coe_mk, e.image_ball] using isLipschitzDomainWith_ball (e x) hr one_pos
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  exact (contDiffOn_of_value_ae_eq_of_isLipschitzDomainWith_image e hB Metric.isBounded_ball hp
    (restrictL hBV (j + 1) v) (hg.mono (hrV.trans hVs)) ((value_restrictL_ae hBV (j + 1) v).trans
      (ae_restrict_of_ae_restrict_of_subset hrV hv))).mono Set.inter_subset_right

end Wkp

end TauCeti
