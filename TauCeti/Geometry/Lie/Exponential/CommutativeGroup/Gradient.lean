/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Calculus.ContDiff.Gluing
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.SimplyConnected

/-!
# Exponentials of gradients on the dual of the Lie algebra

Let `G` be a connected commutative finite-dimensional real Lie group with Lie algebra `𝔤`. A
function `F` on an open set of the dual `𝔤*` has a gradient `k : 𝔤* → 𝔤`, with
`dF_c = (b ↦ b (k c))`. Suppose that smooth gradients are given near the points of a subset of
`𝔤*`, and that their exponentials agree on the overlaps. Is there one smooth gradient with these
exponentials? Two of the local gradients differ on a connected overlap by a constant in the kernel
of `exp`, and their potentials by an affine function. This file shows that the local gradients can
be corrected by such constants to a single one in two cases.

* The subset is an open star-convex set `U` (`TauCeti.exists_hasFDerivAt_eqOn_mulInvariantExp`).
  The exponentials form a continuous map `θ : U → G`. Since `U` is simply connected, `θ` lifts
  through the covering map `exp` to a continuous `k`.
  Near each point `k` differs from a smooth gradient by a constant, so its derivative is symmetric
  and `k` is a gradient on `U` by the Poincaré lemma.
* The subset is `W ∩ Δ` for an open set `W` and a closed convex set `Δ` in the closure of its
  interior, such that `W ∩ interior Δ` is star-convex
  (`TauCeti.exists_hasFDerivAt_eqOn_mulInvariantExp_of_convex`). The points of `W ∩ Δ` may lie on
  the boundary of `Δ`, and the local gradients are defined on open sets of `𝔤*`. The first case
  gives a gradient over the interior points, and the local potentials, normalised to agree with its
  potential there, glue to a smooth function on `W`.

The second case applies to toric manifolds and orbifolds with moment map `μ` and moment polytope
`Δ`, where the maps `x ↦ exp (k (μ x)) • x` for a gradient `k` are automorphisms.

## Main results

* `TauCeti.exists_eqOn_add_of_eqOn_mulInvariantExp`: two continuous maps to `𝔤` with the same
  exponential on a preconnected set differ there by a constant in the kernel of `exp`.
* `TauCeti.exists_hasFDerivAt_eqOn_mulInvariantExp`: a map which is locally the exponential of a
  smooth gradient on an open star-convex set is the exponential of one smooth gradient.
* `TauCeti.exists_hasFDerivAt_eqOn_mulInvariantExp_of_convex`: smooth gradients near the points of
  the part of a closed convex set in an open set, with the same exponentials, combine into one.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7
  (the sheaf of automorphisms over the moment polytope has no higher cohomology).
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339 (the case of manifolds).
-/

public section

noncomputable section

namespace TauCeti

open Filter Function NormedSpace Set Topology
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [IsMulCommutative G] [PreconnectedSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Lifts through the exponential are unique up to a period.** Two maps `k` and `k'` into the Lie
algebra of a connected commutative Lie group which are continuous on a preconnected set `S`, and
have the same exponential there, differ on `S` by a constant `d` with `exp d = 1`. -/
theorem exists_eqOn_add_of_eqOn_mulInvariantExp {Z : Type*} [TopologicalSpace Z] {S : Set Z}
    (hS : IsPreconnected S) {k k' : Z → E} (hk : ContinuousOn k S) (hk' : ContinuousOn k' S)
    (h : ∀ z ∈ S, mulInvariantExp (I := I) (G := G) (k z : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (k' z : GroupLieAlgebra I G)) :
    ∃ d : E, mulInvariantExp (I := I) (G := G) (d : GroupLieAlgebra I G) = 1 ∧
      EqOn k (fun z ↦ k' z + d) S := by
  have hadd (v w : E) : mulInvariantExp (I := I) (G := G) ((v + w : E) : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) *
        mulInvariantExp (I := I) (G := G) (w : GroupLieAlgebra I G) :=
    GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) v w
  have h0 : mulInvariantExp (I := I) (G := G) ((0 : E) : GroupLieAlgebra I G) = 1 :=
    mulInvariantExp_zero (I := I) (G := G)
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, h0, eqOn_empty _ _⟩
  have hd : mulInvariantExp (I := I) (G := G) ((k z₀ - k' z₀ : E) : GroupLieAlgebra I G) = 1 := by
    rw [sub_eq_add_neg, hadd, h z₀ hz₀, ← hadd, add_neg_cancel, h0]
  refine ⟨k z₀ - k' z₀, hd,
    (isCoveringMap_mulInvariantExp (I := I) (G := G)).eqOn_of_comp_eqOn hS hk
      (hk'.add continuousOn_const) (fun z hz ↦ ?_) hz₀ (by simp)⟩
  simp only [comp_apply, hadd, hd, mul_one, h z hz]

/-- A smooth map into `𝔤` is smooth as a map into `𝔤**`. -/
private theorem contDiffOn_inclusionInDoubleDual_comp {V : Set (StrongDual ℝ E)}
    {k : StrongDual ℝ E → E} (hk : ContDiffOn ℝ ∞ k V) :
    ContDiffOn ℝ ∞ (fun c ↦ inclusionInDoubleDual ℝ E (k c)) V :=
  -- Test the evaluations: `c ↦ b (k c)` is smooth for every covector `b`.
  contDiffOn_clm_apply.2 fun b ↦ by
    simpa [Function.comp_def] using b.contDiff.comp_contDiffOn hk

omit [FiniteDimensional ℝ E] in
/-- Shifting a gradient `k = ∇F` by a constant `d` gives the gradient of `F + (c ↦ c d)`. -/
private theorem hasFDerivAt_add_inclusionInDoubleDual {k : StrongDual ℝ E → E}
    {F : StrongDual ℝ E → ℝ} {c : StrongDual ℝ E}
    (hF : HasFDerivAt F (inclusionInDoubleDual ℝ E (k c)) c) (d : E) :
    HasFDerivAt (fun c ↦ F c + inclusionInDoubleDual ℝ E d c)
      (inclusionInDoubleDual ℝ E (k c + d)) c := by
  rw [map_add]
  exact hF.add (inclusionInDoubleDual ℝ E d).hasFDerivAt

/-- **Continuous lifts of the exponential of a gradient are gradients.** Let `k` be continuous on a
neighbourhood of `c₁`, and near `c₁` let `exp ∘ k = exp ∘ k₁` for a smooth gradient `k₁`. Then `k`
is smooth at `c₁` with symmetric derivative, read in `𝔤**`. -/
private theorem contDiffAt_and_fderiv_symmetric_of_eventually {k k₁ : StrongDual ℝ E → E}
    {F₁ : StrongDual ℝ E → ℝ} {c₁ : StrongDual ℝ E} (hk : ∀ᶠ c in 𝓝 c₁, ContinuousAt k c)
    (hk₁ : ∀ᶠ c in 𝓝 c₁, ContDiffAt ℝ ∞ k₁ c ∧
      HasFDerivAt F₁ (inclusionInDoubleDual ℝ E (k₁ c)) c ∧
      mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) =
        mulInvariantExp (I := I) (G := G) (k₁ c : GroupLieAlgebra I G)) :
    ContDiffAt ℝ ∞ k c₁ ∧ ∀ v w : StrongDual ℝ E,
      fderiv ℝ (fun c ↦ inclusionInDoubleDual ℝ E (k c)) c₁ v w =
        fderiv ℝ (fun c ↦ inclusionInDoubleDual ℝ E (k c)) c₁ w v := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hk.and hk₁)
  -- Near `c₁`, `k = k₁ + d` for a constant `d`.
  obtain ⟨d, -, hd⟩ := exists_eqOn_add_of_eqOn_mulInvariantExp (I := I) (G := G)
    (convex_ball c₁ ε).isPreconnected (fun c hc ↦ (hball hc).1.continuousWithinAt)
    (fun c hc ↦ (hball hc).2.1.continuousAt.continuousWithinAt) fun c hc ↦ (hball hc).2.2.2
  have hnhds := Metric.ball_mem_nhds c₁ hε
  have hkc : ContDiffAt ℝ ∞ k c₁ :=
    (hk₁.self_of_nhds.1.add contDiffAt_const).congr_of_eventuallyEq (hd.eventuallyEq_of_mem hnhds)
  refine ⟨hkc, second_derivative_symmetric_of_eventually_of_real
    (f := fun c ↦ F₁ c + inclusionInDoubleDual ℝ E d c) (eventually_of_mem hnhds fun c hc ↦ ?_)
    (((inclusionInDoubleDual ℝ E).differentiableAt.comp c₁
      (hkc.differentiableAt (by simp))).hasFDerivAt)⟩
  simpa only [comp_apply, hd hc] using hasFDerivAt_add_inclusionInDoubleDual (hball hc).2.2.1 d

/-- **Maps which are locally exponentials of gradients, on a star-convex set.** Let `G` be a
connected commutative Lie group with Lie algebra `𝔤`, `U` an open star-convex set of `𝔤*`, and
`θ : 𝔤* → G` a map which near every point of `U` is `exp ∘ k₁` for a smooth `k₁` which is the
gradient of a function `F₁`, that is, `(dF₁)_c = (b ↦ b (k₁ c))`. Then `θ = exp ∘ k` on `U` for one
smooth `k` which is the gradient of a smooth function `F` on `U`. -/
theorem exists_hasFDerivAt_eqOn_mulInvariantExp {U : Set (StrongDual ℝ E)} (hU : IsOpen U)
    {c₀ : StrongDual ℝ E} (hUc : StarConvex ℝ c₀ U) {θ : StrongDual ℝ E → G}
    (hθ : ∀ c₁ ∈ U, ∃ (k₁ : StrongDual ℝ E → E) (F₁ : StrongDual ℝ E → ℝ), ∀ᶠ c in 𝓝 c₁,
      ContDiffAt ℝ ∞ k₁ c ∧ HasFDerivAt F₁ (inclusionInDoubleDual ℝ E (k₁ c)) c ∧
      θ c = mulInvariantExp (I := I) (G := G) (k₁ c : GroupLieAlgebra I G)) :
    ∃ (k : StrongDual ℝ E → E) (F : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k U ∧
      ContDiffOn ℝ ∞ F U ∧ (∀ c ∈ U, HasFDerivAt F (inclusionInDoubleDual ℝ E (k c)) c) ∧
      ∀ c ∈ U, θ c = mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, contDiffOn_empty, contDiffOn_empty, by simp, by simp⟩
  -- `θ` is continuous on the simply connected set `U`, so it lifts through the exponential.
  have hexp := (isCoveringMap_mulInvariantExp (I := I) (G := G)).continuous
  have hθc : ContinuousOn θ U := fun c hc ↦ by
    obtain ⟨k₁, F₁, hk₁⟩ := hθ c hc
    exact ((hexp.continuousAt.comp hk₁.self_of_nhds.1.continuousAt).congr
      (hk₁.mono fun _ h ↦ h.2.2.symm)).continuousWithinAt
  have : ContractibleSpace U := hUc.contractibleSpace hne
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨k₀, hk₀c, hk₀⟩ :=
    exists_continuous_mulInvariantExp_eq (I := I) (G := G) (f := U.domRestrict θ) hθc.domRestrict
  classical
  set k : StrongDual ℝ E → E := fun c ↦ if hc : c ∈ U then k₀ ⟨c, hc⟩ else 0
  have hkU (c : StrongDual ℝ E) (hc : c ∈ U) : k c = k₀ ⟨c, hc⟩ := dite_eq_left hc
  have hθk (c : StrongDual ℝ E) (hc : c ∈ U) :
      θ c = mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) := by
    rw [hkU c hc, hk₀, domRestrict_apply]
  have hkc : ContinuousOn k U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hk₀c.congr fun c ↦ (hkU c c.property).symm
  -- Near each point of `U` it differs from a smooth gradient by a constant.
  have hksmooth (c₁ : StrongDual ℝ E) (hc₁ : c₁ ∈ U) : ContDiffAt ℝ ∞ k c₁ ∧
      ∀ v w : StrongDual ℝ E, fderiv ℝ (fun c ↦ inclusionInDoubleDual ℝ E (k c)) c₁ v w =
        fderiv ℝ (fun c ↦ inclusionInDoubleDual ℝ E (k c)) c₁ w v := by
    obtain ⟨k₁, F₁, hk₁⟩ := hθ c₁ hc₁
    exact contDiffAt_and_fderiv_symmetric_of_eventually (I := I) (G := G)
      ((hU.eventually_mem hc₁).mono fun c hc ↦ hkc.continuousAt (hU.mem_nhds hc))
      ((hk₁.and (hU.eventually_mem hc₁)).mono fun c ⟨hc, hcU⟩ ↦
        ⟨hc.1, hc.2.1, (hθk c hcU).symm.trans hc.2.2⟩)
  have hkU' : ContDiffOn ℝ ∞ k U := fun c hc ↦ (hksmooth c hc).1.contDiffWithinAt
  -- On the star-convex set `U`, the symmetric map `k` is the gradient of a smooth function `F`.
  obtain ⟨F, hF, hdF⟩ := hUc.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric hU
    (r := ⊤) le_top (contDiffOn_inclusionInDoubleDual_comp hkU') fun c hc v w ↦
      (hksmooth c hc).2 v w
  exact ⟨k, F, hkU', hF.of_le le_self_add, hdF, hθk⟩

/-- A function on an open set of `𝔤*` with a smooth gradient is smooth. -/
private theorem contDiffOn_of_forall_hasFDerivAt {V : Set (StrongDual ℝ E)} (hV : IsOpen V)
    {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ} (hk : ContDiffOn ℝ ∞ k V)
    (hF : ∀ c ∈ V, HasFDerivAt F (inclusionInDoubleDual ℝ E (k c)) c) : ContDiffOn ℝ ∞ F V :=
  (contDiffOn_infty_iff_fderiv_of_isOpen hV).2
    ⟨fun c hc ↦ (hF c hc).differentiableAt.differentiableWithinAt,
      (contDiffOn_inclusionInDoubleDual_comp hk).congr fun c hc ↦ (hF c hc).fderiv⟩

/-- If the exponentials of two maps agree at the interior points of `Δ` in an open set `V`, and
`Δ` lies in the closure of its interior, then they agree on `V ∩ Δ`. -/
private theorem eqOn_mulInvariantExp_of_eqOn_interior {Δ V : Set (StrongDual ℝ E)}
    (hΔ : Δ ⊆ closure (interior Δ)) (hV : IsOpen V) {k k' : StrongDual ℝ E → E}
    (hk : ContinuousOn k V) (hk' : ContinuousOn k' V)
    (h : ∀ c ∈ V ∩ interior Δ, mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (k' c : GroupLieAlgebra I G)) :
    ∀ c ∈ V ∩ Δ, mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (k' c : GroupLieAlgebra I G) := by
  have hexp := (isCoveringMap_mulInvariantExp (I := I) (G := G)).continuous
  exact EqOn.of_subset_closure h (hexp.comp_continuousOn (hk.mono inter_subset_left))
    (hexp.comp_continuousOn (hk'.mono inter_subset_left))
    (inter_subset_inter_right _ interior_subset) fun z hz ↦ hV.inter_closure ⟨hz.1, hΔ hz.2⟩

/-- **Normalising a local potential.** Let `S ⊆ V` be open sets of `𝔤*`, with `S` preconnected, let
`k = ∇F` be a smooth gradient on `V` and `k₀ = ∇F₀` a continuous gradient on `S` with the same
exponential there. Then on `V` some gradient `k' = ∇F'` has the exponential of `k`, with `F' = F₀`
on `S`. -/
private theorem exists_hasFDerivAt_eqOn_of_eqOn_mulInvariantExp {S V : Set (StrongDual ℝ E)}
    (hS : IsOpen S) (hSc : IsPreconnected S) (hV : IsOpen V) (hSV : S ⊆ V)
    {k₀ k : StrongDual ℝ E → E} {F₀ F : StrongDual ℝ E → ℝ} (hk₀ : ContinuousOn k₀ S)
    (hF₀ : ∀ c ∈ S, HasFDerivAt F₀ (inclusionInDoubleDual ℝ E (k₀ c)) c)
    (hk : ContDiffOn ℝ ∞ k V)
    (hdF : ∀ c ∈ V, HasFDerivAt F (inclusionInDoubleDual ℝ E (k c)) c)
    (h : ∀ c ∈ S, mulInvariantExp (I := I) (G := G) (k₀ c : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G)) :
    ∃ (k' : StrongDual ℝ E → E) (F' : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ F' V ∧
      (∀ c ∈ V, HasFDerivAt F' (inclusionInDoubleDual ℝ E (k' c)) c) ∧ EqOn F' F₀ S ∧
      ∀ c, mulInvariantExp (I := I) (G := G) (k' c : GroupLieAlgebra I G) =
        mulInvariantExp (I := I) (G := G) (k c : GroupLieAlgebra I G) := by
  -- On `S`, `k₀ = k + d` for a constant `d` with `exp d = 1`.
  obtain ⟨d, hd, hkd⟩ := exists_eqOn_add_of_eqOn_mulInvariantExp hSc hk₀
    (hk.continuousOn.mono hSV) h
  have hexp (v : E) : mulInvariantExp (I := I) (G := G) ((v + d : E) : GroupLieAlgebra I G) =
      mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) :=
    (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) v d).trans (by rw [hd, mul_one])
  -- Adjust `F` by the linear function `c ↦ c d` and a constant.
  have key (b : ℝ) (c : StrongDual ℝ E) (hc : c ∈ V) :
      HasFDerivAt (fun c ↦ F c + inclusionInDoubleDual ℝ E d c + b)
        (inclusionInDoubleDual ℝ E (k c + d)) c :=
    (hasFDerivAt_add_inclusionInDoubleDual (hdF c hc) d).add_const b
  obtain ⟨b, hb⟩ : ∃ b : ℝ, EqOn (fun c ↦ F c + inclusionInDoubleDual ℝ E d c + b) F₀ S := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
    · exact ⟨0, eqOn_empty _ _⟩
    refine ⟨F₀ c₁ - (F c₁ + inclusionInDoubleDual ℝ E d c₁), hS.eqOn_of_fderiv_eq hSc
      (fun c hc ↦ (key _ c (hSV hc)).differentiableAt.differentiableWithinAt)
      (fun c hc ↦ (hF₀ c hc).differentiableAt.differentiableWithinAt)
      (fun c hc ↦ by rw [(key _ c (hSV hc)).fderiv, (hF₀ c hc).fderiv, hkd hc]) hc₁
      (add_sub_cancel _ _)⟩
  exact ⟨fun c ↦ k c + d, _,
    ((contDiffOn_of_forall_hasFDerivAt hV hk hdF).add
      (inclusionInDoubleDual ℝ E d).contDiff.contDiffOn).add contDiffOn_const, key b, hb,
    fun c ↦ hexp (k c)⟩

/-- **Local gradients with the same exponential combine into one, on a closed convex set.** Let `G`
be a connected commutative Lie group with Lie algebra `𝔤`, `Δ ⊆ 𝔤*` a closed convex set lying in the
closure of its interior, and `W` an open set such that `W ∩ interior Δ` is star-convex. For every
`a ∈ W ∩ Δ` let `k a` be a smooth map on an open neighbourhood `V a` of `a` which is the gradient of
a function `F a`, such that `exp ∘ k a` and `exp ∘ k b` agree at the points of `V a ∩ V b` in
the interior of `Δ`. Then there is one smooth `k'` on `W`, the gradient of a smooth function `F'` on
`W`, such that `exp ∘ k'` agrees with every `exp ∘ k a` on `V a ∩ W ∩ Δ`. The set `W` may meet the
boundary of `Δ`, and `k'` is smooth on all of `W`. -/
theorem exists_hasFDerivAt_eqOn_mulInvariantExp_of_convex {Δ W : Set (StrongDual ℝ E)}
    (hΔ : IsClosed Δ) (hΔc : Convex ℝ Δ) (hΔi : Δ ⊆ closure (interior Δ)) (hW : IsOpen W)
    {c₀ : StrongDual ℝ E} (hWc : StarConvex ℝ c₀ (W ∩ interior Δ))
    {V : StrongDual ℝ E → Set (StrongDual ℝ E)} {k : StrongDual ℝ E → StrongDual ℝ E → E}
    {F : StrongDual ℝ E → StrongDual ℝ E → ℝ} (hV : ∀ a ∈ W ∩ Δ, IsOpen (V a))
    (haV : ∀ a ∈ W ∩ Δ, a ∈ V a) (hk : ∀ a ∈ W ∩ Δ, ContDiffOn ℝ ∞ (k a) (V a))
    (hdF : ∀ a ∈ W ∩ Δ, ∀ c ∈ V a, HasFDerivAt (F a) (inclusionInDoubleDual ℝ E (k a c)) c)
    (hkk : ∀ a ∈ W ∩ Δ, ∀ b ∈ W ∩ Δ, ∀ c ∈ V a ∩ V b ∩ interior Δ,
      mulInvariantExp (I := I) (G := G) (k a c : GroupLieAlgebra I G) =
        mulInvariantExp (I := I) (G := G) (k b c : GroupLieAlgebra I G)) :
    ∃ (k' : StrongDual ℝ E → E) (F' : StrongDual ℝ E → ℝ), ContDiffOn ℝ ∞ k' W ∧
      ContDiffOn ℝ ∞ F' W ∧ (∀ c ∈ W, HasFDerivAt F' (inclusionInDoubleDual ℝ E (k' c)) c) ∧
      ∀ a ∈ W ∩ Δ, ∀ c ∈ V a ∩ W ∩ Δ,
        mulInvariantExp (I := I) (G := G) (k' c : GroupLieAlgebra I G) =
          mulInvariantExp (I := I) (G := G) (k a c : GroupLieAlgebra I G) := by
  -- Over `W ∩ interior Δ`, `c ↦ exp (k c c)` is the exponential of one gradient `k₀ = ∇F₀`.
  have hint {c : StrongDual ℝ E} (hc : c ∈ W ∩ interior Δ) : c ∈ W ∩ Δ :=
    ⟨hc.1, interior_subset hc.2⟩
  obtain ⟨k₀, F₀, hk₀, -, hF₀, hθ₀⟩ := exists_hasFDerivAt_eqOn_mulInvariantExp (I := I)
    (hW.inter isOpen_interior) hWc
    (θ := fun c ↦ mulInvariantExp (I := I) (G := G) (k c c : GroupLieAlgebra I G)) fun a ha ↦
      ⟨k a, F a, eventually_of_mem (((hV a (hint ha)).inter (hW.inter isOpen_interior)).mem_nhds
        ⟨haV a (hint ha), ha⟩) fun c hc ↦ ⟨(hk a (hint ha)).contDiffAt
          ((hV a (hint ha)).mem_nhds hc.1), hdF a (hint ha) c hc.1,
          hkk c (hint hc.2) a (hint ha) c ⟨⟨haV c (hint hc.2), hc.1⟩, hc.2.2⟩⟩⟩
  -- Near each `a ∈ W ∩ Δ`, normalise the local potential to be `F₀` over the interior.
  have hloc (a : StrongDual ℝ E) (ha : a ∈ W ∩ Δ) : ∃ r > 0, Metric.ball a r ⊆ W ∧
      ∃ (k' : StrongDual ℝ E → E) (F' : StrongDual ℝ E → ℝ),
        ContDiffOn ℝ ∞ F' (Metric.ball a r) ∧
        (∀ c ∈ Metric.ball a r, HasFDerivAt F' (inclusionInDoubleDual ℝ E (k' c)) c) ∧
        EqOn F' F₀ (Metric.ball a r ∩ interior Δ) ∧
        ∀ c, mulInvariantExp (I := I) (G := G) (k' c : GroupLieAlgebra I G) =
          mulInvariantExp (I := I) (G := G) (k a c : GroupLieAlgebra I G) := by
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 ((hV a ha).inter hW) a ⟨haV a ha, ha.1⟩
    have hsub : Metric.ball a r ∩ interior Δ ⊆ W ∩ interior Δ := fun c hc ↦ ⟨(hrV hc.1).2, hc.2⟩
    exact ⟨r, hr, fun c hc ↦ (hrV hc).2, exists_hasFDerivAt_eqOn_of_eqOn_mulInvariantExp
      (Metric.isOpen_ball.inter isOpen_interior)
      ((convex_ball a r).inter hΔc.interior).isPreconnected Metric.isOpen_ball inter_subset_left
      (hk₀.continuousOn.mono hsub) (fun c hc ↦ hF₀ c (hsub hc))
      ((hk a ha).mono fun c hc ↦ (hrV hc).1)
      (fun c hc ↦ hdF a ha c (hrV hc).1) fun c hc ↦ (hθ₀ c (hsub hc)).symm.trans <|
        hkk c (hint (hsub hc)) a ha c ⟨⟨haV c (hint (hsub hc)), (hrV hc.1).1⟩, hc.2⟩⟩
  choose! r hr hrW kr Fr hFr hdFr hFF₀ hkr using hloc
  -- These potentials glue to a potential on `W`.
  obtain ⟨F', hF', hdF'⟩ := exists_contDiffOn_eqOn_fderiv_eqOn_of_eqOn_interior (n := ⊤)
    (by simp) hW hΔ hΔi (fun _ _ ↦ Metric.isOpen_ball)
    (fun a ha ↦ Metric.mem_ball_self (hr a ha)) hrW hFr hFF₀
  refine ⟨fun c ↦ (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ F' c), F',
    ContDiff.comp_contDiffOn (g := (inclusionInDoubleDualEquiv ℝ E).symm)
      (ContinuousLinearEquiv.contDiff _) (hF'.fderiv_of_isOpen hW (m := ∞) (by simp)), hF',
    fun c hc ↦ ?_, fun a ha c hc ↦ ?_⟩
  · rw [← inclusionInDoubleDualEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact ((hF'.differentiableOn (by simp)) c hc).differentiableAt (hW.mem_nhds hc) |>.hasFDerivAt
  · have hcW : c ∈ W ∩ Δ := ⟨hc.1.2, hc.2⟩
    have hcr : c ∈ Metric.ball c (r c) := Metric.mem_ball_self (hr c hcW)
    have hkc : (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ F' c) = kr c c := by
      rw [(hdF' c hcW).2 ⟨hcr, hc.2⟩, (hdFr c hcW c hcr).fderiv, ← inclusionInDoubleDualEquiv_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    refine ((congrArg (fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G))
      hkc).trans (hkr c hcW c)).trans ?_
    -- On `V c ∩ V a ∩ Δ` the exponentials of `k c` and `k a` agree, by density of the interior.
    exact eqOn_mulInvariantExp_of_eqOn_interior hΔi ((hV c hcW).inter (hV a ha))
      ((hk c hcW).continuousOn.mono inter_subset_left)
      ((hk a ha).continuousOn.mono inter_subset_right) (hkk c hcW a ha) c
      ⟨⟨haV c hcW, hc.1.1⟩, hc.2⟩

end TauCeti
