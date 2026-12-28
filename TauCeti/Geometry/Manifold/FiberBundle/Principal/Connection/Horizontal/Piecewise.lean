/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
public import TauCeti.Geometry.Manifold.PiecewisePath.Velocity
import TauCeti.Geometry.Lie.Evolution.ContinuousCoefficient
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity
import TauCeti.Geometry.Manifold.PiecewisePath.Smoothing
import TauCeti.Topology.Order.Interval.Induction
import TauCeti.Topology.Order.ProjIcc

/-!
# Horizontal lifts of piecewise `C¹` paths

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with charted total space
`TauCeti.ManifoldTotalSpace G P`, whose structure group is modelled on a complete space. A
**horizontal lift** of a path `γ` on `[a, b]` is a piecewise `C¹` curve `p` in the total
space over `γ` whose one-sided velocities on `[a, b]` are horizontal
(`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift`). This file proves that a piecewise `C¹` path
has exactly one horizontal lift on `[a, b]` with a prescribed value at a time of `[a, b]`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_isPiecewiseHorizontalLift`,
`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.eqOn`), and that the resulting transport is a
transport along a `C¹` path on `ℝ`, as constructed in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift`.

**Existence.** On a short interval on which `γ` is `C¹`, take the lift `σ` of `γ` through a local
section. The coefficient `-A (σ')` is continuous up to the ends of the interval, so it extends to a
continuous curve in the Lie algebra, and `t ↦ σ t · g t` is a horizontal lift for a solution `g` of
the group equation (`Filter.Eventually.exists_hasMFDerivAt_mulRightInvariantVectorField`). These
lifts are joined after right translations. The base may have a boundary, and `γ` need not extend to
a `C¹` path beyond the ends of its pieces.

**Uniqueness and comparison.** A smooth monotone change of time `θ` which stops at the corners makes
a horizontal lift `p` of `γ` a `C¹` curve `p ∘ θ` on `ℝ`
(`TauCeti.Manifold.IsPiecewiseContMDiffOn.exists_monotone_contMDiff_comp`). It is horizontal, so it
is the horizontal lift of the `C¹` path `γ ∘ θ`
(`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.comp_eq_horizontalLift`). In particular the
transport of `p a` along `γ` from `a` to `b` is its transport along `γ ∘ θ` from `0` to `1`
(`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.exists_horizontalLift_comp_eq`).

## Main definitions

* `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift A γ a b p`: `p` is a piecewise `C¹` horizontal
  lift of `γ` on `[a, b]`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.exists_isPiecewiseHorizontalLift`: existence.
* `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.eqOn`: uniqueness.
* `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.congr`: only the values on `[a, b]` matter.
* `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.mono`,
  `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.if_le`,
  `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.comp`,
  `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.comp_neg`,
  `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.op_smul`: restriction, concatenation,
  reparametrization, reversal and right translation.
* `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.map`: the image under a `C¹` map of total
  spaces which preserves horizontal vectors, for instance the map from a pullback bundle.
* `TauCeti.PrincipalBundle.IsConnectionForm.isPiecewiseHorizontalLift_horizontalLift`: the
  horizontal lift of a `C¹` path on `ℝ` is a horizontal lift on every interval `[a, b]`, `a < b`, on
  which it projects to the path.
* `TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.exists_horizontalLift_comp_eq`: transport
  along a piecewise `C¹` path is transport along a `C¹` path.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts of piecewise `C¹` curves, Proposition 3.1).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- A curve `p` in the total space is a **horizontal lift** of `γ` on `[a, b]`, for a `𝔤`-valued
one-form `A`, when it is piecewise `C¹` there, its one-sided velocities on `[a, b]` are horizontal,
that is in the kernel of `A`, and it lies over `γ` on `[a, b]`. In particular `a < b`. Unlike
`TauCeti.IsHorizontalLiftOn`, this allows corners. -/
structure IsPiecewiseHorizontalLift (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (γ : ℝ → B) (a b : ℝ) (p : ℝ → ManifoldTotalSpace G P) : Prop where
  /-- The curve is piecewise `C¹` with horizontal one-sided velocities. -/
  isPiecewiseC1CurveWithVelocityIn : Manifold.IsPiecewiseC1CurveWithVelocityIn
    {v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) |
      v.snd ∈ horizontalDistribution A v.proj} p a b
  /-- The curve lies over `γ`. -/
  proj_eq : ∀ t ∈ Icc a b, proj G P (p t) = γ t

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B} {a b c : ℝ}
  {p q : ℝ → ManifoldTotalSpace G P}

/-- A tangent vector at `x` lies in the set of horizontal vectors of the definition of
`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift` when it is horizontal at `x`. This holds by
definition: the vector and its base point are the two components of the point of the tangent
bundle. -/
private theorem mk_mem_horizontal_iff {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} :
    (TotalSpace.mk' (EB × EG) x v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) ∈
        {w : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) |
          w.snd ∈ horizontalDistribution A w.proj} ↔ v ∈ horizontalDistribution A x :=
  Iff.rfl

namespace IsPiecewiseHorizontalLift

/-- The endpoints of the interval are strictly ordered. -/
theorem lt (h : IsPiecewiseHorizontalLift A γ a b p) : a < b :=
  h.isPiecewiseC1CurveWithVelocityIn.lt

/-- A path with a horizontal lift on `[a, b]` is piecewise `C¹` there. -/
theorem isPiecewiseContMDiffOn (h : IsPiecewiseHorizontalLift A γ a b p) :
    Manifold.IsPiecewiseContMDiffOn IB 1 γ a b :=
  ((ManifoldTotalSpace.contMDiff_proj 1 G P IB IG).comp_isPiecewiseContMDiffOn
    h.isPiecewiseC1CurveWithVelocityIn.isPiecewiseContMDiffOn).congr
      fun t ht ↦ (h.proj_eq t ht).symm

/-- Being a horizontal lift on `[a, b]` only depends on the values of both curves on `[a, b]`. -/
theorem congr (h : IsPiecewiseHorizontalLift A γ a b p) {γ' : ℝ → B} (hγ : EqOn γ' γ (Icc a b))
    (hq : EqOn q p (Icc a b)) : IsPiecewiseHorizontalLift A γ' a b q :=
  ⟨h.isPiecewiseC1CurveWithVelocityIn.congr hq, fun t ht ↦ by
    rw [hq ht, h.proj_eq t ht, hγ ht]⟩

/-- A path with a horizontal lift on `[a, b]` is continuous there, so its extension to `ℝ` by its
values at the ends is continuous. -/
theorem continuous_IccExtend (h : IsPiecewiseHorizontalLift A γ a b p) :
    Continuous (IccExtend h.lt.le ((Icc a b).domRestrict γ)) :=
  h.isPiecewiseContMDiffOn.continuousOn.domRestrict.Icc_extend'

/-- A horizontal lift on `[a, b]` is a horizontal lift on every nondegenerate subinterval. -/
theorem mono (h : IsPiecewiseHorizontalLift A γ a b p) {s t : ℝ} (has : a ≤ s) (hst : s < t)
    (htb : t ≤ b) : IsPiecewiseHorizontalLift A γ s t p :=
  ⟨h.isPiecewiseC1CurveWithVelocityIn.mono has hst htb,
    fun r hr ↦ h.proj_eq r (Icc_subset_Icc has htb hr)⟩

/-- **Concatenation of horizontal lifts.** Two horizontal lifts of `γ` on consecutive intervals
which meet at the common end join to a horizontal lift on the union of the intervals. -/
theorem if_le (hp : IsPiecewiseHorizontalLift A γ a b p) (hq : IsPiecewiseHorizontalLift A γ b c q)
    (hb : p b = q b) : IsPiecewiseHorizontalLift A γ a c fun t ↦ if t ≤ b then p t else q t := by
  refine ⟨hp.isPiecewiseC1CurveWithVelocityIn.if_le hq.isPiecewiseC1CurveWithVelocityIn hb,
    fun t ht ↦ ?_⟩
  split_ifs with h
  · exact hp.proj_eq t ⟨ht.1, h⟩
  · exact hq.proj_eq t ⟨(not_le.1 h).le, ht.2⟩

/-- **Reparametrization.** Composing a horizontal lift with an increasing piecewise `C¹` change of
parameter `φ` gives a horizontal lift of the reparametrized path. -/
theorem comp {φ : ℝ → ℝ} {c d : ℝ} (h : IsPiecewiseHorizontalLift A γ (φ c) (φ d) p)
    (hφ : Manifold.IsPiecewiseC1Reparam φ c d) :
    IsPiecewiseHorizontalLift A (γ ∘ φ) c d (p ∘ φ) := by
  refine ⟨h.isPiecewiseC1CurveWithVelocityIn.comp hφ fun x v r _ hv ↦ ?_,
    fun t ht ↦ h.proj_eq (φ t) (hφ.strictMonoOn.monotoneOn.mapsTo_Icc ht)⟩
  exact mk_mem_horizontal_iff.2 (Submodule.smul_mem _ r (mk_mem_horizontal_iff.1 hv))

/-- **Reversal.** Running a horizontal lift backwards gives a horizontal lift of the reversed
path. -/
theorem comp_neg (h : IsPiecewiseHorizontalLift A γ a b p) :
    IsPiecewiseHorizontalLift A (fun t ↦ γ (-t)) (-b) (-a) fun t ↦ p (-t) := by
  refine ⟨h.isPiecewiseC1CurveWithVelocityIn.comp_neg fun x v hv ↦ ?_,
    fun t ht ↦ h.proj_eq (-t) ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩⟩
  exact mk_mem_horizontal_iff.2 (Submodule.neg_mem _ (mk_mem_horizontal_iff.1 hv))

/-- **Images of horizontal lifts.** Let `f` be a `C¹` map of total spaces which covers a map `h` of
the bases and carries horizontal vectors to horizontal vectors, for instance the map from a pullback
bundle with the pulled back connection. Then `f` carries horizontal lifts of `γ` to horizontal
lifts of `h ∘ γ`. -/
theorem map {B' H : Type*}
    {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
    {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
    [TopologicalSpace B'] [ChartedSpace HB' B']
    {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
    [Group H] [TopologicalSpace H] [ChartedSpace HH H]
    {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [IsManifold IB' ∞ B'] [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB' IH]
    {A' : SmoothForm (IB'.prod IH) (ManifoldTotalSpace H Q) EH 1}
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace H Q} {h : B → B'}
    (hp : IsPiecewiseHorizontalLift A γ a b p) (hf : ContMDiff (IB.prod IG) (IB'.prod IH) 1 f)
    (hfh : ∀ x, proj H Q (f x) = h (proj G P x))
    (hfA : ∀ x, ∀ v ∈ horizontalDistribution A x,
      mfderiv (IB.prod IG) (IB'.prod IH) f x v ∈ horizontalDistribution A' (f x)) :
    IsPiecewiseHorizontalLift A' (h ∘ γ) a b (f ∘ p) := by
  refine ⟨hp.isPiecewiseC1CurveWithVelocityIn.map hf fun v hv ↦ ?_,
    fun t ht ↦ (hfh (p t)).trans (congrArg h (hp.proj_eq t ht))⟩
  -- The tangent map of `f` takes `v` to `df v`, by definition.
  exact hfA v.proj v.snd (mem_ofPred.1 hv)

end IsPiecewiseHorizontalLift

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- **Right translation.** For a connection form, right translates of horizontal lifts are
horizontal lifts. -/
theorem IsPiecewiseHorizontalLift.op_smul (hA : IsConnectionForm A)
    (h : IsPiecewiseHorizontalLift A γ a b p) (g : G) :
    IsPiecewiseHorizontalLift A γ a b fun t ↦ op g • p t :=
  h.map (h := id) (contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g))
    (ManifoldTotalSpace.proj_smul _) fun _ _ hv ↦
      hA.mfderiv_op_smul_mem_horizontalDistribution g hv

/-! ### Uniqueness -/

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **Horizontal lifts after a change of time.** Let `p` be a horizontal lift on `[a, b]` and let
`θ : ℝ → [a, b]` be a differentiable change of time. Then `p ∘ θ` is horizontal, also at the times
when `θ` is at a corner of `p`. -/
theorem IsPiecewiseHorizontalLift.isHorizontalMap_comp
    (h : IsPiecewiseHorizontalLift A γ a b p) {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ)
    (hθab : ∀ τ, θ τ ∈ Icc a b) :
    IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) (p ∘ θ) := by
  refine isHorizontalMap_iff.2 fun τ v ↦ ?_
  have hmem := h.isPiecewiseC1CurveWithVelocityIn.curveVelocityLift_comp_mem
    (fun _ _ r hw ↦ mk_mem_horizontal_iff.2 (Submodule.smul_mem _ r
      (mk_mem_horizontal_iff.1 hw))) (hθ τ) (.of_forall hθab)
  rw [Manifold.curveVelocityLift_apply] at hmem
  exact mfderiv_mem_of_curveVelocity_mem (mk_mem_horizontal_iff.1 hmem) v

/-- **Uniqueness of horizontal lifts.** Two horizontal lifts of a path on `[a, b]` which agree at
one time of `[a, b]`, for instance at the start, agree on `[a, b]`. -/
theorem IsPiecewiseHorizontalLift.eqOn (hA : IsConnectionForm A)
    (hp : IsPiecewiseHorizontalLift A γ a b p) (hq : IsPiecewiseHorizontalLift A γ a b q)
    {s : ℝ} (hs : s ∈ Icc a b) (h : p s = q s) : EqOn p q (Icc a b) := by
  -- After a change of time `θ` which stops at the corners of `p` and of `q`, both are `C¹` on `ℝ`.
  obtain ⟨θ, hθ, -, h0, h1, hab, hpq⟩ :=
    (hp.isPiecewiseC1CurveWithVelocityIn.isPiecewiseContMDiffOn.prodMk
      hq.isPiecewiseC1CurveWithVelocityIn.isPiecewiseContMDiffOn).exists_monotone_contMDiff_comp
        (n := 1)
  rw [WithTop.coe_one] at hpq
  have hpθ : MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) (p ∘ θ) :=
    (contMDiff_fst.comp hpq).mdifferentiable one_ne_zero
  have hqθ : MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) (q ∘ θ) :=
    (contMDiff_snd.comp hpq).mdifferentiable one_ne_zero
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  -- The change of time reaches every time of `[a, b]`.
  have hsurj : Icc a b ⊆ θ '' Icc 0 1 := by
    have := intermediate_value_Icc (zero_le_one (α := ℝ)) hθ.continuous.continuousOn
    rwa [h0 0 le_rfl, h1 1 le_rfl] at this
  obtain ⟨σ, -, rfl⟩ := hsurj hs
  have heq : p ∘ θ = q ∘ θ :=
    hA.eq_of_isHorizontalMap hpθ hqθ
      (fun τ ↦ (hp.proj_eq _ (hab τ)).trans (hq.proj_eq _ (hab τ)).symm)
      (hp.isHorizontalMap_comp hθd hab) (hq.isHorizontalMap_comp hθd hab) (x₀ := σ) h
  intro t ht
  obtain ⟨τ, -, rfl⟩ := hsurj ht
  exact congrFun heq τ

/-! ### Existence -/

/-- Horizontal lifts on consecutive intervals give a horizontal lift on the union: translate the
second one so that it starts where the first one ends. -/
private theorem IsConnectionForm.exists_isPiecewiseHorizontalLift_trans (hA : IsConnectionForm A)
    (h : ∃ p, IsPiecewiseHorizontalLift A γ a b p) (h' : ∃ p, IsPiecewiseHorizontalLift A γ b c p) :
    ∃ p, IsPiecewiseHorizontalLift A γ a c p := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
    ((hq.proj_eq b (left_mem_Icc.2 hq.lt.le)).trans (hp.proj_eq b (right_mem_Icc.2 hp.lt.le)).symm)
  exact ⟨_, hp.if_le (hq.op_smul hA g) hg.symm⟩

variable [CompleteSpace EG]

/-- **Horizontal lifts in a local trivialization.** A path which is `C¹` on `[u, v]` and stays there
in the base set of the preferred trivialization at `x` has a horizontal lift on `[u, v]`. On short
intervals it is `t ↦ σ t · g t`, for the lift `σ` through the preferred section and a solution `g`
of the group equation. -/
private theorem IsConnectionForm.exists_isPiecewiseHorizontalLift_of_mapsTo
    (hA : IsConnectionForm A) {u v : ℝ} (huv : u < v)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) IB 1 γ (Icc u v)) {x : B}
    (hx : MapsTo γ (Icc u v) (trivializationAt G P x).baseSet) :
    ∃ p, IsPiecewiseHorizontalLift A γ u v p := by
  have : ContMDiffMul IG (((0 : ℕ∞) : ℕ∞ω) + 1) G := ContMDiffMul.of_le (n := ∞) (by simp)
  set σ : ℝ → ManifoldTotalSpace G P := fun t ↦ preferredSection G P x (γ t)
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (IB.prod IG) 1 σ (Icc u v) :=
    ((contMDiffOn_preferredSection (n := ∞) x).of_le (by simp)).comp hγ hx
  -- The coefficient of the group equation, extended continuously beyond `[u, v]`.
  have hA' := (A.isSmoothForm.of_le (m := 0) (by simp)).continuousOn_apply_curveVelocityWithin hσ
    (uniqueDiffOn_Icc huv)
  obtain ⟨α, hα, hαeq⟩ := hA'.neg.exists_continuous_eqOn_Icc
  refine induction_of_short_intervals huv (Q := fun c d ↦ ∃ p, IsPiecewiseHorizontalLift A γ c d p)
    (fun _ _ _ _ _ ↦ hA.exists_isPiecewiseHorizontalLift_trans) fun t₀ _ ↦ ?_
  obtain ⟨ε, hε, g, -, hg⟩ :=
    Filter.Eventually.exists_hasMFDerivAt_mulRightInvariantVectorField (I := IG) (G := G)
      (a := α) (t₀ := t₀) (.of_forall fun _ ↦ hα.continuousAt)
  refine ⟨Ioo (t₀ - ε) (t₀ + ε), mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith) (by linarith)), fun c d hcd hcduv hcdε ↦
      ⟨fun t ↦ op (g t) • σ t, ?_, fun t ht ↦ ?_⟩⟩
  swap
  · exact (ManifoldTotalSpace.proj_smul _ _).trans (proj_preferredSection (hx (hcduv ht)))
  -- The solution is `C¹`, since its coefficient is continuous.
  have hgC : ContMDiffOn 𝓘(ℝ, ℝ) IG 1 g (Icc c d) := fun t ht ↦ by
    have h := ContDiffAt.contMDiffAt_of_hasMFDerivAt_mulRightInvariantVectorField (I := IG)
      (n := 0) (a := α) (g := g) (t := t)
      (by rw [WithTop.coe_zero]; exact (contDiff_zero.2 hα).contDiffAt)
      (eventually_of_mem (Ioo_mem_nhds (hcdε ht).1 (hcdε ht).2) hg)
    rw [WithTop.coe_zero, zero_add] at h
    exact h.contMDiffWithinAt
  have hpC : ContMDiffOn 𝓘(ℝ, ℝ) (IB.prod IG) 1 (fun t ↦ op (g t) • σ t) (Icc c d) :=
    (contMDiff_op_smul (n := 1)).comp_contMDiffOn ((hσ.mono hcduv).prodMk hgC)
  refine .of_contMDiffOn hcd hpC fun t ht ↦ ?_
  have hS : UniqueDiffWithinAt ℝ (Icc c d) t := uniqueDiffOn_Icc hcd t ht
  have hσt := (hσ t (hcduv ht)).mdifferentiableWithinAt one_ne_zero
  have hα' : α t = -A.val (σ t) ![Manifold.curveVelocityWithin (IB.prod IG) σ (Icc c d) t] := by
    rw [Manifold.curveVelocityWithin_subset hcduv hS hσt]
    exact hαeq (hcduv ht)
  have hgt : Manifold.curveVelocityWithin IG g (Icc c d) t = -mulRightInvariantVectorField
      (A.val (σ t) ![Manifold.curveVelocityWithin (IB.prod IG) σ (Icc c d) t]) (g t) :=
    (Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt (hg t (hcdε ht)).hasMFDerivWithinAt
      hS).trans ((congrArg (fun w : GroupLieAlgebra IG G ↦ mulRightInvariantVectorField w (g t))
        hα').trans (congrFun (mulRightInvariantVectorField_neg _) (g t)))
  have hmem := (hA.curveVelocityWithin_op_smul_mem_horizontalDistribution_iff
    (hσt.mono hcduv) ((hgC t ht).mdifferentiableWithinAt one_ne_zero)).2 hgt
  rw [Manifold.curveVelocityLiftWithin_apply]
  exact mk_mem_horizontal_iff.2 hmem

/-- **Existence of horizontal lifts of piecewise `C¹` paths.** Let `A` be a connection form on a
smooth principal bundle whose structure group is modelled on a complete space, and let `γ` be a
piecewise `C¹` path on `[a, b]`. For every time `s` of `[a, b]`, for instance `s = a`, and every
point `p₀` over `γ s` there is a horizontal lift of `γ` on `[a, b]` with value `p₀` at time `s`. It
is unique on `[a, b]`
(`TauCeti.PrincipalBundle.IsPiecewiseHorizontalLift.eqOn`). -/
theorem IsConnectionForm.exists_isPiecewiseHorizontalLift (hA : IsConnectionForm A)
    (hγ : Manifold.IsPiecewiseContMDiffOn IB 1 γ a b) {s : ℝ} (hs : s ∈ Icc a b)
    {p₀ : ManifoldTotalSpace G P} (hp₀ : proj G P p₀ = γ s) :
    ∃ p, IsPiecewiseHorizontalLift A γ a b p ∧ p s = p₀ := by
  obtain ⟨p, hp⟩ : ∃ p, IsPiecewiseHorizontalLift A γ a b p := by
    refine hγ.induction_on (P := fun u v ↦ ∃ p, IsPiecewiseHorizontalLift A γ u v p)
      (fun u v huv hγuv ↦ ?_) fun _ _ _ _ _ ↦ hA.exists_isPiecewiseHorizontalLift_trans
    -- Every time has a neighbourhood on which the path stays in the base set of a trivialization.
    refine induction_of_short_intervals huv
      (Q := fun c d ↦ ∃ p, IsPiecewiseHorizontalLift A γ c d p)
      (fun _ _ _ _ _ ↦ hA.exists_isPiecewiseHorizontalLift_trans) fun t₀ ht₀ ↦ ?_
    exact ⟨_, (hγuv.continuousOn t₀ ht₀).preimage_mem_nhdsWithin
      ((trivializationAt G P (γ t₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt G P (γ t₀))), fun c d hcd hcduv hcdV ↦
          hA.exists_isPiecewiseHorizontalLift_of_mapsTo hcd (hγuv.mono hcduv) hcdV⟩
  obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
    ((hp.proj_eq s hs).trans hp₀.symm)
  exact ⟨_, hp.op_smul hA g, hg⟩

/-! ### Comparison with transport along `C¹` paths -/

omit [CompleteSpace EG] in
/-- **Horizontal lifts of `C¹` paths.** The horizontal lift on `ℝ` of a `C¹` path is a horizontal
lift on every interval `[a, b]`, `a < b`, on which it projects to the path. When the group model is
complete, this holds on every such interval if the initial point lies over the path
(`TauCeti.PrincipalBundle.IsConnectionForm.proj_horizontalLift`). -/
theorem IsConnectionForm.isPiecewiseHorizontalLift_horizontalLift (hA : IsConnectionForm A)
    (hab : a < b) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 1 γ) {s : ℝ} {p₀ : ManifoldTotalSpace G P}
    (hproj : ∀ t ∈ Icc a b, proj G P (horizontalLift A γ s p₀ t) = γ t) :
    IsPiecewiseHorizontalLift A γ a b (horizontalLift A γ s p₀) := by
  refine ⟨.of_contMDiffOn hab
    (hA.contMDiff_horizontalLift (n := 1) hγ).contMDiffOn fun t ht ↦ ?_, hproj⟩
  have hmem : Manifold.curveVelocity (IB.prod IG) (horizontalLift A γ s p₀) t ∈
      horizontalDistribution A (horizontalLift A γ s p₀ t) := by
    rw [Manifold.curveVelocity_apply]
    exact (isHorizontalMap_horizontalLift A γ s p₀).mfderiv_mem t 1
  rw [Manifold.curveVelocityLiftWithin_apply, Manifold.curveVelocityWithin_subset (subset_univ _)
    (uniqueDiffOn_Icc hab t ht)
    (mdifferentiable_horizontalLift A γ s p₀ t).mdifferentiableWithinAt,
    Manifold.curveVelocityWithin_univ]
  exact mk_mem_horizontal_iff.2 hmem

omit [CompleteSpace EG] in
/-- **Horizontal lifts and changes of time.** Let `p` be a horizontal lift of `γ` on `[a, b]`, and
let `θ : ℝ → [a, b]` be a differentiable change of time such that `p ∘ θ` is differentiable. Then
`p ∘ θ` is the horizontal lift of `γ ∘ θ` through any of its values. -/
theorem IsPiecewiseHorizontalLift.comp_eq_horizontalLift (hA : IsConnectionForm A)
    (h : IsPiecewiseHorizontalLift A γ a b p) {θ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) (hθab : ∀ τ, θ τ ∈ Icc a b)
    (hpθ : MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) (p ∘ θ)) (s : ℝ) :
    p ∘ θ = horizontalLift A (γ ∘ θ) s (p (θ s)) := by
  exact hA.eq_horizontalLift hpθ (h.isHorizontalMap_comp hθ hθab)
    (fun τ ↦ h.proj_eq _ (hθab τ)) s

omit [CompleteSpace EG] in
/-- **Transport along a piecewise `C¹` path is transport along a `C¹` path.** For a horizontal lift
`p` of `γ` on `[a, b]` there is a smooth monotone change of time `θ`, running from `a` to `b` during
`[0, 1]` and resting before and after, such that `γ ∘ θ` is `C¹` and `p ∘ θ` is its horizontal lift
through `p a` at time `0`. In particular the transport `p b` of `p a` along `γ` is its transport
along `γ ∘ θ` from time `0` to time `1`. -/
theorem IsPiecewiseHorizontalLift.exists_horizontalLift_comp_eq (hA : IsConnectionForm A)
    (h : IsPiecewiseHorizontalLift A γ a b p) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Monotone θ ∧ (∀ τ ≤ 0, θ τ = a) ∧ (∀ τ, 1 ≤ τ → θ τ = b) ∧
      ContMDiff 𝓘(ℝ, ℝ) IB 1 (γ ∘ θ) ∧ horizontalLift A (γ ∘ θ) 0 (p a) = p ∘ θ := by
  obtain ⟨θ, hθ, hm, h0, h1, hab, hpθ⟩ :=
    h.isPiecewiseC1CurveWithVelocityIn.isPiecewiseContMDiffOn.exists_monotone_contMDiff_comp
      (n := 1)
  rw [WithTop.coe_one] at hpθ
  refine ⟨θ, hθ, hm, h0, h1, ((ManifoldTotalSpace.contMDiff_proj 1 G P IB IG).comp hpθ).congr
    fun τ ↦ (h.proj_eq _ (hab τ)).symm, ?_⟩
  have hlift := h.comp_eq_horizontalLift hA (hθ.differentiable (by simp)) hab
    (hpθ.mdifferentiable one_ne_zero) 0
  rw [h0 0 le_rfl] at hlift
  exact hlift.symm

end PrincipalBundle

end TauCeti
