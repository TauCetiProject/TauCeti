/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Evolution
public import TauCeti.Geometry.Manifold.ContMDiff.Curve
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Map
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Section
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback

/-!
# Existence of horizontal lifts and parallel transport

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`), with charted total space
`TauCeti.ManifoldTotalSpace G P`, whose structure group is modelled on a complete space.
A curve in the total space is horizontal when its velocity lies in `ker A`
(`TauCeti.IsHorizontalMap` for `TauCeti.PrincipalBundle.horizontalDistribution A`). This file
proves that every `C²` path `γ : ℝ → B` has a horizontal lift through every point over it, defined
for all times, and develops the resulting parallel transport.

**The group equation.** Write a curve in the total space as `t ↦ σ t · g t` for differentiable
curves `σ` in the total space and `g` in `G`. It is horizontal exactly when `g' = -(A (σ'))^R (g)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution_iff`), the
group equation with coefficient `a = -A (σ')` in the Lie algebra. When `a` is `C¹`, its solutions
are right translates `t ↦ E t * g₀` of the right evolution `E` of `a`
(`TauCeti.rightEvolution`), which is defined for all times. So `t ↦ σ t · (E t * g₀)` is
horizontal wherever `a = -A (σ')` (`TauCeti.PrincipalBundle.IsConnectionForm.`
`mfderiv_op_smul_rightEvolution_mem_horizontalDistribution`).

**Existence.** Near every time, `γ` stays in the base set of a trivialization, and its lift `σ`
through the preferred section of that trivialization is as smooth as `γ`; so `A (σ')` is `C^n` for a
`C^(n + 1)` path (`TauCeti.SmoothForm.contDiffAt_apply_mfderiv_one`). Cut off by a bump function,
it extends to a `C^n` coefficient on all of `ℝ`, whose right evolution gives horizontal lifts on an
open interval through every point over the path. Two differentiable horizontal lifts over the same
path that agree at one time agree on any common open interval containing that time
(`TauCeti.PrincipalBundle.IsConnectionForm.eqOn_of_mfderiv_mem_horizontalDistribution`), so the
times reached by a horizontal lift through `p₀` on an open interval around `s` form a nonempty
closed and open subset of `ℝ`, and the local lifts glue to a global one
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiff_isHorizontalMap`). No compactness of the
base or of the structure group is needed: completeness comes from the right invariance of the
group equation, which the lifts of an arbitrary Ehresmann connection do not have.

**Parallel transport.** For a `C²` path `γ` and `p₀` over `γ s`, `horizontalLift A γ s p₀` is the
unique differentiable horizontal curve over `γ` with value `p₀` at time `s`. Its velocity
projects to that of `γ`
(`TauCeti.PrincipalBundle.mfderiv_proj_curveVelocity_horizontalLift`) and is killed by `A`
(`TauCeti.PrincipalBundle.apply_curveVelocity_horizontalLift_eq_zero`). Its value at time `t`
is parallel transport from `s` to `t`. Transport is natural under smooth equivariant maps covering
a map of bases, using the pullback connection on the source
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_mpullback`).

## Main definitions

* `TauCeti.PrincipalBundle.horizontalLift A γ s p₀`: the horizontal lift of `γ` through `p₀` at
  time `s`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiff_isHorizontalMap`,
  `TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_isHorizontalMap`: existence and uniqueness
  of `C^n` horizontal lifts of `C^(n + 1)` paths for `n ≥ 1`.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_horizontalLift`: every differentiable horizontal
  curve is the horizontal lift of its projection through any of its values.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_proj_of_mfderiv_mem`:
  a differentiable map covering a base map carries a projecting horizontal lift to the lift of
  the image path if its differential preserves horizontal vectors.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_horizontalLift_self_apply_one`: a horizontal
  vector at `p` is the initial velocity of any horizontal lift through `p` projecting to a path
  with the projected velocity.
* `IsConnectionForm.exists_contMDiff_curveVelocity_comp_horizontalLift_eq`, in the namespace
  `TauCeti.PrincipalBundle`: over an interior base point the derivative of a map differentiable at
  `p` on a horizontal vector is the velocity of the map along a lift through `p`.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul_eq_op_rightEvolution_smul`:
  the horizontal lift from a differentiable lift `σ` with `C¹` coefficient `-A (σ')`, by right
  evolution.
* `TauCeti.PrincipalBundle.IsConnectionForm.eqOn_horizontalLift_of_eqOn`: horizontal lifts of
  paths agreeing on an interval agree there once they project and agree at one time.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_horizontalLift`,
  `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul`,
  `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_comp`,
  `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_const`: composition, equivariance,
  reparametrization and constant paths.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_comp_smoothTransition`: transport
  between two times on a `C²` path is transport from time `0` to time `1` along the
  reparametrization by a smooth transition.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_of_forall_mem_uIcc`,
  `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_of_forall_ge`,
  `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_of_forall_le`: transport is trivial
  where the path rests.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_curveConcat`: transport along a
  concatenation of `C²` paths resting at their junction, from a point over the start.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_eq_of_le`: a quantity attached to
  the points of the total space which can only decrease under transport along resting `C²` curves is
  invariant under parallel transport.
* `TauCeti.PrincipalBundle.apply_horizontalLift_of_mfderiv_apply_eq_zero`:
  differentiable horizontally constant maps are invariant under parallel transport.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_op_smul_horizontalLift_eq`: points over one
  connected component of the base are related by parallel transport and right translation.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_apply_eq_of_mfderiv_apply_eq_zero`: over a
  preconnected base, differentiable equivariant horizontally constant maps agreeing at one point
  are equal.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.horizontalLift_eq_comp`: for a connection form,
  transport along a differentiable path in the open domain of a horizontal section follows it
  when started on that section.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3, Proposition 3.1 (existence and uniqueness of horizontal lifts, through the group
  equation in a local section).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.6 (parallel transport of principal connections, defined for all times).
-/

public section

noncomputable section

open Bundle Function Manifold Metric MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj proj_fiberwiseMap homeomorph smul_homeomorph)

namespace TauCeti

namespace PrincipalBundle

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Solutions of the group equation give horizontal curves.** Let `σ` be a curve in the total
space, differentiable at `t`, and let `a` be a Lie algebra curve that is `C¹` at every
point between `s` and `t`, including the endpoints. If `a t = -A (σ' t)`, then the curve
`u ↦ σ u · (E u * g₀)` is horizontal at `t`, where `E u` is the right evolution of `a` from `s`
to `u`. -/
theorem mfderiv_op_smul_rightEvolution_mem_horizontalDistribution (hA : IsConnectionForm A)
    {σ : ℝ → ManifoldTotalSpace G P} {a : ℝ → EG} {s t : ℝ}
    (ha : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 a u) (g₀ : G)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) σ t)
    (hat : a t = -A.val (σ t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1])
    (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ op (rightEvolution IG G a s u * g₀) • σ u) t v ∈
      horizontalDistribution A (op (rightEvolution IG G a s t * g₀) • σ t) := by
  have : ContMDiffMul IG 2 G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  -- The curve `g u = E u * g₀` solves the group equation `g' = (a u)^R (g)`.
  have hE := hasMFDerivAt_rightEvolution (I := IG) (G := G) ha
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) IG (fun u ↦ rightEvolution IG G a s u * g₀) t :=
    mdifferentiableAt_mul_right.comp t hE.mdifferentiableAt
  -- Read `a t` in the Lie algebra, where the lemmas on right-invariant fields are stated.
  set w : GroupLieAlgebra IG G := a t
  have hg1 : mfderiv 𝓘(ℝ, ℝ) IG (fun u ↦ rightEvolution IG G a s u * g₀) t 1 =
      mulRightInvariantVectorField w (rightEvolution IG G a s t * g₀) := by
    have h := ((mdifferentiableAt_mul_right (I := IG) (a := g₀)).hasMFDerivAt.comp t hE).mfderiv
    -- The curve is `(· * g₀) ∘ E`, and the chain rule leaves `d(R_{g₀}) (1 • (a t)^R (E t))`.
    rw [show (fun u ↦ rightEvolution IG G a s u * g₀) = (· * g₀) ∘ rightEvolution IG G a s
      from rfl, h]
    exact (congrArg (mfderiv IG IG (· * g₀) (rightEvolution IG G a s t)) (one_smul ℝ _)).trans
      (mfderiv_mul_right_mulRightInvariantVectorField w _ g₀)
  rw [hA.mfderiv_op_smul_mem_horizontalDistribution_iff hσ hmd]
  -- Both sides are `c` times the value at `g t` of the right-invariant field of `a t`.
  -- The tangent space of `ℝ` at `t` is `ℝ` by definition, and `v = v • 1` there.
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, v = c • (1 : TangentSpace 𝓘(ℝ, ℝ) t) :=
    ⟨@id ℝ v, (mul_one (@id ℝ v)).symm⟩
  have hA1 : A.val (σ t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1] = -w :=
    neg_eq_iff_eq_neg.mp hat.symm
  have hAc : A.val (σ t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t (c • 1)] = (-c) • w := by
    rw [map_smul, ContinuousAlternatingMap.vecCons_smul, hA1]
    exact (smul_neg c w).trans (neg_smul c w).symm
  rw [map_smul, hg1, hAc, mulRightInvariantVectorField_smul, Pi.smul_apply, neg_smul, neg_neg]

/-- **Local existence of horizontal lifts.** Every time `t₀` has an open interval `U` around it
over which a `C^(n + 1)` path `γ` in the base has `C^n` horizontal lifts through every point over
it. On `U` the path stays in the base set of a trivialization, the lift `σ` of `γ` through the
preferred section of that trivialization is `C^(n + 1)`, and the horizontal lifts are
`t ↦ σ t · (E t * g₀)`, for the right evolution `E` of a `C^n` curve in the Lie algebra which
agrees with `-A (σ')` on `U`. -/
private theorem exists_local_horizontalLift (hA : IsConnectionForm A) {n : ℕ∞} (hn : 1 ≤ n)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ) (t₀ : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ IsPreconnected U ∧ t₀ ∈ U ∧ ∀ u ∈ U, ∀ q : ManifoldTotalSpace G P,
      proj G P q = γ u → ∃ p : ℝ → ManifoldTotalSpace G P,
        ContMDiffOn 𝓘(ℝ, ℝ) (IB.prod IG) n p U ∧
        (∀ t ∈ U, ∀ v, mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) p t v ∈ horizontalDistribution A (p t)) ∧
        (∀ t ∈ U, proj G P (p t) = γ t) ∧ p u = q := by
  have hle : ((n : ℕ∞ω) + 1) ≤ ∞ := by exact_mod_cast le_top
  have : ContMDiffMul IG (n + 1) G := ContMDiffMul.of_le hle
  have : ContMDiffMul IG n G := ContMDiffMul.of_le (le_self_add.trans hle)
  set e := trivializationAt G P (γ t₀)
  have hV : IsOpen (γ ⁻¹' e.baseSet) := e.open_baseSet.preimage hγ.continuous
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV t₀ (mem_baseSet_trivializationAt G P (γ t₀))
  -- The lift of `γ` through the preferred section of `e`, smooth where `γ` stays in its base set.
  set σ : ℝ → ManifoldTotalSpace G P := fun u ↦ preferredSection G P (γ t₀) (γ u)
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (IB.prod IG) (n + 1) σ (γ ⁻¹' e.baseSet) :=
    ((contMDiffOn_preferredSection (n := ∞) (γ t₀)).of_le hle).comp hγ.contMDiffOn
      fun _ h ↦ h
  have hproj {u : ℝ} (hu : u ∈ γ ⁻¹' e.baseSet) : proj G P (σ u) = γ u := by
    rw [ManifoldTotalSpace.proj, homeomorph_symm_preferredSection hu]
    exact e.proj_symm_apply' hu
  -- A `C^n` coefficient agreeing with `-A (σ')` on the ball of radius `r / 2`.
  let χ : ContDiffBump t₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  set a : ℝ → EG := fun u ↦ χ u • -A.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1]
  have ha : ContDiff ℝ n a := by
    rw [← contMDiff_iff_contDiff]
    refine contMDiff_of_tsupport fun x hx ↦ ?_
    have hχ : χ.rOut = 3 * r / 4 := rfl
    have hx' : x ∈ γ ⁻¹' e.baseSet := hrV <| closedBall_subset_ball (by rw [hχ]; linarith) <|
      χ.tsupport_eq ▸ tsupport_smul_subset_left _ _ hx
    rw [contMDiffAt_iff_contDiffAt]
    exact χ.contDiffAt.smul (SmoothForm.contDiffAt_apply_mfderiv_one A
      ((hσ x hx').contMDiffAt (hV.mem_nhds hx'))).neg
  have hUV : ball t₀ (r / 2) ⊆ γ ⁻¹' e.baseSet := (ball_subset_ball (by linarith)).trans hrV
  refine ⟨ball t₀ (r / 2), isOpen_ball, (convex_ball _ _).isPreconnected,
    mem_ball_self (by positivity), fun u hu q hq ↦ ?_⟩
  obtain ⟨g₀, hg₀⟩ :=
    ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G ((hproj (hUV hu)).trans hq.symm)
  have hg : ContMDiff 𝓘(ℝ, ℝ) IG n fun t ↦ rightEvolution IG G a u t * g₀ :=
    ((contMDiff_rightEvolution hn ha).comp (contMDiff_const.prodMk contMDiff_id)).mul
      contMDiff_const
  refine ⟨fun t ↦ op (rightEvolution IG G a u t * g₀) • σ t,
    contMDiff_op_smul.comp_contMDiffOn (((hσ.mono hUV).of_le le_self_add).prodMk hg.contMDiffOn),
    fun t ht v ↦ ?_, fun t ht ↦ by rw [ManifoldTotalSpace.proj_smul, hproj (hUV ht)], by simp [hg₀]⟩
  refine hA.mfderiv_op_smul_rightEvolution_mem_horizontalDistribution
    (fun _ _ ↦ (ha.of_le (by exact_mod_cast hn)).contDiffAt) g₀
    (((hσ t (hUV ht)).contMDiffAt (hV.mem_nhds (hUV ht))).mdifferentiableAt (by simp)) ?_ v
  simp [a, χ.one_of_mem_closedBall (ball_subset_closedBall ht)]

variable (A) in
/-- A `C^n` horizontal lift of `γ` through `p₀` at time `s`, defined on an open interval `J`
around `s`; an auxiliary notion for the existence of global horizontal lifts. -/
private structure IsLiftOn (n : ℕ∞) (γ : ℝ → B) (s : ℝ) (p₀ : ManifoldTotalSpace G P)
    (J : Set ℝ) (q : ℝ → ManifoldTotalSpace G P) : Prop where
  isOpen : IsOpen J
  isPreconnected : IsPreconnected J
  mem : s ∈ J
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (IB.prod IG) n q J
  mem_horizontalDistribution :
    ∀ t ∈ J, ∀ v, mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) q t v ∈ horizontalDistribution A (q t)
  proj_eq : ∀ t ∈ J, proj G P (q t) = γ t
  apply_eq : q s = p₀

omit [CompleteSpace EG] in
/-- Two horizontal lifts through the same point on open intervals agree on their overlap. -/
private theorem IsLiftOn.eqOn (hA : IsConnectionForm A) {n : ℕ∞} (hn : 1 ≤ n) {γ : ℝ → B}
    {s : ℝ} {p₀ : ManifoldTotalSpace G P} {J₁ J₂ : Set ℝ} {q₁ q₂ : ℝ → ManifoldTotalSpace G P}
    (h₁ : IsLiftOn A n γ s p₀ J₁ q₁) (h₂ : IsLiftOn A n γ s p₀ J₂ q₂) : EqOn q₁ q₂ (J₁ ∩ J₂) := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.2 (Order.one_le_iff_ne_zero.1 hn)
  exact hA.eqOn_of_mfderiv_mem_horizontalDistribution (h₁.isOpen.inter h₂.isOpen)
    (isPreconnected_iff_ordConnected.2 ((isPreconnected_iff_ordConnected.1
      h₁.isPreconnected).inter (isPreconnected_iff_ordConnected.1 h₂.isPreconnected)))
    ((h₁.contMDiffOn.mdifferentiableOn hn0).mono inter_subset_left)
    ((h₂.contMDiffOn.mdifferentiableOn hn0).mono inter_subset_right)
    (fun t ht ↦ (h₁.proj_eq t ht.1).trans (h₂.proj_eq t ht.2).symm)
    (fun t ht ↦ h₁.mem_horizontalDistribution t ht.1)
    (fun t ht ↦ h₂.mem_horizontalDistribution t ht.2) ⟨h₁.mem, h₂.mem⟩
    (h₁.apply_eq.trans h₂.apply_eq.symm)

omit [CompleteSpace EG] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- A map which near every point of an open set `J` agrees with a `C^n` map that is horizontal and
lies over `γ` near that point is `C^n`, horizontal and over `γ` on `J`. -/
private theorem isLiftOn_of_eventuallyEq {n : ℕ∞} {γ : ℝ → B} {s : ℝ}
    {p₀ : ManifoldTotalSpace G P} {J : Set ℝ} {q : ℝ → ManifoldTotalSpace G P} (hJ : IsOpen J)
    (hc : IsPreconnected J) (hs : s ∈ J) (he : q s = p₀)
    (h : ∀ t ∈ J, ∃ r : ℝ → ManifoldTotalSpace G P, q =ᶠ[𝓝 t] r ∧
      ContMDiffAt 𝓘(ℝ, ℝ) (IB.prod IG) n r t ∧
      (∀ v, mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) r t v ∈ horizontalDistribution A (r t)) ∧
      proj G P (r t) = γ t) :
    IsLiftOn A n γ s p₀ J q := by
  refine ⟨hJ, hc, hs, fun t ht ↦ ?_, fun t ht v ↦ ?_, fun t ht ↦ ?_, he⟩ <;>
    obtain ⟨r, hqr, hr, hh, hp⟩ := h t ht
  · exact (hr.congr_of_eventuallyEq hqr).contMDiffWithinAt
  · rw [hqr.mfderiv_eq, hqr.eq_of_nhds]
    exact hh v
  · rw [hqr.eq_of_nhds, hp]

/-- **The extension step.** If `γ` has a horizontal lift through `p₀` on an open interval which
comes arbitrarily close to `t`, it has one on an open interval containing `t`: glue it with a
local horizontal lift near `t` through one of its points, with which it agrees on the overlap. -/
private theorem exists_isLiftOn_of_mem_closure (hA : IsConnectionForm A) {n : ℕ∞} (hn : 1 ≤ n)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ) {s : ℝ} {p₀ : ManifoldTotalSpace G P}
    {t : ℝ} (ht : t ∈ closure {t | ∃ J q, IsLiftOn A n γ s p₀ J q ∧ t ∈ J}) :
    ∃ J q, IsLiftOn A n γ s p₀ J q ∧ t ∈ J := by
  classical
  obtain ⟨U, hUo, hUc, htU, hlift⟩ := hA.exists_local_horizontalLift hn hγ t
  obtain ⟨t', ht'U, J, q, hq, ht'J⟩ := mem_closure_iff_nhds.1 ht U (hUo.mem_nhds htU)
  obtain ⟨q', hq'd, hq'h, hq'p, hq't'⟩ := hlift t' ht'U (q t') (hq.proj_eq t' ht'J)
  -- The two lifts agree on the overlap, which is an open interval containing `t'`: both are
  -- lifts through `q t'` at time `t'`.
  have heq : EqOn q q' (J ∩ U) := IsLiftOn.eqOn hA hn
    ⟨hq.isOpen, hq.isPreconnected, ht'J, hq.contMDiffOn, hq.mem_horizontalDistribution,
      hq.proj_eq, rfl⟩ ⟨hUo, hUc, ht'U, hq'd, hq'h, hq'p, hq't'⟩
  -- So the map equal to the first lift on `J` and to the second on `U` is a lift on `J ∪ U`.
  have h₂ : EqOn (J.piecewise q q') q' U := fun x hx ↦ by
    by_cases hxJ : x ∈ J
    · rw [piecewise_eq_of_mem _ _ _ hxJ]
      exact heq ⟨hxJ, hx⟩
    · exact piecewise_eq_of_notMem _ _ _ hxJ
  refine ⟨J ∪ U, J.piecewise q q', isLiftOn_of_eventuallyEq (hq.isOpen.union hUo)
    (hq.isPreconnected.union t' ht'J ht'U hUc) (Or.inl hq.mem)
    ((piecewise_eq_of_mem _ _ _ hq.mem).trans hq.apply_eq) fun x hx ↦ ?_, Or.inr htU⟩
  rcases hx with hx | hx
  · exact ⟨q, eventually_of_mem (hq.isOpen.mem_nhds hx) fun y hy ↦ piecewise_eq_of_mem _ _ _ hy,
      (hq.contMDiffOn x hx).contMDiffAt (hq.isOpen.mem_nhds hx), hq.mem_horizontalDistribution x hx,
      hq.proj_eq x hx⟩
  · exact ⟨q', eventually_of_mem (hUo.mem_nhds hx) h₂, (hq'd x hx).contMDiffAt (hUo.mem_nhds hx),
      hq'h x hx, hq'p x hx⟩

/-- **Existence of horizontal lifts.** Let `A` be a connection form on a smooth principal bundle
whose structure group is modelled on a complete space. Every `C^(n + 1)` path
`γ : ℝ → B` in the base, `1 ≤ n`, has a `C^n` horizontal lift through every point `p₀` over `γ s`:
a `C^n` curve `p` in the total space over `γ`, horizontal for `A`, with `p s = p₀`. The lift is
defined for all times, without any compactness of the base or of the structure group: in local
trivializations it solves the group equation, whose solutions exist for all times by right
invariance, and the local lifts glue by uniqueness. -/
theorem exists_contMDiff_isHorizontalMap (hA : IsConnectionForm A) {n : ℕ∞} (hn : 1 ≤ n)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ) (s : ℝ) {p₀ : ManifoldTotalSpace G P}
    (hp₀ : proj G P p₀ = γ s) :
    ∃ p : ℝ → ManifoldTotalSpace G P, ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) n p ∧
      IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) p ∧ (∀ t, proj G P (p t) = γ t) ∧
      p s = p₀ := by
  -- The times reached by a horizontal lift on an open interval around `s` form a nonempty closed
  -- and open subset of `ℝ`.
  set R := {t | ∃ J q, IsLiftOn A n γ s p₀ J q ∧ t ∈ J}
  have hR : R = univ := by
    refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun t ht ↦
      hA.exists_isLiftOn_of_mem_closure hn hγ ht, isOpen_iff_forall_mem_open.2 ?_⟩ ?_
    · rintro t ⟨J, q, hq, htJ⟩
      exact ⟨J, fun x hx ↦ ⟨J, q, hq, hx⟩, hq.isOpen, htJ⟩
    · obtain ⟨U, hUo, hUc, hsU, hlift⟩ := hA.exists_local_horizontalLift hn hγ s
      obtain ⟨q, hqd, hqh, hqp, hqs⟩ := hlift s hsU p₀ hp₀
      exact ⟨s, U, q, ⟨hUo, hUc, hsU, hqd, hqh, hqp, hqs⟩, hsU⟩
  -- Glue the lifts: any two agree on their common interval.
  choose J q hq hmem using fun t ↦ (hR ▸ mem_univ t : t ∈ R)
  have hloc (t : ℝ) : (fun u ↦ q u u) =ᶠ[𝓝 t] q t :=
    eventually_of_mem ((hq t).isOpen.mem_nhds (hmem t)) fun u hu ↦
      IsLiftOn.eqOn hA hn (hq u) (hq t) ⟨hmem u, hu⟩
  refine ⟨fun u ↦ q u u, fun t ↦ ?_, isHorizontalMap_iff.2 fun t v ↦ ?_,
    fun t ↦ (hq t).proj_eq t (hmem t), (hq s).apply_eq⟩
  · exact (((hq t).contMDiffOn t (hmem t)).contMDiffAt ((hq t).isOpen.mem_nhds (hmem t))
      ).congr_of_eventuallyEq (hloc t)
  · rw [(hloc t).mfderiv_eq]
    exact (hq t).mem_horizontalDistribution t (hmem t) v

/-- **Existence and uniqueness of horizontal lifts.** Under the hypotheses of
`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiff_isHorizontalMap`, the `C^n` horizontal
lift of `γ` through `p₀` at time `s` is the unique differentiable horizontal curve over `γ` with
value `p₀` at time `s`. -/
theorem existsUnique_isHorizontalMap (hA : IsConnectionForm A) {n : ℕ∞} (hn : 1 ≤ n)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ) (s : ℝ) {p₀ : ManifoldTotalSpace G P}
    (hp₀ : proj G P p₀ = γ s) :
    ∃! p : ℝ → ManifoldTotalSpace G P, MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) p ∧
      IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) p ∧ (∀ t, proj G P (p t) = γ t) ∧
      p s = p₀ := by
  obtain ⟨p, hpd, hph, hpp, hps⟩ := hA.exists_contMDiff_isHorizontalMap hn hγ s hp₀
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.2 (Order.one_le_iff_ne_zero.1 hn)
  exact ⟨p, ⟨hpd.mdifferentiable hn0, hph, hpp, hps⟩, fun p' ⟨hpd', hph', hpp', hps'⟩ ↦
    hA.eq_of_isHorizontalMap hpd' (hpd.mdifferentiable hn0) (fun t ↦ (hpp' t).trans (hpp t).symm)
      hph' hph (hps'.trans hps.symm)⟩

end IsConnectionForm

/-! ### The horizontal lift -/

open Classical in
/-- The **horizontal lift** of a path `γ : ℝ → B` through `p₀` at time `s`. Whenever there is a
differentiable curve in the total space over `γ`, horizontal for `A`, with value `p₀` at time `s`,
choose such a curve. Otherwise use the constant curve at `p₀`. The lift always starts at `p₀`.
For a connection form on a principal bundle, the prescribed data determine at most one such curve
(`TauCeti.PrincipalBundle.IsConnectionForm.eq_horizontalLift`). It exists when the group model is
complete, `γ` is `C²` and `p₀` lies over `γ s`
(`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_isHorizontalMap`). Its value at time `t`
is the parallel transport of `p₀` along `γ` from time `s` to time `t`. -/
def horizontalLift (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (γ : ℝ → B)
    (s : ℝ) (p₀ : ManifoldTotalSpace G P) : ℝ → ManifoldTotalSpace G P :=
  if h : ∃ p : ℝ → ManifoldTotalSpace G P, MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) p ∧
      IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) p ∧ (∀ t, proj G P (p t) = γ t) ∧
      p s = p₀ then h.choose else fun _ ↦ p₀

section

omit [CompleteSpace EG] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (γ : ℝ → B) (s : ℝ)
  (p₀ : ManifoldTotalSpace G P)

private theorem horizontalLift_spec :
    horizontalLift A γ s p₀ s = p₀ ∧
      MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A γ s p₀) ∧
      IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) (horizontalLift A γ s p₀) := by
  unfold horizontalLift
  split
  · rename_i h
    exact ⟨h.choose_spec.2.2.2, h.choose_spec.1, h.choose_spec.2.1⟩
  · refine ⟨rfl, mdifferentiable_const, isHorizontalMap_iff.2 fun _ _ ↦ ?_⟩
    rw [mfderiv_const]
    exact Submodule.zero_mem _

/-- The horizontal lift starts at the prescribed point, even in the constant fallback case. -/
@[simp]
theorem horizontalLift_self : horizontalLift A γ s p₀ s = p₀ :=
  (horizontalLift_spec A γ s p₀).1

/-- If there exists a differentiable horizontal lift through the prescribed point, the chosen
lift projects to the path. This does not require uniqueness of horizontal lifts. -/
theorem proj_horizontalLift_of_exists
    (h : ∃ p : ℝ → ManifoldTotalSpace G P, MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) p ∧
      IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) p ∧ (∀ t, proj G P (p t) = γ t) ∧
      p s = p₀) (t : ℝ) : proj G P (horizontalLift A γ s p₀ t) = γ t := by
  rw [horizontalLift, dite_eq_left h]
  exact h.choose_spec.2.2.1 t

/-- The chosen lift either projects to the prescribed path or defaults to the constant curve. -/
theorem proj_horizontalLift_or_eq_const :
    (∀ t, proj G P (horizontalLift A γ s p₀ t) = γ t) ∨ horizontalLift A γ s p₀ = fun _ ↦ p₀ := by
  unfold horizontalLift
  split
  · rename_i h
    exact Or.inl h.choose_spec.2.2.1
  · exact Or.inr rfl

/-- If the initial point is outside the prescribed fibre, the lift is constant. -/
@[simp]
theorem horizontalLift_of_proj_ne (h : proj G P p₀ ≠ γ s) :
    horizontalLift A γ s p₀ = fun _ ↦ p₀ := by
  rcases proj_horizontalLift_or_eq_const A γ s p₀ with hproj | hc
  · exact (h (by simpa using hproj s)).elim
  · exact hc

/-- The endpoint of a lift around a loop is in the initial fibre. This also holds for
the constant fallback, even if the initial point is outside the fibre of the loop. -/
theorem proj_horizontalLift_eq_of_eq {t : ℝ} (hts : γ t = γ s) :
    proj G P (horizontalLift A γ s p₀ t) = proj G P p₀ := by
  rcases proj_horizontalLift_or_eq_const A γ s p₀ with h | h
  · rw [h, hts, ← h s, horizontalLift_self]
  · rw [h]

/-- A horizontal lift is differentiable, including when it defaults to a constant curve. -/
theorem mdifferentiable_horizontalLift :
    MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A γ s p₀) :=
  (horizontalLift_spec A γ s p₀).2.1

/-- A horizontal lift is horizontal, including when it defaults to a constant curve. -/
theorem isHorizontalMap_horizontalLift :
    IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) (horizontalLift A γ s p₀) :=
  (horizontalLift_spec A γ s p₀).2.2

/-- A one-form vanishes on the velocity of its chosen horizontal lift, including when the
lift defaults to a constant curve. -/
@[simp]
theorem apply_curveVelocity_horizontalLift_eq_zero (τ : ℝ) :
    (A.val (horizontalLift A γ s p₀ τ) fun _ ↦
      Manifold.curveVelocity (IB.prod IG) (horizontalLift A γ s p₀) τ) = 0 := by
  rw [Manifold.curveVelocity_apply, ← Matrix.vec_single_eq_const]
  exact mem_horizontalDistribution.1 ((isHorizontalMap_horizontalLift A γ s p₀).mfderiv_mem τ 1)

/-- Whenever the chosen lift projects to `γ`, its velocity projects to the velocity of `γ`. -/
theorem mfderiv_proj_curveVelocity_horizontalLift
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B} {s : ℝ}
    {p₀ : ManifoldTotalSpace G P} (hproj : ∀ u, proj G P (horizontalLift A γ s p₀ u) = γ u)
    (τ : ℝ) :
    mfderiv (IB.prod IG) IB (proj G P) (horizontalLift A γ s p₀ τ)
        (Manifold.curveVelocity (IB.prod IG) (horizontalLift A γ s p₀) τ) =
      Manifold.curveVelocity IB γ τ := by
  rw [← Manifold.curveVelocity_map (ManifoldTotalSpace.mdifferentiableAt_proj _)
      (mdifferentiable_horizontalLift A γ s p₀ τ),
    show proj G P ∘ horizontalLift A γ s p₀ = γ from funext hproj]

/-- **Horizontally constant maps are invariant under parallel transport.** A differentiable map
`f` on the total space whose differential vanishes on every horizontal vector takes the same value
at the horizontal lift through `p₀` of any path as at `p₀`. -/
theorem apply_horizontalLift_of_mfderiv_apply_eq_zero
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
    {f : ManifoldTotalSpace G P → M} (hf : MDifferentiable (IB.prod IG) IM f)
    (hfA : ∀ x, ∀ v ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IM f x v = 0)
    (t : ℝ) :
    f (horizontalLift A γ s p₀ t) = f p₀ := by
  have h := (isHorizontalMap_horizontalLift A γ s p₀).apply_eq_of_mfderiv_apply_eq_zero
    (mdifferentiable_horizontalLift A γ s p₀) hf hfA t s
  rwa [horizontalLift_self] at h

end

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B} {s : ℝ}
  {p₀ : ManifoldTotalSpace G P}

omit [CompleteSpace EG] in
/-- **Characterization of the horizontal lift.** For a principal connection, a differentiable
horizontal curve `p` over `γ` is the horizontal lift of `γ` through its value at any time `s`. -/
theorem eq_horizontalLift (hA : IsConnectionForm A)
    {p : ℝ → ManifoldTotalSpace G P} (hp : MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) p)
    (hph : IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A) p)
    (hpγ : ∀ t, proj G P (p t) = γ t) (s : ℝ) : p = horizontalLift A γ s (p s) := by
  have hproj := proj_horizontalLift_of_exists A γ s (p s) ⟨p, hp, hph, hpγ, rfl⟩
  exact hA.eq_of_isHorizontalMap hp (mdifferentiable_horizontalLift A γ s (p s))
    (fun t ↦ (hpγ t).trans (hproj t).symm) hph (isHorizontalMap_horizontalLift A γ s (p s))
    (horizontalLift_self A γ s (p s)).symm

/-- For a principal connection with complete group model, the lift of a `C^(n + 1)` path is `C^n`,
including the constant fallback. -/
theorem contMDiff_horizontalLift (hA : IsConnectionForm A) {n : ℕ∞}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ) :
    ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) n (horizontalLift A γ s p₀) := by
  by_cases hp₀ : proj G P p₀ = γ s
  case neg =>
    rw [horizontalLift_of_proj_ne A γ s p₀ hp₀]
    exact contMDiff_const
  by_cases hn : n = 0
  · subst n
    exact contMDiff_zero_iff.2 (mdifferentiable_horizontalLift A γ s p₀).continuous
  obtain ⟨p, hpd, hph, hpp, hps⟩ :=
    hA.exists_contMDiff_isHorizontalMap (Order.one_le_iff_ne_zero.2 hn) hγ s hp₀
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.2 hn
  rw [← hps, ← hA.eq_horizontalLift (hpd.mdifferentiable hn0) hph hpp s]
  exact hpd

/-- For a principal connection with complete group model, the lift of a `C²` path from a point
over its initial value lies over the path. -/
theorem proj_horizontalLift (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp₀ : proj G P p₀ = γ s) (t : ℝ) : proj G P (horizontalLift A γ s p₀ t) = γ t :=
  proj_horizontalLift_of_exists A γ s p₀
    (hA.existsUnique_isHorizontalMap le_rfl (hγ.of_le (by norm_num)) s hp₀).exists t

section Naturality

variable {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']

variable {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB' IH]
  {A' : SmoothForm (IB'.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace H Q} {h : B → B'}
  {p : ManifoldTotalSpace G P}

omit [CompleteSpace EG] [PrincipalBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] in
/-- Let `f` be a differentiable map into a principal bundle covering the base map `h`. If the
differential sends horizontal vectors for `A` to horizontal vectors for the connection form `A'`,
then `f` carries a horizontal lift projecting to `γ` to the horizontal lift of `h ∘ γ` through the
image point. -/
theorem apply_horizontalLift_of_proj_of_mfderiv_mem
    (hA' : IsConnectionForm A') (hf : MDifferentiable (IB.prod IG) (IB'.prod IH) f)
    (hfh : ∀ x, proj H Q (f x) = h (proj G P x))
    (hfA : ∀ x, ∀ v ∈ horizontalDistribution A x,
      mfderiv (IB.prod IG) (IB'.prod IH) f x v ∈ horizontalDistribution A' (f x))
    (hp : ∀ u, proj G P (horizontalLift A γ s p u) = γ u) (t : ℝ) :
    f (horizontalLift A γ s p t) = horizontalLift A' (h ∘ γ) s (f p) t := by
  have hd := mdifferentiable_horizontalLift A γ s p
  have hhor : IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A') (f ∘ horizontalLift A γ s p) :=
    (isHorizontalMap_horizontalLift A γ s p).comp_left (fun _ ↦ hf _) hd fun _ ↦ hfA _
  have h' := hA'.eq_horizontalLift (γ := h ∘ γ) (hf.comp hd) hhor
    (fun t ↦ by rw [comp_apply, hfh, hp, comp_apply]) s
  rw [comp_apply, horizontalLift_self] at h'
  exact congrFun h' t

/-- **Parallel transport along a horizontal map.** Let `f` be a differentiable map from the total
space of `P` to that of a principal `H`-bundle `Q`, covering a base map `h`, which carries the
horizontal vectors of a connection form `A` on `P` to horizontal vectors of a connection form `A'`
on `Q`. Suppose the source group model is complete, `γ` is a `C²` path and `p` lies over `γ s`.
Then `f` carries the horizontal lift of `γ` for `A` through `p` at time `s` to the horizontal lift
of `h ∘ γ` for `A'` through `f p`. -/
theorem apply_horizontalLift_of_mfderiv_mem (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hf : MDifferentiable (IB.prod IG) (IB'.prod IH) f)
    (hfh : ∀ x, proj H Q (f x) = h (proj G P x))
    (hfA : ∀ x, ∀ v ∈ horizontalDistribution A x,
      mfderiv (IB.prod IG) (IB'.prod IH) f x v ∈ horizontalDistribution A' (f x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (t : ℝ) :
    f (horizontalLift A γ s p t) = horizontalLift A' (h ∘ γ) s (f p) t :=
  apply_horizontalLift_of_proj_of_mfderiv_mem hA' hf hfh hfA (hA.proj_horizontalLift hγ hp) t

/-- **Naturality of parallel transport.** Let `f` be a smooth equivariant map from the total space
of `P` to that of a principal `G`-bundle `Q`, covering a map `h` of the bases, and let `A'` be a
connection form on `Q`. Suppose the group model is complete, `γ` is a `C²` path and `p` lies over
`γ s`. Then `f` carries the horizontal lift of `γ` for the pulled back connection `f^* A'` through
`p` at time `s` to the horizontal lift of `h ∘ γ` for `A'` through `f p`. -/
theorem apply_horizontalLift_mpullback
    {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    [ContMDiffFiberBundle ∞ G Q IB' IG]
    {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1}
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q} {h : B → B'}
    (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x)
    (hfh : ∀ x, proj G Q (f x) = h (proj G P x)) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hp : proj G P p = γ s) (t : ℝ) :
    f (horizontalLift (SmoothForm.mpullback f hf A') γ s p t) =
      horizontalLift A' (h ∘ γ) s (f p) t :=
  (hA'.mpullback hf hfg).apply_horizontalLift_of_mfderiv_mem hA' (hf.mdifferentiable (by simp)) hfh
    hf.mfderiv_mem_horizontalDistribution_of_mem_mpullback hγ hp t

/-- Suppose the source group model is complete and a smooth fibrewise map `f` satisfies
`f^* A' = D ∘ A` for a continuous linear map `D` and connection forms `A` and `A'`.
`f` carries the horizontal lift of a `C²` path through `p` to the horizontal lift through `f(p)`.
Outside the initial fibre both lifts are constant. -/
theorem fiberwiseMap_horizontalLift
    {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
    [ContMDiffFiberBundle ∞ H Q IB IH]
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
    {f : ∀ b, P b → Q b}
    {hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f)}
    {D : EG →L[ℝ] EH}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff D A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) :
    fiberwiseMap f (horizontalLift A γ s p t) =
      horizontalLift A' γ s (fiberwiseMap (F := G) (F' := H) f p) t := by
  by_cases hp : proj G P p = γ s
  · exact hA.apply_horizontalLift_of_mfderiv_mem (h := id) hA' (hf.mdifferentiable (by simp))
      (proj_fiberwiseMap f) (hf.mfderiv_mem_horizontalDistribution_of_mpullback_eq_mapCoeff hAA')
      hγ hp t
  · rw [horizontalLift_of_proj_ne A γ s p hp, horizontalLift_of_proj_ne A' γ s _
      (fun h ↦ hp ((proj_fiberwiseMap f p).symm.trans h))]

end Naturality

omit [CompleteSpace EG] in
/-- For a principal connection, a horizontal vector `v` at `p₀` is the velocity at time `s` of the
lift through `p₀` if it projects to a path `γ` with velocity `dπ v` at `s`. -/
theorem mfderiv_horizontalLift_self_apply_one (hA : IsConnectionForm A)
    (hproj : ∀ u, proj G P (horizontalLift A γ s p₀ u) = γ u) {v : TangentSpace (IB.prod IG) p₀}
    (hv : v ∈ horizontalDistribution A p₀)
    (hγv : mfderiv 𝓘(ℝ, ℝ) IB γ s 1 = mfderiv (IB.prod IG) IB (proj G P) p₀ v) :
    mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A γ s p₀) s 1 = v := by
  set L := horizontalLift A γ s p₀
  set L' : TangentSpace (IB.prod IG) p₀ := mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L s 1
  have hL : L' ∈ horizontalDistribution A p₀ := by
    have h := (isHorizontalMap_horizontalLift A γ s p₀).mfderiv_mem s 1
    rw [horizontalLift_self] at h
    exact h
  have hπ := mfderiv_proj_curveVelocity_horizontalLift hproj s
  rw [Manifold.curveVelocity_apply, Manifold.curveVelocity_apply] at hπ
  rw [horizontalLift_self] at hπ
  exact hA.eq_of_mem_horizontalDistribution_of_mfderiv_proj_eq hL hv
    (hπ.trans hγv)

/-- For a principal connection with complete group model, let `v` be horizontal over an interior
point of the base and let `f` be differentiable at its foot point. A smooth base path through
the projection at time `s` has horizontal lift with velocity `v` at `s`, and composing the lift
with `f` gives velocity `df(v)` there. -/
theorem exists_contMDiff_curveVelocity_comp_horizontalLift_eq (hA : IsConnectionForm A)
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {f : ManifoldTotalSpace G P → M}
    (hp₀ : IB.IsInteriorPoint (proj G P p₀)) {v : TangentSpace (IB.prod IG) p₀}
    (hv : v ∈ horizontalDistribution A p₀) (hf : MDifferentiableAt (IB.prod IG) IM f p₀) (s : ℝ) :
    ∃ γ : ℝ → B, γ s = proj G P p₀ ∧ ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧
      Manifold.curveVelocity (IB.prod IG) (horizontalLift A γ s p₀) s = v ∧
      Manifold.curveVelocity IM (f ∘ horizontalLift A γ s p₀) s =
        mfderiv (IB.prod IG) IM f p₀ v := by
  obtain ⟨γ, hγs, hγ, hvel⟩ := Manifold.exists_contMDiff_curveVelocity_eq (n := ∞) (proj G P p₀)
    hp₀ (mfderiv (IB.prod IG) IB (proj G P) p₀ v) s
  rw [Manifold.curveVelocity_apply] at hvel
  have hL : Manifold.curveVelocity (IB.prod IG) (horizontalLift A γ s p₀) s = v := by
    rw [Manifold.curveVelocity_apply]
    exact hA.mfderiv_horizontalLift_self_apply_one
      (hA.proj_horizontalLift (hγ.of_le (by norm_cast)) hγs.symm) hv hvel
  refine ⟨γ, hγs, hγ, hL, ?_⟩
  have hfd : MDifferentiableAt (IB.prod IG) IM f (horizontalLift A γ s p₀ s) := by
    rwa [horizontalLift_self]
  rw [Manifold.curveVelocity_map hfd (mdifferentiable_horizontalLift A γ s p₀ s),
    hL, horizontalLift_self]

omit [CompleteSpace EG] in
/-- **Equivariance of parallel transport.** For a principal connection, the lift through
`p₀ · g` is the right translate by `g` of the horizontal lift through `p₀`. If either lift exists,
so does the other. Otherwise both default to the constant curve. -/
theorem horizontalLift_op_smul (hA : IsConnectionForm A) (g : G) :
    horizontalLift A γ s (op g • p₀) = fun t ↦ op g • horizontalLift A γ s p₀ t := by
  have translate (p : ManifoldTotalSpace G P) (k : G)
      (hproj : ∀ t, proj G P (horizontalLift A γ s p t) = γ t) :
      horizontalLift A γ s (op k • p) = fun t ↦ op k • horizontalLift A γ s p t := by
    have h := hA.isEhresmannConnectionHom_op_smul k
    exact funext fun t ↦ (apply_horizontalLift_of_proj_of_mfderiv_mem (h := id) hA
      h.mdifferentiable (congrFun h.comp_eq) (fun x _ hv ↦ h.mfderiv_mem x hv) hproj t).symm
  rcases proj_horizontalLift_or_eq_const A γ s p₀ with h | h
  · exact translate p₀ g h
  rcases proj_horizontalLift_or_eq_const A γ s (op g • p₀) with h' | h'
  · have hinv := translate (op g • p₀) g⁻¹ h'
    rw [op_inv, inv_smul_smul] at hinv
    funext t
    rw [hinv, smul_inv_smul]
  · rw [h, h']

omit [CompleteSpace EG] in
/-- **Composition of parallel transports.** If `p₀` lies over `γ s`, lifting again from the value at
time `t` gives the same lift. If no lift exists through `p₀`, a lift through the fallback at a new
time would translate to one through the initial point. -/
theorem horizontalLift_horizontalLift (hA : IsConnectionForm A)
    (hp₀ : proj G P p₀ = γ s) (t : ℝ) :
    horizontalLift A γ t (horizontalLift A γ s p₀ t) = horizontalLift A γ s p₀ := by
  have restart {a : ℝ} (h : ∀ u, proj G P (horizontalLift A γ a p₀ u) = γ u) (b : ℝ) :
      horizontalLift A γ b (horizontalLift A γ a p₀ b) = horizontalLift A γ a p₀ :=
    (hA.eq_horizontalLift (mdifferentiable_horizontalLift A γ a p₀)
      (isHorizontalMap_horizontalLift A γ a p₀) h b).symm
  rcases proj_horizontalLift_or_eq_const A γ s p₀ with h | h
  · exact restart h t
  rw [h]
  rcases proj_horizontalLift_or_eq_const A γ t p₀ with h' | h'
  · obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G (hp₀.trans (h' s).symm)
    have hr := restart h' s
    rw [← hg, hA.horizontalLift_op_smul, h] at hr
    have hgt := congrFun hr t
    rw [horizontalLift_self] at hgt
    exact hr.symm.trans (funext fun _ ↦ hgt)
  · exact h'

/-- **Horizontal lifts through a lift of the path.** Suppose the group model is complete,
`σ` is a differentiable lift of `γ` and the coefficient `a = -A (σ')` is `C¹`. The horizontal lift
of `γ` through `σ s · k` is `t ↦ σ t · (E t * k)`, where `E` is the right evolution of `a` from
time `s`. -/
theorem horizontalLift_op_smul_eq_op_rightEvolution_smul (hA : IsConnectionForm A)
    {γ : ℝ → B} {σ : ℝ → ManifoldTotalSpace G P}
    (hσ : MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG) σ) (hσγ : ∀ t, proj G P (σ t) = γ t) {a : ℝ → EG}
    (ha : ContDiff ℝ 1 a) (hat : ∀ t, a t = -A.val (σ t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1])
    (s : ℝ) (k : G) :
    horizontalLift A γ s (op k • σ s) = fun t ↦ op (rightEvolution IG G a s t * k) • σ t := by
  have : ContMDiffMul IG ((1 : ℕ∞) + 1) G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  have hE : ContMDiff 𝓘(ℝ, ℝ) IG 1 fun t ↦ rightEvolution IG G a s t :=
    (contMDiff_rightEvolution le_rfl ha).comp (contMDiff_const.prodMk contMDiff_id)
  have hLd : MDifferentiable 𝓘(ℝ, ℝ) (IB.prod IG)
      fun t ↦ op (rightEvolution IG G a s t * k) • σ t :=
    (contMDiff_op_smul.mdifferentiable one_ne_zero).comp
      (hσ.prodMk ((hE.mul contMDiff_const).mdifferentiable one_ne_zero))
  have hLh : IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A)
      fun t ↦ op (rightEvolution IG G a s t * k) • σ t :=
    isHorizontalMap_iff.2 fun t v ↦ hA.mfderiv_op_smul_rightEvolution_mem_horizontalDistribution
      (fun _ _ ↦ ha.contDiffAt) k (hσ t) (hat t) v
  have h := hA.eq_horizontalLift hLd hLh (fun t ↦ by rw [ManifoldTotalSpace.proj_smul, hσγ]) s
  simp only [rightEvolution_self, one_mul] at h
  exact h.symm

omit [CompleteSpace EG] in
/-- If the lift projects to the path on the image of a differentiable change of time, its
reparametrization lifts the reparametrized path through its value at any chosen time. -/
theorem horizontalLift_comp_of_proj (hA : IsConnectionForm A) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hproj : ∀ t, proj G P (horizontalLift A γ s p₀ (φ t)) = γ (φ t)) (a : ℝ) :
    horizontalLift A γ s p₀ ∘ φ =
      horizontalLift A (γ ∘ φ) a (horizontalLift A γ s p₀ (φ a)) := by
  have hd := mdifferentiable_horizontalLift A γ s p₀
  have hφd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ := hφ.mdifferentiable
  exact hA.eq_horizontalLift (hd.comp hφd)
    ((isHorizontalMap_horizontalLift A γ s p₀).comp hφd fun t ↦ hd (φ t))
    hproj a

omit [CompleteSpace EG] in
/-- **Reversal of horizontal transport.** Lifting the reversed path from `s` to `t` gives
transport along the original path from `1 - s` to `1 - t`. Reversing twice recovers the original
path, so either both lifts project or both default to constant curves. -/
theorem horizontalLift_comp_one_sub (hA : IsConnectionForm A) (t : ℝ) :
    horizontalLift A (γ ∘ fun u ↦ 1 - u) s p₀ t = horizontalLift A γ (1 - s) p₀ (1 - t) := by
  rcases proj_horizontalLift_or_eq_const A γ (1 - s) p₀ with h | h
  · have hc := hA.horizontalLift_comp_of_proj (φ := fun u ↦ 1 - u) (by fun_prop)
      (fun u ↦ h (1 - u)) s
    simpa only [comp_apply, horizontalLift_self] using (congrFun hc t).symm
  rcases proj_horizontalLift_or_eq_const A (γ ∘ fun u ↦ 1 - u) s p₀ with h' | h'
  · have hc := hA.horizontalLift_comp_of_proj (φ := fun u ↦ 1 - u) (by fun_prop)
      (fun u ↦ h' (1 - u)) (1 - s)
    rw [show (γ ∘ fun u : ℝ ↦ 1 - u) ∘ (fun u ↦ 1 - u) = γ from funext fun u ↦ by simp] at hc
    simpa only [comp_apply, sub_sub_cancel, horizontalLift_self] using congrFun hc (1 - t)
  · rw [h, h']

/-- **Reparametrization.** Suppose the group model is complete, `γ` is `C²` and the change of
time `φ : ℝ → ℝ` is differentiable. The lift of `γ ∘ φ` through `p₀` at time `s` is the lift of `γ`
through `p₀` at time `φ s`, composed with `φ`. For `φ t = c - t` this lifts the reversed path. -/
theorem horizontalLift_comp (hA : IsConnectionForm A) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    horizontalLift A (γ ∘ φ) s p₀ = horizontalLift A γ (φ s) p₀ ∘ φ := by
  by_cases hp₀ : proj G P p₀ = γ (φ s)
  · rw [hA.horizontalLift_comp_of_proj hφ (fun t ↦ hA.proj_horizontalLift hγ hp₀ (φ t)) s,
      horizontalLift_self]
  · rw [horizontalLift_of_proj_ne A (γ ∘ φ) s p₀ hp₀, horizontalLift_of_proj_ne A γ _ _ hp₀]
    rfl

/-- **Transport between two times is transport from time `0` to time `1` along a
reparametrization.** Suppose the group model is complete. For a `C²` path `γ`, times `s` and
`t` and any point `p₀`, transport
of `p₀` along `γ ∘ φ` from time `0` to time `1`, where `φ τ = s + smoothTransition τ * (t - s)` is a
smooth transition from `s` to `t`, is transport of `p₀` along `γ` from time `s` to time `t`. -/
theorem horizontalLift_comp_smoothTransition (hA : IsConnectionForm A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) :
    horizontalLift A (γ ∘ fun τ ↦ s + Real.smoothTransition τ * (t - s)) 0 p₀ 1 =
      horizontalLift A γ s p₀ t := by
  rw [hA.horizontalLift_comp hγ (φ := fun τ ↦ s + Real.smoothTransition τ * (t - s))
    (by fun_prop) (s := 0)]
  simp

section

omit [CompleteSpace EG]

/-- The horizontal lift of a constant path is constant. -/
@[simp]
theorem horizontalLift_const (hA : IsConnectionForm A) {b : B} :
    horizontalLift A (fun _ ↦ b) s p₀ = fun _ ↦ p₀ := by
  by_cases hp₀ : proj G P p₀ = b
  · exact (hA.eq_horizontalLift (γ := fun _ ↦ b) (p := fun _ ↦ p₀)
      mdifferentiable_const (isHorizontalMap_iff.2 fun t v ↦ by
        rw [mfderiv_const]
        exact Submodule.zero_mem _) (fun _ ↦ hp₀) s).symm
  · exact horizontalLift_of_proj_ne _ _ _ _ hp₀

/-- On a closed interval where the lift projects to the path, its endpoint is recovered by
lifting a smooth transition between the two times. -/
theorem horizontalLift_eq_comp_smoothTransition_of_proj (hA : IsConnectionForm A) {t₀ t : ℝ}
    (hπ : ∀ u ∈ uIcc t₀ t, proj G P (horizontalLift A γ s p₀ u) = γ u) :
    horizontalLift A γ s p₀ t =
      horizontalLift A (γ ∘ fun u ↦ t₀ + (t - t₀) * Real.smoothTransition u) 0
        (horizontalLift A γ s p₀ t₀) 1 := by
  have h := hA.horizontalLift_comp_of_proj (φ := fun u ↦ t₀ + (t - t₀) * Real.smoothTransition u)
    (by fun_prop) (fun u ↦ hπ _ (add_sub_mul_smoothTransition_mem_uIcc t₀ t u)) 0
  simpa using congrFun h 1

/-- **Transport along a path at rest.** When a path is constant between two times, every
horizontal lift takes the same value at those times. -/
theorem horizontalLift_eq_of_forall_mem_uIcc (hA : IsConnectionForm A) {a t : ℝ} {b : B}
    (hb : ∀ u ∈ uIcc a t, γ u = b) :
    horizontalLift A γ s p₀ t = horizontalLift A γ s p₀ a := by
  rcases proj_horizontalLift_or_eq_const A γ s p₀ with h | h
  · have he : γ ∘ (fun u ↦ a + (t - a) * Real.smoothTransition u) = fun _ ↦ b :=
      funext fun u ↦ hb _ (add_sub_mul_smoothTransition_mem_uIcc a t u)
    rw [hA.horizontalLift_eq_comp_smoothTransition_of_proj (t₀ := a) (fun u _ ↦ h u), he,
      hA.horizontalLift_const]
  · rw [h]

/-- If a path rests at a point from time `a` on, its horizontal lift is constant from `a` on. -/
theorem horizontalLift_eq_of_forall_ge (hA : IsConnectionForm A)
    {a : ℝ} {b : B} (hb : ∀ t, a ≤ t → γ t = b) {t : ℝ} (ht : a ≤ t) :
    horizontalLift A γ s p₀ t = horizontalLift A γ s p₀ a := by
  apply hA.horizontalLift_eq_of_forall_mem_uIcc (b := b)
  rw [uIcc_of_le ht]
  exact fun u hu ↦ hb u hu.1

/-- If a path rests at a point up to time `a`, its horizontal lift is constant up to `a`. -/
theorem horizontalLift_eq_of_forall_le (hA : IsConnectionForm A)
    {a : ℝ} {b : B} (hb : ∀ t ≤ a, γ t = b) {t : ℝ} (ht : t ≤ a) :
    horizontalLift A γ s p₀ t = horizontalLift A γ s p₀ a := by
  apply hA.horizontalLift_eq_of_forall_mem_uIcc (b := b)
  rw [uIcc_of_ge ht]
  exact fun u hu ↦ hb u hu.2

/-- **Locality of parallel transport.** If two lifts project to paths that agree on an interval
`S`, they agree on `S` as soon as they agree at one of its times. -/
theorem eqOn_horizontalLift_of_eqOn (hA : IsConnectionForm A) {γ γ' : ℝ → B} {S : Set ℝ}
    (hS : IsPreconnected S) (hγγ' : EqOn γ γ' S) {a a' : ℝ} {p p' : ManifoldTotalSpace G P}
    (hπ : ∀ u ∈ S, proj G P (horizontalLift A γ a p u) = γ u)
    (hπ' : ∀ u ∈ S, proj G P (horizontalLift A γ' a' p' u) = γ' u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) (h : horizontalLift A γ a p t₀ = horizontalLift A γ' a' p' t₀) :
    EqOn (horizontalLift A γ a p) (horizontalLift A γ' a' p') S := by
  intro t ht
  have hsub := hS.ordConnected.uIcc_subset ht₀ ht
  have he : γ ∘ (fun u ↦ t₀ + (t - t₀) * Real.smoothTransition u) =
      γ' ∘ (fun u ↦ t₀ + (t - t₀) * Real.smoothTransition u) :=
    funext fun u ↦ hγγ' (hsub (add_sub_mul_smoothTransition_mem_uIcc t₀ t u))
  rw [hA.horizontalLift_eq_comp_smoothTransition_of_proj (fun u hu ↦ hπ u (hsub hu)),
    hA.horizontalLift_eq_comp_smoothTransition_of_proj (fun u hu ↦ hπ' u (hsub hu)), he, h]

end

/-- **Transport along a concatenation of paths.** Suppose the group model is complete.
Let `γ₁` and `γ₂` be `C²` paths, the first resting at `b` from time `1` on and the second resting
at `b` up to time `0`. Starting from a point over `γ₁ 0`, transport along
their concatenation `TauCeti.curveConcat γ₁ γ₂` from time `0` to time `1` is transport along `γ₁`
from time `0` to time `1` followed by transport along `γ₂` from time `0` to time `1`. -/
theorem horizontalLift_curveConcat (hA : IsConnectionForm A) {γ₁ γ₂ : ℝ → B} {b : B}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₂)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = b) (h₂ : ∀ t ≤ 0, γ₂ t = b) (hp₀ : proj G P p₀ = γ₁ 0) :
    horizontalLift A (curveConcat γ₁ γ₂) 0 p₀ 1 =
      horizontalLift A γ₂ 0 (horizontalLift A γ₁ 0 p₀ 1) 1 := by
  set δ := curveConcat γ₁ γ₂ with hδdef
  have hδ : ContMDiff 𝓘(ℝ, ℝ) IB 2 δ := hγ₁.curveConcat hγ₂ h₁ h₂
  have hδ₀ : proj G P p₀ = δ 0 := by
    rw [hp₀, hδdef, curveConcat_zero]
  -- Before time `2/3`, `δ` is `γ₁` at triple speed, and its lift is the lift of `γ₁` at triple
  -- speed.
  have hφ₁ : ContDiff ℝ 2 fun u : ℝ ↦ 3 * u := by fun_prop
  have hp₁ : proj G P p₀ = γ₁ ((fun u : ℝ ↦ 3 * u) 0) := by simp [hp₀]
  have hγφ₁ : ContMDiff 𝓘(ℝ, ℝ) IB 2 (γ₁ ∘ fun u ↦ 3 * u) :=
    hγ₁.comp (contMDiff_iff_contDiff.2 hφ₁)
  have hM₁ := hA.horizontalLift_comp hγ₁ (hφ₁.differentiable (by simp)) (s := 0) (p₀ := p₀)
  have hL₁ : EqOn (horizontalLift A δ 0 p₀) (horizontalLift A (γ₁ ∘ fun u ↦ 3 * u) 0 p₀)
      (Iio (2 / 3)) :=
    hA.eqOn_horizontalLift_of_eqOn isPreconnected_Iio (eqOn_curveConcat_left h₁ h₂)
      (fun u _ ↦ hA.proj_horizontalLift hδ hδ₀ u)
      (fun u _ ↦ hA.proj_horizontalLift hγφ₁ hp₁ u) (by norm_num : (0 : ℝ) ∈ Iio (2 / 3))
      (by rw [horizontalLift_self, horizontalLift_self])
  -- At time `1/2` the lift has reached `z`, the transport of `p₀` along `γ₁`.
  set z := horizontalLift A γ₁ 0 p₀ 1
  have hz : horizontalLift A δ 0 p₀ (1 / 2) = z := by
    rw [hL₁ (by norm_num : (1 / 2 : ℝ) ∈ Iio (2 / 3)), hM₁, comp_apply, mul_zero]
    exact hA.horizontalLift_eq_of_forall_ge h₁ (by norm_num)
  -- After time `1/3`, `δ` is `γ₂` at triple speed, shifted, and its lift is the lift of that path
  -- through `z` at time `1/2`.
  have hφ₂ : ContDiff ℝ 2 fun u : ℝ ↦ 3 * u - 2 := by fun_prop
  have hpz : proj G P z = γ₂ ((fun u : ℝ ↦ 3 * u - 2) (1 / 2)) := by
    rw [hA.proj_horizontalLift hγ₁ hp₀, h₁ 1 le_rfl, h₂ _ (by norm_num)]
  have hγφ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 (γ₂ ∘ fun u ↦ 3 * u - 2) :=
    hγ₂.comp (contMDiff_iff_contDiff.2 hφ₂)
  have hM₂ := hA.horizontalLift_comp hγ₂ (hφ₂.differentiable (by simp)) (s := 1 / 2) (p₀ := z)
  have hL₂ : EqOn (horizontalLift A δ 0 p₀)
      (horizontalLift A (γ₂ ∘ fun u ↦ 3 * u - 2) (1 / 2) z) (Ioi (1 / 3)) :=
    hA.eqOn_horizontalLift_of_eqOn isPreconnected_Ioi (eqOn_curveConcat_right h₁ h₂)
      (fun u _ ↦ hA.proj_horizontalLift hδ hδ₀ u)
      (fun u _ ↦ hA.proj_horizontalLift hγφ₂ hpz u) (by norm_num : (1 / 2 : ℝ) ∈ Ioi (1 / 3))
      (by rw [hz, horizontalLift_self])
  -- Transport along `γ₂` from time `-1/2` agrees with transport from time `0`, where it rests.
  have hpz' : proj G P z = γ₂ (-1 / 2) := by rw [hpz]; norm_num
  have hz₀ : horizontalLift A γ₂ (-1 / 2) z 0 = z := by
    rw [← hA.horizontalLift_eq_of_forall_le h₂ (by norm_num : (-1 / 2 : ℝ) ≤ 0),
      horizontalLift_self]
  rw [hL₂ (by norm_num : (1 : ℝ) ∈ Ioi (1 / 3)), hM₂, comp_apply,
    show (3 : ℝ) * (1 / 2) - 2 = -1 / 2 by norm_num, show (3 : ℝ) * 1 - 2 = 1 by norm_num,
    ← hA.horizontalLift_horizontalLift hpz' 0, hz₀]

/-- Assume the group model is complete. Transport along a resting `C²` curve from the base point of
`p₀` to `b` ends over `b`. -/
theorem proj_horizontalLift_of_isRestingCurve (hA : IsConnectionForm A) {b : B}
    (hγ : IsRestingCurve IB 2 γ (proj G P p₀) b) : proj G P (horizontalLift A γ 0 p₀ 1) = b :=
  (hA.proj_horizontalLift hγ.contMDiff hγ.apply_zero.symm 1).trans hγ.apply_one

/-- Assume the group model is complete. Transport along the concatenation of two resting `C²` curves
is the composite of the transports. -/
theorem horizontalLift_curveConcat_of_isRestingCurve (hA : IsConnectionForm A) {γ₁ γ₂ : ℝ → B}
    {b c : B} (h₁ : IsRestingCurve IB 2 γ₁ (proj G P p₀) b) (h₂ : IsRestingCurve IB 2 γ₂ b c) :
    horizontalLift A (curveConcat γ₁ γ₂) 0 p₀ 1 =
      horizontalLift A γ₂ 0 (horizontalLift A γ₁ 0 p₀ 1) 1 :=
  hA.horizontalLift_curveConcat h₁.contMDiff h₂.contMDiff h₁.eq_of_one_le h₂.eq_of_nonpos
    h₁.apply_zero.symm

/-- **Invariance under parallel transport from monotonicity.** Assume the group model is complete.
Let `S` attach to the points of the total space elements of a partially ordered set, for instance
subsets or subgroups of `G`, and suppose that `S` can only decrease under transport along resting
`C²` curves. Then `S` does not change along horizontal lifts of `C²` paths: run the path
backwards. -/
theorem apply_horizontalLift_eq_of_le (hA : IsConnectionForm A) {α : Type*} [PartialOrder α]
    {S : ManifoldTotalSpace G P → α}
    (hS : ∀ {p : ManifoldTotalSpace G P} {σ : ℝ → B} {b : B},
      IsRestingCurve IB 2 σ (proj G P p) b → S (horizontalLift A σ 0 p 1) ≤ S p)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) : S (horizontalLift A γ s p₀ t) = S p₀ := by
  by_cases hp₀ : proj G P p₀ = γ s
  case neg => rw [horizontalLift_of_proj_ne A γ s _ hp₀]
  have key {p : ManifoldTotalSpace G P} {s : ℝ} (hp : proj G P p = γ s) (t : ℝ) :
      S (horizontalLift A γ s p t) ≤ S p := by
    rw [← hA.horizontalLift_comp_smoothTransition hγ t]
    exact hS (hp ▸ hγ.isRestingCurve_comp_smoothTransition s t)
  refine le_antisymm (key hp₀ t) ?_
  have h := key (hA.proj_horizontalLift hγ hp₀ t) s
  rwa [hA.horizontalLift_horizontalLift hp₀ t, horizontalLift_self] at h

/-- For a principal connection with complete group model, suppose `y` is the translate by `k` of
transport along a resting `C²` path. Appending a second resting `C²` path from the base point of
`y` gives a resting path whose transport, translated by the same `k`, ends at the transport of `y`
along the second path. -/
theorem op_smul_horizontalLift_curveConcat_of_rest (hA : IsConnectionForm A)
    {γ₁ γ₂ : ℝ → B} {y : ManifoldTotalSpace G P} {k : G} {b : B}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ₂)
    (h₀ : ∀ t ≤ 0, γ₁ t = proj G P p₀) (h₁ : ∀ t, 1 ≤ t → γ₁ t = proj G P y)
    (h₂ : ∀ t ≤ 0, γ₂ t = proj G P y) (h₃ : ∀ t, 1 ≤ t → γ₂ t = b)
    (hk : op k • horizontalLift A γ₁ 0 p₀ 1 = y) :
    (∀ t ≤ 0, curveConcat γ₁ γ₂ t = proj G P p₀) ∧
      (∀ t, 1 ≤ t → curveConcat γ₁ γ₂ t = proj G P (horizontalLift A γ₂ 0 y 1)) ∧
      op k • horizontalLift A (curveConcat γ₁ γ₂) 0 p₀ 1 = horizontalLift A γ₂ 0 y 1 := by
  refine ⟨fun _ ht ↦ curveConcat_eq_of_nonpos h₀ ht, fun t ht ↦ ?_, ?_⟩
  · rw [curveConcat_eq_of_one_le h₃ ht, hA.proj_horizontalLift hγ₂ (h₂ 0 le_rfl).symm,
      h₃ 1 le_rfl]
  · rw [hA.horizontalLift_curveConcat hγ₁ hγ₂ h₁ h₂ (h₀ 0 le_rfl).symm, ← hk,
      hA.horizontalLift_op_smul]

/-- **Transport within a connected component.** Assume the group model is complete. If the base
points of `x₀` and `y` lie in the same connected component, there is a `C²` path from the first to
the second such that `y` is a right translate of the parallel transport of `x₀` along this path. -/
theorem exists_op_smul_horizontalLift_eq (hA : IsConnectionForm A) (x₀ y : ManifoldTotalSpace G P)
    (hy : proj G P y ∈ connectedComponent (proj G P x₀)) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ proj G P x₀ = γ 0 ∧
      ∃ g : G, op g • horizontalLift A γ 0 x₀ 1 = y := by
  obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := isPreconnected_connectedComponent.exists_contMDiff_curve
    (I := IB) (n := 2) mem_connectedComponent hy
  have hp₀ : proj G P x₀ = γ 0 := (hγ₀ 0 le_rfl).symm
  exact ⟨γ, hγ, hp₀, ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
    (by rw [hA.proj_horizontalLift hγ hp₀, hγ₁ 1 le_rfl])⟩

/-- **Horizontally constant equivariant maps are determined by one value**, over a preconnected
base: two differentiable maps on the total space with `u(y · g) = g⁻¹ • u(y)`, whose derivatives
vanish on horizontal vectors, are equal when they agree at one point. -/
theorem eq_of_apply_eq_of_mfderiv_apply_eq_zero [PreconnectedSpace B]
    {F : Type*} {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F] [MulAction G F]
    (hA : IsConnectionForm A) {x₀ : ManifoldTotalSpace G P}
    {u u' : ManifoldTotalSpace G P → F} (hu : MDifferentiable (IB.prod IG) IF u)
    (hu' : MDifferentiable (IB.prod IG) IF u')
    (huA : ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IF u x w = 0)
    (huA' : ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IF u' x w = 0)
    (hug : ∀ (y : ManifoldTotalSpace G P) (g : G), u (op g • y) = g⁻¹ • u y)
    (hug' : ∀ (y : ManifoldTotalSpace G P) (g : G), u' (op g • y) = g⁻¹ • u' y)
    (h : u x₀ = u' x₀) : u = u' := by
  funext y
  obtain ⟨γ, -, -, g, rfl⟩ := hA.exists_op_smul_horizontalLift_eq x₀ y
    (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  rw [hug, hug', apply_horizontalLift_of_mfderiv_apply_eq_zero A γ 0 x₀ hu huA,
    apply_horizontalLift_of_mfderiv_apply_eq_zero A γ 0 x₀ hu' huA', h]

end IsConnectionForm

namespace IsHorizontalSectionOn

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {γ : ℝ → B}
  {s : B → ManifoldTotalSpace G P} {U : Set B}

omit [CompleteSpace EG] in
/-- **Parallel transport follows a horizontal local section.** Let `s` be a horizontal local
section of a principal connection on an open set `U`. If a differentiable path `γ` stays in `U`,
its horizontal lift through `s (γ t₀)` is `s ∘ γ`. -/
theorem horizontalLift_eq_comp (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A)
    (hU : IsOpen U) (hγ : MDifferentiable 𝓘(ℝ, ℝ) IB γ) (hγU : ∀ t, γ t ∈ U) (t₀ : ℝ) :
    horizontalLift A γ t₀ (s (γ t₀)) = s ∘ γ := by
  have hsd (t : ℝ) : MDifferentiableAt IB (IB.prod IG) s (γ t) := hs.mdifferentiableAt hU (hγU t)
  refine (hA.eq_horizontalLift (fun t ↦ (hsd t).comp t (hγ t))
    (isHorizontalMap_iff_range_mfderiv_le.2 fun t ↦ ?_) (fun t ↦ hs.proj_apply _ (hγU t)) t₀).symm
  rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.coe_coe, mfderiv_comp_apply t (hsd t) (hγ t)]
  exact hs.mfderiv_mem _ (hγU t) _

end IsHorizontalSectionOn

end PrincipalBundle

end TauCeti
