/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Horizontal maps into a principal bundle and the group equation

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`), with charted total space
`TauCeti.ManifoldTotalSpace G P` and horizontal distribution `ker A`
(`TauCeti.PrincipalBundle.horizontalDistribution`). A map `p` from a manifold `M` into the total
space is horizontal when its differential takes values in `ker A`
(`TauCeti.IsHorizontalMap`); for `M` an interval of `ℝ`, the horizontal curves over a path `γ` in
`B` are its horizontal lifts. This file reduces horizontality to an equation in the structure
group, and proves that horizontal maps over the same map to the base differ by a constant element
of `G`.

**The group equation.** Write a map into the total space as `y ↦ s y · g y`, for `s` a map into the
total space (for instance a local section composed with a path in the base) and `g` a map into
`G`. By the transformation law of local potentials,
`A (d(s · g) v) = Ad(g⁻¹) (A (ds v)) + θ (dg v)`, where `θ` is the left Maurer–Cartan form, and
`θ` sends the right-invariant vector `ξ^R(g) = d(R_g)_1 ξ` to `Ad(g⁻¹) ξ`
(`TauCeti.leftMaurerCartanForm_apply_mulRightInvariantVectorField`). Since `θ_g` is injective,
`s · g` is horizontal along `v` exactly when

`dg v = -(A (ds v))^R (g) = -d(R_g) (A (ds v))`

(`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution_iff`). For a
curve `s ∘ γ` through a local section `s` this is the time-dependent group equation
`g' = -d(R_g) (A (γ'))` for the local potential `s^* A`, whose solutions in local trivializations
are the horizontal lifts of `γ`.

**Local form.** If `t` maps the total space to itself with horizontal differential at `x`, and
`y = t y · h y` for `y` near `x`, then `A` is at `x` the pullback `h^* θ` of the left Maurer–Cartan
form (`TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_mpullback_leftMaurerCartanForm`).

**Uniqueness.** When `s` itself is horizontal along `v`, the right-hand side vanishes, so `s · g`
is horizontal along `v` exactly when `dg v = 0`
(`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution_iff_of_mem`).
Two maps `p` and `q` over the same map to the base differ by a family `k` of elements of `G`,
`q = p · k`, given by the division map of the bundle (`TauCeti.PrincipalBundle.division`) and
therefore differentiable
(`TauCeti.PrincipalBundle.exists_mdifferentiableOn_eqOn_op_smul_of_proj_eq`). If both are
horizontal, then `dk = 0`, and on a preconnected open set `k` is constant. Hence `q = p · g` for a
single `g` as soon as this holds at one point
(`TauCeti.PrincipalBundle.IsConnectionForm.eqOn_op_smul_of_mfderiv_mem_horizontalDistribution`),
and two horizontal maps over the same map which agree at one point agree on the whole preconnected
open set (`TauCeti.PrincipalBundle.IsConnectionForm.eqOn_of_mfderiv_mem_horizontalDistribution`):
a horizontal lift of a path is determined by its initial point. Constant right translations preserve
horizontality (`TauCeti.PrincipalBundle.IsConnectionForm.isHorizontalMap_op_smul_iff`), so the
horizontal lift through `p₀ · g` is the right translate by `g` of the horizontal lift through
`p₀`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution_iff`:
  `s · g` is horizontal along `v` exactly when `dg v = -(A (ds v))^R (g)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.`
  `curveVelocityWithin_op_smul_mem_horizontalDistribution_iff`: the same characterization for the
  velocities of curves within a set of parameters, for instance one-sided velocities.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mul_mem_horizontalDistribution`:
  solutions `g` of the group equation give horizontal curves `t ↦ σ t · (g t * g₀)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.isHorizontalMap_op_smul_iff_mfderiv_eq`: the same
  characterization for maps horizontal everywhere.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution_iff_of_mem`:
  for `s` horizontal along `v`, `s · g` is horizontal along `v` exactly when `dg v = 0`.
* `TauCeti.PrincipalBundle.IsConnectionForm.isHorizontalMap_op_smul_iff`: `p · g` is horizontal
  exactly when `p` is, for a constant `g`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_eq_mpullback_leftMaurerCartanForm`:
  `(s · g)^* A = g^* θ` for `s` horizontal.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_mpullback_leftMaurerCartanForm`: the local form
  of a connection along a horizontal map.
* `TauCeti.PrincipalBundle.IsConnectionForm.eqOn_op_smul_of_mfderiv_mem_horizontalDistribution`:
  two horizontal maps over the same map to the base, related by `g` at one point of a preconnected
  open set, are related by `g` on the whole set.
* `TauCeti.PrincipalBundle.IsConnectionForm.eqOn_of_mfderiv_mem_horizontalDistribution`,
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_isHorizontalMap`: uniqueness of horizontal maps
  over a given map with a given value at one point.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3, Proposition 3.1 (uniqueness of horizontal lifts, and the equation for the
  `G`-component of a lift in a local section).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.6 (parallel transport of principal connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj homeomorph smul_homeomorph)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The group equation -/

/-- **The group equation.** Let `A` be a connection form, and `s` and `g` maps from a manifold into
the total space and into the structure group, differentiable at `x`. The map `y ↦ s y · g y` is
horizontal along a tangent vector `v` at `x` exactly when

`dg v = -(A (ds v))^R (g x) = -d(R_{g x}) (A (ds v))`.

For a curve through a local section this is the equation `g' = -d(R_g) (A (γ'))` whose solutions
are the horizontal lifts of `γ` in a local trivialization. -/
theorem mfderiv_op_smul_mem_horizontalDistribution_iff (hA : IsConnectionForm A)
    {s : M → ManifoldTotalSpace G P} {g : M → G} {x : M}
    (hs : MDifferentiableAt IM (IB.prod IG) s x) (hg : MDifferentiableAt IM IG g x)
    (v : TangentSpace IM x) :
    mfderiv IM (IB.prod IG) (fun y ↦ op (g y) • s y) x v ∈
        horizontalDistribution A (op (g x) • s x) ↔
      mfderiv IM IG g x v =
        -mulRightInvariantVectorField (A.val (s x) ![mfderiv IM (IB.prod IG) s x v]) (g x) := by
  have h := hA.mpullback_op_smul_apply_sub_mpullback_apply hs hg v
  rw [mpullback_apply_one, mpullback_apply_one, mpullback_apply_one] at h
  -- `θ_{g x}` is injective, and sends `-(A (ds v))^R (g x)` to `-Ad((g x)⁻¹) (A (ds v))`, which is
  -- `θ (dg v) - A (d(s · g) v)` by the transformation law `h`.
  have hθ : mfderiv IG IG ((g x)⁻¹ * ·) (g x)
      (mulRightInvariantVectorField (A.val (s x) ![mfderiv IM (IB.prod IG) s x v]) (g x)) =
      Lie.adjointContinuousLinearMap (I := IG) (g x)⁻¹
        (A.val (s x) ![mfderiv IM (IB.prod IG) s x v]) := by
    rw [← leftMaurerCartanForm_apply]
    exact leftMaurerCartanForm_apply_mulRightInvariantVectorField _ _
  rw [mem_horizontalDistribution, ← (mfderiv_inv_mul_injective (I := IG) (g x)).eq_iff,
    map_neg, hθ, ← leftMaurerCartanForm_apply, ← h]
  -- All the values lie in the model space `EG` of `G`, where `w = 0 ↔ t = -(w - t)`.
  exact (fun w t ↦ by grind : ∀ w t : EG, w = 0 ↔ t = -(w - t)) _ _

/-- **Solutions of the group equation give horizontal curves.** Let `σ` be a curve in the total
space, differentiable at `t`, and let `g` be a curve in the structure group with velocity
`d(R_(g t)) w` at `t`, where `w = -A (σ' t)`. Then the curve `u ↦ σ u · (g u * g₀)` is horizontal at
`t`, for every `g₀` in the structure group. -/
theorem mfderiv_op_smul_mul_mem_horizontalDistribution (hA : IsConnectionForm A)
    {σ : ℝ → ManifoldTotalSpace G P} {g : ℝ → G} {w : GroupLieAlgebra IG G} (g₀ : G) {t : ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) σ t)
    (hg : HasMFDerivAt 𝓘(ℝ, ℝ) IG g t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulRightInvariantVectorField w (g t))))
    (hw : w = -A.val (σ t) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ t 1])
    (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (fun u ↦ op (g u * g₀) • σ u) t v ∈
      horizontalDistribution A (op (g t * g₀) • σ t) := by
  have : ContMDiffMul IG 2 G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  -- The curve `g u * g₀` solves the group equation as well.
  have hgg : HasMFDerivAt 𝓘(ℝ, ℝ) IG (fun u ↦ g u * g₀) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulRightInvariantVectorField w (g t * g₀))) := by
    have h := Manifold.hasMFDerivAt_comp_curve (f := (· * g₀))
      (mdifferentiableAt_mul_right (I := IG)) hg
    rwa [mfderiv_mul_right_mulRightInvariantVectorField] at h
  have hvel : Manifold.curveVelocity IG (fun u ↦ g u * g₀) t =
      mulRightInvariantVectorField w (g t * g₀) := by
    rw [← Manifold.curveVelocityWithin_univ]
    exact Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hgg.hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  -- So the velocity of `σ u · (g u * g₀)` at `t` is horizontal.
  refine mfderiv_mem_of_curveVelocity_mem (γ := fun u ↦ op (g u * g₀) • σ u) ?_ v
  rw [Manifold.curveVelocity_apply]
  refine (hA.mfderiv_op_smul_mem_horizontalDistribution_iff hσ hgg.mdifferentiableAt 1).2 ?_
  -- The velocity is the derivative applied to `1 : ℝ`, the unit tangent vector by definition.
  refine (Manifold.curveVelocity_apply (I := IG)).symm.trans ?_
  rw [hvel, hw]
  -- The Lie algebra of `G` is `EG` by definition, so `-A (σ' t)` is a negative in the Lie algebra.
  exact (congrFun (mulRightInvariantVectorField_neg _) _).trans (Pi.neg_apply _ _)

/-- **The group equation for curves on a parameter set.** Let `σ` and `g` be curves in the total
space and in the structure group, differentiable within `S` at `t`. The velocity of `u ↦ σ u · g u`
within `S` at `t` is horizontal exactly when `g' = -(A (σ'))^R (g t)`, for the velocities within
`S`. If derivatives within `S` at `t` are not unique, all these velocities are `0` by convention. -/
theorem curveVelocityWithin_op_smul_mem_horizontalDistribution_iff (hA : IsConnectionForm A)
    {σ : ℝ → ManifoldTotalSpace G P} {g : ℝ → G} {S : Set ℝ} {t : ℝ}
    (hσ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (IB.prod IG) σ S t)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) IG g S t) :
    Manifold.curveVelocityWithin (IB.prod IG) (fun u ↦ op (g u) • σ u) S t ∈
        horizontalDistribution A (op (g t) • σ t) ↔
      Manifold.curveVelocityWithin IG g S t = -mulRightInvariantVectorField
        (A.val (σ t) ![Manifold.curveVelocityWithin (IB.prod IG) σ S t]) (g t) := by
  -- Apply the group equation to the two projections of `P × G`, along the velocity `w` of `(σ, g)`.
  obtain ⟨w, hw⟩ : ∃ w, w = Manifold.curveVelocityWithin ((IB.prod IG).prod IG)
    (fun u ↦ (σ u, g u)) S t := ⟨_, rfl⟩
  have hpair := Manifold.tangentSpaceProdEquiv_curveVelocityWithin_prod hσ hg
  rw [← hw, Manifold.tangentSpaceProdEquiv_apply] at hpair
  have h₁ : Manifold.curveVelocityWithin (IB.prod IG) (fun u ↦ op (g u) • σ u) S t =
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun y : ManifoldTotalSpace G P × G ↦ op y.2 • y.1) (σ t, g t) w := by
    have h := Manifold.tangentMap_curveVelocityLiftWithin (γ := fun u ↦ (σ u, g u))
      (f := fun y : ManifoldTotalSpace G P × G ↦ op y.2 • y.1)
      ((contMDiff_op_smul (n := 1) (σ t, g t)).mdifferentiableAt one_ne_zero) (hσ.prodMk hg)
    rw [Manifold.curveVelocityLiftWithin_apply, Manifold.curveVelocityLiftWithin_apply, ← hw] at h
    exact (Bundle.TotalSpace.mk_inj.1 h).symm
  have h₂ : mfderiv ((IB.prod IG).prod IG) (IB.prod IG) Prod.fst (σ t, g t) w =
      Manifold.curveVelocityWithin (IB.prod IG) σ S t :=
    (mfderiv_fst_apply _ w).trans (congrArg Prod.fst hpair)
  have h₃ : mfderiv ((IB.prod IG).prod IG) IG Prod.snd (σ t, g t) w =
      Manifold.curveVelocityWithin IG g S t :=
    (mfderiv_snd_apply _ w).trans (congrArg Prod.snd hpair)
  rw [h₁, ← h₂, ← h₃]
  exact hA.mfderiv_op_smul_mem_horizontalDistribution_iff (IM := (IB.prod IG).prod IG)
    (s := Prod.fst) (g := Prod.snd) (x := (σ t, g t)) mdifferentiableAt_fst mdifferentiableAt_snd w

/-- **The group equation for horizontal maps.** For maps `s` into the total space and `g` into the
structure group which are differentiable everywhere, `y ↦ s y · g y` is horizontal exactly when
`dg v = -(A (ds v))^R (g y)` for every tangent vector `v` at every point `y`. -/
theorem isHorizontalMap_op_smul_iff_mfderiv_eq (hA : IsConnectionForm A)
    {s : M → ManifoldTotalSpace G P} {g : M → G} (hs : MDifferentiable IM (IB.prod IG) s)
    (hg : MDifferentiable IM IG g) :
    IsHorizontalMap IM (horizontalDistribution A) (fun y ↦ op (g y) • s y) ↔
      ∀ y (v : TangentSpace IM y), mfderiv IM IG g y v =
        -mulRightInvariantVectorField (A.val (s y) ![mfderiv IM (IB.prod IG) s y v]) (g y) := by
  rw [isHorizontalMap_iff]
  exact forall_congr' fun y ↦ forall_congr' fun v ↦
    hA.mfderiv_op_smul_mem_horizontalDistribution_iff (hs y) (hg y) v

/-- **Horizontal maps differ by constants, infinitesimally.** If `s` is horizontal along `v`, then
`y ↦ s y · g y` is horizontal along `v` exactly when `dg v = 0`. -/
theorem mfderiv_op_smul_mem_horizontalDistribution_iff_of_mem (hA : IsConnectionForm A)
    {s : M → ManifoldTotalSpace G P} {g : M → G} {x : M}
    (hs : MDifferentiableAt IM (IB.prod IG) s x) (hg : MDifferentiableAt IM IG g x)
    {v : TangentSpace IM x}
    (hv : mfderiv IM (IB.prod IG) s x v ∈ horizontalDistribution A (s x)) :
    mfderiv IM (IB.prod IG) (fun y ↦ op (g y) • s y) x v ∈
        horizontalDistribution A (op (g x) • s x) ↔
      mfderiv IM IG g x v = 0 := by
  -- The right-invariant field generated by `A (ds v) = 0` vanishes.
  have hv' : A.val (s x) ![mfderiv IM (IB.prod IG) s x v] = 0 := mem_horizontalDistribution.1 hv
  have h0 : mulRightInvariantVectorField (I := IG)
      (A.val (s x) ![mfderiv IM (IB.prod IG) s x v]) (g x) = 0 := by
    rw [hv']
    exact (mulRightInvariantVectorField_apply (I := IG) 0 (g x)).trans (map_zero _)
  rw [hA.mfderiv_op_smul_mem_horizontalDistribution_iff hs hg, h0, neg_zero]

/-- **Right translations preserve horizontal maps.** For a constant `g`, the map `y ↦ s y · g` is
horizontal exactly when `s` is. -/
theorem isHorizontalMap_op_smul_iff (hA : IsConnectionForm A) {s : M → ManifoldTotalSpace G P}
    (hs : MDifferentiable IM (IB.prod IG) s) (g : G) :
    IsHorizontalMap IM (horizontalDistribution A) (fun y ↦ op g • s y) ↔
      IsHorizontalMap IM (horizontalDistribution A) s := by
  -- Right translation by any `h` maps horizontal vectors to horizontal vectors, and `s` is the
  -- right translate of `y ↦ s y · g` by `g⁻¹`.
  have key (h : G) {s : M → ManifoldTotalSpace G P} (hs : MDifferentiable IM (IB.prod IG) s)
      (hsh : IsHorizontalMap IM (horizontalDistribution A) s) :
      IsHorizontalMap IM (horizontalDistribution A) (fun y ↦ op h • s y) :=
    hsh.comp_left (g := fun z ↦ op h • z)
      (fun _ ↦ (contMDiff_const_smul (I := IB.prod IG) (n := 1) (op h)).mdifferentiableAt
        one_ne_zero) hs fun _ _ hv ↦ hA.mfderiv_op_smul_mem_horizontalDistribution h hv
  refine ⟨fun hsg ↦ ?_, key g hs⟩
  simpa [smul_smul, ← op_mul] using key g⁻¹
    (fun y ↦ (contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g)).mdifferentiableAt
      one_ne_zero |>.comp y (hs y)) hsg

/-! ### The local form of a connection -/

/-- **The local potential of a translate of a horizontal map.** Let `A` be a connection form, `s` a
map from a manifold into the total space whose differential at `x` takes horizontal values, and `g`
a map into the structure group. Then `(s · g)^* A = g^* θ` at `x`, for the left Maurer–Cartan form
`θ`. -/
theorem mpullback_op_smul_eq_mpullback_leftMaurerCartanForm (hA : IsConnectionForm A)
    {s : M → ManifoldTotalSpace G P} {g : M → G} {x : M}
    (hs : MDifferentiableAt IM (IB.prod IG) s x) (hg : MDifferentiableAt IM IG g x)
    (hor : ∀ v, mfderiv IM (IB.prod IG) s x v ∈ horizontalDistribution A (s x)) :
    mpullback (F := EG) IM (IB.prod IG) (fun y ↦ op (g y) • s y) A.val x =
      mpullback IM IG g (leftMaurerCartanForm IG G).val x := by
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  have hw : w = ![w 0] := (FinVec.etaExpand_eq w).symm
  -- The difference of the two sides is `Ad(g⁻¹) (s^* A)`, which vanishes at `x`.
  have key := hA.mpullback_op_smul_apply_sub_mpullback_apply hs hg (w 0)
  have h₀ := (mpullback_apply_one (F := EG) s A.val x (w 0)).trans
    (mem_horizontalDistribution.1 (hor (w 0)))
  rw [hw]
  exact sub_eq_zero.1 (key.trans ((congrArg _ h₀).trans (map_zero _)))

/-- **Local form of a connection along a horizontal map.** Let `A` be a connection form and `t` a
map of the total space to itself whose differential at `x` takes horizontal values. If
`y = t y · h y` for `y` near `x`, then `A` is at `x` the pullback `h^* θ` of the left Maurer–Cartan
form. The main case is `t = σ ∘ π` for a horizontal local section `σ`. -/
theorem apply_eq_mpullback_leftMaurerCartanForm (hA : IsConnectionForm A)
    {t : ManifoldTotalSpace G P → ManifoldTotalSpace G P} {h : ManifoldTotalSpace G P → G}
    {x : ManifoldTotalSpace G P} (ht : MDifferentiableAt (IB.prod IG) (IB.prod IG) t x)
    (hh : MDifferentiableAt (IB.prod IG) IG h x) (hth : ∀ᶠ y in 𝓝 x, op (h y) • t y = y)
    (hor : ∀ v, mfderiv (IB.prod IG) (IB.prod IG) t x v ∈ horizontalDistribution A (t x)) :
    A.val x = mpullback (IB.prod IG) IG h (leftMaurerCartanForm IG G).val x := by
  have hid : (fun y ↦ op (h y) • t y) =ᶠ[𝓝 x] id := hth
  rw [← hA.mpullback_op_smul_eq_mpullback_leftMaurerCartanForm ht hh hor, hid.mpullback_eq,
    mpullback_id]

/-! ### Uniqueness of horizontal maps -/

variable [IsManifold IM 1 M]

/-- **Horizontal maps over the same map differ by a constant.** Let `p` and `q` be maps into the
total space, differentiable and horizontal on a preconnected open set `s`, and lying over the same
points of the base. If `q x₀ = p x₀ · g` at one point `x₀` of `s`, then `q x = p x · g` for every
`x` in `s`. -/
theorem eqOn_op_smul_of_mfderiv_mem_horizontalDistribution (hA : IsConnectionForm A)
    {p q : M → ManifoldTotalSpace G P} {s : Set M} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hp : MDifferentiableOn IM (IB.prod IG) p s) (hq : MDifferentiableOn IM (IB.prod IG) q s)
    (hpq : ∀ x ∈ s, proj G P (p x) = proj G P (q x))
    (hph : ∀ x ∈ s, ∀ v, mfderiv IM (IB.prod IG) p x v ∈ horizontalDistribution A (p x))
    (hqh : ∀ x ∈ s, ∀ v, mfderiv IM (IB.prod IG) q x v ∈ horizontalDistribution A (q x))
    {x₀ : M} (hx₀ : x₀ ∈ s) {g : G} (hg : q x₀ = op g • p x₀) :
    EqOn q (fun x ↦ op g • p x) s := by
  -- On `s`, `q = p · k` for a differentiable family `k`, the division map of `p` and `q`.
  obtain ⟨k, hk, hqk⟩ := exists_mdifferentiableOn_eqOn_op_smul_of_proj_eq hs hp hq hpq
  have hpd (x : M) (hx : x ∈ s) : MDifferentiableAt IM (IB.prod IG) p x :=
    (hp x hx).mdifferentiableAt (hs.mem_nhds hx)
  have hkd (x : M) (hx : x ∈ s) : MDifferentiableAt IM IG k x :=
    (hk x hx).mdifferentiableAt (hs.mem_nhds hx)
  -- Both `p` and `q = p · k` are horizontal on `s`, so `dk = 0` there.
  have hk0 (x : M) (hx : x ∈ s) : mfderiv IM IG k x = 0 := by
    have heq : q =ᶠ[𝓝 x] fun y ↦ op (k y) • p y := eventually_of_mem (hs.mem_nhds hx) hqk
    ext v
    have hqv : mpullback (F := EG) IM (IB.prod IG) q A.val x ![v] = 0 := by
      rw [mpullback_apply_one]
      exact mem_horizontalDistribution.1 (hqh x hx v)
    rw [heq.mpullback_eq, mpullback_apply_one] at hqv
    rw [zero_apply]
    exact (hA.mfderiv_op_smul_mem_horizontalDistribution_iff_of_mem (hpd x hx) (hkd x hx)
      (hph x hx v)).1 (mem_horizontalDistribution.2 hqv)
  -- Hence `k` is constant on the preconnected set `s`, with value `g` at `x₀` since
  -- the action on the fibre of `p x₀` is free.
  have hkg : k x₀ = g := op_smul_eq_op_smul_iff.1 ((hqk hx₀).symm.trans hg)
  refine fun x hx ↦ (hqk hx).trans ?_
  beta_reduce
  rw [MDifferentiableOn.apply_eq_of_mfderiv_eq_zero hk hs hs' hk0 hx hx₀, hkg]

/-- **Uniqueness of horizontal maps.** Two maps into the total space, differentiable and horizontal
on a preconnected open set `s` and lying over the same points of the base, which agree at one
point of `s`, agree on `s`. In particular a horizontal lift of a path in the base is determined by
its initial point. -/
theorem eqOn_of_mfderiv_mem_horizontalDistribution (hA : IsConnectionForm A)
    {p q : M → ManifoldTotalSpace G P} {s : Set M} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hp : MDifferentiableOn IM (IB.prod IG) p s) (hq : MDifferentiableOn IM (IB.prod IG) q s)
    (hpq : ∀ x ∈ s, proj G P (p x) = proj G P (q x))
    (hph : ∀ x ∈ s, ∀ v, mfderiv IM (IB.prod IG) p x v ∈ horizontalDistribution A (p x))
    (hqh : ∀ x ∈ s, ∀ v, mfderiv IM (IB.prod IG) q x v ∈ horizontalDistribution A (q x))
    {x₀ : M} (hx₀ : x₀ ∈ s) (h : p x₀ = q x₀) : EqOn p q s := by
  intro x hx
  have := hA.eqOn_op_smul_of_mfderiv_mem_horizontalDistribution hs hs' hp hq hpq hph hqh hx₀
    (g := 1) (by rw [op_one, one_smul, h]) hx
  simpa using this.symm

/-- **Uniqueness of horizontal maps on a preconnected manifold.** Two differentiable horizontal
maps from a preconnected manifold into the total space, lying over the same map to the base and
agreeing at one point, are equal. -/
theorem eq_of_isHorizontalMap [PreconnectedSpace M] (hA : IsConnectionForm A)
    {p q : M → ManifoldTotalSpace G P} (hp : MDifferentiable IM (IB.prod IG) p)
    (hq : MDifferentiable IM (IB.prod IG) q) (hpq : ∀ x, proj G P (p x) = proj G P (q x))
    (hph : IsHorizontalMap IM (horizontalDistribution A) p)
    (hqh : IsHorizontalMap IM (horizontalDistribution A) q) {x₀ : M} (h : p x₀ = q x₀) :
    p = q :=
  funext fun x ↦ hA.eqOn_of_mfderiv_mem_horizontalDistribution isOpen_univ
    isPreconnected_univ hp.mdifferentiableOn hq.mdifferentiableOn (fun x _ ↦ hpq x)
    (fun x _ ↦ hph.mfderiv_mem x) (fun x _ ↦ hqh.mfderiv_mem x) (mem_univ x₀) h (mem_univ x)

end IsConnectionForm

end TauCeti.PrincipalBundle
