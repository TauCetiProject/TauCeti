/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal
import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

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

**Uniqueness.** When `s` itself is horizontal along `v`, the right-hand side vanishes, so `s · g`
is horizontal along `v` exactly when `dg v = 0`
(`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution_iff_of_mem`).
Two maps `p` and `q` over the same map to the base differ by a family `k` of elements of `G`,
`q = p · k`, which is read off in fibre coordinates and is therefore differentiable. If both are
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
* `TauCeti.PrincipalBundle.IsConnectionForm.isHorizontalMap_op_smul_iff_mfderiv_eq`: the same
  characterization for maps horizontal everywhere.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution_iff_of_mem`:
  for `s` horizontal along `v`, `s · g` is horizontal along `v` exactly when `dg v = 0`.
* `TauCeti.PrincipalBundle.IsConnectionForm.isHorizontalMap_op_smul_iff`: `p · g` is horizontal
  exactly when `p` is, for a constant `g`.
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
open TauCeti.ManifoldTotalSpace (proj proj_smul fiberCoord contMDiffAt_fiberCoord
  eventually_mem_baseSet_trivializationAt)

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
  exact (fun w t ↦ by rw [neg_sub, eq_comm (a := t), sub_eq_self, eq_comm] :
    ∀ w t : EG, w = 0 ↔ t = -(w - t)) _ _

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
      (A.val (s x) ![mfderiv IM (IB.prod IG) s x v]) (g x) = 0 :=
    (congrArg (mulRightInvariantVectorField (I := IG) · (g x)) hv').trans
      ((mulRightInvariantVectorField_apply (I := IG) 0 (g x)).trans (map_zero _))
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

/-! ### Uniqueness of horizontal maps -/

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- In the fibre coordinate of a trivialization whose base set contains the base point of `x`, the
element of `G` carrying `x` to `x · a` is `a`. -/
private theorem inv_fiberCoord_mul_fiberCoord_op_smul {b₀ : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P b₀).baseSet) (a : G) :
    (fiberCoord G P b₀ x)⁻¹ * fiberCoord G P b₀ (op a • x) = a := by
  rw [fiberCoord_op_smul hx, inv_mul_cancel_left]

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Over the base set of a trivialization, a point `y` over the base point of `x` is the right
translate of `x` by the quotient of their fibre coordinates. -/
private theorem eq_op_smul_inv_fiberCoord_mul_fiberCoord {b₀ : B} {x y : ManifoldTotalSpace G P}
    (hxy : proj G P x = proj G P y) (hx : proj G P x ∈ (trivializationAt G P b₀).baseSet) :
    y = op ((fiberCoord G P b₀ x)⁻¹ * fiberCoord G P b₀ y) • x := by
  obtain ⟨a, rfl⟩ := exists_op_smul_eq_of_proj_eq hxy
  rw [inv_fiberCoord_mul_fiberCoord_op_smul hx]

variable [IsManifold IM 1 M]

/-- Near a point `x₁` of a preconnected open set on which `p` and `q` are horizontal and lie over
the same points of the base, `q` is the right translate of `p` by the constant element read off
the fibre coordinates at `x₁`. -/
private theorem eventually_eq_op_smul_of_mfderiv_mem_horizontalDistribution
    (hA : IsConnectionForm A) {p q : M → ManifoldTotalSpace G P} {s : Set M} (hs : IsOpen s)
    (hp : MDifferentiableOn IM (IB.prod IG) p s) (hq : MDifferentiableOn IM (IB.prod IG) q s)
    (hpq : ∀ x ∈ s, proj G P (p x) = proj G P (q x))
    (hph : ∀ x ∈ s, ∀ v, mfderiv IM (IB.prod IG) p x v ∈ horizontalDistribution A (p x))
    (hqh : ∀ x ∈ s, ∀ v, mfderiv IM (IB.prod IG) q x v ∈ horizontalDistribution A (q x))
    {x₁ : M} (hx₁ : x₁ ∈ s) :
    ∀ᶠ x in 𝓝 x₁, q x = op ((fiberCoord G P (proj G P (p x₁)) (p x₁))⁻¹ *
      fiberCoord G P (proj G P (p x₁)) (q x₁)) • p x := by
  set b₁ := proj G P (p x₁)
  -- On the open set `O` of points of `s` over the base set at `b₁`, `q = p · k`, where `k` is read
  -- off the fibre coordinates at `b₁`.
  let k : M → G := fun x ↦ (fiberCoord G P b₁ (p x))⁻¹ * fiberCoord G P b₁ (q x)
  let O := s ∩ p ⁻¹' {y | proj G P y ∈ (trivializationAt G P b₁).baseSet}
  have hO : IsOpen O := hp.continuousOn.isOpen_inter_preimage hs
    ((trivializationAt G P b₁).open_baseSet.preimage
      ((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous))
  have hx₁O : x₁ ∈ O := ⟨hx₁, mem_baseSet_trivializationAt G P b₁⟩
  have hqk : ∀ x ∈ O, q x = op (k x) • p x := fun x hx ↦
    eq_op_smul_inv_fiberCoord_mul_fiberCoord (hpq x hx.1) hx.2
  have hpd (x : M) (hx : x ∈ O) : MDifferentiableAt IM (IB.prod IG) p x :=
    (hp x hx.1).mdifferentiableAt (hs.mem_nhds hx.1)
  have hkd (x : M) (hx : x ∈ O) : MDifferentiableAt IM IG k x := by
    have hqx : proj G P (q x) ∈ (trivializationAt G P b₁).baseSet := hpq x hx.1 ▸ hx.2
    have hfp := ((contMDiffAt_fiberCoord (n := 1) (IB := IB) (IF := IG) hx.2).mdifferentiableAt
      one_ne_zero).comp x (hpd x hx)
    have hfq := ((contMDiffAt_fiberCoord (n := 1) (IB := IB) (IF := IG) hqx).mdifferentiableAt
      one_ne_zero).comp x ((hq x hx.1).mdifferentiableAt (hs.mem_nhds hx.1))
    exact ((contMDiff_mul IG 1).mdifferentiableAt one_ne_zero).comp x
      ((((contMDiff_inv IG 1).mdifferentiableAt one_ne_zero).comp x hfp).prodMk hfq)
  -- Both `p` and `q = p · k` are horizontal on `O`, so `dk = 0` there.
  have hk0 (x : M) (hx : x ∈ O) : mfderiv IM IG k x = 0 := by
    have heq : q =ᶠ[𝓝 x] fun y ↦ op (k y) • p y := eventually_of_mem (hO.mem_nhds hx) hqk
    ext v
    have hqv : mpullback (F := EG) IM (IB.prod IG) q A.val x ![v] = 0 := by
      rw [mpullback_apply_one]
      exact mem_horizontalDistribution.1 (hqh x hx.1 v)
    rw [heq.mpullback_eq, mpullback_apply_one] at hqv
    rw [zero_apply]
    exact (hA.mfderiv_op_smul_mem_horizontalDistribution_iff_of_mem (hpd x hx) (hkd x hx)
      (hph x hx.1 v)).1 (mem_horizontalDistribution.2 hqv)
  -- Hence `k` is constant near `x₁`, with value the element in the statement.
  filter_upwards [hO.mem_nhds hx₁O, MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
    (fun x hx ↦ (hkd x hx).mdifferentiableWithinAt) hO hk0 hx₁O] with x hx hkx
  rw [hqk x hx, hkx]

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
  -- The element `D x` carrying `p x` to `q x`, read in the trivialization at the base point.
  let D : M → G := fun x ↦
    (fiberCoord G P (proj G P (p x)) (p x))⁻¹ * fiberCoord G P (proj G P (p x)) (q x)
  have hD (x : M) (a : G) (h : q x = op a • p x) : D x = a := by
    simp only [D, h]
    exact inv_fiberCoord_mul_fiberCoord_op_smul (mem_baseSet_trivializationAt G P _) a
  -- `D` is locally constant on `s`, hence constant on the preconnected set `s`.
  have hloc : IsLocallyConstant (s.domRestrict D) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
      (continuous_subtypeVal.tendsto z).eventually (p := fun x ↦ D x = D z) ?_
    filter_upwards [hA.eventually_eq_op_smul_of_mfderiv_mem_horizontalDistribution hs hp hq hpq
      hph hqh z.property] with x hx
    exact hD x _ hx
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs'
  intro x hx
  have hDx : D x = g := (hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩).trans (hD x₀ g hg)
  rw [← hDx]
  exact eq_op_smul_inv_fiberCoord_mul_fiberCoord (hpq x hx)
    (mem_baseSet_trivializationAt G P _)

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
