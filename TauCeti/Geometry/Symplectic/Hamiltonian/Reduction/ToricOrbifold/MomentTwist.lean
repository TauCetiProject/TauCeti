/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Gradient
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Twist
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Interior
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isotropy

/-!
# Moment twists of toric orbifolds

Let `σ`, `π : G → T` and `μ` present a toric orbifold
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`): the group `G` acts on `P`, the orbifold is
`P / K` for the kernel `K` of the surjection `π` onto the commutative group `T`, and
`μ : P → 𝔱*` is the moment map, invariant under `G`. The torus `T = G / K` acts on `P / K`. For a
map `k : 𝔱* → 𝔱`, the **moment twist** of `k` is the bijection

`[x] ↦ exp (k (μ x)) • [x]`

of `P / K`, which moves each point by the element of `T` that `k` assigns to its moment value. So
`[x]` goes to `[g • x]` for any `g : G` with `π g = exp (k (μ x))`. It is the moment twist
`TauCeti.momentTwist` of the action of `T` on `P / K`, for the moment map induced by `μ`, so it
commutes with the action of `T`, preserves the moment map, and moment twists compose by adding.

**Gradients give automorphisms.** A linear section of `dπ` lifts `exp ∘ k ∘ μ` to a map `γ : P → G`,
smooth where `k` is, and `y ↦ γ y • y` is a lift of the moment twist to `P`. Although `G` need not
be commutative, where `γ` is differentiable at `x` and `k` at `μ x` this lift pulls `σ` back at `x`
to

`σ(v, w) + b' (dk b) - b (dk b')`, where `b = dμ(v)` and `b' = dμ(w)`,

since the orbits of `G` are isotropic. If `k` is smooth and the gradient of a function `F`, with
`dF_c = (b ↦ b (k c))`, on an open set containing the image of `μ`, then `dk` is symmetric there and
the moment twist is an automorphism of the toric orbifold.

**From local to global.** Let the orbifold be compact and connected, with moment polytope `Δ`, and
let `W` be an open set of `𝔱*` such that `W ∩ interior Δ` is simply connected or empty, for instance
convex. A self-map of `P / K` which near every moment value in `W` is the moment twist of a smooth
gradient is the moment twist of one smooth gradient over all of `W`. Indeed the points of `P` with
trivial stabilizer in `G` are dense, so two of the local gradients have the same exponential on the
common part of their domains in `Δ`, and `TauCeti.exists_hasFDerivAt_eqOn_mulInvariantExp_of_convex`
combines them. The set `W` may meet the boundary of `Δ`, over which the stabilizers of the action of
the torus `T` on `P / K` are nontrivial.
Cutting off the potential extends the map from a closed subset of `W` to an automorphism of the
whole orbifold.

## Main definitions

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.momentTwist`: the moment twist of `k`.

## Main results

All are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `momentTwist_mk`: the value of the moment twist at the class of a point.
* `momentTwist_momentTwist`, `momentTwist_trans`: moment twists compose by adding.
* `momentTwist_mk_smul`, `apply_eq_of_momentTwist_mk_eq`: moment twists commute with the action of
  the torus and preserve the moment map.
* `momentTwist_mk_eq_momentTwist_mk_iff`: two moment twists agree at `[x]` exactly when the group
  elements differ by an element of the isotropy group of `T` at `[x]`.
* `eval₂_mfderiv_smul_self`: the form under a lift of a moment twist.
* `isToricOrbifoldIso_momentTwist`: the moment twist of a gradient, smooth on an open set containing
  the image of `μ`, is an automorphism.
* `forall_momentTwist_mk_eq_iff`: if `G` acts properly and `P / K` is connected, then for maps `k`
  continuous over an open set `V` of moment values, the moment twist of `k` over `V` determines
  `exp ∘ k` at the values of `μ` in `V`, and conversely.
* `exists_hasFDerivAt_forall_eq_momentTwist`: maps which are locally moment twists of gradients are
  moment twists of gradients.
* `exists_isToricOrbifoldIso_forall_eq`: such maps extend from closed sets of moment values to
  automorphisms of the whole orbifold.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7
  (the uniqueness of compact symplectic toric orbifolds).
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339 (the case of manifolds).
-/

public section

noncomputable section

open Filter Function Module MulAction NormedSpace Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] contMDiffSMulOneOfInfty

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  [T2Space T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

/-! ### Moment twists of the orbit space -/

/-- The action of `T` on `P / K` through the isomorphism `T ≃ G ⧸ K`. -/
private abbrev torusAction (h : σ.IsToricOrbifoldPresentation I π μ) :
    MulAction T (Quotient (orbitRel π.ker P)) :=
  MulAction.compHom (orbitRel.Quotient π.ker P)
    (QuotientGroup.quotientKerEquivOfSurjective π h.surjective_hom).symm.toMonoidHom

/-- The moment map induced by `μ` on `P / K`. -/
private def quotientMomentMap (h : σ.IsToricOrbifoldPresentation I π μ) :
    Quotient (orbitRel π.ker P) → Dual ℝ (GroupLieAlgebra IT T) :=
  TauCeti.MulAction.orbitRelQuotientLift μ fun (g : π.ker) x ↦ h.apply_smul_eq (g : G) x

omit [FiniteDimensional ℝ ET] [T2Space T] in
private theorem quotientMomentMap_mk (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    h.quotientMomentMap (Quotient.mk _ x) = μ x :=
  TauCeti.MulAction.orbitRelQuotientLift_mk x

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] [T2Space T] in
/-- The element `π g` of `T` moves the class of `x` to the class of `g • x`. -/
private theorem smul_mk (h : σ.IsToricOrbifoldPresentation I π μ) (g : G) (x : P) :
    letI := h.torusAction
    π g • (Quotient.mk _ x : Quotient (orbitRel π.ker P)) = Quotient.mk _ (g • x) := by
  rw [torusAction, MulAction.compHom_smul_def, MulEquiv.coe_toMonoidHom,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_symm_apply]
  exact orbitRel.Quotient.mk_smul_mk π.ker g x

omit [FiniteDimensional ℝ ET] [T2Space T] in
private theorem quotientMomentMap_smul (h : σ.IsToricOrbifoldPresentation I π μ) (t : T)
    (q : Quotient (orbitRel π.ker P)) :
    letI := h.torusAction
    h.quotientMomentMap (t • q) = h.quotientMomentMap q := by
  obtain ⟨g, rfl⟩ := h.surjective_hom t
  induction q using Quotient.inductionOn with
  | h x => rw [h.smul_mk, h.quotientMomentMap_mk, h.quotientMomentMap_mk, h.apply_smul_eq]

/-- **Moment twists of a toric orbifold.** Let `σ`, `π : G → T` and `μ` present the toric orbifold
`P / K`, where `K` is the kernel of `π`. The moment twist of a map `k : 𝔱* → 𝔱` is the bijection of
`P / K` that moves the class of `x` by the element `exp (k (μ x))` of `T`, that is, to the class of
`g • x` for any `g : G` with `π g = exp (k (μ x))`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.momentTwist_mk`). It is the moment twist
`TauCeti.momentTwist` of the action of `T = G ⧸ K` on `P / K`, for the moment map induced by `μ`.
As `μ` is invariant, its inverse is the moment twist of `-k`. -/
def momentTwist (h : σ.IsToricOrbifoldPresentation I π μ) (k : StrongDual ℝ ET → ET) :
    Quotient (orbitRel π.ker P) ≃ Quotient (orbitRel π.ker P) :=
  letI := h.torusAction
  { toFun := TauCeti.momentTwist IT T h.quotientMomentMap k
    invFun := TauCeti.momentTwist IT T h.quotientMomentMap (-k)
    left_inv := TauCeti.momentTwist_neg_momentTwist h.quotientMomentMap_smul k
    right_inv q := by
      simpa using TauCeti.momentTwist_neg_momentTwist h.quotientMomentMap_smul (-k) q }

private theorem coe_momentTwist (h : σ.IsToricOrbifoldPresentation I π μ)
    (k : StrongDual ℝ ET → ET) :
    letI := h.torusAction
    ⇑(h.momentTwist k) = TauCeti.momentTwist IT T h.quotientMomentMap k :=
  rfl

/-- The moment twist of `k` carries the class of `x` to that of `g • x` if `π g = exp (k (μ x))`. -/
theorem momentTwist_mk (h : σ.IsToricOrbifoldPresentation I π μ) {k : StrongDual ℝ ET → ET} {x : P}
    {g : G} (hg : π g = mulInvariantExp (I := IT) (G := T)
      (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra IT T)) :
    h.momentTwist k (Quotient.mk _ x) = Quotient.mk _ (g • x) := by
  let _ : MulAction T (Quotient (orbitRel π.ker P)) := h.torusAction
  rw [h.coe_momentTwist, TauCeti.momentTwist_apply, h.quotientMomentMap_mk, ← hg, h.smul_mk]

/-- The inverse of the moment twist of `k` is the moment twist of `-k`. -/
@[simp]
theorem momentTwist_symm (h : σ.IsToricOrbifoldPresentation I π μ) (k : StrongDual ℝ ET → ET) :
    (h.momentTwist k).symm = h.momentTwist (-k) :=
  -- Both are built from the same maps underlying `TauCeti.momentTwist`.
  Equiv.ext fun _ ↦ rfl

/-- The moment twist of `k` fixes the class of every point `x` with `k (μ x) = 0`. -/
theorem momentTwist_mk_of_eq_zero (h : σ.IsToricOrbifoldPresentation I π μ)
    {k : StrongDual ℝ ET → ET} {x : P} (hx : k (LinearMap.toContinuousLinearMap (μ x)) = 0) :
    h.momentTwist k (Quotient.mk _ x) = Quotient.mk _ x := by
  let _ : MulAction T (Quotient (orbitRel π.ker P)) := h.torusAction
  rw [h.coe_momentTwist]
  exact TauCeti.momentTwist_apply_of_eq_zero (by rwa [h.quotientMomentMap_mk])

/-- The moment twist of the zero map is the identity. -/
@[simp]
theorem momentTwist_zero (h : σ.IsToricOrbifoldPresentation I π μ) :
    h.momentTwist 0 = Equiv.refl _ :=
  Equiv.ext fun q ↦ by
    let _ : MulAction T (Quotient (orbitRel π.ker P)) := h.torusAction
    rw [h.coe_momentTwist, TauCeti.momentTwist_zero]
    rfl

/-- **Moment twists compose by adding**, pointwise. -/
@[simp]
theorem momentTwist_momentTwist (h : σ.IsToricOrbifoldPresentation I π μ)
    (k k' : StrongDual ℝ ET → ET) (q : Quotient (orbitRel π.ker P)) :
    h.momentTwist k (h.momentTwist k' q) = h.momentTwist (k + k') q := by
  let _ : MulAction T (Quotient (orbitRel π.ker P)) := h.torusAction
  rw [h.coe_momentTwist, h.coe_momentTwist, h.coe_momentTwist]
  exact TauCeti.momentTwist_momentTwist h.quotientMomentMap_smul k k' q

/-- **Moment twists compose by adding.** -/
theorem momentTwist_trans (h : σ.IsToricOrbifoldPresentation I π μ)
    (k k' : StrongDual ℝ ET → ET) :
    (h.momentTwist k).trans (h.momentTwist k') = h.momentTwist (k + k') :=
  Equiv.ext fun q ↦ by rw [Equiv.trans_apply, momentTwist_momentTwist, add_comm]

/-- **Moment twists commute with the torus action.** If the moment twist of `k` carries the class of
`x₁` to that of `x₂`, and `π g₁ = π g₂`, then it carries the class of `g₁ • x₁` to that of
`g₂ • x₂`. -/
theorem momentTwist_mk_smul (h : σ.IsToricOrbifoldPresentation I π μ) {k : StrongDual ℝ ET → ET}
    {g₁ g₂ : G} (hg : π g₁ = π g₂) {x₁ x₂ : P}
    (hx : h.momentTwist k (Quotient.mk _ x₁) = Quotient.mk _ x₂) :
    h.momentTwist k (Quotient.mk _ (g₁ • x₁)) = Quotient.mk _ (g₂ • x₂) := by
  let _ : MulAction T (Quotient (orbitRel π.ker P)) := h.torusAction
  rw [← h.smul_mk g₁ x₁, ← h.smul_mk g₂ x₂, ← hg, ← hx, h.coe_momentTwist]
  exact TauCeti.momentTwist_smul h.quotientMomentMap_smul k (π g₁) _

/-- **Moment twists preserve the moment map.** If the moment twist of `k` carries the class of `x₁`
to that of `x₂`, then `μ x₁ = μ x₂`. -/
theorem apply_eq_of_momentTwist_mk_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {k : StrongDual ℝ ET → ET} {x₁ x₂ : P}
    (hx : h.momentTwist k (Quotient.mk _ x₁) = Quotient.mk _ x₂) : μ x₁ = μ x₂ := by
  let _ : MulAction T (Quotient (orbitRel π.ker P)) := h.torusAction
  rw [← h.quotientMomentMap_mk x₁, ← h.quotientMomentMap_mk x₂, ← hx, h.coe_momentTwist]
  exact (TauCeti.apply_momentTwist_eq h.quotientMomentMap_smul k _).symm

/-- **When two moment twists agree at a point.** The moment twists of `k` and `k'` agree at the
class of `x` exactly when `exp (k (μ x))` and `exp (k' (μ x))` differ by an element of the image in
`T` of the stabilizer of `x`, the isotropy group of `T` at the class of `x`. -/
theorem momentTwist_mk_eq_momentTwist_mk_iff (h : σ.IsToricOrbifoldPresentation I π μ)
    {k k' : StrongDual ℝ ET → ET} {x : P} :
    h.momentTwist k (Quotient.mk _ x) = h.momentTwist k' (Quotient.mk _ x) ↔
      (mulInvariantExp (I := IT) (G := T)
          (k' (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra IT T))⁻¹ *
        mulInvariantExp (I := IT) (G := T)
          (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra IT T) ∈
        (stabilizer G x).map π := by
  let _ : MulAction T (Quotient (orbitRel π.ker P)) := h.torusAction
  obtain ⟨g, hg⟩ := h.surjective_hom (mulInvariantExp (I := IT) (G := T)
    (k (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra IT T))
  obtain ⟨g', hg'⟩ := h.surjective_hom (mulInvariantExp (I := IT) (G := T)
    (k' (LinearMap.toContinuousLinearMap (μ x)) : GroupLieAlgebra IT T))
  rw [h.momentTwist_mk hg, h.momentTwist_mk hg', ← hg, ← hg', ← map_inv, ← map_mul,
    π.apply_mem_map_stabilizer_iff]
  -- Translate by `π g'`, which acts on the orbits of `ker π`.
  simp only [← h.smul_mk, map_inv, mul_smul, inv_smul_eq_iff]

/-! ### Smooth lifts and the form under a moment twist -/

/-- Let `γ : P → G` with `π (γ y) = exp (k (μ y))` near `x`, with `γ` differentiable at `x` and `k`
differentiable at `μ x`. The left translate of `dγ_x v` to the Lie algebra of `G` is mapped by `dπ`
to `dk (dμ_x v)`. -/
private theorem groupLieAlgebraMap_mfderiv_inv_mul (h : σ.IsToricOrbifoldPresentation I π μ)
    {k : StrongDual ℝ ET → ET} {γ : P → G} {x : P} (hγ : MDifferentiableAt IP I γ x)
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (hγk : ∀ᶠ y in 𝓝 x, π (γ y) = mulInvariantExp (I := IT) (G := T)
      (k (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra IT T)) (v : TangentSpace IP x) :
    π.groupLieAlgebraMap I IT (mfderiv I I ((γ x)⁻¹ * ·) (γ x) (mfderiv IP I γ x v)) =
      fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x)) (mvfderiv IP
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x v) := by
  have : IsMulCommutative T := ⟨⟨mul_comm⟩⟩
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  set c : P → StrongDual ℝ ET := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hc : MDifferentiableAt IP 𝓘(ℝ, StrongDual ℝ ET) c x :=
    h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp)
  -- `π (γ(x)⁻¹ γ(y)) = exp (k (μ y) - k (μ x))` near `x`.
  have heq : (fun y ↦ π ((γ x)⁻¹ * γ y)) =ᶠ[𝓝 x]
      (fun w : ET ↦ mulInvariantExp (I := IT) (G := T) (w : GroupLieAlgebra IT T)) ∘
        fun y ↦ k (c y) - k (c x) := by
    filter_upwards [hγk] with y hy
    rw [map_mul, map_inv, hy, hγk.self_of_nhds, inv_mul_eq_iff_eq_mul, comp_apply]
    -- The sum in `ET` is the sum in the Lie algebra `𝔱 = ET`.
    exact (congrArg (fun w : ET ↦ mulInvariantExp (I := IT) (G := T) (w : GroupLieAlgebra IT T))
      (add_sub_cancel (k (c x)) (k (c y)))).symm.trans
        (GroupLieAlgebra.mulInvariantExp_add (I := IT) (G := T) _ _)
  have hkc : HasMFDerivAt IP 𝓘(ℝ, ET) (fun y ↦ k (c y) - k (c x)) x
      ((fderiv ℝ k (c x)).comp (mfderiv IP 𝓘(ℝ, StrongDual ℝ ET) c x)) :=
    ((hk.hasFDerivAt.sub_const (k (c x))).hasMFDerivAt).comp x hc.hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, ET) IT
      (fun w : ET ↦ mulInvariantExp (I := IT) (G := T) (w : GroupLieAlgebra IT T))
      (k (c x) - k (c x)) (ContinuousLinearMap.id ℝ ET) := by
    rw [sub_self]
    exact hasMFDerivAt_mulInvariantExp_zero
  have hmul : MDifferentiableAt I I ((γ x)⁻¹ * ·) (γ x) :=
    (contMDiff_mul_left (n := 1)).mdifferentiableAt one_ne_zero
  have hL := mfderiv_comp_apply_of_eq x (g := π) (y := 1)
    (h.contMDiff_hom.mdifferentiableAt (by simp)) (hmul.comp x hγ) (inv_mul_cancel (γ x)) v
  rw [mfderiv_comp_apply x hmul hγ] at hL
  -- `mvfderiv` is `mfderiv` read through the identity `fromTangentSpace`.
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  -- `dπ` is the differential of `π` at `1` by definition.
  exact ((π.groupLieAlgebraMap_apply I _).trans hL.symm).trans
    congr($(heq.mfderiv_eq.trans (hexp.comp x hkc).mfderiv) v)

/-- **The form under a moment twist.** Let `γ : P → G` be a lift of `exp ∘ k ∘ μ`, that is,
`π (γ y) = exp (k (μ y))` for `y` near `x`, so that `y ↦ γ y • y` is a lift of the moment twist of
`k` near `x`. If `γ` is differentiable at `x` and `k` at `μ x`, then at `x` this lift pulls `σ`
back to

`σ(v, w) + b' (dk b) - b (dk b')`, where `b = dμ_x(v)` and `b' = dμ_x(w)`.

The elements of `G` preserve `σ`, the orbit directions are isotropic, and they pair with the other
vectors through the differential of the moment map. The group `G` need not be commutative. -/
theorem eval₂_mfderiv_smul_self (h : σ.IsToricOrbifoldPresentation I π μ)
    {k : StrongDual ℝ ET → ET} {γ : P → G} {x : P} (hγ : MDifferentiableAt IP I γ x)
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (hγk : ∀ᶠ y in 𝓝 x, π (γ y) = mulInvariantExp (I := IT) (G := T)
      (k (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra IT T))
    (v w : TangentSpace IP x) :
    σ.eval₂ (γ x • x) (mfderiv IP IP (fun y ↦ γ y • y) x v) (mfderiv IP IP (fun y ↦ γ y • y) x w) =
      σ.eval₂ x v w +
        mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x w
          (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x))
            (mvfderiv IP
              (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x v)) -
        mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x v
          (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x))
            (mvfderiv IP
              (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x w)) := by
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  -- `ξ u ∈ 𝔤` is the left translate of `dγ_x u`, and `d(γ y • y) u = d(γ x •) (ξ_P + u)`.
  set ξ : TangentSpace IP x → GroupLieAlgebra I G :=
    fun u ↦ mfderiv I I ((γ x)⁻¹ * ·) (γ x) (mfderiv IP I γ x u)
  have hd (u : TangentSpace IP x) : mfderiv IP IP (fun y ↦ γ y • y) x u =
      mfderiv IP IP (fun y : P ↦ γ x • y) x (fundamentalVectorField IP (ξ u) x + u) := by
    have hA : MDifferentiableAt (I.prod IP) IP (fun q : G × P ↦ q.1 • q.2) (γ x, x) :=
      (ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := ∞)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply (f := fun y ↦ (γ y, id y)) x hA (hγ.prodMk mdifferentiableAt_id) u
    rw [mfderiv_smul_apply, mfderiv_prodMk hγ mdifferentiableAt_id, mfderiv_id] at h1
    rw [map_add]
    -- `h1` is the goal up to reducing `id x`, the identity map and the projections of
    -- `(dγ_x).prod id`. These are not rewritten with `ContinuousLinearMap.prod_apply`: the tangent
    -- space of `G × P` at `(γ x, x)` is the product of the tangent spaces only by definition.
    exact h1
  have hpair (u u' : TangentSpace IP x) : σ.eval₂ x (fundamentalVectorField IP (ξ u) x) u' =
      mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x u'
        (fderiv ℝ k (LinearMap.toContinuousLinearMap (μ x))
          (mvfderiv IP
            (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x u)) := by
    rw [← h.mvfderiv_toContinuousLinearMap_apply]
    exact congrArg _ (h.groupLieAlgebraMap_mfderiv_inv_mul hγ hk hγk u)
  have horb : σ.eval₂ x (fundamentalVectorField IP (ξ v) x) (fundamentalVectorField IP (ξ w) x) =
      0 :=
    h.isEquivariantMomentMap.toIsMomentMap.eval₂_fundamentalVectorField_eq_zero_of_apply_smul_eq
      (z := x) (fun g ↦ by rw [h.apply_smul_eq]) (ξ v) (ξ w)
  rw [hd v, hd w, SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) h.mpullback_smul]
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right, horb]
  rw [SmoothBundleForm.eval₂_swap σ x v (fundamentalVectorField IP (ξ w) x), hpair v w, hpair w v]
  ring

/-- **Moment twists by gradients preserve the form.** Let `γ : P → G` be a lift of `exp ∘ k ∘ μ`
near `x`, differentiable at `x`, and let `k` be the gradient of a function `F : 𝔱* → ℝ` near `μ x`,
with `dF_c = (b ↦ b (k c))`, and differentiable at `μ x`. Then `y ↦ γ y • y` pulls `σ` back to
itself at `x`. -/
theorem eval₂_mfderiv_smul_self_of_hasFDerivAt (h : σ.IsToricOrbifoldPresentation I π μ)
    {k : StrongDual ℝ ET → ET} {F : StrongDual ℝ ET → ℝ} {γ : P → G} {x : P}
    (hF : ∀ᶠ c in 𝓝 (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET),
      HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c)
    (hγ : MDifferentiableAt IP I γ x)
    (hk : DifferentiableAt ℝ k (LinearMap.toContinuousLinearMap (μ x)))
    (hγk : ∀ᶠ y in 𝓝 x, π (γ y) = mulInvariantExp (I := IT) (G := T)
      (k (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra IT T))
    (v w : TangentSpace IP x) :
    σ.eval₂ (γ x • x) (mfderiv IP IP (fun y ↦ γ y • y) x v) (mfderiv IP IP (fun y ↦ γ y • y) x w) =
      σ.eval₂ x v w := by
  rw [h.eval₂_mfderiv_smul_self hγ hk hγk, apply_fderiv_comm_of_eventually_hasFDerivAt hF hk,
    add_sub_cancel_right]

omit [T2Space T] in
/-- The map `x ↦ exp (k (μ x))` lifts from `T` to `G`, smoothly where `k` is smooth: compose `k`
with a linear section of `dπ` and the exponential of `G`. -/
private theorem exists_apply_eq_mulInvariantExp (h : σ.IsToricOrbifoldPresentation I π μ)
    (k : StrongDual ℝ ET → ET) :
    haveI := IT.t2Space_of_lieGroup (G := T) ∞
    ∃ γ : P → G, (∀ y, π (γ y) = mulInvariantExp (I := IT) (G := T)
        (k (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra IT T)) ∧
      ∀ y, ContDiffAt ℝ ∞ k (LinearMap.toContinuousLinearMap (μ y)) → ContMDiffAt IP I ∞ γ y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space T := IT.t2Space_of_lieGroup ∞
  -- The Lie algebras are the model spaces `E` and `ET` by definition.
  let D : E →L[ℝ] ET := π.groupLieAlgebraMap I IT
  obtain ⟨s, hs⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 h.surjective_groupLieAlgebraMap)
  let s' : ET →L[ℝ] E := LinearMap.toContinuousLinearMap s
  refine ⟨fun y ↦ mulInvariantExp (I := I) (G := G)
    (s' (k (LinearMap.toContinuousLinearMap (μ y))) : GroupLieAlgebra I G), fun y ↦ ?_,
    fun y hy ↦ ?_⟩
  · exact (π.map_mulInvariantExp h.contMDiff_hom _).trans
      (congrArg (fun v : ET ↦ mulInvariantExp (I := IT) (G := T) (v : GroupLieAlgebra IT T))
        (LinearMap.congr_fun hs _))
  · have hs' : ContMDiffAt 𝓘(ℝ, StrongDual ℝ ET) 𝓘(ℝ, E) ∞ (s' ∘ k)
        (LinearMap.toContinuousLinearMap (μ y)) := (s'.contDiff.contDiffAt.comp _ hy).contMDiffAt
    exact (contMDiff_mulInvariantExp (I := I) (G := G)).contMDiffAt.comp y
      (ContMDiffAt.comp (g := s' ∘ k)
        (f := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) y hs'
        h.contMDiff_toContinuousLinearMap.contMDiffAt)

/-- **Smooth symplectic lifts of moment twists.** Let `k` be smooth on an open set `V` of `𝔱*`, and
the gradient there of a function `F`. The moment twist of `k` has a lift `f : P → P` which is
smooth and pulls `σ` back to itself at every point whose moment value lies in `V`. -/
theorem exists_isSymplecticMapOn_forall_mk_eq_momentTwist (h : σ.IsToricOrbifoldPresentation I π μ)
    {V : Set (StrongDual ℝ ET)} (hV : IsOpen V) {k : StrongDual ℝ ET → ET}
    {F : StrongDual ℝ ET → ℝ} (hk : ContDiffOn ℝ ∞ k V)
    (hF : ∀ c ∈ V, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) :
    ∃ f : P → P,
      ContMDiffOn IP IP ∞ f
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ⁻¹' V) ∧
      σ.IsSymplecticMapOn σ f
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ⁻¹' V) ∧
      ∀ y, Quotient.mk _ (f y) = h.momentTwist k (Quotient.mk _ y) := by
  obtain ⟨γ, hγk, hγ⟩ := h.exists_apply_eq_mulInvariantExp k
  have hγ' (y : P) (hy : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ V) :=
    hγ y (hk.contDiffAt (hV.mem_nhds hy))
  refine ⟨fun y ↦ γ y • y, fun y hy ↦ ?_, isSymplecticMapOn_iff.2 fun y hy v w ↦ ?_,
    fun y ↦ (h.momentTwist_mk (hγk y)).symm⟩
  · exact ((ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := ∞)).contMDiffAt.comp y
      ((hγ' y hy).prodMk contMDiffAt_id)).contMDiffWithinAt
  · exact h.eval₂_mfderiv_smul_self_of_hasFDerivAt (eventually_of_mem (hV.mem_nhds hy) hF)
      ((hγ' y hy).mdifferentiableAt (by simp))
      ((hk.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)) (.of_forall hγk) v w

/-- **Moment twists by gradients are automorphisms of the toric orbifold.** Let `σ`, `π : G → T` and
`μ` present the toric orbifold `P / K`, where `K` is the kernel of `π`, and let `k : 𝔱* → 𝔱` be
smooth on an open set `V` containing the image of `μ`, and there the gradient of a function `F`,
`dF_c = (b ↦ b (k c))`. Then the moment twist `[x] ↦ exp (k (μ x)) • [x]` is an isomorphism of the
toric orbifold `P / K` with itself. -/
theorem isToricOrbifoldIso_momentTwist (h : σ.IsToricOrbifoldPresentation I π μ)
    {V : Set (StrongDual ℝ ET)} (hV : IsOpen V)
    (hμV : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ V)
    {k : StrongDual ℝ ET → ET} {F : StrongDual ℝ ET → ℝ} (hk : ContDiffOn ℝ ∞ k V)
    (hF : ∀ c ∈ V, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) :
    IsToricOrbifoldIso σ π μ σ π μ (h.momentTwist k) where
  isOrbitSpaceSymplecticMap := by
    obtain ⟨f, hf, hfσ, hfk⟩ := h.exists_isSymplecticMapOn_forall_mk_eq_momentTwist hV hk hF
    rw [preimage_eq_univ_iff.2 (range_subset_iff.2 hμV)] at hf hfσ
    exact (isSymplecticMapOn_univ.1 hfσ).isOrbitSpaceSymplecticMap (contMDiffOn_univ.1 hf) hfk
  mk_smul hg _ _ hx := h.momentTwist_mk_smul hg hx
  apply_eq hx := h.apply_eq_of_momentTwist_mk_eq hx

/-! ### Moment twists determine the exponential of `k` -/

/-- **A moment twist determines `exp ∘ k`.** Let `P / K` be connected and let `G` act properly. If
`k` and `k'` are continuous on the values of `μ` in an open set `V` of `𝔱*`, their moment twists
agree at the classes of the points over `V` exactly when `exp ∘ k` and `exp ∘ k'` agree at the
values of `μ` in `V`. At the
points with trivial stabilizer the moved class determines the element of `T`, and these points are
dense. -/
theorem forall_momentTwist_mk_eq_iff [I.Boundaryless] [IP.Boundaryless] [ProperSMul G P]
    [PreconnectedSpace (orbitRel.Quotient π.ker P)] (h : σ.IsToricOrbifoldPresentation I π μ)
    {V : Set (StrongDual ℝ ET)} (hV : IsOpen V) {k k' : StrongDual ℝ ET → ET}
    (hk : ContinuousOn k
      (V ∩ range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)))
    (hk' : ContinuousOn k'
      (V ∩ range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))) :
    (∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ V →
        h.momentTwist k (Quotient.mk _ y) = h.momentTwist k' (Quotient.mk _ y)) ↔
      ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ V →
        mulInvariantExp (I := IT) (G := T)
            (k (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra IT T) =
          mulInvariantExp (I := IT) (G := T)
            (k' (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra IT T) := by
  refine ⟨fun heq ↦ ?_, fun heq y hy ↦ h.momentTwist_mk_eq_momentTwist_mk_iff.2 ?_⟩
  · have hc := h.contMDiff_toContinuousLinearMap.continuous
    have hcont {l : StrongDual ℝ ET → ET} (hl : ContinuousOn l
        (V ∩ range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))) :
        ContinuousOn (fun y ↦ mulInvariantExp (I := IT) (G := T)
          (l (LinearMap.toContinuousLinearMap (μ y)) : GroupLieAlgebra IT T))
          ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ⁻¹' V) :=
      (contMDiff_mulInvariantExp (I := IT) (G := T)).continuous.comp_continuousOn
        (hl.comp hc.continuousOn fun y hy ↦ ⟨hy, mem_range_self y⟩)
    refine EqOn.of_subset_closure (fun y hy ↦ ?_) (hcont hk) (hcont hk') inter_subset_left
      (h.dense_setOf_stabilizer_eq_bot.open_subset_closure_inter (hV.preimage hc))
    have hy' := h.momentTwist_mk_eq_momentTwist_mk_iff.1 (heq y hy.1)
    rw [hy.2.out, Subgroup.map_bot, Subgroup.mem_bot] at hy'
    exact (inv_mul_eq_one.1 hy').symm
  · rw [heq y hy, inv_mul_cancel]
    exact one_mem _

/-! ### Local moment twists combine into one -/

section Compact

variable [I.Boundaryless] [IP.Boundaryless] [CompactSpace T]
  [CompactSpace (Quotient (orbitRel π.ker P))] [PreconnectedSpace (Quotient (orbitRel π.ker P))]

/-- **Maps which are locally moment twists by gradients are moment twists by gradients.** Let `σ`,
`π : G → T` and `μ` present the toric orbifold `P / K`, compact and connected, for a compact
connected torus `T`, with moment polytope `Δ = μ(P)`. Let `W` be an open set of `𝔱*` which meets the
interior of `Δ` in a simply connected or empty set, for instance a convex one, and let `φ` be a
self-map of `P / K` which near every value `μ x ∈ W` is the moment twist of a smooth gradient. Then
there are smooth `k : 𝔱* → 𝔱` and `F` on `W`, with `dF_c = (b ↦ b (k c))`, such that `φ` is the
moment twist of `k` at the classes of all points over `W`. The set `W` may meet the boundary of `Δ`,
over which the stabilizers of the action of `T` on `P / K` are nontrivial. -/
theorem exists_hasFDerivAt_forall_eq_momentTwist [PreconnectedSpace T]
    (h : σ.IsToricOrbifoldPresentation I π μ) {W : Set (StrongDual ℝ ET)} (hW : IsOpen W)
    (hWc : (W ∩ interior
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))).Nonempty →
      IsSimplyConnected (W ∩ interior
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))))
    {φ : Quotient (orbitRel π.ker P) → Quotient (orbitRel π.ker P)}
    (hφ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) ∈ W →
      ∃ V : Set (StrongDual ℝ ET), IsOpen V ∧ LinearMap.toContinuousLinearMap (μ x) ∈ V ∧
        ∃ (k : StrongDual ℝ ET → ET) (F : StrongDual ℝ ET → ℝ), ContDiffOn ℝ ∞ k V ∧
          (∀ c ∈ V, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) ∧
          ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ V →
            φ (Quotient.mk _ y) = h.momentTwist k (Quotient.mk _ y)) :
    ∃ (k : StrongDual ℝ ET → ET) (F : StrongDual ℝ ET → ℝ), ContDiffOn ℝ ∞ k W ∧
      ContDiffOn ℝ ∞ F W ∧ (∀ c ∈ W, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) ∧
      ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ W →
        φ (Quotient.mk _ y) = h.momentTwist k (Quotient.mk _ y) := by
  have : IsMulCommutative T := ⟨⟨mul_comm⟩⟩
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := h.properSMul
  set c : P → StrongDual ℝ ET := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hloc (a : StrongDual ℝ ET) (ha : a ∈ W ∩ range c) : ∃ V : Set (StrongDual ℝ ET),
      IsOpen V ∧ a ∈ V ∧ ∃ (k : StrongDual ℝ ET → ET) (F : StrongDual ℝ ET → ℝ),
        ContDiffOn ℝ ∞ k V ∧
        (∀ c ∈ V, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) ∧
        ∀ y, c y ∈ V → φ (Quotient.mk _ y) = h.momentTwist k (Quotient.mk _ y) := by
    obtain ⟨haW, x, rfl⟩ := ha
    exact hφ x haW
  choose! V hV hxV k F hk hdF hφk using hloc
  obtain ⟨k', F', hk', hF', hdF', hkk'⟩ := exists_hasFDerivAt_eqOn_mulInvariantExp_of_convex
    (I := IT) (G := T) h.isCompact_range_toContinuousLinearMap.isClosed
    (LinearMap.convex_range_toContinuousLinearMap_iff.2 h.convex_range)
    h.range_subset_closure_interior_range hW hWc hV hxV hk hdF
    fun a ha b hb d hd ↦ by
      -- Over `V a ∩ V b`, the moment twists of both gradients are `φ`.
      obtain ⟨x, rfl⟩ := interior_subset hd.2
      exact (h.forall_momentTwist_mk_eq_iff ((hV a ha).inter (hV b hb))
        ((hk a ha).continuousOn.mono fun _ hc ↦ hc.1.1)
        ((hk b hb).continuousOn.mono fun _ hc ↦ hc.1.2)).1
        (fun y hy ↦ (hφk a ha y hy.1).symm.trans (hφk b hb y hy.2)) x hd.1
  refine ⟨k', F', hk', hF', hdF', fun y hy ↦ ?_⟩
  have hy' : c y ∈ W ∩ range c := ⟨hy, mem_range_self y⟩
  rw [hφk _ hy' y (hxV _ hy'), h.momentTwist_mk_eq_momentTwist_mk_iff, inv_mul_eq_one.2]
  · exact one_mem _
  · exact hkk' _ hy' _ ⟨⟨hxV _ hy', hy⟩, hy'.2⟩

/-- **Local automorphisms extend from closed sets to the whole orbifold.** In the situation of
`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_hasFDerivAt_forall_eq_momentTwist`, let
`A ⊆ W` be closed. Then some automorphism `ψ` of the toric orbifold `P / K` agrees with `φ` at the
classes of the points over an open neighbourhood `O` of `A`, and is the identity at the classes of
the points over the complement of a closed subset `D` of `W`. In the uniqueness theorem of Lerman
and Tolman such automorphisms correct local isomorphisms, defined over the sets of a cover of the
polytope, so that they agree on overlaps. -/
theorem exists_isToricOrbifoldIso_forall_eq [PreconnectedSpace T]
    (h : σ.IsToricOrbifoldPresentation I π μ) {W A : Set (StrongDual ℝ ET)} (hW : IsOpen W)
    (hA : IsClosed A) (hAW : A ⊆ W)
    (hWc : (W ∩ interior
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))).Nonempty →
      IsSimplyConnected (W ∩ interior
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))))
    {φ : Quotient (orbitRel π.ker P) → Quotient (orbitRel π.ker P)}
    (hφ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) ∈ W →
      ∃ V : Set (StrongDual ℝ ET), IsOpen V ∧ LinearMap.toContinuousLinearMap (μ x) ∈ V ∧
        ∃ (k : StrongDual ℝ ET → ET) (F : StrongDual ℝ ET → ℝ), ContDiffOn ℝ ∞ k V ∧
          (∀ c ∈ V, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) ∧
          ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ V →
            φ (Quotient.mk _ y) = h.momentTwist k (Quotient.mk _ y)) :
    ∃ (ψ : Quotient (orbitRel π.ker P) ≃ Quotient (orbitRel π.ker P))
      (O D : Set (StrongDual ℝ ET)), IsToricOrbifoldIso σ π μ σ π μ ψ ∧
      IsOpen O ∧ A ⊆ O ∧ IsClosed D ∧ D ⊆ W ∧
      (∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ O →
        ψ (Quotient.mk _ y) = φ (Quotient.mk _ y)) ∧
      ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∉ D →
        ψ (Quotient.mk _ y) = Quotient.mk _ y := by
  obtain ⟨k, F, hk, -, hF, hφk⟩ := h.exists_hasFDerivAt_forall_eq_momentTwist hW hWc hφ
  obtain ⟨k', F', O, D, hO, hAO, hD, hDW, hk', hF', hkk', hk0⟩ :=
    exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed hW hA hAW hk hF
  refine ⟨h.momentTwist k', O ∩ W, D, h.isToricOrbifoldIso_momentTwist isOpen_univ
    (fun _ ↦ mem_univ _) hk'.contDiffOn fun c _ ↦ hF' c, hO.inter hW,
    subset_inter hAO hAW, hD, hDW, fun y hy ↦ ?_, fun y hy ↦ h.momentTwist_mk_of_eq_zero (hk0 _ hy)⟩
  rw [hφk y hy.2, h.momentTwist_mk_eq_momentTwist_mk_iff, hkk' hy.1, inv_mul_cancel]
  exact one_mem _

end Compact

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
