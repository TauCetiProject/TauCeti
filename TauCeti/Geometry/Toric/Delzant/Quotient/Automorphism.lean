/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LocalMorphism
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic
public import TauCeti.Geometry.Toric.Delzant.Quotient.ResidualTorus

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Countable
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.OrbifoldTwist
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.RealExtension
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Twist
import TauCeti.LinearAlgebra.Basis.Span.Extend

/-!
# Automorphisms of toric orbifolds are gradient moment twists

Let `i : N →+ V` be an integral lattice and `(u, c)` a facet presentation of a polytope `Δ ⊆ V*`,
with linearly independent active real normals at each point of `Δ` and real normals spanning `V`;
for instance the presentation `(m j • u j, m j * c j)` of a rational simple polytope with labels
`m j`. Delzant's construction gives a level `Z ⊆ ℂ^ι` with an action of the torus `(ℝ / 2πℤ)^ι`,
and the toric orbifold `Z / K`, where `K` is the kernel of the homomorphism
`π : (ℝ / 2πℤ)^ι → T = V / 2π i(N)`, with moment map `μ : Z / K → V*`.

Let `φ` be a morphism of toric orbifolds from `Z / K` to itself over an open set `U` of moment
values (`TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn`): over `U` it has smooth symplectic local
lifts, commutes with `T` and preserves `μ`. Since the fibres of `μ` are the orbits of `T`, such a
map moves each point by an element of `T` depending on its moment value. This file proves that
near every value in `U` this element can be chosen as the image in `T` of `k (μ q)`, where
`k : V* → V` is the gradient of a smooth function
(`TauCeti.Toric.exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn`). This includes the
values on the boundary of `Δ`, over which `T` does not act freely, and the points of `Z / K` with
nontrivial orbifold isotropy group.

Lerman and Tolman use this to show that a compact connected toric orbifold is determined by its
labeled polytope: over small open sets every toric orbifold with labeled polytope `Δ` is isomorphic
to `Z / K`, two local isomorphisms differ by an automorphism of the part of `Z / K` over their
overlap, and gradient twists can be cut off and extended.

**The proof.** Extend the normals active at a moment value `y₀` to a basis `(i(u_j))_(j ∈ A)` of
`V`. The points of `Z` whose coordinates outside `A` are positive real numbers form a slice for `K`,
parametrized by an open subset of `ℂ^A`, and the parametrization is symplectic. A local lift of `φ`
is moved back into the slice by smooth angles in the Lie algebra of `K`, which does not change the
pullback of the symplectic form. So `φ` induces on `ℂ^A` an equivariant correspondence with a smooth
symplectic germ. It has countable values, since only countably many elements of `K` are supported on
`A`. By `TauCeti.exists_hasFDerivAt_rel_weightRotation_halfSqRadii` it is a gradient twist.

## Main results

* `TauCeti.Toric.exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn`: morphisms from the
  toric orbifold of a simple presentation to itself, over an open set of moment values, are near
  every moment value twists by gradients.
* `TauCeti.Toric.IsRationalSimple.exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn`:
  the same for the toric orbifold of a labeled polytope.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Haefliger and É. Salem, *Actions of tori on orbifolds*, Ann. Global Anal. Geom. 9 (1991),
  37–59.
-/

public section

noncomputable section

open Module Set Real Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosAutomorphism : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### Slices of the kernel torus at a basis of normals -/

section Slice

variable {A : Set ι} [Fintype A] (b : Basis A ℝ V)

variable (c) in
/-- The covector `y` with `⟨y, b_j⟩ = s_j + c_j` for every `j ∈ A`. -/
private def sliceMoment (s : A → ℝ) : StrongDual ℝ V :=
  b.constrL fun j ↦ s j + c j

omit [FiniteDimensional ℝ V] [Fintype A] in
private theorem sliceMoment_basis (s : A → ℝ) (j : A) : sliceMoment c b s (b j) = s j + c j :=
  b.constrL_basis _ j

omit [FiniteDimensional ℝ V] [Fintype A] in
private theorem sliceMoment_eq (y : StrongDual ℝ V) :
    sliceMoment c b (fun j ↦ y (b j) - c j) = y :=
  ContinuousLinearMap.coe_injective (b.ext fun j ↦ by simp [sliceMoment_basis])

private theorem contDiff_sliceMoment : ContDiff ℝ ∞ (sliceMoment c b) :=
  ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
    |>.contDiff.comp (contDiff_id.add (contDiff_const (c := fun j : A ↦ c j)))

variable (i u c) in
/-- The slice of the kernel torus at the basis `b` of normals: the point of `ℂ^ι` with the
coordinates of `w` in `A`, and with nonnegative real coordinates outside `A`, of the moduli
prescribed by the moment value. -/
private def slice (w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  realExtension (fun w j ↦ √(2 * (sliceMoment c b (halfSqRadii w) (i (u j)) - c j))) w

variable (i u c) in
/-- The half squared radii `s` of the points of the slice: outside `A`, the corresponding covector
satisfies the facet inequalities strictly. -/
private def sliceRadii : Set (A → ℝ) :=
  {s | ∀ j ∉ A, c j < sliceMoment c b s (i (u j))}

omit [Fintype A] in
private theorem isOpen_sliceRadii : IsOpen (sliceRadii i u c b) := by
  have := Fintype.ofFinite A
  simp only [sliceRadii, ofPred_forall]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) ?_
  exact (contDiff_sliceMoment b).continuous.clm_apply continuous_const

variable {b} {w : EuclideanSpace ℝ A × EuclideanSpace ℝ A}

private theorem contDiffAt_slice (hw : halfSqRadii w ∈ sliceRadii i u c b) :
    ContDiffAt ℝ ∞ (slice i u c b) w :=
  contDiffAt_realExtension fun j hj ↦ ContDiffAt.sqrt (contDiffAt_const.mul
    ((((contDiff_sliceMoment b).comp contDiff_halfSqRadii).contDiffAt.clm_apply
      contDiffAt_const).sub contDiffAt_const)) (by linarith [hw j hj])

private theorem stdSymplecticForm_fderiv_slice (hw : halfSqRadii w ∈ sliceRadii i u c b)
    (v v' : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    stdSymplecticForm (fderiv ℝ (slice i u c b) w v) (fderiv ℝ (slice i u c b) w v') =
      stdSymplecticForm v v' :=
  stdSymplecticForm_fderiv_realExtension
    ((contDiffAt_slice hw).differentiableAt (by simp)) v v'

omit [FiniteDimensional ℝ V] in
private theorem slice_weightRotation (ξ : A → ℝ) :
    slice i u c b (weightRotation ξ w) =
      weightRotation (Function.extend Subtype.val ξ 0) (slice i u c b w) :=
  realExtension_weightRotation fun _ _ ↦ by simp only [halfSqRadii_weightRotation]

variable (hb : ∀ j : A, b j = i (u j))
include hb

omit [FiniteDimensional ℝ V] [Fintype A] in
/-- The moment value of the points of the slice. -/
private theorem slice_moment (hw : halfSqRadii w ∈ sliceRadii i u c b) (j : ι) :
    ((slice i u c b w).1 j ^ 2 + (slice i u c b w).2 j ^ 2) / 2 + c j =
      sliceMoment c b (halfSqRadii w) (i (u j)) := by
  rw [← halfSqRadii_apply]
  exact halfSqRadii_realExtension_sqrt_add
    (y := fun w j ↦ sliceMoment c b (halfSqRadii w) (i (u j)))
    (fun j ↦ by rw [← hb j, sliceMoment_basis]) (fun j hj ↦ (hw j hj).le) j

omit [FiniteDimensional ℝ V] [Fintype A] in
private theorem slice_mem_delzantLevel (hw : halfSqRadii w ∈ sliceRadii i u c b) :
    slice i u c b w ∈ delzantLevel i u c :=
  mem_delzantLevel_of_forall_eq (slice_moment hb hw)

omit [Fintype A] in
/-- **Angles of the kernel torus making coordinates positive.** Let `F` be a smooth map into `ℂ^ι`
near `w₀` whose coordinates outside `A` do not vanish at `w₀`. There are smooth angles in the Lie
algebra of the kernel torus which rotate the coordinates of `F` outside `A` to positive real
numbers: the normals in `A` form a basis, so the angles outside `A` can be prescribed. -/
private theorem exists_linearCombination_eq_zero_and_weightRotation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {w₀ : E} (hF : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ F w)
    (hne : ∀ j ∉ A, complexCoordCLM j (F w₀) ≠ 0) :
    ∃ t : E → ι → ℝ, (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ t w) ∧
      (∀ w, Fintype.linearCombination ℝ (fun j ↦ i (u j)) (t w) = 0) ∧
      ∀ᶠ w in 𝓝 w₀, ∀ j ∉ A, (weightRotation (-t w) (F w)).1 j = √(2 * halfSqRadii (F w) j) ∧
        (weightRotation (-t w) (F w)).2 j = 0 := by
  classical
  have hphase (j : ι) : ∃ ψ : E → ℝ, (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ ψ w) ∧ ∀ᶠ w in 𝓝 w₀, j ∉ A →
      complexCoordCLM j (F w) = ‖complexCoordCLM j (F w)‖ * Complex.exp (ψ w * Complex.I) := by
    by_cases hj : j ∈ A
    · exact ⟨0, .of_forall fun _ ↦ contDiffAt_const, .of_forall fun _ h ↦ (h hj).elim⟩
    · obtain ⟨ψ, hψ, h⟩ := exists_eventually_contDiffAt_eq_norm_mul_exp_ofReal_mul_I
        (hF.mono fun w hw ↦ (complexCoordCLM j).contDiff.contDiffAt.comp w hw) (hne j hj)
      exact ⟨ψ, hψ, h.mono fun _ h _ ↦ h⟩
  choose ψ hψ hFψ using hphase
  -- The angles outside `A` are the phases `ψ_j`; those in `A` cancel their image in `V`.
  set X : E → V := fun w ↦ ∑ j : {j // j ∉ A}, ψ j w • i (u j)
  set t : E → ι → ℝ := fun w j ↦ if h : j ∈ A then -b.coord ⟨j, h⟩ (X w) else ψ j w
  refine ⟨t, ?_, fun w ↦ ?_, ?_⟩
  · filter_upwards [eventually_all.2 hψ] with w hw
    have hX : ContDiffAt ℝ ∞ X w := ContDiffAt.sum fun j _ ↦ (hw j).smul contDiffAt_const
    refine contDiffAt_pi.2 fun j ↦ ?_
    by_cases hj : j ∈ A
    · simp only [t, hj, dite_true]
      exact ((LinearMap.toContinuousLinearMap (b.coord ⟨j, hj⟩)).contDiff.contDiffAt.comp w hX).neg
    · simpa only [t, hj, dite_false] using hw j
  · rw [Fintype.linearCombination_apply, ← Fintype.sum_subtype_add_sum_subtype (· ∈ A)]
    have h₁ : ∑ j : {j // j ∈ A}, t w j • i (u j) = -X w := by
      rw [← b.sum_repr (X w), ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.refl _) _ _ fun j ↦ ?_
      simp only [t, j.property, dite_true, neg_smul, Equiv.refl_apply, Basis.coord_apply]
      rw [← hb j]
    have h₂ : ∑ j : {j // j ∉ A}, t w j • i (u j) = X w :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [t, j.property, dite_false]
    rw [h₁, h₂, neg_add_cancel]
  · filter_upwards [eventually_all.2 hFψ] with w hw j hj
    have h : complexCoordCLM j (weightRotation (-t w) (F w)) =
        (√(2 * halfSqRadii (F w) j) : ℝ) := by
      rw [complexCoordCLM_weightRotation, ← norm_complexCoordCLM, hw j hj, Pi.neg_apply]
      simp only [t, hj, dite_false]
      rw [mul_left_comm, ← Complex.exp_add, ← hw j hj]
      simp
    rw [complexCoordCLM_apply, complexEuclideanEquivRealProd_symm_apply] at h
    generalize weightRotation (-t w) (F w) = x at h ⊢
    exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

omit [Fintype A] hb in
/-- If `θ` takes values in the Lie algebra of the kernel torus, and the half squared radii of `F`
are those of the slice, then the velocities of `θ` are orthogonal to those of the half squared
radii. -/
private theorem fderiv_dotProduct_fderiv_halfSqRadii_eq_zero
    {F : EuclideanSpace ℝ A × EuclideanSpace ℝ A → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ} (hθ : DifferentiableAt ℝ θ w)
    (hθβ : ∀ w, Fintype.linearCombination ℝ (fun j ↦ i (u j)) (θ w) = 0)
    (hFμ : ∀ᶠ w in 𝓝 w, ∀ j, halfSqRadii (F w) j + c j =
      sliceMoment c b (halfSqRadii w) (i (u j))) (v v' : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    fderiv ℝ θ w v ⬝ᵥ fderiv ℝ (fun w ↦ halfSqRadii (F w)) w v' = 0 := by
  have := Fintype.ofFinite A
  have hy := ((contDiff_sliceMoment (c := c) b).comp contDiff_halfSqRadii).contDiffAt
    (x := w) |>.differentiableAt (by simp)
  have h₁ : (fun w ↦ halfSqRadii (F w)) =ᶠ[𝓝 w] fun w j ↦
      sliceMoment c b (halfSqRadii w) (i (u j)) - c j :=
    hFμ.mono fun w h ↦ funext fun j ↦ eq_sub_of_add_eq (h j)
  have h₂ (j : ι) : fderiv ℝ (fun w ↦ halfSqRadii (F w)) w v' j =
      fderiv ℝ (sliceMoment c b ∘ halfSqRadii) w v' (i (u j)) := by
    have h := hasFDerivAt_pi.2 fun j ↦ ((ContinuousLinearMap.apply ℝ ℝ (i (u j))).hasFDerivAt.comp
      w hy.hasFDerivAt).sub_const (c j)
    rw [h₁.fderiv_eq]
    exact congrFun (congrArg (· v') h.fderiv) j
  have h₃ : Fintype.linearCombination ℝ (fun j ↦ i (u j)) (fderiv ℝ θ w v) = 0 := by
    have h := (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ
      fun j ↦ i (u j))).hasFDerivAt.comp w hθ.hasFDerivAt
    have h0 := h.congr_of_eventuallyEq (f₁ := fun _ ↦ 0) (.of_forall fun w ↦ by simp [hθβ w])
    exact congrArg (· v) (h0.unique (hasFDerivAt_const 0 w))
  simp only [dotProduct, h₂]
  simpa [Fintype.linearCombination_apply] using
    congrArg (fderiv ℝ (sliceMoment c b ∘ halfSqRadii) w v') h₃

/-- **Normalization by the kernel torus.** Let `F` be a smooth map into `ℂ^ι` near a point `w₀` of
the slice, which preserves the standard symplectic forms and has the moment values of the slice.
Rotating it by smooth angles in the Lie algebra of the kernel torus moves it into the slice, and
this gives a smooth map `G` near `w₀` which preserves the standard symplectic form. -/
private theorem exists_slice_eq_weightRotation
    {F : EuclideanSpace ℝ A × EuclideanSpace ℝ A → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {w₀ : EuclideanSpace ℝ A × EuclideanSpace ℝ A} (hw₀ : halfSqRadii w₀ ∈ sliceRadii i u c b)
    (hF : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ F w)
    (hFσ : ∀ᶠ w in 𝓝 w₀, ∀ v v',
      stdSymplecticForm (fderiv ℝ F w v) (fderiv ℝ F w v') = stdSymplecticForm v v')
    (hFμ : ∀ᶠ w in 𝓝 w₀, ∀ j, halfSqRadii (F w) j + c j =
      sliceMoment c b (halfSqRadii w) (i (u j))) :
    ∃ (G : EuclideanSpace ℝ A × EuclideanSpace ℝ A → EuclideanSpace ℝ A × EuclideanSpace ℝ A)
      (t : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ),
      (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ G w) ∧
      (∀ᶠ w in 𝓝 w₀, ∀ v v',
        stdSymplecticForm (fderiv ℝ G w v) (fderiv ℝ G w v') = stdSymplecticForm v v') ∧
      ∀ᶠ w in 𝓝 w₀, Fintype.linearCombination ℝ (fun j ↦ i (u j)) (t w) = 0 ∧
        slice i u c b (G w) = weightRotation (-t w) (F w) := by
  classical
  have hne : ∀ j ∉ A, complexCoordCLM j (F w₀) ≠ 0 := fun j hj ↦ by
    rw [complexCoordCLM_apply, ne_eq, complexEuclideanEquivRealProd_symm_apply_eq_zero_iff]
    linarith [hFμ.self_of_nhds j, hw₀ j hj]
  obtain ⟨t, ht, htβ, htF⟩ := exists_linearCombination_eq_zero_and_weightRotation hb hF hne
  -- `G` consists of the coordinates in `A` of the rotated map `F'`.
  set F' := fun w ↦ weightRotation (-t w) (F w)
  set G := fun w ↦ coordRestrict A (F' w)
  have hF' : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ F' w := by
    filter_upwards [ht, hF] with w hw hFw
    exact contDiff_weightRotation.contDiffAt.comp w (hw.neg.prodMk hFw)
  have hG : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ G w := by
    filter_upwards [hF'] with w hw
    exact (coordRestrict A).contDiff.contDiffAt.comp w hw
  have hGs : ∀ᶠ w in 𝓝 w₀, halfSqRadii (G w) = halfSqRadii w := by
    filter_upwards [hFμ] with w hw
    ext j
    have h := hw j
    rw [← hb j, sliceMoment_basis, add_left_inj, ← halfSqRadii_weightRotation (-t w)] at h
    rw [halfSqRadii_coordRestrict, h]
  have hGF : ∀ᶠ w in 𝓝 w₀, slice i u c b (G w) = F' w := by
    filter_upwards [htF, hFμ, hGs] with w hw hFw hGw
    refine (eq_realExtension (fun j ↦ ⟨(coordRestrict_apply_fst _ j).symm,
      (coordRestrict_apply_snd _ j).symm⟩) fun j hj ↦ ?_).symm
    rw [hGw, ← hFw j, add_sub_cancel_right]
    exact hw j hj
  refine ⟨G, t, hG, ?_, hGF.mono fun w hw ↦ ⟨htβ w, hw⟩⟩
  have hsr : ∀ᶠ w in 𝓝 w₀, halfSqRadii w ∈ sliceRadii i u c b :=
    continuous_halfSqRadii.continuousAt.preimage_mem_nhds ((isOpen_sliceRadii b).mem_nhds hw₀)
  filter_upwards [ht, hF, hFσ, hG, hGs, hsr, hGF.eventually_nhds, hFμ.eventually_nhds]
    with w hw hFw hFσw hGw hGsw hsw hGFw hFμw v v'
  have hsG : halfSqRadii (G w) ∈ sliceRadii i u c b := hGsw ▸ hsw
  have hd : fderiv ℝ F' w = (fderiv ℝ (slice i u c b) (G w)).comp (fderiv ℝ G w) := by
    rw [← (show slice i u c b ∘ G =ᶠ[𝓝 w] F' from hGFw).fderiv_eq]
    exact fderiv_comp w ((contDiffAt_slice hsG).differentiableAt (by simp))
      (hGw.differentiableAt (by simp))
  have h := stdSymplecticForm_fderiv_weightRotation_comp (hw.neg.differentiableAt (by simp))
    (hFw.differentiableAt (by simp)) v v'
  -- The angles do not contribute, as their velocities lie in the Lie algebra of the kernel torus.
  have hdot := fderiv_dotProduct_fderiv_halfSqRadii_eq_zero (b := b) (c := c) (i := i) (u := u)
    (hw.neg.differentiableAt (by simp)) (fun w ↦ by rw [map_neg, htβ, neg_zero]) hFμw
  rw [hdot, hdot, sub_zero, add_zero] at h
  refine ((stdSymplecticForm_fderiv_slice hsG _ _).symm.trans ?_).trans (h.trans (hFσw v v'))
  -- Fold `F'`, so that `hd` applies.
  change _ = stdSymplecticForm (fderiv ℝ F' w v) (fderiv ℝ F' w v')
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-! ### Equivariant symplectic maps in a slice -/

variable (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
  {φ : DelzantQuotient i u c → DelzantQuotient i u c}

open DelzantQuotient

omit hb in
variable (b φ) in
/-- The relation between the points of the slice induced by a map `φ` of the Delzant quotient: the
class of the point over `w` is sent to the class of the point over `x`. -/
private def SliceRel (w x : EuclideanSpace ℝ A × EuclideanSpace ℝ A) : Prop :=
  ∃ z z' : delzantLevel i u c, (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = slice i u c b w ∧
    (z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = slice i u c b x ∧ φ (mk z) = mk z'

omit [Fintype A] in
private theorem reducedMomentMap_mk_of_eq_slice {z : delzantLevel i u c}
    (hz : (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = slice i u c b w)
    (hw : halfSqRadii w ∈ sliceRadii i u c b) :
    reducedMomentMap hβ (mk z) = sliceMoment c b (halfSqRadii w) :=
  (reducedMomentMap_mk_eq_iff hβ).2 fun j ↦ hz ▸ slice_moment hb hw j

omit [FiniteDimensional ℝ V] [Fintype A] hb in
private theorem halfSqRadii_slice_apply (j : A) :
    halfSqRadii (slice i u c b w) j = halfSqRadii w j :=
  halfSqRadii_realExtension_of_mem _ w j.property

omit [Fintype A] in
/-- The relation induced on the slice by a map of the Delzant quotient that preserves the moment
map preserves the half squared radii. -/
private theorem SliceRel.halfSqRadii_eq {x : EuclideanSpace ℝ A × EuclideanSpace ℝ A}
    (hφμ : reducedMomentMap hβ (c := c) ⁻¹' {sliceMoment c b (halfSqRadii w)} ⊆
      {q | reducedMomentMap hβ (φ q) = reducedMomentMap hβ q})
    (hw : halfSqRadii w ∈ sliceRadii i u c b) (h : SliceRel b φ w x) :
    halfSqRadii x = halfSqRadii w := by
  obtain ⟨z, z', hz, hz', hzz'⟩ := h
  have hμ : reducedMomentMap hβ (mk z') = reducedMomentMap hβ (mk z) :=
    hzz' ▸ hφμ (reducedMomentMap_mk_of_eq_slice hb hβ hz hw)
  ext j
  have h := congrArg (· (i (u j))) hμ
  simp only [reducedMomentMap_mk_apply, hz, hz', add_left_inj] at h
  rwa [← halfSqRadii_apply, ← halfSqRadii_apply, halfSqRadii_slice_apply,
    halfSqRadii_slice_apply] at h

omit [Fintype A] in
/-- The relation induced on the slice by a map of the Delzant quotient that preserves the moment
map relates each point to only countably many points: they differ by elements of the kernel torus
supported on the coordinates in `A`. -/
private theorem countable_setOf_sliceRel (hi : IsIntegralLattice i)
    (hφμ : reducedMomentMap hβ (c := c) ⁻¹' {sliceMoment c b (halfSqRadii w)} ⊆
      {q | reducedMomentMap hβ (φ q) = reducedMomentMap hβ q})
    (hw : halfSqRadii w ∈ sliceRadii i u c b) : {x | SliceRel b φ w x}.Countable := by
  rcases {x | SliceRel b φ w x}.eq_empty_or_nonempty with h | ⟨x₁, hx₁⟩
  · simp [h]
  have hs₁ := hx₁.halfSqRadii_eq hb hβ hφμ hw
  obtain ⟨z₁, y₁, hz₁, hy₁, h₁⟩ := hx₁
  have := Fintype.ofFinite A
  have := hi.finite
  have : Countable N := .of_moduleFinite (R := ℤ)
  have hA : LinearIndepOn ℝ (fun j ↦ i (u j)) A := by
    simpa only [LinearIndepOn, ← hb] using b.linearIndependent
  refine ((countable_ker_facetTorusHom_inf_pi (p := 2 * π) hA).image fun θ ↦
    coordRestrict A (torusRotation θ (slice i u c b x₁))).mono fun x hx ↦ ?_
  have hs := SliceRel.halfSqRadii_eq hb hβ hφμ hw hx
  obtain ⟨z, y, hz, hy, h⟩ := hx
  obtain rfl : z = z₁ := Subtype.ext (hz.trans hz₁.symm)
  obtain ⟨θ, hθ, hθy⟩ := mk_eq_mk_iff.1 (h.symm.trans h₁)
  have hθx : torusRotation θ (slice i u c b x₁) = slice i u c b x := by
    rw [← hy₁, ← hy, ← hθy, coe_vadd_delzantLevel]
  refine ⟨θ, AddSubgroup.mem_inf.2 ⟨hθ, (AddSubgroup.mem_pi _).2 fun j (hj : j ∉ A) ↦ ?_⟩, ?_⟩
  · -- Outside `A` the two points have the same positive real coordinates.
    refine (torusRotation_apply_eq_self_iff_apply θ (slice i u c b x₁) j).1 ?_ (Or.inl ?_)
    · rw [hθx]
      simp [slice, hj, hs, hs₁]
    · rw [slice, realExtension_fst_of_notMem _ _ hj, hs₁]
      exact (Real.sqrt_pos.2 (by linarith [hw j hj])).ne'
  · exact (congrArg (coordRestrict A) hθx).trans (coordRestrict_realExtension _ x)

omit [FiniteDimensional ℝ V] hb in
/-- The relation induced on the slice by a map of the Delzant quotient that commutes with the torus
is equivariant under the rotations. -/
private theorem SliceRel.rotate {x : EuclideanSpace ℝ A × EuclideanSpace ℝ A} {ξ : A → ℝ}
    (hφT : ∀ (θ : ι → AddCircle (2 * π)) (z : delzantLevel i u c),
      (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = slice i u c b w →
        φ (θ +ᵥ mk z) = θ +ᵥ φ (mk z)) (h : SliceRel b φ w x) :
    SliceRel b φ (weightRotation ξ w) (weightRotation ξ x) := by
  obtain ⟨z, z', hz, hz', h⟩ := h
  set θ : ι → AddCircle (2 * π) := fun j ↦ ((-Function.extend Subtype.val ξ 0) j : ℝ)
  have hθ : torusRotation θ = weightRotation (Function.extend Subtype.val ξ 0) := by
    rw [torusRotation_coe, neg_neg]
  refine ⟨θ +ᵥ z, θ +ᵥ z', ?_, ?_, ?_⟩
  · rw [coe_vadd_delzantLevel, hθ, hz, slice_weightRotation]
  · rw [coe_vadd_delzantLevel, hθ, hz', slice_weightRotation]
  · rw [← vadd_mk, hφT θ z hz, h, vadd_mk]

omit [Fintype ι] [FiniteDimensional ℝ V] hb in
/-- If `κ` is the gradient of a function `f` of the half squared radii, then `-Σ_j κ_j b_j` is the
gradient of the function `y ↦ -f ((⟨y, b_j⟩ - c_j)_j)` of the moment value. -/
private theorem hasFDerivAt_neg_comp_sub {κ : (A → ℝ) → A → ℝ} {f : (A → ℝ) → ℝ}
    {y : StrongDual ℝ V} (h : HasFDerivAt f (∑ j, κ (fun j ↦ y (b j) - c j) j •
      (ContinuousLinearMap.proj j : (A → ℝ) →L[ℝ] ℝ)) (fun j ↦ y (b j) - c j)) :
    HasFDerivAt (fun y : StrongDual ℝ V ↦ -f fun j ↦ y (b j) - c j)
      (NormedSpace.inclusionInDoubleDual ℝ V (-∑ j, κ (fun j ↦ y (b j) - c j) j • b j)) y := by
  have hL : HasFDerivAt (fun (y : StrongDual ℝ V) (j : A) ↦ y (b j) - c j)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.apply ℝ ℝ (b j)) y :=
    hasFDerivAt_pi.2 fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.sub_const _
  refine (h.comp y hL).neg.congr_fderiv ?_
  ext y'
  simp [NormedSpace.dual_def]

/-- If a map of the Delzant quotient that commutes with the torus relates a point `w` of the slice
to its rotation by the angles `ξ`, then on the classes with the moment value of `w` it is the action
of the elements `[t]` of the torus with `Σ_j t_j i(u_j) = -Σ_j ξ_j b_j`. -/
private theorem SliceRel.eq_vadd {q : DelzantQuotient i u c}
    (hφT : ∀ (θ : ι → AddCircle (2 * π)) q',
      reducedMomentMap hβ q' = reducedMomentMap hβ q → φ (θ +ᵥ q') = θ +ᵥ φ q')
    (hw : halfSqRadii w ∈ sliceRadii i u c b)
    (hq : sliceMoment c b (halfSqRadii w) = reducedMomentMap hβ q) {ξ : A → ℝ}
    (h : SliceRel b φ w (weightRotation ξ w)) {t : ι → ℝ}
    (ht : Fintype.linearCombination ℝ (fun j ↦ i (u j)) t = -∑ j, ξ j • b j) :
    φ q = (fun j ↦ (t j : AddCircle (2 * π))) +ᵥ q := by
  classical
  obtain ⟨z, z', hz, hz', h⟩ := h
  -- The class `q` is a translate of the class of a point of the slice.
  have hzq : reducedMomentMap hβ (mk z) = reducedMomentMap hβ q :=
    (reducedMomentMap_mk_of_eq_slice hb hβ hz hw).trans hq
  obtain ⟨θ, hθ⟩ := (reducedMomentMap_eq_reducedMomentMap_iff hβ).1 hzq.symm
  induction θ using QuotientAddGroup.induction_on with | H θ =>
  rw [coe_vadd] at hθ
  -- The rotation of the slice by `ξ` is the action of an element with the image of `t` in `V`.
  set ζ : ι → ℝ := -Function.extend Subtype.val ξ 0
  have hz'ζ : (fun j ↦ (ζ j : AddCircle (2 * π))) +ᵥ z = z' := Subtype.ext (by
    rw [coe_vadd_delzantLevel, torusRotation_coe, neg_neg, hz, hz', slice_weightRotation])
  have hζ : Fintype.linearCombination ℝ (fun j ↦ i (u j)) ζ =
      Fintype.linearCombination ℝ (fun j ↦ i (u j)) t := by
    rw [ht, Fintype.linearCombination_apply, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun j hj ↦ ?_) fun j ↦ ?_).symm
    · simp [ζ, Function.extend_val_apply' (Subtype.range_val (s := A) ▸ hj)]
    · simp [ζ, hb]
  have hker : (fun j ↦ (ζ j : AddCircle (2 * π))) - (fun j ↦ (t j : AddCircle (2 * π))) ∈
      (facetTorusHom i u (2 * π)).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, facetTorusHom_coe, facetTorusHom_coe, hζ, sub_self]
  rw [← hθ, hφT θ _ hzq, h, ← hz'ζ, ← sub_add_cancel
    (fun j ↦ (ζ j : AddCircle (2 * π))) (fun j ↦ (t j : AddCircle (2 * π))), add_vadd,
    mk_vadd_of_mem_ker hker, ← vadd_mk, vadd_vadd, vadd_vadd, add_comm θ]

omit [Fintype A] in
/-- Every moment value is that of a point of `ℂ^A`. -/
private theorem exists_halfSqRadii_eq (q : DelzantQuotient i u c) :
    ∃ w : EuclideanSpace ℝ A × EuclideanSpace ℝ A,
      halfSqRadii w = fun j : A ↦ reducedMomentMap hβ q (b j) - c j := by
  rw [← mem_range, range_halfSqRadii]
  exact fun j ↦ sub_nonneg.2 (hb j ▸
    mem_facetPolyhedron.1 (reducedMomentMap_mem_facetPolyhedron hβ q) j)

/-- **Equivariant symplectic maps of the Delzant quotient, in a slice.** Let `φ` be a map of the
Delzant quotient which, over an open set `U` of moment values, commutes with the torus and preserves
the moment map. Let `q₀` be a point over `U` such that the facets active at its moment value lie in
`A`, and suppose that along the slice `φ` has smooth local lifts `F` to the level which preserve the
symplectic form. Then near the moment value of `q₀` the map `φ` is the moment twist by a
gradient. -/
private theorem exists_hasFDerivAt_eq_vadd_of_slice (hi : IsIntegralLattice i)
    {U : Set (StrongDual ℝ V)} (hU : IsOpen U)
    (hφT : ∀ (θ : ι → AddCircle (2 * π)) q, reducedMomentMap hβ q ∈ U → φ (θ +ᵥ q) = θ +ᵥ φ q)
    (hφμ : ∀ q, reducedMomentMap hβ q ∈ U → reducedMomentMap hβ (φ q) = reducedMomentMap hβ q)
    {q₀ : DelzantQuotient i u c} (hq₀ : reducedMomentMap hβ q₀ ∈ U)
    (hA : ∀ j ∉ A, c j < reducedMomentMap hβ q₀ (i (u j)))
    (hlift : ∀ w₀, halfSqRadii w₀ ∈ sliceRadii i u c b → sliceMoment c b (halfSqRadii w₀) ∈ U →
      ∃ F : EuclideanSpace ℝ A × EuclideanSpace ℝ A → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ F w) ∧
        (∀ᶠ w in 𝓝 w₀, ∀ v v',
          stdSymplecticForm (fderiv ℝ F w v) (fderiv ℝ F w v') = stdSymplecticForm v v') ∧
        ∀ᶠ w in 𝓝 w₀, ∃ z z' : delzantLevel i u c,
          (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = slice i u c b w ∧
          (z' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = F w ∧ φ (mk z) = mk z') :
    ∃ (W : Set (StrongDual ℝ V)) (k : StrongDual ℝ V → V) (f : StrongDual ℝ V → ℝ), IsOpen W ∧
      reducedMomentMap hβ q₀ ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ k W ∧ ContDiffOn ℝ ∞ f W ∧
      (∀ y ∈ W, HasFDerivAt f (NormedSpace.inclusionInDoubleDual ℝ V (k y)) y) ∧
      ∀ q, reducedMomentMap hβ q ∈ W → ∀ t : ι → ℝ,
        Fintype.linearCombination ℝ (fun j ↦ i (u j)) t = k (reducedMomentMap hβ q) →
          φ q = (fun j ↦ (t j : AddCircle (2 * π))) +ᵥ q := by
  classical
  set L : StrongDual ℝ V → A → ℝ := fun y j ↦ y (b j) - c j
  have hL : ContDiff ℝ ∞ L :=
    contDiff_pi.2 fun j ↦ (contDiff_id.clm_apply contDiff_const).sub contDiff_const
  obtain ⟨w₀, hw₀ : _ = L _⟩ := exists_halfSqRadii_eq hb hβ q₀
  have hs₀ : halfSqRadii w₀ ∈ sliceRadii i u c b := fun j hj ↦ by
    rw [hw₀, sliceMoment_eq]
    exact hA j hj
  have hU₀ : sliceMoment c b (halfSqRadii w₀) ∈ U := by rwa [hw₀, sliceMoment_eq]
  obtain ⟨F, hF, hFσ, hFφ⟩ := hlift w₀ hs₀ hU₀
  set W₀ : Set (A → ℝ) := sliceRadii i u c b ∩ sliceMoment c b ⁻¹' U
  have hW₀ : IsOpen W₀ :=
    (isOpen_sliceRadii b).inter (hU.preimage (contDiff_sliceMoment b).continuous)
  have hφμ' {w : EuclideanSpace ℝ A × EuclideanSpace ℝ A} (hw : halfSqRadii w ∈ W₀) :
      reducedMomentMap hβ (c := c) ⁻¹' {sliceMoment c b (halfSqRadii w)} ⊆
        {q | reducedMomentMap hβ (φ q) = reducedMomentMap hβ q} :=
    fun q hq ↦ hφμ q (by rw [show reducedMomentMap hβ q = _ from hq]; exact hw.2)
  have hnear : ∀ᶠ w in 𝓝 w₀, halfSqRadii w ∈ W₀ :=
    continuous_halfSqRadii.continuousAt.preimage_mem_nhds (hW₀.mem_nhds ⟨hs₀, hU₀⟩)
  -- Normalize the lift `F` into the slice, and apply the classification in `ℂ^A`.
  obtain ⟨G, t, hG, hGσ, hGF⟩ := exists_slice_eq_weightRotation hb hs₀ hF hFσ (by
    filter_upwards [hFφ, hnear] with w ⟨z, z', hz, hz', h⟩ hw j
    have hzw := reducedMomentMap_mk_of_eq_slice hb hβ hz hw.1
    have hμ := hφμ (mk z) (by rw [hzw]; exact hw.2)
    rw [h, hzw] at hμ
    rw [← hμ, reducedMomentMap_mk_apply, hz', halfSqRadii_apply])
  obtain ⟨V', κ, f, hV', hw₀V', hV'W₀, hκ, hf, hfκ, hrel⟩ :=
    exists_hasFDerivAt_rel_weightRotation_halfSqRadii (r := SliceRel b φ) hW₀
      (fun ξ w hw x h ↦ h.rotate fun θ z hz ↦ hφT θ _ (by
        rw [reducedMomentMap_mk_of_eq_slice hb hβ hz hw.1]; exact hw.2))
      (fun w hw x h ↦ h.halfSqRadii_eq hb hβ (hφμ' hw) hw.1)
      (fun w hw ↦ countable_setOf_sliceRel hb hβ hi (hφμ' hw) hw.1) (x₀ := w₀) ⟨hs₀, hU₀⟩ hG hGσ (by
        filter_upwards [hFφ, hGF] with w ⟨z, z', hz, hz', h⟩ ⟨htw, hw⟩
        exact ⟨z, (fun j ↦ (t w j : AddCircle (2 * π))) +ᵥ z', hz,
          by rw [coe_vadd_delzantLevel, torusRotation_coe, hz', hw], h.trans (mk_vadd_of_mem_ker (by
            rw [AddMonoidHom.mem_ker, facetTorusHom_coe, htw, QuotientAddGroup.mk_zero]) z').symm⟩)
  refine ⟨L ⁻¹' V', fun y ↦ -∑ j, κ (L y) j • b j, fun y ↦ -f (L y), hV'.preimage hL.continuous,
    by rwa [mem_preimage, ← hw₀], fun y hy ↦ ?_, ?_,
    (hf.comp hL.contDiffOn (mapsTo_preimage L V')).neg,
    fun y hy ↦ hasFDerivAt_neg_comp_sub (hfκ _ hy), fun q hq t' ht' ↦ ?_⟩
  · simpa only [mem_preimage, L, sliceMoment_eq] using (hV'W₀ hy).2
  · have h := contDiffOn_pi.1 (hκ.comp hL.contDiffOn (mapsTo_preimage L V'))
    exact (ContDiffOn.sum fun j _ ↦ (h j).smul contDiffOn_const).neg
  · obtain ⟨w, hw : _ = L _⟩ := exists_halfSqRadii_eq hb hβ q
    have hwV : halfSqRadii w ∈ V' := hw ▸ hq
    have hwq : sliceMoment c b (halfSqRadii w) = reducedMomentMap hβ q := by
      rw [hw, sliceMoment_eq]
    exact (hrel w hwV).eq_vadd hb hβ
      (fun θ q' hq' ↦ hφT θ q' (by rw [hq', ← hwq]; exact (hV'W₀ hwV).2)) (hV'W₀ hwV).1 hwq
      (by rw [ht', hw])

end Slice

/-! ### Automorphisms of the toric orbifold of a presentation -/

section Simple

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))

/-- Let `s` be a map from an open subset `O` of a normed space to the level, and `f` a map of the
level whose differential at `s x` preserves the restricted form. If `S` and `F` extend `s` and
`f ∘ s`, as maps into `ℂ^ι`, then their differentials at `x` pull the standard symplectic form of
`ℂ^ι` back to the same form. -/
private theorem stdSymplecticForm_fderiv_eq_of_comp_subtypeVal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : TopologicalSpace.Opens E}
    {s : O → delzantLevel i u c} {f : delzantLevel i u c → delzantLevel i u c}
    {W : Set (delzantLevel i u c)} {F S : E → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hF : F ∘ Subtype.val = Subtype.val ∘ f ∘ s) (hS : S ∘ Subtype.val = Subtype.val ∘ s) {x : O}
    (hFx : DifferentiableAt ℝ F x) (hSx : DifferentiableAt ℝ S x)
    (hsx : letI := delzantLevelChartedSpace hΔ hβ
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s x)
    (hfx : letI := delzantLevelChartedSpace hΔ hβ
      MDifferentiableAt 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) f (s x))
    (hfσ : letI := delzantLevelChartedSpace hΔ hβ
      haveI := isManifold_delzantLevel hΔ hβ ∞
      SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth)
        (SmoothForm.mpullback
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth) f W)
    (hxW : s x ∈ W) (v v' : E) :
    stdSymplecticForm (fderiv ℝ F x v) (fderiv ℝ F x v') =
      stdSymplecticForm (fderiv ℝ S x v) (fderiv ℝ S x v') := by
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  -- Read both sides through the inclusion of `O`, whose differential is surjective.
  obtain ⟨a, rfl⟩ := (bijective_mfderiv_subtype_val (I := 𝓘(ℝ, E)) x).2 v
  obtain ⟨a', rfl⟩ := (bijective_mfderiv_subtype_val (I := 𝓘(ℝ, E)) x).2 v'
  have hval := (contMDiff_subtypeVal (n := 1) (I := 𝓘(ℝ, E)) (U := O) x).mdifferentiableAt
    one_ne_zero
  have hcoe (z) := (contMDiff_coe_delzantLevel hΔ hβ (m := ∞) z).mdifferentiableAt (by simp)
  have hcomp {g : E → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hg : DifferentiableAt ℝ g x)
      (a : TangentSpace 𝓘(ℝ, E) x) : fderiv ℝ g x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val x a) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (g ∘ Subtype.val) x a := by
    rw [mfderiv_comp_apply x hg.mdifferentiableAt hval, mfderiv_eq_fderiv]
    -- The identifications of a normed space with its tangent spaces are the identity.
    rfl
  have h := hfσ.apply hxW
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s x a)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s x a')
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    SymplecticForm.fromTangentSpace_constSmooth_apply,
    SymplecticForm.fromTangentSpace_constSmooth_apply] at h
  simp only [NormedSpace.fromTangentSpace_apply] at h
  rw [← mfderiv_comp_apply (s x) (hcoe _) hfx, ← mfderiv_comp_apply (s x) (hcoe _) hfx,
    ← mfderiv_comp_apply x ((hcoe _).comp _ hfx) hsx,
    ← mfderiv_comp_apply x ((hcoe _).comp _ hfx) hsx,
    ← mfderiv_comp_apply x (hcoe _) hsx, ← mfderiv_comp_apply x (hcoe _) hsx] at h
  rw [Function.comp_assoc] at h
  rw [hcomp hFx, hcomp hFx, hcomp hSx, hcomp hSx, hF, hS]
  exact h

/-- Following the slice by a smooth map `f` of the level that preserves the restricted form gives a
smooth map into `ℂ^ι` that preserves the standard symplectic forms. -/
private theorem exists_contDiffAt_eq_apply_slice {A : Set ι} [Fintype A] {b : Basis A ℝ V}
    (hb : ∀ j : A, b j = i (u j)) {W : Set (delzantLevel i u c)} (hW : IsOpen W)
    {f : delzantLevel i u c → delzantLevel i u c}
    (hf : letI := delzantLevelChartedSpace hΔ hβ
      ContMDiffOn 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞ f W)
    (hfσ : letI := delzantLevelChartedSpace hΔ hβ
      haveI := isManifold_delzantLevel hΔ hβ ∞
      SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth)
        (SmoothForm.mpullback
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth) f W)
    {w₀ : EuclideanSpace ℝ A × EuclideanSpace ℝ A} (hw₀ : halfSqRadii w₀ ∈ sliceRadii i u c b)
    (hW₀ : (⟨slice i u c b w₀, slice_mem_delzantLevel hb hw₀⟩ : delzantLevel i u c) ∈ W) :
    ∃ F : EuclideanSpace ℝ A × EuclideanSpace ℝ A → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ F w) ∧
      (∀ᶠ w in 𝓝 w₀, ∀ v v',
        stdSymplecticForm (fderiv ℝ F w v) (fderiv ℝ F w v') = stdSymplecticForm v v') ∧
      ∀ᶠ w in 𝓝 w₀, ∃ z ∈ W,
        (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = slice i u c b w ∧ f z = F w := by
  classical
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  -- The slice as a smooth map `s` from an open subset `O` of `ℂ^A` to the level.
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ A × EuclideanSpace ℝ A) :=
    ⟨halfSqRadii ⁻¹' sliceRadii i u c b, (isOpen_sliceRadii b).preimage continuous_halfSqRadii⟩
  let s : O → delzantLevel i u c := fun w ↦ ⟨slice i u c b w, slice_mem_delzantLevel hb w.property⟩
  have hs' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ A × EuclideanSpace ℝ A)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ (fun w : O ↦ slice i u c b w) :=
    fun w ↦ contMDiffAt_subtype_iff.2 (contDiffAt_slice w.property).contMDiffAt
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ A × EuclideanSpace ℝ A)
      𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞ s :=
    contMDiff_codRestrict_delzantLevel hΔ hβ hs' _
  have hcoe := contMDiff_coe_delzantLevel hΔ hβ (m := ∞)
  set F : EuclideanSpace ℝ A × EuclideanSpace ℝ A → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun w ↦ if hw : w ∈ O then f (s ⟨w, hw⟩) else 0
  have hFs : F ∘ Subtype.val = Subtype.val ∘ f ∘ s := funext fun w ↦ by
    simp only [F, Function.comp_apply, w.property, dite_true]
  have hnear : ∀ᶠ w in 𝓝 w₀, ∃ hw : w ∈ O, s ⟨w, hw⟩ ∈ W := by
    filter_upwards [(O.isOpen.isOpenMap_subtypeVal _ (hW.preimage hs.continuous)).mem_nhds
      ⟨⟨w₀, hw₀⟩, hW₀, rfl⟩] with _ ⟨w, hw, h⟩
    exact h ▸ ⟨w.property, hw⟩
  have hFsmooth (x : O) (hx : s x ∈ W) : ContDiffAt ℝ ∞ F x := by
    have h : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ A × EuclideanSpace ℝ A)
        𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ (F ∘ Subtype.val) x := by
      rw [hFs]
      exact (hcoe _).comp x ((hf.contMDiffAt (hW.mem_nhds hx)).comp x (hs x))
    exact (contMDiffAt_subtype_iff.1 h).contDiffAt
  refine ⟨F, hnear.mono fun w ⟨hw, hwW⟩ ↦ hFsmooth ⟨w, hw⟩ hwW, ?_, hnear.mono fun w ⟨hw, hwW⟩ ↦
    ⟨s ⟨w, hw⟩, hwW, rfl, by simp only [F, hw, dite_true]⟩⟩
  filter_upwards [hnear] with w ⟨hw, hwW⟩ v v'
  have hsw := contDiffAt_slice (i := i) (u := u) (c := c) (b := b) (w := w) hw
  exact (stdSymplecticForm_fderiv_eq_of_comp_subtypeVal hΔ hβ (x := ⟨w, hw⟩) (S := slice i u c b)
    hFs rfl ((hFsmooth ⟨w, hw⟩ hwW).differentiableAt (by simp)) (hsw.differentiableAt (by simp))
    ((hs _).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hW.mem_nhds hwW)).mdifferentiableAt (by simp)) hfσ hwW v v').trans
      (stdSymplecticForm_fderiv_slice hw v v')

/-- **Automorphisms of the toric orbifold of a presentation are gradient moment twists.** Let
`(u, c)` be a facet presentation in an integral lattice `i : N →+ V`, with linearly independent
active real normals at each point of the polyhedron `Δ` and real normals spanning `V`, and let `Z`
be the level of Delzant's construction, with the kernel `K` of the homomorphism
`π : (ℝ / 2πℤ)^ι → V / 2π i(N)` acting on it. Let `φ` be a morphism from the toric orbifold `Z / K`
to itself over an open set `U ⊆ V*` of moment values. Then near every moment value in `U` there is a
smooth function `f` on an open subset `W` of `U`, with smooth gradient `k : V* → V`, such that `φ`
acts over `W` as the element `k(μ)` of the Lie algebra `V` of the torus: `φ [z] = [t • z]` whenever
`Σ_j t_j i(u_j) = k (μ z)`. -/
theorem exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn (hi : IsIntegralLattice i)
    {U : Set (StrongDual ℝ V)} (hU : IsOpen U)
    {φ : Quotient (MulAction.orbitRel
        (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π))).ker (delzantLevel i u c)) →
      Quotient (MulAction.orbitRel
        (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π))).ker (delzantLevel i u c))}
    (hφ : letI := delzantLevelChartedSpace hΔ hβ
      haveI := isManifold_delzantLevel hΔ hβ ∞
      haveI := hi.discreteTopology_range_smul (2 * π)
      SmoothTwoForm.IsToricOrbifoldMapOn (IT := 𝓘(ℝ, V))
        (SmoothForm.mpullback
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth)
        (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π)))
        (fun z ↦ (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap)
        (SmoothForm.mpullback
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (contMDiff_coe_delzantLevel hΔ hβ) stdSymplecticForm.constSmooth)
        (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π)))
        (fun z ↦ (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)).toLinearMap)
        (ContinuousLinearMap.toLinearMap '' U) φ)
    {z₀ : delzantLevel i u c}
    (hz₀ : DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z₀) ∈ U) :
    ∃ (W : Set (StrongDual ℝ V)) (k : StrongDual ℝ V → V) (f : StrongDual ℝ V → ℝ), IsOpen W ∧
      DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z₀) ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ k W ∧ ContDiffOn ℝ ∞ f W ∧
      (∀ y ∈ W, HasFDerivAt f (NormedSpace.inclusionInDoubleDual ℝ V (k y)) y) ∧
      ∀ z : delzantLevel i u c,
        DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z) ∈ W → ∀ t : ι → ℝ,
          ∑ j, t j • i (u j) = k (DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z)) →
            φ (Quotient.mk _ z) =
              Quotient.mk _ (Multiplicative.ofAdd (fun j ↦ (t j : AddCircle (2 * π))) • z) := by
  let _ := delzantLevelChartedSpace hΔ hβ
  have := isManifold_delzantLevel hΔ hβ ∞
  have := hi.discreteTopology_range_smul (2 * π)
  -- Read `φ` as a map of the Delzant quotient, the quotient by the same orbit relation.
  let e : DelzantQuotient i u c ≃ Quotient (MulAction.orbitRel
      (AddMonoidHom.toMultiplicative (facetTorusHom i u (2 * π))).ker (delzantLevel i u c)) :=
    (DelzantQuotient.homeomorphOrbitRelQuotient i u c).toEquiv
  have he (z) : e (DelzantQuotient.mk z) = Quotient.mk _ z :=
    DelzantQuotient.homeomorphOrbitRelQuotient_mk z
  have hmem {z : delzantLevel i u c}
      (hz : DelzantQuotient.reducedMomentMap hβ (DelzantQuotient.mk z) ∈ U) :=
    mem_image_of_mem ContinuousLinearMap.toLinearMap hz
  have hφe {z z' : delzantLevel i u c} : e.symm (φ (e (DelzantQuotient.mk z))) =
      DelzantQuotient.mk z' ↔ φ (Quotient.mk _ z) = Quotient.mk _ z' := by
    rw [e.symm_apply_eq, he, he]
  -- Extend the normals active at the moment value of `z₀` to a basis of `V` consisting of normals.
  obtain ⟨A, b, hA, hb⟩ := (hΔ _ (DelzantQuotient.reducedMomentMap_mem_facetPolyhedron hβ
    (DelzantQuotient.mk z₀))).exists_basis_of_span_range_eq_top
      (by rw [← Fintype.range_linearCombination, LinearMap.range_eq_top.2 hβ])
  replace hb := fun j ↦ (hb j).symm
  have : Fintype A := Fintype.ofFinite A
  have hφT (θ : ι → AddCircle (2 * π)) (q : DelzantQuotient i u c)
      (hq : DelzantQuotient.reducedMomentMap hβ q ∈ U) :
      e.symm (φ (e (θ +ᵥ q))) = θ +ᵥ e.symm (φ (e q)) := by
    induction q using DelzantQuotient.inductionOn with | h z =>
    obtain ⟨z', hz'⟩ := Quotient.exists_rep (φ (Quotient.mk _ z))
    rw [DelzantQuotient.vadd_mk, hφe.2 hz'.symm, DelzantQuotient.vadd_mk, hφe]
    exact hφ.mk_smul (g₁ := Multiplicative.ofAdd θ) (g₂ := Multiplicative.ofAdd θ) rfl (hmem hq)
      hz'.symm
  have hφμ (q : DelzantQuotient i u c) (hq : DelzantQuotient.reducedMomentMap hβ q ∈ U) :
      DelzantQuotient.reducedMomentMap hβ (e.symm (φ (e q))) =
        DelzantQuotient.reducedMomentMap hβ q := by
    induction q using DelzantQuotient.inductionOn with | h z =>
    obtain ⟨z', hz'⟩ := Quotient.exists_rep (φ (Quotient.mk _ z))
    rw [hφe.2 hz'.symm]
    exact (ContinuousLinearMap.coe_injective (hφ.apply_eq (hmem hq) hz'.symm)).symm
  obtain ⟨W, k, f, hW, hzW, hWU, hk, hf, hfk, h⟩ :=
    exists_hasFDerivAt_eq_vadd_of_slice hb hβ hi hU hφT hφμ hz₀
      (fun j hj ↦ (mem_facetPolyhedron.1 (DelzantQuotient.reducedMomentMap_mem_facetPolyhedron hβ _)
        j).lt_of_ne fun h ↦ hj (hA (mem_activeSet_facetPairing.2 h.symm)))
      fun w₀ hw₀ hwU ↦ by
        obtain ⟨W, hW, hzW, f, hf, hfσ, hfφ⟩ := hφ.exists_lift
          (x := ⟨slice i u c b w₀, slice_mem_delzantLevel hb hw₀⟩)
          (hmem (by rwa [reducedMomentMap_mk_of_eq_slice hb hβ rfl hw₀]))
        obtain ⟨F, hF, hFσ, hFf⟩ := exists_contDiffAt_eq_apply_slice hΔ hβ hb hW hf hfσ hw₀ hzW
        exact ⟨F, hF, hFσ, hFf.mono fun w ⟨z, hz, hzw, hfz⟩ ↦
          ⟨z, f z, hzw, hfz, hφe.2 (hfφ z hz).symm⟩⟩
  exact ⟨W, k, f, hW, hzW, hWU, hk, hf, hfk, fun z hz t ht ↦ hφe.1 ((h _ hz t (by
    rwa [Fintype.linearCombination_apply])).trans (DelzantQuotient.vadd_mk _ z))⟩

end Simple

/-- **Automorphisms of the toric orbifold of a labeled polytope are gradient moment twists.** Let
`(u, c)` be a rational simple presentation of a polytope in an integral lattice `i : N →+ V`, with
labels `m j ≠ 0`, and let `Z / K` be the toric orbifold of the labeled polytope, given by Delzant's
construction for `(m j • u j, m j * c j)`. Let `φ` be a morphism from `Z / K` to itself over an open
set `U ⊆ V*` of moment values, for instance an automorphism of `Z / K`. Near every moment value in
`U` there is a smooth function `f` with smooth gradient `k` such that `φ [z] = [t • z]` whenever
`Σ_j t_j m_j i(u_j) = k (μ z)`. -/
theorem IsRationalSimple.exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn
    (hΔ : IsRationalSimple i u c) (hi : IsIntegralLattice i) {m : ι → ℕ} (hm : ∀ j, m j ≠ 0)
    {U : Set (StrongDual ℝ V)} (hU : IsOpen U)
    {φ : Quotient (MulAction.orbitRel
        (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π))).ker
        (delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j))) →
      Quotient (MulAction.orbitRel
        (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π))).ker
        (delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)))}
    (hφ :
      letI := delzantLevelChartedSpace (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
        ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
      haveI := isManifold_delzantLevel (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
        ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real) ∞
      haveI := hi.discreteTopology_range_smul (2 * π)
      let σ := SmoothForm.mpullback
        ((↑) : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j) →
          EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (contMDiff_coe_delzantLevel (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
          ((surjective_linearCombination_real_nsmul_iff hm).2
            hΔ.surjective_linearCombination_real)) stdSymplecticForm.constSmooth
      let μ := fun z ↦ (DelzantQuotient.reducedMomentMap
        ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
        (DelzantQuotient.mk z)).toLinearMap
      SmoothTwoForm.IsToricOrbifoldMapOn (IT := 𝓘(ℝ, V))
        σ (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π))) μ
        σ (AddMonoidHom.toMultiplicative (facetTorusHom i (fun j ↦ m j • u j) (2 * π))) μ
        (ContinuousLinearMap.toLinearMap '' U) φ)
    {z₀ : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)}
    (hz₀ : DelzantQuotient.reducedMomentMap ((surjective_linearCombination_real_nsmul_iff hm).2
      hΔ.surjective_linearCombination_real) (DelzantQuotient.mk z₀) ∈ U) :
    let μ := fun z : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j) ↦
      DelzantQuotient.reducedMomentMap ((surjective_linearCombination_real_nsmul_iff hm).2
        hΔ.surjective_linearCombination_real) (DelzantQuotient.mk z)
    ∃ (W : Set (StrongDual ℝ V)) (k : StrongDual ℝ V → V) (f : StrongDual ℝ V → ℝ), IsOpen W ∧
      μ z₀ ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ k W ∧ ContDiffOn ℝ ∞ f W ∧
      (∀ y ∈ W, HasFDerivAt f (NormedSpace.inclusionInDoubleDual ℝ V (k y)) y) ∧
      ∀ z, μ z ∈ W → ∀ t : ι → ℝ, ∑ j, t j • i (m j • u j) = k (μ z) →
        φ (Quotient.mk _ z) =
          Quotient.mk _ (Multiplicative.ofAdd (fun j ↦ (t j : AddCircle (2 * π))) • z) :=
  Toric.exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn _ _ hi hU hφ hz₀

end TauCeti.Toric
