/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic

import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Twist

/-!
# Equivariant symplectic correspondences of the weight model

On `ℂ^ι = EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, with the standard symplectic form, a smooth
symplectic map which commutes with all rotations and preserves the half squared radii
`s(q, p) = ((q_i² + p_i²) / 2)_i` is, near every point, the rotation by the angles `k (s x)`, where
`k` is the gradient of a smooth function
(`TauCeti.exists_hasFDerivAt_eq_weightRotation_halfSqRadii`). This file extends the statement to
*correspondences*, which occur when the local model is an orbifold `ℂ^ι / Γ` for a finite group `Γ`
of rotations. A map of `ℂ^ι / Γ` has smooth lifts to `ℂ^ι` only locally, and a local lift near `x₀`
commutes with the rotations only up to elements of `Γ`.

So let `r` be a relation between points of `ℂ^ι`, where `r x y` is to be read as: the map of the
quotient sends the class of `x` to the class of `y`. Suppose that `r` is equivariant under the
rotations and preserves `s`, that the points related to any `x` form a totally disconnected set, for
instance a countable one, and that near `x₀` the relation contains the graph of a smooth map `G`
preserving the symplectic form. Then every `x` with `s x` near `s x₀` is related to its rotation by
the angles `k (s x)`, for the gradient `k` of a smooth function
(`TauCeti.exists_hasFDerivAt_rel_weightRotation_halfSqRadii`). So near `s x₀` the relation contains
the graph of a gradient twist; it can be multivalued, and need not be equal to that graph.

**The proof.** Rotating the coordinates of `x` towards those of `x₀` gives a point near `x₀` as soon
as `s x` is near `s x₀`. Applying `G` there and rotating back extends `G` to a smooth map `Φ`
defined over a neighbourhood of `s x₀`, whose graph again lies in `r`. For a path `ξ_τ` of rotations
the points `ξ_τ⁻¹ Φ(ξ_τ x)` form a continuous path of points related to `x`. The points related to
`x` form a totally disconnected set, so the path is constant. Hence `Φ` commutes with the rotations
and, by the same argument, agrees with `G` near `x₀`. So `Φ` is symplectic, and the classification
for maps applies to it.

## Main results

* `TauCeti.exists_hasFDerivAt_rel_weightRotation_halfSqRadii`: equivariant symplectic
  correspondences with totally disconnected values contain gradient twists.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7.
* A. Haefliger and É. Salem, *Actions of tori on orbifolds*, Ann. Global Anal. Geom. 9 (1991),
  37–59.
-/

public section

noncomputable section

open Real Set Filter Topology
open ContinuousLinearMap (proj)
open scoped ContDiff ComplexConjugate

namespace TauCeti

variable {ι : Type*}

/-! ### Rotating a point towards another one -/

section Align

/-- The angles by which one has to rotate the coordinates of `x` so that they become nonnegative
multiples of the nonzero coordinates of `x₀`. They are `0` where `x₀` has a zero coordinate. -/
private def alignAngle (x₀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ι → ℝ :=
  fun j ↦ -(conj (complexCoordCLM j x₀) * complexCoordCLM j x).arg

variable {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- The angles rotating `x` towards `x₀` tend to `0` as `x` tends to `x₀`. -/
private theorem tendsto_alignAngle : Tendsto (alignAngle x₀) (𝓝 x₀) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  rcases eq_or_ne (complexCoordCLM j x₀) 0 with h | h
  · simp [alignAngle, h]
  · have hpos : conj (complexCoordCLM j x₀) * complexCoordCLM j x₀ =
        ((‖complexCoordCLM j x₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hc : ContinuousAt (fun x ↦ alignAngle x₀ x j) x₀ :=
      ((Complex.continuousAt_arg (by
        rw [hpos, Complex.ofReal_mem_slitPlane]
        positivity)).comp (f := fun x ↦ conj (complexCoordCLM j x₀) * complexCoordCLM j x)
          (by fun_prop)).neg
    have h0 : alignAngle x₀ x₀ j = 0 := by
      rw [alignAngle, hpos, Complex.arg_ofReal_of_nonneg (by positivity), neg_zero]
    simpa [ContinuousAt, h0] using hc

variable [Fintype ι]

/-- If the half squared radii of `x` are close to those of `x₀`, then rotating `x` towards `x₀`
gives a point close to `x₀`. -/
private theorem tendsto_weightRotation_alignAngle :
    Tendsto (fun x ↦ weightRotation (alignAngle x₀ x) x) (comap halfSqRadii (𝓝 (halfSqRadii x₀)))
      (𝓝 x₀) := by
  rw [isInducing_complexCoordCLM.tendsto_nhds_iff, tendsto_pi_nhds]
  intro j
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hlim : Tendsto (fun x ↦ |√(2 * halfSqRadii x j) - √(2 * halfSqRadii x₀ j)|)
      (comap halfSqRadii (𝓝 (halfSqRadii x₀))) (𝓝 0) := by
    have hc : Continuous fun c : ι → ℝ ↦ |√(2 * c j) - √(2 * halfSqRadii x₀ j)| := by fun_prop
    have h := (hc.tendsto (halfSqRadii x₀)).comp (tendsto_comap (f := halfSqRadii))
    rwa [sub_self, abs_zero] at h
  refine hlim.congr fun x ↦ ?_
  have h := Circle.norm_exp_neg_arg_conj_mul_mul_sub (complexCoordCLM j x₀) (complexCoordCLM j x)
  rw [norm_complexCoordCLM_apply, norm_complexCoordCLM_apply, Circle.coe_exp] at h
  rw [← h, Function.comp_apply, complexCoordCLM_weightRotation, alignAngle]

/-- Over a neighbourhood of the half squared radii of `x₀`, rotating `x` towards `x₀` gives a point
in a given neighbourhood of `x₀`, and the coordinates of `x` do not vanish where those of `x₀` do
not. -/
private theorem exists_isOpen_forall_weightRotation_alignAngle_mem
    {N : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hN : N ∈ 𝓝 x₀) {W : Set (ι → ℝ)}
    (hW : W ∈ 𝓝 (halfSqRadii x₀)) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ halfSqRadii x₀ ∈ U ∧ U ⊆ W ∧ ∀ x ∈ halfSqRadii ⁻¹' U,
      weightRotation (alignAngle x₀ x) x ∈ N ∧
        ∀ j, complexCoordCLM j x₀ ≠ 0 → complexCoordCLM j x ≠ 0 := by
  obtain ⟨U₁, hU₁, hU₁N⟩ := mem_comap.1 (tendsto_weightRotation_alignAngle hN)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU₁ hW)
    (eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun h : halfSqRadii x₀ j ≠ 0 ↦
      (continuous_apply j).continuousAt.eventually_ne h))
  refine ⟨U, hU, hxU, fun c hc ↦ (hUsub hc).1.2, fun x hx ↦ ⟨hU₁N (hUsub hx).1.1, fun j ↦ ?_⟩⟩
  simp only [complexCoordCLM_apply, ne_eq, complexEuclideanEquivRealProd_symm_apply_eq_zero_iff]
  exact (hUsub hx).2 j

/-- The cosines and sines of the angles rotating `x` towards `x₀` are smooth at the points whose
coordinates do not vanish where those of `x₀` do not. -/
private theorem contDiffAt_cos_sin_alignAngle {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : ∀ j, complexCoordCLM j x₀ ≠ 0 → complexCoordCLM j x ≠ 0) (j : ι) :
    ContDiffAt ℝ ∞ (fun y ↦ cos (alignAngle x₀ y j)) x ∧
      ContDiffAt ℝ ∞ (fun y ↦ sin (alignAngle x₀ y j)) x := by
  rcases eq_or_ne (complexCoordCLM j x₀) 0 with h | h
  · simp only [alignAngle, h, map_zero, zero_mul, Complex.arg_zero, neg_zero]
    exact ⟨contDiffAt_const, contDiffAt_const⟩
  set f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℂ :=
    fun y ↦ conj (complexCoordCLM j x₀) * complexCoordCLM j y
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hfx : f x ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h) (hx j h)
  simp only [alignAngle, cos_neg, sin_neg]
  exact ⟨(contDiff_cos.contDiffAt_comp_arg cos_periodic hfx).comp x hf.contDiffAt,
    ((contDiff_sin.contDiffAt_comp_arg sin_periodic hfx).comp x hf.contDiffAt).neg⟩

end Align

variable [Fintype ι]

/-! ### Correspondences with totally disconnected values -/

variable {G : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
  {r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → Prop}

/-- **Continuous selections of an equivariant correspondence are equivariant.** Let `r` be an
equivariant relation such that the points related to `x` form a totally disconnected set. A
selection `G` of `r` which is continuous on a set containing the points `weightRotation (τ • ξ) x`,
for `τ ∈ [0, 1]`, commutes at `x` with the rotation by `ξ`. -/
private theorem apply_weightRotation_eq_of_isTotallyDisconnected
    {S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hrot : ∀ ξ, ∀ x ∈ S, ∀ y, r x y → r (weightRotation ξ x) (weightRotation ξ y))
    (hG : ContinuousOn G S) (hrG : ∀ x ∈ S, r x (G x))
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hdisc : IsTotallyDisconnected {y | r x y})
    {ξ : ι → ℝ}
    (hpath : ∀ τ ∈ Icc (0 : ℝ) 1, weightRotation (τ • ξ) x ∈ S) :
    G (weightRotation ξ x) = weightRotation ξ (G x) := by
  -- The continuous path `g` takes values in a totally disconnected set, so it is constant.
  set g := fun τ : ℝ ↦ weightRotation (-(τ • ξ)) (G (weightRotation (τ • ξ) x))
  have hg : ContinuousOn g (Icc 0 1) := by
    have h₁ : Continuous fun τ : ℝ ↦ weightRotation (τ • ξ) x :=
      (contDiff_weightRotation (n := 0)).continuous.comp (by fun_prop : Continuous
        fun τ : ℝ ↦ (τ • ξ, x))
    exact (contDiff_weightRotation (n := 0)).continuous.comp_continuousOn
      ((by fun_prop : Continuous fun τ : ℝ ↦ -(τ • ξ)).continuousOn.prodMk
        (hG.comp h₁.continuousOn hpath))
  have hgr : g '' Icc 0 1 ⊆ {y | r x y} := by
    rintro _ ⟨τ, hτ, rfl⟩
    simpa only [mem_ofPred_eq, weightRotation_neg_apply_weightRotation] using
      hrot (-(τ • ξ)) _ (hpath τ hτ) _ (hrG _ (hpath τ hτ))
  have h := hdisc _ hgr (isPreconnected_Icc.image g hg)
    (mem_image_of_mem g (right_mem_Icc.2 zero_le_one))
    (mem_image_of_mem g (left_mem_Icc.2 zero_le_one))
  simp only [g, one_smul, zero_smul, neg_zero, weightRotation_zero,
    ContinuousLinearMap.id_apply] at h
  rw [← h, weightRotation_apply_weightRotation_neg]

/-- Near `x₀`, the points `weightRotation (τ • alignAngle x₀ x) x` with `τ ∈ [0, 1]` stay in a given
neighbourhood of `x₀`. -/
private theorem eventually_forall_weightRotation_smul_alignAngle_mem
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {N : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hN : N ∈ 𝓝 x₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ τ ∈ Icc (0 : ℝ) 1, weightRotation (τ • alignAngle x₀ x) x ∈ N := by
  have hR : Tendsto (fun p : (ι → ℝ) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
      weightRotation p.1 p.2) (𝓝 (0, x₀)) (𝓝 x₀) := by
    simpa using (contDiff_weightRotation (ι := ι) (n := 0)).continuous.tendsto (0, x₀)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ ↦ ?_
  have hθ : Tendsto (fun z : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × ℝ ↦
      z.2 • alignAngle x₀ z.1) (𝓝 (x₀, τ)) (𝓝 0) := by
    simpa using (continuousAt_snd (p := (x₀, τ))).tendsto.smul
      ((tendsto_alignAngle (x₀ := x₀)).comp continuousAt_fst.tendsto)
  exact (hR.comp (hθ.prodMk_nhds continuousAt_fst.tendsto)) hN

/-- A map which near `x` is the conjugate, by a rotation, of a map preserving the standard
symplectic form at the rotated point preserves the standard symplectic form at `x`. -/
private theorem stdSymplecticForm_fderiv_of_eventuallyEq_conj
    {Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {ξ : ι → ℝ}
    (hΦ : Φ =ᶠ[𝓝 x] weightRotation (-ξ) ∘ G ∘ weightRotation ξ)
    (hG : DifferentiableAt ℝ G (weightRotation ξ x))
    (hsympl : ∀ v w, stdSymplecticForm (fderiv ℝ G (weightRotation ξ x) v)
      (fderiv ℝ G (weightRotation ξ x) w) = stdSymplecticForm v w)
    (v w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) = stdSymplecticForm v w := by
  have hd := ((weightRotation (-ξ)).hasFDerivAt.comp x
    (hG.hasFDerivAt.comp x (weightRotation ξ).hasFDerivAt)).fderiv
  rw [hΦ.fderiv_eq, hd]
  simp only [ContinuousLinearMap.comp_apply, stdSymplecticForm_weightRotation]
  exact (hsympl _ _).trans (stdSymplecticForm_weightRotation ξ v w)

/-- **Extending a germ over a neighbourhood of an orbit.** Let `r` be an equivariant relation such
that the points related to each point form a totally disconnected set, and let `G` be a selection of
`r` near `x₀`, smooth and preserving the standard symplectic form. Then there is a selection `Φ` of
`r`, over a neighbourhood `U` of the half squared radii of `x₀`, which is smooth, equivariant and
preserves the standard symplectic form. -/
private theorem exists_contDiffOn_equivariant_selection {W : Set (ι → ℝ)} (hW : IsOpen W)
    (hrot : ∀ ξ, ∀ x ∈ halfSqRadii ⁻¹' W, ∀ y, r x y → r (weightRotation ξ x) (weightRotation ξ y))
    (hdisc : ∀ x ∈ halfSqRadii ⁻¹' W, IsTotallyDisconnected {y | r x y})
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ halfSqRadii ⁻¹' W)
    (hG : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ G x)
    (hsympl : ∀ᶠ x in 𝓝 x₀, ∀ v w,
      stdSymplecticForm (fderiv ℝ G x v) (fderiv ℝ G x w) = stdSymplecticForm v w)
    (hrG : ∀ᶠ x in 𝓝 x₀, r x (G x)) :
    ∃ (U : Set (ι → ℝ)) (Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
        EuclideanSpace ℝ ι × EuclideanSpace ℝ ι), IsOpen U ∧ halfSqRadii x₀ ∈ U ∧ U ⊆ W ∧
      ContDiffOn ℝ ∞ Φ (halfSqRadii ⁻¹' U) ∧ (∀ x ∈ halfSqRadii ⁻¹' U, r x (Φ x)) ∧
      (∀ ξ, ∀ x ∈ halfSqRadii ⁻¹' U, Φ (weightRotation ξ x) = weightRotation ξ (Φ x)) ∧
      ∀ x ∈ halfSqRadii ⁻¹' U, ∀ v w,
        stdSymplecticForm (fderiv ℝ Φ x v) (fderiv ℝ Φ x w) = stdSymplecticForm v w := by
  have hWx := (hW.preimage continuous_halfSqRadii).mem_nhds hx₀
  -- `G` has the required properties on `N₀`, and on `N` rotating towards `x₀` stays in `N₀`.
  obtain ⟨N₀, hN₀, hN₀o, hxN₀⟩ := eventually_nhds_iff.1 (hG.and (hsympl.and (hrG.and hWx)))
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
    (eventually_forall_weightRotation_smul_alignAngle_mem (hN₀o.mem_nhds hxN₀))
  have hNN₀' : N ⊆ N₀ := fun x hx ↦ by simpa using hN x hx 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨U, hU, hxU, hUW, hUN⟩ :=
    exists_isOpen_forall_weightRotation_alignAngle_mem (hNo.mem_nhds hxN) (hW.mem_nhds hx₀)
  have hSo : IsOpen (halfSqRadii ⁻¹' U : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    hU.preimage continuous_halfSqRadii
  have hinv (ξ x) : halfSqRadii (weightRotation ξ x) ∈ U ↔ halfSqRadii x ∈ U := by
    rw [halfSqRadii_weightRotation]
  have hρ : ∀ x ∈ halfSqRadii ⁻¹' U, weightRotation (alignAngle x₀ x) x ∈ N :=
    fun x hx ↦ (hUN x hx).1
  set Φ := fun x ↦ weightRotation (-alignAngle x₀ x) (G (weightRotation (alignAngle x₀ x) x))
  have hΦ : ContDiffOn ℝ ∞ Φ (halfSqRadii ⁻¹' U) := fun x hx ↦ by
    have hcs := contDiffAt_cos_sin_alignAngle (hUN x hx).2
    refine (contDiffAt_weightRotation_of_cos_sin (θ := fun y ↦ -alignAngle x₀ y)
      (fun j ↦ ?_) (fun j ↦ ?_) (ContDiffAt.comp (f := fun y ↦ weightRotation (alignAngle x₀ y) y) x
        (hN₀ _ (hNN₀' (hρ x hx))).1 (contDiffAt_weightRotation_of_cos_sin
          (fun j ↦ (hcs j).1) (fun j ↦ (hcs j).2) contDiffAt_id))).contDiffWithinAt
    · simpa only [Pi.neg_apply, cos_neg] using (hcs j).1
    · simpa only [Pi.neg_apply, sin_neg] using (hcs j).2.neg
  have hrΦ : ∀ x ∈ halfSqRadii ⁻¹' U, r x (Φ x) := fun x hx ↦ by
    have h := hN₀ _ (hNN₀' (hρ x hx))
    simpa only [weightRotation_neg_apply_weightRotation] using
      hrot (-alignAngle x₀ x) _ h.2.2.2 _ h.2.2.1
  have hΦrot : ∀ ξ, ∀ x ∈ halfSqRadii ⁻¹' U, Φ (weightRotation ξ x) = weightRotation ξ (Φ x) :=
    fun ξ x hx ↦ apply_weightRotation_eq_of_isTotallyDisconnected
      (fun ξ x hx ↦ hrot ξ x (hUW hx)) hΦ.continuousOn hrΦ (hdisc x (hUW hx))
      fun τ _ ↦ (hinv _ _).2 hx
  -- On `N` the maps `Φ` and `G` agree, as `G` commutes with the rotations towards `x₀`.
  have hΦG : ∀ x ∈ N, Φ x = G x := fun x hx ↦ by
    have h := apply_weightRotation_eq_of_isTotallyDisconnected (r := r) (S := N₀)
      (fun ξ x hx ↦ hrot ξ x (hN₀ x hx).2.2.2)
      (fun x hx ↦ (hN₀ x hx).1.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hN₀ x hx).2.2.1) (hdisc x (hN₀ x (hNN₀' hx)).2.2.2) (hN x hx)
    simp only [Φ, h, weightRotation_neg_apply_weightRotation]
  refine ⟨U, Φ, hU, hxU, hUW, hΦ, hrΦ, hΦrot, fun x hx v w ↦ ?_⟩
  -- Near `x`, the map `Φ` is `G` conjugated by a fixed rotation `ξ`.
  set ξ := alignAngle x₀ x
  have hloc : Φ =ᶠ[𝓝 x] weightRotation (-ξ) ∘ G ∘ weightRotation ξ := by
    filter_upwards [hSo.mem_nhds hx, (weightRotation ξ).continuous.continuousAt.preimage_mem_nhds
      (hNo.mem_nhds (hρ x hx))] with y hy hyN
    rw [Function.comp_apply, Function.comp_apply, ← hΦG _ hyN, hΦrot ξ y hy,
      weightRotation_neg_apply_weightRotation]
  have hGx := hN₀ _ (hNN₀' (hρ x hx))
  exact stdSymplecticForm_fderiv_of_eventuallyEq_conj hloc (hGx.1.differentiableAt (by simp))
    hGx.2.1 v w

/-- **Equivariant symplectic correspondences contain gradient twists.** Let `r` be a relation
between points of `ℂ^ι`, over an open set `W` of values of the half squared radii `s`, which is
equivariant under the rotations, preserves `s`, and relates each point to a totally disconnected set
of points, for instance to only countably many. Suppose that near `x₀` it contains the graph of a
smooth map `G` preserving the standard symplectic form. Then near `s x₀` there is a smooth function
`F`, with smooth gradient `k`, such that every `x` is related to its rotation by the angles
`k (s x)`. The point `x` can be related to other points too, so near `s x₀` the relation contains
the graph of a gradient twist, but need not be equal to it. -/
theorem exists_hasFDerivAt_rel_weightRotation_halfSqRadii {W : Set (ι → ℝ)} (hW : IsOpen W)
    (hrot : ∀ ξ, ∀ x ∈ halfSqRadii ⁻¹' W, ∀ y, r x y → r (weightRotation ξ x) (weightRotation ξ y))
    (hrad : ∀ x ∈ halfSqRadii ⁻¹' W, ∀ y, r x y → halfSqRadii y = halfSqRadii x)
    (hdisc : ∀ x ∈ halfSqRadii ⁻¹' W, IsTotallyDisconnected {y | r x y})
    {x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ halfSqRadii ⁻¹' W)
    (hG : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ G x)
    (hsympl : ∀ᶠ x in 𝓝 x₀, ∀ v w,
      stdSymplecticForm (fderiv ℝ G x v) (fderiv ℝ G x w) = stdSymplecticForm v w)
    (hrG : ∀ᶠ x in 𝓝 x₀, r x (G x)) :
    ∃ (V : Set (ι → ℝ)) (k : (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → ℝ), IsOpen V ∧
      halfSqRadii x₀ ∈ V ∧ V ⊆ W ∧ ContDiffOn ℝ ∞ k V ∧ ContDiffOn ℝ ∞ F V ∧
      (∀ c ∈ V, HasFDerivAt F (∑ j, k c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c) ∧
      ∀ x, halfSqRadii x ∈ V → r x (weightRotation (k (halfSqRadii x)) x) := by
  obtain ⟨U, Φ, hU, hxU, hUW, hΦ, hrΦ, hΦrot, hΦσ⟩ :=
    exists_contDiffOn_equivariant_selection hW hrot hdisc hx₀ hG hsympl hrG
  obtain ⟨V, k, F, hV, -, hxV, hVU, hk, hF, hFk, hΦk⟩ :=
    exists_hasFDerivAt_eq_weightRotation_halfSqRadii hU hΦ hΦrot
      (fun x hx ↦ hrad x (hUW hx) _ (hrΦ x hx)) hΦσ hxU
  exact ⟨V, k, F, hV, hxV, hVU.trans hUW, hk, hF, hFk, fun x hx ↦ hΦk x hx ▸ hrΦ x (hVU hx)⟩

end TauCeti
