/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Analysis.Calculus.BumpFunction.Path
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.EnergyEstimate.Cokernel
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Localized variations of the field fill the cokernel of the linearized trajectory section

Let `X` be a `C¹` time-dependent vector field on a manifold `N`, equal near `±∞` to fixed fields
which vanish at `x` and at `y`. Read in a tube `Θ`, the trajectory section `β ↦ β' - X (β)`
(`TauCeti.IsPathTube.trajectorySection`) is a map from Sobolev paths from `x` to `y` to `Lᵖ(ℝ, E)`.
This file varies the field `X`.

Adding to `X` a field `Y` on `N` changes the value of the section at `β` by minus the path of
tangent vectors `s ↦ Y (β s)`, in the coordinates of the tube
(`TauCeti.IsPathTube.trajectorySection_sub_trajectorySection_ae`). So for fields `Y i` vanishing at
`x` and `y` the *universal* section `(β, l) ↦ β' - (X + ∑ i, l i • Y i) (β)` is affine in `l`, and
at `l = 0` its derivative is `(ξ, l) ↦ D ξ - ∑ i, l i • Y i (β)`, where `D` is the linearized
trajectory section of `X`.

Suppose that `p = 2`, that `N` is finite-dimensional without boundary, and that the zeros of the
limit fields at `x` and `y` are hyperbolic, so that `D` is Fredholm. If `β` passes through `β s₀`
only at the time `s₀`, in the sense that `β s → β s₀` forces `s → s₀`, then finitely many smooth
fields supported in any given neighbourhood of `β s₀` make the derivative of the universal section
onto. The path `β` need not be a trajectory.

The proof goes through the cokernel. A path orthogonal to the range of `D` agrees almost everywhere
with a solution `w` of the adjoint equation `w' = A† w`, where `D η = η' + A η`. If `w s₀ ≠ 0`, take
a field `Z` near `β s₀` whose coordinate in the tube at time `s₀` is `w s₀`, and a bump function `ρ`
at `β s₀`. If `ρ` has small support, the path `β` meets it only at times where `Z (β)` pairs
positively with `w`, so the variation `ρ • Z` is not orthogonal to `w`. Hence a path orthogonal also
to the localized variations has `w s₀ = 0`, and `w = 0` by uniqueness for linear equations.

The corresponding statements for a vector field on a normed space, which moreover keep the
variations tangent to the fibres of a projection, are in
`TauCeti.Analysis.ODE.TrajectoryOperator.VectorFieldVariation`.

## Main results

* `TauCeti.IsPathTube.trajectorySection_sub_trajectorySection_ae`,
  `TauCeti.IsPathTube.trajectorySection_add_sum_smul`: how the trajectory section depends on the
  field.
* `TauCeti.IsPathTube.hasStrictFDerivAt_trajectorySection_add_sum_smul_comp_symm`: the derivative of
  the universal trajectory section.
* `TauCeti.IsPathTube.eq_zero_of_mem_orthogonal_range_fderiv_trajectorySection`:
  a path orthogonal to the range of the linearized trajectory section and to the localized
  variations vanishes.
* `TauCeti.IsPathTube.exists_range_fderiv_trajectorySection_sup_span_eq_top`: finitely many
  localized variations span `L²(ℝ, E)` together with this range.
* `TauCeti.IsPathTube.exists_hasStrictFDerivAt_trajectorySection_add_sum_smul_surjective`: the
  universal trajectory section of finitely many localized variations is a submersion at `β`.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.3
  (surjectivity of the universal linearization through the cokernel of the linearized operator).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 3.2 (the same argument for the Cauchy–Riemann equation).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti.WeakDerivStep
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

namespace TauCeti

namespace IsPathTube

section Variation

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 1 N] {x y : N} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ⊤}
  {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
include h

omit [IsManifold J 1 N] in
/-- The tube sends the Sobolev path which is the chart value of `β` back to `β`. -/
private theorem snd_apply_sobolevChart {β : SobolevPathSpace J hp x y}
    (hβ : β ∈ (h.sobolevChart hp).source) (s : ℝ) :
    (Θ (s, toZeroAtInfty hp (h.sobolevChart hp β) s)).2 = β s := by
  rw [← h.sobolevChart_symm_apply ((h.sobolevChart hp).map_source hβ),
    (h.sobolevChart hp).left_inv hβ]

/-- **Varying the field changes the trajectory section by the variation along the path.** Let `X₁`
and `X₂` be two `C¹` time-dependent fields, each equal near `±∞` to fixed fields vanishing at the
ends `x` and `y`. At a Sobolev path `β`, the trajectory sections of `X₂` and of `X₁` differ by the
path `s ↦ X₁ s (β s) - X₂ s (β s)` of tangent vectors, in the coordinates of the tube. -/
theorem trajectorySection_sub_trajectorySection_ae
    {X₁ X₂ : ℝ → (n : N) → TangentSpace J n} {X₁minus X₁plus X₂minus X₂plus :
      (n : N) → TangentSpace J n}
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X₁ z.1 z.2⟩ : TangentBundle J N))
    (hbot₁ : ∀ᶠ s in atBot, X₁ s = X₁minus) (htop₁ : ∀ᶠ s in atTop, X₁ s = X₁plus)
    (hx₁ : X₁minus x = 0) (hy₁ : X₁plus y = 0)
    (hX₂ : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X₂ z.1 z.2⟩ : TangentBundle J N))
    (hbot₂ : ∀ᶠ s in atBot, X₂ s = X₂minus) (htop₂ : ∀ᶠ s in atTop, X₂ s = X₂plus)
    (hx₂ : X₂minus x = 0) (hy₂ : X₂plus y = 0)
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    ⇑(h.trajectorySection hp X₂ β - h.trajectorySection hp X₁ β)
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
        fun s ↦ pathTubeTangentCoord J Θ s (β s) (X₁ s (β s) - X₂ s (β s)) := by
  have hβ' := h.mem_sobolevChart_target.1 ((h.sobolevChart hp).map_source hβ)
  filter_upwards [Lp.coeFn_sub (h.trajectorySection hp X₂ β) (h.trajectorySection hp X₁ β),
    h.trajectorySection_apply_ae hbot₁ htop₁ hx₁ hy₁ hX₁ hβ,
    h.trajectorySection_apply_ae hbot₂ htop₂ hx₂ hy₂ hX₂ hβ] with s hs h₁ h₂
  rw [hs, Pi.sub_apply, h₁, h₂, sub_sub_sub_cancel_left,
    h.pathTubeField_sub_pathTubeField X₁ X₂ (hβ' s), h.snd_apply_sobolevChart hβ s]

/-- The coordinates in a tube of a continuous field along a Sobolev path are continuous in time. -/
theorem continuous_pathTubeTangentCoord_apply {Y : (n : N) → TangentSpace J n}
    (hY : ContMDiff J J.tangent 0 fun n ↦ (⟨n, Y n⟩ : TangentBundle J N))
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source) :
    Continuous fun s ↦ pathTubeTangentCoord J Θ s (β s) (Y (β s)) := by
  have hβ' := h.mem_sobolevChart_target.1 ((h.sobolevChart hp).map_source hβ)
  refine ((h.contDiffOn_pathTubeTangentCoord_apply (n := 0) (X := fun _ ↦ Y)
    (hY.comp contMDiff_snd)).continuousOn.comp_continuous (continuous_id.prodMk
      (toZeroAtInfty hp (h.sobolevChart hp β)).continuous) hβ').congr fun s ↦ ?_
  exact congrArg (fun n ↦ pathTubeTangentCoord J Θ s n (Y n)) (h.snd_apply_sobolevChart hβ s)

section Family

variable {ι : Type*} [Fintype ι] {X : ℝ → (n : N) → TangentSpace J n}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
    fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
  {Xminus Xplus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
  (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0)
  {Y : ι → (n : N) → TangentSpace J n}
  (hY : ∀ i, ContMDiff J J.tangent 1 fun n ↦ (⟨n, Y i n⟩ : TangentBundle J N))
  (hYx : ∀ i, Y i x = 0) (hYy : ∀ i, Y i y = 0)
include hX hbot htop hx hy hY hYx hYy

/-- **The trajectory section is affine in the field.** At a Sobolev path `β`, the trajectory
section of `X + ∑ i, l i • Y i` is that of `X` minus the combination with coefficients `l i` of the
classes `c i` of the paths `s ↦ Y i (β s)`, in the coordinates of the tube. -/
theorem trajectorySection_add_sum_smul {β : SobolevPathSpace J hp x y}
    (hβ : β ∈ (h.sobolevChart hp).source)
    {c : ι → Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : ∀ i, c i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      pathTubeTangentCoord J Θ s (β s) (Y i (β s))) (l : ι → ℝ) :
    h.trajectorySection hp (fun s n ↦ X s n + ∑ i, l i • Y i n) β =
      h.trajectorySection hp X β - ∑ i, l i • c i := by
  have hYs : ContMDiff J J.tangent 1
      fun n ↦ (⟨n, ∑ i, l i • Y i n⟩ : TangentBundle J N) :=
    .sum_section fun i _ ↦ (hY i).const_smul_section
  have h₁ := h.trajectorySection_sub_trajectorySection_ae
    (X₁ := fun s n ↦ X s n + ∑ i, l i • Y i n) (X₁minus := fun n ↦ Xminus n + ∑ i, l i • Y i n)
    (X₁plus := fun n ↦ Xplus n + ∑ i, l i • Y i n)
    (hX.add_sectionAlong (hYs.comp contMDiff_snd)) (hbot.mono fun s hs ↦ by rw [hs])
    (htop.mono fun s hs ↦ by rw [hs]) (by simp [hx, hYx]) (by simp [hy, hYy]) hX hbot htop hx hy hβ
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  refine Lp.ext (.trans ?_ h₁.symm)
  filter_upwards [Lp.coeFn_finsetSum_smul Finset.univ l c, eventually_all.2 hc] with s hs hcs
  rw [hs]
  simp only [hcs, add_sub_cancel_left, map_sum, map_smul]

/-- **The derivative of the universal trajectory section.** The trajectory section of the fields
`X + ∑ i, l i • Y i`, as a map of the path, read in the chart of the tube, and of the parameters
`l`, is strictly differentiable at `(ξ₀, 0)`. Its derivative sends `(ξ, l)` to
`D ξ - ∑ i, l i • c i`, where `D` is the derivative at `ξ₀` of the trajectory section of `X` and
`c i` is the class of the path `s ↦ Y i (β s)`, in the coordinates of the tube, for the path `β`
with chart value `ξ₀`. -/
theorem hasStrictFDerivAt_trajectorySection_add_sum_smul_comp_symm {ξ₀ : SobolevPath p E}
    (hξ₀ : ξ₀ ∈ (h.sobolevChart hp).target)
    {c : ι → Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hc : ∀ i, c i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
      pathTubeTangentCoord J Θ s ((h.sobolevChart hp).symm ξ₀ s)
        (Y i ((h.sobolevChart hp).symm ξ₀ s))) :
    HasStrictFDerivAt
      (fun z : SobolevPath p E × (ι → ℝ) ↦ h.trajectorySection hp
        (fun s n ↦ X s n + ∑ i, z.2 i • Y i n) ((h.sobolevChart hp).symm z.1))
      ((fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm) ξ₀).coprod
        (Fintype.linearCombination ℝ fun i ↦ -c i).toContinuousLinearMap) (ξ₀, 0) := by
  have hF {X' : ℝ → (n : N) → TangentSpace J n} {Xminus' Xplus' : (n : N) → TangentSpace J n}
      (hX' : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
        fun z : ℝ × N ↦ (⟨z.2, X' z.1 z.2⟩ : TangentBundle J N))
      (hbot' : ∀ᶠ s in atBot, X' s = Xminus') (htop' : ∀ᶠ s in atTop, X' s = Xplus')
      (hx' : Xminus' x = 0) (hy' : Xplus' y = 0) :
      HasStrictFDerivAt (h.trajectorySection hp X' ∘ (h.sobolevChart hp).symm)
        (fderiv ℝ (h.trajectorySection hp X' ∘ (h.sobolevChart hp).symm) ξ₀) ξ₀ :=
    ((h.contDiffOn_trajectorySection_comp_symm hbot' htop' hx' hy' le_rfl hX').contDiffAt
      (h.isOpen_sobolevChart_target.mem_nhds hξ₀)).hasStrictFDerivAt_fderiv one_ne_zero
  have hXi (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2 + Y i z.2⟩ : TangentBundle J N) :=
    hX.add_sectionAlong ((hY i).comp contMDiff_snd)
  have hboti (i : ι) : ∀ᶠ s in atBot, (fun n ↦ X s n + Y i n) = fun n ↦ Xminus n + Y i n :=
    hbot.mono fun s hs ↦ by rw [hs]
  have htopi (i : ι) : ∀ᶠ s in atTop, (fun n ↦ X s n + Y i n) = fun n ↦ Xplus n + Y i n :=
    htop.mono fun s hs ↦ by rw [hs]
  -- `-G i ξ` is the class of the path `Y i (β s)`, for the path `β` with chart value `ξ`.
  set G : ι → SobolevPath p E → Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := fun i ↦
    h.trajectorySection hp (fun s n ↦ X s n + Y i n) ∘ (h.sobolevChart hp).symm -
      h.trajectorySection hp X ∘ (h.sobolevChart hp).symm
  have hG (i : ι) {ξ : SobolevPath p E} (hξ : ξ ∈ (h.sobolevChart hp).target) :
      ⇑(-G i ξ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
        pathTubeTangentCoord J Θ s ((h.sobolevChart hp).symm ξ s)
          (Y i ((h.sobolevChart hp).symm ξ s)) := by
    simp only [G, Pi.sub_apply, neg_sub, Function.comp_apply]
    refine (h.trajectorySection_sub_trajectorySection_ae (hXi i) (hboti i) (htopi i)
      (by simp [hx, hYx]) (by simp [hy, hYy]) hX hbot htop hx hy
        ((h.sobolevChart hp).map_target hξ)).trans (.of_forall fun s ↦ ?_)
    simp only [add_sub_cancel_left]
  have hGc : (fun i ↦ G i ξ₀) = fun i ↦ -c i :=
    funext fun i ↦ neg_eq_iff_eq_neg.1 (Lp.ext ((hG i hξ₀).trans (hc i).symm))
  have hd := (hF hX hbot htop hx hy).add_sum_smul_snd (N := G) 0 fun i ↦
    (hF (hXi i) (hboti i) (htopi i) (by simp [hx, hYx]) (by simp [hy, hYy])).sub
      (hF hX hbot htop hx hy)
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, hGc] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(h.isOpen_sobolevChart_target.preimage continuous_fst).mem_nhds hξ₀] with z hz
  simpa only [smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, Function.comp_apply] using
    (h.trajectorySection_add_sum_smul hX hbot htop hx hy hY hYx hYy
      ((h.sobolevChart hp).map_target hz) (fun i ↦ hG i hz) z.2).symm

end Family

end Variation

/-! ### Localized variations fill the cokernel -/

section Localized

variable {E H N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] [IsManifold J ∞ N] {x y : N} {hp : (2 : ℝ≥0∞) ≠ ⊤}
  {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} (h : IsPathTube J x y Θ)
  {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
include h hβ

/-- Near a point `β s₀` that the Sobolev path `β` passes only once, a continuous path `w` with
`w s₀ ≠ 0` pairs positively with the path of a smooth compactly supported field localized in a given
neighbourhood of `β s₀`, in the coordinates of a tube. -/
private theorem exists_integral_inner_pathTubeTangentCoord_pos {s₀ : ℝ}
    (hvisit : comap β (𝓝 (β s₀)) ≤ 𝓝 s₀) {U : Set N} (hU : U ∈ 𝓝 (β s₀)) {w : ℝ → E}
    (hw : Continuous w) (hw₀ : w s₀ ≠ 0) :
    ∃ Y : Cₛ^∞⟮J; E, (TangentSpace J : N → Type _)⟯, IsCompact Y.tsupport ∧ Y.tsupport ⊆ U ∧
      HasCompactSupport (fun s ↦ pathTubeTangentCoord J Θ s (β s) (Y (β s))) ∧
      0 < ∫ s, ⟪pathTubeTangentCoord J Θ s (β s) (Y (β s)), w s⟫ := by
  -- A field `Z` near `β s₀` whose coordinate at time `s₀` is `w s₀`.
  obtain ⟨u, hu⟩ := (h.isInvertible_pathTubeTangentCoord
    (h.mem_sobolevChart_source.1 hβ s₀)).surjective (w s₀)
  obtain ⟨Z, hZ, hZc, hZU⟩ :=
    ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (I := J) (F := E)
      (V := (TangentSpace J : N → Type _)) (n := ∞) (β s₀) u hU
  have hq : Continuous fun s ↦ ⟪pathTubeTangentCoord J Θ s (β s) (Z (β s)), w s⟫ :=
    (h.continuous_pathTubeTangentCoord_apply (Z.contMDiff.of_le (by simp)) hβ).inner hw
  obtain ⟨V, hV, hVψ⟩ := exists_mem_nhds_forall_integral_comp_mul_pos hvisit hq
    (by rw [hZ, hu]; exact real_inner_self_pos.2 hw₀)
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := J) (β s₀)).mem_iff.1 hV
  obtain ⟨hc, hpos⟩ := hVψ ρ (ρ.continuous.comp β.continuous) (fun _ ↦ ρ.nonneg)
    (by rw [ρ.eq_one]; exact one_pos) ((subset_tsupport _).trans hρ)
  -- Cut `Z` off by the bump function `ρ`.
  let Y : Cₛ^∞⟮J; E, (TangentSpace J : N → Type _)⟯ :=
    ⟨(ρ : N → ℝ) • ⇑Z, ρ.contMDiff.smul_section Z.contMDiff⟩
  have hY (n : N) : Y n = ρ n • Z n := rfl
  have hYZ : Y.tsupport ⊆ Z.tsupport :=
    (ContMDiffSection.tsupport_subset_iff Z.isClosed_tsupport).2 fun n hn ↦ by
      rw [hY, by_contra fun h0 ↦ hn (Z.mem_tsupport_of_ne_zero h0), smul_zero]
  refine ⟨Y, hZc.of_isClosed_subset Y.isClosed_tsupport hYZ, hYZ.trans hZU, ?_, ?_⟩
  · simp only [hY, map_smul]
    exact hc.smul_right
  · simpa only [hY, map_smul, real_inner_smul_left] using hpos

section

variable {X : ℝ → (n : N) → TangentSpace J n}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
    fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
  {Xminus Xplus : (n : N) → TangentSpace J n} (hbot : ∀ᶠ s in atBot, X s = Xminus)
  (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0)
  {s₀ : ℝ} (hvisit : comap β (𝓝 (β s₀)) ≤ 𝓝 s₀) {U : Set N} (hU : U ∈ 𝓝 (β s₀))
include hX hbot htop hx hy hvisit hU

/-- **Localized variations of the field detect the cokernel of the linearized trajectory section.**
Let `β` be a Sobolev path which passes through `β s₀` only at the time `s₀`, and `U` a neighbourhood
of `β s₀`. A path `v ∈ L²(ℝ, E)` orthogonal to the range of the derivative of the trajectory section
at `β`, and to the paths `s ↦ Y (β s)`, in the coordinates of the tube, of all smooth compactly
supported fields `Y` with support in `U`, vanishes. The ends of `β` need not be hyperbolic. -/
theorem eq_zero_of_mem_orthogonal_range_fderiv_trajectorySection
    {v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hv : v ∈ (fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
      (h.sobolevChart hp β)).rangeᗮ)
    (hvar : ∀ Y : Cₛ^∞⟮J; E, (TangentSpace J : N → Type _)⟯, IsCompact Y.tsupport →
      Y.tsupport ⊆ U → ∀ c : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
      (c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
        pathTubeTangentCoord J Θ s (β s) (Y (β s))) → ⟪c, v⟫ = 0) : v = 0 := by
  have hvol : volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by simp
  have hξ := (h.sobolevChart hp).map_source hβ
  have hξ' := h.mem_sobolevChart_target.1 hξ
  have hY := h.contDiffOn_pathTubeField hX
  -- The derivative is the trajectory operator with coefficient `A`, continuous in time.
  obtain ⟨a, b, hs⟩ := h.exists_forall_isStationaryAtEnds_pathTubeField hbot htop hx hy
  obtain ⟨AL, hAL⟩ := exists_ae_eq_neg_fderiv_mk_toZeroAtInfty hp (hs a le_rfl b le_rfl).1
    Θ.open_source hY hξ'
  have hA := (continuous_fderiv_mk_toZeroAtInfty hp Θ.open_source hY hξ').neg
  rw [(h.hasStrictFDerivAt_trajectorySection_comp_symm hbot htop hx hy hX hξ
    hAL).hasFDerivAt.fderiv] at hv
  -- So `v` is a solution `w` of the adjoint equation `w' = A† w`.
  obtain ⟨w, hw, hvw⟩ :=
    exists_hasDerivAt_adjoint_of_mem_orthogonal_range_trajectoryOperator hA hAL hv
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun s ↦ (hw s).continuousAt
  -- The localized variations force `w s₀ = 0`.
  have hw₀ : w s₀ = 0 := by
    by_contra hw₀
    obtain ⟨Y, hYc, hYU, hsupp, hpos⟩ :=
      h.exists_integral_inner_pathTubeTangentCoord_pos hβ hvisit hU hwc hw₀
    have hmem : MemLp (fun s ↦ pathTubeTangentCoord J Θ s (β s) (Y (β s))) 2
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
      rw [hvol]
      exact (h.continuous_pathTubeTangentCoord_apply (Y.contMDiff.of_le (by simp))
        hβ).memLp_of_hasCompactSupport hsupp
    refine hpos.ne' (Eq.trans ?_ (hvar Y hYc hYU _ hmem.coeFn_toLp))
    rw [L2.toLp_inner_of_ae_eq hmem hvw, hvol]
  -- By uniqueness for the adjoint equation, `w = 0`.
  have hw0 : w = fun _ ↦ 0 := hA.clm_adjoint.eq_of_hasDerivAt_clm_apply hw
    (fun s ↦ by simpa using hasDerivAt_const s (0 : E)) hw₀
  exact Lp.eq_zero_iff_ae_eq_zero.2 (hvw.trans (.of_forall fun s ↦ by simp [hw0]))

variable [J.Boundaryless]
  (hminus : (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.HasLyapunovForm)
  (hplus : (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.HasLyapunovForm)
include hminus hplus

/-- **Finitely many localized variations of the field fill the cokernel of the linearized trajectory
section.** Let the limit fields be hyperbolic at `x` and `y`, let `β` be a Sobolev path which passes
through `β s₀` only at the time `s₀`, and `U` a neighbourhood of `β s₀`. There are finitely many
smooth compactly supported fields `Y i` with support in `U` such that the classes `c i` of the paths
`s ↦ Y i (β s)`, in the coordinates of the tube, span `L²(ℝ, E)` together with the range of the
derivative of the trajectory section at `β`. -/
theorem exists_range_fderiv_trajectorySection_sup_span_eq_top :
    ∃ (k : ℕ) (Y : Fin k → Cₛ^∞⟮J; E, (TangentSpace J : N → Type _)⟯)
      (c : Fin k → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
      (∀ i, IsCompact (Y i).tsupport ∧ (Y i).tsupport ⊆ U ∧
        c i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
          pathTubeTangentCoord J Θ s (β s) (Y i (β s))) ∧
      (fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
        (h.sobolevChart hp β)).range ⊔ Submodule.span ℝ (range c) = ⊤ := by
  have hD := h.isFredholm_fderiv_trajectorySection_comp_symm hX hbot htop hx hy hminus hplus
    ((h.sobolevChart hp).map_source hβ)
  have := hD.finite_coker
  let S : Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :=
    {c | ∃ Y : Cₛ^∞⟮J; E, (TangentSpace J : N → Type _)⟯, IsCompact Y.tsupport ∧ Y.tsupport ⊆ U ∧
      c =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
        pathTubeTangentCoord J Θ s (β s) (Y (β s))}
  obtain ⟨k, c, hcS, hc⟩ := Submodule.exists_fin_sup_span_range_eq_top (S := S)
    (Submodule.sup_eq_top_of_isClosed_of_coFG hD.isClosed_range hD.finite_coker fun v hv hvS ↦
      h.eq_zero_of_mem_orthogonal_range_fderiv_trajectorySection hβ hX hbot
        htop hx hy hvisit hU hv fun Y hYc hYU c hc ↦
          (Submodule.mem_orthogonal _ _).1 hvS c (Submodule.subset_span ⟨Y, hYc, hYU, hc⟩))
  choose Y hY using hcS
  exact ⟨k, Y, c, hY, hc⟩

/-- **The universal trajectory section is a submersion.** Let the limit fields be hyperbolic at `x`
and `y`, let `β` be a Sobolev path which passes through `β s₀` only at the time `s₀`, and `U` a
neighbourhood of `β s₀`. There are finitely many smooth compactly supported fields `Y i`, with
support in `U` and away from `x` and `y`, such that the trajectory section of the fields
`X + ∑ i, l i • Y i`, as a map of the path, read in the chart of the tube, and of the parameters
`l`, has a surjective strict derivative at `β` and `l = 0`. -/
theorem exists_hasStrictFDerivAt_trajectorySection_add_sum_smul_surjective :
    ∃ (k : ℕ) (Y : Fin k → Cₛ^∞⟮J; E, (TangentSpace J : N → Type _)⟯)
      (c : Fin k → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
      (∀ i, IsCompact (Y i).tsupport ∧ (Y i).tsupport ⊆ U ∧ x ∉ (Y i).tsupport ∧
        y ∉ (Y i).tsupport ∧ c i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
          pathTubeTangentCoord J Θ s (β s) (Y i (β s))) ∧
      HasStrictFDerivAt
        (fun z : SobolevPath 2 E × (Fin k → ℝ) ↦ h.trajectorySection hp
          (fun s n ↦ X s n + ∑ i, z.2 i • Y i n) ((h.sobolevChart hp).symm z.1))
        ((fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
          (h.sobolevChart hp β)).coprod
            (Fintype.linearCombination ℝ fun i ↦ -c i).toContinuousLinearMap)
        (h.sobolevChart hp β, 0) ∧
      Function.Surjective ((fderiv ℝ (h.trajectorySection hp X ∘ (h.sobolevChart hp).symm)
        (h.sobolevChart hp β)).coprod
          (Fintype.linearCombination ℝ fun i ↦ -c i).toContinuousLinearMap) := by
  -- The path tends to `x` and `y` at its ends, so a point which it passes once is neither.
  have hne {l : Filter ℝ} [l.NeBot] (hl : Disjoint (𝓝 s₀) l) {n : N} (hn : Tendsto β l (𝓝 n)) :
      β s₀ ≠ n := fun h0 ↦
    NeBot.ne ‹_› (hl.eq_bot_of_ge ((tendsto_iff_comap.1 (h0 ▸ hn)).trans hvisit))
  have hx₀ := hne (disjoint_nhds_atBot s₀) β.tendsto_atBot
  have hy₀ := hne (disjoint_nhds_atTop s₀) β.tendsto_atTop
  have hU' : U ∩ {x, y}ᶜ ∈ 𝓝 (β s₀) :=
    inter_mem hU ((toFinite {x, y}).isClosed.isOpen_compl.mem_nhds (by simp [hx₀, hy₀]))
  obtain ⟨k, Y, c, hY, hc⟩ := h.exists_range_fderiv_trajectorySection_sup_span_eq_top hβ hX hbot
    htop hx hy hvisit hU' hminus hplus
  have hxY (i : Fin k) : x ∉ (Y i).tsupport := fun hn ↦ ((hY i).2.1 hn).2 (by simp)
  have hyY (i : Fin k) : y ∉ (Y i).tsupport := fun hn ↦ ((hY i).2.1 hn).2 (by simp)
  refine ⟨k, Y, c, fun i ↦ ⟨(hY i).1, (hY i).2.1.trans inter_subset_left, hxY i, hyY i, (hY i).2.2⟩,
    h.hasStrictFDerivAt_trajectorySection_add_sum_smul_comp_symm hX hbot htop hx hy
      (fun i ↦ (Y i).contMDiff.of_le (by simp))
      (fun i ↦ by_contra fun h0 ↦ hxY i ((Y i).mem_tsupport_of_ne_zero h0))
      (fun i ↦ by_contra fun h0 ↦ hyY i ((Y i).mem_tsupport_of_ne_zero h0))
      ((h.sobolevChart hp).map_source hβ) fun i ↦ ?_, fun v ↦ ?_⟩
  · rw [(h.sobolevChart hp).left_inv hβ]
    exact (hY i).2.2
  · obtain ⟨_, ⟨ξ, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 (hc.ge (Submodule.mem_top (x := v)))
    obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
    exact ⟨(ξ, -l), by simp [Fintype.linearCombination_apply]⟩

end

end Localized

end IsPathTube

end TauCeti
