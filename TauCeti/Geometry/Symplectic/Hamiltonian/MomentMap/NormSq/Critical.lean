/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic

/-!
# The critical values of the norm square of a torus moment map are finite

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a compact
finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ : M → 𝔤*`, and let `K : 𝔤* → 𝔤` be symmetric and positive definite, `⟨ν, K ν⟩ > 0` for
`ν ≠ 0`, such as the inverse of an inner product on `𝔤`. This file proves Kirwan's finiteness
theorem for the norm square `f = ‖μ‖² = ⟨μ, K μ⟩` (`TauCeti.momentNormSq`): the moment map takes
only finitely many values on the critical set of `f`
(`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq`), so `f` has finitely
many critical values
(`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_momentNormSq_criticalPoints`). These values
`β = μ(x)` index the critical sets `C_β = μ⁻¹(β) ∩ Crit(f)` and the strata of the norm-square
stratification.

## Isotropy algebras near a point

The first ingredient is the upper semicontinuity of isotropy algebras: every point `x` has a
neighbourhood whose points `y` have isotropy algebras `𝔤_y` contained in `𝔤_x`
(`TauCeti.SmoothTwoForm.IsMomentMap.eventually_isotropy_le`). It is read in the weight chart of
the stabilizer `G_x` at `x` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`),
with coordinates `z ∈ ℂⁿ` and weights `βₖ`. Write `ψ = μ ∘ chart⁻¹`. On `𝔤_x` it is
`μ(x) + μ_β(z)`, where the weight model `μ_β` does not depend on the coordinates of weight zero.
So on the subspace `W` of vectors with only weight-zero coordinates, the differential `dψ_z`
takes values in the annihilator `𝔤_x⁰` of `𝔤_x`, at every `z`. At `z = 0` it is onto `𝔤_x⁰`, and
the rank of `dψ_z` on `W` can only increase near `0` (`isOpen_setOfPred_nat_le_rank`), so
`dψ_z(W) = 𝔤_x⁰` for `z` near `0`. An element `ξ` of `𝔤_y` has `dμ^ξ_y = ι_{ξ_M} σ = 0`, so it is
killed by `𝔤_x⁰`, hence lies in `𝔤_x`.

## Finiteness

Now let `y` near `x` be critical for `f`. Since `σ` is nondegenerate, `β_y = K μ(y)` lies in `𝔤_y`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_criticalPoints_momentNormSq_iff`), and so in `𝔤_x`. For
`η ∈ 𝔤_y ⊆ 𝔤_x` the component `μ^η = μ^η(x) + μ_β^η` is critical at `y`, which in the weight
model says `βₖ(η) = 0` for every coordinate `k` with `zₖ ≠ 0` (`TauCeti.weightGenerator`). Writing
`S` for the set of these coordinates and `L_S ⊆ 𝔤_x` for the common kernel of the `βₖ`, `k ∈ S`,
this gives `β_y ∈ L_S`, and `μ_β^η(z) = 0` for `η ∈ L_S`, so `μ(y) = μ(x)` on `L_S`. A covector
`ν` with `K ν ∈ L_S` is determined by its restriction to `L_S`: if `ν` and `ν'` are two such, with
equal restrictions, then `d = ν - ν'` has `⟨d, K d⟩ = 0`. So `μ(y)` is determined by the set `S`
of coordinates, which takes finitely many values. This gives finiteness of `μ(Crit f)` near each
point, and compactness of `M` concludes.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `eventually_isotropy_le`: the isotropy algebras of the points near `x` are contained in `𝔤_x`.
* `exists_mem_nhds_finite_image_criticalPoints_momentNormSq`: near every point, `μ` takes
  finitely many values on the critical set of `‖μ‖²`.
* `finite_image_criticalPoints_momentNormSq`: on a compact manifold, `μ` takes finitely many
  values on the critical set of `‖μ‖²`.
* `finite_image_momentNormSq_criticalPoints`: on a compact manifold, `‖μ‖²` has finitely many
  critical values.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3 and 4 (the critical sets `C_β`, indexed
  by finitely many `β`).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, L'Enseignement
  Mathématique 51 (2005), 117–127.
-/

public section

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The moment map read in a chart -/

section Chart

variable {n : ℕ} {F : Submodule ℝ E} {β : Fin n → StrongDual ℝ F}
  {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {x : M}
  {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The moment map read through the inverse of a chart, `μ ∘ chart⁻¹`, is smooth on the target of
the chart. -/
private theorem contDiffOn_comp_symm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) :
    ContDiffOn ℝ ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
      chart.symm) chart.target :=
  contMDiffOn_iff_contDiffOn.1
    (h.contMDiff_toContinuousLinearMap.comp_contMDiffOn chart.symm.contMDiffOn)

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative of `μ ∘ chart⁻¹` at `z` kills the isotropy algebra of `chart⁻¹ z`: for `ξ` in
it, `dμ^ξ = ι_{ξ_M} σ` vanishes there. -/
private theorem fderiv_comp_symm_apply_eq_zero_of_mem_isotropy
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hz : z ∈ chart.target)
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) {ξ : GroupLieAlgebra I G} {y : M}
    (hzy : chart.symm z = y) (hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy y) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z
      w ξ = 0 := by
  refine (fderiv_comp_symm_apply_of_mem_target h hz hzy w ξ).trans
    ((h.differential_apply_eq_eval₂ _ _ _).trans ?_)
  rw [(InfinitesimalAction.mem_isotropy_iff _ _).1 hξ]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

omit [I'.Boundaryless] [I.Boundaryless] in
/-- In a chart in which `μ = μ(x) + μ_β ∘ chart` on `F`, the derivative of the weight model
component `μ_β^η` at a point `z` of the target is the derivative of `μ ∘ chart⁻¹` followed by
evaluation at `η`. -/
private theorem fderiv_weightMomentMap_apply_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hμ : ∀ y ∈ chart.source, ∀ η : F, μ y (η : E) = μ x (η : E) + weightMomentMap β (chart y) η)
    (hz : z ∈ chart.target) (η : F) :
    fderiv ℝ (fun z' ↦ weightMomentMap β z' η) z =
      (ContinuousLinearMap.apply ℝ ℝ (η : E)).comp (fderiv ℝ ((fun y ↦
        (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z) := by
  have hd : DifferentiableAt ℝ ((fun y ↦
      (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z :=
    ((contDiffOn_comp_symm h).contDiffAt (chart.open_target.mem_nhds hz)).differentiableAt
      (by simp)
  -- On the target, `μ^η ∘ chart⁻¹ - μ^η(x)` is the weight model component `μ_β^η`.
  have heq : (fun z' ↦ (LinearMap.toContinuousLinearMap (μ (chart.symm z')) : StrongDual ℝ E)
      (η : E) - μ x (η : E)) =ᶠ[𝓝 z] fun z' ↦ weightMomentMap β z' η := by
    filter_upwards [chart.open_target.mem_nhds hz] with z' hz'
    have hμz := hμ _ (chart.map_target hz') η
    rw [chart.right_inv hz'] at hμz
    exact sub_eq_iff_eq_add'.2 hμz
  exact ((((ContinuousLinearMap.apply ℝ ℝ (η : E)).hasFDerivAt.comp z
    hd.hasFDerivAt).sub_const (μ x (η : E))).congr_of_eventuallyEq heq.symm).fderiv

omit [I'.Boundaryless] [I.Boundaryless] in
/-- On the vectors whose coordinates of nonzero weight vanish, the derivative of `μ ∘ chart⁻¹` at
every point of the target kills `F`: the weight model does not see these coordinates. -/
private theorem fderiv_comp_symm_apply_eq_zero_of_mem_coordSubmodule
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hμ : ∀ y ∈ chart.source, ∀ η : F, μ y (η : E) = μ x (η : E) + weightMomentMap β (chart y) η)
    (hz : z ∈ chart.target) {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ coordSubmodule {k | β k = 0}) (η : F) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z
      w (η : E) = 0 := by
  have h' := congr($(fderiv_weightMomentMap_apply_eq h hμ hz η) w)
  rw [(hasFDerivAt_weightMomentMap_apply β η z).fderiv] at h'
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h'
  rw [← h']
  -- Every term pairs a coordinate of `w` of weight zero with the vanishing weight.
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  have hk (i : Fin n) : β i η = 0 ∨ (w.1 i = 0 ∧ w.2 i = 0) := by
    by_cases hβ : β i = 0
    · exact Or.inl (by simp [hβ])
    · exact Or.inr (mem_coordSubmodule.1 hw i hβ)
  rw [Finset.sum_eq_zero fun i _ ↦ ?_, Finset.sum_eq_zero fun i _ ↦ ?_, add_zero] <;>
    rcases hk i with h0 | h0 <;> simp [h0]

omit [I'.Boundaryless] [I.Boundaryless] in
/-- In a chart in which `μ = μ(x) + μ_β ∘ chart` on `F`, an element `η` of `F` in the isotropy
algebra of a point `y` of the source has `βₖ(η) = 0` for every coordinate `k` of `chart y` that
is not zero: the rotation generator of the angles `βₖ(η)` vanishes at `chart y`. -/
private theorem weightGenerator_apply_eq_zero_of_mem_isotropy
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hμ : ∀ y ∈ chart.source, ∀ η : F, μ y (η : E) = μ x (η : E) + weightMomentMap β (chart y) η)
    {y : M} (hy : y ∈ chart.source) {η : F}
    (hη : (η : E) ∈ (InfinitesimalAction.fundamental I G I' M).isotropy y) :
    weightGenerator (fun k ↦ β k η) (chart y) = 0 := by
  have hz : chart y ∈ chart.target := chart.map_source hy
  rw [← fderiv_weightMomentMap_apply_eq_zero_iff, fderiv_weightMomentMap_apply_eq h hμ hz]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, zero_apply]
  exact fderiv_comp_symm_apply_eq_zero_of_mem_isotropy h hz w (chart.left_inv hy) hη

end Chart

/-! ### Isotropy algebras near a point -/

variable [CompactSpace G] [T2Space G] [T2Space M]

/-- **Isotropy algebras are upper semicontinuous.** Let a compact commutative Lie group `G` act
smoothly on a finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ`. Then the isotropy algebra `𝔤_y = {ξ | ξ_M(y) = 0}` of every point `y` near
`x` is contained in the isotropy algebra `𝔤_x` of `x`. -/
theorem eventually_isotropy_le
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∀ᶠ y in 𝓝 x, (InfinitesimalAction.fundamental I G I' M).isotropy y ≤
      (InfinitesimalAction.fundamental I G I' M).isotropy x := by
  obtain ⟨n, F, β, -, chart, hiso, -, hx, hcx, -, -, hμ, hsurj, hvan⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  set Φ := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm
  -- `R z` is the derivative of `Φ = μ ∘ chart⁻¹` at `z` on the vectors of weight zero.
  set W := coordSubmodule {k : Fin n | β k = 0}
  set R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → W →L[ℝ] StrongDual ℝ E :=
    fun z ↦ (fderiv ℝ Φ z).comp W.subtypeL
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  -- The covectors killing `𝔤_x = F` are the values of `R 0`.
  have hR0 (ν : StrongDual ℝ E) (hν : ∀ ξ ∈ F, ν ξ = 0) :
      ν ∈ LinearMap.range (R 0 : W →ₗ[ℝ] StrongDual ℝ E) := by
    obtain ⟨w, hw⟩ := hsurj ν fun ξ hξ ↦ hν ξ ((hiso ξ).1 hξ)
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.1
      ((isCompl_coordSubmodule {k : Fin n | β k = 0}).sup_eq_top ▸ Submodule.mem_top (x := w))
    have h₁ := hvan w₁ fun k hk ↦ (mem_coordSubmodule.1 hw₁) k (by simpa using hk)
    rw [map_add, h₁, add_zero] at hw
    exact ⟨⟨w₀, hw₀⟩, hw⟩
  -- On the target, the values of `R z` kill `F`, so they are values of `R 0`.
  have hRz {z} (hz : z ∈ chart.target) : LinearMap.range (R z : W →ₗ[ℝ] StrongDual ℝ E) ≤
      LinearMap.range (R 0 : W →ₗ[ℝ] StrongDual ℝ E) := by
    rintro _ ⟨w, rfl⟩
    exact hR0 _ fun ξ hξ ↦
      fderiv_comp_symm_apply_eq_zero_of_mem_coordSubmodule h hμ hz w.property ⟨ξ, hξ⟩
  -- The rank of `R z` is at least the rank of `R 0` for `z` near `0`.
  have hcont : ContinuousAt R 0 :=
    (((contDiffOn_comp_symm h).continuousOn_fderiv_of_isOpen chart.open_target
      (by simp)).continuousAt (chart.open_target.mem_nhds h0)).clm_comp continuousAt_const
  have hrank : ∀ᶠ z in 𝓝 0, finrank ℝ (LinearMap.range (R 0 : W →ₗ[ℝ] StrongDual ℝ E)) ≤
      finrank ℝ (LinearMap.range (R z : W →ₗ[ℝ] StrongDual ℝ E)) := by
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_setOfPred_nat_le_rank _).mem_nhds
      (le_of_eq (Module.finrank_eq_rank ℝ _)))] with z hz
    simp only [mem_preimage, mem_ofPred_eq] at hz
    unfold LinearMap.rank at hz
    rwa [← Module.finrank_eq_rank, Nat.cast_le] at hz
  have hc : ContinuousAt chart x :=
    chart.contMDiffOn.continuousOn.continuousAt (chart.open_source.mem_nhds hx)
  filter_upwards [chart.open_source.mem_nhds hx,
    hc.eventually (by rw [hcx]; exact hrank.and (chart.open_target.mem_nhds h0))]
    with y hy ⟨hyr, hyt⟩ ξ hξ
  -- Near `0`, `R z` has the same range as `R 0`: the covectors killing `F`. These kill `𝔤_y`.
  refine (hiso ξ).2 (by_contra fun hξF ↦ ?_)
  obtain ⟨f, hfξ, hFf⟩ := Submodule.exists_le_ker_of_notMem hξF
  have hf := hR0 (LinearMap.toContinuousLinearMap f) fun ξ' hξ' ↦ LinearMap.mem_ker.1 (hFf hξ')
  rw [← Submodule.eq_of_le_of_finrank_le (hRz hyt) hyr] at hf
  obtain ⟨w, hw⟩ := hf
  exact hfξ ((congrArg (fun ν : StrongDual ℝ E ↦ ν ξ) hw.symm).trans
    (fderiv_comp_symm_apply_eq_zero_of_mem_isotropy h hyt w (chart.left_inv hy) hξ))

/-! ### The critical values of the norm square -/

variable {K : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

/-- **Near a point, `μ` takes finitely many values on the critical set of `‖μ‖²`.** For a compact
commutative Lie group acting on a symplectic manifold with moment map `μ`, and a symmetric
positive definite `K : 𝔤* → 𝔤`, every point has a neighbourhood on whose critical points of the
norm square `‖μ‖² = ⟨μ, K μ⟩` the moment map takes only finitely many values. -/
theorem exists_mem_nhds_finite_image_criticalPoints_momentNormSq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) (x : M) :
    ∃ U ∈ 𝓝 x, (μ '' (criticalPoints I' (momentNormSq μ K) ∩ U)).Finite := by
  classical
  obtain ⟨n, F, β, -, chart, hiso, -, hx, -, -, -, hμ, -, -⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  -- `L S ⊆ F` is the common kernel of the weights `βₖ`, `k ∈ S`.
  set L : Finset (Fin n) → Submodule ℝ E := fun S ↦
    (⨅ k ∈ S, LinearMap.ker (β k : F →ₗ[ℝ] ℝ)).map F.subtype
  refine ⟨chart.source ∩ {y | (InfinitesimalAction.fundamental I G I' M).isotropy y ≤
    (InfinitesimalAction.fundamental I G I' M).isotropy x},
    inter_mem (chart.open_source.mem_nhds hx) (h.eventually_isotropy_le hσ hG x),
    (finite_iUnion fun S ↦ (?_ : Set.Subsingleton
      {ν : Module.Dual ℝ (GroupLieAlgebra I G) | K ν ∈ L S ∧ ∀ ξ ∈ L S, ν ξ = μ x ξ}).finite).subset
      ?_⟩
  · -- A covector `ν` with `K ν ∈ L S` is determined by its restriction to `L S`.
    rintro ν ⟨hν, hνx⟩ ν' ⟨hν', hν'x⟩
    by_contra hne
    have hd := hKpos (ν - ν') (sub_ne_zero.2 hne)
    have hmem : K (ν - ν') ∈ L S := by
      rw [map_sub]
      exact sub_mem hν hν'
    rw [LinearMap.sub_apply, hνx _ hmem, hν'x _ hmem, sub_self] at hd
    exact lt_irrefl _ hd
  · rintro _ ⟨y, ⟨hyc, hys, hyiso⟩, rfl⟩
    -- `S` is the set of nonzero coordinates of `chart y`.
    refine mem_iUnion.2 ⟨Finset.univ.filter fun k ↦ (chart y).1 k ≠ 0 ∨ (chart y).2 k ≠ 0, ?_, ?_⟩
    · -- `K (μ y)` lies in `𝔤_y ⊆ 𝔤_x = F`, and its weights vanish on the coordinates in `S`.
      have hKy : K (μ y) ∈ (InfinitesimalAction.fundamental I G I' M).isotropy y :=
        (InfinitesimalAction.mem_isotropy_iff _ _).2
          ((h.mem_criticalPoints_momentNormSq_iff hK
            (hσ.isNondegenerate.nondegenerate_bilinFormAt y)).1 hyc)
      have hF : K (μ y) ∈ F := (hiso _).1 (hyiso hKy)
      have hgen := weightGenerator_apply_eq_zero_of_mem_isotropy h hμ hys (η := ⟨_, hF⟩) hKy
      refine Submodule.mem_map_of_mem (f := F.subtype) (p := ⨅ k ∈ _, _) (r := ⟨_, hF⟩) ?_
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun k hk ↦ (weightGenerator_apply_eq_zero_iff _ _).1 hgen k (by simpa using hk)
    · -- On `L S` the weight model term vanishes, so `μ y = μ x` there.
      intro ξ hξ
      obtain ⟨η, hη, rfl⟩ := Submodule.mem_map.1 hξ
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_filter, Finset.mem_univ,
        true_and] at hη
      rw [Submodule.subtype_apply, hμ y hys η, add_eq_left, weightMomentMap_apply,
        Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
      by_cases hk : (chart y).1 k ≠ 0 ∨ (chart y).2 k ≠ 0
      · exact mul_eq_zero_of_left (hη k hk) _
      · simp only [not_or, not_not] at hk
        simp [hk.1, hk.2]

/-- **Kirwan's critical values are finite.** Let a compact commutative Lie group `G`, such as a
torus, act smoothly on a compact finite-dimensional symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and let `K : 𝔤* → 𝔤` be symmetric and positive definite.
Then `μ` takes only finitely many values on the critical set of the norm square
`‖μ‖² = ⟨μ, K μ⟩`. -/
theorem finite_image_criticalPoints_momentNormSq [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) :
    (μ '' criticalPoints I' (momentNormSq μ K)).Finite := by
  choose U hU hfin using h.exists_mem_nhds_finite_image_criticalPoints_momentNormSq hσ hG hK hKpos
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine (t.finite_toSet.biUnion fun x _ ↦ hfin x).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (by rw [ht]; trivial : y ∈ ⋃ x ∈ t, U x)
  exact mem_biUnion hxt ⟨y, ⟨hy, hyx⟩, rfl⟩

/-- **The norm square of a torus moment map has finitely many critical values.** Under the
hypotheses of `TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq`, the
function `‖μ‖² = ⟨μ, K μ⟩` takes only finitely many values on its critical set. -/
theorem finite_image_momentNormSq_criticalPoints [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) :
    (momentNormSq μ K '' criticalPoints I' (momentNormSq μ K)).Finite := by
  refine ((h.finite_image_criticalPoints_momentNormSq hσ hG hK hKpos).image
    fun ν ↦ ν (K ν)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨μ y, ⟨y, hy, rfl⟩, (momentNormSq_apply μ K y).symm⟩

end TauCeti.SmoothTwoForm.IsMomentMap
