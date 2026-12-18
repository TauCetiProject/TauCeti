/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Delzant
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Reindex
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Symplectic toric manifolds are locally determined at their vertices

Let a torus `G` act smoothly and effectively on two compact connected symplectic manifolds
`(M₁, σ₁)` and `(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`,
and with `dim M₁ = dim M₂ = 2 dim G`: two symplectic toric manifolds for the same torus. Let
`p₁ ∈ M₁` and `p₂ ∈ M₂` be fixed points with the same image `v = μ₁(p₁) = μ₂(p₂)`, a common vertex
of the two moment polytopes, and suppose that the two polytopes agree near `v`. Then `p₁` and
`p₂` have equivariantly symplectomorphic neighbourhoods, by a map intertwining the moment maps
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`).

This is the local model at a vertex in the uniqueness half of Delzant's classification of
symplectic toric manifolds by their moment polytopes, in which such local symplectomorphisms over
the faces of the polytope are glued.

The proof compares the weight normal forms at the two fixed points
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`). In a weight chart at `p_j` onto a
ball of `ℂⁿ`, the torus acts by rotating the coordinate `z_k` by a character `χ_k` of real weight
`α_k`, the form is the standard one, and `μ_j = v - ½ Σₖ |z_k|² α_k`.

* **The weights are dual to lattice bases.** The weights at `p_j` are dual to a `ℤ`-basis `b_j` of
  the period lattice of `G` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_basis_apply_eq_coord`), and
  near `v` the moment polytope of `M_j` is the simplicial cone
  `{y | ⟨y, b_j k⟩ ≤ ⟨v, b_j k⟩ for all k}`
  (`TauCeti.SmoothTwoForm.IsMomentMap.eventually_mem_convexHull_range_iff_of_apply_eq_coord`).
* **The cones determine the bases.** The two polytopes agree near `v`, so the two cones agree near
  `v`, and the two bases consist of the same vectors
  (`TauCeti.Toric.IsIntegralLattice.exists_equiv_apply_eq_of_eventually_forall_le_iff`):
  `b₂ (e k) = b₁ k` for a bijection `e` of the coordinates. Hence the weights agree after
  relabelling, `α₂ (e k) = α₁ k`, and so do the characters, since the exponential of the torus is
  onto.
* **The charts compose.** The coordinate permutation `TauCeti.weightReindex e` of `ℂⁿ` preserves
  the standard form and the radius, and intertwines the two rotations and the two model moment
  maps. So the composite of the chart at `p₁`, the permutation and the inverse of the chart at
  `p₂` is the required local symplectomorphism.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`:
  local uniqueness of symplectic toric manifolds at a common vertex of their moment polytopes.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 28–29.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513, Section 2 (the local form of the moment map at a fixed point).
-/

public section

noncomputable section

open Filter Module Real Set Topology
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  [FaithfulSMul G M₂]
  {σ₁ : SmoothTwoForm I₁ M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm I₂ M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

namespace SmoothTwoForm.IsMomentMap

/-! ### Comparing two weight charts -/

section WeightChart

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {c₁ : PartialDiffeomorph I₁ 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) M₁
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞}
  {c₂ : PartialDiffeomorph I₂ 𝓘(ℝ, EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) M₂
    (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) ∞}
  {χ₁ : ι → G →ₜ* Circle} {χ₂ : κ → G →ₜ* Circle} {e : ι ≃ κ}
  {Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsTopologicalGroup G] [CompactSpace G]
  [PreconnectedSpace G] [T2Space G] [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [IsManifold I₁ ∞ M₁]
  [T2Space M₁] [CompactSpace M₁] [PreconnectedSpace M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  [FaithfulSMul G M₁] [FiniteDimensional ℝ E₂] [I₂.Boundaryless] [IsManifold I₂ ∞ M₂]
  [T2Space M₂] [CompactSpace M₂] [PreconnectedSpace M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  [FaithfulSMul G M₂] in
/-- The composite `Φ = c₂⁻¹ ∘ P ∘ c₁` of a weight chart `c₁`, the relabelling `P` of the
coordinates along `e`, matching the characters, and the inverse of a weight chart `c₂` onto a ball
is equivariant on its source. -/
private theorem smul_mem_source_and_apply_smul_eq {r₂ : ℝ}
    (ht₂ : c₂.target = {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r₂ ^ 2})
    (heq₁ : ∀ g : G, ∀ x ∈ c₁.source, g • x ∈ c₁.source ∧
      c₁ (g • x) = weightRotation (fun k ↦ Complex.arg (χ₁ k g)) (c₁ x))
    (heq₂ : ∀ g : G, ∀ x ∈ c₂.source, g • x ∈ c₂.source ∧
      c₂ (g • x) = weightRotation (fun k ↦ Complex.arg (χ₂ k g)) (c₂ x))
    (hχe : ∀ k, χ₂ (e k) = χ₁ k)
    (hsrc : ∀ x, x ∈ Φ.source ↔ x ∈ c₁.source ∧ weightReindex e (c₁ x) ∈ c₂.target)
    (happ : ∀ x, Φ x = c₂.symm (weightReindex e (c₁ x))) (g : G) {x : M₁} (hx : x ∈ Φ.source) :
    g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x := by
  obtain ⟨hx₁, hx₂⟩ := (hsrc x).1 hx
  obtain ⟨hgx₁, hc₁g⟩ := heq₁ g x hx₁
  -- Relabelling turns the rotation of the first chart into the rotation of the second.
  have hrot : weightReindex e (c₁ (g • x)) =
      weightRotation (fun l ↦ Complex.arg (χ₂ l g)) (weightReindex e (c₁ x)) := by
    rw [hc₁g, weightReindex_weightRotation]
    congr 2
    funext l
    simp only [Function.comp_apply, ← hχe (e.symm l), e.apply_symm_apply]
  have hgx₂ : weightReindex e (c₁ (g • x)) ∈ c₂.target := by
    rw [ht₂] at hx₂ ⊢
    rw [hrot, mem_ofPred_eq, norm_fst_sq_add_norm_snd_sq_weightRotation]
    exact hx₂
  refine ⟨(hsrc _).2 ⟨hgx₁, hgx₂⟩, ?_⟩
  -- On the second chart, `g` acts on `c₂⁻¹ z` by the rotation of `z`.
  have hy := c₂.map_target hx₂
  obtain ⟨hgy, hc₂g⟩ := heq₂ g _ hy
  rw [c₂.right_inv hx₂] at hc₂g
  rw [happ, happ, hrot, ← hc₂g]
  exact c₂.left_inv hgy

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsTopologicalGroup G] [CompactSpace G]
  [PreconnectedSpace G] [T2Space G] [LieGroup I ∞ G] [FiniteDimensional ℝ E₁] [I₁.Boundaryless]
  [T2Space M₁] [CompactSpace M₁] [PreconnectedSpace M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  [FaithfulSMul G M₁] [FiniteDimensional ℝ E₂] [I₂.Boundaryless]
  [T2Space M₂] [CompactSpace M₂] [PreconnectedSpace M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  [FaithfulSMul G M₂] in
/-- The composite `Φ = c₂⁻¹ ∘ P ∘ c₁` of two charts pulling the standard symplectic form back to
`σ₁` and `σ₂` and a relabelling `P` of the coordinates pulls `σ₂` back to `σ₁`. -/
private theorem eval₂_mfderiv_eq
    (hω₁ : ∀ x ∈ c₁.source, ∀ v w : TangentSpace I₁ x,
      σ₁.eval₂ x v w = stdSymplecticForm (mvfderiv I₁ c₁ x v) (mvfderiv I₁ c₁ x w))
    (hω₂ : ∀ x ∈ c₂.source, ∀ v w : TangentSpace I₂ x,
      σ₂.eval₂ x v w = stdSymplecticForm (mvfderiv I₂ c₂ x v) (mvfderiv I₂ c₂ x w))
    (hsrc : ∀ x, x ∈ Φ.source ↔ x ∈ c₁.source ∧ weightReindex e (c₁ x) ∈ c₂.target)
    (happ : ∀ x, Φ x = c₂.symm (weightReindex e (c₁ x))) {x : M₁} (hx : x ∈ Φ.source)
    (v w : TangentSpace I₁ x) :
    σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w := by
  obtain ⟨hx₁, hx₂⟩ := (hsrc x).1 hx
  have hy : Φ x ∈ c₂.source := by rw [happ]; exact c₂.map_target hx₂
  -- Near `x`, the second chart after `Φ` is the relabelling after the first chart.
  have hev : (c₂ ∘ Φ) =ᶠ[𝓝 x] (weightReindex e ∘ c₁) :=
    eventually_of_mem (Φ.open_source.mem_nhds hx) fun x' hx' ↦ by
      rw [Function.comp_apply, happ]
      exact c₂.right_inv ((hsrc x').1 hx').2
  have hd (u : TangentSpace I₁ x) :
      mvfderiv I₂ c₂ (Φ x) (mfderiv I₁ I₂ Φ x u) = weightReindex e (mvfderiv I₁ c₁ x u) := by
    rw [← mvfderiv_comp_apply x (c₂.mdifferentiableAt (by simp) hy)
        (Φ.mdifferentiableAt (by simp) hx), hev.mvfderiv_eq,
      mvfderiv_comp_apply x (weightReindex e).differentiableAt.mdifferentiableAt
        (c₁.mdifferentiableAt (by simp) hx₁), mvfderiv_eq_fderiv_apply,
      ContinuousLinearEquiv.fderiv, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    -- The tangent spaces of a normed space are the space itself.
    rfl
  rw [hω₂ _ hy, hd, hd, stdSymplecticForm_weightReindex, hω₁ x hx₁]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsTopologicalGroup G] [CompactSpace G]
  [PreconnectedSpace G] [T2Space G] [LieGroup I ∞ G] [FiniteDimensional ℝ E₁] [I₁.Boundaryless]
  [T2Space M₁] [CompactSpace M₁] [PreconnectedSpace M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  [FaithfulSMul G M₁] [FiniteDimensional ℝ E₂] [I₂.Boundaryless]
  [T2Space M₂] [CompactSpace M₂] [PreconnectedSpace M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  [FaithfulSMul G M₂] in
/-- **Two weight charts with the same weights compose.** Let `c₁` and `c₂` be weight charts at
`p₁ ∈ M₁` and `p₂ ∈ M₂`, the second onto a ball, whose characters and weights agree after
relabelling the coordinates along `e`, and suppose that the moment maps take the same value at
`p₁` and `p₂`. Then `c₂⁻¹ ∘ P ∘ c₁`, for the relabelling `P` of the coordinates, is an equivariant
local symplectomorphism from a neighbourhood of `p₁` to one of `p₂` intertwining the moment
maps. -/
private theorem exists_partialDiffeomorph_of_weightChart {α₁ : ι → StrongDual ℝ E}
    {α₂ : κ → StrongDual ℝ E} {p₁ : M₁} {p₂ : M₂} {r₂ : ℝ} (hpc₁ : p₁ ∈ c₁.source)
    (hc₁p : c₁ p₁ = 0) (hpc₂ : p₂ ∈ c₂.source) (hc₂p : c₂ p₂ = 0)
    (ht₂ : c₂.target = {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r₂ ^ 2})
    (heq₁ : ∀ g : G, ∀ x ∈ c₁.source, g • x ∈ c₁.source ∧
      c₁ (g • x) = weightRotation (fun k ↦ Complex.arg (χ₁ k g)) (c₁ x))
    (heq₂ : ∀ g : G, ∀ x ∈ c₂.source, g • x ∈ c₂.source ∧
      c₂ (g • x) = weightRotation (fun k ↦ Complex.arg (χ₂ k g)) (c₂ x))
    (hω₁ : ∀ x ∈ c₁.source, ∀ v w : TangentSpace I₁ x,
      σ₁.eval₂ x v w = stdSymplecticForm (mvfderiv I₁ c₁ x v) (mvfderiv I₁ c₁ x w))
    (hω₂ : ∀ x ∈ c₂.source, ∀ v w : TangentSpace I₂ x,
      σ₂.eval₂ x v w = stdSymplecticForm (mvfderiv I₂ c₂ x v) (mvfderiv I₂ c₂ x w))
    (hμc₁ : ∀ x ∈ c₁.source, ∀ ξ, μ₁ x ξ = μ₁ p₁ ξ + weightMomentMap α₁ (c₁ x) ξ)
    (hμc₂ : ∀ x ∈ c₂.source, ∀ ξ, μ₂ x ξ = μ₂ p₂ ξ + weightMomentMap α₂ (c₂ x) ξ)
    (hχe : ∀ k, χ₂ (e k) = χ₁ k) (hαe : ∀ k, α₂ (e k) = α₁ k) (hμ : μ₁ p₁ = μ₂ p₂) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, p₁ ∈ Φ.source ∧ Φ p₁ = p₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
        σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  set Φ := (c₁.trans ((weightReindex e).toPartialDiffeomorph (n := ∞))).trans c₂.symm
  have hsrc (x : M₁) : x ∈ Φ.source ↔ x ∈ c₁.source ∧ weightReindex e (c₁ x) ∈ c₂.target := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_toPartialDiffeomorph_source,
      PartialDiffeomorph.coe_trans, ContinuousLinearEquiv.coe_toPartialDiffeomorph]
    simp
  have happ (x : M₁) : Φ x = c₂.symm (weightReindex e (c₁ x)) := by
    rw [PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_trans,
      ContinuousLinearEquiv.coe_toPartialDiffeomorph]
    rfl
  have h0 : weightReindex e (c₁ p₁) ∈ c₂.target := by
    rw [hc₁p, map_zero, ← hc₂p]
    exact c₂.map_source hpc₂
  have hα : α₂ = α₁ ∘ e.symm :=
    funext fun l ↦ by rw [Function.comp_apply, ← hαe, e.apply_symm_apply]
  refine ⟨Φ, (hsrc p₁).2 ⟨hpc₁, h0⟩, ?_,
    fun g x hx ↦ smul_mem_source_and_apply_smul_eq ht₂ heq₁ heq₂ hχe hsrc happ g hx,
    fun x hx v w ↦ eval₂_mfderiv_eq hω₁ hω₂ hsrc happ hx v w, fun x hx ↦ ?_⟩
  · rw [happ, hc₁p, map_zero, ← hc₂p]
    exact c₂.left_inv hpc₂
  · obtain ⟨hx₁, hx₂⟩ := (hsrc x).1 hx
    have hy : Φ x ∈ c₂.source := by
      rw [happ]
      exact c₂.map_target hx₂
    have hcy : c₂ (Φ x) = weightReindex e (c₁ x) := by
      rw [happ]
      exact c₂.right_inv hx₂
    refine LinearMap.ext fun ξ ↦ ?_
    rw [hμc₂ _ hy, hcy, hα, weightMomentMap_weightReindex, ← hμ, ← hμc₁ x hx₁]

end WeightChart

/-! ### Local uniqueness at a vertex -/

/-- **Symplectic toric manifolds are locally determined at their vertices.** Let a torus `G` act
smoothly and effectively on two compact connected symplectic manifolds `(M₁, σ₁)` and `(M₂, σ₂)`
without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, and with
`dim M₁ = dim M₂ = 2 dim G`. Let `p₁ ∈ M₁` and `p₂ ∈ M₂` be fixed points with
`μ₁(p₁) = μ₂(p₂)`, and suppose that the moment polytopes `conv μ₁(M₁)` and `conv μ₂(M₂)` agree
near this common vertex. Then there is a partial diffeomorphism `Φ` from a `G`-invariant
neighbourhood of `p₁` onto a neighbourhood of `p₂` with `Φ p₁ = p₂` which is `G`-equivariant,
pulls `σ₂` back to `σ₁` and satisfies `μ₂ ∘ Φ = μ₁`. -/
theorem exists_partialDiffeomorph_of_convexHull_range_eventuallyEq
    (h₁ : σ₁.IsMomentMap (InfinitesimalAction.fundamental I G I₁ M₁) μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hG₁ : ∀ g : G, SmoothForm.mpullback (fun x : M₁ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₁ = σ₁)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.IsMomentMap (InfinitesimalAction.fundamental I G I₂ M₂) μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hG₂ : ∀ g : G, SmoothForm.mpullback (fun x : M₂ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₂ = σ₂)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) {p₁ : M₁} {p₂ : M₂}
    (hp₁ : p₁ ∈ MulAction.fixedPoints G M₁) (hp₂ : p₂ ∈ MulAction.fixedPoints G M₂)
    (hμ : μ₁ p₁ = μ₂ p₂)
    (hconv : convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))
      =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ p₁) : StrongDual ℝ E)]
        convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E))) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, p₁ ∈ Φ.source ∧ Φ p₁ = p₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
        σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  have hi := isIntegralLattice_periodLatticeMap I G
  have hperiod := mulInvariantExp_two_pi_smul_eq_one_iff I G
  obtain ⟨n₁, χ₁, α₁, c₁, r₁, hχ₁, hint₁, hpc₁, hc₁p, hr₁, ht₁, heq₁, hω₁, hgen₁, hμc₁⟩ :=
    h₁.exists_weightModelChart hσ₁ hG₁ (MulAction.mem_fixedPoints.1 hp₁)
  obtain ⟨n₂, χ₂, α₂, c₂, r₂, hχ₂, hint₂, hpc₂, hc₂p, hr₂, ht₂, heq₂, hω₂, hgen₂, hμc₂⟩ :=
    h₂.exists_weightModelChart hσ₂ hG₂ (MulAction.mem_fixedPoints.1 hp₂)
  obtain ⟨b₁, hα₁⟩ := exists_basis_apply_eq_coord hi hperiod hdim₁ hχ₁ hint₁ hpc₁ heq₁ hgen₁
  obtain ⟨b₂, hα₂⟩ := exists_basis_apply_eq_coord hi hperiod hdim₂ hχ₂ hint₂ hpc₂ heq₂ hgen₂
  -- Near the vertex both polytopes are the simplicial cones of their bases, so the bases agree.
  have hcone₂ := eventually_mem_convexHull_range_iff_of_apply_eq_coord h₂ hσ₂ hG₂ hdim₂ hi hpc₂
    hr₂ ht₂ hgen₂ hμc₂ b₂ hα₂
  rw [← hμ] at hcone₂
  -- The cones open upwards; reflecting through the vertex turns them into cones opening downwards.
  have hcone := ((eventually_mem_convexHull_range_iff_of_apply_eq_coord h₁ hσ₁ hG₁ hdim₁ hi hpc₁
    hr₁ ht₁ hgen₁ hμc₁ b₁ hα₁).and (hcone₂.and (eventuallyEqSet_iff.1 hconv))).mono
      fun _ ⟨h1, h2, h3⟩ ↦ h1.symm.trans (h3.trans h2)
  obtain ⟨e, he⟩ := hi.exists_equiv_apply_eq_of_eventually_forall_le_iff b₁ b₂
    (((continuous_neg.tendsto' _ _ (neg_neg _)).eventually hcone).mono fun _ hy ↦ by
      simpa only [neg_apply, le_neg] using hy)
  -- Hence the weights, and so the characters, agree after relabelling along `e`.
  have hb (k : Fin n₁) (m) : b₂.repr m (e k) = b₁.repr m k := by
    have hb₁ : b₁ = b₂.reindex e.symm := Basis.eq_of_apply_eq fun k ↦ by simp [he]
    rw [hb₁, Basis.repr_reindex_apply, Equiv.symm_symm]
  have hαe (k : Fin n₁) : α₂ (e k) = α₁ k :=
    ContinuousLinearMap.coe_injective (LinearMap.ext_on_range hi.span_range_eq_top fun m ↦ by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hα₂, hα₁, Basis.coord_apply,
        Basis.coord_apply, hb])
  -- Characters with the same weight agree, since the exponential of the torus is onto.
  have hχe (k : Fin n₁) : χ₂ (e k) = χ₁ k := by
    ext g
    obtain ⟨ξ, hξ⟩ := mulInvariantExpAddMonoidHom_surjective (I := I) (G := G) (Additive.ofMul g)
    rw [mulInvariantExpAddMonoidHom_apply, Additive.ofMul.injective.eq_iff] at hξ
    subst hξ
    exact congrArg _ ((hχ₂ (e k) ξ).trans ((hαe k).symm ▸ (hχ₁ k ξ).symm))
  exact exists_partialDiffeomorph_of_weightChart hpc₁ hc₁p hpc₂ hc₂p ht₂ heq₁ heq₂ hω₁ hω₂ hμc₁
    hμc₂ hχe hαe hμ



end SmoothTwoForm.IsMomentMap

end TauCeti
