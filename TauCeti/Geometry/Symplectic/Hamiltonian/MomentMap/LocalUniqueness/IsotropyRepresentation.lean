/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Face
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Orbit
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Reindex
import TauCeti.Geometry.Symplectic.WeightDecomposition
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Real

/-!
# The isotropy representations of a symplectic toric manifold over a point of its polytope

Let a compact connected commutative Lie group `G` act on two symplectic toric manifolds
`(M₁, σ₁, μ₁)` and `(M₂, σ₂, μ₂)`, and let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same moment image `c`,
near which the two moment polytopes agree. The two points then have the same stabilizer `K`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.stabilizer_eq_of_convexHull_range_eventuallyEq`).
This file proves that the isotropy representations of `K` on `(T_{x₁} M₁, σ₁)` and
`(T_{x₂} M₂, σ₂)`, by the differentials `dg` of `g ∈ K`, are isomorphic: some linear
symplectomorphism `T_{x₁} M₁ ≃ T_{x₂} M₂` intertwines them
(`exists_continuousLinearEquiv_of_convexHull_range_eventuallyEq`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`). So the polytope near `c` determines the linear data
of the action over `c`, the input of the comparison of Hamiltonian neighbourhoods of orbits by
their linear data (`exists_partialDiffeomorph_apply_eq_of_symplecticSlice`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) in the construction of local models over the faces
of the polytope. At a vertex, where `K = G`, the comparison of the weights is part of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`.

The proof compares weight charts of `K` at the two points
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_localCone_eq_add_range_weightMomentMap`). The
differential at `x` of such a chart identifies `(T_x M, σ_x)` with `ℂⁿ`, `n = dim G`, intertwining
`dg_x` with the rotation of each coordinate `z_k` by a character `χ_k(g)`, where
`χ_k(exp ξ) = e^{i β_k(ξ)}` for real weights `β_k` on the isotropy algebra `𝔤_x`. So it suffices to
show that the two families of real weights agree after reindexing; the reindexing of `ℂⁿ` then
gives the symplectomorphism. The weights are pinned down by three properties of each family.

* **The cone.** The local cone at `x` is the annihilator of `𝔤_x` plus the cone spanned by the
  `-β_k`. The two local cones agree
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.localCone_eq_of_convexHull_range_eventuallyEq`), so
  on `𝔤_x` every weight of either family is a nonnegative combination of the weights of the other.
* **The lattice.** The action is effective, so an element of `K` is determined by its characters
  (`TauCeti.eq_one_of_eventuallyEq_id`). Hence `ξ ∈ 𝔤_x` has `exp ξ = 1` exactly when every
  `β_k(ξ)` lies in `2πℤ`, and the two families have the same integral points. The same argument
  shows that each family separates the points of `𝔤_x`.
* **The count.** At most `dim 𝔤_x` characters are nontrivial. The orbit tangent space, of dimension
  `n - dim 𝔤_x`, is isotropic and fixed by `K` because `G` is commutative, so it has no component
  along the planes of the nontrivial characters
  (`TauCeti.SmoothTwoForm.IsMomentMap.card_le_finrank_isotropy`).

These are the hypotheses of
`TauCeti.exists_equiv_apply_eq_of_eq_sum_nonneg_of_mem_range_intCast_iff`, which gives the
reindexing. Since `K = exp 𝔤_x`
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`), equal weights give
equal characters.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `exists_continuousLinearEquiv_of_convexHull_range_eventuallyEq`: points of two symplectic toric
  manifolds over a common value, near which the polytopes agree, have isomorphic isotropy
  representations.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 7 (the local models over the
  faces of the polytope).
-/

public section

open Filter Function Module Set Topology
open scoped Manifold ContDiff Pointwise Real

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]

section Chart


/-- The rotation by the angles `θ` rotates each plane of the standard Darboux basis of `ℂⁿ` by the
angle `θ k`. -/
private theorem weightRotation_stdDarbouxBasis {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    weightRotation θ (stdDarbouxBasis n (k, 0)) =
        Real.cos (θ k) • stdDarbouxBasis n (k, 0) + Real.sin (θ k) • stdDarbouxBasis n (k, 1) ∧
      weightRotation θ (stdDarbouxBasis n (k, 1)) =
        -Real.sin (θ k) • stdDarbouxBasis n (k, 0) + Real.cos (θ k) • stdDarbouxBasis n (k, 1) := by
  simp only [stdDarbouxBasis_zero, stdDarbouxBasis_one]
  constructor <;> ext j <;> by_cases hj : j = k <;>
    simp [weightRotation_apply_fst, weightRotation_apply_snd, hj]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  [FaithfulSMul G M] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} [T2Space G]

omit [I.Boundaryless] [CompactSpace G] [T2Space M] [FaithfulSMul G M] in
/-- **At most `dim 𝔤_x` characters are nontrivial.** Let `L` identify `(T_x M, σ_x)`
symplectically with `ℂⁿ`, intertwining the differentials `dg_x`, `g ∈ G_x`, with the rotations by
the characters `χₖ(g)`. The preimage under `L` of the standard Darboux basis is a Darboux basis
of `(T_x M, σ_x)` whose planes are rotated by the `χₖ`, so the count of
`TauCeti.SmoothTwoForm.IsMomentMap.card_le_finrank_isotropy` applies. -/
private theorem card_le_finrank_isotropy_of_continuousLinearEquiv
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {x : M} {n : ℕ} {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
    (L : TangentSpace 𝓘(ℝ, E') x ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hL : ∀ v w, σ.eval₂ x v w = stdSymplecticForm (L v) (L w))
    (hequiv : ∀ (g : MulAction.stabilizer G x) v,
      L (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun y : M ↦ (g : G) • y) x v) =
        weightRotation (fun k ↦ Complex.arg (χ k g)) (L v))
    (s : Finset (Fin n)) (hs : ∀ k ∈ s, ∃ g, χ k g ≠ 1) :
    s.card ≤ finrank ℝ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) := by
  have hd : ∀ g ∈ MulAction.stabilizer G x,
      MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  -- The preimage of the standard Darboux basis is a Darboux basis of `(T_x M, σ_x)`.
  have hb := (isDarbouxBasis_stdDarbouxBasis n).map (ω' := hσ.isNondegenerate.symplecticFormAt x)
    (e := L.symm.toLinearEquiv) (SymplecticForm.isSymplectomorphism_iff.2 fun u w ↦ by
      rw [IsNondegenerate.symplecticFormAt_apply, hL]
      simp)
  -- The differentials `dg_x` rotate its planes by the characters.
  have hrot (g : MulAction.stabilizer G x) (k : Fin n) (i : Fin 2) :
      L (tangentRepresentation hd g ((stdDarbouxBasis n).map L.symm.toLinearEquiv (k, i))) =
        weightRotation (fun k ↦ Complex.arg (χ k g)) (stdDarbouxBasis n (k, i)) := by
    rw [tangentRepresentation_apply, Basis.map_apply]
    exact (hequiv g _).trans (by simp)
  refine h.toIsMomentMap.card_le_finrank_isotropy hσ hdim.le hd hb (χ := χ)
    (fun g k ↦ ⟨L.injective ?_, L.injective ?_⟩) fun k hk ↦ ?_
  · have key : L ((χ k g : ℂ).re • L.symm (stdDarbouxBasis n (k, 0)) +
        (χ k g : ℂ).im • L.symm (stdDarbouxBasis n (k, 1))) =
          (χ k g : ℂ).re • stdDarbouxBasis n (k, 0) +
            (χ k g : ℂ).im • stdDarbouxBasis n (k, 1) := by
      simp
    refine (hrot g k 0).trans ?_
    rw [(weightRotation_stdDarbouxBasis _ k).1, Complex.cos_arg (Circle.coe_ne_zero _),
      Complex.sin_arg, Circle.norm_coe, div_one, div_one]
    exact key.symm
  · have key : L (-(χ k g : ℂ).im • L.symm (stdDarbouxBasis n (k, 0)) +
        (χ k g : ℂ).re • L.symm (stdDarbouxBasis n (k, 1))) =
          -(χ k g : ℂ).im • stdDarbouxBasis n (k, 0) +
            (χ k g : ℂ).re • stdDarbouxBasis n (k, 1) := by
      simp
    refine (hrot g k 1).trans ?_
    rw [(weightRotation_stdDarbouxBasis _ k).2, Complex.cos_arg (Circle.coe_ne_zero _),
      Complex.sin_arg, Circle.norm_coe, div_one, div_one]
    exact key.symm
  · obtain ⟨g, hg⟩ := hs k hk
    exact ⟨g, fun h' ↦ hg (Circle.ext (by simpa using h'))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include I in
/-- **The characters of a weight chart determine the elements of `G_x`.** An element of `G_x`
whose characters `χₖ` are all trivial acts as the identity on the source of the weight chart, a
neighbourhood of `x`, so it is `1` because the action is effective
(`TauCeti.eq_one_of_eventuallyEq_id`). -/
private theorem eq_one_of_forall_apply_eq_one {n : ℕ} {x : M}
    {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
    {chart : PartialDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} (hx : x ∈ chart.source)
    (hequiv : ∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
      chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y))
    (g : MulAction.stabilizer G x) (hg : ∀ k, χ k g = 1) : g = 1 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hrot : weightRotation (fun k ↦ Complex.arg (χ k g)) = ContinuousLinearMap.id ℝ _ :=
    (weightRotation_eq_id_iff _).2 fun k ↦ ⟨0, by
      rw [hg k, Circle.coe_one, Complex.arg_one, Int.cast_zero, zero_mul]⟩
  have heq : (fun y : M ↦ (g : G) • y) =ᶠ[𝓝 x] id :=
    eventually_of_mem (chart.open_source.mem_nhds hx) fun y hy ↦
      chart.toPartialEquiv.injOn (hequiv g y hy).1 hy (by
        rw [(hequiv g y hy).2, hrot, ContinuousLinearMap.id_apply]
        rfl)
  exact Subtype.ext (eq_one_of_eventuallyEq_id 𝓘(ℝ, E') I heq)

/-- The linear data of a weight chart of the stabilizer `G_x` at a point `x` of a symplectic toric
manifold: its differential `L` at `x` identifies `(T_x M, σ_x)` symplectically with `ℂⁿ`,
`n = dim G`, intertwining the differentials `dg_x`, `g ∈ G_x`, with the rotations by the
characters `χₖ(g)`; the characters determine the elements of `G_x`; at most `dim 𝔤_x` of them are
nontrivial; and the local cone at `x` is the annihilator of `𝔤_x` plus the image of the weight
model of the `βₖ`. -/
private theorem exists_weightChart_linearData (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    ∃ (n : ℕ) (χ : Fin n → MulAction.stabilizer G x →ₜ* Circle) (β : Fin n → StrongDual ℝ E)
      (L : TangentSpace 𝓘(ℝ, E') x ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      n = finrank ℝ E ∧
      (∀ k (g : MulAction.stabilizer G x),
        ∀ ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x,
          (g : G) = mulInvariantExp ξ → χ k g = Circle.exp (β k ξ)) ∧
      (∀ v w, σ.eval₂ x v w = stdSymplecticForm (L v) (L w)) ∧
      (∀ (g : MulAction.stabilizer G x) v,
        L (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun y : M ↦ (g : G) • y) x v) =
          weightRotation (fun k ↦ Complex.arg (χ k g)) (L v)) ∧
      (∀ g : MulAction.stabilizer G x, (∀ k, χ k g = 1) → g = 1) ∧
      (∀ s : Finset (Fin n), (∀ k ∈ s, ∃ g, χ k g ≠ 1) →
        s.card ≤ finrank ℝ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)) ∧
      localCone 𝓘(ℝ, E') μ x =
        {ν | ∀ ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x, ν ξ = 0} +
          range (weightMomentMap β) := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  obtain ⟨n, χ, β, chart, hχ, hx, -, hequiv, hform, -, hcone⟩ :=
    h.toIsMomentMap.exists_localCone_eq_add_range_weightMomentMap hσ h.mpullback_smul x
  have hchart : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      chart x :=
    (chart.contMDiffOn_toFun.contMDiffAt (chart.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  -- The differential `Lc` of the chart at `x` is injective, since it is symplectic.
  set Lc := mvfderiv 𝓘(ℝ, E') chart x with hLc
  have hinj : Injective Lc := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦
      isNondegenerate_iff_separatingLeft.1 hσ.isNondegenerate x v fun w ↦ ?_
    rw [hform x hx]
    simp only [← hLc, hv, map_zero, LinearMap.zero_apply]
  -- The chart is a local diffeomorphism, so `dim M = 2n`, and `n = dim G`.
  have hfin : finrank ℝ (TangentSpace 𝓘(ℝ, E') x) =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ chart hx).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv.finrank_eq
  have hn : n = finrank ℝ E := by
    have h' : finrank ℝ E' = n + n := by
      simpa [Module.finrank_prod, finrank_euclideanSpace_fin] using hfin
    omega
  let L := (LinearMap.linearEquivOfInjective Lc.toLinearMap hinj hfin).toContinuousLinearEquiv
  have hd (g : G) : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') (fun y : M ↦ g • y) x :=
    ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  -- The differential intertwines `dg_x` with the rotation by the characters of `g`.
  have hequivL (g : MulAction.stabilizer G x) (v : TangentSpace 𝓘(ℝ, E') x) :
      L (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun y : M ↦ (g : G) • y) x v) =
        weightRotation (fun k ↦ Complex.arg (χ k g)) (L v) := by
    have hev : (chart ∘ fun y : M ↦ (g : G) • y) =ᶠ[𝓝 x]
        (weightRotation (fun k ↦ Complex.arg (χ k g)) ∘ chart) :=
      eventually_of_mem (chart.open_source.mem_nhds hx) fun y hy ↦ (hequiv g y hy).2
    have hgx : (g : G) • x = x := MulAction.mem_stabilizer_iff.1 g.property
    have h1 := DFunLike.congr_fun hev.mvfderiv_eq v
    rw [mvfderiv_comp_apply_of_eq x (hgx ▸ hchart) (hd g) hgx,
      ContinuousLinearMap.mvfderiv_comp_apply _ hchart] at h1
    exact h1
  exact ⟨n, χ, β, L, hn, hχ, fun v w ↦ hform x hx v w, hequivL,
    eq_one_of_forall_apply_eq_one (I := I) hx hequiv,
    card_le_finrank_isotropy_of_continuousLinearEquiv h hσ hdim L (fun v w ↦ hform x hx v w)
      hequivL, hcone⟩

omit [CompactSpace G] [CompactSpace M] [PreconnectedSpace M] [FaithfulSMul G M] in
/-- The real weights `βₖ` of a weight chart of `G_x` at `x` read off the elements of `𝔤_x` that
exponentiate to `1`: `exp ξ = 1` exactly when every `βₖ(ξ)` lies in `2πℤ`. -/
private theorem mulInvariantExp_eq_one_iff {n : ℕ} {x : M}
    {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle} {β : Fin n → StrongDual ℝ E}
    (hχ : ∀ k (g : MulAction.stabilizer G x),
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x,
        (g : G) = mulInvariantExp ξ → χ k g = Circle.exp (β k ξ))
    (heff : ∀ g : MulAction.stabilizer G x, (∀ k, χ k g = 1) → g = 1) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) :
    mulInvariantExp ξ = 1 ↔ ∀ k, (2 * π)⁻¹ * β k ξ ∈ range Int.cast := by
  have hmem : mulInvariantExp ξ ∈ MulAction.stabilizer G x := by
    simpa using mulInvariantExp_smul_mem_stabilizer (I' := 𝓘(ℝ, E')) ⟨ξ, hξ⟩ 1
  have hχξ (k : Fin n) : χ k ⟨_, hmem⟩ = Circle.exp (β k ξ) := hχ k _ ξ hξ rfl
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (⟨_, hmem⟩ : MulAction.stabilizer G x) = 1 := Subtype.ext h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hχξ k).symm.trans (by rw [h1, map_one]))
    exact ⟨m, by rw [hm]; field_simp⟩
  · refine congrArg Subtype.val (heff ⟨_, hmem⟩ fun k ↦ ?_)
    obtain ⟨m, hm⟩ := h k
    rw [hχξ k, show β k ξ = m * (2 * π) by rw [hm]; field_simp, Circle.exp_int_mul_two_pi]

omit [CompactSpace G] [CompactSpace M] [PreconnectedSpace M] [FaithfulSMul G M] in
/-- The real weights of a weight chart of `G_x` at `x` separate the points of `𝔤_x`. -/
private theorem eq_zero_of_forall_weight_eq_zero {n : ℕ} {x : M}
    {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle} {β : Fin n → StrongDual ℝ E}
    (hχ : ∀ k (g : MulAction.stabilizer G x),
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x,
        (g : G) = mulInvariantExp ξ → χ k g = Circle.exp (β k ξ))
    (heff : ∀ g : MulAction.stabilizer G x, (∀ k, χ k g = 1) → g = 1) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)
    (h0 : ∀ k, β k ξ = 0) : ξ = 0 := by
  refine forall_mulInvariantExp_smul_eq_one_iff.1 fun t ↦
    (mulInvariantExp_eq_one_iff hχ heff (Submodule.smul_mem _ t hξ)).2 fun k ↦ ⟨0, ?_⟩
  -- `t • ξ` is taken in `GroupLieAlgebra I G`, the model space `E` of `β k`.
  rw [show β k (t • ξ) = t * β k ξ from (β k).map_smul t ξ, h0 k, mul_zero, mul_zero,
    Int.cast_zero]

omit [CompactSpace G] [CompactSpace M] [PreconnectedSpace M] [FaithfulSMul G M] in
/-- A weight `βₖ` of a weight chart of `G_x` at `x` which does not vanish on `𝔤_x` belongs to a
nontrivial character `χₖ`: some `exp ξ`, `ξ ∈ 𝔤_x`, has `βₖ(ξ) = π`, so `χₖ(exp ξ) = -1`. -/
private theorem exists_apply_ne_one_of_weight_ne_zero {n : ℕ} {x : M}
    {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle} {β : Fin n → StrongDual ℝ E}
    (hχ : ∀ k (g : MulAction.stabilizer G x),
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x,
        (g : G) = mulInvariantExp ξ → χ k g = Circle.exp (β k ξ)) {k : Fin n}
    {ξ : GroupLieAlgebra I G} (hξ : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)
    (hk : β k ξ ≠ 0) : ∃ g, χ k g ≠ 1 := by
  set ξ' := (π / β k ξ) • ξ
  have hξ' : ξ' ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x :=
    Submodule.smul_mem _ _ hξ
  have hβ : β k ξ' = π := by
    rw [show β k ξ' = π / β k ξ * β k ξ from (β k).map_smul _ ξ]
    field_simp
  have hmem : mulInvariantExp ξ' ∈ MulAction.stabilizer G x := by
    simpa using mulInvariantExp_smul_mem_stabilizer (I' := 𝓘(ℝ, E')) ⟨ξ', hξ'⟩ 1
  refine ⟨⟨_, hmem⟩, fun h ↦ ?_⟩
  rw [hχ k _ ξ' hξ' rfl, hβ] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have h1 : (1 : ℝ) = 2 * m := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp at hm
    linarith
  have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

end Chart

omit [FiniteDimensional ℝ E] in
/-- If the annihilator of a set `S` plus the image of the weight model of `β` equals the
annihilator of `S` plus the image of the weight model of `β'`, then on `S` every `β' j` is a
nonnegative combination of the `β i`. -/
private theorem exists_nonneg_forall_apply_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Set E} {β : ι → StrongDual ℝ E} {β' : κ → StrongDual ℝ E}
    (h : {ν : StrongDual ℝ E | ∀ ξ ∈ S, ν ξ = 0} + range (weightMomentMap β') =
      {ν : StrongDual ℝ E | ∀ ξ ∈ S, ν ξ = 0} + range (weightMomentMap β)) (j : κ) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ ∀ ξ ∈ S, β' j ξ = ∑ i, t i * β i ξ := by
  have hj : -β' j ∈ range (weightMomentMap β') := by
    rw [range_weightMomentMap]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hj' : -β' j ∈ {ν : StrongDual ℝ E | ∀ ξ ∈ S, ν ξ = 0} + range (weightMomentMap β') :=
    ⟨0, fun _ _ ↦ rfl, _, hj, zero_add _⟩
  rw [h] at hj'
  obtain ⟨ν, hν, _, ⟨w, rfl⟩, hsum⟩ := hj'
  refine ⟨fun i ↦ 1 / 2 * (w.1 i ^ 2 + w.2 i ^ 2), fun i ↦ by positivity, fun ξ hξ ↦ ?_⟩
  have h1 := congrArg (fun φ : StrongDual ℝ E ↦ φ ξ) hsum
  simp only [add_apply, neg_apply, hν ξ hξ, zero_add,
    weightMomentMap_apply] at h1
  rw [← neg_neg (β' j ξ), ← h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [I.Boundaryless] [CompactSpace G] in
/-- **Two families of weights on `𝔤_x` with the same cone, lattice and count agree.** Let `β₁`
and `β₂` be families of covectors on `𝔤`, indexed by `Fin n` for the same `n`, which separate the
points of a subalgebra `S`, have at most `dim S` members not vanishing on `S`, give the same
annihilator-plus-cone `{ν | ν|_S = 0} + cone {-βₖ}`, and take values in `2πℤ` on the same points
of `S`. Then they agree on `S` after reindexing. -/
private theorem exists_equiv_forall_apply_eq_of_add_range_weightMomentMap_eq
    {S : LieSubalgebra ℝ (GroupLieAlgebra I G)} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {β₁ : Fin n₁ → StrongDual ℝ E} {β₂ : Fin n₂ → StrongDual ℝ E}
    (hsep₁ : ∀ ξ ∈ S, (∀ k, β₁ k ξ = 0) → ξ = 0) (hsep₂ : ∀ ξ ∈ S, (∀ k, β₂ k ξ = 0) → ξ = 0)
    (hcnt₁ : ∀ s : Finset (Fin n₁), (∀ k ∈ s, ∃ ξ ∈ S, β₁ k ξ ≠ 0) → s.card ≤ finrank ℝ S)
    (hcnt₂ : ∀ s : Finset (Fin n₂), (∀ k ∈ s, ∃ ξ ∈ S, β₂ k ξ ≠ 0) → s.card ≤ finrank ℝ S)
    (hcone : {ν : StrongDual ℝ E | ∀ ξ ∈ S, ν ξ = 0} + range (weightMomentMap β₁) =
      {ν : StrongDual ℝ E | ∀ ξ ∈ S, ν ξ = 0} + range (weightMomentMap β₂))
    (hint : ∀ ξ ∈ S,
      (∀ k, (2 * π)⁻¹ * β₁ k ξ ∈ range Int.cast) ↔ ∀ k, (2 * π)⁻¹ * β₂ k ξ ∈ range Int.cast) :
    ∃ e : Fin n₁ ≃ Fin n₂, ∀ k, ∀ ξ ∈ S, β₂ (e k) ξ = β₁ k ξ := by
  classical
  -- The weights restricted to `S`, normalized by `2π`.
  let F : Submodule ℝ E := S.toSubmodule
  let r₁ : Fin n₁ → Dual ℝ F := fun k ↦ (2 * π)⁻¹ • ((β₁ k : E →ₗ[ℝ] ℝ).comp F.subtype)
  let r₂ : Fin n₂ → Dual ℝ F := fun k ↦ (2 * π)⁻¹ • ((β₂ k : E →ₗ[ℝ] ℝ).comp F.subtype)
  have hr₁ (k : Fin n₁) (ξ : F) : r₁ k ξ = (2 * π)⁻¹ * β₁ k ξ := rfl
  have hr₂ (k : Fin n₂) (ξ : F) : r₂ k ξ = (2 * π)⁻¹ * β₂ k ξ := rfl
  have h2π : (2 * π)⁻¹ ≠ 0 := by positivity
  have hcard {n : ℕ} {β : Fin n → StrongDual ℝ E}
      (hc : ∀ s : Finset (Fin n), (∀ k ∈ s, ∃ ξ ∈ S, β k ξ ≠ 0) → s.card ≤ finrank ℝ S) :
      Nat.card {k // (2 * π)⁻¹ • ((β k : E →ₗ[ℝ] ℝ).comp F.subtype) ≠ 0} ≤ finrank ℝ F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine hc _ fun k hk ↦ ?_
    obtain ⟨ξ, hξ⟩ := not_forall.1 fun h ↦ (Finset.mem_filter.1 hk).2 (LinearMap.ext h)
    exact ⟨ξ.val, ξ.property, fun h0 ↦ hξ (by simp [h0])⟩
  have hcomb {ι κ : Type} [Fintype ι] [Fintype κ] {β : ι → StrongDual ℝ E}
      {β' : κ → StrongDual ℝ E}
      (h : {ν : StrongDual ℝ E | ∀ ξ ∈ S, ν ξ = 0} + range (weightMomentMap β') =
        {ν : StrongDual ℝ E | ∀ ξ ∈ S, ν ξ = 0} + range (weightMomentMap β)) (j : κ) :
      ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧
        (2 * π)⁻¹ • ((β' j : E →ₗ[ℝ] ℝ).comp F.subtype) =
          ∑ i, t i • (2 * π)⁻¹ • ((β i : E →ₗ[ℝ] ℝ).comp F.subtype) := by
    obtain ⟨t, ht, hβ⟩ := exists_nonneg_forall_apply_eq_sum h j
    refine ⟨t, ht, LinearMap.ext fun ξ ↦ ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe, LinearMap.sum_apply, smul_eq_mul, hβ ξ ξ.property,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsep {n : ℕ} {β : Fin n → StrongDual ℝ E} (hβ : ∀ ξ ∈ S, (∀ k, β k ξ = 0) → ξ = 0)
      (ξ : F) (h0 : ∀ k, (2 * π)⁻¹ • ((β k : E →ₗ[ℝ] ℝ).comp F.subtype) ξ = 0) : ξ = 0 :=
    Subtype.ext (hβ ξ.val ξ.property fun k ↦ (mul_eq_zero.1 (h0 k)).resolve_left h2π)
  have hint' : ∀ ξ : F, (∀ i, r₁ i ξ ∈ range Int.cast) ↔ ∀ j, r₂ j ξ ∈ range Int.cast := by
    intro ξ
    simp only [hr₁, hr₂]
    exact hint ξ.val ξ.property
  obtain ⟨e, he⟩ := exists_equiv_apply_eq_of_eq_sum_nonneg_of_mem_range_intCast_iff (a := r₁)
    (b := r₂) (by rw [Fintype.card_fin, Fintype.card_fin, hn]) (hsep hsep₁) (hsep hsep₂)
    (hcard hcnt₁) (hcard hcnt₂) (hcomb hcone.symm) (hcomb hcone) hint'
  refine ⟨e, fun k ξ hξ ↦ mul_left_cancel₀ h2π ?_⟩
  simpa only [hr₁, hr₂] using congrArg (fun φ : Dual ℝ F ↦ φ ⟨ξ, hξ⟩) (he k)

/-! ### Comparing two symplectic toric manifolds over a common value -/

section Compare

variable [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁] {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁}
  {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂] {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂}
  {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [CompactSpace G] [PreconnectedSpace G] [FiniteDimensional ℝ E₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [FaithfulSMul G M₁] [FiniteDimensional ℝ E₂]
  [T2Space M₂] [CompactSpace M₂] [PreconnectedSpace M₂] [FaithfulSMul G M₂] in
/-- **Linear charts with the same characters give an isomorphism of isotropy representations.**
Let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same stabilizer, and let `Lⱼ` identify `(T_{xⱼ} Mⱼ, σⱼ)`
symplectically with `ℂ^{nⱼ}`, intertwining each `dg` with the rotation by the characters
`χⱼₖ(g)`. If `χ₂ (e k) = χ₁ k` for a bijection `e`, then `L₂⁻¹ ∘ (reindexing along e) ∘ L₁` is a
linear symplectomorphism intertwining the two isotropy representations. -/
private theorem exists_continuousLinearEquiv_of_apply_eq {x₁ : M₁} {x₂ : M₂}
    (hstab : MulAction.stabilizer G x₁ = MulAction.stabilizer G x₂) {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) {χ₁ : Fin n₁ → MulAction.stabilizer G x₁ →ₜ* Circle}
    {χ₂ : Fin n₂ → MulAction.stabilizer G x₂ →ₜ* Circle}
    (L₁ : TangentSpace 𝓘(ℝ, E₁) x₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₁))
    (L₂ : TangentSpace 𝓘(ℝ, E₂) x₂ ≃L[ℝ] EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂))
    (hL₁ : ∀ v w, σ₁.eval₂ x₁ v w = stdSymplecticForm (L₁ v) (L₁ w))
    (hL₂ : ∀ v w, σ₂.eval₂ x₂ v w = stdSymplecticForm (L₂ v) (L₂ w))
    (heq₁ : ∀ (g : MulAction.stabilizer G x₁) v,
      L₁ (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (fun y : M₁ ↦ (g : G) • y) x₁ v) =
        weightRotation (fun k ↦ Complex.arg (χ₁ k g)) (L₁ v))
    (heq₂ : ∀ (g : MulAction.stabilizer G x₂) v,
      L₂ (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (fun y : M₂ ↦ (g : G) • y) x₂ v) =
        weightRotation (fun k ↦ Complex.arg (χ₂ k g)) (L₂ v))
    (hχ : ∀ k (g : G) (hg₁ : g ∈ MulAction.stabilizer G x₁) (hg₂ : g ∈ MulAction.stabilizer G x₂),
      χ₂ (e k) ⟨g, hg₂⟩ = χ₁ k ⟨g, hg₁⟩) :
    ∃ A : TangentSpace 𝓘(ℝ, E₁) x₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₂) x₂,
      (∀ u v, σ₂.eval₂ x₂ (A u) (A v) = σ₁.eval₂ x₁ u v) ∧
      ∀ g ∈ MulAction.stabilizer G x₁, ∀ v : TangentSpace 𝓘(ℝ, E₁) x₁,
        A (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (fun y : M₁ ↦ g • y) x₁ v) =
          mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (fun y : M₂ ↦ g • y) x₂ (A v) := by
  let A := L₁.trans ((weightReindex e).trans L₂.symm)
  have hA (w : TangentSpace 𝓘(ℝ, E₁) x₁) : L₂ (A w) = weightReindex e (L₁ w) := by
    simp [A]
  refine ⟨A, fun u v ↦ ?_, fun g hg v ↦ ?_⟩
  · rw [hL₂, hL₁, hA, hA, stdSymplecticForm_weightReindex]
  · have hg₂ : g ∈ MulAction.stabilizer G x₂ := hstab ▸ hg
    have hθ : (fun k ↦ Complex.arg (χ₁ k ⟨g, hg⟩)) ∘ e.symm =
        fun k ↦ Complex.arg (χ₂ k ⟨g, hg₂⟩) := by
      funext m
      simp only [Function.comp_apply]
      rw [← hχ (e.symm m) g hg hg₂, Equiv.apply_symm_apply]
    apply L₂.injective
    calc L₂ (A (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (fun y : M₁ ↦ g • y) x₁ v))
        = weightReindex e (L₁ (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (fun y : M₁ ↦ g • y) x₁ v)) := hA _
      _ = weightReindex e (weightRotation (fun k ↦ Complex.arg (χ₁ k ⟨g, hg⟩)) (L₁ v)) :=
        congrArg _ (heq₁ ⟨g, hg⟩ v)
      _ = weightRotation (fun k ↦ Complex.arg (χ₂ k ⟨g, hg₂⟩)) (L₂ (A v)) := by
        rw [weightReindex_weightRotation, hθ, hA]
      _ = L₂ (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (fun y : M₂ ↦ g • y) x₂ (A v)) :=
        (heq₂ ⟨g, hg₂⟩ (A v)).symm

/-- **Points over a common value have isomorphic isotropy representations.** Let a compact
connected commutative Lie group `G` act on two symplectic toric manifolds `(M₁, σ₁, μ₁)` and
`(M₂, σ₂, μ₂)`, and let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same moment image `c`, near which the two
moment polytopes agree. Then `x₁` and `x₂` have the same stabilizer `K`
(`stabilizer_eq_of_convexHull_range_eventuallyEq`), and there is a linear symplectomorphism
`A : (T_{x₁} M₁, σ₁) ≃ (T_{x₂} M₂, σ₂)` intertwining the differentials `dg` of every `g ∈ K`: the
isotropy representations of `K` at `x₁` and `x₂` are isomorphic symplectic representations. -/
theorem exists_continuousLinearEquiv_of_convexHull_range_eventuallyEq
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂}
    (hμ : μ₁ x₁ = μ₂ x₂)
    (hconv :
      convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))
        =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E)]
        convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E))) :
    ∃ A : TangentSpace 𝓘(ℝ, E₁) x₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₂) x₂,
      (∀ u v, σ₂.eval₂ x₂ (A u) (A v) = σ₁.eval₂ x₁ u v) ∧
      ∀ g ∈ MulAction.stabilizer G x₁, ∀ v : TangentSpace 𝓘(ℝ, E₁) x₁,
        A (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (fun y : M₁ ↦ g • y) x₁ v) =
          mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (fun y : M₂ ↦ g • y) x₂ (A v) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hstab := stabilizer_eq_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁.le h₂ hσ₂ hdim₂.le hμ
    hconv
  have hiso := isotropy_eq_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁.le h₂ hσ₂ hdim₂.le hμ
    hconv
  have hcone := localCone_eq_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hμ hconv
  obtain ⟨n₁, χ₁, β₁, L₁, hn₁, hχ₁, hL₁, heq₁, heff₁, hcnt₁, hcone₁⟩ :=
    exists_weightChart_linearData h₁ hσ₁ hdim₁ x₁
  obtain ⟨n₂, χ₂, β₂, L₂, hn₂, hχ₂, hL₂, heq₂, heff₂, hcnt₂, hcone₂⟩ :=
    exists_weightChart_linearData h₂ hσ₂ hdim₂ x₂
  -- Both charts read the same isotropy algebra `S` and the same local cone.
  set S := (InfinitesimalAction.fundamental I G 𝓘(ℝ, E₁) M₁).isotropy x₁ with hS
  rw [← hiso] at hcnt₂ hcone₂
  rw [hcone₁, hcone₂] at hcone
  -- The two families of real weights agree on `S` after reindexing.
  obtain ⟨e, he⟩ := exists_equiv_forall_apply_eq_of_add_range_weightMomentMap_eq
    (hn₁.trans hn₂.symm) (fun ξ hξ ↦ eq_zero_of_forall_weight_eq_zero hχ₁ heff₁ hξ)
    (fun ξ hξ ↦ eq_zero_of_forall_weight_eq_zero hχ₂ heff₂ (hiso ▸ hξ))
    (fun s hs ↦ hcnt₁ s fun k hk ↦
      let ⟨_, hξ, hk'⟩ := hs k hk; exists_apply_ne_one_of_weight_ne_zero hχ₁ hξ hk')
    (fun s hs ↦ hcnt₂ s fun k hk ↦
      let ⟨_, hξ, hk'⟩ := hs k hk; exists_apply_ne_one_of_weight_ne_zero hχ₂ (hiso ▸ hξ) hk')
    hcone (fun ξ hξ ↦ (mulInvariantExp_eq_one_iff hχ₁ heff₁ hξ).symm.trans
      (mulInvariantExp_eq_one_iff hχ₂ heff₂ (hiso ▸ hξ)))
  -- Hence so do the characters, since the stabilizer is `exp S`.
  refine exists_continuousLinearEquiv_of_apply_eq hstab e L₁ L₂ hL₁ hL₂ heq₁ heq₂
    fun k g hg₁ hg₂ ↦ ?_
  have hg : g ∈ (mulInvariantExp '' (S : Set (GroupLieAlgebra I G))) := by
    rw [hS, ← h₁.toIsMomentMap.coe_stabilizer_eq_image_mulInvariantExp hσ₁ h₁.mpullback_smul
      hdim₁.le x₁]
    exact hg₁
  obtain ⟨ξ, hξ, rfl⟩ := hg
  rw [hχ₂ (e k) _ ξ (hiso ▸ hξ) rfl, hχ₁ k _ ξ hξ rfl, he k ξ hξ]

end Compare

end TauCeti.SmoothTwoForm.HamiltonianTorusData
