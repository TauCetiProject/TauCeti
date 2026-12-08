/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Isotropy
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Index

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
(`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_momentNormSq_criticalPoints`). The values
`λ = μ(x) ∈ 𝔤*` of `μ` at critical points `x` index the critical sets
`C_λ = μ⁻¹(λ) ∩ Crit(f)` and the strata of the norm-square stratification.

## Isotropy algebras near a point

The first ingredient is the upper semicontinuity of isotropy algebras: every point `x` has a
neighbourhood whose points `y` have isotropy algebras `𝔤_y` contained in `𝔤_x`
(`TauCeti.SmoothTwoForm.IsMomentMap.eventually_isotropy_le`). It is read in the weight chart of
the stabilizer `G_x` at `x` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`),
with coordinates `z ∈ ℂⁿ` and weights `βₖ`, in which `μ = μ(x) + μ_β(z)` on `𝔤_x`.

## Finiteness

Now let `y` near `x` be critical for `f`. Since `σ` is nondegenerate, `K μ(y) ∈ 𝔤` lies in `𝔤_y`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_criticalPoints_momentNormSq_iff`), and so in `𝔤_x`. For
`η ∈ 𝔤_y ⊆ 𝔤_x` the component `μ^η = μ^η(x) + μ_β^η` is critical at `y`, which in the weight
model says `βₖ(η) = 0` for every coordinate `k` with `zₖ ≠ 0` (`TauCeti.weightGenerator`). Writing
`S` for the set of these coordinates and `L_S ⊆ 𝔤_x` for the common kernel of the `βₖ`, `k ∈ S`,
this gives `K μ(y) ∈ L_S`, and `μ_β^η(z) = 0` for `η ∈ L_S`, so `μ(y) = μ(x)` on `L_S`. A covector
`ν` with `K ν ∈ L_S` is determined by its restriction to `L_S`: if `ν` and `ν'` are two such, with
equal restrictions, then `d = ν - ν'` has `⟨d, K d⟩ = 0`. So `μ(y)` is determined by the set `S`
of coordinates, which takes finitely many values. This gives finiteness of `μ(Crit f)` near each
point, and compactness of `M` concludes.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_mem_nhds_finite_image_criticalPoints_momentNormSq`: near every point, `μ` takes
  finitely many values on the critical set of `‖μ‖²`.
* `finite_image_criticalPoints_momentNormSq`: on a compact manifold, `μ` takes finitely many
  values on the critical set of `‖μ‖²`.
* `finite_image_criticalPoints_norm_apply_sq`: the same for `‖T ∘ μ‖²`, where `T : 𝔤* → V` is
  an injective linear map into a real inner product space.
* `finite_image_momentNormSq_criticalPoints`: on a compact manifold, `‖μ‖²` has finitely many
  critical values.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3 and 4 (the critical sets, written `C_β`
  there and `C_λ` here, indexed by finitely many values).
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

/-! ### The critical values of the norm square -/

variable [CompactSpace G] [T2Space G] [T2Space M]
  {K : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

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
      -- The component `μ^(K μ(y))` is critical at `y`, so its weight generator vanishes there.
      have hgen := (mem_criticalPoints_iff_weightGenerator_eq_zero (f := fun y' ↦ μ y' (K (μ y)))
        (fun y' hy' ↦ hμ y' hy' ⟨_, hF⟩) hys).1
          (h.mem_criticalPoints_of_eq_zero ((InfinitesimalAction.mem_isotropy_iff _ _).1 hKy))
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

/-- **Kirwan's index set is finite.** Let a compact commutative Lie group act smoothly on a
compact symplectic manifold without boundary, preserving the symplectic form, with moment map
`μ`, and let `T : 𝔤* → V` be an injective linear map into a real inner product space. Then `μ`
takes only finitely many values on the critical set of `‖T ∘ μ‖²`. -/
theorem finite_image_criticalPoints_norm_apply_sq [CompactSpace M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V) (hT : Function.Injective T) :
    (μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)).Finite := by
  -- The map `K : 𝔤* → 𝔤` with `ν' (K ν) = ⟪T ν', T ν⟫` is symmetric and positive definite, and
  -- `⟨μ, K μ⟩ = ‖T ∘ μ‖²`.
  set K : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G :=
    (Module.evalEquiv ℝ _).symm.toLinearMap ∘ₗ ((innerₗ V).compl₁₂ T T).flip
  have hK (ν ν' : Module.Dual ℝ (GroupLieAlgebra I G)) : ν' (K ν) = inner ℝ (T ν') (T ν) := by
    simp [K]
  have hf : momentNormSq μ K = fun y ↦ ‖T (μ y)‖ ^ 2 := by
    ext y
    rw [momentNormSq_apply, hK, real_inner_self_eq_norm_sq]
  rw [← hf]
  refine h.finite_image_criticalPoints_momentNormSq hσ hG
    (fun ν ν' ↦ by rw [hK, hK, real_inner_comm]) fun ν hν ↦ ?_
  rw [hK, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 ((map_ne_zero_iff T hT).2 hν)) 2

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
