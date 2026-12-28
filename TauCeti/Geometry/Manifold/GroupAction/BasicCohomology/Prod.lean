/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology
import TauCeti.Geometry.Lie.FundamentalVectorField.Average
import TauCeti.Geometry.Manifold.DifferentialForm.Average
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Basic classes of degree two are detected on a product

Let a compact Lie group `G` act smoothly on manifolds `N` and `M`, and diagonally on `N × M`. If
`G` acts freely on `N`, then `(N × M) ⧸ G` is a manifold even when the action on `M` has nontrivial
stabilizers, and the basic cohomology of `N × M` is its de Rham cohomology. Passing from `M` to
`N × M` thus replaces the possibly singular orbit space `M ⧸ G` by a manifold, a finite-dimensional
approximation of the Borel construction. This file shows that nothing is lost in degree two as soon
as the first de Rham cohomology of `N` vanishes: pullback along the projection `N × M → M` is
injective on `H²_bas` (`TauCeti.basicCohomology.map_snd_two_injective`). Freeness of either action
is not needed for this, nor is any connectedness of `G`, `N` or `M`.

The proof averages. Let `α` be a closed basic two-form on `M` with `pr₂^* α = dβ` for a basic
one-form `β` on `N × M`. For a point `y` of `N`, the restriction `β_y` of `β` to `{y} × M` satisfies
`d β_y = α`, but need be neither invariant nor horizontal. Its average `γ` over `G` is invariant and
still satisfies `dγ = α`. Since `β` is invariant and vanishes on `ξ_{N × M} = (ξ_N, 0) + (0, ξ_M)`,

`γ_x(ξ_M) = - ∫ β_{(a⁻¹ • y, x)}(ξ_N, 0) da`.

The restriction of `β` to `N × {x}` is closed, because `pr₂^* α` restricts to zero there, so it is
the differential of a function `f` on `N`. The integrand is therefore the derivative of `f` along
the flow of `ξ_N`, whose average over the orbit of `y` is zero
(`TauCeti.integral_mvfderiv_fundamentalVectorField_inv_smul_eq_zero`). Hence `γ` is basic and the
class of `α` is zero.

## Main results

* `TauCeti.basicCohomology.map_snd_two_injective`: `H²_bas(M) → H²_bas(N × M)` is injective when
  `H¹(N) = 0`.

## References

* V. Guillemin and S. Sternberg, *Supersymmetry and Equivariant de Rham Theory*, Springer, 1999,
  Chapters 1 and 2 (the Borel construction and basic forms).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [MulAction G N]
  [ContMDiffSMul I J ∞ G N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

omit [CompleteSpace F] [CompleteSpace E'] in
/-- If the exterior derivative of a one-form `β` on `N × M` is pulled back from `M`, then `β`
restricts to a closed form on every slice `N × {x}`, which is exact when `H¹(N) = 0`. -/
private theorem exists_mvfderiv_eq_of_mextDerivₗ_eq_mpullback_snd
    [Subsingleton (deRhamCohomology J N 1)] {α : SmoothForm I' M ℝ 2}
    {β : SmoothForm (J.prod I') (N × M) ℝ 1}
    (hβ : mextDerivₗ (J.prod I') 1 β = SmoothForm.mpullback Prod.snd contMDiff_snd α) (x : M) :
    ∃ f : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ f ∧ ∀ (y : N) (w : TangentSpace J y),
      mvfderiv J f y w = β.val (y, x) ![(w, (0 : TangentSpace I' x))] := by
  have hj : ContMDiff J (J.prod I') ∞ fun y : N ↦ (y, x) := contMDiff_id.prodMk contMDiff_const
  have hclosed : SmoothForm.mpullback _ hj β ∈ closedForms J N 1 := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback, hβ,
      SmoothForm.mpullback_mpullback]
    refine Subtype.ext ?_
    rw [SmoothForm.coe_mpullback]
    exact mpullback_const two_ne_zero x α.val
  obtain ⟨f, hf, hfβ⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms J
    ((deRhamCohomology.mk_eq_zero_iff J 1 ⟨_, hclosed⟩).1 (Subsingleton.elim _ _))
  refine ⟨f, hf, fun y w ↦ ?_⟩
  have h := congrArg (fun θ : RoughForm J N ℝ 1 ↦ θ y ![w]) hfβ
  rw [mextDeriv_ofFunction_apply] at h
  exact h.trans ((SmoothForm.mpullback_apply_one _ hj β y w).trans
    (by rw [mfderiv_prod_left_apply]; rfl))

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompleteSpace F] [CompleteSpace E'] in
/-- For an invariant form `β` on `N × M`, the translate by `a` of the restriction of `β` to the
slice `{y} × M` is the restriction of `β` to the slice `{a⁻¹ • y} × M`. -/
private theorem mpullback_smul_mpullback_slice {k : ℕ} {β : SmoothForm (J.prod I') (N × M) ℝ k}
    (hβ : ∀ g : G, SmoothForm.mpullback (fun p : N × M ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) β = β) (a : G) (y : N) :
    SmoothForm.mpullback (fun x : M ↦ a • x) (ContMDiffSMul.contMDiff_const_smul (I := I) a)
        (SmoothForm.mpullback (fun x : M ↦ (y, x)) (contMDiff_const.prodMk contMDiff_id) β) =
      SmoothForm.mpullback (fun x : M ↦ (a⁻¹ • y, x)) (contMDiff_const.prodMk contMDiff_id) β := by
  conv_rhs => rw [← hβ a]
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _
    (funext fun x : M ↦ (Prod.ext (smul_inv_smul a y).symm rfl : (y, a • x) = a • (a⁻¹ • y, x))) β

variable [CompactSpace G]

/-- **Averaged slices of a basic primitive are horizontal.** If a basic one-form `β` on `N × M` has
`dβ = pr₂^* α` and `H¹(N) = 0`, then the average over `G` of the restriction of `β` to a slice
`{y} × M` vanishes on the fundamental vector fields of `M`. -/
private theorem measureAverage_mpullback_slice_apply_fundamentalVectorField_eq_zero
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    [ν.IsMulRightInvariant] [Subsingleton (deRhamCohomology J N 1)] {α : SmoothForm I' M ℝ 2}
    {β : SmoothForm (J.prod I') (N × M) ℝ 1} (hβ : β ∈ basicForms I G (J.prod I') (N × M) ℝ 1)
    (hdβ : mextDerivₗ (J.prod I') 1 β = SmoothForm.mpullback Prod.snd contMDiff_snd α)
    (y : N) (x : M) (ξ : GroupLieAlgebra I G) :
    (SmoothForm.measureAverage I ν (SmoothForm.mpullback (fun x : M ↦ (y, x))
      (contMDiff_const.prodMk contMDiff_id) β)).val x ![fundamentalVectorField I' ξ x] = 0 := by
  obtain ⟨f, hf, hfβ⟩ := exists_mvfderiv_eq_of_mextDerivₗ_eq_mpullback_snd hdβ x
  obtain ⟨hβinv, hβvert⟩ := mem_basicForms_succ.1 hβ
  rw [SmoothForm.measureAverage_apply, ← neg_eq_zero, ← integral_neg]
  refine (integral_congr_ae (.of_forall fun a ↦ ?_)).trans
    (integral_mvfderiv_fundamentalVectorField_inv_smul_eq_zero ν (hf.of_le (by simp)) ξ y)
  -- Invariance moves the translate by `a` to the slice through `a⁻¹ • y`.
  have hmove : (SmoothForm.mpullback (fun x : M ↦ (y, x)) (contMDiff_const.prodMk contMDiff_id)
      β).val (a • x) (fun i ↦ mfderiv I' I' (a • ·) x (![fundamentalVectorField I' ξ x] i)) =
        β.val (a⁻¹ • y, x)
          ![((0 : TangentSpace J (a⁻¹ • y)), fundamentalVectorField I' ξ x)] := by
    have h := congrArg (fun θ : SmoothForm I' M ℝ 1 ↦ θ.val x ![fundamentalVectorField I' ξ x])
      (mpullback_smul_mpullback_slice (I := I) hβinv a y)
    refine Eq.trans ?_ (h.trans ((SmoothForm.mpullback_apply_one _ _ β x _).trans ?_))
    · rw [SmoothForm.coe_mpullback (fun x : M ↦ a • x), mpullback_apply]
    · rw [mfderiv_prod_right]
      rfl
  -- There `β` vanishes on `ξ_{N × M} = (ξ_N, 0) + (0, ξ_M)`.
  have hvert := hβvert (a⁻¹ • y, x) ξ ![]
  rw [fundamentalVectorField_prod] at hvert
  have hsum : (((fundamentalVectorField J ξ (a⁻¹ • y), 0) : F × E') +
      (0, fundamentalVectorField I' ξ x) : F × E') =
        Manifold.prodVectorField (fundamentalVectorField J ξ) (fundamentalVectorField I' ξ)
          (a⁻¹ • y, x) :=
    Prod.ext ((add_zero (M := F) _).trans (Manifold.prodVectorField_fst
        (fundamentalVectorField J ξ) (fundamentalVectorField I' ξ) (a⁻¹ • y, x)).symm)
      ((zero_add (M := E') _).trans (Manifold.prodVectorField_snd
        (fundamentalVectorField J ξ) (fundamentalVectorField I' ξ) (a⁻¹ • y, x)).symm)
  have hsplit := (β.val (a⁻¹ • y, x)).vecCons_add ![]
    (fundamentalVectorField J ξ (a⁻¹ • y), (0 : TangentSpace I' x))
    ((0 : TangentSpace J (a⁻¹ • y)), fundamentalVectorField I' ξ x)
  rw [hmove, hfβ, neg_eq_iff_add_eq_zero, add_comm]
  exact hsplit.symm.trans ((congrArg (fun v ↦ β.val (a⁻¹ • y, x) ![v]) hsum).trans hvert)

/-- **Pullback to `N × M` detects basic classes of degree two.** Let a compact Lie group `G` act
smoothly on `N` and `M`, with `N` nonempty and `H¹(N) = 0`. Then pullback along the projection
`N × M → M` is injective on basic cohomology of degree two. -/
theorem basicCohomology.map_snd_two_injective [I'.Boundaryless] [Nonempty N]
    [Subsingleton (deRhamCohomology J N 1)] :
    Injective (basicCohomology.map (I := I) (G := G) contMDiff_id (Prod.snd : N × M → M)
      (contMDiff_snd (I := J) (J := I')) (fun _ _ ↦ rfl) 2) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨α, hα, hdα, rfl⟩ := exists_mk_eq c
  rw [map_mk, mk_eq_zero_iff, DeRhamSubcomplex.exactForms_succ, Submodule.mem_map,
    basicSubcomplex_forms] at hc
  obtain ⟨β, hβ, hdβ⟩ := hc
  obtain ⟨y⟩ := ‹Nonempty N›
  have hi : ContMDiff I' (J.prod I') ∞ fun x : M ↦ (y, x) := contMDiff_const.prodMk contMDiff_id
  -- The average `γ` of the restriction of `β` to `{y} × M` is a basic primitive of `α`.
  set γ := SmoothForm.measureAverage I (haarProb G) (SmoothForm.mpullback _ hi β)
  have hdγ : mextDerivₗ I' 1 γ = α := by
    rw [SmoothForm.mextDerivₗ_measureAverage, SmoothForm.mextDerivₗ_mpullback, hdβ,
      SmoothForm.mpullback_mpullback]
    refine (congrArg _ ?_).trans ((SmoothForm.measureAverage_eq_self_iff I (haarProb G) α).2
      fun a ↦ ?_)
    · exact (SmoothForm.mpullback_congr _ contMDiff_id rfl α).trans
        (LinearMap.congr_fun SmoothForm.mpullback_id α)
    · simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val ((mem_basicForms.1 hα).1 a)
  rw [mk_eq_zero_iff, DeRhamSubcomplex.exactForms_succ, Submodule.mem_map, basicSubcomplex_forms]
  refine ⟨γ, mem_basicForms_succ.2 ⟨fun g ↦ ?_, fun x ξ v ↦ ?_⟩, hdγ⟩
  · exact Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans
      (SmoothForm.mpullback_smul_measureAverage I (haarProb G) _ g))
  · rw [Subsingleton.elim v ![]]
    exact measureAverage_mpullback_slice_apply_fundamentalVectorField_eq_zero _ hβ hdβ y x ξ

end TauCeti
