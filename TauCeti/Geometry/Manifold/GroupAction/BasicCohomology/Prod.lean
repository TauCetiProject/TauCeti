/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology
import TauCeti.Geometry.Lie.FundamentalVectorField.Average
import TauCeti.Geometry.Manifold.DifferentialForm.Average
import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology.Horizontal
import TauCeti.Geometry.Manifold.GroupAction.ExtDeriv
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Prod
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Basic classes of degree two on a product

Let a compact Lie group `G` act smoothly on manifolds `N` and `M`, and diagonally on `N × M`. If
`G` acts freely on `N`, then `(N × M) ⧸ G` is a manifold even when the action on `M` has nontrivial
stabilizers, and the basic cohomology of `N × M` is its de Rham cohomology. Passing from `M` to
`N × M` thus replaces the possibly singular orbit space `M ⧸ G` by a manifold, a finite-dimensional
approximation of the Borel construction. This file shows that nothing is lost in degree two as soon
as `N` is nonempty and its first de Rham cohomology vanishes: pullback along the projection
`N × M → M` is injective on `H²_bas` (`TauCeti.basicCohomology.map_snd_two_injective`). Freeness
of either action is not needed for this, nor is any connectedness of `G`, `N` or `M`.

If moreover the action on `M` is locally free, meaning that its isotropy algebras are trivial, and
`N` is connected with `H²(N) = 0`, then this pullback is an isomorphism
(`TauCeti.basicCohomology.map_snd_two_bijective`). Both added hypotheses matter. For the circle
acting trivially on a point `M` and freely on `N = S⁵`, basic classes of `N × M` are those of `ℂP²`,
while a point has none in degree two. If `G` is finite and `N = G × S` with `S` connected and
`H¹(S) = H²(S) = 0`, then `N` is disconnected unless `G` is trivial, and the basic classes of
`N × M` are all of `H²(M)`, whereas those of `M` are only the `G`-invariant classes.

## Injectivity

The proof averages. Let `α` be a closed basic two-form on `M` with `pr₂^* α = dβ` for a basic
one-form `β` on `N × M`. For a point `y` of `N`, the restriction `β_y` of `β` to `{y} × M` satisfies
`d β_y = α`, but need be neither invariant nor horizontal. Its average `γ` over `G` is invariant and
still satisfies `dγ = α`. Since `β` is invariant and vanishes on `ξ_{N × M} = (ξ_N, 0) + (0, ξ_M)`,

`γ_x(ξ_M) = - ∫ β_{(a⁻¹ • y, x)}(ξ_N, 0) da`.

The restriction of `β` to `N × {x}` is closed, because `pr₂^* α` restricts to zero there, so it is
the differential of a function `f` on `N`. The integrand is therefore the derivative of `f` along
the flow of `ξ_N`, whose average over the orbit of `y` is zero
(`MeasureTheory.Measure.integral_mvfderiv_fundamentalVectorField_inv_smul_eq_zero`). Hence `γ` is
basic and the class of `α` is zero.

## Surjectivity

Let `β` be a closed basic two-form on `N × M`. Since `N` is connected and acyclic in degrees one and
two, `β = pr₂^* α' + dη` for a closed form `α'` on `M`, and averaging makes `α'` and `η` invariant.
Neither needs to be horizontal. Cartan's formula for the invariant form `η` gives
`d(η(ξ_{N × M})) = -ι_ξ dη = pr₂^* (ι_ξ α')`, because `β` is horizontal. So the functions
`η(ξ_{N × M})` have no derivative along `N`, and they are pulled back from functions `μ_ξ` on `M`.
Take a connection form `A` of the locally free action on `M`, with `A(ξ_M) = -ξ`. The horizontal
part `γ` of `η` for the connection form `pr₂^* A` is basic, and it differs from `η` by the pullback
of the one-form `θ(v) = μ_{A(v)}` of `M`. Hence `α = α' - dθ` satisfies `pr₂^* α = β - dγ`. The
right-hand side is basic, therefore so is `α`, and its class is mapped to that of `β`.

## Main results

* `TauCeti.basicCohomology.map_snd_two_injective`: `H²_bas(M) → H²_bas(N × M)` is injective when
  `N` is nonempty and `H¹(N) = 0`.
* `TauCeti.mpullback_snd_mem_basicForms_iff`: a form on `M` is basic exactly when its pullback to
  `N × M` is.
* `TauCeti.basicCohomology.map_snd_two_bijective`: `H²_bas(M) → H²_bas(N × M)` is bijective when `G`
  acts locally freely on `M` and `N` is connected with `H¹(N) = H²(N) = 0`.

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
attribute [local instance] ContMDiffMul.boundarylessManifold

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
    (congrArg (fun v ↦ β.val (y, x) ![v]) (mfderiv_prod_left_apply _ _ _)))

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
    (ν.integral_mvfderiv_fundamentalVectorField_inv_smul_eq_zero (hf.mdifferentiable (by simp)) ξ y)
  -- Invariance moves the translate by `a` to the slice through `a⁻¹ • y`.
  have : ContMDiffConstSMul J ∞ G N := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have hmove : (SmoothForm.mpullback (fun x : M ↦ (y, x)) (contMDiff_const.prodMk contMDiff_id)
      β).val (a • x) (fun i ↦ mfderiv I' I' (a • ·) x (![fundamentalVectorField I' ξ x] i)) =
        β.val (a⁻¹ • y, x)
          ![((0 : TangentSpace J (a⁻¹ • y)), fundamentalVectorField I' ξ x)] := by
    have h := congrArg (fun θ : SmoothForm I' M ℝ 1 ↦ θ.val x ![fundamentalVectorField I' ξ x])
      (SmoothForm.mpullback_smul_mpullback_prodMk (hβinv a) y)
    refine Eq.trans ?_ (h.trans ((SmoothForm.mpullback_apply_one _ _ β x _).trans ?_))
    · rw [SmoothForm.coe_mpullback (fun x : M ↦ a • x), mpullback_apply]
    · exact congrArg (fun v ↦ β.val (a⁻¹ • y, x) ![v]) (mfderiv_prod_right_apply _ _ _)
  -- There `β` vanishes on `ξ_{N × M} = (ξ_N, 0) + (0, ξ_M)`, a sum in the tangent space of `N × M`.
  have hsum : Manifold.prodVectorField (fundamentalVectorField J ξ : ∀ z : N, TangentSpace J z)
      (fundamentalVectorField I' ξ : ∀ z : M, TangentSpace I' z) (a⁻¹ • y, x) =
        (Manifold.tangentSpaceProdEquiv (a⁻¹ • y, x)).symm
            (fundamentalVectorField J ξ (a⁻¹ • y), 0) +
          (Manifold.tangentSpaceProdEquiv (a⁻¹ • y, x)).symm
            (0, fundamentalVectorField I' ξ x) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.eq_symm_apply,
      Manifold.tangentSpaceProdEquiv_prodVectorField]
  have hvert := hβvert (a⁻¹ • y, x) ξ ![]
  rw [fundamentalVectorField_prod, hsum, ContinuousAlternatingMap.vecCons_add,
    Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply] at hvert
  rw [hmove, hfβ, neg_eq_iff_add_eq_zero, add_comm]
  exact hvert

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
      SmoothForm.mpullback_prodMk_mpullback_snd]
    exact (SmoothForm.measureAverage_eq_self_iff I (haarProb G) α).2 fun a ↦ by
      simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val ((mem_basicForms.1 hα).1 a)
  rw [mk_eq_zero_iff, DeRhamSubcomplex.exactForms_succ, Submodule.mem_map, basicSubcomplex_forms]
  refine ⟨γ, mem_basicForms_succ.2 ⟨fun g ↦ ?_, fun x ξ v ↦ ?_⟩, hdγ⟩
  · exact Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans
      (SmoothForm.mpullback_smul_measureAverage I (haarProb G) _ g))
  · rw [Subsingleton.elim v ![]]
    exact measureAverage_mpullback_slice_apply_fundamentalVectorField_eq_zero _ hβ hdβ y x ξ

/-! ### Surjectivity in degree two -/

omit [FiniteDimensional ℝ E] [CompactSpace G] [CompleteSpace F] in
/-- **Basic forms on `M` are detected on `N × M`.** If `N` is nonempty, a form on `M` is basic
exactly when its pullback to `N × M` is basic for the diagonal action. -/
theorem mpullback_snd_mem_basicForms_iff [CompleteSpace E] [CompleteSpace F] [Nonempty N] {k : ℕ}
    {α : SmoothForm I' M ℝ k} :
    SmoothForm.mpullback (Prod.snd : N × M → M) contMDiff_snd α ∈
        basicForms I G (J.prod I') (N × M) ℝ k ↔ α ∈ basicForms I G I' M ℝ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ mpullback_mem_basicForms contMDiff_id contMDiff_snd (fun _ _ ↦ rfl) h⟩
  obtain ⟨y⟩ := ‹Nonempty N›
  -- Pull the characterization on `G × (N × M)` back along `(g, x) ↦ (g, (y, x))`.
  have hs : ContMDiff (I.prod I') (I.prod (J.prod I')) ∞ fun q : G × M ↦ (q.1, (y, q.2)) :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
  rw [mem_basicForms_iff_mpullback_snd_eq] at h ⊢
  have h' := congrArg (SmoothForm.mpullback _ hs) h
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at h'
  exact h'

section Surjective

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E'] [J.Boundaryless] [I'.Boundaryless]
  [T2Space N] [T2Space M]

omit [CompactSpace G] in
/-- Let `η` be an invariant one-form on `N × M` such that `dη` is the difference of a basic form
and a form pulled back from `M`. If `N` is connected, the functions `η(ξ_{N × M})` do not depend on
the point of `N`. -/
private theorem fundamentalContraction_eq_of_mextDerivₗ_eq_sub [PreconnectedSpace N]
    {β : SmoothForm (J.prod I') (N × M) ℝ 2} (hβ : β ∈ basicForms I G (J.prod I') (N × M) ℝ 2)
    {η : SmoothForm (J.prod I') (N × M) ℝ 1}
    (hη : ∀ g : G, SmoothForm.mpullback (fun p : N × M ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) η = η) {α : SmoothForm I' M ℝ 2}
    (hdη : mextDerivₗ (J.prod I') 1 η = β - SmoothForm.mpullback Prod.snd contMDiff_snd α)
    (y y' : N) (x : M) :
    SmoothForm.fundamentalContraction I G η (y, x) =
      SmoothForm.fundamentalContraction I G η (y', x) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine ContinuousLinearMap.ext fun (ξ : GroupLieAlgebra I G) ↦ ?_
  set f : N × M → ℝ := fun p ↦ η.val p ![fundamentalVectorField (J.prod I') ξ p]
  have hf : ContMDiff (J.prod I') 𝓘(ℝ, ℝ) ∞ f := η.contMDiff_apply_vectorField
    (contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ)
  have hj : ContMDiff J (J.prod I') ∞ fun z : N ↦ (z, x) := contMDiff_id.prodMk contMDiff_const
  rw [SmoothForm.fundamentalContraction_apply, SmoothForm.fundamentalContraction_apply]
  refine MDifferentiable.apply_eq_of_mfderiv_eq_zero (I := J) (J := 𝓘(ℝ, ℝ))
    (f := fun z : N ↦ f (z, x)) ((hf.comp hj).mdifferentiable (by simp)) (fun z ↦ ?_) y y'
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h₁ := mvfderiv_comp_apply z (hf.mdifferentiable (by simp) (z, x))
    (hj.mdifferentiable (by simp) z) w
  have h₂ := mextDerivₗ_apply_fundamentalVectorField_eq_neg_mvfderiv hη ξ (z, x)
    (mfderiv J (J.prod I') (fun z : N ↦ (z, x)) z w)
  -- `dη(ξ_{N × M}, (w, 0)) = 0`: `β` is horizontal, and `(w, 0)` projects to zero on `M`.
  have h₃ : (mextDerivₗ (J.prod I') 1 η).val (z, x)
      ![fundamentalVectorField (J.prod I') ξ (z, x),
        mfderiv J (J.prod I') (fun z : N ↦ (z, x)) z w] = 0 := by
    have hsnd : mfderiv (J.prod I') I' (Prod.snd : N × M → M) (z, x)
        (mfderiv J (J.prod I') (fun z : N ↦ (z, x)) z w) = 0 := by
      rw [← mfderiv_comp_apply z (contMDiff_snd.mdifferentiable (n := ∞) (by simp) (z, x))
        (hj.mdifferentiable (by simp) z)]
      exact DFunLike.congr_fun (mfderiv_const (I := J) (I' := I') (c := x) (x := z)) w
    have hα : (SmoothForm.mpullback Prod.snd contMDiff_snd α).val (z, x)
        ![fundamentalVectorField (J.prod I') ξ (z, x),
          mfderiv J (J.prod I') (fun z : N ↦ (z, x)) z w] = 0 := by
      rw [SmoothForm.coe_mpullback, mpullback_apply]
      exact (α.val x).map_coord_zero 1 hsnd
    rw [hdη]
    exact (congrArg₂ (· - ·) ((mem_basicForms_succ.1 hβ).2 (z, x) ξ _) hα).trans (sub_zero _)
  exact h₁.trans (neg_eq_zero.1 (h₂.symm.trans h₃))

omit [CompactSpace G] in
/-- **Correcting a form on `M` to a basic one.** Let `A` be a connection form of the action on `M`.
If a basic two-form `β` on `N × M` differs from `pr₂^* α'` by the differential of an invariant
one-form and `N` is connected, then it differs from `pr₂^* α` by the differential of a basic
one-form, for some `α` which differs from `α'` by an exact form. -/
private theorem exists_mpullback_snd_eq_sub_mextDerivₗ [ConnectedSpace N]
    {A : SmoothForm I' M E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ)
    {β : SmoothForm (J.prod I') (N × M) ℝ 2} (hβ : β ∈ basicForms I G (J.prod I') (N × M) ℝ 2)
    {η : SmoothForm (J.prod I') (N × M) ℝ 1}
    (hη : ∀ g : G, SmoothForm.mpullback (fun p : N × M ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) η = η) {α' : SmoothForm I' M ℝ 2}
    (hdη : mextDerivₗ (J.prod I') 1 η = β - SmoothForm.mpullback Prod.snd contMDiff_snd α') :
    ∃ θ : SmoothForm I' M ℝ 1, ∃ γ ∈ basicForms I G (J.prod I') (N × M) ℝ 1,
      SmoothForm.mpullback Prod.snd contMDiff_snd (α' - mextDerivₗ I' 1 θ) =
        β - mextDerivₗ (J.prod I') 1 γ := by
  have : ContMDiffConstSMul (J.prod I') ∞ G (N × M) :=
    ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  obtain ⟨y₀⟩ := (inferInstance : Nonempty N)
  -- The functions `η(ξ_{N × M})` descend to `M`; contract the connection form with them.
  let L : C^∞⟮I', M; 𝓘(ℝ, E →L[ℝ] ℝ), E →L[ℝ] ℝ⟯ :=
    ⟨fun x ↦ SmoothForm.fundamentalContraction I G η (y₀, x),
      (SmoothForm.fundamentalContraction I G η).contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)⟩
  have hsnd : ContMDiff (J.prod I') I' ∞ (Prod.snd : N × M → M) := contMDiff_snd
  have hpull : SmoothForm.mapCoeffFamily (SmoothForm.fundamentalContraction I G η)
      (SmoothForm.mpullback Prod.snd hsnd A) =
        SmoothForm.mpullback Prod.snd hsnd (SmoothForm.mapCoeffFamily L A) := by
    refine Eq.trans ?_ (SmoothForm.mpullback_mapCoeffFamily L A ⟨Prod.snd, hsnd⟩).symm
    congr 1
    exact congrArg SmoothForm.mapCoeffFamily (ContMDiffMap.ext fun p ↦
      fundamentalContraction_eq_of_mextDerivₗ_eq_sub hβ hη hdη p.1 y₀ p.2)
  refine ⟨SmoothForm.mapCoeffFamily L A, _,
    add_mapCoeffFamily_fundamentalContraction_mem_basicForms
      (A := SmoothForm.mpullback Prod.snd hsnd A)
      (fun g ↦ SmoothForm.mpullback_smul_mpullback_eq_mapCoeff_of_map_smul hsnd (fun _ ↦ rfl)
        (hAinv g))
      (fun p ξ ↦ (SmoothForm.mpullback_apply_fundamentalVectorField_of_map_smul hsnd
        (fun _ _ ↦ rfl) A p ξ).trans (hA p.2 ξ)) hη, ?_⟩
  rw [hpull, map_sub, map_add, hdη, SmoothForm.mextDerivₗ_mpullback]
  abel

end Surjective

/-! ### The comparison is an isomorphism in degree two -/

section Bijective

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [ConnectedSpace N] [MulAction G N] [ContMDiffSMul I J ∞ G N]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  [Subsingleton (deRhamCohomology J N 1)] [Subsingleton (deRhamCohomology J N 2)]

omit [J.Boundaryless] [I'.Boundaryless] in
/-- A closed two-form on `N × M` is cohomologous to the pullback of a closed form on `M`, when `N`
is connected with `H¹(N) = H²(N) = 0`. -/
private theorem exists_mextDerivₗ_eq_sub_mpullback_snd {β : SmoothForm (J.prod I') (N × M) ℝ 2}
    (hdβ : mextDerivₗ (J.prod I') 2 β = 0) :
    ∃ α : SmoothForm I' M ℝ 2, mextDerivₗ I' 2 α = 0 ∧ ∃ η : SmoothForm (J.prod I') (N × M) ℝ 1,
      mextDerivₗ (J.prod I') 1 η = β - SmoothForm.mpullback Prod.snd contMDiff_snd α := by
  obtain ⟨c, hc⟩ := deRhamCohomology.map_snd_surjective (J := J) (N := N) (I' := I') (M := M)
    (n := 2) (fun i h₀ h₂ ↦ by interval_cases i <;> infer_instance)
    (deRhamCohomology.mk (J.prod I') 2
      ⟨β, (mem_closedForms_iff_mextDerivₗ_eq_zero (J.prod I') _).2 hdβ⟩)
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I' 2 c
  rw [deRhamCohomology.map_mk, eq_comm, deRhamCohomology.mk_eq_mk_iff, exactForms_succ] at hc
  obtain ⟨η, hη⟩ := hc
  exact ⟨α.val, (mem_closedForms_iff_mextDerivₗ_eq_zero I' _).1 α.property, η,
    hη.trans (by rw [closedForms.coe_mpullback])⟩

/-- **Basic classes of degree two on `N × M` come from `M`.** Let a compact Lie group `G` act
smoothly on `N` and `M`, with trivial isotropy algebras on `M`, and let `N` be connected with
`H¹(N) = H²(N) = 0`. Then every basic class of degree two on `N × M` is pulled back from `M`. -/
theorem basicCohomology.map_snd_two_surjective
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    Surjective (basicCohomology.map (I := I) (G := G) contMDiff_id (Prod.snd : N × M → M)
      (contMDiff_snd (I := J) (J := I')) (fun _ _ ↦ rfl) 2) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro c
  obtain ⟨β, hβ, hdβ, rfl⟩ := exists_mk_eq c
  obtain ⟨α₀, hdα₀, η₀, hη₀⟩ := exists_mextDerivₗ_eq_sub_mpullback_snd hdβ
  -- Averaging makes the primitive `η₀` and the form `α₀` invariant, and keeps `β`.
  have hη : mextDerivₗ (J.prod I') 1 (SmoothForm.measureAverage I (haarProb G) η₀) =
      β - SmoothForm.mpullback Prod.snd contMDiff_snd
        (SmoothForm.measureAverage I (haarProb G) α₀) := by
    rw [SmoothForm.mextDerivₗ_measureAverage, hη₀, map_sub,
      SmoothForm.measureAverage_mpullback_of_map_smul I (haarProb G) contMDiff_snd
        (fun _ _ ↦ rfl),
      (SmoothForm.measureAverage_eq_self_iff I (haarProb G) β).2 fun a ↦ by
        simpa only [SmoothForm.coe_mpullback] using
          congrArg Subtype.val ((mem_basicForms.1 hβ).1 a)]
  obtain ⟨A, hAinv, hA⟩ :=
    exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg h
  obtain ⟨θ, γ, hγ, hθγ⟩ := exists_mpullback_snd_eq_sub_mextDerivₗ hAinv hA hβ (fun g ↦
    Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans
      (SmoothForm.mpullback_smul_measureAverage I (haarProb G) η₀ g))) hη
  have hα : SmoothForm.measureAverage I (haarProb G) α₀ - mextDerivₗ I' 1 θ ∈
      basicForms I G I' M ℝ 2 :=
    (mpullback_snd_mem_basicForms_iff (J := J) (N := N)).1
      (hθγ ▸ sub_mem hβ (mextDerivₗ_mem_basicForms hγ))
  refine ⟨mk I G _ hα ?_, ?_⟩
  · rw [map_sub, SmoothForm.mextDerivₗ_measureAverage, hdα₀, map_zero, zero_sub, neg_eq_zero]
    exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I') (M := M) (F := ℝ) 1) θ
  · rw [map_mk, mk_eq_mk_iff]
    exact ⟨-γ, neg_mem hγ, by rw [hθγ, map_neg, sub_eq_add_neg]⟩

/-- **Basic cohomology of degree two of a finite Borel model.** Let a compact Lie group `G` act
smoothly on `N` and `M`, with trivial isotropy algebras on `M`, and let `N` be connected with
`H¹(N) = H²(N) = 0`. Then pullback along the projection `N × M → M` is an isomorphism on basic
cohomology of degree two. -/
theorem basicCohomology.map_snd_two_bijective
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    Bijective (basicCohomology.map (I := I) (G := G) contMDiff_id (Prod.snd : N × M → M)
      (contMDiff_snd (I := J) (J := I')) (fun _ _ ↦ rfl) 2) :=
  ⟨map_snd_two_injective, map_snd_two_surjective h⟩

end Bijective

end TauCeti
