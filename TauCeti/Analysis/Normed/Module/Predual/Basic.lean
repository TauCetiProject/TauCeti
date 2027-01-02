/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Completeness
import TauCeti.Analysis.Normed.Module.Dual.ClusterPt
import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Preduals of normed spaces

A predual of a normed space `V` is recorded as a subspace `P` of the dual of `V`: the functionals
on `V` that come from the predual. `Submodule.IsPredual P` says that `P` is closed and that `V` is
the dual of `P` by evaluation. In this form uniqueness of the predual is an equality of subspaces.

An isometric isomorphism of the dual of `X` with `V` makes the elements of `X` functionals on `V`
(`LinearIsometryEquiv.functionalOfDual`), and the closure of these functionals is a predual of `V`
(`LinearIsometryEquiv.isPredual_topologicalClosure_range_functionalOfDual`). So, over a complete
field, `V` has a predual exactly when it is isometric to the dual of a Banach space
(`Submodule.exists_isPredual_iff`). Over `ℝ` or `ℂ`, and for a Banach space `X`, the closure is not
needed (`LinearIsometryEquiv.isPredual_range_functionalOfDual`).

Over a proper field, closed balls in a space with a predual are weak-* compact. This is stated for
the topology of pointwise convergence on the predual
(`Submodule.IsPredual.isCompact_image_closedBall`), for families of balls
(`Submodule.IsPredual.nonempty_iInter_closedBall`) and for bounded nets
(`Submodule.IsPredual.exists_mapClusterPt`,
`Submodule.IsPredual.tendsto_nhds_of_unique_mapClusterPt`). In particular bounded families converge
weak-* along ultrafilters (`Submodule.IsPredual.exists_norm_le_and_forall_tendsto`).

A subspace `W` of `V` that is the image of a weak-* continuous projection inherits a predual, when
the projection is `i ∘ r` for an isometry `i : W → V` and a left inverse `r`
(`Submodule.IsPredual.comap_of_leftInverse`). Linear and conjugate-linear isometric equivalences
carry preduals to preduals (`Submodule.IsPredual.comap`, `Submodule.IsPredual.comap_star`).

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
-/

public section

noncomputable section

open Metric NormedSpace Submodule Topology

universe u v

namespace Submodule

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {V : Type v} [NormedAddCommGroup V]
  [NormedSpace 𝕜 V]

/-- The Banach dual of a subspace of a normed space, for the norm of the ambient space. Spelled out
so that instances on a subspace of a dual space are found through its norm. -/
abbrev SubspaceDual {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (P : Submodule 𝕜 E) : Type _ := StrongDual 𝕜 P

/-- Evaluation of a subspace `P` of the dual of `V` at the vectors of `V`. -/
def evalOn (P : Submodule 𝕜 (StrongDual 𝕜 V)) : V →L[𝕜] P.SubspaceDual := P.subtypeL.flip

@[simp] theorem evalOn_apply (P : Submodule 𝕜 (StrongDual 𝕜 V)) (v : V) (φ : P) :
    evalOn P v φ = (φ : StrongDual 𝕜 V) v := (rfl)

theorem norm_evalOn_le (P : Submodule 𝕜 (StrongDual 𝕜 V)) (v : V) : ‖evalOn P v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => by
    simpa [mul_comm] using (φ : StrongDual 𝕜 V).le_opNorm v

/-- A subspace `P` of the dual of `V` is a *predual* of `V` when it is norm closed and evaluation
is an isometric isomorphism of `V` with the dual of `P`. -/
structure IsPredual (P : Submodule 𝕜 (StrongDual 𝕜 V)) : Prop where
  isClosed : IsClosed (P : Set (StrongDual 𝕜 V))
  norm_evalOn (v : V) : ‖evalOn P v‖ = ‖v‖
  evalOn_surjective : Function.Surjective (evalOn P)

namespace IsPredual

variable {P : Submodule 𝕜 (StrongDual 𝕜 V)}

/-- The identification of `V` with the dual of a predual. -/
def linearIsometryEquiv (hP : IsPredual P) : V ≃ₗᵢ[𝕜] P.SubspaceDual :=
  .ofSurjective ⟨(evalOn P).toLinearMap, hP.norm_evalOn⟩ hP.evalOn_surjective

@[simp] theorem linearIsometryEquiv_apply (hP : IsPredual P) (v : V) (φ : P) :
    hP.linearIsometryEquiv v φ = (φ : StrongDual 𝕜 V) v := (rfl)

/-- The vector that represents a functional `Φ` on a predual: every `φ ∈ P` takes the value `Φ φ`
at it. -/
@[simp] theorem linearIsometryEquiv_symm_apply (hP : IsPredual P) (Φ : P.SubspaceDual) (φ : P) :
    (φ : StrongDual 𝕜 V) (hP.linearIsometryEquiv.symm Φ) = Φ φ := by
  rw [← hP.linearIsometryEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The functionals of a predual separate points. -/
theorem eq_of_forall_mem_apply_eq (hP : IsPredual P) {v w : V} (h : ∀ φ ∈ P, φ v = φ w) : v = w :=
  hP.linearIsometryEquiv.injective <| ContinuousLinearMap.ext fun φ => by
    simpa only [linearIsometryEquiv_apply] using h φ φ.property

/-- Closed balls are weak-* closed: a pointwise limit on a predual of a net in the closed ball with
centre `c` and radius `r` lies in that ball. -/
theorem norm_sub_le_of_tendsto (hP : IsPredual P) {α : Type*} {l : Filter α} [l.NeBot] {v : α → V}
    {r : ℝ} {c w : V} (hv : ∀ᶠ a in l, ‖v a - c‖ ≤ r)
    (h : ∀ φ ∈ P, Filter.Tendsto (fun a => φ (v a)) l (𝓝 (φ w))) : ‖w - c‖ ≤ r := by
  let e := hP.linearIsometryEquiv
  have hb (u : V) : e u ∈ closedBall (e c) r ↔ ‖u - c‖ ≤ r := by
    rw [mem_closedBall, e.dist_map, dist_eq_norm]
  have ht : Filter.Tendsto (fun a => ⇑(e (v a))) l (𝓝 ⇑(e w)) :=
    tendsto_pi_nhds.2 fun φ => by simpa [e] using h φ φ.property
  exact (hb w).1 <| ContinuousLinearMap.is_weak_closed_closedBall _ r <|
    mem_closure_of_tendsto ht <| hv.mono fun a ha => Set.mem_image_of_mem _ ((hb _).2 ha)

variable [ProperSpace 𝕜]

/-- **The Banach–Alaoglu theorem** for a normed space with a predual `P`: closed balls are compact
for pointwise convergence on `P`. -/
theorem isCompact_image_closedBall (hP : IsPredual P) (v : V) (r : ℝ) :
    IsCompact ((fun w (φ : P) => (φ : StrongDual 𝕜 V) w) '' closedBall v r) := by
  have h := ContinuousLinearMap.isCompact_image_coe_closedBall (hP.linearIsometryEquiv v) r
  have he : (fun w (φ : P) => (φ : StrongDual 𝕜 V) w) = fun w => ⇑(hP.linearIsometryEquiv w) := by
    ext
    simp
  rwa [← hP.linearIsometryEquiv.image_closedBall, Set.image_image, ← he] at h

/-- Weak-* compactness of balls: in a normed space with a predual, a family of closed balls whose
finite subfamilies have a common point has a common point. -/
theorem nonempty_iInter_closedBall (hP : IsPredual P) {ι : Type*} (c : ι → V)
    (r : ι → ℝ) (h : ∀ s : Finset ι, (⋂ i ∈ s, closedBall (c i) (r i)).Nonempty) :
    (⋂ i, closedBall (c i) (r i)).Nonempty := by
  let e := hP.linearIsometryEquiv
  obtain ⟨φ, hφ⟩ := StrongDual.nonempty_iInter_closedBall (fun i => e (c i)) r fun s => by
    obtain ⟨v, hv⟩ := h s
    exact ⟨e v, by simpa using hv⟩
  refine ⟨e.symm φ, Set.mem_iInter.2 fun i => ?_⟩
  simpa [e.symm_apply_eq, ← e.dist_map] using Set.mem_iInter.1 hφ i

section Net

variable {α : Type*} {l : Filter α} {v : α → V} {r : ℝ}

/-- Weak-* compactness of balls: an eventually bounded net in a normed space with a predual has
a weak-* cluster point, which satisfies the same bound. The weak-* topology is the topology of
pointwise convergence on `P`, so clustering is stated in the product space `P → 𝕜`, for all
functionals of `P` along the same subnet. -/
theorem exists_mapClusterPt (hP : IsPredual P) [l.NeBot] (hv : ∀ᶠ a in l, ‖v a‖ ≤ r) :
    ∃ w, ‖w‖ ≤ r ∧ MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w) l
      fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a) := by
  obtain ⟨Φ, hΦ, h⟩ := (hv.mono fun a ha =>
    (hP.norm_evalOn (v a)).trans_le ha).exists_mapClusterPt_toWeakDual
  obtain ⟨w, rfl⟩ := hP.evalOn_surjective Φ
  refine ⟨w, (hP.norm_evalOn w).symm.trans_le hΦ, ?_⟩
  have := h.continuousAt_comp (f := fun (Φ : WeakDual 𝕜 P) φ => Φ φ)
    WeakDual.coeFn_continuous.continuousAt
  simpa only [Function.comp_def, StrongDual.toWeakDual_apply, evalOn_apply] using this

/-- Weak-* compactness of balls, for ultrafilters: a family of vectors that is bounded along an
ultrafilter converges along it on every functional of a predual, to a vector with the same bound.
The limit is unique by `eq_of_forall_mem_apply_eq`. -/
theorem exists_norm_le_and_forall_tendsto (hP : IsPredual P) (U : Ultrafilter α)
    (hv : ∀ᶠ a in U, ‖v a‖ ≤ r) :
    ∃ w, ‖w‖ ≤ r ∧ ∀ φ ∈ P, Filter.Tendsto (fun a => φ (v a)) U (𝓝 (φ w)) := by
  obtain ⟨Φ, hΦ, h⟩ := U.exists_tendsto_toWeakDual (fun a => evalOn P (v a))
    (hv.mono fun a ha => (hP.norm_evalOn (v a)).trans_le ha)
  obtain ⟨w, rfl⟩ := hP.evalOn_surjective Φ
  refine ⟨w, (hP.norm_evalOn w).symm.trans_le hΦ, fun φ hφ => ?_⟩
  simpa [Function.comp_def] using
    ((WeakDual.continuous_eval continuous_id (⟨φ, hφ⟩ : P)).tendsto _).comp h

/-- An eventually bounded net with only one possible weak-* cluster point `w` converges to `w`
weak-*, that is, on every functional of `P`. As in `exists_mapClusterPt`, clustering is joint in
the functionals. -/
theorem tendsto_nhds_of_unique_mapClusterPt (hP : IsPredual P) (hv : ∀ᶠ a in l, ‖v a‖ ≤ r) {w : V}
    (h : ∀ w', MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w') l
      (fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a)) → w' = w) {φ : StrongDual 𝕜 V} (hφ : φ ∈ P) :
    Filter.Tendsto (fun a => φ (v a)) l (𝓝 (φ w)) := by
  refine Filter.tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨w', -, hw'⟩ := hP.exists_norm_le_and_forall_tendsto U (hv.filter_mono hU)
  obtain rfl := h w' ((tendsto_pi_nhds.2 fun φ : P => hw' φ φ.property).mapClusterPt.mono hU)
  exact hw' φ hφ

end Net

end IsPredual

end Submodule

namespace LinearIsometryEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  (e : StrongDual 𝕜 X ≃ₗᵢ[𝕜] V)

/-- If `V` is identified with the dual of `X`, then every `x : X` gives a functional on `V`,
namely evaluation at `x`. -/
def functionalOfDual : X →L[𝕜] StrongDual 𝕜 V :=
  (e.symm.precomp 𝕜).toLinearIsometry.toContinuousLinearMap.comp (inclusionInDoubleDual 𝕜 X)

@[simp] theorem functionalOfDual_apply (x : X) (v : V) :
    e.functionalOfDual x v = e.symm v x := by
  simp [functionalOfDual]

theorem norm_functionalOfDual_le (x : X) : ‖e.functionalOfDual x‖ ≤ ‖x‖ :=
  ((e.symm.precomp 𝕜).norm_map _).trans_le (double_dual_bound 𝕜 X x)

/-- If `V` is isometrically isomorphic to the dual of a seminormed space `X`, in any universe, then
the closure of the functionals given by the elements of `X` is a predual of `V`. -/
theorem isPredual_topologicalClosure_range_functionalOfDual :
    IsPredual (LinearMap.range e.functionalOfDual.toLinearMap).topologicalClosure := by
  set P := (LinearMap.range e.functionalOfDual.toLinearMap).topologicalClosure
  let κ : X →L[𝕜] P := e.functionalOfDual.codRestrict P fun x =>
    le_topologicalClosure _ (LinearMap.mem_range_self _ x)
  have hκ (v : V) (x : X) : evalOn P v (κ x) = e.symm v x := by simp [κ]
  refine ⟨isClosed_topologicalClosure _, fun v => (norm_evalOn_le P v).antisymm ?_, fun Φ => ?_⟩
  · rw [← e.symm.norm_map v]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (evalOn P v)) fun x => ?_
    rw [← hκ]
    exact ((evalOn P v).le_opNorm (κ x)).trans
      (mul_le_mul_of_nonneg_left (e.norm_functionalOfDual_le x) (norm_nonneg (evalOn P v)))
  · refine ⟨e (Φ.comp κ), DFunLike.coe_injective ?_⟩
    refine e.functionalOfDual.denseRange_codRestrict_topologicalClosure.equalizer
      (map_continuous _) (map_continuous _) (funext fun x => ?_)
    exact (hκ _ x).trans (DFunLike.congr_fun (e.symm_apply_apply (Φ.comp κ)) x)

end LinearIsometryEquiv

namespace LinearIsometryEquiv

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (e : StrongDual 𝕜 X ≃ₗᵢ[𝕜] V)

/-- The functional on the dual `V` of `X` given by `x : X` has the norm of `x`. -/
@[simp]
theorem norm_functionalOfDual (x : X) : ‖e.functionalOfDual x‖ = ‖x‖ := by
  refine (e.norm_functionalOfDual_le x).antisymm ?_
  refine norm_le_dual_bound 𝕜 x (norm_nonneg _) fun f ↦ ?_
  simpa using (e.functionalOfDual x).le_opNorm (e f)

/-- If `V` is isometrically isomorphic to the dual of a Banach space `X`, then the functionals on
`V` given by the elements of `X` form a predual of `V`. -/
theorem isPredual_range_functionalOfDual [CompleteSpace X] :
    (LinearMap.range e.functionalOfDual.toLinearMap).IsPredual := by
  have h : Isometry e.functionalOfDual :=
    AddMonoidHomClass.isometry_of_norm _ e.norm_functionalOfDual
  have hc : IsClosed (LinearMap.range e.functionalOfDual.toLinearMap : Set (StrongDual 𝕜 V)) :=
    h.isUniformInducing.isComplete_range.isClosed
  rw [← hc.submodule_topologicalClosure_eq]
  exact e.isPredual_topologicalClosure_range_functionalOfDual

end LinearIsometryEquiv

namespace Submodule

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {V : Type v} [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The common part of `IsPredual.comap_of_leftInverse` and `IsPredual.comap_star`. The map
`i : W → V` preserves norms and has the left inverse `r`, and `c` is an isometric semilinear
equivalence of the scalars. The closed subspace `Q` of the dual of `W` contains `ρ φ = c ∘ φ ∘ i`
for `φ` in the predual `P`, and every `χ ∈ Q` satisfies `c ∘ φ = χ ∘ r` for some `φ ∈ P`. -/
private theorem isPredual_of_leftInverse {P : Submodule 𝕜 (StrongDual 𝕜 V)} (hP : IsPredual P)
    {σ σ' : 𝕜 →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (c : 𝕜 ≃ₛₗᵢ[σ] 𝕜)
    {i : W → V} {r : V → W} (hi : ∀ w, ‖i w‖ = ‖w‖) (hr : Function.LeftInverse r i)
    {Q : Submodule 𝕜 (StrongDual 𝕜 W)} (hQ : IsClosed (Q : Set (StrongDual 𝕜 W)))
    (ρ : StrongDual 𝕜 V →SL[σ] StrongDual 𝕜 W) (hρ : ∀ φ w, ρ φ w = c (φ (i w)))
    (hPQ : ∀ φ ∈ P, ρ φ ∈ Q) (hQP : ∀ χ ∈ Q, ∃ φ ∈ P, ∀ v, c (φ v) = χ (r v)) : IsPredual Q := by
  let ρ' : P →SL[σ] Q := (ρ.comp P.subtypeL).codRestrict Q fun φ => hPQ φ φ.property
  -- `ρ' φ` is `ρ φ` with a restricted codomain.
  have hρ' (φ : P) (w : W) : evalOn Q w (ρ' φ) = c (evalOn P (i w) φ) := hρ φ w
  have hn (φ : P) : ‖(ρ' φ : StrongDual 𝕜 W)‖ ≤ ‖(φ : StrongDual 𝕜 V)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => by
      rw [← evalOn_apply, hρ', c.norm_map, ← hi, evalOn_apply]
      exact (φ : StrongDual 𝕜 V).le_opNorm (i w)
  refine ⟨hQ, fun w => (norm_evalOn_le Q w).antisymm ?_, fun Φ => ?_⟩
  · rw [← hi, ← hP.norm_evalOn]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (evalOn Q w)) fun φ => ?_
    rw [← c.norm_map, ← hρ']
    exact (evalOn Q w).le_opNorm_of_le (hn φ)
  · obtain ⟨v, hv⟩ := hP.evalOn_surjective ((c.symm : 𝕜 →SL[σ'] 𝕜).comp (Φ.comp ρ'))
    refine ⟨r v, ContinuousLinearMap.ext fun χ => ?_⟩
    obtain ⟨φ, hφ, h⟩ := hQP χ χ.property
    have hχ : ρ' ⟨φ, hφ⟩ = χ := by
      ext w
      rw [← evalOn_apply, hρ', evalOn_apply, h, hr w]
    have := DFunLike.congr_fun hv ⟨φ, hφ⟩
    rw [evalOn_apply] at this
    simp [← h, this, hχ]

/-- **Preduals of retracts.** Let `W` be isometrically embedded in `V` by `i`, with a continuous
left inverse `r`. If a predual `P` of `V` is stable under composition with the projection `i ∘ r`,
that is, if this projection is weak-* continuous, then the functionals `χ` on `W` with `χ ∘ r ∈ P`
form a predual of `W`. -/
theorem IsPredual.comap_of_leftInverse {P : Submodule 𝕜 (StrongDual 𝕜 V)} (hP : IsPredual P)
    (i : W →ₗᵢ[𝕜] V) (r : V →L[𝕜] W) (hr : Function.LeftInverse r i)
    (h : ∀ φ ∈ P, φ.comp (i.toContinuousLinearMap.comp r) ∈ P) :
    IsPredual (P.comap (r.precomp 𝕜).toLinearMap) :=
  isPredual_of_leftInverse hP (.refl 𝕜 𝕜) i.norm_map hr
    (hP.isClosed.preimage (r.precomp 𝕜).continuous) (i.toContinuousLinearMap.precomp 𝕜)
    (fun _ _ => by simp) h fun _ hχ => ⟨_, hχ, fun _ => by simp⟩

/-- Pulling back functionals along a linear isometric equivalence carries preduals to preduals. -/
theorem IsPredual.comap {P : Submodule 𝕜 (StrongDual 𝕜 W)} (hP : IsPredual P) (e : V ≃ₗᵢ[𝕜] W) :
    IsPredual (P.comap ((e.symm : W →L[𝕜] V).precomp 𝕜).toLinearMap) :=
  hP.comap_of_leftInverse e.toLinearIsometry e.symm e.symm_apply_apply fun φ hφ => by
    convert hφ
    ext
    simp

/-- Pulling back functionals along a conjugate-linear isometric equivalence, and conjugating their
values so that they are linear again, carries preduals to preduals. -/
theorem IsPredual.comap_star [StarRing 𝕜] [NormedStarGroup 𝕜]
    {P : Submodule 𝕜 (StrongDual 𝕜 W)} (hP : IsPredual P) (e : V ≃ₗᵢ⋆[𝕜] W) :
    IsPredual (P.comap
      (e.toContinuousLinearEquiv.arrowCongrSL (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜)).toLinearEquiv.toLinearMap) :=
  isPredual_of_leftInverse hP (starₗᵢ 𝕜) e.norm_map e.symm_apply_apply
    (hP.isClosed.preimage (ContinuousLinearEquiv.continuous _))
    (e.toContinuousLinearEquiv.arrowCongrSL (starL 𝕜)).symm.toContinuousLinearMap
    (fun φ v => by simp)
    (fun φ hφ => by
      rw [mem_comap]
      convert hφ
      ext
      simp)
    fun χ hχ => ⟨_, hχ, fun v => by simp⟩

/-- Over a complete field, a normed space has a predual exactly when it is isometrically isomorphic
to the dual of some Banach space. The Banach space can be taken in the larger of the universes of
`V` and `𝕜`. -/
theorem exists_isPredual_iff [CompleteSpace 𝕜] : (∃ P : Submodule 𝕜 (StrongDual 𝕜 V), IsPredual P) ↔
    ∃ (X : Type max u v) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      Nonempty (StrongDual 𝕜 X ≃ₗᵢ[𝕜] V) :=
  ⟨fun ⟨P, hP⟩ => ⟨P, inferInstance, inferInstance, hP.isClosed.completeSpace_coe,
    ⟨hP.linearIsometryEquiv.symm⟩⟩,
    fun ⟨_, _, _, _, ⟨e⟩⟩ => ⟨_, e.isPredual_topologicalClosure_range_functionalOfDual⟩⟩

end Submodule
