/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Preduals of normed spaces

A predual of a normed space `V` is recorded as a subspace `P` of the dual of `V`: the functionals
on `V` that come from the predual. `Submodule.IsPredual P` says that `P` is closed and that `V` is
the dual of `P` by evaluation. In this form uniqueness of the predual is an equality of subspaces.

An isometric isomorphism of the dual of `X` with `V` makes the elements of `X` functionals on `V`
(`Submodule.functionalsOfDual`), and the closure of these functionals is a predual of `V`
(`Submodule.isPredual_topologicalClosure_range_functionalsOfDual`). So `V` has a predual exactly
when it is isometric to the dual of a Banach space (`Submodule.exists_isPredual_iff`).

Over a proper field, closed balls in a space with a predual are weak-* compact. This is stated for
families of balls (`Submodule.IsPredual.nonempty_iInter_closedBall`) and for bounded nets
(`Submodule.IsPredual.exists_mapClusterPt`, `Submodule.IsPredual.tendsto_of_unique_mapClusterPt`).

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
  hP.linearIsometryEquiv.injective (ContinuousLinearMap.ext fun φ => h φ φ.property)

variable [ProperSpace 𝕜]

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

/-- The weak-* topology of a predual seen on `V`: `v` in the weak dual of `P`. -/
private def toWeak (P : Submodule 𝕜 (StrongDual 𝕜 V)) (v : V) : WeakDual 𝕜 P :=
  StrongDual.toWeakDual (evalOn P v)

/-- The closed ball in the weak dual of `X`. It is a separate definition because instance search
does not find the norm on the dual of `P` when a subspace `P` is substituted for `X`. -/
private def weakBall (𝕜 : Type*) [NontriviallyNormedField 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (r : ℝ) : Set (WeakDual 𝕜 X) := {Φ | ‖WeakDual.toStrongDual Φ‖ ≤ r}

omit [ProperSpace 𝕜] in
private theorem toWeak_apply (v : V) (φ : P) : toWeak P v φ = (φ : StrongDual 𝕜 V) v := rfl

omit [ProperSpace 𝕜] in
private theorem mem_weakBall {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Φ : WeakDual 𝕜 X} : Φ ∈ weakBall 𝕜 X r ↔ ‖WeakDual.toStrongDual Φ‖ ≤ r := Iff.rfl

omit [ProperSpace 𝕜] in
private theorem toWeak_mem_weakBall (hP : IsPredual P) {v : V} :
    toWeak P v ∈ weakBall 𝕜 P r ↔ ‖v‖ ≤ r := by
  have h : WeakDual.toStrongDual (toWeak P v) = evalOn P v :=
    LinearEquiv.symm_apply_apply StrongDual.toWeakDual _
  rw [mem_weakBall, h, hP.norm_evalOn]

private theorem isCompact_weakBall (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (r : ℝ) : IsCompact (weakBall 𝕜 X r) := by
  convert WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := X) 0 r using 1
  ext; simp [mem_weakBall]

omit [ProperSpace 𝕜] in
private theorem exists_eq_toWeak (hP : IsPredual P) {Φ : WeakDual 𝕜 P}
    (hΦ : Φ ∈ weakBall 𝕜 P r) : ∃ w, ‖w‖ ≤ r ∧ toWeak P w = Φ := by
  obtain ⟨w, hw⟩ := hP.evalOn_surjective (WeakDual.toStrongDual Φ)
  obtain rfl : toWeak P w = Φ := by
    rw [toWeak, hw]
    exact LinearEquiv.apply_symm_apply _ _
  exact ⟨w, hP.toWeak_mem_weakBall.1 hΦ, rfl⟩

omit [ProperSpace 𝕜] in
private theorem mapClusterPt_pi {w : V}
    (h : MapClusterPt (toWeak P w) l fun a => toWeak P (v a)) :
    MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w) l
      fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a) := by
  have := h.continuousAt_comp (f := fun (Φ : WeakDual 𝕜 P) φ => Φ φ)
    WeakDual.coeFn_continuous.continuousAt
  simpa only [Function.comp_def, toWeak_apply] using this

/-- Weak-* compactness of balls: an eventually bounded net in a normed space with a predual has
a weak-* cluster point, which satisfies the same bound. The weak-* topology is the topology of
pointwise convergence on `P`, so clustering is stated in the product space `P → 𝕜`, for all
functionals of `P` along the same subnet. -/
theorem exists_mapClusterPt (hP : IsPredual P) [l.NeBot] (hv : ∀ᶠ a in l, ‖v a‖ ≤ r) :
    ∃ w, ‖w‖ ≤ r ∧ MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w) l
      fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a) := by
  have ht : Filter.map (fun a => toWeak P (v a)) l ≤ .principal (weakBall 𝕜 P r) :=
    Filter.tendsto_principal.2 (hv.mono fun a ha => hP.toWeak_mem_weakBall.2 ha)
  obtain ⟨Φ, hΦ, h⟩ := isCompact_weakBall (𝕜 := 𝕜) P r ht
  obtain ⟨w, hw, rfl⟩ := exists_eq_toWeak hP hΦ
  exact ⟨w, hw, mapClusterPt_pi h⟩

/-- An eventually bounded net with only one possible weak-* cluster point `w` converges to `w`
weak-*, that is, on every functional of `P`. As in `exists_mapClusterPt`, clustering is joint in
the functionals. -/
theorem tendsto_of_unique_mapClusterPt (hP : IsPredual P) (hv : ∀ᶠ a in l, ‖v a‖ ≤ r) {w : V}
    (h : ∀ w', MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w') l
      (fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a)) → w' = w) {φ : StrongDual 𝕜 V} (hφ : φ ∈ P) :
    Filter.Tendsto (fun a => φ (v a)) l (𝓝 (φ w)) := by
  have key := (isCompact_weakBall (𝕜 := 𝕜) P r).tendsto_nhds_of_unique_mapClusterPt (l := l)
    (f := fun a => toWeak P (v a)) (y := toWeak P w)
    (hv.mono fun a ha => hP.toWeak_mem_weakBall.2 ha) fun Φ hΦ hc => by
      obtain ⟨w', -, rfl⟩ := exists_eq_toWeak hP hΦ
      exact congrArg _ (h w' (mapClusterPt_pi hc))
  exact ((WeakDual.continuous_eval continuous_id (⟨φ, hφ⟩ : P)).tendsto _).comp key

end Net

end IsPredual

/-- Pulling back functionals along a linear isometric equivalence carries preduals to preduals. -/
theorem IsPredual.comap {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {P : Submodule 𝕜 (StrongDual 𝕜 W)} (hP : IsPredual P) (e : V ≃ₗᵢ[𝕜] W) :
    IsPredual (P.comap ((e.symm : W →L[𝕜] V).precomp 𝕜).toLinearMap) := by
  set Q := P.comap ((e.symm : W →L[𝕜] V).precomp 𝕜).toLinearMap with hQ
  have mem_Q (φ : StrongDual 𝕜 V) : φ ∈ Q ↔ φ.comp (e.symm : W →L[𝕜] V) ∈ P := by
    simp [hQ]
  have hc (ψ : P) : ((e.precomp 𝕜).toLinearIsometry.comp P.subtypeₗᵢ) ψ ∈ Q := by
    rw [mem_Q]
    convert ψ.property
    ext; simp
  let ε : P →ₗᵢ[𝕜] Q := ((e.precomp 𝕜).toLinearIsometry.comp P.subtypeₗᵢ).codRestrict Q hc
  have hε (v : V) (ψ : P) : evalOn Q v (ε ψ) = evalOn P (e v) ψ := by simp [ε]
  refine ⟨hP.isClosed.preimage ((e.symm : W →L[𝕜] V).precomp 𝕜).continuous,
    fun v => (norm_evalOn_le Q v).antisymm ?_, fun Φ => ?_⟩
  · rw [← e.norm_map, ← hP.norm_evalOn]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (evalOn Q v)) fun ψ => ?_
    rw [← hε, ← ε.norm_map]
    exact (evalOn Q v).le_opNorm (ε ψ)
  · obtain ⟨w, hw⟩ := hP.evalOn_surjective (Φ.comp ε.toContinuousLinearMap)
    refine ⟨e.symm w, ContinuousLinearMap.ext fun φ => ?_⟩
    obtain ⟨ψ, rfl⟩ : ∃ ψ, ε ψ = φ :=
      ⟨⟨_, (mem_Q φ).1 φ.property⟩, Subtype.ext <| by ext; simp [ε]⟩
    rw [hε, e.apply_symm_apply, hw, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]

section FunctionalsOfDual

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (e : StrongDual 𝕜 X ≃ₗᵢ[𝕜] V)

/-- If `V` is identified with the dual of `X`, then every `x : X` gives a functional on `V`,
namely evaluation at `x`. -/
def functionalsOfDual : X →L[𝕜] StrongDual 𝕜 V :=
  (e.symm.precomp 𝕜).toLinearIsometry.toContinuousLinearMap.comp (inclusionInDoubleDual 𝕜 X)

@[simp] theorem functionalsOfDual_apply (x : X) (v : V) :
    functionalsOfDual e x v = e.symm v x := by
  simp [functionalsOfDual]

theorem norm_functionalsOfDual_le (x : X) : ‖functionalsOfDual e x‖ ≤ ‖x‖ :=
  ((e.symm.precomp 𝕜).norm_map _).trans_le (double_dual_bound 𝕜 X x)

/-- If `V` is isometrically isomorphic to the dual of a seminormed space `X`, in any universe, then
the closure of the functionals given by the elements of `X` is a predual of `V`. -/
theorem isPredual_topologicalClosure_range_functionalsOfDual :
    IsPredual (LinearMap.range (functionalsOfDual e).toLinearMap).topologicalClosure := by
  set P := (LinearMap.range (functionalsOfDual e).toLinearMap).topologicalClosure
  let κ : X →L[𝕜] P := (functionalsOfDual e).codRestrict P fun x =>
    le_topologicalClosure _ (LinearMap.mem_range_self _ x)
  have hκ (v : V) (x : X) : evalOn P v (κ x) = e.symm v x := by simp [κ]
  refine ⟨isClosed_topologicalClosure _, fun v => (norm_evalOn_le P v).antisymm ?_, fun Φ => ?_⟩
  · rw [← e.symm.norm_map v]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (evalOn P v)) fun x => ?_
    rw [← hκ]
    exact ((evalOn P v).le_opNorm (κ x)).trans
      (mul_le_mul_of_nonneg_left (norm_functionalsOfDual_le e x) (norm_nonneg (evalOn P v)))
  · refine ⟨e (Φ.comp κ), DFunLike.coe_injective ?_⟩
    refine (functionalsOfDual e).denseRange_codRestrict_topologicalClosure.equalizer
      (map_continuous _) (map_continuous _) (funext fun x => ?_)
    exact (hκ _ x).trans (DFunLike.congr_fun (e.symm_apply_apply (Φ.comp κ)) x)

end FunctionalsOfDual

/-- A normed space has a predual exactly when it is isometrically isomorphic to the dual of some
Banach space. The Banach space can be taken in the larger of the universes of `V` and `𝕜`. -/
theorem exists_isPredual_iff [CompleteSpace 𝕜] : (∃ P : Submodule 𝕜 (StrongDual 𝕜 V), IsPredual P) ↔
    ∃ (X : Type max u v) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      Nonempty (StrongDual 𝕜 X ≃ₗᵢ[𝕜] V) :=
  ⟨fun ⟨P, hP⟩ => ⟨P, inferInstance, inferInstance, hP.isClosed.completeSpace_coe,
    ⟨hP.linearIsometryEquiv.symm⟩⟩,
    fun ⟨_, _, _, _, ⟨e⟩⟩ => ⟨_, isPredual_topologicalClosure_range_functionalsOfDual e⟩⟩

end Submodule
