/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Preduals of normed spaces

A predual of a normed space `V` is recorded as a subspace `P` of the dual of `V`: the functionals
on `V` that come from the predual. `Submodule.IsPredual P` says that `P` is closed and that `V` is
the dual of `P` by evaluation. Every Banach space with dual isometric to `V` gives such a subspace,
and conversely (`Submodule.exists_isPredual_iff`). In this form uniqueness of the predual is an
equality of subspaces. In particular a `WStarAlgebra` has a predual in this sense
(`WStarAlgebra.exists_isPredual`).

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

private theorem nonempty_iInter_closedBall_strongDual [ProperSpace 𝕜] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {ι : Type*} [Nonempty ι]
    (c : ι → StrongDual 𝕜 X) (r : ι → ℝ)
    (h : ∀ s : Finset ι, (⋂ i ∈ s, closedBall (c i) (r i)).Nonempty) :
    (⋂ i, closedBall (c i) (r i)).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨φ, -, hφ⟩ := (WeakDual.isCompact_closedBall (c i₀) (r i₀)).inter_iInter_nonempty
    (fun i => WeakDual.toStrongDual ⁻¹' closedBall (c i) (r i))
    (fun i => WeakDual.isClosed_closedBall _ _) fun s => by
      obtain ⟨v, hv⟩ := h (insert i₀ s)
      simp only [Set.mem_iInter, Finset.mem_insert, forall_eq_or_imp] at hv
      exact ⟨StrongDual.toWeakDual v, hv.1, Set.mem_iInter₂.2 fun i hi => hv.2 i hi⟩
  exact ⟨WeakDual.toStrongDual φ, Set.mem_iInter.2 fun i => Set.mem_iInter.1 hφ i⟩

/-- Continuous functionals on the closure of a subspace that agree on the subspace are equal. -/
private theorem subspaceDual_topologicalClosure_ext {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : Submodule 𝕜 E} {Φ Ψ : p.topologicalClosure.SubspaceDual}
    (h : ∀ x (hx : x ∈ p), Φ ⟨x, p.le_topologicalClosure hx⟩ =
      Ψ ⟨x, p.le_topologicalClosure hx⟩) : Φ = Ψ := by
  have hle : p.topologicalClosure ≤
      (LinearMap.ker (Φ - Ψ).toLinearMap).map p.topologicalClosure.subtype := by
    refine topologicalClosure_minimal _ (fun x hx => ?_) ?_
    · exact ⟨⟨x, p.le_topologicalClosure hx⟩, by simp [h x hx], rfl⟩
    · rw [map_coe]
      exact (isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap _
        (ContinuousLinearMap.isClosed_ker (Φ - Ψ))
  ext φ
  obtain ⟨ψ, hψ, hψφ⟩ := hle φ.property
  obtain rfl : ψ = φ := Subtype.ext hψφ
  simpa [sub_eq_zero] using hψ

/-- Evaluation of a subspace `P` of the dual of `V` at the vectors of `V`. -/
def evalOn (P : Submodule 𝕜 (StrongDual 𝕜 V)) : V →ₗ[𝕜] P.SubspaceDual where
  toFun v := (inclusionInDoubleDual 𝕜 V v).comp P.subtypeₗᵢ.toContinuousLinearMap
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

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
  surjective_evalOn : Function.Surjective (evalOn P)

namespace IsPredual

variable {P : Submodule 𝕜 (StrongDual 𝕜 V)}

/-- The identification of `V` with the dual of a predual. -/
def linearIsometryEquiv (hP : IsPredual P) : V ≃ₗᵢ[𝕜] P.SubspaceDual :=
  .ofSurjective ⟨evalOn P, hP.norm_evalOn⟩ hP.surjective_evalOn

@[simp] theorem linearIsometryEquiv_apply (hP : IsPredual P) (v : V) (φ : P) :
    hP.linearIsometryEquiv v φ = (φ : StrongDual 𝕜 V) v := (rfl)

/-- The functionals of a predual separate points. -/
theorem eq_of_forall_mem (hP : IsPredual P) {v w : V} (h : ∀ φ ∈ P, φ v = φ w) : v = w :=
  hP.linearIsometryEquiv.injective (ContinuousLinearMap.ext fun φ => h φ φ.property)

variable [ProperSpace 𝕜]

/-- Weak-* compactness of balls: in a normed space with a predual, a family of closed balls whose
finite subfamilies have a common point has a common point. -/
theorem nonempty_iInter_closedBall (hP : IsPredual P) {ι : Type*} (c : ι → V)
    (r : ι → ℝ) (h : ∀ s : Finset ι, (⋂ i ∈ s, closedBall (c i) (r i)).Nonempty) :
    (⋂ i, closedBall (c i) (r i)).Nonempty := by
  cases isEmpty_or_nonempty ι
  · simp
  let e := hP.linearIsometryEquiv
  obtain ⟨φ, hφ⟩ := nonempty_iInter_closedBall_strongDual (fun i => e (c i)) r fun s => by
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

private theorem isCompact_weakBall (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (r : ℝ) : IsCompact (weakBall 𝕜 X r) := by
  convert WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := X) 0 r using 1
  ext; simp [weakBall]

omit [ProperSpace 𝕜] in
private theorem exists_eq_toWeak (hP : IsPredual P) {Φ : WeakDual 𝕜 P}
    (hΦ : Φ ∈ weakBall 𝕜 P r) : ∃ w, ‖w‖ ≤ r ∧ toWeak P w = Φ := by
  obtain ⟨w, hw⟩ := hP.surjective_evalOn (WeakDual.toStrongDual Φ)
  exact ⟨w, (hP.norm_evalOn w).symm.trans_le ((congrArg norm hw).trans_le hΦ),
    congrArg StrongDual.toWeakDual hw⟩

omit [ProperSpace 𝕜] in
private theorem mapClusterPt_pi {w : V}
    (h : MapClusterPt (toWeak P w) l fun a => toWeak P (v a)) :
    MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w) l
      fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a) :=
  h.continuousAt_comp (f := fun (Φ : WeakDual 𝕜 P) φ => Φ φ) WeakDual.coeFn_continuous.continuousAt

/-- Weak-* compactness of balls: an eventually bounded net in a normed space with a predual has
a weak-* cluster point, which satisfies the same bound. The weak-* topology is the topology of
pointwise convergence on `P`, so clustering is stated in the product space `P → 𝕜`, for all
functionals of `P` along the same subnet. -/
theorem exists_mapClusterPt (hP : IsPredual P) [l.NeBot] (hv : ∀ᶠ a in l, ‖v a‖ ≤ r) :
    ∃ w, ‖w‖ ≤ r ∧ MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w) l
      fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a) := by
  have ht : Filter.map (fun a => toWeak P (v a)) l ≤ .principal (weakBall 𝕜 P r) :=
    Filter.tendsto_principal.2 (hv.mono fun a ha => (hP.norm_evalOn (v a)).trans_le ha)
  obtain ⟨Φ, hΦ, h⟩ := isCompact_weakBall (𝕜 := 𝕜) P r ht
  obtain ⟨w, hw, rfl⟩ := exists_eq_toWeak hP hΦ
  exact ⟨w, hw, mapClusterPt_pi h⟩

/-- An eventually bounded net with only one possible weak-* cluster point `w` converges to `w`
weak-*, that is, on every functional of `P`. As in `exists_mapClusterPt`, clustering is joint in
the functionals. -/
theorem tendsto_of_forall_mapClusterPt (hP : IsPredual P) (hv : ∀ᶠ a in l, ‖v a‖ ≤ r) {w : V}
    (h : ∀ w', MapClusterPt (fun φ : P => (φ : StrongDual 𝕜 V) w') l
      (fun a (φ : P) => (φ : StrongDual 𝕜 V) (v a)) → w' = w) {φ : StrongDual 𝕜 V} (hφ : φ ∈ P) :
    Filter.Tendsto (fun a => φ (v a)) l (𝓝 (φ w)) := by
  have key := (isCompact_weakBall (𝕜 := 𝕜) P r).tendsto_nhds_of_unique_mapClusterPt (l := l)
    (f := fun a => toWeak P (v a)) (y := toWeak P w)
    (hv.mono fun a ha => (hP.norm_evalOn (v a)).trans_le ha) fun Φ hΦ hc => by
      obtain ⟨w', -, rfl⟩ := exists_eq_toWeak hP hΦ
      exact congrArg _ (h w' (mapClusterPt_pi hc))
  exact ((WeakDual.continuous_eval continuous_id (⟨φ, hφ⟩ : P)).tendsto _).comp key

end Net

end IsPredual

/-- Pulling back functionals along a linear isometric equivalence carries preduals to preduals. -/
theorem IsPredual.comap {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {P : Submodule 𝕜 (StrongDual 𝕜 W)} (hP : IsPredual P) (e : V ≃ₗᵢ[𝕜] W) :
    IsPredual (P.comap ((e.symm : W →L[𝕜] V).precomp 𝕜).toLinearMap) := by
  set Q := P.comap ((e.symm : W →L[𝕜] V).precomp 𝕜).toLinearMap
  have hc (ψ : P) : (ψ : StrongDual 𝕜 W).comp (e : V →L[𝕜] W) ∈ Q := by
    change ((ψ : StrongDual 𝕜 W).comp (e : V →L[𝕜] W)).comp (e.symm : W →L[𝕜] V) ∈ P
    convert ψ.property
    ext; simp
  let ε : P →ₗᵢ[𝕜] Q :=
    { toFun ψ := ⟨(ψ : StrongDual 𝕜 W).comp (e : V →L[𝕜] W), hc ψ⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' ψ := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e }
  refine ⟨hP.isClosed.preimage ((e.symm : W →L[𝕜] V).precomp 𝕜).continuous,
    fun v => (norm_evalOn_le Q v).antisymm ?_, fun Φ => ?_⟩
  · rw [← e.norm_map, ← hP.norm_evalOn]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (evalOn Q v)) fun ψ => ?_
    exact ((evalOn Q v).le_opNorm (ε ψ)).trans_eq (by rw [ε.norm_map])
  · obtain ⟨w, hw⟩ := hP.surjective_evalOn (Φ.comp ε.toContinuousLinearMap)
    refine ⟨e.symm w, ContinuousLinearMap.ext fun φ => ?_⟩
    refine (congrArg (fun Ψ => Ψ ⟨_, φ.property⟩) hw).trans (congrArg Φ (Subtype.ext ?_))
    ext v
    exact congrArg (φ : StrongDual 𝕜 V) (e.symm_apply_apply v)

/-- If `V` is isometrically isomorphic to the dual of a seminormed space `X`, in any universe, then
the closure of the functionals given by the elements of `X` is a predual of `V`. -/
theorem exists_isPredual_of_linearIsometryEquiv {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (e : StrongDual 𝕜 X ≃ₗᵢ[𝕜] V) :
    ∃ P : Submodule 𝕜 (StrongDual 𝕜 V), IsPredual P := by
  let j : X →L[𝕜] StrongDual 𝕜 V :=
    ((e.symm : V →L[𝕜] StrongDual 𝕜 X).precomp 𝕜).comp (inclusionInDoubleDual 𝕜 X)
  have hj (x : X) (v : V) : j x v = e.symm v x := rfl
  have hj_le (x : X) : ‖j x‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun v => by simpa [hj, mul_comm] using (e.symm v).le_opNorm x
  let P := (LinearMap.range j.toLinearMap).topologicalClosure
  have hmem (x : X) : j x ∈ P := le_topologicalClosure _ ⟨x, rfl⟩
  let κ : X →L[𝕜] P := j.codRestrict P hmem
  refine ⟨P, isClosed_topologicalClosure _, fun v => (norm_evalOn_le P v).antisymm ?_, fun Φ => ?_⟩
  · rw [← e.symm.norm_map v]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (evalOn P v)) fun x => ?_
    exact ((evalOn P v).le_opNorm (κ x)).trans
      (mul_le_mul_of_nonneg_left (hj_le x) (norm_nonneg (evalOn P v)))
  · refine ⟨e (Φ.comp κ), subspaceDual_topologicalClosure_ext ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hj x _).trans (congrArg (fun ψ : StrongDual 𝕜 X => ψ x) (e.symm_apply_apply (Φ.comp κ)))

/-- A normed space has a predual exactly when it is isometrically isomorphic to the dual of some
Banach space. The Banach space can be taken in the larger of the universes of `V` and `𝕜`. -/
theorem exists_isPredual_iff [CompleteSpace 𝕜] : (∃ P : Submodule 𝕜 (StrongDual 𝕜 V), IsPredual P) ↔
    ∃ (X : Type max u v) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      Nonempty (StrongDual 𝕜 X ≃ₗᵢ[𝕜] V) :=
  ⟨fun ⟨P, hP⟩ => ⟨P, inferInstance, inferInstance, hP.isClosed.completeSpace_coe,
    ⟨hP.linearIsometryEquiv.symm⟩⟩,
    fun ⟨_, _, _, _, ⟨e⟩⟩ => exists_isPredual_of_linearIsometryEquiv e⟩

end Submodule

/-- A W⋆-algebra has a predual, as a closed subspace of its dual. Mathlib's definition gives a
conjugate-linear identification with a dual space, which the star makes linear. -/
theorem WStarAlgebra.exists_isPredual (M : Type*) [CStarAlgebra M] [WStarAlgebra M] :
    ∃ P : Submodule ℂ (StrongDual ℂ M), P.IsPredual := by
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := WStarAlgebra.exists_predual (M := M)
  exact Submodule.exists_isPredual_of_linearIsometryEquiv (e.trans (starₗᵢ ℂ))
