/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.MultiplicativeDomain
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Hypertraces

Let `π : A → B` be a unital star homomorphism of unital C⋆-algebras and `τ` a positive functional
on `A`. A *hypertrace* for `(π, τ)` is a state `ψ` of `B` that extends `τ` along `π`,
`ψ (π a) = τ a`, and is central for the image of `π`: `ψ (π a * T) = ψ (T * π a)` for all `a : A`
and `T : B`. The case of interest is a faithful representation `π : A → B(H)`: by the theorem of
Connes and Kirchberg, the amenable tracial states are those admitting a hypertrace there, and the
existence of a hypertrace does not depend on the faithful representation. This file develops the
elementary theory of hypertraces for an arbitrary unital C⋆-algebra `B`.

* `PositiveContinuousLinearMap.IsHypertrace`: the predicate `ψ.IsHypertrace π τ`, with its
  unfolding `PositiveContinuousLinearMap.isHypertrace_iff`.
* `PositiveContinuousLinearMap.IsHypertrace.isTracialState`: only a tracial state can have a
  hypertrace, and `PositiveContinuousLinearMap.IsTracialState.isHypertrace`: a tracial state of
  `B` is a hypertrace for every unital star homomorphism into `B`. For the identity of `B` these
  are all hypertraces (`PositiveContinuousLinearMap.isHypertrace_id_iff`), while for the unit
  `ℂ → B` every state of `B` is one (`PositiveContinuousLinearMap.isHypertrace_ofId_iff`).
* `PositiveContinuousLinearMap.isHypertrace_iff_map_unitary_conj`: centrality is invariance under
  the inner automorphisms `T ↦ π u * T * star (π u)` for the unitaries `u` of `A`.
* `PositiveContinuousLinearMap.isHypertrace_of_isNPositive`: if `Φ : B → C` is a unital
  `2`-positive map with `Φ ∘ ρ = π` and a state `ψ` of `C` extends `τ` along `π` and commutes
  with `π (A)` against the range of `Φ`, then `ψ ∘ Φ` is a hypertrace for `(ρ, τ)`. The image of
  `ρ` lies in the multiplicative domain of `Φ`. In particular hypertraces pull back along such
  maps (`PositiveContinuousLinearMap.IsHypertrace.of_isNPositive`).
* `StarAlgHom.hypertraces`: the set of hypertraces for `(π, τ)` in the weak-* dual, a convex
  (`StarAlgHom.convex_hypertraces`), weak-* closed (`StarAlgHom.isClosed_hypertraces`) and
  weak-* compact (`StarAlgHom.isCompact_hypertraces`) subset of the state space of `B`.

## References

* A. Connes, *Classification of injective factors*, Ann. of Math. 104 (1976), 73–115,
  Theorem 5.1.
* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*, Mem. Amer.
  Math. Soc. 184 (2006), no. 865, Definition 3.1.1 and Proposition 3.1.2.
-/

public section

open Set WeakDual TauCeti
open scoped ComplexOrder

namespace PositiveContinuousLinearMap

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]

/-- A **hypertrace** for a unital star homomorphism `π : A → B` and a positive functional `τ` on
`A`: a state `ψ` of `B` with `ψ ∘ π = τ` that is central for the image of `π`,
`ψ (π a * T) = ψ (T * π a)` for all `a : A` and `T : B`. Only tracial states admit hypertraces
(`PositiveContinuousLinearMap.IsHypertrace.isTracialState`). -/
@[mk_iff]
structure IsHypertrace (ψ : B →P[ℂ] ℂ) (π : A →⋆ₐ[ℂ] B) (τ : A →P[ℂ] ℂ) : Prop where
  /-- A hypertrace is a state: it takes the value `1` at `1`. -/
  map_one : ψ 1 = 1
  /-- A hypertrace extends `τ` along `π`. -/
  map_apply : ∀ a, ψ (π a) = τ a
  /-- A hypertrace is central for the image of `π`. -/
  map_mul_comm : ∀ a T, ψ (π a * T) = ψ (T * π a)

variable {ψ : B →P[ℂ] ℂ} {π : A →⋆ₐ[ℂ] B} {τ : A →P[ℂ] ℂ}

/-- **Unitary criterion for hypertraces.** A state of `B` extending `τ` along `π` is a hypertrace
exactly when it is invariant under the inner automorphisms `T ↦ π u * T * star (π u)` of `B`
implemented by the unitaries `u` of `A`. -/
theorem isHypertrace_iff_map_unitary_conj :
    ψ.IsHypertrace π τ ↔ ψ 1 = 1 ∧ (∀ a, ψ (π a) = τ a) ∧
      ∀ u ∈ unitary A, ∀ T, ψ (π u * T * star (π u)) = ψ T := by
  have key := LinearMap.forall_map_hom_mul_comm_iff_forall_map_hom_unitary_conj
    (ψ : B →ₗ[ℂ] ℂ) π
  exact ⟨fun h => ⟨h.map_one, h.map_apply, key.mp h.map_mul_comm⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, key.mpr h3⟩⟩

/-- A hypertrace is invariant under the inner automorphisms of `B` implemented by the unitaries
of `A`. -/
theorem IsHypertrace.map_unitary_conj (hψ : ψ.IsHypertrace π τ) {u : A} (hu : u ∈ unitary A)
    (T : B) : ψ (π u * T * star (π u)) = ψ T :=
  (isHypertrace_iff_map_unitary_conj.mp hψ).2.2 u hu T

/-- For the unit `ℂ → B`, every state of `B` is a hypertrace for the unique state of `ℂ`, since
scalars are central. -/
@[simp]
theorem isHypertrace_ofId_iff {τ : ℂ →P[ℂ] ℂ} :
    ψ.IsHypertrace (StarAlgHom.ofId ℂ B) τ ↔ ψ 1 = 1 ∧ τ 1 = 1 := by
  refine ⟨fun hψ => ⟨hψ.map_one, ?_⟩, fun ⟨hψ, hτ⟩ => ?_⟩
  · rw [← hψ.map_apply, map_one, hψ.map_one]
  have hτz : ∀ z : ℂ, τ z = z := fun z => by
    simpa [hτ] using map_smul τ z (1 : ℂ)
  refine ⟨hψ, fun z => ?_, fun z T => ?_⟩
  · simp [Algebra.algebraMap_eq_smul_one, hψ, hτz]
  · simp [Algebra.commutes]

section Pullback

variable [StarOrderedRing B] {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {ρ : A →⋆ₐ[ℂ] B} {π : A →⋆ₐ[ℂ] C} {Φ : B →ₗ[ℂ] C} {ψ : C →P[ℂ] ℂ} {ω : B →P[ℂ] ℂ}

/-- **Hypertraces from `2`-positive maps.** Let `Φ : B → C` be a `2`-positive map with
`Φ ∘ ρ = π` for unital star homomorphisms `ρ : A → B` and `π : A → C`, and let `ψ` be a state of
`C` extending `τ` along `π` that commutes with the image of `π` against the range of `Φ`. Then
`ω = ψ ∘ Φ` is a hypertrace for `(ρ, τ)`. The image of `ρ` lies in the multiplicative domain of
`Φ`, so `Φ (ρ a * T) = π a * Φ T` and `Φ (T * ρ a) = Φ T * π a`. For instance `ψ` may be a state
of `C` that is tracial on a C⋆-subalgebra containing the ranges of `π` and `Φ`. -/
theorem isHypertrace_of_isNPositive (hΦ : IsNPositive 2 Φ) (hΦρ : ∀ a, Φ (ρ a) = π a)
    (hω : ∀ T, ω T = ψ (Φ T)) (h1 : ψ 1 = 1) (hψ : ∀ a, ψ (π a) = τ a)
    (hcomm : ∀ a T, ψ (π a * Φ T) = ψ (Φ T * π a)) : ω.IsHypertrace ρ τ := by
  have hΦ1 : Φ 1 = 1 := by rw [← map_one ρ, hΦρ, map_one]
  -- `ρ a` satisfies both Schwarz equalities because `Φ ∘ ρ = π` is a star homomorphism, so it
  -- lies in the multiplicative domain of `Φ`
  have hl (a : A) (T : B) : Φ (ρ a * T) = π a * Φ T := by
    rw [hΦ.map_mul_of_map_mul_star_self_eq hΦ1 (by
      rw [← map_star ρ, ← map_mul ρ, hΦρ, hΦρ, map_mul, map_star]) T, hΦρ]
  have hr (a : A) (T : B) : Φ (T * ρ a) = Φ T * π a := by
    rw [hΦ.map_mul_of_map_star_mul_self_eq hΦ1 (by
      rw [← map_star ρ, ← map_mul ρ, hΦρ, hΦρ, map_mul, map_star]) T, hΦρ]
  refine ⟨by rw [hω, hΦ1, h1], fun a => by rw [hω, hΦρ, hψ], fun a T => ?_⟩
  rw [hω, hω, hl, hr, hcomm]

/-- **Pullback of hypertraces.** If `ψ` is a hypertrace for `(π, τ)` and `Φ : B → C` is a
`2`-positive map with `Φ ∘ ρ = π`, then `ψ ∘ Φ` is a hypertrace for `(ρ, τ)`. With Arveson's
extension theorem supplying `Φ` on `B(K)` from `ρ (a) ↦ π (a)`, this shows that the existence of a
hypertrace does not depend on the faithful representation. -/
theorem IsHypertrace.of_isNPositive (hψ : ψ.IsHypertrace π τ) (hΦ : IsNPositive 2 Φ)
    (hΦρ : ∀ a, Φ (ρ a) = π a) (hω : ∀ T, ω T = ψ (Φ T)) : ω.IsHypertrace ρ τ :=
  isHypertrace_of_isNPositive hΦ hΦρ hω hψ.map_one hψ.map_apply fun a T =>
    hψ.map_mul_comm a (Φ T)

end Pullback

variable [StarOrderedRing A]

/-- **Hypertraces extend tracial states.** If `(π, τ)` has a hypertrace, then `τ` is a tracial
state. -/
theorem IsHypertrace.isTracialState (hψ : ψ.IsHypertrace π τ) : τ.IsTracialState := by
  refine isTracialState_iff_map_one.mpr ⟨?_, fun a b => ?_⟩
  · rw [← hψ.map_apply, _root_.map_one π, hψ.map_one]
  · rw [← hψ.map_apply, ← hψ.map_apply, map_mul π, map_mul π, hψ.map_mul_comm]

/-- **Restriction of hypertraces.** A hypertrace for `(π, τ)` is a hypertrace for the composite
of `π` with a unital star homomorphism `f : A' → A` and the restriction of `τ` along `f`. -/
theorem IsHypertrace.comp {A' : Type*} [CStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
    (hψ : ψ.IsHypertrace π τ) (f : A' →⋆ₐ[ℂ] A) :
    ψ.IsHypertrace (π.comp f) (τ.comp (.ofClass f)) where
  map_one := hψ.map_one
  map_apply a := hψ.map_apply (f a)
  map_mul_comm a T := hψ.map_mul_comm (f a) T

variable [StarOrderedRing B]

/-- Every state of `B` is the weak-* dual image of a positive functional. -/
private theorem exists_toWeakDual_eq_of_mem_stateSpace (hφ : φ ∈ stateSpace B) :
    ∃ ψ : B →P[ℂ] ℂ, StrongDual.toWeakDual (ψ : B →L[ℂ] ℂ) = φ :=
  ⟨.mk₀ (toStrongDual φ) fun T hT => (map_nonneg_of_mem_stateSpace hφ hT).trans_eq
    (toStrongDual_apply φ T).symm, by simp⟩

/-- A hypertrace restricts to `τ` along `π`. -/
theorem IsHypertrace.comp_ofClass_eq (hψ : ψ.IsHypertrace π τ) : ψ.comp (.ofClass π) = τ :=
  ext hψ.map_apply

/-- **Tracial states are hypertraces.** A tracial state `θ` of `B` is a hypertrace for every
unital star homomorphism `π : A → B` and the tracial state `θ ∘ π` it restricts to. -/
theorem IsTracialState.isHypertrace {θ : B →P[ℂ] ℂ} (hθ : θ.IsTracialState) (π : A →⋆ₐ[ℂ] B) :
    θ.IsHypertrace π (θ.comp (.ofClass π)) where
  map_one := hθ.map_one
  map_apply _ := rfl
  map_mul_comm _ _ := hθ.map_mul_comm _ _

/-- The hypertraces for the identity of `B` are exactly its tracial states: a hypertrace for
`(id, τ)` is `τ` itself, which is then tracial. -/
@[simp]
theorem isHypertrace_id_iff {τ : B →P[ℂ] ℂ} :
    ψ.IsHypertrace (StarAlgHom.id ℂ B) τ ↔ ψ = τ ∧ τ.IsTracialState := by
  refine ⟨fun hψ => ⟨ext fun T => by simpa using hψ.map_apply T, hψ.isTracialState⟩, ?_⟩
  rintro ⟨rfl, hψ⟩
  exact ⟨hψ.map_one, fun _ => by simp, fun a T => by simpa using hψ.map_mul_comm a T⟩

end PositiveContinuousLinearMap

namespace StarAlgHom

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]
  (π : A →⋆ₐ[ℂ] B) (τ : A →P[ℂ] ℂ) {φ : WeakDual ℂ B}

/-- The set of **hypertraces** for `(π, τ)`, as a subset of the weak-* dual of `B`: the states
`φ` of `B` with `φ (π a) = τ a` and `φ (π a * T) = φ (T * π a)` for all `a : A` and `T : B`. -/
def hypertraces : Set (WeakDual ℂ B) :=
  {φ | φ ∈ stateSpace B ∧ (∀ a, φ (π a) = τ a) ∧ ∀ a T, φ (π a * T) = φ (T * π a)}

variable {π τ}

/-- Membership in the set of hypertraces unfolds to being a state extending `τ` along `π` and
central for the image of `π`. -/
theorem mem_hypertraces_iff :
    φ ∈ π.hypertraces τ ↔
      φ ∈ stateSpace B ∧ (∀ a, φ (π a) = τ a) ∧ ∀ a T, φ (π a * T) = φ (T * π a) :=
  Iff.rfl

/-- Hypertraces are states. -/
theorem hypertraces_subset_stateSpace : π.hypertraces τ ⊆ stateSpace B := fun _ hφ => hφ.1

/-- **Unitary invariance description of the hypertraces.** A state of `B` extending `τ` along `π`
is a hypertrace exactly when it is invariant under the inner automorphisms of `B` implemented by
the unitaries of `A`. -/
theorem mem_hypertraces_iff_map_unitary_conj :
    φ ∈ π.hypertraces τ ↔ φ ∈ stateSpace B ∧ (∀ a, φ (π a) = τ a) ∧
      ∀ u ∈ unitary A, ∀ T, φ (π u * T * star (π u)) = φ T := by
  rw [mem_hypertraces_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    LinearMap.forall_map_hom_mul_comm_iff_forall_map_hom_unitary_conj
      (toStrongDual φ : B →ₗ[ℂ] ℂ) π

variable [StarOrderedRing B]

/-- Every state of `B` is the weak-* dual image of a positive functional. -/
private theorem exists_toWeakDual_eq_of_mem_stateSpace (hφ : φ ∈ stateSpace B) :
    ∃ ψ : B →P[ℂ] ℂ, StrongDual.toWeakDual (ψ : B →L[ℂ] ℂ) = φ :=
  ⟨.mk₀ (toStrongDual φ) fun T hT => (map_nonneg_of_mem_stateSpace hφ hT).trans_eq
    (toStrongDual_apply φ T).symm, by simp⟩

/-- A positive functional lies in the set of hypertraces exactly when it is a hypertrace. -/
@[simp]
theorem toWeakDual_mem_hypertraces_iff {ψ : B →P[ℂ] ℂ} :
    StrongDual.toWeakDual (ψ : B →L[ℂ] ℂ) ∈ π.hypertraces τ ↔ ψ.IsHypertrace π τ := by
  simp only [mem_hypertraces_iff, mem_stateSpace_iff_map_one, StrongDual.toWeakDual_apply]
  exact ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨fun _ hT => ψ.map_nonneg hT, h1⟩, h2, h3⟩⟩

/-- The elements of the set of hypertraces are the weak-* dual images of hypertraces. -/
theorem mem_hypertraces_iff_exists_isHypertrace :
    φ ∈ π.hypertraces τ ↔
      ∃ ψ : B →P[ℂ] ℂ, ψ.IsHypertrace π τ ∧ StrongDual.toWeakDual (ψ : B →L[ℂ] ℂ) = φ := by
  refine ⟨fun hφ => ?_, fun ⟨ψ, hψ, h⟩ => h ▸ toWeakDual_mem_hypertraces_iff.mpr hψ⟩
  obtain ⟨ψ, rfl⟩ := exists_toWeakDual_eq_of_mem_stateSpace hφ.1
  exact ⟨ψ, toWeakDual_mem_hypertraces_iff.mp hφ, rfl⟩

/-- **Convexity of the hypertraces.** Convex combinations of hypertraces are hypertraces. -/
theorem convex_hypertraces : Convex ℝ (π.hypertraces τ) := by
  intro φ hφ ψ hψ s t hs ht hst
  refine ⟨convex_stateSpace hφ.1 hψ.1 hs ht hst, fun a => ?_, fun a T => ?_⟩
  · rw [add_apply, real_smul_apply, real_smul_apply, hφ.2.1 a, hψ.2.1 a, ← add_mul]
    norm_cast
    simp [hst]
  · simp only [add_apply, real_smul_apply, hφ.2.2 a T, hψ.2.2 a T]

/-- **Weak-* closedness of the hypertraces.** -/
theorem isClosed_hypertraces : IsClosed (π.hypertraces τ) := by
  have h : π.hypertraces τ = stateSpace B ∩
      ((⋂ a, {φ : WeakDual ℂ B | φ (π a) = τ a}) ∩
        ⋂ a, ⋂ T, {φ : WeakDual ℂ B | φ (π a * T) = φ (T * π a)}) := by
    ext φ
    simp [mem_hypertraces_iff]
  rw [h]
  exact isClosed_stateSpace.inter ((isClosed_iInter fun a =>
    isClosed_eq (WeakDual.continuous_eval continuous_id _) continuous_const).inter
    (isClosed_iInter fun a => isClosed_iInter fun T =>
      isClosed_eq (WeakDual.continuous_eval continuous_id _)
        (WeakDual.continuous_eval continuous_id _)))

/-- **Weak-* compactness of the hypertraces**, as a closed subset of the compact state space. -/
theorem isCompact_hypertraces : IsCompact (π.hypertraces τ) :=
  isCompact_stateSpace.of_isClosed_subset isClosed_hypertraces hypertraces_subset_stateSpace

/-- For the unit `ℂ → B` and the state of `ℂ`, the hypertraces are all the states of `B`. -/
theorem hypertraces_ofId {τ : ℂ →P[ℂ] ℂ} (hτ : τ 1 = 1) :
    (StarAlgHom.ofId ℂ B).hypertraces τ = stateSpace B := by
  refine Subset.antisymm hypertraces_subset_stateSpace fun φ hφ => ?_
  obtain ⟨ψ, rfl⟩ := exists_toWeakDual_eq_of_mem_stateSpace hφ
  rw [toWeakDual_mem_hypertraces_iff, PositiveContinuousLinearMap.isHypertrace_ofId_iff]
  exact ⟨by simpa using map_one_of_mem_stateSpace hφ, hτ⟩

end StarAlgHom
