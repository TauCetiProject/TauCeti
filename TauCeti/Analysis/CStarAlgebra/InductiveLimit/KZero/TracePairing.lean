/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.DirectLimit
public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.Unitization
public import TauCeti.Analysis.CStarAlgebra.TracePairing.Unitization

/-!
# The trace pairing under C⋆-inductive limits

Let `(A i, f i j)` be a directed system of C⋆-algebras with C⋆-inductive limit
`L = CStarInductiveLimit A f`, and let `τ` be a positive tracial functional on `L`, a tracial state
for instance. Its restriction `τ i = τ ∘ of i` to the stage `A i` is a positive tracial functional
on `A i`, which need not be a state. The pairing of `τ i` with `K₀(A i)` is the pairing of `τ`
after the map `K₀(A i) → K₀(L)` (`TauCeti.PositiveTracialFunctional.kZeroPairing_comp`, the
naturality of the trace pairing), and these pairings are compatible with the connecting maps
(`TauCeti.CStarInductiveLimit.kZeroPairing_comp_of_comp_projectionKZeroSystem`).

They therefore induce a homomorphism `lim K₀(A i) → ℝ`
(`TauCeti.CStarInductiveLimit.kZeroPairingDirectLimit`), and under the continuity isomorphism
`lim K₀(A i) ≃+ K₀(L)` (`TauCeti.CStarInductiveLimit.projectionKZeroDirectLimitEquiv`) it is the
pairing of `τ` with `K₀(L)`
(`TauCeti.CStarInductiveLimit.kZeroPairing_comp_projectionKZeroDirectLimitEquiv`).

This is stated twice. For the projection `K₀`-group `TauCeti.ProjectionKZero`, which is the
operator `K₀`-group of unital algebras, it uses the pairing
`TauCeti.PositiveTracialFunctional.kZeroPairing` and the isomorphism
`TauCeti.CStarInductiveLimit.projectionKZeroDirectLimitEquiv`. For the operator `K₀`-group
`TauCeti.UnitizationKZero ℂ` of possibly nonunital algebras, along connecting star homomorphisms,
it uses the pairing `TauCeti.PositiveTracialFunctional.unitizationKZeroPairing` and the isomorphism
`TauCeti.CStarInductiveLimit.unitizationKZeroDirectLimitEquiv`
(`TauCeti.CStarInductiveLimit.unitizationKZeroPairing_comp_unitizationKZeroDirectLimitEquiv`). In
both cases the restrictions `τ ∘ of i` are only positive tracial functionals, without any
normalization, so the pairings of the stages are the unnormalized ones.

## Main declarations

* `TauCeti.CStarInductiveLimit.kZeroPairingDirectLimit`,
  `TauCeti.CStarInductiveLimit.unitizationKZeroPairingDirectLimit`: the homomorphisms
  `lim K₀(A i) → ℝ` induced by the pairings of the restrictions `τ ∘ of i`.

## Main statements

* `TauCeti.CStarInductiveLimit.kZeroPairing_comp_projectionKZeroDirectLimitEquiv`,
  `TauCeti.CStarInductiveLimit.unitizationKZeroPairing_comp_unitizationKZeroDirectLimitEquiv`:
  the pairing of `τ` on `K₀(L) ≅ lim K₀(A i)` is induced by the pairings of the restrictions.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarInductiveLimit

section ProjectionKZero

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]
  {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]
  [PartialOrder (CStarInductiveLimit A f)] [StarOrderedRing (CStarInductiveLimit A f)]
  (τ : PositiveTracialFunctional (CStarInductiveLimit A f))

/-- The pairings of the restrictions of `τ` to the stages are compatible with the connecting
maps. -/
theorem kZeroPairing_comp_of_comp_projectionKZeroSystem {i j : ι} (hij : i ≤ j) :
    (τ.comp (of A f j)).kZeroPairing.comp (projectionKZeroSystem A f i j hij) =
      (τ.comp (of A f i)).kZeroPairing := by
  ext y
  simp only [PositiveTracialFunctional.kZeroPairing_comp, AddMonoidHom.comp_apply,
    projectionKZeroSystem_apply, projectionKZero_map_of_map_f]

variable [DecidableEq ι]

/-- The homomorphism `lim K₀(A i) → ℝ` induced by the pairings of the restrictions `τ ∘ of i` of a
positive tracial functional `τ` on the C⋆-inductive limit. -/
def kZeroPairingDirectLimit :
    AddCommGroup.DirectLimit (fun i ↦ ProjectionKZero (A i)) (projectionKZeroSystem A f) →+ ℝ :=
  AddCommGroup.DirectLimit.lift _ _ _ (fun i ↦ (τ.comp (of A f i)).kZeroPairing)
    fun _ _ hij y ↦ congrArg (· y) (kZeroPairing_comp_of_comp_projectionKZeroSystem τ hij)

@[simp]
theorem kZeroPairingDirectLimit_of (i : ι) (y : ProjectionKZero (A i)) :
    kZeroPairingDirectLimit τ (AddCommGroup.DirectLimit.of _ _ i y) =
      (τ.comp (of A f i)).kZeroPairing y :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- **The trace pairing under inductive limits.** Under the continuity isomorphism
`lim K₀(A i) ≃+ K₀(L)`, the pairing of a positive tracial functional `τ` on `L` with `K₀(L)` is the
homomorphism induced by the pairings of its restrictions `τ ∘ of i` to the stages. -/
theorem kZeroPairing_comp_projectionKZeroDirectLimitEquiv :
    τ.kZeroPairing.comp (projectionKZeroDirectLimitEquiv A f).toAddMonoidHom =
      kZeroPairingDirectLimit τ := by
  refine AddCommGroup.DirectLimit.hom_ext (h := fun i ↦ AddMonoidHom.ext fun y ↦ ?_)
  simp [PositiveTracialFunctional.kZeroPairing_comp]

/-- The pairing of `τ` on `K₀(L)` through the inverse continuity isomorphism. -/
theorem kZeroPairing_eq_kZeroPairingDirectLimit_symm
    (x : ProjectionKZero (CStarInductiveLimit A f)) :
    τ.kZeroPairing x =
      kZeroPairingDirectLimit τ ((projectionKZeroDirectLimitEquiv A f).symm x) := by
  rw [← kZeroPairing_comp_projectionKZeroDirectLimitEquiv, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

end ProjectionKZero

section UnitizationKZero

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]
  {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]
  [PartialOrder (CStarInductiveLimit A f)] [StarOrderedRing (CStarInductiveLimit A f)]
  (τ : PositiveTracialFunctional (CStarInductiveLimit A f))

/-- The pairings of the restrictions of `τ` to the stages with their operator `K₀`-groups are
compatible with the connecting maps. -/
theorem unitizationKZeroPairing_comp_of_comp_unitizationKZeroSystem {i j : ι} (hij : i ≤ j) :
    (τ.comp (of A f j)).unitizationKZeroPairing.comp (unitizationKZeroSystem A f i j hij) =
      (τ.comp (of A f i)).unitizationKZeroPairing := by
  ext y
  simp only [PositiveTracialFunctional.unitizationKZeroPairing_comp, AddMonoidHom.comp_apply,
    unitizationKZeroSystem_apply, unitizationKZero_map_of_map_f]

variable [DecidableEq ι]

/-- The homomorphism `lim K₀(A i) → ℝ` on the direct limit of the operator `K₀`-groups of the
stages, induced by the pairings of the restrictions `τ ∘ of i` of a positive tracial functional
`τ` on the C⋆-inductive limit. -/
def unitizationKZeroPairingDirectLimit :
    AddCommGroup.DirectLimit (fun i ↦ UnitizationKZero ℂ (A i)) (unitizationKZeroSystem A f) →+
      ℝ :=
  AddCommGroup.DirectLimit.lift _ _ _ (fun i ↦ (τ.comp (of A f i)).unitizationKZeroPairing)
    fun _ _ hij y ↦
      congrArg (· y) (unitizationKZeroPairing_comp_of_comp_unitizationKZeroSystem τ hij)

/-- On the class of `y : K₀(A i)`, the induced homomorphism is the pairing of `τ ∘ of i`. -/
@[simp]
theorem unitizationKZeroPairingDirectLimit_of (i : ι) (y : UnitizationKZero ℂ (A i)) :
    unitizationKZeroPairingDirectLimit τ (AddCommGroup.DirectLimit.of _ _ i y) =
      (τ.comp (of A f i)).unitizationKZeroPairing y :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- **The trace pairing under inductive limits, nonunital case.** Under the continuity isomorphism
`lim K₀(A i) ≃+ K₀(L)` of operator `K₀`-groups, the pairing of a positive tracial functional `τ`
on `L` with `K₀(L)` is the homomorphism induced by the pairings of its restrictions `τ ∘ of i` to
the stages. -/
theorem unitizationKZeroPairing_comp_unitizationKZeroDirectLimitEquiv :
    τ.unitizationKZeroPairing.comp (unitizationKZeroDirectLimitEquiv A f).toAddMonoidHom =
      unitizationKZeroPairingDirectLimit τ := by
  refine AddCommGroup.DirectLimit.hom_ext (h := fun i ↦ AddMonoidHom.ext fun y ↦ ?_)
  simp [PositiveTracialFunctional.unitizationKZeroPairing_comp]

/-- The pairing of `τ` on the operator `K₀`-group of `L` through the inverse continuity
isomorphism. -/
theorem unitizationKZeroPairing_eq_unitizationKZeroPairingDirectLimit_symm
    (x : UnitizationKZero ℂ (CStarInductiveLimit A f)) :
    τ.unitizationKZeroPairing x =
      unitizationKZeroPairingDirectLimit τ ((unitizationKZeroDirectLimitEquiv A f).symm x) := by
  rw [← unitizationKZeroPairing_comp_unitizationKZeroDirectLimitEquiv, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

end UnitizationKZero

end CStarInductiveLimit

end TauCeti
