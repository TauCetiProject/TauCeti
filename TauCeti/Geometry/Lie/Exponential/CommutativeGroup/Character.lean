/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.SpecialFunctions.Complex.UnitaryAddChar
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The period lattice and the real weights of circle characters

Let `G` be a commutative finite-dimensional real Lie group with Lie algebra `𝔤` and exponential
`exp : 𝔤 → G`. With the circle period `2π` of `Circle.exp t = e^{it}`, the **period lattice** of
`G` is

`Λ_ℤ = (2π)⁻¹ ker(exp) = {X ∈ 𝔤 | exp(2π X) = 1}`

(`TauCeti.periodLattice`). It is a discrete subgroup of `𝔤`, and for compact `G` it is a full
lattice, which exhibits `𝔤` as the real scalar extension of `Λ_ℤ`
(`TauCeti.isIntegralLattice_periodLattice`).

A continuous character `χ : G → Circle` has a **real weight** `α_χ = (1/i) dχ`
(`ContinuousMonoidHom.lieWeight`), the real-linear functional on `𝔤` obtained from the Lie map of
`χ` through the identification of the Lie algebra of the circle with `ℝ` under which the abstract
exponential of the circle is `Circle.exp`. It is characterized by

`χ (exp X) = Circle.exp (α_χ X)`

(`ContinuousMonoidHom.apply_lieExp_eq_circleExp_lieWeight`, `ContinuousMonoidHom.eq_lieWeight`).
The weight of a product of characters is the sum of the weights, and the weight of `χ ∘ f` is
`α_χ ∘ df`. Even for noncommutative `G`, weights vanish on Lie brackets and are invariant under
the group adjoint action. On the period lattice weights take integer values: for `λ ∈ ker(exp)`
the number `α_χ(λ) / (2π)` is an integer.

For connected `G` these weights are exactly the integral functionals: a character is determined
by its weight, and every real-linear functional taking integer values on `Λ_ℤ` is the weight of a
character (`ContinuousMonoidHom.range_lieWeight`). So the character group of a torus is the
lattice dual to `Λ_ℤ`. For the circle itself `Λ_ℤ` corresponds to `ℤ ⊆ ℝ` and the identity
character has weight one, which fixes the normalization. More generally the character `z ↦ z ^ n`
of the circle has weight `n` at the generator of `Circle.exp`
(`ContinuousMonoidHom.lieWeight_circleExpGenerator_eq_intCast_iff`).

This is the normalization of weights of torus actions: a commutative group acting on `ℂ` through
a character `χ` acts by `exp(ξ) · z = e^{i α_χ(ξ)} z`.

## Main definitions

* `TauCeti.periodLattice I G`: the period lattice `Λ_ℤ = (2π)⁻¹ ker(exp)`.
* `TauCeti.periodLatticeMap I G`: the period lattice, read in the Lie algebra `T₁G` of tangent
  vectors at the identity, where `TauCeti.mulInvariantExp` is the exponential.
* `ContinuousMonoidHom.lieWeight χ`: the real weight `α_χ` of a circle character.

## Main results

* `TauCeti.mem_periodLattice`: `X ∈ Λ_ℤ ↔ exp(2π X) = 1`.
* `TauCeti.isZLattice_periodLattice`, `TauCeti.isIntegralLattice_periodLattice`: for compact `G`,
  the period lattice is a full lattice, and `𝔤` is its real scalar extension.
* `TauCeti.mulInvariantExp_two_pi_smul_eq_one_iff`, `TauCeti.isIntegralLattice_periodLatticeMap`:
  the same description and integrality of the period lattice in `T₁G`.
* `TauCeti.exists_dualBasis_apply_eq_intCast_of_mulInvariantExp_two_pi_smul_eq_one`: each
  functional of the basis dual to a basis of the period lattice takes integer values at periods.
* `ContinuousMonoidHom.lieMap_mem_periodLattice`: continuous homomorphisms preserve period lattices.
* `ContinuousMonoidHom.periodLatticeHom`, `ContinuousMonoidHom.periodLatticeMap_periodLatticeHom`:
  the induced map of period lattices, which in the model vector spaces is the differential at the
  identity.
* `ContinuousMonoidHom.apply_lieExp_eq_circleExp_lieWeight`, `ContinuousMonoidHom.eq_lieWeight`:
  the defining identity `χ (exp X) = Circle.exp (α_χ X)`, and uniqueness of a functional
  satisfying it.
* `ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight`,
  `ContinuousMonoidHom.exists_apply_mulInvariantExp_eq_circleExp`: the same identity for the
  exponential of `T₁G`, with the weight read in the model space.
* `ContinuousMonoidHom.exists_apply_eq_intCast_of_mulInvariantExp_two_pi_smul_eq_one`: weights read
  in the model space take integer values at periods.
* `ContinuousMonoidHom.lieWeight_mul`, `ContinuousMonoidHom.lieWeight_comp`: weights are additive
  in the character and natural in the group.
* `ContinuousMonoidHom.exists_linearMap_apply_mulInvariantExp_eq`: real weights of characters of a
  subgroup `K`, on a linear subspace of `𝔤` that `exp` maps into `K`.
* `ContinuousMonoidHom.finrank_le_card_of_injective`,
  `ContinuousMonoidHom.bijective_pi_of_injective_of_card_le`: characters separating the points of
  `G` number at least `dim G`, and when there are exactly `dim G` of them they are the coordinates
  of a bijective continuous homomorphism of `G` onto the torus `Circle^ι`.
* `ContinuousMonoidHom.connectedSpace_of_bijective_pi`: a compact group which characters map
  bijectively onto a torus is connected.
* `ContinuousMonoidHom.lieWeight_lie`, `ContinuousMonoidHom.lieWeight_Ad`: weights vanish on
  brackets and are adjoint-invariant, including for noncommutative groups.
* `ContinuousMonoidHom.exists_lieWeight_apply_eq_intCast_mul_of_mem_ker`,
  `ContinuousMonoidHom.exists_lieWeight_apply_eq_intCast_of_mem_periodLattice`: integrality of
  weights on the kernel of the exponential and on the period lattice.
* `ContinuousMonoidHom.lieWeight_injective`, `ContinuousMonoidHom.range_lieWeight`: for connected
  `G`, characters correspond exactly to functionals taking integer values on `Λ_ℤ`.
* `TauCeti.mem_periodLattice_circle`, `TauCeti.circleExpGenerator_mem_periodLattice`,
  `ContinuousMonoidHom.lieWeight_id_circle`,
  `ContinuousMonoidHom.lieWeight_circleExpGenerator_eq_intCast_iff`: the circle case; a
  continuous endomorphism of the circle is the power `z ↦ z ^ n` exactly when its weight is `n`.

## References

* D. Bump, *Lie Groups*, 2nd ed., Springer GTM 225 (2013), Chapter 15 (Tori).
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter I, § 3 (The Exponential Map).
-/

public section

noncomputable section

open Real
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  [IsMulCommutative G]

/-! ### The period lattice -/

variable (I G) in
/-- The **period lattice** `Λ_ℤ = (2π)⁻¹ ker(exp)` of a commutative Lie group: the elements `X` of
the Lie algebra with `exp(2π X) = 1`. -/
def periodLattice : AddSubgroup (LeftInvariantDerivation I G) :=
  (lieExpAddMonoidHom (I := I) (G := G)).ker.comap
    (DistribSMul.toAddMonoidHom (LeftInvariantDerivation I G) (2 * π))

/-- Membership in the period lattice: `X ∈ Λ_ℤ` exactly when `exp(2π X) = 1`. -/
@[simp]
theorem mem_periodLattice {X : LeftInvariantDerivation I G} :
    X ∈ periodLattice I G ↔ lieExp ((2 * π) • X) = 1 := by
  rw [periodLattice, AddSubgroup.mem_comap, DistribSMul.toAddMonoidHom_apply,
    mem_ker_lieExpAddMonoidHom]

/-- An element of the kernel of the exponential is `2π` times an element of the period lattice. -/
theorem inv_two_pi_smul_mem_periodLattice_iff {X : LeftInvariantDerivation I G} :
    (2 * π)⁻¹ • X ∈ periodLattice I G ↔ X ∈ (lieExpAddMonoidHom (I := I) (G := G)).ker := by
  rw [mem_periodLattice, smul_inv_smul₀ two_pi_pos.ne', mem_ker_lieExpAddMonoidHom]

/-- The period lattice is the kernel of the exponential scaled by `(2π)⁻¹`. -/
theorem periodLattice_eq_map :
    periodLattice I G = (lieExpAddMonoidHom (I := I) (G := G)).ker.map
      (DistribSMul.toAddMonoidHom (LeftInvariantDerivation I G) (2 * π)⁻¹) := by
  ext X
  rw [AddSubgroup.mem_map]
  refine ⟨fun hX ↦ ⟨(2 * π) • X, mem_ker_lieExpAddMonoidHom.2 (mem_periodLattice.1 hX), ?_⟩, ?_⟩
  · rw [DistribSMul.toAddMonoidHom_apply, inv_smul_smul₀ two_pi_pos.ne']
  · rintro ⟨Y, hY, rfl⟩
    exact inv_two_pi_smul_mem_periodLattice_iff.2 hY

/-- **The period lattice is discrete.** -/
instance discreteTopology_periodLattice : DiscreteTopology (periodLattice I G) :=
  DiscreteTopology.of_continuous_injective
    (f := fun X : periodLattice I G ↦
      (⟨(2 * π) • (X : LeftInvariantDerivation I G),
        mem_ker_lieExpAddMonoidHom.2 (mem_periodLattice.1 X.property)⟩ :
        (lieExpAddMonoidHom (I := I) (G := G)).ker))
    (by fun_prop)
    (fun X Y h ↦ Subtype.ext (smul_right_injective _ two_pi_pos.ne' (congrArg Subtype.val h)))

/-! ### The period lattice in the Lie algebra -/

variable (I G) in
/-- The period lattice `Λ_ℤ = {X | exp (2π X) = 1}` (`TauCeti.periodLattice`), a lattice of
left-invariant derivations, mapped into the Lie algebra `𝔤 = T₁G` of tangent vectors at `1`. -/
noncomputable def periodLatticeMap : periodLattice I G →+ E :=
  ((leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLinearMap.toAddMonoidHom.comp
      (periodLattice I G).subtype : periodLattice I G →+ GroupLieAlgebra I G)

variable (I G) in
@[simp]
theorem periodLatticeMap_apply (X : periodLattice I G) :
    periodLatticeMap I G X = leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X :=
  (rfl)

variable (I G) in
/-- `exp (2π ξ) = 1` exactly when `ξ` lies in the period lattice. -/
theorem mulInvariantExp_two_pi_smul_eq_one_iff (ξ : E) :
    mulInvariantExp (I := I) (G := G) ((2 * π) • ξ) = 1 ↔ ξ ∈ Set.range (periodLatticeMap I G) := by
  let ε := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- `exp (2π ε X) = lieExp (2π X)`, where the scalar multiplications of `E` and `𝔤` agree.
  have hexp (X : LeftInvariantDerivation I G) :
      mulInvariantExp (I := I) (G := G) ((2 * π) • (ε X : E)) = lieExp ((2 * π) • X) := by
    rw [lieExp_eq_mulInvariantExp, map_smul]
  refine ⟨fun hξ ↦ ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := ε.surjective ξ
    exact ⟨⟨X, mem_periodLattice.2 ((hexp X).symm.trans hξ)⟩, rfl⟩
  · rintro ⟨X, rfl⟩
    exact (hexp X).trans (mem_periodLattice.1 X.property)

section Compact

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The Lie algebra is finite-dimensional; a local instance for this section. -/
local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))

/-- **The period lattice of a compact commutative Lie group spans the Lie algebra.** -/
theorem span_periodLattice_eq_top :
    Submodule.span ℝ (periodLattice I G : Set (LeftInvariantDerivation I G)) = ⊤ := by
  rw [eq_top_iff, ← span_ker_lieExpAddMonoidHom_eq_top (I := I) (G := G), Submodule.span_le]
  intro X hX
  rw [← smul_inv_smul₀ two_pi_pos.ne' X]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (inv_two_pi_smul_mem_periodLattice_iff.2 hX))

/-- **The period lattice of a compact commutative Lie group is a full lattice.** -/
instance isZLattice_periodLattice : IsZLattice ℝ (periodLattice I G).toIntSubmodule where
  span_top := by
    rw [AddSubgroup.coe_toIntSubmodule]
    exact span_periodLattice_eq_top

/-- **The Lie algebra of a compact commutative Lie group is the real scalar extension of its
period lattice.** -/
theorem isIntegralLattice_periodLattice :
    Toric.IsIntegralLattice (periodLattice I G).subtype :=
  Toric.isIntegralLattice_subtype_of_isZLattice (periodLattice I G).toIntSubmodule

variable (I G) in
/-- The period lattice of a compact commutative Lie group, read in `𝔤`, is an integral lattice. -/
theorem isIntegralLattice_periodLatticeMap : Toric.IsIntegralLattice (periodLatticeMap I G) :=
  (Toric.isIntegralLattice_congr (AddEquiv.refl _)
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint) fun _ ↦ rfl).1 isIntegralLattice_periodLattice

/-- **Periods have integer coordinates.** If `exp (2π v) = 1`, each functional of the basis of `𝔤*`
dual to a basis `b` of the period lattice takes an integer value at `v`; that is, `v` has integer
coordinates in `b`. -/
theorem exists_dualBasis_apply_eq_intCast_of_mulInvariantExp_two_pi_smul_eq_one {ι : Type*}
    [Finite ι] (b : Module.Basis ι ℤ (periodLattice I G)) {v : E}
    (hv : mulInvariantExp (I := I) (G := G) ((2 * π) • v) = 1) (j : ι) :
    ∃ k : ℤ, (isIntegralLattice_periodLatticeMap I G).dualBasis b j v = k := by
  obtain ⟨m, rfl⟩ := (mulInvariantExp_two_pi_smul_eq_one_iff I G v).1 hv
  exact ⟨b.repr m j, (isIntegralLattice_periodLatticeMap I G).dualBasis_apply_apply_eq_repr b j m⟩

end Compact

/-- **The period lattice of the circle** corresponds to `ℤ ⊆ ℝ` under the identification of the
Lie algebra of the circle with `ℝ` normalized by `Circle.exp`. -/
theorem mem_periodLattice_circle {X : LeftInvariantDerivation (𝓡 1) Circle} :
    X ∈ periodLattice (𝓡 1) Circle ↔ ∃ n : ℤ, circleLieAlgebraEquiv X = n := by
  rw [mem_periodLattice, ← circleLieAlgebraEquiv.symm_apply_apply X, ← map_smul, lieExp_circle,
    LinearEquiv.apply_symm_apply, smul_eq_mul, Circle.exp_eq_one]
  refine exists_congr fun n ↦ ?_
  constructor <;> intro h <;> nlinarith [two_pi_pos]

/-- The generator of `Circle.exp` lies in the period lattice of the circle. -/
theorem circleExpGenerator_mem_periodLattice : circleExpGenerator ∈ periodLattice (𝓡 1) Circle :=
  mem_periodLattice_circle.2 ⟨1, by rw [circleLieAlgebraEquiv_apply_generator, Int.cast_one]⟩

end TauCeti

namespace ContinuousMonoidHom

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-! ### Period lattices under homomorphisms -/

/-- **Continuous homomorphisms preserve period lattices.** -/
theorem lieMap_mem_periodLattice
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G'] [BoundarylessManifold I' G']
    [T2Space G] [BoundarylessManifold I G]
    [IsMulCommutative G] [IsMulCommutative G'] (f : G →ₜ* G') {X : LeftInvariantDerivation I G}
    (hX : X ∈ periodLattice I G) :
    lieMap (I := I) (I' := I') f X ∈ periodLattice I' G' := by
  rw [mem_periodLattice] at hX ⊢
  rw [← map_smul, ← map_lieExp, hX, map_one]

section PeriodLatticeHom

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G'] [BoundarylessManifold I' G']
  [T2Space G] [BoundarylessManifold I G] [IsMulCommutative G] [IsMulCommutative G']

/-- The map of period lattices `Λ_ℤ(G) → Λ_ℤ(G')` induced by a continuous homomorphism
`f : G → G'` of commutative Lie groups: the restriction of its Lie map `df`
(`ContinuousMonoidHom.lieMap_mem_periodLattice`). -/
noncomputable def periodLatticeHom (f : G →ₜ* G') : periodLattice I G →+ periodLattice I' G' :=
  ((lieMap (I := I) (I' := I') f).toLinearMap.toAddMonoidHom.comp
    (periodLattice I G).subtype).codRestrict _ fun X ↦ lieMap_mem_periodLattice f X.property

@[simp]
theorem coe_periodLatticeHom_apply (f : G →ₜ* G') (X : periodLattice I G) :
    (periodLatticeHom (I := I) (I' := I') f X : LeftInvariantDerivation I' G') =
      lieMap (I := I) (I' := I') f X :=
  (rfl)

/-- Read in the model vector spaces by `TauCeti.periodLatticeMap`, the map of period lattices
induced by `f` is the differential `df` of `f` at the identity. -/
theorem periodLatticeMap_periodLatticeHom (f : G →ₜ* G') (X : periodLattice I G) :
    periodLatticeMap I' G' (periodLatticeHom (I := I) (I' := I') f X) =
      (f : G →* G').groupLieAlgebraMap I I' (periodLatticeMap I G X) := by
  rw [periodLatticeMap_apply, periodLatticeMap_apply, coe_periodLatticeHom_apply,
    leftInvariantDerivationEquivGroupLieAlgebra_lieMap]

end PeriodLatticeHom

/-! ### The real weight of a circle character -/

/-- The **real weight** `α_χ = (1/i) dχ` of a continuous character `χ : G → Circle`: the Lie map of
`χ` followed by the identification of the Lie algebra of the circle with `ℝ` under which the
abstract exponential of the circle is `Circle.exp`. It is characterized by
`χ (exp X) = Circle.exp (α_χ X)` (`ContinuousMonoidHom.apply_lieExp_eq_circleExp_lieWeight`). -/
def lieWeight (χ : G →ₜ* Circle) : Module.Dual ℝ (LeftInvariantDerivation I G) :=
  circleLieAlgebraEquiv.toLinearMap ∘ₗ (lieMap (I := I) (I' := 𝓡 1) χ).toLinearMap

theorem lieWeight_apply (χ : G →ₜ* Circle) (X : LeftInvariantDerivation I G) :
    lieWeight χ X = circleLieAlgebraEquiv (lieMap (I := I) (I' := 𝓡 1) χ X) :=
  (rfl)

/-- The weight of a circle character vanishes on Lie brackets. -/
@[simp]
theorem lieWeight_lie (χ : G →ₜ* Circle) (X Y : LeftInvariantDerivation I G) :
    lieWeight χ ⁅X, Y⁆ = 0 := by
  rw [lieWeight_apply, LieHom.map_lie, LieModule.IsTrivial.trivial, map_zero]

/-- **Naturality of weights.** The weight of `χ ∘ f` is the weight of `χ` composed with the Lie
map of `f`. -/
theorem lieWeight_comp
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] (χ : G' →ₜ* Circle) (f : G →ₜ* G') :
    lieWeight (I := I) (χ.comp f) =
      lieWeight (I := I') (G := G') χ ∘ₗ (lieMap (I := I) (I' := I') f).toLinearMap := by
  ext X
  rw [lieWeight_apply (I := I), lieMap_comp (I := I) (I' := I') (I'' := 𝓡 1),
    LinearMap.comp_apply, LieHom.coe_toLinearMap, lieWeight_apply (I := I'), LieHom.comp_apply]

/-- **Characters are determined by their weights** on a connected Lie group. -/
theorem lieWeight_injective [PreconnectedSpace G] :
    Function.Injective (lieWeight (I := I) : (G →ₜ* Circle) → _) := by
  intro χ ψ h
  apply lieMap_injective (I := I) (I' := 𝓡 1)
  refine LieHom.coe_injective (funext fun X ↦ circleLieAlgebraEquiv.injective ?_)
  exact LinearMap.congr_fun h X

variable [T2Space G] [BoundarylessManifold I G]

/-- **The defining identity of the real weight**: `χ (exp X) = Circle.exp (α_χ X)`. -/
@[simp]
theorem apply_lieExp_eq_circleExp_lieWeight (χ : G →ₜ* Circle)
    (X : LeftInvariantDerivation I G) :
    χ (lieExp X) = Circle.exp (lieWeight χ X) := by
  rw [map_lieExp (I' := 𝓡 1), lieWeight_apply, ← lieExp_circle,
    LinearEquiv.symm_apply_apply]

/-- **Uniqueness of the real weight.** A real-linear functional `α` with
`χ (exp X) = Circle.exp (α X)` for every `X` is the weight of `χ`. -/
theorem eq_lieWeight {χ : G →ₜ* Circle} {α : Module.Dual ℝ (LeftInvariantDerivation I G)}
    (h : ∀ X, χ (lieExp X) = Circle.exp (α X)) : α = lieWeight χ := by
  ext X
  by_contra hne
  have hc : α X - lieWeight χ X ≠ 0 := sub_ne_zero.2 hne
  -- At `(π / c) • X`, where `c = α X - α_χ X`, the two exponentials differ by `Circle.exp π`.
  have hX := h ((π / (α X - lieWeight χ X)) • X)
  rw [apply_lieExp_eq_circleExp_lieWeight, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
    smul_eq_mul] at hX
  have hπ : Circle.exp π = 1 := by
    rw [show π = π / (α X - lieWeight χ X) * α X - π / (α X - lieWeight χ X) * lieWeight χ X by
      field_simp, Circle.exp_sub, ← hX, div_self']
  exact Circle.exp_pi_ne_one hπ

/-- **The defining identity of the real weight on the tangent-space Lie algebra.** Read on
`𝔤 = T_1 G` through the identification of left-invariant derivations with `T_1 G`, the real weight
of a continuous character `χ : G → S¹` satisfies `χ (exp ξ) = Circle.exp (α_χ ξ)` for the
exponential `TauCeti.mulInvariantExp`. -/
theorem apply_mulInvariantExp_eq_circleExp_lieWeight (χ : G →ₜ* Circle)
    (ξ : GroupLieAlgebra I G) :
    χ (mulInvariantExp (I := I) ξ) = Circle.exp (lieWeight χ
      ((leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm ξ)) := by
  rw [← apply_lieExp_eq_circleExp_lieWeight, lieExp_eq_mulInvariantExp,
    LinearEquiv.apply_symm_apply]

/-- **The real weight on the tangent-space Lie algebra.** A continuous character `χ : G → S¹` has
a real weight on `𝔤 = T_1 G`, read in the model space `E`: some `α ∈ E*` has
`χ (exp ξ) = Circle.exp (α ξ)` for the exponential `TauCeti.mulInvariantExp`
(`ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight` gives it explicitly). -/
theorem exists_apply_mulInvariantExp_eq_circleExp (χ : G →ₜ* Circle) :
    ∃ α : StrongDual ℝ E, ∀ ξ : GroupLieAlgebra I G,
      χ (mulInvariantExp (I := I) ξ) = Circle.exp (α ξ) :=
  ⟨LinearMap.toContinuousLinearMap (lieWeight χ ∘ₗ (leftInvariantDerivationEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint).symm.toLinearMap),
    apply_mulInvariantExp_eq_circleExp_lieWeight χ⟩

/-- **Real weights are integral on periods.** Let `α ∈ E*` be the real weight of a character
`χ : G → S¹`, that is `χ (exp ξ) = Circle.exp (α ξ)`. If `exp (2π ξ) = 1`, then `α ξ` is an
integer. -/
theorem exists_apply_eq_intCast_of_mulInvariantExp_two_pi_smul_eq_one {χ : G →ₜ* Circle}
    {α : StrongDual ℝ E}
    (hα : ∀ ξ : GroupLieAlgebra I G, χ (mulInvariantExp (I := I) ξ) = Circle.exp (α ξ))
    {ξ : GroupLieAlgebra I G} (hξ : mulInvariantExp (I := I) ((2 * π) • ξ) = 1) :
    ∃ m : ℤ, α ξ = m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (by rw [← hα, hξ, map_one])
  -- `α` is linear on the model space `E`, to which `GroupLieAlgebra I G` unfolds.
  have h2π : α ((2 * π) • ξ) = 2 * π * α ξ := α.map_smul (2 * π) ξ
  rw [h2π, mul_comm] at hm
  exact ⟨m, mul_right_cancel₀ (by positivity) hm⟩

omit [T2Space G] [BoundarylessManifold I G] in
/-- The weight of a circle character is invariant under the group adjoint action. -/
@[simp]
theorem lieWeight_Ad (χ : G →ₜ* Circle) (g : G) (X : LeftInvariantDerivation I G) :
    lieWeight χ (Lie.Ad (I := I) g X) = lieWeight χ X := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have h := eq_lieWeight (I := I) (χ := χ)
    (α := (lieWeight χ).comp (Lie.Ad (I := I) g).toLinearEquiv.toLinearMap) (fun Y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
      rw [← apply_lieExp_eq_circleExp_lieWeight, ← Lie.conj_lieExp (I := I) g Y]
      simp only [map_mul, map_inv]
      rw [mul_comm (χ g), mul_inv_cancel_right])
  exact LinearMap.congr_fun h X

/-- The trivial character has weight zero. -/
@[simp]
theorem lieWeight_one : lieWeight (I := I) (1 : G →ₜ* Circle) = 0 :=
  (eq_lieWeight fun X ↦ by rw [LinearMap.zero_apply, Circle.exp_zero]; rfl).symm

/-- **Weights are additive**: the weight of a product of characters is the sum of the weights. -/
@[simp]
theorem lieWeight_mul (χ ψ : G →ₜ* Circle) :
    lieWeight (I := I) (χ * ψ) = lieWeight χ + lieWeight ψ :=
  (eq_lieWeight fun X ↦ by
    rw [mul_apply, apply_lieExp_eq_circleExp_lieWeight, apply_lieExp_eq_circleExp_lieWeight,
      LinearMap.add_apply, Circle.exp_add]).symm

/-- The weight of the inverse character is the negative weight. -/
@[simp]
theorem lieWeight_inv (χ : G →ₜ* Circle) : lieWeight (I := I) χ⁻¹ = -lieWeight χ := by
  rw [eq_neg_iff_add_eq_zero, ← lieWeight_mul, inv_mul_cancel, lieWeight_one]

/-- The weight of a power of a character is the corresponding multiple of its weight. -/
@[simp]
theorem lieWeight_pow (χ : G →ₜ* Circle) (n : ℕ) :
    lieWeight (I := I) (χ ^ n) = n • lieWeight χ := by
  induction n with
  | zero => rw [pow_zero, lieWeight_one, zero_smul]
  | succ n ih => rw [pow_succ, lieWeight_mul, ih, succ_nsmul]

/-- The weight of an integer power of a character is the corresponding multiple of its weight. -/
@[simp]
theorem lieWeight_zpow (χ : G →ₜ* Circle) (n : ℤ) :
    lieWeight (I := I) (χ ^ n) = n • lieWeight χ := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, lieWeight_pow, natCast_zsmul]
  | negSucc n => rw [zpow_negSucc, lieWeight_inv, lieWeight_pow, negSucc_zsmul]

/-- The identity character of the circle has weight one: its weight is the identification of the
Lie algebra of the circle with `ℝ`. -/
@[simp]
theorem lieWeight_id_circle :
    lieWeight (I := 𝓡 1) (ContinuousMonoidHom.id Circle) = circleLieAlgebraEquiv.toLinearMap :=
  (eq_lieWeight fun X ↦ by
    rw [coe_id, id_eq, LinearEquiv.coe_toLinearMap, ← lieExp_circle,
        LinearEquiv.symm_apply_apply]).symm

/-- **The degree of a circle endomorphism is its weight at the generator**: a continuous
endomorphism `f` of the circle is `z ↦ z ^ n` exactly when its weight at the generator of
`Circle.exp` is `n`. -/
theorem lieWeight_circleExpGenerator_eq_intCast_iff (f : Circle →ₜ* Circle) (n : ℤ) :
    lieWeight (I := 𝓡 1) f circleExpGenerator = n ↔ ∀ z, f z = z ^ n := by
  constructor
  · intro hf z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    -- The circle Lie algebra is spanned by the generator, so `α_f(X) = c(X) α_f(∂_θ)`.
    have hX : lieWeight (I := 𝓡 1) f (circleLieAlgebraEquiv.symm t) = t * n := by
      conv_lhs => rw [← circleLieAlgebraEquiv_smul_circleExpGenerator
        (circleLieAlgebraEquiv.symm t)]
      rw [map_smul, smul_eq_mul, hf, LinearEquiv.apply_symm_apply]
    rw [← lieExp_circle, apply_lieExp_eq_circleExp_lieWeight, hX, lieExp_circle,
      ← Circle.exp_zsmul, zsmul_eq_mul, mul_comm]
  · intro hf
    have h : f = ContinuousMonoidHom.id Circle ^ n := ext fun z ↦ by
      rw [hf, ContinuousMonoidHom.zpow_apply, coe_id, id_eq]
    rw [h, lieWeight_zpow, lieWeight_id_circle, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      circleLieAlgebraEquiv_apply_generator, zsmul_one]

/-! ### Real weights of characters of subgroups -/

section Subgroup

variable [IsMulCommutative G]

/-- **Real weights of characters of a subgroup.** Let `S` be a linear subspace of the Lie algebra
`𝔤` of a commutative Lie group whose exponentials lie in a subgroup `K`. Every continuous character
`χ` of `K` is `e^{i ℓ}` on `exp(S)`, for a real-linear functional `ℓ` on `S`: `exp` is a
continuous homomorphism on the commutative group `G`, so `ξ ↦ χ (exp ξ)` is a continuous unitary
character of `S`. -/
theorem exists_linearMap_apply_mulInvariantExp_eq {K : Subgroup G} (χ : K →ₜ* Circle)
    {S : Submodule ℝ E}
    (hS : ∀ ξ ∈ S, mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G) ∈ K) :
    ∃ ℓ : S →ₗ[ℝ] ℝ, ∀ ξ : S, χ ⟨_, hS ξ ξ.property⟩ = Circle.exp (ℓ ξ) := by
  -- `ξ ↦ exp ξ` is a continuous homomorphism from `S` to `K`.
  let e : S → K := fun ξ ↦ ⟨_, hS ξ ξ.property⟩
  have he (ξ η : S) : e (ξ + η) = e ξ * e η := Subtype.ext <| by
    have h := congrArg Additive.toMul (map_add (mulInvariantExpAddMonoidHom I G) (ξ : E) η)
    simp only [mulInvariantExpAddMonoidHom_apply, toMul_ofMul, toMul_add] at h
    -- The coercions of `S` and of `K` commute with `+` and `*` by definition.
    exact h
  have hcont : Continuous e := Continuous.subtype_mk
    ((contMDiff_mulInvariantExp (I := I) (G := G)).continuous.comp continuous_subtypeVal) _
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ψ : AddChar S ℂ :=
    { toFun := fun ξ ↦ (χ (e ξ) : ℂ)
      map_zero_eq_one' := by
        rw [show e 0 = 1 from Subtype.ext (mulInvariantExp_zero (I := I) (G := G)), map_one,
          Circle.coe_one]
      map_add_eq_mul' := fun ξ η ↦ by rw [he, map_mul, Circle.coe_mul] }
  obtain ⟨ℓ, hℓ⟩ := AddChar.exists_eq_exp_mul_I ψ
    (continuous_subtypeVal.comp ((map_continuous χ).comp hcont)) fun ξ ↦ Circle.norm_coe _
  exact ⟨ℓ.toLinearMap, fun ξ ↦ Circle.ext ((hℓ ξ).trans (Circle.coe_exp _).symm)⟩

end Subgroup

/-! ### Characters separating points -/

section Separating

variable {ι : Type*} {χ : ι → G →ₜ* Circle}

variable (I) in
include I in
/-- The weights of characters `χ i` separating the points of `G`, read in the model space, form an
injective linear map `E → ℝ^ι`: if all weights vanish on `ξ`, every `χ i` is trivial on the line
`exp (t ξ)`. -/
private theorem exists_injective_linearMap_apply_mulInvariantExp_eq
    (hinj : Function.Injective fun g i ↦ χ i g) :
    ∃ A : E →ₗ[ℝ] (ι → ℝ), Function.Injective A ∧ ∀ (ξ : GroupLieAlgebra I G) (i : ι),
      χ i (mulInvariantExp (I := I) ξ) = Circle.exp (A ξ i) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  choose α hα using fun i ↦ exists_apply_mulInvariantExp_eq_circleExp (I := I) (χ i)
  refine ⟨LinearMap.pi fun i ↦ (α i).toLinearMap, (injective_iff_map_eq_zero _).2 fun ξ hξ ↦
    forall_mulInvariantExp_smul_eq_one_iff (I := I) (G := G).1 fun t ↦ hinj <| funext fun i ↦ ?_,
    fun ξ i ↦ hα i ξ⟩
  have hi : α i (t • ξ) = 0 := ((α i).map_smul t ξ).trans (by
    rw [show α i ξ = 0 by simpa using congrFun hξ i, smul_zero])
  exact (hα i _).trans ((congrArg _ hi).trans (Circle.exp_zero.trans (map_one (χ i)).symm))

variable (I) in
include I in
/-- **Characters separating the points of a Lie group `G` number at least `dim G`.** -/
theorem finrank_le_card_of_injective [Fintype ι] (hinj : Function.Injective fun g i ↦ χ i g) :
    Module.finrank ℝ E ≤ Fintype.card ι := by
  obtain ⟨A, hA, -⟩ := exists_injective_linearMap_apply_mulInvariantExp_eq I hinj
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hA

variable (I) in
include I in
/-- **At most `dim G` characters separating the points of a Lie group `G` map it bijectively onto
a torus.** If the characters `χ i`, `i ∈ ι`, of a Lie group `G` separate points and
`|ι| ≤ dim G`, then `g ↦ (χ i g)_i` is a bijective continuous homomorphism of `G` onto the torus
`Circle^ι`. Neither compactness nor connectedness of `G` is assumed; for compact `G` the bijection
shows that `G` is connected, see `ContinuousMonoidHom.connectedSpace_of_bijective_pi`. -/
theorem bijective_pi_of_injective_of_card_le [Fintype ι]
    (hinj : Function.Injective fun g i ↦ χ i g)
    (hcard : Fintype.card ι ≤ Module.finrank ℝ E) :
    Function.Bijective fun g i ↦ χ i g := by
  refine ⟨hinj, fun z ↦ ?_⟩
  obtain ⟨A, hA, hχA⟩ := exists_injective_linearMap_apply_mulInvariantExp_eq I hinj
  -- By the dimension count `A` is onto, so the angles of `z` are the weights of some `ξ`.
  obtain ⟨ξ, hξ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fintype_fun_eq_card]
        exact le_antisymm (finrank_le_card_of_injective I hinj) hcard)).1 hA
      fun i ↦ Complex.arg (z i)
  exact ⟨mulInvariantExp (I := I) (ξ : GroupLieAlgebra I G), funext fun i ↦
    (hχA ξ i).trans ((congrArg Circle.exp (congrFun hξ i)).trans (Circle.exp_arg (z i)))⟩

/-- A compact group which characters `ψ i`, `i ∈ ι`, map bijectively onto the torus `Circle^ι` is
connected: the bijection `g ↦ (ψ i g)_i` is a homeomorphism, from a compact space to a Hausdorff
one. The index type `ι` need not be finite. -/
theorem connectedSpace_of_bijective_pi {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    {ψ : ι → K →ₜ* Circle} (hψ : Function.Bijective fun g i ↦ ψ i g) : ConnectedSpace K :=
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hψ)
    (continuous_pi fun i ↦ (ψ i).continuous_toFun)
  e.symm.surjective.connectedSpace e.symm.continuous

end Separating

/-! ### Integrality of weights -/

section Integral

variable [IsMulCommutative G]

/-- **Weights are integral on the kernel of the exponential**: for `exp λ = 1`, the number
`α_χ(λ) / (2π)` is an integer. -/
theorem exists_lieWeight_apply_eq_intCast_mul_of_mem_ker (χ : G →ₜ* Circle)
    {X : LeftInvariantDerivation I G} (hX : X ∈ (lieExpAddMonoidHom (I := I) (G := G)).ker) :
    ∃ n : ℤ, lieWeight χ X = n * (2 * π) := by
  rw [← Circle.exp_eq_one, ← apply_lieExp_eq_circleExp_lieWeight,
    (mem_ker_lieExpAddMonoidHom (I := I)).1 hX, map_one]

/-- **Weights take integer values on the period lattice.** -/
theorem exists_lieWeight_apply_eq_intCast_of_mem_periodLattice (χ : G →ₜ* Circle)
    {X : LeftInvariantDerivation I G} (hX : X ∈ periodLattice I G) :
    ∃ n : ℤ, lieWeight χ X = n := by
  obtain ⟨n, hn⟩ := exists_lieWeight_apply_eq_intCast_mul_of_mem_ker χ
    ((mem_ker_lieExpAddMonoidHom (I := I)).2 (mem_periodLattice.1 hX))
  refine ⟨n, mul_right_cancel₀ two_pi_pos.ne' ?_⟩
  rw [← hn, map_smul, smul_eq_mul, mul_comm]

variable [IsTopologicalGroup G] [PreconnectedSpace G]

/-- The Lie algebra is finite-dimensional; a local instance for this section. -/
local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))

/-- **Every integral functional is a weight.** On a connected commutative Lie group, a real-linear
functional taking integer values on the period lattice is the weight of a continuous character. -/
theorem exists_lieWeight_eq {α : Module.Dual ℝ (LeftInvariantDerivation I G)}
    (hα : ∀ X ∈ periodLattice I G, ∃ n : ℤ, α X = n) :
    ∃ χ : G →ₜ* Circle, lieWeight χ = α := by
  -- `X ↦ Circle.exp (α X)` kills the kernel of the exponential, so it factors through
  -- `𝔤 ⧸ ker(exp) ≃ G`.
  let φ : LeftInvariantDerivation I G →+ Additive Circle :=
    Real.probChar.toAddMonoidHom.comp α.toAddMonoidHom
  have hN : (lieExpAddMonoidHom (I := I) (G := G)).ker ≤ φ.ker := by
    intro X hX
    obtain ⟨n, hn⟩ := hα _ (inv_two_pi_smul_mem_periodLattice_iff.2 hX)
    rw [map_smul, smul_eq_mul] at hn
    have hαX : α X = n * (2 * π) := by
      field_simp at hn
      linarith
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hαX]
    exact Circle.exp_int_mul_two_pi n
  have hφ : Continuous φ :=
    continuous_ofMul.comp (Circle.exp.continuous.comp α.continuous_of_finiteDimensional)
  refine ⟨lieExpLift φ hφ hN, (eq_lieWeight fun X ↦ ?_).symm⟩
  simp [φ, Real.probChar_apply']

/-- **The character lattice is dual to the period lattice.** On a connected commutative Lie group,
the weights of continuous characters are exactly the real-linear functionals taking integer values
on the period lattice. -/
theorem range_lieWeight :
    Set.range (lieWeight (I := I) : (G →ₜ* Circle) → _) =
      {α : Module.Dual ℝ (LeftInvariantDerivation I G) |
        ∀ X ∈ periodLattice I G, ∃ n : ℤ, α X = n} := by
  ext α
  exact ⟨by rintro ⟨χ, rfl⟩ X hX; exact exists_lieWeight_apply_eq_intCast_of_mem_periodLattice χ hX,
    exists_lieWeight_eq⟩

end Integral

end ContinuousMonoidHom
