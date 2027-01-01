/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Analysis.LocallyConvex.SeparatingDual

/-!
# The period lattice in the tangent space of a compact commutative Lie group

For a commutative Lie group `G` modelled on a finite-dimensional real space `E`, the
tangent-space exponential `mulInvariantExp : E → G` is a homomorphism
(`TauCeti.mulInvariantExpAddMonoidHom`). It is the exponential `lieExpAddMonoidHom` of
left-invariant derivations, read through the identification of left-invariant derivations with the
tangent space at the identity. So its kernel `Λ` is discrete, and when `G` is compact `Λ` is a full
`ℤ`-lattice in `E` (`TauCeti.isZLattice_ker_mulInvariantExpAddMonoidHom`). When `G` is connected
(compact or not), `E ⧸ Λ ≃ G` as topological groups
(`TauCeti.mulInvariantExpQuotientKerContinuousAddEquiv`).

Stated on `E` rather than on left-invariant derivations, this is the form in which the lattice of
a complex torus `E ⧸ Λ` is attached to a compact connected commutative complex Lie group.

## Main results

* `TauCeti.mulInvariantExpAddMonoidHom`: `mulInvariantExp` as a homomorphism `E →+ Additive G`.
* `TauCeti.mulInvariantExp_sum_zsmul_eq_one`: `mulInvariantExp` kills integer combinations of
  vectors in its kernel.
* `TauCeti.compactSpace_of_span_eq_top_of_mulInvariantExp_eq_one`: a commutative Lie group whose
  elements are exponentials, with a spanning family of periods, is compact.
* `TauCeti.compactSpace_of_dual_of_mulInvariantExp_two_pi_smul_eq_one`: the same, with periods
  `2π Rᵢ` for vectors `Rᵢ` dual to a basis of the continuous dual.
* `TauCeti.discreteTopology_ker_mulInvariantExpAddMonoidHom`: its kernel is discrete.
* `TauCeti.isZLattice_ker_mulInvariantExpAddMonoidHom`: for compact `G` its kernel is a full
  lattice.
* `TauCeti.mulInvariantExp_surjective`: for preconnected `G` every element is an exponential.
* `TauCeti.mulInvariantExpQuotientKerContinuousAddEquiv`: for preconnected `G`,
  `E ⧸ ker ≃ₜ+ Additive G`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter I, § 3 (The Exponential Map), Theorem (3.6).
-/

public section

noncomputable section

namespace TauCeti

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  [IsMulCommutative G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (I G) in
/-- The tangent-space exponential `mulInvariantExp : E → G` of a commutative Lie group, as a
homomorphism to `G` written additively: the exponential `lieExpAddMonoidHom` of left-invariant
derivations, read through `leftInvariantDerivationLinearIsometryEquivModelVectorSpace`. -/
def mulInvariantExpAddMonoidHom : E →+ Additive G :=
  (lieExpAddMonoidHom (I := I) (G := G)).comp
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I) (G := G)).symm.toLinearEquiv.toAddMonoidHom

@[simp]
theorem mulInvariantExpAddMonoidHom_apply (v : E) :
    mulInvariantExpAddMonoidHom I G v =
      Additive.ofMul (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) := by
  -- The round-trip simp lemmas are stated for tangent vectors at `1`; instantiate them at
  -- `v : E` so that simp can match them.
  simp [mulInvariantExpAddMonoidHom, lieExp_eq_mulInvariantExp,
    LeftInvariantDerivation.evalAt_one_tangentToLeftInvariantDerivation (I := I) (G := G) v,
    pointDerivationEquivTangentSpace_tangentToPointDerivation (I := I) (1 : G) _ v]

/-- `mulInvariantExpAddMonoidHom` is `mulInvariantExp`, viewed as a map into `Additive G`. -/
theorem coe_mulInvariantExpAddMonoidHom :
    ⇑(mulInvariantExpAddMonoidHom I G) =
      Additive.ofMul ∘ fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) :=
  funext mulInvariantExpAddMonoidHom_apply

/-- Membership in the kernel `Λ` of `mulInvariantExp`. -/
theorem mem_ker_mulInvariantExpAddMonoidHom {v : E} :
    v ∈ (mulInvariantExpAddMonoidHom I G).ker ↔
      mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) = 1 := by
  -- Not a `simp` lemma: `simp` already proves it from `AddMonoidHom.mem_ker`,
  -- `mulInvariantExpAddMonoidHom_apply` and `ofMul_eq_zero`.
  rw [AddMonoidHom.mem_ker, mulInvariantExpAddMonoidHom_apply, ofMul_eq_zero]

/-- `mulInvariantExp` kills integer combinations of vectors that it sends to `1`, such as
periods. -/
theorem mulInvariantExp_sum_zsmul_eq_one {ι : Type*} (s : Finset ι) {v : ι → E}
    (hv : ∀ i ∈ s, mulInvariantExp (I := I) (G := G) (v i : GroupLieAlgebra I G) = 1)
    (k : ι → ℤ) :
    mulInvariantExp (I := I) (G := G) (∑ i ∈ s, k i • v i : GroupLieAlgebra I G) = 1 :=
  mem_ker_mulInvariantExpAddMonoidHom.1 <| AddSubgroup.sum_mem _ fun i hi ↦
    AddSubgroup.zsmul_mem _ (mem_ker_mulInvariantExpAddMonoidHom.2 (hv i hi)) _

/-- `mulInvariantExp` is continuous. -/
@[fun_prop]
theorem continuous_mulInvariantExpAddMonoidHom :
    Continuous (mulInvariantExpAddMonoidHom I G) :=
  continuous_lieExpAddMonoidHom.comp
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)).symm.continuous

/-- **A commutative Lie group swept out by the exponentials of a spanning family of periods is
compact.** If every element of `G` is an exponential and vectors `v i` spanning `E` satisfy
`exp (v i) = 1`, then `G` is the image of the box `[0, 1]ⁿ` under `θ ↦ exp (∑ᵢ θᵢ vᵢ)`. -/
theorem compactSpace_of_span_eq_top_of_mulInvariantExp_eq_one {ι : Type*} [Finite ι] {v : ι → E}
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G) = g)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hv : ∀ i, mulInvariantExp (I := I) (G := G) (v i : GroupLieAlgebra I G) = 1) :
    CompactSpace G := by
  have := Fintype.ofFinite ι
  have hc : Continuous fun θ : ι → ℝ ↦ (mulInvariantExpAddMonoidHom I G (∑ i, θ i • v i)).toMul :=
    continuous_toMul.comp (continuous_mulInvariantExpAddMonoidHom.comp (by fun_prop))
  refine ⟨((isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    hc).of_isClosed_subset isClosed_univ fun g _ ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := hexp g
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan.symm ▸ Submodule.mem_top : ξ ∈ Submodule.span ℝ (Set.range v))
  -- Reduce the coefficients of `ξ` modulo `1`; the integer parts are periods.
  have hξ : ξ = ∑ i, Int.fract (a i) • v i + ∑ i, ⌊a i⌋ • v i := by
    rw [← ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, Int.fract_add_floor]
  have hk : ∑ i, ⌊a i⌋ • v i ∈ (mulInvariantExpAddMonoidHom I G).ker :=
    AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (mem_ker_mulInvariantExpAddMonoidHom.2 (hv i)) _
  refine ⟨fun i ↦ Int.fract (a i), fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [← toMul_ofMul (mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G)),
    ← mulInvariantExpAddMonoidHom_apply, hξ, map_add, AddMonoidHom.mem_ker.1 hk, add_zero]

/-- **A commutative Lie group swept out by exponentials, with periods `2π Rᵢ` for vectors `Rᵢ` dual
to a basis of the continuous dual, is compact.** The `Rᵢ` form a basis of `E`
(`Module.Basis.dualBases_of_dual`), so the periods `2π Rᵢ` span `E`. -/
theorem compactSpace_of_dual_of_mulInvariantExp_two_pi_smul_eq_one {ι : Type*} [Finite ι]
    [DecidableEq ι] (B : Module.Basis ι ℝ (StrongDual ℝ E)) {R : ι → E}
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) (ξ : GroupLieAlgebra I G) = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i,
      mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : GroupLieAlgebra I G) = 1) :
    CompactSpace G :=
  compactSpace_of_span_eq_top_of_mulInvariantExp_eq_one hexp (v := fun i ↦ (2 * Real.pi) • R i)
    (by rw [← Set.smul_set_range, Submodule.span_smul_eq_of_isUnit _ _ Real.two_pi_pos.ne'.isUnit,
      ← (B.dualBases_of_dual hRB).basis.span_eq, Module.DualBases.coe_basis]) hper

/-- The kernel of `mulInvariantExp` is the pullback of the kernel of `lieExpAddMonoidHom` along
the identification of `E` with left-invariant derivations. -/
private theorem toIntSubmodule_ker_mulInvariantExpAddMonoidHom :
    (mulInvariantExpAddMonoidHom I G).ker.toIntSubmodule =
      ZLattice.comap ℝ (lieExpLattice (I := I) (G := G))
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I)
          (G := G)).symm.toContinuousLinearEquiv.toLinearMap := by
  apply Submodule.toAddSubgroup_injective
  ext v
  simp [mulInvariantExpAddMonoidHom]

/-- **The kernel of `mulInvariantExp` is discrete.** -/
instance discreteTopology_ker_mulInvariantExpAddMonoidHom :
    DiscreteTopology (mulInvariantExpAddMonoidHom I G).ker := by
  have : DiscreteTopology (mulInvariantExpAddMonoidHom I G).ker.toIntSubmodule := by
    rw [toIntSubmodule_ker_mulInvariantExpAddMonoidHom]
    infer_instance
  rw [← AddSubgroup.toIntSubmodule_toAddSubgroup (mulInvariantExpAddMonoidHom I G).ker]
  infer_instance

variable [IsTopologicalGroup G]

/-- `mulInvariantExp` is an open map. -/
theorem isOpenMap_mulInvariantExpAddMonoidHom : IsOpenMap (mulInvariantExpAddMonoidHom I G) := by
  exact isOpenMap_lieExpAddMonoidHom.comp
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I)
      (G := G)).symm.toHomeomorph.isOpenMap

section Compact

variable [CompactSpace G]

/-- **The kernel of the exponential of a compact commutative Lie group is a full lattice in the
tangent space at the identity.** -/
instance isZLattice_ker_mulInvariantExpAddMonoidHom :
    IsZLattice ℝ (mulInvariantExpAddMonoidHom I G).ker.toIntSubmodule where
  span_top := by
    rw [toIntSubmodule_ker_mulInvariantExpAddMonoidHom]
    exact IsZLattice.span_top

end Compact

section Connected

variable [PreconnectedSpace G]

omit [IsTopologicalGroup G] in
/-- `mulInvariantExp` of a preconnected commutative Lie group is surjective. -/
theorem mulInvariantExpAddMonoidHom_surjective :
    Function.Surjective (mulInvariantExpAddMonoidHom I G) := by
  exact (lieExpAddMonoidHom_surjective_of_preconnectedSpace (I := I) (G := G)).comp
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)).symm.surjective

omit [IsTopologicalGroup G] in
/-- Every element of a preconnected commutative Lie group is an exponential `mulInvariantExp ξ`. -/
theorem mulInvariantExp_surjective :
    Function.Surjective (mulInvariantExp (I := I) (G := G) : E → G) := fun g ↦ by
  obtain ⟨ξ, hξ⟩ := mulInvariantExpAddMonoidHom_surjective (I := I) (G := G) (Additive.ofMul g)
  rw [mulInvariantExpAddMonoidHom_apply, Additive.ofMul.injective.eq_iff] at hξ
  exact ⟨ξ, hξ⟩

/-- **A preconnected commutative Lie group is the quotient of its tangent space at the identity by
the kernel of the exponential**, as topological groups. -/
def mulInvariantExpQuotientKerContinuousAddEquiv :
    (E ⧸ (mulInvariantExpAddMonoidHom I G).ker) ≃ₜ+ Additive G :=
  ContinuousAddEquiv.quotientKerEquivOfSurjective _
    ((isOpenMap_mulInvariantExpAddMonoidHom (I := I) (G := G)).isStrictMap
      (continuous_mulInvariantExpAddMonoidHom (I := I) (G := G)))
    mulInvariantExpAddMonoidHom_surjective

@[simp]
theorem mulInvariantExpQuotientKerContinuousAddEquiv_mk (v : E) :
    mulInvariantExpQuotientKerContinuousAddEquiv (I := I) (G := G) (QuotientAddGroup.mk v) =
      Additive.ofMul (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) := by
  rw [mulInvariantExpQuotientKerContinuousAddEquiv,
    ContinuousAddEquiv.quotientKerEquivOfSurjective_apply_mk, mulInvariantExpAddMonoidHom_apply]

@[simp]
theorem mulInvariantExpQuotientKerContinuousAddEquiv_symm_apply (v : E) :
    (mulInvariantExpQuotientKerContinuousAddEquiv (I := I) (G := G)).symm
      (Additive.ofMul (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G))) =
      QuotientAddGroup.mk v := by
  rw [← mulInvariantExpQuotientKerContinuousAddEquiv_mk, ContinuousAddEquiv.symm_apply_apply]

end Connected

end TauCeti
