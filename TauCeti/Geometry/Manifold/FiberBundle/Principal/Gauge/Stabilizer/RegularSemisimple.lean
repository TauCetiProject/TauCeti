/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual

/-!
# The residual stabilizer of a connection on the regular semisimple locus is finite

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, over a connected Hausdorff σ-compact finite-dimensional base without
boundary and of positive dimension, and let `A` be a connection form on `P`. The stabilizer
`Stab(A)` of `A` in the gauge group (`TauCeti.PrincipalBundle.gaugeStabilizer`) contains the
ineffective kernel `I_P` of the gauge action on connections
(`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`), and the parallel sections of the adjoint
bundle with values in the derived algebra `𝔨_ss = [𝔨, 𝔨]` form the space `H⁰_A(𝔨_ss, P)`
(`TauCeti.PrincipalBundle.adDerivedCohomologyZero`), the expected Lie algebra of the residual
stabilizer `Stab(A) / I_P`. This file proves that the residual stabilizer is finite exactly on
the *regular semisimple locus* `H⁰_A(𝔨_ss, P) = 0`:

`I_P` has finite index in `Stab(A)` if and only if `H⁰_A(𝔨_ss, P) = 0`

(`TauCeti.PrincipalBundle.finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_iff`).

**Finiteness on the locus.** Fix a point `x₀` of the total space. Evaluation at `x₀` identifies
`Stab(A)` with the centralizer `Z` in `K` of the holonomies of `A` based at `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`), and the values at
`x₀` of `I_P` form the centralizer `C` of the component stabilizer of `x₀`
(`TauCeti.PrincipalBundle.exists_mem_gaugeIneffectiveKernel_apply_eq_iff`). Both are closed
subgroups of `K`, and `Z` is compact. A one-parameter subgroup `exp(t v)` of `Z` commutes with
every holonomy, so `v` is fixed by the adjoint action of the holonomies
(`TauCeti.Lie.stabilizer_adjointRepresentation_eq_centralizer`), and `v` is the value at `x₀` of a
parallel section `ξ` of the adjoint bundle
(`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv`). On the regular
semisimple locus every parallel section is locally constant
(`TauCeti.PrincipalBundle.ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff`,
`TauCeti.PrincipalBundle.mem_adCenterClosedForms_zero_iff_isLocallyConstant`), so the gauge
transformations `exp(t ξ)` lie in `I_P`, and `exp(t v)` lies in `C`. Hence the Lie algebra of `Z`
is contained in that of `C`, so `C` is open in `Z`
(`TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le`), and an open subgroup of a
compact group has finite index. This is the residual stabilizer `Stab(A) / I_P`, compact with zero
Lie algebra, hence finite.

**The converse.** If `I_P` has finite index in `Stab(A)` and `ξ ∈ H⁰_A(ad P)`, then
`t ↦ exp(t ξ)` is a homomorphism from `ℝ` to `Stab(A)`, and the preimage of `I_P` is a subgroup of
finite index of `ℝ`. Since `ℝ` is divisible, that preimage is all of `ℝ`, so every `exp(t ξ)` lies
in `I_P`, which means that `H⁰_A(𝔨_ss, P) = 0`
(`TauCeti.PrincipalBundle.adDerivedCohomologyZero_eq_bot_iff`). This direction uses neither the
connectedness of the base nor any topology on the gauge group.

The residual stabilizer need not be trivial on the locus. For `K = SO(3)`, which is connected with
trivial centre, `I_P` is trivial; a flat connection whose holonomy is the group of diagonal sign
matrices has no nonzero holonomy-invariant vector in `𝔰𝔬(3) ≅ ℝ³`, so it lies on the locus, while
its stabilizer is the centralizer of that group, the group itself, of order four.

## Main results

All in the namespace `TauCeti.PrincipalBundle`.

* `finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer`: on the regular semisimple
  locus `H⁰_A(𝔨_ss, P) = 0`, the ineffective kernel has finite index in the stabilizer.
* `adDerivedCohomologyZero_eq_bot_of_finiteIndex`: conversely, if the ineffective kernel has
  finite index in the stabilizer, then `H⁰_A(𝔨_ss, P) = 0`.
* `finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_iff`: the residual stabilizer
  `Stab(A) / I_P` is finite exactly on the regular semisimple locus.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 and Theorem 2.33,
  p. 13 (the stabilizer of a connection and the regular part of the moduli space).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ EG] [IG.Boundaryless] [CompactSpace G] [T2Space G]
  [Nontrivial EB] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)

/-! ### The converse: finiteness forces the regular semisimple locus -/

/-- **A finite residual stabilizer forces the regular semisimple locus**: if the ineffective kernel
`I_P` has finite index in the stabilizer `Stab(A)`, then `H⁰_A(𝔨_ss, P) = 0`. For a parallel
section `ξ` of the adjoint bundle, `t ↦ exp(t ξ)` is a homomorphism from `ℝ` to `Stab(A)`; the
preimage of `I_P` has finite index in the divisible group `ℝ`, so it is all of `ℝ`. -/
theorem adDerivedCohomologyZero_eq_bot_of_finiteIndex
    [((gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)).FiniteIndex] :
    adDerivedCohomologyZero hβ hA = ⊥ := by
  refine (adDerivedCohomologyZero_eq_bot_iff hβ hA).2 fun ξ hS ↦ ?_
  set f := (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)
  have hξ := mem_adTensorialForms.1 ξ.property
  -- The gauge transformations `exp(t ξ)` form a one-parameter subgroup of `Stab(A)`.
  let φ : Multiplicative ℝ →* gaugeStabilizer A :=
    { toFun := fun t ↦ ⟨⟨fun x ↦ mulInvariantExp (I := IG) (G := G)
          (t.toAdd • f.val x 0 : GroupLieAlgebra IG G),
          mulInvariantExp_mem_gaugeGroup (hξ.smul t.toAdd)⟩, hS t.toAdd⟩
      map_one' := Subtype.ext <| Subtype.ext <| funext fun _ ↦ by
        simp only [toAdd_one, zero_smul]
        exact mulInvariantExp_zero
      map_mul' := fun s t ↦ Subtype.ext <| Subtype.ext <| funext fun _ ↦
        mulInvariantExp_add_smul (I := IG) _ s.toAdd t.toAdd }
  -- The preimage of `I_P` is a normal subgroup of finite index `n` of `ℝ`, so it contains
  -- `n • (t / n) = t` for every `t`.
  let H := ((gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)).comap φ
  have hn : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero)
  intro t
  have ht := H.pow_index_mem (Multiplicative.ofAdd (t / H.index))
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ t hn] at ht
  exact Subgroup.mem_subgroupOf.1 ht

/-! ### Finiteness on the regular semisimple locus -/

variable [PreconnectedSpace B] [IB.Boundaryless]

/-- **On the regular semisimple locus the one-parameter subgroups of the centralizer of the
holonomy are values of the ineffective kernel.** If `exp(t v)` commutes with every holonomy of `A`
based at `x₀`, then `v` is the value at `x₀` of a parallel section `ξ` of the adjoint bundle; when
`H⁰_A(𝔨_ss, P) = 0` this section is locally constant, so every `exp(t ξ)` lies in the ineffective
kernel, and `exp(t v)` centralizes the component stabilizer of `x₀`. -/
private theorem mulInvariantExp_smul_mem_centralizer_componentStabilizer [ContinuousMul G]
    (h : adDerivedCohomologyZero hβ hA = ⊥) {x₀ : ManifoldTotalSpace G P}
    {v : GroupLieAlgebra IG G}
    (hv : ∀ t : ℝ, mulInvariantExp (I := IG) (t • v) ∈
      Subgroup.centralizer (holonomySet A x₀)) (t : ℝ) :
    mulInvariantExp (I := IG) (t • v) ∈ Subgroup.centralizer (componentStabilizer G x₀) := by
  -- `v` is fixed by the adjoint action of every holonomy based at `x₀`.
  have hinv : v ∈ holonomyInvariants A x₀ := mem_holonomyInvariants.2 fun g hg ↦ by
    have hgv : g ∈ (Lie.adjointRepresentation ℝ IG G).stabilizer v := by
      rw [Lie.stabilizer_adjointRepresentation_eq_centralizer]
      rintro _ ⟨s, rfl⟩
      exact (Subgroup.mem_centralizer_iff.1 (hv s) g hg).symm
    rwa [Representation.mem_stabilizer, Lie.adjointRepresentation_apply] at hgv
  -- So `v` is the value at `x₀` of a parallel section, which is locally constant.
  rw [← hA.range_evalKerAdCovariantDeriv hβ x₀] at hinv
  obtain ⟨ξ, rfl⟩ := hinv
  have hξ := mem_adTensorialForms.1 (ξ : adTensorialForms G P IB IG 0).property
  have hlc := mem_adCenterClosedForms_zero_iff_isLocallyConstant.1
    (((ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff hβ hA).2 h).le ξ.property)
  -- Hence `exp(t ξ)` lies in the ineffective kernel, with value `exp(t v)` at `x₀`.
  exact exists_mem_gaugeIneffectiveKernel_apply_eq_iff.1
    ⟨_, (forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant hξ).2 hlc t,
      by rw [evalKerAdCovariantDeriv_apply]; rfl⟩

/-- **The residual stabilizer is finite on the regular semisimple locus**: if
`H⁰_A(𝔨_ss, P) = 0`, the ineffective kernel `I_P` has finite index in the stabilizer `Stab(A)` of
`A`. Through evaluation at a point `x₀`, `Stab(A)` is the centralizer `Z` of the holonomy and the
values of `I_P` form a closed subgroup `C` of `Z` with the same Lie algebra, so `C` is open in the
compact group `Z`. -/
theorem finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer
    (h : adDerivedCohomologyZero hβ hA = ⊥) :
    ((gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)).FiniteIndex := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with hP | ⟨⟨x₀⟩⟩
  · -- Over an empty total space the gauge group is trivial.
    have : Subsingleton (gaugeStabilizer A) :=
      ⟨fun u v ↦ Subtype.ext <| Subtype.ext <| Subsingleton.elim _ _⟩
    infer_instance
  set Z := Subgroup.centralizer (holonomySet A x₀)
  set C := Subgroup.centralizer (componentStabilizer G x₀ : Set G)
  have hZ : IsClosed (Z : Set G) := Set.isClosed_centralizer _
  have hC : IsClosed (C : Set G) := Set.isClosed_centralizer _
  -- The Lie algebra of `Z` lies in that of `C`, so `C` is open in the compact group `Z`.
  have hle : Lie.lieSubalgebraOfSubgroup (I := IG) Z ≤ Lie.lieSubalgebraOfSubgroup (I := IG) C :=
    Lie.lieSubalgebraOfSubgroup_le_iff.2 fun X hX ↦
      Lie.mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ by
        simp only [lieExp_eq_mulInvariantExp, map_smul] at hX ⊢
        exact mulInvariantExp_smul_mem_centralizer_componentStabilizer hβ hA h hX t
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  have := (C.subgroupOf Z).quotient_finite_of_isOpen
    (Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le hC hZ hle)
  have : (C.subgroupOf Z).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- Through evaluation at `x₀`, the preimage of `C` in `Stab(A)` lies in `I_P`.
  refine Subgroup.finiteIndex_of_le (H := (C.subgroupOf Z).comap
    (hA.gaugeStabilizerEquivCentralizer x₀).toMonoidHom) fun u hu ↦ ?_
  rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
    IsConnectionForm.gaugeStabilizerEquivCentralizer_apply] at hu
  obtain ⟨w, hw, hwu⟩ :=
    (exists_mem_gaugeIneffectiveKernel_apply_eq_iff (IB := IB) (IG := IG)).2 hu
  rw [Subgroup.mem_subgroupOf, ← hA.eq_of_mem_gaugeStabilizer_of_apply_eq
    (gaugeIneffectiveKernel_le_gaugeStabilizer hA hw) u.property hwu]
  exact hw

/-- **The residual stabilizer is finite exactly on the regular semisimple locus**: the ineffective
kernel `I_P` has finite index in the stabilizer `Stab(A)` of `A` if and only if
`H⁰_A(𝔨_ss, P) = 0`. -/
theorem finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_iff :
    ((gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)).FiniteIndex ↔
      adDerivedCohomologyZero hβ hA = ⊥ :=
  ⟨fun _ ↦ adDerivedCohomologyZero_eq_bot_of_finiteIndex hβ hA,
    finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer hβ hA⟩

end TauCeti.PrincipalBundle
