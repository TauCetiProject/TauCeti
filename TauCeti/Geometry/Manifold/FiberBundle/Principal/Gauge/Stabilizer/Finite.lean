/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.FiniteIndex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer

/-!
# Finiteness of the residual stabilizer of a connection

Assume the base is Hausdorff and σ-compact, both models are boundaryless, and the group model
is finite-dimensional.

Let `P → B` be a smooth principal `K`-bundle over a connected finite-dimensional base of positive
dimension, whose structure group `K` is a compact Lie group, possibly disconnected, with Lie
algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, and let `A` be a connection form on `P`. The stabilizer `Stab(A)` of `A`
in the gauge group (`TauCeti.PrincipalBundle.gaugeStabilizer`) contains the ineffective kernel
`I_P` of the gauge action on connections (`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`), and
the *residual stabilizer* is the quotient `Stab(A) / I_P`. This file proves that

`Stab(A) / I_P` is finite `↔ H⁰_A(𝔨_ss, P) = 0`

(`TauCeti.PrincipalBundle.IsConnectionForm.finite_quotient_gaugeIneffectiveKernel_iff`), where
`H⁰_A(𝔨_ss, P)` is the space of parallel sections of `P ×_Ad 𝔨_ss`
(`TauCeti.PrincipalBundle.adDerivedCohomologyZero`). So on the regular semisimple locus, where
these sections vanish, the residual stabilizer is a finite group, and only there. For an abelian
`𝔨`, for instance for a torus, every connection lies in this locus
(`TauCeti.PrincipalBundle.IsConnectionForm.finite_quotient_gaugeIneffectiveKernel_of_isLieAbelian`).

**Reading both groups in `K`.** Fix a point `x₀` of the total space. Evaluation at `x₀` is an
isomorphism of `Stab(A)` onto the centralizer `C_K(Hol)` of the holonomies of `A` based at `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`), and of `I_P` onto
the centralizer `C_K(S)` of the component stabilizer `S` of `x₀`
(`TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`). An element of `Stab(A)` lies in
`I_P` exactly when its value at `x₀` lies in `C_K(S)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeIneffectiveKernel_iff_apply_mem_centralizer`),
so `Stab(A) / I_P` is finite exactly when `C_K(Hol) / (C_K(S) ∩ C_K(Hol))` is.

**The Lie algebras.** Both centralizers are closed in the compact group `K`, so by the
closed-subgroup theorem the quotient is finite exactly when `Lie(C_K(Hol)) ⊆ Lie(C_K(S))`
(`TauCeti.Lie.finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le`). An element `v` of `𝔨`
generates a one-parameter subgroup of `C_K(Hol)` exactly when it is fixed by the adjoint action of
the holonomies (`TauCeti.Lie.stabilizer_adjointRepresentation_eq_centralizer`), that is, when it is
the value at `x₀` of a parallel section `ξ` of the adjoint bundle
(`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv`), and then the gauge
transformations `exp(t ξ)` fix `A`. The inclusion of Lie algebras therefore says that every such
one-parameter group `exp(t ξ)` lies in `I_P`, which is the characterization
`TauCeti.PrincipalBundle.adDerivedCohomologyZero_eq_bot_iff` of `H⁰_A(𝔨_ss, P) = 0`
(`TauCeti.PrincipalBundle.IsConnectionForm.lieSubalgebraOfSubgroup_centralizer_holonomySet_le_iff`).

## Main results

All declarations are in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`.

* `mem_gaugeIneffectiveKernel_iff_apply_mem_centralizer`: an element of `Stab(A)` lies in `I_P`
  exactly when its value at `x₀` centralizes the component stabilizer of `x₀`.
* `lieSubalgebraOfSubgroup_centralizer_holonomySet_le_iff`: `Lie(C_K(Hol)) ⊆ Lie(C_K(S))` exactly
  when `H⁰_A(𝔨_ss, P) = 0`.
* `finite_quotient_gaugeIneffectiveKernel_iff`: `Stab(A) / I_P` is finite exactly when
  `H⁰_A(𝔨_ss, P) = 0`.
* `finite_quotient_gaugeIneffectiveKernel_of_isLieAbelian`: for an abelian Lie algebra
  `Stab(A) / I_P` is always finite.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the stabilizer of a
  connection as the centralizer of its holonomy, with Lie algebra `H⁰_A(ad P)`).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group and
  their Lie algebras).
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
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EG]
  [FiniteDimensional ℝ EB] [Nontrivial EB] [T2Space B] [SigmaCompactSpace B] [PreconnectedSpace B]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace IsConnectionForm

/-- **An element of the stabilizer of a connection lies in the ineffective kernel exactly when its
value at one point centralizes the component stabilizer of that point.** Values of the
ineffective kernel at `x₀` always do
(`TauCeti.PrincipalBundle.apply_mem_centralizer_componentStabilizer_of_mem_gaugeIneffectiveKernel`).
Conversely, every element of that centralizer is the value at `x₀` of an element of the
ineffective kernel, which fixes `A`, and elements of the stabilizer of `A` are determined by their
value at `x₀` (`TauCeti.PrincipalBundle.IsConnectionForm.eq_of_mem_gaugeStabilizer_of_apply_eq`). -/
theorem mem_gaugeIneffectiveKernel_iff_apply_mem_centralizer (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) (x₀ : ManifoldTotalSpace G P) :
    haveI : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
    u ∈ gaugeIneffectiveKernel G P IB IG ↔
      (u : ManifoldTotalSpace G P → G) x₀ ∈
        Subgroup.centralizer (componentStabilizer G x₀ : Set G) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  refine ⟨fun h ↦ apply_mem_centralizer_componentStabilizer_of_mem_gaugeIneffectiveKernel h x₀,
    fun h ↦ ?_⟩
  obtain ⟨v, hv, hvu⟩ := (exists_mem_gaugeIneffectiveKernel_apply_eq_iff (IB := IB) (IG := IG)).2 h
  exact hA.eq_of_mem_gaugeStabilizer_of_apply_eq (gaugeIneffectiveKernel_le_gaugeStabilizer hA hv)
    hu hvu ▸ hv

variable [IB.Boundaryless] [IG.Boundaryless] [CompactSpace G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **The Lie algebra of the centralizer of the holonomy lies in that of the centralizer of the
component stabilizer exactly when `H⁰_A(𝔨_ss, P) = 0`.** Through evaluation at `x₀`, the two
centralizers are the stabilizer of `A` and the ineffective kernel, and their one-parameter
subgroups are the gauge transformations `exp(t ξ)` for the parallel sections `ξ` of the adjoint
bundle and for those in `H⁰(B; 𝔷_P)` respectively. -/
theorem lieSubalgebraOfSubgroup_centralizer_holonomySet_le_iff (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) :
    haveI : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    Lie.lieSubalgebraOfSubgroup (I := IG) (Subgroup.centralizer (holonomySet A x₀)) ≤
        Lie.lieSubalgebraOfSubgroup (I := IG)
          (Subgroup.centralizer (componentStabilizer G x₀ : Set G)) ↔
      adDerivedCohomologyZero hβ hA = ⊥ := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  -- `e` identifies the left-invariant derivations with the tangent Lie algebra at `1`.
  set e := leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hexp (X : LeftInvariantDerivation IG G) (t : ℝ) :
      lieExp (I := IG) (t • X) = mulInvariantExp (I := IG) (t • e X) := by
    rw [lieExp_eq_mulInvariantExp, map_smul]
  have hS : IsClosed (Subgroup.centralizer (holonomySet A x₀) : Set G) :=
    Set.isClosed_centralizer _
  have hC : IsClosed (Subgroup.centralizer (componentStabilizer G x₀ : Set G) : Set G) :=
    Set.isClosed_centralizer _
  refine Iff.trans ?_ (adDerivedCohomologyZero_eq_bot_iff hβ hA).symm
  constructor
  · intro h ξ hξ t
    -- The value `ξ(x₀)` generates a one-parameter subgroup of the centralizer of the holonomy,
    -- hence of the centralizer of the component stabilizer.
    set v : GroupLieAlgebra IG G :=
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0
    have hmem : e.symm v ∈
        Lie.lieSubalgebraOfSubgroup (I := IG) (Subgroup.centralizer (holonomySet A x₀)) :=
      Lie.mem_lieSubalgebraOfSubgroup_of_forall fun s ↦ by
        have hs : mulInvariantExp (I := IG) (s • v) ∈ (evalGaugeStabilizer A x₀).range :=
          ⟨⟨_, hξ s⟩, evalGaugeStabilizer_apply _ _ _⟩
        rw [hexp, e.apply_symm_apply]
        exact hA.range_evalGaugeStabilizer x₀ ▸ hs
    have hC' := (Lie.mem_lieSubalgebraOfSubgroup hC).1 (h hmem) t
    rw [hexp, e.apply_symm_apply] at hC'
    exact (hA.mem_gaugeIneffectiveKernel_iff_apply_mem_centralizer (hξ t) x₀).2 hC'
  · intro h X hX
    rw [Lie.mem_lieSubalgebraOfSubgroup hS] at hX
    have hX' (t : ℝ) : mulInvariantExp (I := IG) (t • e X) ∈
        Subgroup.centralizer (holonomySet A x₀) := hexp X t ▸ hX t
    -- `e X` is fixed by the adjoint action of the holonomy, so it is the value of a parallel
    -- section `ξ`, whose gauge transformations `exp(t ξ)` fix `A`.
    have hinv : e X ∈ holonomyInvariants A x₀ := mem_holonomyInvariants.2 fun g hg ↦ by
      rw [← Lie.adjointRepresentation_apply (𝕜 := ℝ), ← Representation.mem_stabilizer,
        Lie.stabilizer_adjointRepresentation_eq_centralizer, Subgroup.mem_centralizer_iff]
      rintro _ ⟨t, rfl⟩
      exact (Subgroup.mem_centralizer_iff.1 (hX' t) g hg).symm
    obtain ⟨ξ, hξ⟩ := LinearMap.mem_range.1 ((hA.range_evalKerAdCovariantDeriv hβ x₀).symm ▸ hinv)
    have hstab := (hA.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv
      hβ ξ).2 ξ.property
    refine (Lie.mem_lieSubalgebraOfSubgroup hC).2 fun t ↦ ?_
    rw [hexp, ← hξ, evalKerAdCovariantDeriv_apply]
    exact apply_mem_centralizer_componentStabilizer_of_mem_gaugeIneffectiveKernel
      (h _ hstab t) x₀

/-- **The residual stabilizer `Stab(A) / I_P` of a connection is finite exactly when
`H⁰_A(𝔨_ss, P) = 0`**, for a compact structure group over a connected Hausdorff σ-compact
finite-dimensional base of positive dimension without boundary. Evaluation at a point identifies
the quotient with that of the centralizer of the holonomy by the centralizer of the component
stabilizer, two closed subgroups of the compact group `K`, and such a quotient is finite exactly
when the Lie algebra of the first lies in that of the second
(`TauCeti.Lie.finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le`). -/
theorem finite_quotient_gaugeIneffectiveKernel_iff (hA : IsConnectionForm A) :
    Finite (gaugeStabilizer A ⧸
        (gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)) ↔
      adDerivedCohomologyZero hβ hA = ⊥ := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with hP | ⟨⟨x₀⟩⟩
  · -- Over an empty total space the gauge group is trivial and both sides hold.
    have : Subsingleton (gaugeGroup G P IB IG) := ⟨fun _ _ ↦ Subtype.ext (funext isEmptyElim)⟩
    refine iff_of_true inferInstance ((adDerivedCohomologyZero_eq_bot_iff hβ hA).2 fun _ _ _ ↦ ?_)
    convert (gaugeIneffectiveKernel G P IB IG).one_mem
  -- Evaluation at `x₀` carries `Stab(A)` onto `C_K(Hol)` and `I_P` onto `C_K(S)`.
  set φ := hA.gaugeStabilizerEquivCentralizer x₀
  have hcomap : (gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A) =
      ((Subgroup.centralizer (componentStabilizer G x₀ : Set G)).subgroupOf
        (Subgroup.centralizer (holonomySet A x₀))).comap φ.toMonoidHom := by
    ext u
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      MulEquiv.coe_toMonoidHom, gaugeStabilizerEquivCentralizer_apply,
      hA.mem_gaugeIneffectiveKernel_iff_apply_mem_centralizer u.property x₀]
  have hS : IsClosed (Subgroup.centralizer (holonomySet A x₀) : Set G) :=
    Set.isClosed_centralizer _
  rw [← Subgroup.index_ne_zero_iff_finite, hcomap,
    Subgroup.index_comap_of_surjective _ φ.surjective, Subgroup.index_ne_zero_iff_finite,
    Lie.finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le (I := IG)
      (Set.isClosed_centralizer _) hS.isCompact]
  exact hA.lieSubalgebraOfSubgroup_centralizer_holonomySet_le_iff hβ x₀

/-- **For an abelian Lie algebra the residual stabilizer of every connection is finite**, for a
compact structure group such as a torus over a connected Hausdorff σ-compact finite-dimensional
base of positive dimension without boundary: then `𝔨_ss = 0`, so `H⁰_A(𝔨_ss, P) = 0`
(`TauCeti.PrincipalBundle.adDerivedCohomologyZero_eq_bot`). -/
theorem finite_quotient_gaugeIneffectiveKernel_of_isLieAbelian
    [IsLieAbelian (GroupLieAlgebra IG G)] (hA : IsConnectionForm A) :
    Finite (gaugeStabilizer A ⧸
      (gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)) := by
  -- The zero bracket form is the bracket of the abelian Lie algebra.
  have hβ₀ (a b : GroupLieAlgebra IG G) : (0 : EG →L[ℝ] EG →L[ℝ] EG) a b = ⁅a, b⁆ := by
    rw [trivial_lie_zero]
    -- `GroupLieAlgebra IG G` is the tangent space `EG` at `1`, so both sides are `0 : EG`;
    -- `zero_apply` cannot fire because `a` and `b` are not syntactically elements of `EG`.
    rfl
  exact (hA.finite_quotient_gaugeIneffectiveKernel_iff hβ₀).2
    (adDerivedCohomologyZero_eq_bot hβ₀ hA)

end IsConnectionForm

end TauCeti.PrincipalBundle
