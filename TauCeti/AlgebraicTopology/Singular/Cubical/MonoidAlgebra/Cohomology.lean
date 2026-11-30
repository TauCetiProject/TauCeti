/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Action
public import TauCeti.AlgebraicTopology.Singular.Cubical.ChainComplex
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology

/-!
# The cohomology of the DG module of cubical chains is cubical homology

Let `Y` be a space with a continuous right action of a topological monoid `G`. Its normalized
cubical chains form a DG right module `⨁ n, C^□_n(Y; R)` over the chains of `G`
(`TauCeti.cubicalChainModule_isDGRightModule`), with the chains of dimension `n` in cohomological
degree `-n` and the cubical boundary as differential. This file identifies the cohomology of this
DG module in degree `-n` with the normalized cubical homology `H_n^□(Y; R)`, the homology of the
chain complex `TauCeti.normalizedCubicalChainComplex` in degree `n`
(`TauCeti.cubicalChainModuleCohomologyEquiv`): the class of a cubical cycle goes to its class in
the DG module (`TauCeti.cubicalChainModuleCohomologyEquiv_homologyπ`).

The two sides have the same cycles and the same boundaries, read through the inclusion
`C^□_n(Y; R) → ⨁ m, C^□_m(Y; R)`. A cycle of the DG module of degree `-n` is a cubical `n`-cycle
(`TauCeti.cubicalChainModuleLof_mem_cycles_iff`), and it is a boundary of the DG module exactly
when it is a cubical boundary: if `z = d w` for some `w`, the component of `w` of degree `-n - 1`
already has boundary `z`. The cohomology vanishes in positive degrees, where the module has no
nonzero elements (`TauCeti.cubicalChainModule_cohomologyGrading_eq_bot`).

This is how statements about the DG local system `C_*(F')` of a map, a DG module of cubical
chains, are read as statements about the cubical homology of the space `F'`.

## Main definitions

* `TauCeti.cubicalChainModuleCohomologyEquiv Y G R n`: the identification
  `H_n^□(Y; R) ≃ H^{-n}(⨁ m, C^□_m(Y; R))`.

## Main results

* `TauCeti.cubicalChainModuleCohomologyEquiv_homologyπ`: it sends the class of a cubical cycle to
  the class of the same chain.
* `TauCeti.cubicalChainModule_cohomologyGrading_eq_bot_of_isZero`: the cohomology vanishes in
  degree `-n` when `H_n^□(Y; R)` does.
* `TauCeti.cubicalChainModule_cohomologyGrading_eq_bot`: the cohomology vanishes in positive
  degrees.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II (normalized cubical
  chains).
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

section Carrier

variable {Y : Type u} [TopologicalSpace Y] {G : Type*} {R : Type u} [CommRing R]

/-- The inclusion of the chains of dimension `n` into the module of cubical chains is injective. -/
theorem cubicalChainModuleLof_injective (n : ℕ) :
    Function.Injective (cubicalChainModuleLof Y G R n) := fun c c' h ↦
  DirectSum.of_injective (β := fun m ↦ NormalizedCubicalChain Y R m) n <| by
    simpa only [cubicalChainModuleEquiv_lof, DirectSum.lof_eq_of] using
      congrArg (cubicalChainModuleEquiv Y G R) h

/-- The image of an `n`-chain in the module of cubical chains is killed by the differential
exactly when the chain is killed by the differential of the normalized cubical chain complex
out of degree `n`. -/
theorem cubicalChainModuleDifferential_lof_eq_zero_iff {n m : ℕ}
    (hm : (ComplexShape.down ℕ).next n = m) (c : NormalizedCubicalChain Y R n) :
    cubicalChainModuleDifferential Y G R (cubicalChainModuleLof Y G R n c) = 0 ↔
      ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).d n m c = 0 := by
  cases n with
  | zero =>
    obtain rfl : m = 0 := by simpa using hm.symm
    simp only [cubicalChainModuleDifferential_lof_zero, true_iff]
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  | succ k =>
    obtain rfl : k = m := by simpa using hm
    rw [cubicalChainModuleDifferential_lof_succ, normalizedCubicalChainComplex_obj_d_apply,
      ← (cubicalChainModuleLof Y G R k).map_zero, (cubicalChainModuleLof_injective k).eq_iff]
    -- The two sides differ only by the carrier `↥(TopCat.of Y)` of `Y`.
    exact Iff.rfl

end Carrier

section Action

variable (Y : Type u) [TopologicalSpace Y] (G : Type*) [Monoid G] [TopologicalSpace G]
  [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y] (R : Type u) [CommRing R]

variable {Y G R} in
/-- An `n`-chain is a cycle of the DG module of cubical chains exactly when it is killed by the
differential of the normalized cubical chain complex out of degree `n`. -/
theorem cubicalChainModuleLof_mem_cycles_iff {n m : ℕ} (hm : (ComplexShape.down ℕ).next n = m)
    (c : NormalizedCubicalChain Y R n) :
    cubicalChainModuleLof Y G R n c ∈ (cubicalChainModule_isDGRightModule Y G R).cycles ↔
      ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).d n m c = 0 :=
  (IsDGRightModule.mem_cycles _).trans (cubicalChainModuleDifferential_lof_eq_zero_iff hm c)

/-- The class in the DG module of cubical chains of a cycle of the normalized cubical chain
complex. -/
private def cyclesToCohomologyGrading (n : ℕ) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).cycles n →ₗ[R]
      (cubicalChainModule_isDGRightModule Y G R).cohomologyGrading (-(n : ℤ)) where
  toFun z := ⟨Submodule.Quotient.mk ⟨(cubicalChainModuleLof Y G R n ∘ₗ
      (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n).hom) z,
      (cubicalChainModuleLof_mem_cycles_iff rfl _).2
        (HomologicalComplex.moduleCat_d_iCycles_apply _ n _ z)⟩,
    IsDGRightModule.quotientMk_mem_cohomologyGrading _ (cubicalChainModuleLof_mem _)⟩
  map_add' z w := by
    apply Subtype.ext
    rw [Submodule.coe_add, ← Submodule.Quotient.mk_add]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp only [map_add, Submodule.coe_add]
  map_smul' r z := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp only [map_smul, Submodule.coe_smul_of_tower]

private theorem coe_cyclesToCohomologyGrading_apply (n : ℕ)
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).cycles n) :
    (cyclesToCohomologyGrading Y G R n z :
        (cubicalChainModule_isDGRightModule Y G R).Cohomology) =
      Submodule.Quotient.mk ⟨cubicalChainModuleLof Y G R n
        (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z),
        (cubicalChainModuleLof_mem_cycles_iff rfl _).2
          (HomologicalComplex.moduleCat_d_iCycles_apply _ n _ z)⟩ :=
  (rfl)

/-- Every class of degree `-n` of the DG module of cubical chains is the class of a cubical
`n`-cycle. -/
private theorem cyclesToCohomologyGrading_surjective (n : ℕ) :
    Function.Surjective (cyclesToCohomologyGrading Y G R n) := by
  set K := (normalizedCubicalChainComplex R).obj (TopCat.of Y)
  rintro ⟨x, hx⟩
  obtain ⟨z, hz, rfl⟩ := (IsDGRightModule.mem_cohomologyGrading _).1 hx
  obtain ⟨c, hc⟩ := exists_cubicalChainModuleLof_eq hz n (by simp)
  have hcd : K.d n ((ComplexShape.down ℕ).next n) c = 0 :=
    (cubicalChainModuleLof_mem_cycles_iff rfl c).1 (hc ▸ z.property)
  refine ⟨K.moduleCatCyclesMk c _ rfl hcd, Subtype.ext ?_⟩
  refine (coe_cyclesToCohomologyGrading_apply Y G R n _).trans
    (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  exact (congrArg (cubicalChainModuleLof Y G R n)
    (K.iCycles_moduleCatCyclesMk n c _ rfl hcd)).trans hc

/-- A cubical `n`-cycle has zero class in the DG module of cubical chains exactly when it has zero
class in cubical homology: a boundary `d w` of the DG module of degree `-n` is already the boundary
of the component of `w` of degree `-n - 1`. -/
private theorem ker_cyclesToCohomologyGrading (n : ℕ) :
    LinearMap.ker (cyclesToCohomologyGrading Y G R n) =
      LinearMap.ker (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n).hom := by
  set K := (normalizedCubicalChainComplex R).obj (TopCat.of Y)
  set hM := cubicalChainModule_isDGRightModule Y G R
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.coe_inj,
    coe_cyclesToCohomologyGrading_apply, Submodule.coe_zero, hM.quotientMk_eq_zero_iff,
    hM.mem_boundaries]
  refine Iff.trans ?_ (K.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) z).symm
  constructor
  · rintro ⟨w, hw⟩
    have hw' : cubicalChainModuleDifferential Y G R w =
        cubicalChainModuleLof Y G R n (K.iCycles n z) := hw
    -- Only the component of `w` of degree `-n - 1` contributes to the boundary.
    have hdec := decompose_cubicalChainModuleDifferential Y G R (-(n : ℤ)) w
    rw [hw', DirectSum.decompose_of_mem_same _
      (cubicalChainModuleLof_mem (G := G) (K.iCycles n z))] at hdec
    obtain ⟨y, hy⟩ := exists_cubicalChainModuleLof_eq
      (SetLike.coe_mem (DirectSum.decompose (cubicalChainModuleGrading Y G R) w (-(n : ℤ) - 1)))
      (n + 1) (by push_cast; ring)
    rw [← hy, cubicalChainModuleDifferential_lof_succ] at hdec
    refine ⟨y, K.moduleCat_iCycles_injective n ?_⟩
    exact (K.moduleCat_iCycles_toCycles_apply n (n + 1) y).trans
      ((normalizedCubicalChainComplex_obj_d_apply (TopCat.of Y) n y).trans
        (cubicalChainModuleLof_injective n hdec).symm)
  · rintro ⟨y, rfl⟩
    exact ⟨cubicalChainModuleLof Y G R (n + 1) y,
      (cubicalChainModuleDifferential_lof_succ n y).trans (congrArg (cubicalChainModuleLof Y G R n)
        ((normalizedCubicalChainComplex_obj_d_apply (TopCat.of Y) n y).symm.trans
          (K.moduleCat_iCycles_toCycles_apply n (n + 1) y).symm))⟩

/-- **The cohomology of the DG module of cubical chains is cubical homology**: for a space `Y` with
a right action of a topological monoid `G`, the piece of degree `-n` of the cohomology of the DG
module `⨁ m, C^□_m(Y; R)` is the normalized cubical homology `H_n^□(Y; R)`. The class of a cubical
cycle goes to the class of the same chain
(`TauCeti.cubicalChainModuleCohomologyEquiv_homologyπ`). -/
def cubicalChainModuleCohomologyEquiv (n : ℕ) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homology n ≃ₗ[R]
      (cubicalChainModule_isDGRightModule Y G R).cohomologyGrading (-(n : ℤ)) :=
  (LinearMap.quotKerEquivOfSurjective _
      (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).moduleCat_homologyπ_surjective n)).symm
    ≪≫ₗ Submodule.quotEquivOfEq _ _ (ker_cyclesToCohomologyGrading Y G R n).symm ≪≫ₗ
    (cyclesToCohomologyGrading Y G R n).quotKerEquivOfSurjective
      (cyclesToCohomologyGrading_surjective Y G R n)

variable {Y G R} in
/-- The identification `TauCeti.cubicalChainModuleCohomologyEquiv` sends the class of a cubical
cycle to the class of the same chain in the DG module of cubical chains. -/
@[simp]
theorem cubicalChainModuleCohomologyEquiv_homologyπ {n : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).cycles n) :
    (cubicalChainModuleCohomologyEquiv Y G R n
        (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n z) :
        (cubicalChainModule_isDGRightModule Y G R).Cohomology) =
      Submodule.Quotient.mk ⟨cubicalChainModuleLof Y G R n
        (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z),
        (cubicalChainModuleLof_mem_cycles_iff rfl _).2
          (HomologicalComplex.moduleCat_d_iCycles_apply _ n _ z)⟩ := by
  rw [cubicalChainModuleCohomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ z).symm,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
    coe_cyclesToCohomologyGrading_apply]

/-- The cohomology of the DG module of cubical chains vanishes in degree `-n` when the cubical
homology `H_n^□(Y; R)` vanishes. -/
theorem cubicalChainModule_cohomologyGrading_eq_bot_of_isZero {n : ℕ}
    (h : Limits.IsZero (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homology n)) :
    (cubicalChainModule_isDGRightModule Y G R).cohomologyGrading (-(n : ℤ)) = ⊥ :=
  have := ModuleCat.isZero_iff_subsingleton.1 h
  have := (cubicalChainModuleCohomologyEquiv Y G R n).toEquiv.symm.subsingleton
  Submodule.eq_bot_of_subsingleton

/-- The cohomology of the DG module of cubical chains vanishes in positive degrees. -/
theorem cubicalChainModule_cohomologyGrading_eq_bot {p : ℤ} (hp : 0 < p) :
    (cubicalChainModule_isDGRightModule Y G R).cohomologyGrading p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (IsDGRightModule.mem_cohomologyGrading _).1 hx
  rw [(Subtype.ext (eq_zero_of_mem_cubicalChainModuleGrading hz hp) : z = 0),
    Submodule.Quotient.mk_zero]

end Action

end TauCeti
