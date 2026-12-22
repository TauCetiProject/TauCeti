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
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Splitting
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.HomEquiv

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

The cohomology of the DG module in degree `-n` is the homology in degree `-n` of its complex
`TauCeti.shiftedModuleComplex` (`TauCeti.shiftedModuleComplexHomologyEquiv`). Through the
inclusions `C^□_n(Y; R) → ⨁ m, C^□_m(Y; R)`, under which a cycle of the DG module of degree `-n`
is a cubical `n`-cycle (`TauCeti.cubicalChainModuleLof_mem_cycles_iff`), that complex is the
extension of the normalized cubical chain complex along `n ↦ -n`: its terms of degree `-n` are the
chains of dimension `n`, and it vanishes in positive degrees. The homology of the extension in
degree `-n` is `H_n^□(Y; R)`. The cohomology of the DG module vanishes in positive degrees
(`TauCeti.cubicalChainModule_cohomologyGrading_eq_bot_of_pos`).

This is how statements about the DG local system `C_*(F')` of a map, a DG module of cubical
chains, are read as statements about the cubical homology of the space `F'`.

## Main definitions

* `TauCeti.cubicalChainModuleCohomologyEquiv Y G R n`: the identification
  `H_n^□(Y; R) ≃ H^{-n}(⨁ m, C^□_m(Y; R))`.

## Main results

* `TauCeti.cubicalChainModuleCohomologyEquiv_homologyπ`: it sends the class of a cubical cycle to
  the class of the same chain.
* `TauCeti.op_cubicalChainPoint_smul_cubicalChainModuleCohomologyEquiv`: under it, the point chain
  of `g` acts as the map induced on homology by the action of `g`.
* `TauCeti.cohomologyMap_cubicalChainModuleMap_cubicalChainModuleCohomologyEquiv`: it is natural in
  equivariant continuous maps.
* `TauCeti.cubicalChainModule_cohomologyGrading_eq_bot_of_isZero`: the cohomology vanishes in
  degree `-n` when `H_n^□(Y; R)` does.
* `TauCeti.cubicalChainModule_cohomologyGrading_eq_bot_of_pos`: the cohomology vanishes in positive
  degrees.
* `TauCeti.exists_smul_cubicalChainModuleLof_add_eq`,
  `TauCeti.eq_zero_of_smul_cubicalChainModuleLof_mem_range`: when `H_n^□(Y; R)` is free of rank one
  on the class of a cycle `z`, the cycles of degree `-n` of the DG module are the multiples of `z`
  up to boundaries, and a nonzero multiple of `z` is not a boundary.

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
    -- The zero morphism of `ModuleCat` is the zero linear map; the two sides differ only by the
    -- carrier `↥(TopCat.of Y)` of `Y`.
    exact LinearMap.zero_apply c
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

/-- The chains of dimension `n`, as the term of degree `-n` of the complex
`TauCeti.shiftedModuleComplex` of the DG module of cubical chains. -/
private def shiftedXEquiv (n : ℕ) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).X n ≃ₗ[R]
      (shiftedModuleComplex.{_, _, _, 0} (cubicalChainModule_isDGRightModule Y G R) 0).X
        (-(n : ℤ)) :=
  LinearEquiv.ofBijective ((cubicalChainModuleLof Y G R n).codRestrict
      (cubicalChainModuleGrading Y G R (-(n : ℤ) + 0)) fun c ↦ by
        rw [add_zero]
        exact cubicalChainModuleLof_mem c)
    ⟨fun c c' h ↦ cubicalChainModuleLof_injective n (congrArg Subtype.val h),
      fun x ↦ (exists_cubicalChainModuleLof_eq x.property n (by simp)).imp
        fun _ hc ↦ Subtype.ext hc⟩ ≪≫ₗ
    (shiftedModuleComplexXEquiv _ 0 (-(n : ℤ))).symm

/-- The value in the DG module of the term `shiftedXEquiv Y G R n c` is the image of `c`. -/
private theorem coe_shiftedModuleComplexXEquiv_shiftedXEquiv (n : ℕ)
    (c : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).X n) :
    (shiftedModuleComplexXEquiv _ 0 (-(n : ℤ)) (shiftedXEquiv Y G R n c) :
      cubicalChainModule Y G R) = cubicalChainModuleLof Y G R n c :=
  congrArg Subtype.val ((shiftedModuleComplexXEquiv _ 0 (-(n : ℤ))).apply_symm_apply _)

/-- The normalized cubical chain complex is the restriction of the complex
`TauCeti.shiftedModuleComplex` of the DG module of cubical chains to the degrees `-n`. -/
private def restrictionIso :
    (normalizedCubicalChainComplex R).obj (TopCat.of Y) ≅
      (shiftedModuleComplex.{_, _, _, 0} (cubicalChainModule_isDGRightModule Y G R) 0).restriction
        ComplexShape.embeddingDownNat :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (shiftedXEquiv Y G R n).toModuleIso) <| by
    rintro _ n rfl
    ext c
    refine (shiftedModuleComplexXEquiv _ 0 (-(n : ℤ))).injective (Subtype.ext ?_)
    -- The differential of the restriction is that of the complex of the DG module, from degree
    -- `-(n + 1)` to degree `-(n + 1) + 1 = -n`.
    have hd : ∀ (i j : ℤ) (_ : i + 1 = j) (x : (shiftedModuleComplex.{_, _, _, 0}
        (cubicalChainModule_isDGRightModule Y G R) 0).X i),
        (shiftedModuleComplexXEquiv _ 0 j (((shiftedModuleComplex.{_, _, _, 0}
          (cubicalChainModule_isDGRightModule Y G R) 0).d i j).hom x) :
            cubicalChainModule Y G R) =
          cubicalChainModuleDifferential Y G R (shiftedModuleComplexXEquiv _ 0 i x) := by
      rintro i _ rfl x
      exact shiftedModuleComplexXEquiv_d _ 0 i x
    have hd' := hd (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by push_cast; ring)
    simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      HomologicalComplex.restriction_d, ComplexShape.embeddingDownNat_f]
    rw [hd', coe_shiftedModuleComplexXEquiv_shiftedXEquiv,
      coe_shiftedModuleComplexXEquiv_shiftedXEquiv]
    exact (cubicalChainModuleDifferential_lof_succ n c).trans (congrArg _
      (normalizedCubicalChainComplex_obj_d_apply (TopCat.of Y) n c).symm)

/-- The comparison of the complex `TauCeti.shiftedModuleComplex` of the DG module of cubical
chains with the extension of the normalized cubical chain complex along `n ↦ -n`. -/
private def toExtend :
    shiftedModuleComplex.{_, _, _, 0} (cubicalChainModule_isDGRightModule Y G R) 0 ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).extend
        ComplexShape.embeddingDownNat :=
  ComplexShape.embeddingDownNat.liftExtend (restrictionIso Y G R).inv
    (ComplexShape.Embedding.hasLift_of_isTruncLE _ _)

/-- The comparison `toExtend` is an isomorphism: in the degrees `-n` it is the inverse of
`shiftedXEquiv`, and in positive degrees both terms vanish. -/
private instance : IsIso (toExtend Y G R) := by
  suffices ∀ i, IsIso ((toExtend Y G R).f i) from HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases h : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, rfl⟩ := h
    exact (ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ rfl).2 inferInstance
  · -- In positive degrees both terms vanish.
    have hi : 0 < i := by
      by_contra hi
      exact h ⟨(-i).toNat, by rw [ComplexShape.embeddingDownNat_f]; omega⟩
    have : Subsingleton (cubicalChainModuleGrading Y G R (i + 0)) :=
      ⟨fun x y ↦ Subtype.ext <| by
        rw [eq_zero_of_mem_cubicalChainModuleGrading x.property (by omega),
          eq_zero_of_mem_cubicalChainModuleGrading y.property (by omega)]⟩
    have := (shiftedModuleComplexXEquiv (cubicalChainModule_isDGRightModule Y G R) 0 i).toEquiv
      |>.subsingleton
    exact (ModuleCat.isZero_of_subsingleton _).isIso
      (HomologicalComplex.isZero_extend_X _ _ i (by simpa using h)) _

/-- **The cohomology of the DG module of cubical chains is cubical homology**: for a space `Y` with
a right action of a topological monoid `G`, the piece of degree `-n` of the cohomology of the DG
module `⨁ m, C^□_m(Y; R)` is the normalized cubical homology `H_n^□(Y; R)`. The class of a cubical
cycle goes to the class of the same chain
(`TauCeti.cubicalChainModuleCohomologyEquiv_homologyπ`). -/
def cubicalChainModuleCohomologyEquiv (n : ℕ) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homology n ≃ₗ[R]
      (cubicalChainModule_isDGRightModule Y G R).cohomologyGrading (-(n : ℤ)) :=
  (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).extendHomologyIso
      ComplexShape.embeddingDownNat rfl).symm.toLinearEquiv ≪≫ₗ
    (HomologicalComplex.homologyMapIso (asIso (toExtend Y G R)) (-(n : ℤ))).symm.toLinearEquiv ≪≫ₗ
    shiftedModuleComplexHomologyEquiv _ 0 (-(n : ℤ)) ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [add_zero])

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
  set S := shiftedModuleComplex.{_, _, _, 0} (cubicalChainModule_isDGRightModule Y G R) 0
  have hα : (S.d (-(n : ℤ)) (-(n : ℤ) + 1)).hom (shiftedXEquiv Y G R n
      (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z)) = 0 := by
    rw [shiftedModuleComplexXEquiv_d_eq_zero_iff, coe_shiftedModuleComplexXEquiv_shiftedXEquiv]
    exact (cubicalChainModuleDifferential_lof_eq_zero_iff rfl _).2
      (HomologicalComplex.moduleCat_d_iCycles_apply _ n _ z)
  -- The class of `z` is the image of the class of the same chain in the complex of the DG module.
  have key : (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).extendHomologyIso
      ComplexShape.embeddingDownNat (j' := -(n : ℤ)) rfl).inv
        (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n z) =
      (HomologicalComplex.homologyMapIso (asIso (toExtend Y G R)) (-(n : ℤ))).hom
        (S.homologyπ _ (S.moduleCatCyclesMk _ _ (by simp) hα)) := by
    rw [HomologicalComplex.homologyMapIso_hom, asIso_hom,
      HomologicalComplex.moduleCat_homologyMap_homologyπ, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_extendHomologyIso_inv, ConcreteCategory.comp_apply]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk, ← ConcreteCategory.comp_apply,
      HomologicalComplex.extendCyclesIso_inv_iCycles, ConcreteCategory.comp_apply, toExtend,
      ComplexShape.Embedding.liftExtend_f _ _ _ (i' := -(n : ℤ)) rfl]
    simp [restrictionIso, HomologicalComplex.restrictionXIso]
  simp only [cubicalChainModuleCohomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    LinearEquiv.coe_ofEq_apply, Iso.symm_hom, key, Iso.hom_inv_id_apply]
  rw [shiftedModuleComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (coe_shiftedModuleComplexXEquiv_shiftedXEquiv Y G R n _))

variable {Y G R} in
/-- **A point acts on homology by its action map**: under the identification
`TauCeti.cubicalChainModuleCohomologyEquiv`, the class of the point chain `[g]` acts on the
cohomology of the DG module of cubical chains as the map induced on `H_n^□(Y; R)` by any map `f`
with `f y = y · g`, such as the action of `g`. -/
theorem op_cubicalChainPoint_smul_cubicalChainModuleCohomologyEquiv (g : G) (f : C(Y, Y))
    (hf : ∀ y, f y = MulOpposite.op g • y) {n : ℕ}
    (x : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homology n) :
    MulOpposite.op (⟨cubicalChainPoint G R g, (cubicalChain_isDGAlgebra G R).mem_cycles.mpr
        (cubicalChainDifferential_cubicalChainPoint g)⟩ : (cubicalChain_isDGAlgebra G R).cycles) •
        (cubicalChainModuleCohomologyEquiv Y G R n x :
          (cubicalChainModule_isDGRightModule Y G R).Cohomology) =
      cubicalChainModuleCohomologyEquiv Y G R n
        (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f))
          n x) := by
  have key (c : NormalizedCubicalChain Y R n) :
      MulOpposite.op (cubicalChainPoint G R g) • cubicalChainModuleLof Y G R n c =
        cubicalChainModuleLof Y G R n (NormalizedCubicalChain.map R f n c) := by
    rw [cubicalChainPoint_def, op_lof_smul_cubicalChainModuleLof,
      NormalizedCubicalChain.act_ofCube_point_right _ g f hf]
    -- The left side is the inclusion in degree `n + 0`, which is `n` by definition (`Nat.add_zero`
    -- is `rfl`), as in the statement of `act_ofCube_point_right` itself.
    rfl
  obtain ⟨z, rfl⟩ :=
    ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).moduleCat_homologyπ_surjective n x
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    cubicalChainModuleCohomologyEquiv_homologyπ, cubicalChainModuleCohomologyEquiv_homologyπ,
    ← Submodule.Quotient.mk_smul]
  congr 1
  refine Subtype.ext ?_
  -- The cycles of the chain algebra act on the cycles of the module through their chains.
  simp only [Submodule.coe_smul_of_tower, IsDGAlgebra.cycles_op_smul_def,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  exact key _

variable {Y G R} in
/-- **The identification with cubical homology is natural in equivariant maps**: under
`TauCeti.cubicalChainModuleCohomologyEquiv`, the map induced on the cohomology of the DG modules of
cubical chains by an equivariant continuous map `f : Y → Y'` (`TauCeti.cubicalChainModuleMap`) is
the map induced by `f` on normalized cubical homology. -/
theorem cohomologyMap_cubicalChainModuleMap_cubicalChainModuleCohomologyEquiv {Y' : Type u}
    [TopologicalSpace Y'] [MulAction Gᵐᵒᵖ Y'] [ContinuousSMul Gᵐᵒᵖ Y'] (f : C(Y, Y'))
    (hf : ∀ (g : G) (y : Y), f (MulOpposite.op g • y) = MulOpposite.op g • f y) {n : ℕ}
    (x : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homology n) :
    (cubicalChainModuleMap R f hf).cohomologyMap
        (cubicalChainModuleCohomologyEquiv Y G R n x :
          (cubicalChainModule_isDGRightModule Y G R).Cohomology) =
      cubicalChainModuleCohomologyEquiv Y' G R n
        (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f))
          n x) := by
  obtain ⟨z, rfl⟩ :=
    ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).moduleCat_homologyπ_surjective n x
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    cubicalChainModuleCohomologyEquiv_homologyπ, cubicalChainModuleCohomologyEquiv_homologyπ,
    DGRightModuleHom.cohomologyMap_mk]
  congr 1
  refine Subtype.ext ?_
  simp only [DGRightModuleHom.cyclesMap_apply_coe,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  exact cubicalChainModuleMap_lof (R := R) f hf _

/-- The cohomology of the DG module of cubical chains vanishes in degree `-n` when the cubical
homology `H_n^□(Y; R)` vanishes. -/
theorem cubicalChainModule_cohomologyGrading_eq_bot_of_isZero {n : ℕ}
    (h : Limits.IsZero (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homology n)) :
    (cubicalChainModule_isDGRightModule Y G R).cohomologyGrading (-(n : ℤ)) = ⊥ :=
  have := ModuleCat.isZero_iff_subsingleton.1 h
  have := (cubicalChainModuleCohomologyEquiv Y G R n).toEquiv.symm.subsingleton
  Submodule.eq_bot_of_subsingleton

/-- The cohomology of the DG module of cubical chains vanishes in positive degrees. -/
theorem cubicalChainModule_cohomologyGrading_eq_bot_of_pos {p : ℤ} (hp : 0 < p) :
    (cubicalChainModule_isDGRightModule Y G R).cohomologyGrading p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (IsDGRightModule.mem_cohomologyGrading _).1 hx
  rw [(Subtype.ext (eq_zero_of_mem_cubicalChainModuleGrading hz hp) : z = 0),
    Submodule.Quotient.mk_zero]

/-! ### A degree whose homology is free of rank one -/

variable {Y G R} {n : ℕ} (z : ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).cycles n)

/-- The class `r [z]` of `H_n^□(Y; R)` goes to the class of a cycle `α` of the DG module exactly
when `r z - α` is a boundary. -/
private theorem coe_cubicalChainModuleCohomologyEquiv_smul_eq_iff (r : R)
    (α : (cubicalChainModule_isDGRightModule Y G R).cycles) :
    (cubicalChainModuleCohomologyEquiv Y G R n
        (r • ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n z) :
        (cubicalChainModule_isDGRightModule Y G R).Cohomology) = Submodule.Quotient.mk α ↔
      r • cubicalChainModuleLof Y G R n
          (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z) - α ∈
        LinearMap.range (cubicalChainModuleDifferential Y G R) := by
  rw [map_smul, Submodule.coe_smul, cubicalChainModuleCohomologyEquiv_homologyπ,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  simp [(cubicalChainModule_isDGRightModule Y G R).mem_boundaries]

/-- **The cycles of the DG module of cubical chains in a degree whose homology is generated by one
class.** If `H_n^□(Y; R)` is spanned by the class of a cubical cycle `z`, then every cycle `α` of
degree `-n` of the DG module of cubical chains is `r z + d e` for a scalar `r`. -/
theorem exists_smul_cubicalChainModuleLof_add_eq
    (hz : Function.Surjective fun r : R ↦
      r • ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n z)
    {α : cubicalChainModule Y G R} (hα : α ∈ cubicalChainModuleGrading Y G R (-(n : ℤ)))
    (hdα : cubicalChainModuleDifferential Y G R α = 0) :
    ∃ (r : R) (e : cubicalChainModule Y G R),
      r • cubicalChainModuleLof Y G R n
          (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z) +
        cubicalChainModuleDifferential Y G R e = α := by
  set hM := cubicalChainModule_isDGRightModule Y G R
  -- The class of `α` lies in `H^{-n}`, so it is the image of a class `r [z]` of `H_n^□(Y; R)`.
  obtain ⟨y, hy⟩ := (cubicalChainModuleCohomologyEquiv Y G R n).surjective
    ⟨_, hM.quotientMk_mem_cohomologyGrading (z := ⟨α, hM.mem_cycles.2 hdα⟩) hα⟩
  obtain ⟨r, rfl⟩ := hz y
  obtain ⟨e, he⟩ :=
    (coe_cubicalChainModuleCohomologyEquiv_smul_eq_iff z r _).1 (congrArg Subtype.val hy)
  refine ⟨r, -e, ?_⟩
  rw [map_neg, he]
  simp

/-- **A scalar multiple of a cycle whose class is free is a boundary only when the scalar
vanishes.** If `r ↦ r [z]` is injective on `H_n^□(Y; R)` and `r z` is a boundary in the DG module of
cubical chains, then `r = 0`. -/
theorem eq_zero_of_smul_cubicalChainModuleLof_mem_range
    (hz : Function.Injective fun r : R ↦
      r • ((normalizedCubicalChainComplex R).obj (TopCat.of Y)).homologyπ n z)
    {r : R} (hr : r • cubicalChainModuleLof Y G R n
        (((normalizedCubicalChainComplex R).obj (TopCat.of Y)).iCycles n z) ∈
      LinearMap.range (cubicalChainModuleDifferential Y G R)) :
    r = 0 := by
  refine hz ?_
  simp only [zero_smul]
  refine (cubicalChainModuleCohomologyEquiv Y G R n).injective (Subtype.ext ?_)
  rw [map_zero, ZeroMemClass.coe_zero, ← Submodule.Quotient.mk_zero]
  exact (coe_cubicalChainModuleCohomologyEquiv_smul_eq_iff z r 0).2 (by simpa using hr)

end Action

end TauCeti
