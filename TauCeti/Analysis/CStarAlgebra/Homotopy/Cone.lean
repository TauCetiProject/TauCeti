/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Homotopy.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Topology.Homeomorph.Interval
public import TauCeti.Topology.UnitInterval.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Order.ProjIcc

/-!
# Cone and suspension C⋆-algebras

For a non-unital complex C⋆-algebra `A`, the cone and suspension C⋆-algebras are
`CStarCone A := C₀(Set.Ioc (0 : ℝ) 1, A)` and `CStarSuspension A := C₀(Set.Ioo (0 : ℝ) 1, A)`,
equipped with the supremum norm and pointwise `⋆`-algebra operations (Blackadar,
*Operator Algebras*, II.5.5.10–II.5.5.11).

## Main declarations

* `TauCeti.CStarCone` and `TauCeti.CStarSuspension`: `C₀((0, 1], A)` and `C₀((0, 1), A)`.
* `TauCeti.CStarCone.toUnitIntervalMap`, `TauCeti.CStarCone.toUnitIntervalMap_comp_map`, and
  `TauCeti.CStarCone.equivKerEvalZero`: isometric `⋆`-embedding into `C(unitInterval, A)`
  (commuting with postcomposition by a `⋆`-homomorphism) and `⋆`-isomorphism onto the evaluation
  kernel at `0`.
* `TauCeti.CStarCone.evalOne`, `TauCeti.CStarCone.linear`, `TauCeti.CStarCone.linearCLM`,
  `TauCeti.CStarCone.evalOne_comp_map`, `TauCeti.CStarSuspension.toCone`,
  `TauCeti.CStarSuspension.equivKerEvalOne`, `TauCeti.CStarCone.quotientKerEvalOneEquiv`,
  `TauCeti.CStarSuspension.toCone_comp_map`, `TauCeti.CStarSuspension.toLoopMap`,
  `TauCeti.CStarSuspension.toLoopMap_comp_map`, and
  `TauCeti.CStarSuspension.ofUnitIntervalMapOfZeroAtEndpoints`: the exact sequence
  `0 → CStarSuspension A → CStarCone A → A → 0`, naturality of its inclusion (`toCone_comp_map`)
  and quotient (`evalOne_comp_map`) maps, and the loop-space embedding
  `CStarSuspension A →⋆ₙₐ[ℂ] C(unitInterval, A)` (commuting with postcomposition by a
  `⋆`-homomorphism).
* `TauCeti.CStarSuspension.symmEquiv`, `TauCeti.CStarSuspension.toLoopMap_comp_symmEquiv`, and
  `TauCeti.CStarSuspension.equivReal`: orientation reversal `t ↦ 1 - t` on `CStarSuspension A`
  (intertwining `toLoopMap` with `unitInterval.symmHomeomorph`), and the orientation-preserving
  `⋆`-isomorphism `CStarSuspension A ≃⋆ₐ[ℂ] C₀(ℝ, A)` via `t ↦ tan(π(t - 1/2))`.
* `TauCeti.CStarCone.map` and `TauCeti.CStarSuspension.map`: functoriality for `⋆`-homomorphisms.
* `TauCeti.CStarCone.contractionHomotopy`, `TauCeti.CStarCone.isContractibleCStarAlgebra`, and
  `TauCeti.CStarSuspension.toCone_homotopic_zero`: explicit cone contraction
  `φ_t(f)(s) = f(s - t)` for `s > t` and `0` otherwise, and subcontractibility of the suspension.
* `TauCeti.CStarSuspension.not_isContractibleCStarAlgebra_complex` and
  `TauCeti.not_isContractibleCStarAlgebra_zeroAtInfty_real`: `CStarSuspension ℂ` and `C₀(ℝ, ℂ)` are
  not contractible (proved via a quasi-unitary generator and `AddCircle.windingNumber`).

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.10–II.5.5.11.
-/

public section

open Filter Set Topology unitInterval
open scoped CStarAlgebra ZeroAtInfty

namespace TauCeti

/-- The cone `C₀((0, 1], A)` of a topological space with zero (in particular, a C⋆-algebra). -/
abbrev CStarCone (A : Type*) [TopologicalSpace A] [Zero A] : Type _ := C₀(Ioc (0 : ℝ) 1, A)

/-- The suspension `C₀((0, 1), A)` of a topological space with zero (in particular, a C⋆-algebra).
-/
abbrev CStarSuspension (A : Type*) [TopologicalSpace A] [Zero A] : Type _ := C₀(Ioo (0 : ℝ) 1, A)

namespace CStarCone

section Topological

/-- Restrict any continuous map `g : C(unitInterval, A)` with `g 0 = 0` to `CStarCone A`. -/
noncomputable def ofUnitIntervalMapOfZeroAtZero {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) : CStarCone A :=
  ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange
    (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi).isInducing
    (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g) fun t ht => by
      obtain rfl : t = 0 := Subtype.ext ((notMem_range_inclusion_Ioc_Icc_iff t).mp ht)
      simpa using hg0

@[simp] theorem ofUnitIntervalMapOfZeroAtZero_apply {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) (x : Ioc (0 : ℝ) 1) :
    ofUnitIntervalMapOfZeroAtZero g hg0 x = g (Set.inclusion Ioc_subset_Icc_self x) := by
  simp [ofUnitIntervalMapOfZeroAtZero]

/-- Linear cone element `t ↦ (t : ℝ) • a` in `CStarCone A`. -/
noncomputable def linear {A : Type*} [TopologicalSpace A] [Zero A] [SMulWithZero ℝ A]
    [ContinuousSMul ℝ A] (a : A) : CStarCone A :=
  ofUnitIntervalMapOfZeroAtZero
    ⟨fun t : I => (t : ℝ) • a, continuous_subtypeVal.smul continuous_const⟩ (by simp)

@[simp] theorem linear_apply {A : Type*} [TopologicalSpace A] [Zero A] [SMulWithZero ℝ A]
    [ContinuousSMul ℝ A] (a : A) (t : Ioc (0 : ℝ) 1) : linear a t = (t : ℝ) • a := by
  simp [linear]

@[simp] theorem norm_linear {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A] (a : A) :
    ‖linear a‖ = ‖a‖ :=
  le_antisymm ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg a)).mpr fun t => by
    rw [linear_apply, norm_smul, Real.norm_of_nonneg t.property.1.le]
    exact mul_le_of_le_one_left (norm_nonneg a) t.property.2)
    (by simpa only [linear_apply, coe_iocOne, one_smul] using
      ZeroAtInftyContinuousMap.norm_coe_le_norm (linear a) iocOne)

/-- Linear cone map `a ↦ (t ↦ t • a)` bundled as an isometric continuous `𝕜`-linear map
`A →L[𝕜] CStarCone A`. -/
noncomputable def linearCLM (𝕜 : Type*) {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [Semiring 𝕜] [Module 𝕜 A] [SMulCommClass ℝ 𝕜 A] [ContinuousConstSMul 𝕜 A] :
    A →L[𝕜] CStarCone A :=
  let f : A →ₗ[𝕜] CStarCone A :=
    { toFun := linear
      map_add' := fun a₁ a₂ => by ext t; simp [smul_add]
      map_smul' := fun c a => by ext t; simpa using smul_comm (t : ℝ) c a }
  { f with cont := (AddMonoidHomClass.isometry_of_norm f norm_linear).continuous }

@[simp] theorem linearCLM_apply (𝕜 : Type*) {A : Type*} [SeminormedAddCommGroup A]
    [NormedSpace ℝ A] [Semiring 𝕜] [Module 𝕜 A] [SMulCommClass ℝ 𝕜 A]
    [ContinuousConstSMul 𝕜 A] (a : A) : linearCLM 𝕜 a = linear a := (rfl)

/-- `CStarCone.linearCLM 𝕜` is an isometry `A →L[𝕜] CStarCone A`. -/
theorem isometry_linearCLM (𝕜 : Type*) {A : Type*} [SeminormedAddCommGroup A]
    [NormedSpace ℝ A] [Semiring 𝕜] [Module 𝕜 A] [SMulCommClass ℝ 𝕜 A]
    [ContinuousConstSMul 𝕜 A] : Isometry (linearCLM 𝕜 (A := A)) :=
  AddMonoidHomClass.isometry_of_norm (linearCLM 𝕜 (A := A)) norm_linear

end Topological

section PseudoMetric

/-- A continuous family `F : X → C(unitInterval, A)` vanishing at `0` induces a continuous map
`X → CStarCone A` via `ofUnitIntervalMapOfZeroAtZero`. -/
theorem continuous_ofUnitIntervalMapOfZeroAtZero {X A : Type*} [TopologicalSpace X]
    [PseudoMetricSpace A] [Zero A] {F : X → C(I, A)} (hF : Continuous F)
    (hF0 : ∀ x, F x 0 = 0) :
    Continuous fun x => ofUnitIntervalMapOfZeroAtZero (F x) (hF0 x) :=
  ZeroAtInftyContinuousMap.continuous_restrictOfZeroOnComplRange
    (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi).isInducing
    (ContinuousMap.isometry_liftZeroAtInfty.continuous.comp hF)
    fun x t ht => by
      obtain rfl : t = 0 := Subtype.ext ((notMem_range_inclusion_Ioc_Icc_iff t).mp ht)
      simpa using hF0 x

end PseudoMetric

section Basic

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Isometric `⋆`-homomorphism embedding `CStarCone A` into `C(unitInterval, A)` as continuous
maps vanishing at `0`. -/
noncomputable def toUnitIntervalMap : CStarCone A →⋆ₙₐ[ℂ] C(I, A) :=
  (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ I A).symm.toNonUnitalStarAlgHom.comp
    (ZeroAtInftyContinuousMap.extendByZeroNonUnitalStarAlgHom ℂ A
      (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi))

theorem toUnitIntervalMap_apply_eq_toContinuousMap_extendByZero (f : CStarCone A) :
    toUnitIntervalMap f =
      (ZeroAtInftyContinuousMap.extendByZero
        (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi) f).toContinuousMap := by
  ext t; simp [toUnitIntervalMap]

@[simp] theorem toUnitIntervalMap_apply_inclusion (f : CStarCone A) (x : Ioc (0 : ℝ) 1) :
    toUnitIntervalMap f (Set.inclusion Ioc_subset_Icc_self x) = f x := by
  rw [toUnitIntervalMap_apply_eq_toContinuousMap_extendByZero]
  exact ZeroAtInftyContinuousMap.extendByZero_apply
    (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi) f x

@[simp] theorem toUnitIntervalMap_apply_zero (f : CStarCone A) : toUnitIntervalMap f 0 = 0 := by
  rw [toUnitIntervalMap_apply_eq_toContinuousMap_extendByZero]
  exact ZeroAtInftyContinuousMap.extendByZero_apply_of_notMem
    (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi) f
    ((notMem_range_inclusion_Ioc_Icc_iff (0 : I)).mpr rfl)

theorem toUnitIntervalMap_injective : Function.Injective (toUnitIntervalMap (A := A)) :=
  fun f g h => ZeroAtInftyContinuousMap.extendByZero_injective
    (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi) <|
    ZeroAtInftyContinuousMap.ext fun t => by
      simpa [toUnitIntervalMap_apply_eq_toContinuousMap_extendByZero] using DFunLike.congr_fun h t

theorem isometry_toUnitIntervalMap : Isometry (toUnitIntervalMap (A := A)) :=
  NonUnitalStarAlgHom.isometry toUnitIntervalMap toUnitIntervalMap_injective

/-- Evaluation at `1` as a `⋆`-homomorphism `CStarCone A →⋆ₙₐ[ℂ] A`. -/
abbrev evalOne : CStarCone A →⋆ₙₐ[ℂ] A :=
  ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A iocOne

theorem evalOne_apply (f : CStarCone A) : evalOne f = f iocOne := by simp [evalOne]

@[simp] theorem toUnitIntervalMap_apply_one (f : CStarCone A) :
    toUnitIntervalMap f 1 = evalOne f := by
  rw [← inclusion_Ioc_Icc_iocOne, toUnitIntervalMap_apply_inclusion, evalOne_apply]

@[simp] theorem toUnitIntervalMap_ofUnitIntervalMapOfZeroAtZero (g : C(I, A)) (hg0 : g 0 = 0) :
    toUnitIntervalMap (ofUnitIntervalMapOfZeroAtZero g hg0) = g := by
  rw [toUnitIntervalMap_apply_eq_toContinuousMap_extendByZero, ofUnitIntervalMapOfZeroAtZero]
  exact congrArg ZeroAtInftyContinuousMap.toContinuousMap <|
    ZeroAtInftyContinuousMap.extendByZero_restrictOfZeroOnComplRange
      (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi)
      (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g) _

@[simp] theorem ofUnitIntervalMapOfZeroAtZero_toUnitIntervalMap (f : CStarCone A) :
    ofUnitIntervalMapOfZeroAtZero (toUnitIntervalMap f) (toUnitIntervalMap_apply_zero f) = f := by
  have h : ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (toUnitIntervalMap f) =
      ZeroAtInftyContinuousMap.extendByZero
        (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi) f := by
    ext t; simp [toUnitIntervalMap_apply_eq_toContinuousMap_extendByZero]
  simpa only [ofUnitIntervalMapOfZeroAtZero, h] using
    ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange_extendByZero
      (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi) f

/-- `CStarCone A` is `⋆`-isomorphic to the closed two-sided kernel ideal of evaluation at `0` in
`C(unitInterval, A)`. -/
noncomputable def equivKerEvalZero :
    CStarCone A ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (ContinuousMap.evalNonUnitalStarAlgHom ℂ A (0 : I)) :=
  (ContinuousMap.restrictStarAlgEquivOfRangeComplSingleton ℂ A
    (isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi)
    (fun t => by rw [notMem_range_inclusion_Ioc_Icc_iff, Subtype.ext_iff]; rfl)).symm.trans
    (ContinuousMap.evalKerSubalgebraEquivKerEval I A (0 : I))

@[simp] theorem coe_equivKerEvalZero_apply (f : CStarCone A) :
    ((equivKerEvalZero f :
      TwoSidedIdeal.ker (ContinuousMap.evalNonUnitalStarAlgHom ℂ A (0 : I))) : C(I, A)) =
      toUnitIntervalMap f := by
  simp [equivKerEvalZero, toUnitIntervalMap_apply_eq_toContinuousMap_extendByZero]

@[simp] theorem equivKerEvalZero_symm_apply
    (g : TwoSidedIdeal.ker (ContinuousMap.evalNonUnitalStarAlgHom ℂ A (0 : I)))
    (x : Ioc (0 : ℝ) 1) :
    equivKerEvalZero.symm g x = (g : C(I, A)) (Set.inclusion Ioc_subset_Icc_self x) := by
  simp [equivKerEvalZero]

/-- The range of `toUnitIntervalMap` is the kernel of point evaluation at `0 : unitInterval`. -/
theorem mem_range_toUnitIntervalMap_iff {g : C(I, A)} :
    g ∈ range (toUnitIntervalMap (A := A)) ↔ g 0 = 0 := by
  refine ⟨fun ⟨f, hf⟩ => hf ▸ toUnitIntervalMap_apply_zero f, fun hg0 => ?_⟩
  refine ⟨equivKerEvalZero.symm ⟨g, (TwoSidedIdeal.mem_ker _).mpr ?_⟩, ?_⟩
  · simpa using hg0
  · rw [← coe_equivKerEvalZero_apply, equivKerEvalZero.apply_symm_apply]

theorem evalOne_linear (a : A) : evalOne (linear a) = a := by simp

/-- `linearCLM ℂ` is a continuous `ℂ`-linear right inverse to `evalOne`. -/
@[simp] theorem evalOne_comp_linearCLM :
    (evalOne (A := A)).toContinuousLinearMap.comp (linearCLM ℂ) =
      ContinuousLinearMap.id ℂ A := by
  ext a; simp

/-- Evaluation at `1` (`evalOne : CStarCone A →⋆ₙₐ[ℂ] A`) is surjective, with continuous linear
section `linearCLM ℂ`. -/
theorem evalOne_surjective : Function.Surjective (evalOne (A := A)) :=
  fun a => ⟨linear a, evalOne_linear a⟩

/-- The quotient of `CStarCone A` by the kernel of `evalOne` is `⋆`-isomorphic to `A`. -/
noncomputable def quotientKerEvalOneEquiv :
    CStarCone A ⧸ TwoSidedIdeal.ker (evalOne (A := A)) ≃⋆ₐ[ℂ] A :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective evalOne_surjective

@[simp] theorem quotientKerEvalOneEquiv_mk (f : CStarCone A) :
    quotientKerEvalOneEquiv (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (evalOne (A := A))) f) =
      f iocOne := by simp [quotientKerEvalOneEquiv]

/-- The inverse of `quotientKerEvalOneEquiv` sends `a : A` to the quotient class of `linear a`. -/
@[simp] theorem quotientKerEvalOneEquiv_symm_apply (a : A) :
    (quotientKerEvalOneEquiv (A := A)).symm a =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (evalOne (A := A))) (linear a) := by
  rw [StarAlgEquiv.symm_apply_eq, quotientKerEvalOneEquiv_mk, ← evalOne_apply, evalOne_linear]

/-- Functorial action of a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B` on cones. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : CStarCone A →⋆ₙₐ[ℂ] CStarCone B :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom (Ioc (0 : ℝ) 1) φ (map_continuous φ)

@[simp] theorem map_apply (φ : A →⋆ₙₐ[ℂ] B) (f : CStarCone A) (t : Ioc (0 : ℝ) 1) :
    map φ f t = φ (f t) := by simp [map]

@[simp] theorem map_id : map (.id ℂ A) = .id ℂ (CStarCone A) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_id (Ioc (0 : ℝ) 1)

theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp (Ioc (0 : ℝ) 1) φ ψ
    (map_continuous φ) (map_continuous ψ)

/-- Naturality of the cone quotient map `evalOne : CStarCone A →⋆ₙₐ[ℂ] A`. -/
@[simp] theorem evalOne_comp_map (φ : A →⋆ₙₐ[ℂ] B) : evalOne.comp (map φ) = φ.comp evalOne := by
  ext f; simp

/-- The cone path-algebra embedding `toUnitIntervalMap` commutes with postcomposition by a
`⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B`. -/
theorem toUnitIntervalMap_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    toUnitIntervalMap.comp (map φ) =
      (ContinuousMap.compNonUnitalStarAlgHom I φ (map_continuous φ)).comp toUnitIntervalMap := by
  have hnat :=
    ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp_extendByZeroNonUnitalStarAlgHom
      (isOpenEmbedding_inclusion_Ioc_Icc (a := (0 : ℝ)) (b := 1) isOpen_Ioi)
      φ (map_continuous φ)
  have hlift :
      (ContinuousMap.compNonUnitalStarAlgHom I φ (map_continuous φ)).comp
          (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ I A).symm.toNonUnitalStarAlgHom =
        (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ I B).symm.toNonUnitalStarAlgHom.comp
          (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom I φ (map_continuous φ)) := by
    ext f t; simp
  rw [toUnitIntervalMap, map, NonUnitalStarAlgHom.comp_assoc, ← hnat,
    ← NonUnitalStarAlgHom.comp_assoc, ← hlift, NonUnitalStarAlgHom.comp_assoc,
    toUnitIntervalMap]

end Basic

section Contraction

/-- Truncated shift `(t, s) ↦ max (s - t) 0` on `unitInterval × unitInterval`. -/
private noncomputable def truncatedShift : C(I × I, I) where
  toFun p := Set.projIcc (0 : ℝ) 1 zero_le_one ((p.2 : ℝ) - (p.1 : ℝ))
  continuous_toFun := continuous_projIcc.comp
    ((continuous_subtypeVal.comp continuous_snd).sub (continuous_subtypeVal.comp continuous_fst))

/-- The real value of `truncatedShift p` is `max (p.2 - p.1) 0`. -/
@[simp] private theorem coe_truncatedShift (p : I × I) :
    (truncatedShift p : ℝ) = max ((p.2 : ℝ) - (p.1 : ℝ)) 0 := by
  simp [truncatedShift, Set.coe_projIcc,
    min_eq_right ((sub_le_self _ p.1.property.1).trans p.2.property.2), max_comm]

@[simp] private theorem truncatedShift_zero_right (t : I) : truncatedShift (t, 0) = 0 :=
  Set.projIcc_of_le_left zero_le_one (by simpa using t.property.1)

@[simp] private theorem truncatedShift_zero_left (s : I) : truncatedShift (0, s) = s := by
  simp [truncatedShift]

@[simp] private theorem truncatedShift_one_left (s : I) : truncatedShift (1, s) = 0 :=
  Set.projIcc_of_le_left zero_le_one (sub_nonpos.mpr s.property.2)

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Continuous family `t ↦ φ_t(f)` in `CStarCone A` induced by precomposing
`toUnitIntervalMap f` with `truncatedShift`. -/
private noncomputable def contractionMap (f : CStarCone A) : C(I, CStarCone A) where
  toFun t := ofUnitIntervalMapOfZeroAtZero
    (((toUnitIntervalMap f).comp truncatedShift).curry t) (by
      rw [ContinuousMap.curry_apply, ContinuousMap.comp_apply, truncatedShift_zero_right,
        toUnitIntervalMap_apply_zero])
  continuous_toFun := by
    exact continuous_ofUnitIntervalMapOfZeroAtZero
      ((toUnitIntervalMap f).comp truncatedShift).curry.continuous _

@[simp] private theorem contractionMap_apply (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1) :
    contractionMap f t s =
      toUnitIntervalMap f (truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s)) := by
  simp [contractionMap]

/-- Explicit contraction homotopy on `CStarCone A` given by `φ_t(f)(s) = f(s - t)` for `s > t` and
`0` for `s ≤ t` (Blackadar, II.5.5.11). -/
noncomputable def contractionHomotopy :
    NonUnitalStarAlgHom.Homotopy (.id ℂ (CStarCone A)) (0 : CStarCone A →⋆ₙₐ[ℂ] CStarCone A) where
  toHom :=
    { toFun := contractionMap
      map_smul' c f := by ext t s; simp [map_smul]
      map_zero' := by ext t s; simp
      map_add' f g := by ext t s; simp [map_add]
      map_mul' f g := by ext t s; simp [map_mul]
      map_star' f := by ext t s; simp [map_star] }
  toHom_apply_zero f := by ext s; simp
  toHom_apply_one f := by ext s; simp

private theorem contractionHomotopy_toHom_apply (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1) :
    (contractionHomotopy (A := A)).toHom f t s =
      toUnitIntervalMap f (truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s)) :=
  contractionMap_apply f t s

@[simp]
theorem contractionHomotopy_toHom_apply_of_lt (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1)
    (hst : (t : ℝ) < (s : ℝ)) :
    (contractionHomotopy (A := A)).toHom f t s =
      f ⟨(s : ℝ) - (t : ℝ), sub_pos.mpr hst, (sub_le_self _ t.property.1).trans s.property.2⟩ := by
  have hshift : truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s) =
      Set.inclusion Ioc_subset_Icc_self ⟨(s : ℝ) - (t : ℝ), sub_pos.mpr hst,
        (sub_le_self _ t.property.1).trans s.property.2⟩ := by
    ext; simp [max_eq_left (sub_pos.mpr hst).le]
  rw [contractionHomotopy_toHom_apply, hshift, toUnitIntervalMap_apply_inclusion]

@[simp]
theorem contractionHomotopy_toHom_apply_of_le (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1)
    (hst : (s : ℝ) ≤ (t : ℝ)) : (contractionHomotopy (A := A)).toHom f t s = 0 := by
  have hshift : truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s) = 0 := by
    ext; simp [max_eq_right (sub_nonpos.mpr hst)]
  rw [contractionHomotopy_toHom_apply, hshift, toUnitIntervalMap_apply_zero]

/-- Every cone C⋆-algebra `CStarCone A` is contractible. -/
theorem isContractibleCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    IsContractibleCStarAlgebra (CStarCone A) := ⟨contractionHomotopy⟩

end Contraction

end CStarCone

namespace CStarSuspension

section Topological

/-- Restrict any cone element `f : CStarCone A` satisfying `f iocOne = 0` to `CStarSuspension A`.
-/
noncomputable def ofConeOfZeroAtOne {A : Type*} [TopologicalSpace A] [Zero A] (f : CStarCone A)
    (hf1 : f iocOne = 0) : CStarSuspension A :=
  ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio).isInducing
    f fun t ht => by
      obtain rfl : t = iocOne := by ext; simpa using (notMem_range_inclusion_Ioo_Ioc_iff t).mp ht
      exact hf1

@[simp] theorem ofConeOfZeroAtOne_apply {A : Type*} [TopologicalSpace A] [Zero A] (f : CStarCone A)
    (hf1 : f iocOne = 0) (x : Ioo (0 : ℝ) 1) :
    ofConeOfZeroAtOne f hf1 x = f (Set.inclusion Ioo_subset_Ioc_self x) := by
  simp [ofConeOfZeroAtOne]

/-- Restrict any continuous loop `g : C(unitInterval, A)` vanishing at both `0` and `1` to
`CStarSuspension A`. -/
noncomputable def ofUnitIntervalMapOfZeroAtEndpoints {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) (hg1 : g 1 = 0) : CStarSuspension A :=
  ofConeOfZeroAtOne (CStarCone.ofUnitIntervalMapOfZeroAtZero g hg0) (by simp [hg1])

@[simp] theorem ofUnitIntervalMapOfZeroAtEndpoints_apply {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (x : Ioo (0 : ℝ) 1) :
    ofUnitIntervalMapOfZeroAtEndpoints g hg0 hg1 x = g (Set.inclusion Ioo_subset_Icc_self x) := by
  simp [ofUnitIntervalMapOfZeroAtEndpoints]

end Topological

section PseudoMetric

/-- A continuous family `F : X → CStarCone A` vanishing at `1` induces a continuous map
`X → CStarSuspension A` via `ofConeOfZeroAtOne`. -/
theorem continuous_ofConeOfZeroAtOne {X A : Type*} [TopologicalSpace X]
    [PseudoMetricSpace A] [Zero A] {F : X → CStarCone A} (hF : Continuous F)
    (hF1 : ∀ x, F x iocOne = 0) :
    Continuous fun x => ofConeOfZeroAtOne (F x) (hF1 x) :=
  ZeroAtInftyContinuousMap.continuous_restrictOfZeroOnComplRange
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio).isInducing hF fun x t ht => by
      obtain rfl : t = iocOne := by ext; simpa using (notMem_range_inclusion_Ioo_Ioc_iff t).mp ht
      exact hF1 x

/-- A continuous family `F : X → C(unitInterval, A)` vanishing at both `0` and `1` induces a
continuous map `X → CStarSuspension A` via `ofUnitIntervalMapOfZeroAtEndpoints`. -/
theorem continuous_ofUnitIntervalMapOfZeroAtEndpoints {X A : Type*} [TopologicalSpace X]
    [PseudoMetricSpace A] [Zero A] {F : X → C(I, A)} (hF : Continuous F)
    (hF0 : ∀ x, F x 0 = 0) (hF1 : ∀ x, F x 1 = 0) :
    Continuous fun x => ofUnitIntervalMapOfZeroAtEndpoints (F x) (hF0 x) (hF1 x) :=
  continuous_ofConeOfZeroAtOne (CStarCone.continuous_ofUnitIntervalMapOfZeroAtZero hF hF0)
    fun x => by simp [hF1 x]

end PseudoMetric

section EquivReal

variable {𝕜 A : Type*} [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A]
  [StarAddMonoid A] [ContinuousStar A] [SMulZeroClass 𝕜 A] [ContinuousConstSMul 𝕜 A]

/-- Involutive orientation-reversing `⋆`-automorphism `f ↦ (t ↦ f (1 - t))` on
`CStarSuspension A`. -/
noncomputable def symmEquiv (𝕜 A : Type*) [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
    [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [SMulZeroClass 𝕜 A]
    [ContinuousConstSMul 𝕜 A] : CStarSuspension A ≃⋆ₐ[𝕜] CStarSuspension A :=
  ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv 𝕜 A iooSymmHomeomorph

@[simp] theorem symmEquiv_apply (f : CStarSuspension A) (x : Ioo (0 : ℝ) 1) :
    symmEquiv 𝕜 A f x = f (iooSymmHomeomorph x) := by
  simp [symmEquiv]

@[simp] theorem symmEquiv_symm : (symmEquiv 𝕜 A).symm = symmEquiv 𝕜 A := by
  ext f x; simp [symmEquiv]

@[simp] theorem symmEquiv_symmEquiv (f : CStarSuspension A) :
    symmEquiv 𝕜 A (symmEquiv 𝕜 A f) = f := by
  nth_rw 1 [← symmEquiv_symm (𝕜 := 𝕜) (A := A)]
  exact (symmEquiv 𝕜 A).symm_apply_apply f

/-- Orientation-preserving `⋆`-isomorphism `CStarSuspension A ≃⋆ₐ[𝕜] C₀(ℝ, A)` induced by
`iooZeroOneHomeomorphReal`. -/
noncomputable def equivReal (𝕜 A : Type*) [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
    [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [SMulZeroClass 𝕜 A]
    [ContinuousConstSMul 𝕜 A] : CStarSuspension A ≃⋆ₐ[𝕜] C₀(ℝ, A) :=
  ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv 𝕜 A iooZeroOneHomeomorphReal

@[simp] theorem equivReal_apply (f : CStarSuspension A) (y : ℝ) :
    equivReal 𝕜 A f y = f (iooZeroOneHomeomorphReal.symm y) := by simp [equivReal]

@[simp] theorem equivReal_symm_apply (f : C₀(ℝ, A)) (x : Ioo (0 : ℝ) 1) :
    (equivReal 𝕜 A).symm f x = f (Real.tan (Real.pi * ((x : ℝ) - 2⁻¹))) := by simp [equivReal]

end EquivReal

section Basic

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Isometric `⋆`-homomorphism embedding `CStarSuspension A` into `CStarCone A` by setting the
value at `1` to `0`. -/
noncomputable def toCone : CStarSuspension A →⋆ₙₐ[ℂ] CStarCone A :=
  ZeroAtInftyContinuousMap.extendByZeroNonUnitalStarAlgHom ℂ A
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio)

@[simp] theorem toCone_apply_inclusion (f : CStarSuspension A) (x : Ioo (0 : ℝ) 1) :
    toCone f (Set.inclusion Ioo_subset_Ioc_self x) = f x := by simp [toCone]

@[simp] theorem toCone_apply_iocOne (f : CStarSuspension A) : toCone f iocOne = 0 := by
  rw [toCone, ZeroAtInftyContinuousMap.coe_extendByZeroNonUnitalStarAlgHom]
  exact ZeroAtInftyContinuousMap.extendByZero_apply_of_notMem
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio) f
    ((notMem_range_inclusion_Ioo_Ioc_iff iocOne).mpr coe_iocOne)

theorem evalOne_toCone (f : CStarSuspension A) : CStarCone.evalOne (toCone f) = 0 := by simp

@[simp] theorem evalOne_comp_toCone : (CStarCone.evalOne (A := A)).comp toCone = 0 :=
  NonUnitalStarAlgHom.ext evalOne_toCone

theorem toCone_injective : Function.Injective (toCone (A := A)) := by
  rw [toCone, ZeroAtInftyContinuousMap.coe_extendByZeroNonUnitalStarAlgHom]
  exact ZeroAtInftyContinuousMap.extendByZero_injective
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio)

theorem isometry_toCone : Isometry (toCone (A := A)) :=
  NonUnitalStarAlgHom.isometry toCone toCone_injective

/-- `CStarSuspension A` is `⋆`-isomorphic to the kernel of `CStarCone.evalOne`. -/
noncomputable def equivKerEvalOne :
    CStarSuspension A ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (CStarCone.evalOne (A := A)) :=
  ZeroAtInftyContinuousMap.equivKerEvalOfRangeComplSingleton A
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio)
    fun t => by rw [notMem_range_inclusion_Ioo_Ioc_iff, Subtype.ext_iff, coe_iocOne]

@[simp] theorem coe_equivKerEvalOne_apply (f : CStarSuspension A) :
    ((equivKerEvalOne f : TwoSidedIdeal.ker (CStarCone.evalOne (A := A))) : CStarCone A) =
      toCone f := by
  rw [equivKerEvalOne, ZeroAtInftyContinuousMap.coe_equivKerEvalOfRangeComplSingleton_apply,
    toCone, ZeroAtInftyContinuousMap.coe_extendByZeroNonUnitalStarAlgHom]

@[simp] theorem equivKerEvalOne_symm_apply
    (g : TwoSidedIdeal.ker (CStarCone.evalOne (A := A))) (x : Ioo (0 : ℝ) 1) :
    equivKerEvalOne.symm g x = (g : CStarCone A) (Set.inclusion Ioo_subset_Ioc_self x) := by
  simp [equivKerEvalOne]

@[simp] theorem toCone_ofConeOfZeroAtOne (f : CStarCone A) (hf1 : f iocOne = 0) :
    toCone (ofConeOfZeroAtOne f hf1) = f := by
  rw [toCone, ZeroAtInftyContinuousMap.coe_extendByZeroNonUnitalStarAlgHom, ofConeOfZeroAtOne]
  exact ZeroAtInftyContinuousMap.extendByZero_restrictOfZeroOnComplRange
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio) f _

@[simp] theorem ofConeOfZeroAtOne_toCone (g : CStarSuspension A) :
    ofConeOfZeroAtOne (toCone g) (toCone_apply_iocOne g) = g := by
  simp only [ofConeOfZeroAtOne, toCone,
    ZeroAtInftyContinuousMap.coe_extendByZeroNonUnitalStarAlgHom]
  exact ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange_extendByZero
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio) g

/-- The range of `toCone` is the kernel of point evaluation at `1` (`CStarCone.evalOne`). -/
theorem mem_range_toCone_iff {f : CStarCone A} :
    f ∈ range (toCone (A := A)) ↔ CStarCone.evalOne f = 0 := by
  refine ⟨fun ⟨g, hg⟩ => hg ▸ evalOne_toCone g, fun hf1 => ?_⟩
  refine ⟨equivKerEvalOne.symm ⟨f, (TwoSidedIdeal.mem_ker _).mpr hf1⟩, ?_⟩
  rw [← coe_equivKerEvalOne_apply, equivKerEvalOne.apply_symm_apply]

/-- Isometric `⋆`-homomorphism embedding `CStarSuspension A` into `C(unitInterval, A)` as
continuous loops vanishing at `0` and `1`. -/
noncomputable def toLoopMap : CStarSuspension A →⋆ₙₐ[ℂ] C(I, A) :=
  CStarCone.toUnitIntervalMap.comp toCone

@[simp] theorem toLoopMap_apply_inclusion (f : CStarSuspension A) (x : Ioo (0 : ℝ) 1) :
    toLoopMap f (Set.inclusion Ioo_subset_Icc_self x) = f x := by
  have h : Set.inclusion Ioo_subset_Icc_self x =
      Set.inclusion Ioc_subset_Icc_self (Set.inclusion Ioo_subset_Ioc_self x) := rfl
  rw [toLoopMap, NonUnitalStarAlgHom.comp_apply, h, CStarCone.toUnitIntervalMap_apply_inclusion,
    toCone_apply_inclusion]

@[simp] theorem toLoopMap_apply_zero (f : CStarSuspension A) : toLoopMap f 0 = 0 := by
  simp [toLoopMap]

@[simp] theorem toLoopMap_apply_one (f : CStarSuspension A) : toLoopMap f 1 = 0 := by
  simp [toLoopMap]

theorem toLoopMap_injective : Function.Injective (toLoopMap (A := A)) :=
  CStarCone.toUnitIntervalMap_injective.comp toCone_injective

theorem isometry_toLoopMap : Isometry (toLoopMap (A := A)) :=
  NonUnitalStarAlgHom.isometry toLoopMap toLoopMap_injective

@[simp] theorem toLoopMap_ofUnitIntervalMapOfZeroAtEndpoints (g : C(I, A)) (hg0 : g 0 = 0)
    (hg1 : g 1 = 0) :
    toLoopMap (ofUnitIntervalMapOfZeroAtEndpoints g hg0 hg1) = g := by
  rw [toLoopMap, NonUnitalStarAlgHom.comp_apply, ofUnitIntervalMapOfZeroAtEndpoints,
    toCone_ofConeOfZeroAtOne, CStarCone.toUnitIntervalMap_ofUnitIntervalMapOfZeroAtZero]

@[simp] theorem ofUnitIntervalMapOfZeroAtEndpoints_toLoopMap (f : CStarSuspension A) :
    ofUnitIntervalMapOfZeroAtEndpoints (toLoopMap f) (toLoopMap_apply_zero f)
      (toLoopMap_apply_one f) = f :=
  toLoopMap_injective (toLoopMap_ofUnitIntervalMapOfZeroAtEndpoints _ _ _)

/-- The range of `toLoopMap` is the set of continuous loops on `unitInterval` vanishing at both `0`
and `1`. -/
theorem mem_range_toLoopMap_iff {g : C(I, A)} :
    g ∈ range (toLoopMap (A := A)) ↔ g 0 = 0 ∧ g 1 = 0 :=
  ⟨fun ⟨f, hf⟩ => hf ▸ ⟨toLoopMap_apply_zero f, toLoopMap_apply_one f⟩,
    fun ⟨hg0, hg1⟩ =>
      ⟨ofUnitIntervalMapOfZeroAtEndpoints g hg0 hg1,
        toLoopMap_ofUnitIntervalMapOfZeroAtEndpoints g hg0 hg1⟩⟩

/-- `toLoopMap` intertwines orientation reversal `symmEquiv ℂ A` on `CStarSuspension A` with
precomposition by `unitInterval.symmHomeomorph` (`t ↦ 1 - t`) on `C(unitInterval, A)`. -/
theorem toLoopMap_comp_symmEquiv :
    toLoopMap.comp (symmEquiv ℂ A).toNonUnitalStarAlgHom =
      (unitInterval.symmHomeomorph.compStarAlgEquivOfNonUnital' ℂ A).toNonUnitalStarAlgHom.comp
        toLoopMap := by
  ext f : 1
  refine DFunLike.coe_injective <| eq_of_eq_at_left_endpoint_of_eq_on_Ioc
    (fun t ht => by obtain rfl : t = 0 := Subtype.ext ht; simp) ?_
  intro u
  have hu := eq_of_eq_at_right_endpoint_of_eq_on_Ioo
    (g₁ := fun v : Ioc (0 : ℝ) 1 =>
      toLoopMap (symmEquiv ℂ A f) (Set.inclusion Ioc_subset_Icc_self v))
    (g₂ := fun v : Ioc (0 : ℝ) 1 =>
      toLoopMap f (σ (Set.inclusion Ioc_subset_Icc_self v)))
    (fun v hv => by
      obtain rfl : v = iocOne := Subtype.ext (hv.trans coe_iocOne.symm)
      simp)
    (fun x => by
      have hinc : Set.inclusion Ioc_subset_Icc_self (Set.inclusion Ioo_subset_Ioc_self x) =
          Set.inclusion Ioo_subset_Icc_self x := rfl
      rw [hinc, ← inclusion_Ioo_Icc_iooSymmHomeomorph, toLoopMap_apply_inclusion,
        toLoopMap_apply_inclusion, symmEquiv_apply])
  simpa using congrFun hu u

@[simp] theorem toLoopMap_symmEquiv (f : CStarSuspension A) :
    toLoopMap (symmEquiv ℂ A f) =
      unitInterval.symmHomeomorph.compStarAlgEquivOfNonUnital' ℂ A (toLoopMap f) :=
  DFunLike.congr_fun toLoopMap_comp_symmEquiv f

/-- Functorial action of a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B` on suspensions. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : CStarSuspension A →⋆ₙₐ[ℂ] CStarSuspension B :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom (Ioo (0 : ℝ) 1) φ (map_continuous φ)

@[simp] theorem map_apply (φ : A →⋆ₙₐ[ℂ] B) (f : CStarSuspension A) (t : Ioo (0 : ℝ) 1) :
    map φ f t = φ (f t) := by simp [map]

@[simp] theorem map_id : map (.id ℂ A) = .id ℂ (CStarSuspension A) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_id (Ioo (0 : ℝ) 1)

theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp (Ioo (0 : ℝ) 1) φ ψ
    (map_continuous φ) (map_continuous ψ)

/-- Naturality of the suspension inclusion `toCone : CStarSuspension A →⋆ₙₐ[ℂ] CStarCone A`. -/
theorem toCone_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    toCone.comp (map φ) = (CStarCone.map φ).comp toCone :=
  (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp_extendByZeroNonUnitalStarAlgHom
    (isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio) φ (map_continuous φ)).symm

/-- The suspension loop-space embedding `toLoopMap` commutes with postcomposition by a
`⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B`. -/
theorem toLoopMap_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    toLoopMap.comp (map φ) =
      (ContinuousMap.compNonUnitalStarAlgHom I φ (map_continuous φ)).comp toLoopMap := by
  rw [toLoopMap, NonUnitalStarAlgHom.comp_assoc, toCone_comp_map,
    ← NonUnitalStarAlgHom.comp_assoc, CStarCone.toUnitIntervalMap_comp_map,
    NonUnitalStarAlgHom.comp_assoc]; rfl

/-- The inclusion `CStarSuspension A →⋆ₙₐ[ℂ] CStarCone A` is null-homotopic (the suspension is
subcontractible inside the cone). -/
noncomputable def toConeContractionHomotopy :
    NonUnitalStarAlgHom.Homotopy (toCone (A := A)) 0 where
  toHom := (CStarCone.contractionHomotopy (A := A)).toHom.comp toCone
  toHom_apply_zero _ := by simp
  toHom_apply_one _ := by simp

/-- Evaluating `toConeContractionHomotopy` at time `t` equals `CStarCone.contractionHomotopy.eval t`
restricted along `toCone`. -/
@[simp] theorem eval_toConeContractionHomotopy (t : I) :
    (toConeContractionHomotopy (A := A)).eval t =
      ((CStarCone.contractionHomotopy (A := A)).eval t).comp toCone := by
  ext f; simp [toConeContractionHomotopy]

/-- The canonical inclusion `toCone : CStarSuspension A →⋆ₙₐ[ℂ] CStarCone A` is homotopic to zero
(even though `CStarSuspension A` itself need not be contractible). -/
theorem toCone_homotopic_zero : NonUnitalStarAlgHom.Homotopic (toCone (A := A)) 0 :=
  ⟨toConeContractionHomotopy⟩

end Basic

section NonContractibleComplex

/-- The winding-number-`1` loop on `unitInterval` shifted by `-1`, vanishing at `0` and `1`. -/
private noncomputable def windingQuasiUnitaryMap : C(I, ℂ) where
  toFun s := ((AddCircle.homeomorphCircle one_ne_zero
    (AddCircle.zsmulLoop (1 : ℝ) 0 1 s) : Circle) : ℂ) - 1
  continuous_toFun := by fun_prop

private theorem windingQuasiUnitaryMap_zero : windingQuasiUnitaryMap 0 = 0 := by
  simp [windingQuasiUnitaryMap, AddCircle.homeomorphCircle_apply]

private theorem windingQuasiUnitaryMap_one : windingQuasiUnitaryMap 1 = 0 := by
  simp [windingQuasiUnitaryMap, AddCircle.homeomorphCircle_apply]

/-- The winding-number-`1` quasi-unitary generator in `CStarSuspension ℂ`. -/
private noncomputable def windingQuasiUnitary : CStarSuspension ℂ :=
  ofUnitIntervalMapOfZeroAtEndpoints windingQuasiUnitaryMap windingQuasiUnitaryMap_zero
    windingQuasiUnitaryMap_one

private theorem toLoopMap_windingQuasiUnitary :
    toLoopMap windingQuasiUnitary = windingQuasiUnitaryMap :=
  toLoopMap_ofUnitIntervalMapOfZeroAtEndpoints _ _ _

private theorem windingQuasiUnitary_relation :
    star windingQuasiUnitary + windingQuasiUnitary +
      star windingQuasiUnitary * windingQuasiUnitary = 0 := by
  apply toLoopMap_injective
  ext s
  set u : Circle := AddCircle.homeomorphCircle one_ne_zero (AddCircle.zsmulLoop (1 : ℝ) 0 1 s)
  have hu : star (u : ℂ) * (u : ℂ) = 1 := by simp [mul_comm, Complex.mul_conj]
  simp only [map_add, map_mul, map_star, map_zero, toLoopMap_windingQuasiUnitary,
    ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply,
    ContinuousMap.zero_apply, windingQuasiUnitaryMap, ContinuousMap.coe_mk]
  rw [star_sub, star_one]; linear_combination hu

section NullHomotopy

variable (H : NonUnitalStarAlgHom.Homotopy (.id ℂ (CStarSuspension ℂ))
  (0 : CStarSuspension ℂ →⋆ₙₐ[ℂ] CStarSuspension ℂ))

/-- Complex-valued continuous square `(t, s) ↦ toLoopMap (H_t(windingQuasiUnitary)) s` induced by
a null-homotopy `H` of `CStarSuspension ℂ`. -/
private noncomputable def windingComplexSquare : C(I × I, ℂ) :=
  ((ContinuousMap.compNonUnitalStarAlgHom I (toLoopMap (A := ℂ))
      (map_continuous (toLoopMap (A := ℂ))))
    (H.toHom windingQuasiUnitary)).uncurry

private theorem windingComplexSquare_apply (p : I × I) :
    windingComplexSquare H p = toLoopMap (H.toHom windingQuasiUnitary p.1) p.2 := by
  simp [windingComplexSquare, Function.uncurry]

private theorem windingComplexSquare_relation (p : I × I) :
    star (windingComplexSquare H p) + windingComplexSquare H p +
      star (windingComplexSquare H p) * windingComplexSquare H p = 0 := by
  have hrel := congrArg (fun x => toLoopMap (H.eval p.1 x) p.2) windingQuasiUnitary_relation
  simpa only [map_add, map_mul, map_star, map_zero, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.zero_apply,
    NonUnitalStarAlgHom.Homotopy.eval_apply, ← windingComplexSquare_apply] using hrel

/-- Circle-valued continuous square `(t, s) ↦ toLoopMap (H_t(windingQuasiUnitary)) s + 1` induced
by a null-homotopy `H` of `CStarSuspension ℂ`. -/
private noncomputable def windingCircleSquare : C(I × I, Circle) :=
  ⟨fun p => ⟨windingComplexSquare H p + 1, by
    have hmul : star (windingComplexSquare H p + 1) * (windingComplexSquare H p + 1) = 1 := by
      rw [star_add, star_one]; linear_combination windingComplexSquare_relation H p
    have hnorm_sq : ‖windingComplexSquare H p + 1‖ * ‖windingComplexSquare H p + 1‖ = 1 := by
      simpa only [CStarRing.norm_star_mul_self, norm_one] using congrArg norm hmul
    exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (windingComplexSquare H p + 1)])⟩,
    Continuous.subtype_mk ((windingComplexSquare H).continuous.add continuous_const) _⟩

private theorem coe_windingCircleSquare (t s : I) :
    (windingCircleSquare H (t, s) : ℂ) = toLoopMap (H.toHom windingQuasiUnitary t) s + 1 :=
  congrArg (· + 1) (windingComplexSquare_apply H (t, s))

/-- Transport a null-homotopy of `.id ℂ (CStarSuspension ℂ)` along `windingQuasiUnitary` to a
path homotopy from the winding-number-`1` loop on `AddCircle 1` to the constant loop. -/
private noncomputable def windingNullHomotopy :
    Path.Homotopy (AddCircle.zsmulLoop (1 : ℝ) 0 1)
      (Path.refl ((0 : ℝ) : AddCircle (1 : ℝ))) := by
  let eCircle := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let U := windingCircleSquare H
  let W : C(I × I, AddCircle (1 : ℝ)) :=
    (ContinuousMap.mk eCircle.symm eCircle.continuous_symm).comp U
  have he1 : eCircle.symm 1 = (0 : AddCircle (1 : ℝ)) :=
    eCircle.symm_apply_eq.mpr (by simp [eCircle, AddCircle.homeomorphCircle_apply])
  exact
    { toContinuousMap := W
      map_zero_left s := by
        have hU0 : U (0, s) = eCircle (AddCircle.zsmulLoop (1 : ℝ) 0 1 s) := by
          apply Circle.ext; rw [coe_windingCircleSquare]
          simp [toLoopMap_windingQuasiUnitary, windingQuasiUnitaryMap, eCircle]
        simp [W, hU0]
      map_one_left s := by
        have hU1 : U (1, s) = 1 := by apply Circle.ext; rw [coe_windingCircleSquare]; simp
        simp [W, hU1, he1]
      prop' t s hs := by
        have hUs : U (t, s) = 1 := by
          apply Circle.ext; rw [coe_windingCircleSquare]
          rcases hs with rfl | rfl <;> simp [toLoopMap_apply_zero, toLoopMap_apply_one]
        rcases hs with rfl | rfl <;> simp [W, hUs, he1] }

end NullHomotopy

/-- `CStarSuspension ℂ = C₀((0, 1), ℂ)` is not contractible (Blackadar, II.5.5.11): any homotopy
from `.id` to `0` transports the quasi-unitary loop `s ↦ exp(2πis) - 1` to a null-homotopy of the
winding-number-`1` loop in `AddCircle 1`. -/
theorem not_isContractibleCStarAlgebra_complex :
    ¬IsContractibleCStarAlgebra (CStarSuspension ℂ) := by
  rintro ⟨H⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfg : (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (1 : ℝ) 0 1)) :
        FundamentalGroup (AddCircle (1 : ℝ)) (0 : ℝ)) = 1 :=
    (congrArg FundamentalGroup.fromPath (Quotient.sound ⟨windingNullHomotopy H⟩)).trans
      FundamentalGroup.one_def.symm
  have hw := congrArg (AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : ℝ))) hfg
  rw [AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1] at hw
  simp [AddCircle.windingNumber] at hw

end NonContractibleComplex

end CStarSuspension

/-- `C₀(ℝ, ℂ)` is not contractible. -/
theorem not_isContractibleCStarAlgebra_zeroAtInfty_real : ¬IsContractibleCStarAlgebra C₀(ℝ, ℂ) :=
  fun h =>
    CStarSuspension.not_isContractibleCStarAlgebra_complex
      ((IsContractibleCStarAlgebra.iff_of_starAlgEquiv (CStarSuspension.equivReal ℂ ℂ)).mpr h)

end TauCeti
