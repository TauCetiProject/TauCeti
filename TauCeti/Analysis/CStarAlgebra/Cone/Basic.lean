/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.ContinuousMap.EvalKer
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanHomeomorph
public import TauCeti.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
public import TauCeti.Topology.UnitInterval.Basic

/-!
# Cone and suspension C⋆-algebras

For a non-unital complex C⋆-algebra `A`, the cone and suspension C⋆-algebras are
`CStarCone A := C₀(Set.Ioc (0 : ℝ) 1, A)` and `CStarSuspension A := C₀(Set.Ioo (0 : ℝ) 1, A)`,
with the supremum norm and pointwise `⋆`-algebra operations (Blackadar, *Operator Algebras*,
II.5.5.10). Cone functions are the paths `[0, 1] → A` vanishing at `0`, the cone quotient is
evaluation at `1`, and its kernel is the suspension.

## Main declarations

* `TauCeti.CStarCone` and `TauCeti.CStarSuspension`: `C₀((0, 1], A)` and `C₀((0, 1), A)`.
* `TauCeti.CStarCone.toUnitIntervalMap`, `TauCeti.CStarCone.mem_range_toUnitIntervalMap_iff` and
  `TauCeti.CStarCone.equivKerEvalZero`: the isometric `⋆`-embedding into `C(unitInterval, A)` and
  the `⋆`-isomorphism onto the kernel of evaluation at `0`.
* `TauCeti.CStarCone.evalOne`, `TauCeti.CStarCone.linearCLM`,
  `TauCeti.CStarCone.quotientKerEvalOneEquiv`, `TauCeti.CStarSuspension.toCone`,
  `TauCeti.CStarSuspension.equivKerEvalOne`, `TauCeti.CStarSuspension.mem_range_toCone_iff` and
  `TauCeti.CStarSuspension.exact_toCone_evalOne`: the exact sequence
  `0 → CStarSuspension A → CStarCone A → A → 0`, with the isometric linear section
  `a ↦ (t ↦ t • a)` of `evalOne`.
* `TauCeti.CStarSuspension.toUnitIntervalMap`: the isometric `⋆`-embedding of the suspension into
  `C(unitInterval, A)` as the loops vanishing at `0` and `1`.
* `TauCeti.CStarCone.map` and `TauCeti.CStarSuspension.map`: functoriality for
  `⋆`-homomorphisms, natural for `evalOne`, `toCone` and both `toUnitIntervalMap`s.
* `TauCeti.CStarSuspension.symmEquiv` and `TauCeti.CStarSuspension.equivReal`: the orientation
  reversal `t ↦ 1 - t` and the `⋆`-isomorphism `CStarSuspension A ≃⋆ₐ[𝕜] C₀(ℝ, A)` through
  `t ↦ tan(π(t - 1/2))`.
* `TauCeti.CStarSuspension.doubleEquivComplex`: the `⋆`-isomorphism
  `CStarSuspension (CStarSuspension A) ≃⋆ₐ[𝕜] C₀(ℂ, A)` through
  `(s, t) ↦ tan(π(s - 1/2)) + i tan(π(t - 1/2))`, with `s` the variable of the outer suspension.
* `TauCeti.CStarSuspension.reparam`: the reparametrization `f ↦ f ∘ γ` along a continuous map
  `γ : unitInterval → unitInterval` sending `0` and `1` to endpoints, a `⋆`-endomorphism.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.10–II.5.5.11.
-/

public section

open Set Topology unitInterval
open scoped CStarAlgebra ZeroAtInfty

namespace TauCeti

/-- The cone `C₀((0, 1], A)` of a topological space with zero (in particular, a C⋆-algebra). -/
abbrev CStarCone (A : Type*) [TopologicalSpace A] [Zero A] : Type _ := C₀(Ioc (0 : ℝ) 1, A)

/-- The suspension `C₀((0, 1), A)` of a topological space with zero (in particular, a
C⋆-algebra). -/
abbrev CStarSuspension (A : Type*) [TopologicalSpace A] [Zero A] : Type _ :=
  C₀(Ioo (0 : ℝ) 1, A)

namespace CStarCone

section Topological

/-- Restrict a continuous map `g : C(unitInterval, A)` with `g 0 = 0` to `CStarCone A`. -/
noncomputable def ofUnitIntervalMap {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) : CStarCone A :=
  ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange
    isOpenEmbedding_inclusion_Ioc_Icc_unitInterval.isInducing
    (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g) fun t ht => by
      obtain rfl := (notMem_range_inclusion_Ioc_Icc_unitInterval_iff t).mp ht
      simpa using hg0

@[simp] theorem ofUnitIntervalMap_apply {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) (x : Ioc (0 : ℝ) 1) :
    ofUnitIntervalMap g hg0 x = g (Set.inclusion Ioc_subset_Icc_self x) := by
  simp [ofUnitIntervalMap]

/-- The linear cone element `t ↦ t • a`. -/
noncomputable def linear {A : Type*} [TopologicalSpace A] [Zero A] [SMulWithZero ℝ A]
    [ContinuousSMul ℝ A] (a : A) : CStarCone A :=
  ofUnitIntervalMap ⟨fun t : I => (t : ℝ) • a, continuous_subtypeVal.smul continuous_const⟩
    (by simp)

@[simp] theorem linear_apply {A : Type*} [TopologicalSpace A] [Zero A] [SMulWithZero ℝ A]
    [ContinuousSMul ℝ A] (a : A) (t : Ioc (0 : ℝ) 1) : linear a t = (t : ℝ) • a := by
  simp [linear]

@[simp] theorem norm_linear {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A] (a : A) :
    ‖linear a‖ = ‖a‖ :=
  le_antisymm ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg a)).mpr fun t => by
    rw [linear_apply, norm_smul, Real.norm_of_nonneg t.property.1.le]
    exact mul_le_of_le_one_left (norm_nonneg a) t.property.2)
    (by simpa only [linear_apply, Ioc.coe_one, one_smul] using
      ZeroAtInftyContinuousMap.norm_coe_le_norm (linear a) 1)

/-- The linear cone map `a ↦ (t ↦ t • a)` as an isometric continuous `𝕜`-linear map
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

theorem isometry_linearCLM (𝕜 : Type*) {A : Type*} [SeminormedAddCommGroup A]
    [NormedSpace ℝ A] [Semiring 𝕜] [Module 𝕜 A] [SMulCommClass ℝ 𝕜 A]
    [ContinuousConstSMul 𝕜 A] : Isometry (linearCLM 𝕜 (A := A)) :=
  AddMonoidHomClass.isometry_of_norm (linearCLM 𝕜 (A := A)) norm_linear

/-- A continuous family `F : X → C(unitInterval, A)` vanishing at `0` gives a continuous family
in `CStarCone A`. -/
theorem continuous_ofUnitIntervalMap {X A : Type*} [TopologicalSpace X]
    [PseudoMetricSpace A] [Zero A] {F : X → C(I, A)} (hF : Continuous F)
    (hF0 : ∀ x, F x 0 = 0) :
    Continuous fun x => ofUnitIntervalMap (F x) (hF0 x) :=
  ZeroAtInftyContinuousMap.continuous_restrictOfZeroOnComplRange
    isOpenEmbedding_inclusion_Ioc_Icc_unitInterval.isInducing
    (ContinuousMap.isometry_liftZeroAtInfty.continuous.comp hF)
    fun x t ht => by
      obtain rfl := (notMem_range_inclusion_Ioc_Icc_unitInterval_iff t).mp ht
      simpa using hF0 x

end Topological

section Basic

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- The isometric `⋆`-homomorphism embedding `CStarCone A` into `C(unitInterval, A)` as the
continuous maps vanishing at `0`. -/
noncomputable def toUnitIntervalMap : CStarCone A →⋆ₙₐ[ℂ] C(I, A) :=
  (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ I A).symm.toNonUnitalStarAlgHom.comp
    (ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ A
      isOpenEmbedding_inclusion_Ioc_Icc_unitInterval)

theorem toUnitIntervalMap_eq_extendZero (f : CStarCone A) :
    toUnitIntervalMap f =
      (ZeroAtInftyContinuousMap.extendZero
        isOpenEmbedding_inclusion_Ioc_Icc_unitInterval f).toContinuousMap := by
  ext t; simp [toUnitIntervalMap]

@[simp] theorem toUnitIntervalMap_apply_inclusion (f : CStarCone A) (x : Ioc (0 : ℝ) 1) :
    toUnitIntervalMap f (Set.inclusion Ioc_subset_Icc_self x) = f x := by
  rw [toUnitIntervalMap_eq_extendZero]
  exact ZeroAtInftyContinuousMap.extendZero_apply _ f x

@[simp] theorem toUnitIntervalMap_apply_zero (f : CStarCone A) : toUnitIntervalMap f 0 = 0 := by
  rw [toUnitIntervalMap_eq_extendZero]
  exact ZeroAtInftyContinuousMap.extendZero_apply_of_notMem_range _ f
    ((notMem_range_inclusion_Ioc_Icc_unitInterval_iff 0).mpr rfl)

theorem toUnitIntervalMap_injective : Function.Injective (toUnitIntervalMap (A := A)) :=
  fun f g h => ZeroAtInftyContinuousMap.extendZero_injective
    isOpenEmbedding_inclusion_Ioc_Icc_unitInterval <|
    ZeroAtInftyContinuousMap.ext fun t => by
      simpa [toUnitIntervalMap_eq_extendZero] using DFunLike.congr_fun h t

theorem isometry_toUnitIntervalMap : Isometry (toUnitIntervalMap (A := A)) :=
  NonUnitalStarAlgHom.isometry toUnitIntervalMap toUnitIntervalMap_injective

/-- Evaluation at `1` as a `⋆`-homomorphism `CStarCone A →⋆ₙₐ[ℂ] A`: the cone quotient map. -/
noncomputable abbrev evalOne : CStarCone A →⋆ₙₐ[ℂ] A :=
  ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A 1

theorem evalOne_apply (f : CStarCone A) : evalOne f = f 1 :=
  ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom_apply ℂ A 1 f

@[simp] theorem toUnitIntervalMap_apply_one (f : CStarCone A) :
    toUnitIntervalMap f 1 = evalOne f := by
  rw [← inclusion_Ioc_Icc_one, toUnitIntervalMap_apply_inclusion, evalOne_apply]

@[simp] theorem toUnitIntervalMap_ofUnitIntervalMap (g : C(I, A)) (hg0 : g 0 = 0) :
    toUnitIntervalMap (ofUnitIntervalMap g hg0) = g := by
  rw [toUnitIntervalMap_eq_extendZero, ofUnitIntervalMap]
  exact congrArg ZeroAtInftyContinuousMap.toContinuousMap <|
    ZeroAtInftyContinuousMap.extendZero_restrictOfZeroOnComplRange
      isOpenEmbedding_inclusion_Ioc_Icc_unitInterval
      (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g) _

@[simp] theorem ofUnitIntervalMap_toUnitIntervalMap (f : CStarCone A) :
    ofUnitIntervalMap (toUnitIntervalMap f) (toUnitIntervalMap_apply_zero f) = f :=
  toUnitIntervalMap_injective (toUnitIntervalMap_ofUnitIntervalMap _ _)

/-- `CStarCone A` is `⋆`-isomorphic to the kernel of evaluation at `0` in `C(unitInterval, A)`. -/
noncomputable def equivKerEvalZero :
    CStarCone A ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (ContinuousMap.evalNonUnitalStarAlgHom ℂ A (0 : I)) :=
  (ContinuousMap.restrictStarAlgEquivOfRangeComplSingleton ℂ A
    isOpenEmbedding_inclusion_Ioc_Icc_unitInterval
    notMem_range_inclusion_Ioc_Icc_unitInterval_iff).symm.trans
    (ContinuousMap.evalKerSubalgebraEquivKerEval I A (0 : I))

@[simp] theorem coe_equivKerEvalZero_apply (f : CStarCone A) :
    ((equivKerEvalZero f :
      TwoSidedIdeal.ker (ContinuousMap.evalNonUnitalStarAlgHom ℂ A (0 : I))) : C(I, A)) =
      toUnitIntervalMap f := by
  simp [equivKerEvalZero, toUnitIntervalMap_eq_extendZero]

@[simp] theorem equivKerEvalZero_symm_apply
    (g : TwoSidedIdeal.ker (ContinuousMap.evalNonUnitalStarAlgHom ℂ A (0 : I)))
    (x : Ioc (0 : ℝ) 1) :
    equivKerEvalZero.symm g x = (g : C(I, A)) (Set.inclusion Ioc_subset_Icc_self x) := by
  simp [equivKerEvalZero]

/-- The range of `toUnitIntervalMap` is the set of paths vanishing at `0`. -/
theorem mem_range_toUnitIntervalMap_iff {g : C(I, A)} :
    g ∈ range (toUnitIntervalMap (A := A)) ↔ g 0 = 0 :=
  ⟨fun ⟨f, hf⟩ => hf ▸ toUnitIntervalMap_apply_zero f,
    fun hg0 => ⟨ofUnitIntervalMap g hg0, toUnitIntervalMap_ofUnitIntervalMap g hg0⟩⟩

theorem evalOne_linear (a : A) : evalOne (linear a) = a := by simp

/-- `linearCLM ℂ` is a continuous linear right inverse of `evalOne`. -/
@[simp] theorem evalOne_comp_linearCLM :
    (evalOne (A := A)).toContinuousLinearMap.comp (linearCLM ℂ) =
      ContinuousLinearMap.id ℂ A := by
  ext a; simp

theorem evalOne_surjective : Function.Surjective (evalOne (A := A)) :=
  fun a => ⟨linear a, evalOne_linear a⟩

/-- The quotient of `CStarCone A` by the kernel of `evalOne` is `⋆`-isomorphic to `A`. -/
noncomputable def quotientKerEvalOneEquiv :
    CStarCone A ⧸ TwoSidedIdeal.ker (evalOne (A := A)) ≃⋆ₐ[ℂ] A :=
  NonUnitalStarAlgHom.quotientKerEquivOfSurjective evalOne_surjective

@[simp] theorem quotientKerEvalOneEquiv_mk (f : CStarCone A) :
    quotientKerEvalOneEquiv (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (evalOne (A := A))) f) =
      f 1 := by simp [quotientKerEvalOneEquiv]

/-- The inverse of `quotientKerEvalOneEquiv` sends `a` to the class of `linear a`. -/
@[simp] theorem quotientKerEvalOneEquiv_symm_apply (a : A) :
    (quotientKerEvalOneEquiv (A := A)).symm a =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker (evalOne (A := A))) (linear a) := by
  rw [StarAlgEquiv.symm_apply_eq, quotientKerEvalOneEquiv_mk, ← evalOne_apply, evalOne_linear]

/-- The cone of a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B`, acting pointwise. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : CStarCone A →⋆ₙₐ[ℂ] CStarCone B :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom (Ioc (0 : ℝ) 1) φ (map_continuous φ)

@[simp] theorem map_apply (φ : A →⋆ₙₐ[ℂ] B) (f : CStarCone A) (t : Ioc (0 : ℝ) 1) :
    map φ f t = φ (f t) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_apply _ φ _ f t

@[simp] theorem map_id : map (.id ℂ A) = .id ℂ (CStarCone A) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_id (Ioc (0 : ℝ) 1)

theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp (Ioc (0 : ℝ) 1) φ ψ
    (map_continuous φ) (map_continuous ψ)

/-- Naturality of the cone quotient map `evalOne`. -/
@[simp] theorem evalOne_comp_map (φ : A →⋆ₙₐ[ℂ] B) : evalOne.comp (map φ) = φ.comp evalOne := by
  ext f; simp

/-- `toUnitIntervalMap` commutes with postcomposition by a `⋆`-homomorphism. -/
theorem toUnitIntervalMap_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    toUnitIntervalMap.comp (map φ) =
      (ContinuousMap.compNonUnitalStarAlgHom I φ (map_continuous φ)).comp toUnitIntervalMap := by
  ext f t
  by_cases ht : t ∈ range (Set.inclusion (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ I))
  · obtain ⟨x, rfl⟩ := ht
    simp
  · obtain rfl := (notMem_range_inclusion_Ioc_Icc_unitInterval_iff t).mp ht
    simp

end Basic

end CStarCone

namespace CStarSuspension

section Topological

/-- Restrict a cone element `f : CStarCone A` with `f 1 = 0` to `CStarSuspension A`. -/
noncomputable def ofCone {A : Type*} [TopologicalSpace A] [Zero A] (f : CStarCone A)
    (hf1 : f 1 = 0) : CStarSuspension A :=
  ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange
    isOpenEmbedding_inclusion_Ioo_Ioc_zero_one.isInducing f fun t ht => by
      obtain rfl := (notMem_range_inclusion_Ioo_Ioc_zero_one_iff t).mp ht
      exact hf1

@[simp] theorem ofCone_apply {A : Type*} [TopologicalSpace A] [Zero A] (f : CStarCone A)
    (hf1 : f 1 = 0) (x : Ioo (0 : ℝ) 1) :
    ofCone f hf1 x = f (Set.inclusion Ioo_subset_Ioc_self x) := by
  simp [ofCone]

/-- Restrict a loop `g : C(unitInterval, A)` vanishing at `0` and `1` to `CStarSuspension A`. -/
noncomputable def ofUnitIntervalMap {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) (hg1 : g 1 = 0) : CStarSuspension A :=
  ofCone (CStarCone.ofUnitIntervalMap g hg0) (by simp [hg1])

@[simp] theorem ofUnitIntervalMap_apply {A : Type*} [TopologicalSpace A] [Zero A]
    (g : C(I, A)) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (x : Ioo (0 : ℝ) 1) :
    ofUnitIntervalMap g hg0 hg1 x = g (Set.inclusion Ioo_subset_Icc_self x) := by
  simp [ofUnitIntervalMap]

/-- A continuous family in `CStarCone A` vanishing at `1` gives a continuous family in
`CStarSuspension A`. -/
theorem continuous_ofCone {X A : Type*} [TopologicalSpace X]
    [PseudoMetricSpace A] [Zero A] {F : X → CStarCone A} (hF : Continuous F)
    (hF1 : ∀ x, F x 1 = 0) :
    Continuous fun x => ofCone (F x) (hF1 x) :=
  ZeroAtInftyContinuousMap.continuous_restrictOfZeroOnComplRange
    isOpenEmbedding_inclusion_Ioo_Ioc_zero_one.isInducing hF fun x t ht => by
      obtain rfl := (notMem_range_inclusion_Ioo_Ioc_zero_one_iff t).mp ht
      exact hF1 x

/-- A continuous family of loops vanishing at `0` and `1` gives a continuous family in
`CStarSuspension A`. -/
theorem continuous_ofUnitIntervalMap {X A : Type*} [TopologicalSpace X]
    [PseudoMetricSpace A] [Zero A] {F : X → C(I, A)} (hF : Continuous F)
    (hF0 : ∀ x, F x 0 = 0) (hF1 : ∀ x, F x 1 = 0) :
    Continuous fun x => ofUnitIntervalMap (F x) (hF0 x) (hF1 x) :=
  continuous_ofCone (CStarCone.continuous_ofUnitIntervalMap hF hF0) fun x => by simp [hF1 x]

end Topological

section EquivReal

variable (𝕜 A : Type*) [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [StarAddMonoid A] [ContinuousStar A] [SMulZeroClass 𝕜 A]
  [ContinuousConstSMul 𝕜 A]

/-- The involutive orientation-reversing `⋆`-automorphism `f ↦ (t ↦ f (1 - t))` of
`CStarSuspension A`. -/
noncomputable def symmEquiv : CStarSuspension A ≃⋆ₐ[𝕜] CStarSuspension A :=
  ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv 𝕜 A iooSymmHomeomorph

variable {𝕜 A}

@[simp] theorem symmEquiv_apply (f : CStarSuspension A) (x : Ioo (0 : ℝ) 1) :
    symmEquiv 𝕜 A f x = f (iooSymmHomeomorph x) := by
  simp [symmEquiv]

@[simp] theorem symmEquiv_symm : (symmEquiv 𝕜 A).symm = symmEquiv 𝕜 A := by
  ext f x; simp [symmEquiv]

@[simp] theorem symmEquiv_symmEquiv (f : CStarSuspension A) :
    symmEquiv 𝕜 A (symmEquiv 𝕜 A f) = f := by
  ext x; simp

variable (𝕜 A) in
/-- The orientation-preserving `⋆`-isomorphism `CStarSuspension A ≃⋆ₐ[𝕜] C₀(ℝ, A)` induced by
the homeomorphism `t ↦ tan(π(t - 1/2))` of `(0, 1)` onto `ℝ`. -/
noncomputable def equivReal : CStarSuspension A ≃⋆ₐ[𝕜] C₀(ℝ, A) :=
  ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv 𝕜 A iooZeroOneHomeomorphReal

@[simp] theorem equivReal_apply (f : CStarSuspension A) (y : ℝ) :
    equivReal 𝕜 A f y = f (iooZeroOneHomeomorphReal.symm y) := by simp [equivReal]

@[simp] theorem equivReal_symm_apply (f : C₀(ℝ, A)) (x : Ioo (0 : ℝ) 1) :
    (equivReal 𝕜 A).symm f x = f (Real.tan (Real.pi * ((x : ℝ) - 2⁻¹))) := by simp [equivReal]

end EquivReal

section DoubleEquivComplex

variable {𝕜 A : Type*} [Monoid 𝕜] [NonUnitalNormedRing A] [StarAddMonoid A] [NormedStarGroup A]
  [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]

variable (𝕜 A) in
/-- **The double suspension as functions on the plane**: the `⋆`-isomorphism `S²A ≃ C₀(ℂ, A)`
given by the coordinate `z = tan(π(s - 1/2)) + i tan(π(t - 1/2))`, where `s` is the variable of the
outer suspension and `t` that of the inner one. The order of the two coordinates fixes the
orientation of the plane. -/
noncomputable def doubleEquivComplex : CStarSuspension (CStarSuspension A) ≃⋆ₐ[𝕜] C₀(ℂ, A) :=
  (ZeroAtInftyContinuousMap.uncurryStarAlgEquiv 𝕜 (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) A).trans
    (ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv 𝕜 A iooProdHomeomorphComplex)

/-- The function on the plane attached to an element of the double suspension. -/
@[simp]
theorem doubleEquivComplex_apply (f : CStarSuspension (CStarSuspension A)) (z : ℂ) :
    doubleEquivComplex 𝕜 A f z =
      f (iooZeroOneHomeomorphReal.symm z.re) (iooZeroOneHomeomorphReal.symm z.im) := by
  simp [doubleEquivComplex]

/-- The element of the double suspension attached to a function on the plane. -/
@[simp]
theorem doubleEquivComplex_symm_apply (f : C₀(ℂ, A)) (s t : Ioo (0 : ℝ) 1) :
    (doubleEquivComplex 𝕜 A).symm f s t =
      f ⟨iooZeroOneHomeomorphReal s, iooZeroOneHomeomorphReal t⟩ := by
  rw [← iooProdHomeomorphComplex_apply (s, t)]
  simp [doubleEquivComplex, -iooProdHomeomorphComplex_apply]

/-- The identification of the double suspension with functions on the plane is isometric. -/
theorem isometry_doubleEquivComplex : Isometry (doubleEquivComplex 𝕜 A) := by
  rw [doubleEquivComplex, StarAlgEquiv.coe_trans]
  exact (AddMonoidHomClass.isometry_of_norm _
    (ZeroAtInftyContinuousMap.norm_congrLeftStarAlgEquiv _)).comp
      ZeroAtInftyContinuousMap.isometry_uncurryStarAlgEquiv

end DoubleEquivComplex

section Basic

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- The isometric `⋆`-homomorphism embedding `CStarSuspension A` into `CStarCone A` (extension
by `0` at `1`): the inclusion of the kernel of the cone quotient map. -/
noncomputable def toCone : CStarSuspension A →⋆ₙₐ[ℂ] CStarCone A :=
  ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ A
    isOpenEmbedding_inclusion_Ioo_Ioc_zero_one

/-- `toCone` is extension by zero along the open embedding `(0, 1) → (0, 1]`. -/
theorem toCone_eq_extendZeroNonUnitalStarAlgHom :
    toCone (A := A) = ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ A
      isOpenEmbedding_inclusion_Ioo_Ioc_zero_one := by
  rw [toCone]

theorem coe_toCone :
    ⇑(toCone (A := A)) =
      ZeroAtInftyContinuousMap.extendZero isOpenEmbedding_inclusion_Ioo_Ioc_zero_one :=
  ZeroAtInftyContinuousMap.coe_extendZeroNonUnitalStarAlgHom ℂ A _

@[simp] theorem toCone_apply_inclusion (f : CStarSuspension A) (x : Ioo (0 : ℝ) 1) :
    toCone f (Set.inclusion Ioo_subset_Ioc_self x) = f x := by simp [coe_toCone]

@[simp] theorem toCone_apply_one (f : CStarSuspension A) : toCone f 1 = 0 := by
  rw [coe_toCone]
  exact ZeroAtInftyContinuousMap.extendZero_apply_of_notMem_range _ f
    ((notMem_range_inclusion_Ioo_Ioc_zero_one_iff 1).mpr rfl)

theorem evalOne_toCone (f : CStarSuspension A) : CStarCone.evalOne (toCone f) = 0 := by
  simp

@[simp] theorem evalOne_comp_toCone : (CStarCone.evalOne (A := A)).comp toCone = 0 :=
  NonUnitalStarAlgHom.ext evalOne_toCone

theorem toCone_injective : Function.Injective (toCone (A := A)) :=
  coe_toCone (A := A) ▸
    ZeroAtInftyContinuousMap.extendZero_injective isOpenEmbedding_inclusion_Ioo_Ioc_zero_one

theorem isometry_toCone : Isometry (toCone (A := A)) :=
  NonUnitalStarAlgHom.isometry toCone toCone_injective

@[simp] theorem toCone_ofCone (f : CStarCone A) (hf1 : f 1 = 0) :
    toCone (ofCone f hf1) = f := by
  rw [coe_toCone]
  exact ZeroAtInftyContinuousMap.extendZero_restrictOfZeroOnComplRange
    isOpenEmbedding_inclusion_Ioo_Ioc_zero_one f _

@[simp] theorem ofCone_toCone (g : CStarSuspension A) :
    ofCone (toCone g) (toCone_apply_one g) = g :=
  toCone_injective (toCone_ofCone _ _)

/-- `CStarSuspension A` is `⋆`-isomorphic to the kernel of the cone quotient map
`CStarCone.evalOne`. -/
noncomputable def equivKerEvalOne :
    CStarSuspension A ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (CStarCone.evalOne (A := A)) :=
  ZeroAtInftyContinuousMap.equivKerEvalOfRangeComplSingleton A
    isOpenEmbedding_inclusion_Ioo_Ioc_zero_one notMem_range_inclusion_Ioo_Ioc_zero_one_iff

@[simp] theorem coe_equivKerEvalOne_apply (f : CStarSuspension A) :
    ((equivKerEvalOne f : TwoSidedIdeal.ker (CStarCone.evalOne (A := A))) : CStarCone A) =
      toCone f := by
  rw [coe_toCone]
  exact ZeroAtInftyContinuousMap.coe_equivKerEvalOfRangeComplSingleton_apply _ _ f

@[simp] theorem equivKerEvalOne_symm_apply
    (g : TwoSidedIdeal.ker (CStarCone.evalOne (A := A))) (x : Ioo (0 : ℝ) 1) :
    equivKerEvalOne.symm g x = (g : CStarCone A) (Set.inclusion Ioo_subset_Ioc_self x) := by
  simp [equivKerEvalOne]

/-- Exactness of `0 → CStarSuspension A → CStarCone A → A → 0` in the middle: the range of
`toCone` is the kernel of `CStarCone.evalOne`. -/
theorem mem_range_toCone_iff {f : CStarCone A} :
    f ∈ range (toCone (A := A)) ↔ CStarCone.evalOne f = 0 :=
  ⟨fun ⟨g, hg⟩ => hg ▸ evalOne_toCone g, fun hf1 =>
    ⟨ofCone f (CStarCone.evalOne_apply f ▸ hf1), toCone_ofCone f _⟩⟩

/-- The cone extension `0 → SA → CA → A → 0` is exact in the middle. -/
theorem exact_toCone_evalOne : Function.Exact (toCone (A := A)) (CStarCone.evalOne (A := A)) :=
  fun _ ↦ mem_range_toCone_iff.symm

/-- The isometric `⋆`-homomorphism embedding `CStarSuspension A` into `C(unitInterval, A)` as the
loops vanishing at `0` and `1`. -/
noncomputable def toUnitIntervalMap : CStarSuspension A →⋆ₙₐ[ℂ] C(I, A) :=
  CStarCone.toUnitIntervalMap.comp toCone

@[simp] theorem toUnitIntervalMap_apply_inclusion (f : CStarSuspension A) (x : Ioo (0 : ℝ) 1) :
    toUnitIntervalMap f (Set.inclusion Ioo_subset_Icc_self x) = f x := by
  simpa [toUnitIntervalMap] using
    CStarCone.toUnitIntervalMap_apply_inclusion (toCone f) (Set.inclusion Ioo_subset_Ioc_self x)

@[simp] theorem toUnitIntervalMap_apply_zero (f : CStarSuspension A) :
    toUnitIntervalMap f 0 = 0 := by
  simp [toUnitIntervalMap]

@[simp] theorem toUnitIntervalMap_apply_one (f : CStarSuspension A) :
    toUnitIntervalMap f 1 = 0 := by
  simp [toUnitIntervalMap]

theorem toUnitIntervalMap_injective : Function.Injective (toUnitIntervalMap (A := A)) :=
  CStarCone.toUnitIntervalMap_injective.comp toCone_injective

theorem isometry_toUnitIntervalMap : Isometry (toUnitIntervalMap (A := A)) :=
  NonUnitalStarAlgHom.isometry toUnitIntervalMap toUnitIntervalMap_injective

@[simp] theorem toUnitIntervalMap_ofUnitIntervalMap (g : C(I, A)) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    toUnitIntervalMap (ofUnitIntervalMap g hg0 hg1) = g := by
  simp [toUnitIntervalMap, ofUnitIntervalMap]

@[simp] theorem ofUnitIntervalMap_toUnitIntervalMap (f : CStarSuspension A) :
    ofUnitIntervalMap (toUnitIntervalMap f) (toUnitIntervalMap_apply_zero f)
      (toUnitIntervalMap_apply_one f) = f :=
  toUnitIntervalMap_injective (toUnitIntervalMap_ofUnitIntervalMap _ _ _)

/-- The path in `C(unitInterval, A)` of an element of the suspension is that of its image in the
cone. -/
@[simp]
theorem _root_.TauCeti.CStarCone.toUnitIntervalMap_toCone (f : CStarSuspension A) :
    CStarCone.toUnitIntervalMap (toCone f) = toUnitIntervalMap f :=
  (rfl)

/-- The range of `toUnitIntervalMap` is the set of loops vanishing at `0` and `1`. -/
theorem mem_range_toUnitIntervalMap_iff {g : C(I, A)} :
    g ∈ range (toUnitIntervalMap (A := A)) ↔ g 0 = 0 ∧ g 1 = 0 :=
  ⟨fun ⟨f, hf⟩ => hf ▸ ⟨toUnitIntervalMap_apply_zero f, toUnitIntervalMap_apply_one f⟩,
    fun ⟨hg0, hg1⟩ => ⟨ofUnitIntervalMap g hg0 hg1, toUnitIntervalMap_ofUnitIntervalMap g hg0 hg1⟩⟩

/-- `toUnitIntervalMap` intertwines `symmEquiv` with precomposition by `unitInterval.symm`. -/
@[simp] theorem toUnitIntervalMap_symmEquiv (f : CStarSuspension A) :
    toUnitIntervalMap (symmEquiv ℂ A f) = (toUnitIntervalMap f).comp ⟨σ, continuous_symm⟩ :=
  unitInterval_continuousMap_ext_of_eqOn_Ioo (by simp) (by simp) fun x => by
    simp only [toUnitIntervalMap_apply_inclusion, symmEquiv_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    rw [← inclusion_Ioo_Icc_iooSymmHomeomorph, toUnitIntervalMap_apply_inclusion]

/-- The suspension of a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B`, acting pointwise. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : CStarSuspension A →⋆ₙₐ[ℂ] CStarSuspension B :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom (Ioo (0 : ℝ) 1) φ (map_continuous φ)

/-- `CStarSuspension.map φ` is postcomposition with `φ` on `C₀((0, 1), A)`. -/
theorem map_eq_compLeftNonUnitalStarAlgHom (φ : A →⋆ₙₐ[ℂ] B) :
    map φ = ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom (Ioo (0 : ℝ) 1) φ
      (map_continuous φ) := by
  rw [map]

@[simp] theorem map_apply (φ : A →⋆ₙₐ[ℂ] B) (f : CStarSuspension A) (t : Ioo (0 : ℝ) 1) :
    map φ f t = φ (f t) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_apply _ φ _ f t

@[simp] theorem map_id : map (.id ℂ A) = .id ℂ (CStarSuspension A) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_id (Ioo (0 : ℝ) 1)

theorem map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp (Ioo (0 : ℝ) 1) φ ψ
    (map_continuous φ) (map_continuous ψ)

/-- Naturality of the suspension inclusion `toCone`. -/
theorem toCone_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    toCone.comp (map φ) = (CStarCone.map φ).comp toCone :=
  (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp_extendZeroNonUnitalStarAlgHom
    isOpenEmbedding_inclusion_Ioo_Ioc_zero_one φ (map_continuous φ)).symm

/-- `toUnitIntervalMap` commutes with postcomposition by a `⋆`-homomorphism. -/
theorem toUnitIntervalMap_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    toUnitIntervalMap.comp (map φ) =
      (ContinuousMap.compNonUnitalStarAlgHom I φ (map_continuous φ)).comp toUnitIntervalMap :=
  NonUnitalStarAlgHom.ext fun f =>
    unitInterval_continuousMap_ext_of_eqOn_Ioo (by simp) (by simp) fun x => by simp

/-- A loop vanishing at `0` and `1` vanishes at every endpoint. -/
private theorem toUnitIntervalMap_apply_of_endpoint (f : CStarSuspension A) {t : I}
    (ht : t = 0 ∨ t = 1) : toUnitIntervalMap f t = 0 := by
  rcases ht with rfl | rfl <;> simp

variable (A) in
/-- The reparametrization `f ↦ f ∘ γ` of the suspension along a continuous map `γ : I → I` sending
`0` and `1` to endpoints, a `⋆`-endomorphism of `CStarSuspension A`. -/
noncomputable def reparam (γ : C(I, I)) (h0 : γ 0 = 0 ∨ γ 0 = 1) (h1 : γ 1 = 0 ∨ γ 1 = 1) :
    CStarSuspension A →⋆ₙₐ[ℂ] CStarSuspension A where
  toFun f := ofUnitIntervalMap ((toUnitIntervalMap f).comp γ)
    (toUnitIntervalMap_apply_of_endpoint f h0) (toUnitIntervalMap_apply_of_endpoint f h1)
  map_smul' c f := toUnitIntervalMap_injective <| by ext; simp
  map_zero' := toUnitIntervalMap_injective <| by ext; simp
  map_add' f g := toUnitIntervalMap_injective <| by ext; simp
  map_mul' f g := toUnitIntervalMap_injective <| by ext; simp
  map_star' f := toUnitIntervalMap_injective <| by ext; simp [map_star]

/-- `toUnitIntervalMap` sends the reparametrization along `γ` to precomposition by `γ`. -/
@[simp]
theorem toUnitIntervalMap_reparam (γ : C(I, I)) (h0 : γ 0 = 0 ∨ γ 0 = 1)
    (h1 : γ 1 = 0 ∨ γ 1 = 1) (f : CStarSuspension A) :
    toUnitIntervalMap (reparam A γ h0 h1 f) = (toUnitIntervalMap f).comp γ :=
  toUnitIntervalMap_ofUnitIntervalMap ((toUnitIntervalMap f).comp γ)
    (toUnitIntervalMap_apply_of_endpoint f h0) (toUnitIntervalMap_apply_of_endpoint f h1)

/-- Reparametrizing along the identity is the identity. -/
@[simp]
theorem reparam_id :
    reparam A (.id I) (.inl rfl) (.inr rfl) = NonUnitalStarAlgHom.id ℂ (CStarSuspension A) :=
  NonUnitalStarAlgHom.ext fun f ↦ toUnitIntervalMap_injective (by simp)

/-- Reparametrizing along `t ↦ 1 - t` is the orientation reversal `symmEquiv`. -/
@[simp]
theorem reparam_symm :
    reparam A ⟨σ, continuous_symm⟩ (.inr symm_zero) (.inl symm_one) =
      (symmEquiv ℂ A).toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun f ↦ toUnitIntervalMap_injective (by simp)

/-- Reparametrizing along the constant map `0` is the zero map. -/
@[simp]
theorem reparam_zero :
    reparam A 0 (.inl rfl) (.inl rfl) = 0 :=
  NonUnitalStarAlgHom.ext fun f ↦ toUnitIntervalMap_injective (by ext; simp)

end Basic

end CStarSuspension

end TauCeti
