/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Dilation
public import TauCeti.Analysis.CStarAlgebra.Representation.Nondegenerate
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic
import TauCeti.LinearAlgebra.TensorProduct.Span

/-!
# Stinespring's dilation theorem

Every completely positive map `φ : A →CP (H →L[ℂ] H)` from a (possibly nonunital) C⋆-algebra `A`
into `H →L[ℂ] H` dilates to a nondegenerate `⋆`-representation `π` on a Hilbert space `K`
compressed by `V : H →L[ℂ] K`: `φ a = V† ∘L π a ∘L V`, with `‖V‖ ^ 2 = ‖φ‖` and minimal spanning
subspace `closure (span {π a (V ξ)}) = ⊤`. For a unital domain, `V` is an isometry exactly when
`φ` is unital.

Here `φ.PreStinespring` is `A ⊗[ℂ] H` with semi-inner product
`⟪a ⊗ ξ, b ⊗ η⟫ = ⟪ξ, φ (star a * b) η⟫_ℂ`, which is the interior tensor product form
`TauCeti.InteriorTensor.innerForm` for the Hilbert C⋆-module `H` over `ℂ`, completed to
`φ.Stinespring`; `φ.stinespringOp` is the strong limit of `e ↦ [e ⊗ ·]` along
`CStarAlgebra.approximateUnit A`. So `φ.Stinespring` is the KSGNS module of `φ`, as a map into the
adjointable operators on `H` (`CompletelyPositiveMap.ksgnsStinespringUnitary`), and the theorem is
the case `C = ℂ` of the Kasparov–Stinespring theorem
(`CompletelyPositiveMap.IsStrict.ksgns_eq`), where every completely positive map is strict. The
separated-completion construction (`PreStinespring`, `Stinespring`, `toStinespring`) follows the
formal pattern of Mathlib's `PositiveLinearMap.PreGNS` and `PositiveLinearMap.GNS`
(`Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal`). As a corollary, `φ` satisfies the
Kadison–Schwarz inequality `star (φ a) * φ a ≤ ‖φ‖ • φ (star a * a)`.

## References

* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955), Thm. 1.
* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.9.7.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Theorem 4.1.
-/

public section

universe u v

open Filter TauCeti TauCeti.InteriorTensor Topology TensorProduct
open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal
open scoped WithCStarModule

namespace CompletelyPositiveMap

section PreStinespring

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : A →CP (H →L[ℂ] H))

/-- The map `φ` with values in the adjointable operators on `H`, as a Hilbert C⋆-module over `ℂ`.
Its KSGNS module is the Stinespring space (`CompletelyPositiveMap.ksgnsStinespringUnitary`). -/
noncomputable def toAdjointableMap : A →CP AdjointableMap ℂ H H :=
  (CompletelyPositiveMap.ofClass
    (AdjointableMap.starAlgEquivContinuousLinearMapComplex (H := H)).symm).comp φ

@[simp] theorem toAdjointableMap_apply (a : A) (ξ : H) : φ.toAdjointableMap a ξ = φ a ξ := by
  simp [toAdjointableMap]

@[simp] theorem norm_toContinuousLinearMap_toAdjointableMap :
    ‖φ.toAdjointableMap.toContinuousLinearMap‖ = ‖φ.toContinuousLinearMap‖ := by
  have h : φ.toAdjointableMap.toContinuousLinearMap =
      AdjointableMap.equivContinuousLinearMapComplex.symm.toLinearIsometry.toContinuousLinearMap ∘L
        φ.toContinuousLinearMap := by ext a ξ; simp
  rw [h, LinearIsometry.norm_toContinuousLinearMap_comp]

/-- The algebraic tensor product `A ⊗[ℂ] H` equipped with the Stinespring semi-inner product. -/
def PreStinespring (_φ : A →CP (H →L[ℂ] H)) : Type (max u v) := A ⊗[ℂ] H

instance : AddCommGroup φ.PreStinespring := inferInstanceAs (AddCommGroup (A ⊗[ℂ] H))

instance : Module ℂ φ.PreStinespring := inferInstanceAs (Module ℂ (A ⊗[ℂ] H))

/-- The linear equivalence from `A ⊗[ℂ] H` to `φ.PreStinespring`. -/
def toPreStinespring : (A ⊗[ℂ] H) ≃ₗ[ℂ] φ.PreStinespring := LinearEquiv.refl ℂ _

/-- The linear equivalence from `φ.PreStinespring` back to `A ⊗[ℂ] H`. -/
def ofPreStinespring : φ.PreStinespring ≃ₗ[ℂ] (A ⊗[ℂ] H) := φ.toPreStinespring.symm

@[simp] theorem toPreStinespring_ofPreStinespring (x : φ.PreStinespring) :
    φ.toPreStinespring (φ.ofPreStinespring x) = x := (rfl)

@[simp] theorem ofPreStinespring_toPreStinespring (t : A ⊗[ℂ] H) :
    φ.ofPreStinespring (φ.toPreStinespring t) = t := (rfl)

/-- The semi-inner product structure on `φ.PreStinespring` sending `(a ⊗ ξ, b ⊗ η)` to
`⟪ξ, φ (star a * b) η⟫_ℂ`. -/
@[instance_reducible]
noncomputable def preStinespringCore : PreInnerProductSpace.Core ℂ φ.PreStinespring where
  inner x y := innerForm φ.toAdjointableMap (φ.ofPreStinespring x) (φ.ofPreStinespring y)
  conj_inner_symm x y :=
    star_innerForm φ.toAdjointableMap (φ.ofPreStinespring y) (φ.ofPreStinespring x)
  re_inner_nonneg x :=
    (RCLike.nonneg_iff.mp (innerForm_self_nonneg φ.toAdjointableMap (φ.ofPreStinespring x))).1
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp

noncomputable instance : SeminormedAddCommGroup φ.PreStinespring :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := φ.preStinespringCore)

noncomputable instance : InnerProductSpace ℂ φ.PreStinespring :=
  InnerProductSpace.ofCore φ.preStinespringCore

/-- The semi-inner product of `φ.PreStinespring` is the interior tensor product form. -/
private theorem inner_toPreStinespring (t t' : A ⊗[ℂ] H) :
    ⟪φ.toPreStinespring t, φ.toPreStinespring t'⟫_ℂ = innerForm φ.toAdjointableMap t t' := (rfl)

@[simp] theorem inner_toPreStinespring_tmul (a b : A) (ξ η : H) :
    ⟪φ.toPreStinespring (a ⊗ₜ[ℂ] ξ), φ.toPreStinespring (b ⊗ₜ[ℂ] η)⟫_ℂ =
      ⟪ξ, φ (star a * b) η⟫_ℂ := by
  simp [inner_toPreStinespring]

theorem inner_toPreStinespring_sum {n : Type*} [Fintype n] {m : Type*} [Fintype m]
    (a : n → A) (ξ : n → H) (b : m → A) (η : m → H) :
    ⟪φ.toPreStinespring (∑ i, a i ⊗ₜ[ℂ] ξ i), φ.toPreStinespring (∑ j, b j ⊗ₜ[ℂ] η j)⟫_ℂ =
      ∑ i, ∑ j, ⟪ξ i, φ (star (a i) * b j) (η j)⟫_ℂ := by
  simp_rw [map_sum, sum_inner, inner_sum, inner_toPreStinespring_tmul]

theorem norm_toPreStinespring_sum_sq {n : Type*} [Fintype n] (a : n → A) (ξ : n → H) :
    (‖φ.toPreStinespring (∑ i, a i ⊗ₜ[ℂ] ξ i)‖ ^ 2 : ℂ) =
      ∑ i, ∑ j, ⟪ξ i, φ (star (a i) * a j) (ξ j)⟫_ℂ := by
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans (φ.inner_toPreStinespring_sum a ξ a ξ)

theorem norm_toPreStinespring_tmul_sq (a : A) (ξ : H) :
    (‖φ.toPreStinespring (a ⊗ₜ[ℂ] ξ)‖ ^ 2 : ℂ) = ⟪ξ, φ (star a * a) ξ⟫_ℂ := by
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans (φ.inner_toPreStinespring_tmul a a ξ ξ)

private theorem norm_toPreStinespring (t : A ⊗[ℂ] H) :
    ‖φ.toPreStinespring t‖ = ‖φ.toAdjointableMap.toKSGNSLinearMap t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toKSGNSLinearMap_sq,
    ← inner_toPreStinespring, inner_self_eq_norm_sq_to_K]
  simp

theorem norm_toPreStinespring_tmul_le (a : A) (ξ : H) :
    ‖φ.toPreStinespring (a ⊗ₜ[ℂ] ξ)‖ ≤ Real.sqrt ‖φ.toContinuousLinearMap‖ * ‖a‖ * ‖ξ‖ := by
  rw [norm_toPreStinespring, ← norm_toContinuousLinearMap_toAdjointableMap]
  exact φ.toAdjointableMap.norm_toKSGNSLinearMap_tmul_le a ξ

end PreStinespring

section NonUnital

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : A →CP (H →L[ℂ] H))

/-- The canonical minimal Stinespring Hilbert space of `φ`: the separated completion of
`φ.PreStinespring`. -/
abbrev Stinespring : Type (max u v) := UniformSpace.Completion φ.PreStinespring

/-- The linear map from `A ⊗[ℂ] H` into `φ.Stinespring`. -/
noncomputable def toStinespringLinearMap : (A ⊗[ℂ] H) →ₗ[ℂ] φ.Stinespring :=
  UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp φ.toPreStinespring.toLinearMap

@[simp] theorem toStinespringLinearMap_apply (t : A ⊗[ℂ] H) :
    φ.toStinespringLinearMap t = (φ.toPreStinespring t : φ.Stinespring) := (rfl)

theorem denseRange_toStinespringLinearMap : DenseRange φ.toStinespringLinearMap :=
  UniformSpace.Completion.denseRange_coe.comp φ.toPreStinespring.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- The bounded bilinear class map `(a, ξ) ↦ [a ⊗ ξ]` into `φ.Stinespring`. -/
noncomputable def toStinespring : A →L[ℂ] H →L[ℂ] φ.Stinespring :=
  ((TensorProduct.mk ℂ A H).compr₂ φ.toStinespringLinearMap).mkContinuous₂
    (Real.sqrt ‖φ.toContinuousLinearMap‖) fun a ξ => by
      simpa using φ.norm_toPreStinespring_tmul_le a ξ

@[simp] theorem toStinespring_apply (a : A) (ξ : H) :
    φ.toStinespring a ξ = (φ.toPreStinespring (a ⊗ₜ[ℂ] ξ) : φ.Stinespring) := (rfl)

theorem inner_toStinespring (a b : A) (ξ η : H) :
    ⟪φ.toStinespring a ξ, φ.toStinespring b η⟫_ℂ = ⟪ξ, φ (star a * b) η⟫_ℂ := by
  simp [toStinespring_apply]

theorem norm_toStinespring_le (a : A) :
    ‖φ.toStinespring a‖ ≤ Real.sqrt ‖φ.toContinuousLinearMap‖ * ‖a‖ :=
  (φ.toStinespring a).opNorm_le_bound (by positivity) fun ξ => by
    simpa using φ.norm_toPreStinespring_tmul_le a ξ

private theorem norm_toPreStinespring_rTensor_le (c : A) (t : A ⊗[ℂ] H) :
    ‖φ.toPreStinespring (rTensor H (AdjointableMap.mulLeft A c) t)‖ ≤
      ‖c‖ * ‖φ.toPreStinespring t‖ := by
  rw [norm_toPreStinespring, norm_toPreStinespring, ← ksgnsHom_toKSGNSLinearMap]
  exact (φ.toAdjointableMap.ksgnsHom c).le_of_opNorm_le
    (NonUnitalStarAlgHom.norm_apply_le φ.toAdjointableMap.ksgnsHom c) _

/-- Left multiplication by `c : A` on `φ.PreStinespring`, bounded in operator norm by `‖c‖`. -/
noncomputable def leftMulPreStinespring (c : A) : φ.PreStinespring →L[ℂ] φ.PreStinespring :=
  (φ.toPreStinespring.toLinearMap ∘ₗ rTensor H (AdjointableMap.mulLeft A c) ∘ₗ
    φ.ofPreStinespring.toLinearMap).mkContinuous ‖c‖ fun x => by
    simpa using φ.norm_toPreStinespring_rTensor_le c (φ.ofPreStinespring x)

private theorem leftMulPreStinespring_toPreStinespring (c : A) (t : A ⊗[ℂ] H) :
    φ.leftMulPreStinespring c (φ.toPreStinespring t) =
      φ.toPreStinespring (rTensor H (AdjointableMap.mulLeft A c) t) := by
  simp [leftMulPreStinespring]

@[simp] theorem leftMulPreStinespring_tmul (c a : A) (ξ : H) :
    φ.leftMulPreStinespring c (φ.toPreStinespring (a ⊗ₜ[ℂ] ξ)) =
      φ.toPreStinespring ((c * a) ⊗ₜ[ℂ] ξ) := by
  simp [leftMulPreStinespring_toPreStinespring]

/-- The adjoint identity `⟪c x, y⟫ = ⟪x, star c y⟫` for left multiplication. -/
private theorem inner_leftMulPreStinespring_left (c : A) (x y : φ.PreStinespring) :
    ⟪φ.leftMulPreStinespring c x, y⟫_ℂ = ⟪x, φ.leftMulPreStinespring (star c) y⟫_ℂ := by
  obtain ⟨t, rfl⟩ := φ.toPreStinespring.surjective x
  obtain ⟨t', rfl⟩ := φ.toPreStinespring.surjective y
  rw [leftMulPreStinespring_toPreStinespring, leftMulPreStinespring_toPreStinespring,
    inner_toPreStinespring, inner_toPreStinespring, innerForm_rTensor_left,
    AdjointableMap.adjoint_mulLeft]

@[simp] theorem leftMulPreStinespring_mul (a b : A) :
    φ.leftMulPreStinespring (a * b) = φ.leftMulPreStinespring a ∘L φ.leftMulPreStinespring b := by
  ext x
  obtain ⟨t, rfl⟩ := φ.toPreStinespring.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul c ξ => simp [mul_assoc]
  | add s₁ s₂ hs₁ hs₂ => simp [map_add, hs₁, hs₂]

/-- Two operators on `φ.Stinespring` that agree on the classes `[a ⊗ ξ]` are equal. -/
theorem ext_toPreStinespring_tmul {S T : φ.Stinespring →L[ℂ] φ.Stinespring}
    (h : ∀ a ξ, S (φ.toPreStinespring (a ⊗ₜ[ℂ] ξ)) = T (φ.toPreStinespring (a ⊗ₜ[ℂ] ξ))) :
    S = T := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq S.continuous T.continuous
  | ih x =>
    obtain ⟨t, rfl⟩ := φ.toPreStinespring.surjective x
    induction t using TensorProduct.inductionOn with
    | tmul a ξ => exact h a ξ
    | add s₁ s₂ hs₁ hs₂ => simp [map_add, UniformSpace.Completion.coe_add, hs₁, hs₂]

/-- The canonical Stinespring `⋆`-representation of `A` on `φ.Stinespring`. -/
noncomputable def stinespringHom : A →⋆ₙₐ[ℂ] (φ.Stinespring →L[ℂ] φ.Stinespring) where
  toFun a := (φ.leftMulPreStinespring a).completion
  map_smul' m a := ext_toPreStinespring_tmul φ fun b ξ => by
    rw [ContinuousLinearMap.completion_apply_coe, leftMulPreStinespring_tmul, smul_mul_assoc,
      ← smul_tmul', map_smul, UniformSpace.Completion.coe_smul, MonoidHom.id_apply, smul_apply,
      ContinuousLinearMap.completion_apply_coe, leftMulPreStinespring_tmul]
  map_zero' := ext_toPreStinespring_tmul φ fun b ξ => by
    simp [ContinuousLinearMap.completion_apply_coe, zero_tmul]
  map_add' a b := ext_toPreStinespring_tmul φ fun c ξ => by
    simp [ContinuousLinearMap.completion_apply_coe, add_mul, add_tmul,
      UniformSpace.Completion.coe_add]
  map_mul' a b := ext_toPreStinespring_tmul φ fun c ξ => by
    simp [ContinuousLinearMap.completion_apply_coe]
  map_star' a := (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (.inner (by fun_prop) (by fun_prop))
        (.inner (by fun_prop) (by fun_prop))
    | ih x y =>
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
        inner_leftMulPreStinespring_left, star_star]

theorem stinespringHom_apply (a : A) :
    φ.stinespringHom a = (φ.leftMulPreStinespring a).completion := (rfl)

theorem stinespringHom_toStinespring (a b : A) (ξ : H) :
    φ.stinespringHom a (φ.toStinespring b ξ) = φ.toStinespring (a * b) ξ := by
  rw [stinespringHom_apply, toStinespring_apply, toStinespring_apply,
    ContinuousLinearMap.completion_apply_coe, leftMulPreStinespring_tmul]

private noncomputable def diagFunctional (ξ : H) : A →P[ℂ] ℂ where
  toLinearMap := { toFun a := ⟪ξ, φ a ξ⟫_ℂ, map_add' _ _ := by simp, map_smul' _ _ := by simp }
  cont := by
    have hc : Continuous fun a : A => φ.toContinuousLinearMap a ξ := by fun_prop
    simpa only [toContinuousLinearMap_apply] using continuous_const.inner hc
  monotone' a b hab := by
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg φ (sub_nonneg.mpr hab))
    exact sub_nonneg.mp (by simpa [inner_sub_right] using hpos.inner_nonneg_right ξ)

@[simp] private theorem diagFunctional_apply (ξ : H) (a : A) :
    diagFunctional φ ξ a = ⟪ξ, φ a ξ⟫_ℂ := (rfl)

/-- On a Hilbert space every completely positive map is strict, since the positive functionals
`a ↦ ⟪ξ, φ a ξ⟫` converge along the approximate unit. -/
theorem isStrict_toAdjointableMap : φ.toAdjointableMap.IsStrict :=
  have hl := CStarAlgebra.increasingApproximateUnit A
  (isStrict_iff_exists_tendsto_inner hl).mpr fun ξ =>
    ⟨_, by simpa using (diagFunctional φ ξ).tendsto_nhds_opNorm hl⟩

/-- The Stinespring space of `φ` is the KSGNS module of `φ`, as a map into the adjointable operators
on the Hilbert C⋆-module `H` over `ℂ`. -/
noncomputable def ksgnsStinespringUnitary :
    CStarModuleUnitary ℂ φ.toAdjointableMap.KSGNS φ.Stinespring :=
  KSGNS.unitaryOfInner φ.toStinespringLinearMap
    (fun t t' => (UniformSpace.Completion.inner_coe _ _).trans (φ.inner_toPreStinespring t t'))
    φ.denseRange_toStinespringLinearMap

@[simp] theorem ksgnsStinespringUnitary_toKSGNSLinearMap (t : A ⊗[ℂ] H) :
    φ.ksgnsStinespringUnitary (φ.toAdjointableMap.toKSGNSLinearMap t) =
      φ.toStinespringLinearMap t :=
  KSGNS.unitaryOfInner_toKSGNSLinearMap ..

@[simp] theorem ksgnsStinespringUnitary_toKSGNS (a : A) (ξ : H) :
    φ.ksgnsStinespringUnitary (φ.toAdjointableMap.toKSGNS a ξ) = φ.toStinespring a ξ := by
  rw [← toKSGNSLinearMap_tmul, ksgnsStinespringUnitary_toKSGNSLinearMap,
    toStinespringLinearMap_apply, toStinespring_apply]

@[simp] theorem ksgnsStinespringUnitary_symm_toPreStinespring (t : A ⊗[ℂ] H) :
    φ.ksgnsStinespringUnitary.symm (φ.toPreStinespring t : φ.Stinespring) =
      φ.toAdjointableMap.toKSGNSLinearMap t :=
  φ.ksgnsStinespringUnitary.symm_apply_eq.mpr (by simp)

/-- The unitary onto the Stinespring space intertwines the KSGNS and the Stinespring
representation. -/
@[simp] theorem ksgnsStinespringUnitary_intertwines (a : A) (z : φ.toAdjointableMap.KSGNS) :
    φ.ksgnsStinespringUnitary (φ.toAdjointableMap.ksgnsHom a z) =
      φ.stinespringHom a (φ.ksgnsStinespringUnitary z) := by
  let U := φ.ksgnsStinespringUnitary.toAdjointableMap.toContinuousLinearMap
  have h : U.comp (φ.toAdjointableMap.ksgnsHom a).toContinuousLinearMap =
      (φ.stinespringHom a).comp U :=
    KSGNS.ext fun b ξ => by
      simp only [U, ContinuousLinearMap.comp_apply, AdjointableMap.toContinuousLinearMap_apply,
        CStarModuleUnitary.toAdjointableMap_apply, ksgnsHom_toKSGNS,
        ksgnsStinespringUnitary_toKSGNS, stinespringHom_toStinespring]
  simpa [U] using DFunLike.congr_fun h z

/-- The canonical Stinespring operator `V : H →L[ℂ] φ.Stinespring`: the strong limit of
`e ↦ [e ⊗ ·]` along `CStarAlgebra.approximateUnit A`. It is the Kasparov–Stinespring operator of `φ`
under the identification of the Stinespring space with the KSGNS module. -/
noncomputable def stinespringOp : H →L[ℂ] φ.Stinespring :=
  (φ.ksgnsStinespringUnitary.toAdjointableMap.comp
    φ.isStrict_toAdjointableMap.ksgnsOp).toContinuousLinearMap

/-- The unitary onto the Stinespring space carries the Kasparov–Stinespring operator to the
Stinespring operator. -/
@[simp] theorem ksgnsStinespringUnitary_ksgnsOp (h : φ.toAdjointableMap.IsStrict) (ξ : H) :
    φ.ksgnsStinespringUnitary (h.ksgnsOp ξ) = φ.stinespringOp ξ := by
  simp [stinespringOp]

@[simp] theorem ksgnsStinespringUnitary_symm_intertwines (a : A) (x : φ.Stinespring) :
    φ.ksgnsStinespringUnitary.symm (φ.stinespringHom a x) =
      φ.toAdjointableMap.ksgnsHom a (φ.ksgnsStinespringUnitary.symm x) :=
  φ.ksgnsStinespringUnitary.symm_apply_eq.mpr (by simp)

@[simp] theorem ksgnsStinespringUnitary_symm_stinespringOp (ξ : H) :
    φ.ksgnsStinespringUnitary.symm (φ.stinespringOp ξ) =
      φ.isStrict_toAdjointableMap.ksgnsOp ξ :=
  φ.ksgnsStinespringUnitary.symm_apply_eq.mpr (by simp)

/-- The squared operator norm of the Stinespring operator equals the operator norm of `φ`. -/
@[simp] theorem norm_stinespringOp_sq : ‖φ.stinespringOp‖ ^ 2 = ‖φ.toContinuousLinearMap‖ := by
  rw [stinespringOp, AdjointableMap.norm_toContinuousLinearMap,
    AdjointableMap.norm_comp_of_adjoint_comp_self_eq_id _
      φ.ksgnsStinespringUnitary.adjoint_toAdjointableMap_comp_self,
    IsStrict.norm_ksgnsOp_sq, norm_toContinuousLinearMap_toAdjointableMap]

theorem norm_stinespringOp_le : ‖φ.stinespringOp‖ ≤ Real.sqrt ‖φ.toContinuousLinearMap‖ :=
  Real.le_sqrt_of_sq_le φ.norm_stinespringOp_sq.le

theorem tendsto_toStinespring_approximateUnit (ξ : H) :
    Tendsto (fun e => φ.toStinespring e ξ) (CStarAlgebra.approximateUnit A)
      (𝓝 (φ.stinespringOp ξ)) := by
  simpa only [Function.comp_def, ksgnsStinespringUnitary_toKSGNS,
    ksgnsStinespringUnitary_ksgnsOp] using
    ((map_continuous φ.ksgnsStinespringUnitary).tendsto _).comp
      (φ.isStrict_toAdjointableMap.tendsto_toKSGNS
        (CStarAlgebra.increasingApproximateUnit A).tendsto_mul_right ξ)

@[simp] theorem stinespringHom_apply_stinespringOp (a : A) (ξ : H) :
    φ.stinespringHom a (φ.stinespringOp ξ) = φ.toStinespring a ξ := by
  rw [← φ.ksgnsStinespringUnitary_ksgnsOp φ.isStrict_toAdjointableMap,
    ← ksgnsStinespringUnitary_intertwines, IsStrict.ksgnsHom_ksgnsOp,
    ksgnsStinespringUnitary_toKSGNS]

/-- The Stinespring dilation identity: `φ a = V† ∘L π a ∘L V`. -/
@[simp] theorem stinespring_eq (a : A) :
    φ.stinespringOp.adjoint.comp ((φ.stinespringHom a).comp φ.stinespringOp) = φ a := by
  have hs := φ.isStrict_toAdjointableMap
  ext η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ← φ.ksgnsStinespringUnitary_ksgnsOp hs,
    ← φ.ksgnsStinespringUnitary_ksgnsOp hs, ← ksgnsStinespringUnitary_intertwines]
  refine (φ.ksgnsStinespringUnitary.inner_map_map _ _).trans ?_
  rw [← toAdjointableMap_apply, ← hs.ksgns_eq a, AdjointableMap.comp_apply,
    AdjointableMap.comp_apply, AdjointableMap.adjoint_inner_right]

/-- The canonical Stinespring dilation is minimal: `{π a (V ξ)}` spans a dense subspace. -/
theorem topologicalClosure_span_stinespring :
    (Submodule.span ℂ
      {x : φ.Stinespring | ∃ (a : A) (ξ : H),
        x = φ.stinespringHom a (φ.stinespringOp ξ)}).topologicalClosure = ⊤ := by
  refine Submodule.dense_iff_topologicalClosure_eq_top.mp
    (φ.denseRange_toStinespringLinearMap.mono ?_)
  rintro _ ⟨t, rfl⟩
  exact TensorProduct.apply_mem_of_forall_tmul φ.toStinespringLinearMap
    (Q := Submodule.span ℂ {x : φ.Stinespring | ∃ (a : A) (ξ : H),
      x = φ.stinespringHom a (φ.stinespringOp ξ)}) (fun a ξ => Submodule.subset_span
        ⟨a, ξ, (φ.stinespringHom_apply_stinespringOp a ξ).symm⟩) t

/-- The canonical Stinespring representation is nondegenerate. -/
theorem isNondegenerate_stinespringHom : φ.stinespringHom.IsNondegenerate := by
  rw [NonUnitalStarAlgHom.isNondegenerate_iff_dense, Submodule.dense_iff_topologicalClosure_eq_top,
    eq_top_iff, ← φ.topologicalClosure_span_stinespring]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨a, ξ, rfl⟩
  exact Set.mem_iUnion.mpr ⟨a, φ.stinespringOp ξ, rfl⟩

/-- The **Kadison–Schwarz inequality** for a completely positive map into `H →L[ℂ] H`:
`star (φ a) * φ a ≤ ‖φ‖ • φ (star a * a)`. -/
theorem star_map_mul_map_le_opNorm_smul (a : A) :
    star (φ a) * φ a ≤ ‖φ.toContinuousLinearMap‖ • φ (star a * a) := by
  let V := φ.stinespringOp
  let π := φ.stinespringHom
  refine ContinuousLinearMap.le_def.mpr
    ((ContinuousLinearMap.isPositive_iff_complex _).mpr fun ξ => ?_)
  have h₁ : ⟪(star (φ a) * φ a) ξ, ξ⟫_ℂ = (‖φ a ξ‖ : ℂ) ^ 2 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    simp
  have h₂ : ⟪φ (star a * a) ξ, ξ⟫_ℂ = (‖π a (V ξ)‖ : ℂ) ^ 2 := by
    rw [← φ.stinespring_eq (star a * a), map_mul, map_star, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (π a (V ξ))
  have hle : ‖φ a ξ‖ ^ 2 ≤ ‖φ.toContinuousLinearMap‖ * ‖π a (V ξ)‖ ^ 2 := by
    have hnorm : ‖φ a ξ‖ ≤ ‖V‖ * ‖π a (V ξ)‖ := by
      have hφa : φ a ξ = V.adjoint (π a (V ξ)) := congrFun (congrArg DFunLike.coe
        (φ.stinespring_eq a).symm) ξ
      rw [hφa, ← ContinuousLinearMap.adjoint.norm_map V]
      exact V.adjoint.le_opNorm (π a (V ξ))
    calc ‖φ a ξ‖ ^ 2 ≤ (‖V‖ * ‖π a (V ξ)‖) ^ 2 := by gcongr
      _ = ‖φ.toContinuousLinearMap‖ * ‖π a (V ξ)‖ ^ 2 := by
          rw [mul_pow, φ.norm_stinespringOp_sq]
  have hinner : ⟪(‖φ.toContinuousLinearMap‖ • φ (star a * a) - star (φ a) * φ a) ξ, ξ⟫_ℂ =
      Complex.ofReal (‖φ.toContinuousLinearMap‖ * ‖π a (V ξ)‖ ^ 2 - ‖φ a ξ‖ ^ 2) := by
    rw [sub_apply, smul_apply, ← Complex.coe_smul, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, h₁, h₂]
    push_cast; rfl
  rw [hinner]
  exact ⟨by simp [-Complex.ofReal_pow],
    by simpa [RCLike.ofReal_re, -Complex.ofReal_pow] using sub_nonneg.mpr hle⟩

/-- The **Kadison–Schwarz inequality** for a completely positive contraction into `H →L[ℂ] H`
from a possibly nonunital C⋆-algebra: `star (φ a) * φ a ≤ φ (star a * a)`. -/
theorem star_map_mul_map_le_of_opNorm_le_one (h : ‖φ.toContinuousLinearMap‖ ≤ 1) (a : A) :
    star (φ a) * φ a ≤ φ (star a * a) :=
  (φ.star_map_mul_map_le_opNorm_smul a).trans
    (smul_le_of_le_one_left (map_nonneg φ (star_mul_self_nonneg a)) h)

/-- **Stinespring's dilation theorem (nonunital domain)**. -/
theorem stinespring_nonUnital :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      π.IsNondegenerate ∧ (∀ a, φ a = V.adjoint.comp ((π a).comp V)) ∧
      ‖V‖ ^ 2 = ‖φ.toContinuousLinearMap‖ ∧
      (Submodule.span ℂ {x : K | ∃ (a : A) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤ :=
  ⟨φ.Stinespring, inferInstance, inferInstance, inferInstance, φ.stinespringHom, φ.stinespringOp,
    φ.isNondegenerate_stinespringHom, fun a => (φ.stinespring_eq a).symm, φ.norm_stinespringOp_sq,
    φ.topologicalClosure_span_stinespring⟩

end NonUnital

section Monotone

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Domination `ψ ≤ φ` in the completely positive order dominates the Stinespring seminorm on
`A ⊗[ℂ] H`. -/
theorem norm_toStinespringLinearMap_le_of_le {ψ φ : A →CP (H →L[ℂ] H)} (h : ψ ≤ φ)
    (t : A ⊗[ℂ] H) : ‖ψ.toStinespringLinearMap t‖ ≤ ‖φ.toStinespringLinearMap t‖ := by
  obtain ⟨θ, rfl⟩ := h
  obtain ⟨n, a, ξ, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  rw [toStinespringLinearMap_apply, toStinespringLinearMap_apply,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsum : (‖(ψ + θ).toPreStinespring (∑ i, a i ⊗ₜ[ℂ] ξ i)‖ ^ 2 : ℂ) =
      (‖ψ.toPreStinespring (∑ i, a i ⊗ₜ[ℂ] ξ i)‖ ^ 2 : ℂ) +
        (‖θ.toPreStinespring (∑ i, a i ⊗ₜ[ℂ] ξ i)‖ ^ 2 : ℂ) := by
    simp_rw [norm_toPreStinespring_sum_sq, ← Finset.sum_add_distrib, add_apply, inner_add_right]
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  linarith [sq_nonneg ‖θ.toPreStinespring (∑ i, a i ⊗ₜ[ℂ] ξ i)‖]

end Monotone

section Unital

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : D →CP (H →L[ℂ] H))

@[simp] theorem stinespringHom_one : φ.stinespringHom 1 = 1 :=
  ext_toPreStinespring_tmul φ fun a ξ => by
    simp [stinespringHom_apply, ContinuousLinearMap.completion_apply_coe]

/-- The unital Stinespring `⋆`-representation of a unital C⋆-algebra `D` on `φ.Stinespring`. -/
noncomputable def stinespringStarAlgHom : D →⋆ₐ[ℂ] (φ.Stinespring →L[ℂ] φ.Stinespring) where
  __ := φ.stinespringHom
  map_one' := φ.stinespringHom_one
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, φ.stinespringHom_one]

@[simp] theorem coe_stinespringStarAlgHom : ⇑φ.stinespringStarAlgHom = ⇑φ.stinespringHom := (rfl)

@[simp] theorem toNonUnitalStarAlgHom_stinespringStarAlgHom :
    φ.stinespringStarAlgHom.toNonUnitalStarAlgHom = φ.stinespringHom := (rfl)

/-- When the domain is unital, `φ.stinespringOp` is simply `ξ ↦ [1 ⊗ ξ]`. -/
theorem stinespringOp_eq_toStinespring_one : φ.stinespringOp = φ.toStinespring 1 := by
  ext ξ
  simpa [stinespringHom_one] using φ.stinespringHom_apply_stinespringOp 1 ξ

@[simp] theorem stinespringOp_adjoint_comp_self :
    φ.stinespringOp.adjoint.comp φ.stinespringOp = φ 1 := by
  simpa [stinespringHom_one, ContinuousLinearMap.one_def] using φ.stinespring_eq 1

theorem norm_stinespringOp_sq_eq_norm_map_one : ‖φ.stinespringOp‖ ^ 2 = ‖φ 1‖ := by
  simp

/-- The Stinespring operator is an isometry if and only if `φ` is unital (`φ 1 = 1`). -/
theorem isometry_stinespringOp_iff : Isometry φ.stinespringOp ↔ φ 1 = 1 := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self, φ.stinespringOp_adjoint_comp_self]

/-- **Stinespring's dilation theorem (unital domain)**. The implementing operator `V` of the
minimal dilation is an isometry exactly when `φ 1 = 1`
(Stinespring 1955, Theorem 1 and §3, p. 213; Blackadar II.6.9.7). -/
theorem stinespring :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : D →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      (∀ a, φ a = V.adjoint.comp ((π a).comp V)) ∧ ‖V‖ ^ 2 = ‖φ 1‖ ∧
      (Submodule.span ℂ {x : K | ∃ (a : D) (ξ : H), x = π a (V ξ)}).topologicalClosure = ⊤ ∧
      (Isometry V ↔ φ 1 = 1) :=
  ⟨φ.Stinespring, inferInstance, inferInstance, inferInstance, φ.stinespringStarAlgHom,
    φ.stinespringOp, fun a => (φ.stinespring_eq a).symm, φ.norm_stinespringOp_sq_eq_norm_map_one,
    φ.topologicalClosure_span_stinespring, φ.isometry_stinespringOp_iff⟩

end Unital

end CompletelyPositiveMap
