/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
import TauCeti.Analysis.CStarAlgebra.Module.Factorization

/-!
# The KSGNS module of a completely positive map into adjointable operators

Let `E` be a complete Hilbert C⋆-module over `C` (for a right Hilbert `B`-module take `C = Bᵐᵒᵖ`)
and let `φ : A →CP AdjointableMap C E E` be a completely positive map from a possibly nonunital
C⋆-algebra `A`. The algebraic tensor product `A ⊗[ℂ] E` carries the `C`-valued semi-inner product

`⟨a ⊗ x, b ⊗ y⟩ = ⟨x, φ (a⋆ b) y⟩`,

which is positive because `φ` is completely positive. Its separated completion
`φ.KSGNS` is a Hilbert `C`-module, on which `A` acts by adjointable operators through left
multiplication of the first factor. This is the construction of Kasparov, Stinespring, Gelfand,
Naimark and Segal. No strictness of `φ` is needed here. When `φ` is a `⋆`-homomorphism the form is
that of the interior tensor product `A ⊗_A E`. The form used here is the same
`TauCeti.InteriorTensor.innerForm`, with `A` as a right Hilbert module over itself, and its
positivity and the bound for left multiplication are the general statements for that form.

## Main declarations

* `CompletelyPositiveMap.PreKSGNS`: the algebraic tensor product with the form, and the linear
  equivalence `CompletelyPositiveMap.toPreKSGNS` from `A ⊗[ℂ] E` to it, with `inner_toPreKSGNS` and
  `smul_toPreKSGNS`.
* `CompletelyPositiveMap.KSGNS`: the KSGNS module, a complete Hilbert `C`-module.
* `CompletelyPositiveMap.toKSGNS`: the bounded bilinear map `(a, x) ↦ a ⊗ x` into it, with
  `inner_toKSGNS`, `smul_toKSGNS`, `norm_toKSGNS_le` and `dense_span_range_toKSGNS`.
* `CompletelyPositiveMap.toKSGNSLinearMap`: the map `A ⊗[ℂ] E →ₗ[ℂ] φ.KSGNS`, with dense range.
  Its kernel consists of the null vectors of the form (`toKSGNSLinearMap_eq_zero_iff`).
* `CompletelyPositiveMap.KSGNS.ext`, `CompletelyPositiveMap.KSGNS.adjointableMap_ext`,
  `CompletelyPositiveMap.KSGNS.induction_on`: extensionality and induction.
* `CompletelyPositiveMap.KSGNS.unitaryOfInner`: a linear map from `A ⊗[ℂ] E` with dense range in a
  complete Hilbert `C`-module that carries the form to the inner product extends to a unitary.
* `CompletelyPositiveMap.ksgnsHom`: the representation `π c (a ⊗ x) = (c * a) ⊗ x`, which is
  nondegenerate (`isNondegenerateAction_ksgnsHom`).

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 5.
* The separated completion follows the Hilbert-space case in
  `TauCeti.Analysis.CStarAlgebra.Stinespring.Basic` and the interior tensor product in
  `TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic`.
-/

public section

open TauCeti TauCeti.InteriorTensor TensorProduct UniformSpace
open scoped CStarAlgebra

namespace CompletelyPositiveMap

variable {A C E : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C E] [CStarModule C E] [CompleteSpace E]
  (φ : A →CP AdjointableMap C E E)

/-! ### The algebraic tensor product with the KSGNS form -/

/-- The algebraic tensor product `A ⊗[ℂ] E` equipped with the semi-inner product
`⟨a ⊗ x, b ⊗ y⟩ = ⟨x, φ (a⋆ b) y⟩` of a completely positive map `φ : A →CP L(E)`. -/
def PreKSGNS (_φ : A →CP AdjointableMap C E E) : Type _ := A ⊗[ℂ] E

noncomputable instance : AddCommGroup φ.PreKSGNS := inferInstanceAs (AddCommGroup (A ⊗[ℂ] E))

noncomputable instance : Module ℂ φ.PreKSGNS := inferInstanceAs (Module ℂ (A ⊗[ℂ] E))

/-- The linear equivalence from `A ⊗[ℂ] E` to `φ.PreKSGNS`. -/
def toPreKSGNS : (A ⊗[ℂ] E) ≃ₗ[ℂ] φ.PreKSGNS := LinearEquiv.refl ℂ _

noncomputable instance : SMul C φ.PreKSGNS :=
  ⟨fun c t ↦ φ.toPreKSGNS (coeffAction A c (φ.toPreKSGNS.symm t))⟩

/-- The positive semidefinite `C`-module structure on `φ.PreKSGNS` given by the semi-inner product
`⟨a ⊗ x, b ⊗ y⟩ = ⟨x, φ (a⋆ b) y⟩`. -/
noncomputable def preKSGNSCore : PosSemidefCStarModule.Core C φ.PreKSGNS where
  inner t t' := innerForm φ (φ.toPreKSGNS.symm t) (φ.toPreKSGNS.symm t')
  inner_add_right := by simp
  inner_self_nonneg := innerForm_self_nonneg φ _
  inner_smul_right {a x y} :=
    innerForm_coeffAction_right φ a (φ.toPreKSGNS.symm x) (φ.toPreKSGNS.symm y)
  inner_smul_right_complex := by simp
  star_inner x y := star_innerForm φ (φ.toPreKSGNS.symm x) (φ.toPreKSGNS.symm y)

noncomputable instance : SeminormedAddCommGroup φ.PreKSGNS :=
  φ.preKSGNSCore.toSeminormedAddCommGroup denseRange_id

noncomputable instance : NormedSpace ℂ φ.PreKSGNS :=
  φ.preKSGNSCore.toNormedSpace denseRange_id

noncomputable instance : PosSemidefCStarModule C φ.PreKSGNS :=
  φ.preKSGNSCore.toPosSemidefCStarModule

/-- The semi-inner product of `φ.PreKSGNS` is `TauCeti.InteriorTensor.innerForm φ`. -/
@[simp] theorem inner_toPreKSGNS (t t' : A ⊗[ℂ] E) :
    inner C (φ.toPreKSGNS t) (φ.toPreKSGNS t') = innerForm φ t t' := (rfl)

/-- The coefficient algebra acts on `φ.PreKSGNS` through the second factor. -/
@[simp] theorem smul_toPreKSGNS (c : C) (t : A ⊗[ℂ] E) :
    c • φ.toPreKSGNS t = φ.toPreKSGNS (coeffAction A c t) := (rfl)

/-! ### The KSGNS module -/

/-- The KSGNS module of `φ : A →CP L(E)`: the separated completion of `A ⊗[ℂ] E` for the
semi-inner product `⟨a ⊗ x, b ⊗ y⟩ = ⟨x, φ (a⋆ b) y⟩`, a Hilbert `C`-module. -/
def KSGNS : Type _ := Completion φ.PreKSGNS

noncomputable instance : NormedAddCommGroup φ.KSGNS :=
  inferInstanceAs (NormedAddCommGroup (Completion φ.PreKSGNS))

noncomputable instance : NormedSpace ℂ φ.KSGNS :=
  inferInstanceAs (NormedSpace ℂ (Completion φ.PreKSGNS))

instance : CompleteSpace φ.KSGNS := inferInstanceAs (CompleteSpace (Completion φ.PreKSGNS))

noncomputable instance : SMul C φ.KSGNS := inferInstanceAs (SMul C (Completion φ.PreKSGNS))

noncomputable instance : CStarModule C φ.KSGNS :=
  inferInstanceAs (CStarModule C (Completion φ.PreKSGNS))

/-- Over a unital C⋆-algebra `D`, the KSGNS module of a map into the adjointable operators on a
right Hilbert `D`-module is a right `D`-module. As for `TauCeti.InteriorTensorProduct`, this is an
instance for right modules only, so that it does not compete with the complex vector space
structure. -/
noncomputable instance KSGNS.instModuleMulOpposite {D F : Type*} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Dᵐᵒᵖ F] [CStarModule Dᵐᵒᵖ F]
    [CompleteSpace F] (ψ : A →CP AdjointableMap Dᵐᵒᵖ F F) : Module Dᵐᵒᵖ ψ.KSGNS :=
  CStarModule.module Dᵐᵒᵖ ψ.KSGNS

/-- The canonical linear map from `A ⊗[ℂ] E` to the KSGNS module. -/
noncomputable def toKSGNSLinearMap : A ⊗[ℂ] E →ₗ[ℂ] φ.KSGNS :=
  (Completion.toComplₗᵢ (𝕜 := ℂ) (E := φ.PreKSGNS)).toLinearMap ∘ₗ φ.toPreKSGNS.toLinearMap

private theorem toKSGNSLinearMap_apply (t : A ⊗[ℂ] E) :
    φ.toKSGNSLinearMap t = (φ.toPreKSGNS t : Completion φ.PreKSGNS) := (rfl)

/-- The algebraic tensor product has dense range in the KSGNS module. -/
theorem denseRange_toKSGNSLinearMap : DenseRange φ.toKSGNSLinearMap :=
  (funext φ.toKSGNSLinearMap_apply : ⇑φ.toKSGNSLinearMap = _) ▸
    Completion.denseRange_coe.comp φ.toPreKSGNS.surjective.denseRange
      (Completion.continuous_coe _)

@[simp] theorem inner_toKSGNSLinearMap (t t' : A ⊗[ℂ] E) :
    inner C (φ.toKSGNSLinearMap t) (φ.toKSGNSLinearMap t') = innerForm φ t t' :=
  -- `φ.KSGNS` carries the inner product of `Completion φ.PreKSGNS`.
  (PosSemidefCStarModule.inner_coe (A := C) _ _).trans (φ.inner_toPreKSGNS t t')

@[simp] theorem smul_toKSGNSLinearMap (c : C) (t : A ⊗[ℂ] E) :
    c • φ.toKSGNSLinearMap t = φ.toKSGNSLinearMap (coeffAction A c t) :=
  -- `φ.KSGNS` carries the `C`-action of `Completion φ.PreKSGNS`.
  (Completion.coe_smul c (φ.toPreKSGNS t)).symm.trans
    (congrArg ((↑) : φ.PreKSGNS → Completion φ.PreKSGNS) (φ.smul_toPreKSGNS c t))

theorem norm_toKSGNSLinearMap_sq (t : A ⊗[ℂ] E) :
    ‖φ.toKSGNSLinearMap t‖ ^ 2 = ‖innerForm φ t t‖ := by
  rw [CStarModule.norm_sq_eq C, inner_toKSGNSLinearMap]

/-- A tensor is zero in the KSGNS module exactly when it is a null vector of the form. -/
theorem toKSGNSLinearMap_eq_zero_iff {t : A ⊗[ℂ] E} :
    φ.toKSGNSLinearMap t = 0 ↔ innerForm φ t t = 0 := by
  rw [← CStarModule.inner_self (A := C), inner_toKSGNSLinearMap]

/-- Two tensors are equal in the KSGNS module exactly when their difference is a null vector of the
form. -/
theorem toKSGNSLinearMap_eq_iff {t t' : A ⊗[ℂ] E} :
    φ.toKSGNSLinearMap t = φ.toKSGNSLinearMap t' ↔ innerForm φ (t - t') (t - t') = 0 := by
  rw [← sub_eq_zero, ← map_sub, toKSGNSLinearMap_eq_zero_iff]

theorem norm_toKSGNSLinearMap_tmul_le (a : A) (x : E) :
    ‖φ.toKSGNSLinearMap (a ⊗ₜ x)‖ ≤ √‖φ.toContinuousLinearMap‖ * ‖a‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hform : innerForm φ (a ⊗ₜ x) (a ⊗ₜ x) = inner C x (φ (star a * a) x) := by simp
  have hbound : (√‖φ.toContinuousLinearMap‖ * ‖a‖ * ‖x‖) ^ 2 =
      ‖φ.toContinuousLinearMap‖ * ‖star a * a‖ * ‖x‖ ^ 2 := by
    rw [CStarRing.norm_star_mul_self, mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), sq ‖a‖]
  rw [norm_toKSGNSLinearMap_sq, hform, hbound]
  calc ‖inner C x (φ (star a * a) x)‖ ≤ ‖x‖ * (‖φ (star a * a)‖ * ‖x‖) :=
        (CStarModule.norm_inner_le E).trans (by gcongr; exact (φ (star a * a)).le_opNorm x)
    _ ≤ ‖x‖ * (‖φ.toContinuousLinearMap‖ * ‖star a * a‖ * ‖x‖) := by
        gcongr; simpa using φ.toContinuousLinearMap.le_opNorm (star a * a)
    _ = ‖φ.toContinuousLinearMap‖ * ‖star a * a‖ * ‖x‖ ^ 2 := by ring

/-- The bounded bilinear map `(a, x) ↦ a ⊗ x` into the KSGNS module. -/
noncomputable def toKSGNS : A →L[ℂ] E →L[ℂ] φ.KSGNS :=
  ((TensorProduct.mk ℂ A E).compr₂ φ.toKSGNSLinearMap).mkContinuous₂
    √‖φ.toContinuousLinearMap‖ φ.norm_toKSGNSLinearMap_tmul_le

@[simp] theorem toKSGNSLinearMap_tmul (a : A) (x : E) :
    φ.toKSGNSLinearMap (a ⊗ₜ x) = φ.toKSGNS a x := (rfl)

/-- The inner product of elementary tensors: `⟨a ⊗ x, b ⊗ y⟩ = ⟨x, φ (a⋆ b) y⟩`. -/
@[simp] theorem inner_toKSGNS (a b : A) (x y : E) :
    inner C (φ.toKSGNS a x) (φ.toKSGNS b y) = inner C x (φ (star a * b) y) := by
  simp [← toKSGNSLinearMap_tmul]

/-- The coefficient algebra acts on the second factor: `c • (a ⊗ x) = a ⊗ (c • x)`. -/
@[simp] theorem smul_toKSGNS (c : C) (a : A) (x : E) :
    c • φ.toKSGNS a x = φ.toKSGNS a (c • x) := by
  simp [← toKSGNSLinearMap_tmul]

theorem norm_toKSGNS_le (a : A) : ‖φ.toKSGNS a‖ ≤ √‖φ.toContinuousLinearMap‖ * ‖a‖ :=
  (φ.toKSGNS a).opNorm_le_bound (by positivity) (φ.norm_toKSGNSLinearMap_tmul_le a)

/-- The elementary tensors `a ⊗ x` span a dense subspace of the KSGNS module. -/
theorem dense_span_range_toKSGNS :
    Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ φ.toKSGNS p.1 p.2) : Set φ.KSGNS) := by
  have h : (Set.range fun p : A × E ↦ φ.toKSGNS p.1 p.2) =
      φ.toKSGNSLinearMap '' {t | ∃ a x, a ⊗ₜ[ℂ] x = t} := by
    ext z; simp
  rw [h, ← Submodule.map_span, TensorProduct.span_tmul_eq_top, Submodule.map_top,
    LinearMap.coe_range]
  exact φ.denseRange_toKSGNSLinearMap

/-- Two continuous (semi)linear maps out of the KSGNS module agree once they agree on the
elementary tensors. -/
@[ext]
theorem KSGNS.ext {φ : A →CP AdjointableMap C E E} {R G : Type*} [Semiring R] {σ : ℂ →+* R}
    [TopologicalSpace G] [AddCommMonoid G] [Module R G] [T2Space G] {f g : φ.KSGNS →SL[σ] G}
    (h : ∀ a x, f (φ.toKSGNS a x) = g (φ.toKSGNS a x)) : f = g :=
  ContinuousLinearMap.ext_on φ.dense_span_range_toKSGNS (by rintro _ ⟨⟨a, x⟩, rfl⟩; exact h a x)

/-- Two adjointable maps out of the KSGNS module agree once they agree on the elementary tensors. -/
@[ext]
theorem KSGNS.adjointableMap_ext {φ : A →CP AdjointableMap C E E} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul C G] [CStarModule C G]
    {S T : AdjointableMap C φ.KSGNS G} (h : ∀ a x, S (φ.toKSGNS a x) = T (φ.toKSGNS a x)) :
    S = T :=
  AdjointableMap.ext fun z ↦ DFunLike.congr_fun
    (KSGNS.ext (f := S.toContinuousLinearMap) (g := T.toContinuousLinearMap) h) z

/-- Induction principle for closed predicates on the KSGNS module: a closed property holding on the
image of the algebraic tensor product holds everywhere. -/
@[elab_as_elim]
theorem KSGNS.induction_on {φ : A →CP AdjointableMap C E E} {p : φ.KSGNS → Prop} (z : φ.KSGNS)
    (hp : IsClosed {z | p z}) (h : ∀ t, p (φ.toKSGNSLinearMap t)) : p z :=
  φ.denseRange_toKSGNSLinearMap.induction_on z hp h

section UnitaryOfInner

variable {φ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul C G] [CStarModule C G]
  [CompleteSpace G] (f : A ⊗[ℂ] E →ₗ[ℂ] G) (hf : ∀ t t', inner C (f t) (f t') = innerForm φ t t')
  (hd : DenseRange f)

/-- A linear map `f` from `A ⊗[ℂ] E` to a complete Hilbert `C`-module `G` that carries the form
`⟨a ⊗ x, b ⊗ y⟩ = ⟨x, φ (a⋆ b) y⟩` to the inner product of `G` and has dense range extends to a
module unitary `φ.KSGNS ≅ G`. -/
noncomputable def KSGNS.unitaryOfInner : CStarModuleUnitary C φ.KSGNS G :=
  have hf' (s s' : φ.PreKSGNS) : inner C ((f ∘ₗ φ.toPreKSGNS.symm.toLinearMap) s)
      ((f ∘ₗ φ.toPreKSGNS.symm.toLinearMap) s') = inner C s s' := by
    obtain ⟨t, rfl⟩ := φ.toPreKSGNS.surjective s
    obtain ⟨t', rfl⟩ := φ.toPreKSGNS.surjective s'
    simp [hf]
  have hd' : DenseRange (f ∘ₗ φ.toPreKSGNS.symm.toLinearMap) := by
    simpa [DenseRange, φ.toPreKSGNS.symm.surjective.range_comp] using hd
  -- `φ.KSGNS` is `Completion φ.PreKSGNS`, with its instances.
  { toLinearIsometryEquiv :=
      IsPosSemidefCStarModuleAlong.equivOfInner (NonUnitalStarAlgHom.id ℂ C) _ hf' hd'
    inner_map_map' := IsPosSemidefCStarModuleAlong.inner_equivOfInner denseRange_id _ hf' hd' }

/-- `CompletelyPositiveMap.KSGNS.unitaryOfInner f` extends `f`. -/
@[simp] theorem KSGNS.unitaryOfInner_toKSGNSLinearMap (t : A ⊗[ℂ] E) :
    KSGNS.unitaryOfInner f hf hd (φ.toKSGNSLinearMap t) = f t := by
  rw [toKSGNSLinearMap_apply]
  exact (IsPosSemidefCStarModuleAlong.equivOfInner_coe ..).trans (by simp)

/-- `CompletelyPositiveMap.KSGNS.unitaryOfInner f` on elementary tensors. -/
@[simp] theorem KSGNS.unitaryOfInner_toKSGNS (a : A) (x : E) :
    KSGNS.unitaryOfInner f hf hd (φ.toKSGNS a x) = f (a ⊗ₜ x) :=
  KSGNS.unitaryOfInner_toKSGNSLinearMap f hf hd _

/-- The inverse of `CompletelyPositiveMap.KSGNS.unitaryOfInner f` sends `f t` back to `t`. -/
@[simp] theorem KSGNS.unitaryOfInner_symm_apply (t : A ⊗[ℂ] E) :
    (KSGNS.unitaryOfInner f hf hd).symm (f t) = φ.toKSGNSLinearMap t :=
  (KSGNS.unitaryOfInner f hf hd).symm_apply_eq.mpr (by simp)

end UnitaryOfInner

/-! ### The representation by left multiplication -/

private theorem norm_toKSGNSLinearMap_rTensor_le (c : A) (t : A ⊗[ℂ] E) :
    ‖(φ.toKSGNSLinearMap ∘ₗ rTensor E (AdjointableMap.mulLeft A c)) t‖ ≤
      ‖c‖ * ‖φ.toKSGNSLinearMap t‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [LinearMap.comp_apply, norm_toKSGNSLinearMap_sq, mul_pow, norm_toKSGNSLinearMap_sq]
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (innerForm_rTensor_rTensor_le φ _ t) (innerForm_self_nonneg φ _)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), AdjointableMap.norm_mulLeft]

/-- Left multiplication by `c` on the KSGNS module, as a continuous linear map. -/
private noncomputable def leftMulKSGNS (c : A) : φ.KSGNS →L[ℂ] φ.KSGNS :=
  (φ.toKSGNSLinearMap ∘ₗ rTensor E (AdjointableMap.mulLeft A c)).extendOfNorm φ.toKSGNSLinearMap

private theorem leftMulKSGNS_toKSGNSLinearMap (c : A) (t : A ⊗[ℂ] E) :
    φ.leftMulKSGNS c (φ.toKSGNSLinearMap t) =
      φ.toKSGNSLinearMap (rTensor E (AdjointableMap.mulLeft A c) t) :=
  LinearMap.extendOfNorm_eq φ.denseRange_toKSGNSLinearMap
    ⟨‖c‖, φ.norm_toKSGNSLinearMap_rTensor_le c⟩ t

private theorem inner_leftMulKSGNS_left (c : A) (u v : φ.KSGNS) :
    inner C (φ.leftMulKSGNS c u) v = inner C u (φ.leftMulKSGNS (star c) v) := by
  induction u using KSGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h t =>
    induction v using KSGNS.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h t' => simp [leftMulKSGNS_toKSGNSLinearMap, innerForm_rTensor_left]

/-- Left multiplication by `c` on the KSGNS module, as an adjointable map. -/
private noncomputable def leftMulAdjointable (c : A) : AdjointableMap C φ.KSGNS φ.KSGNS :=
  .ofAdjointPair (φ.leftMulKSGNS c) (φ.leftMulKSGNS (star c)) (φ.inner_leftMulKSGNS_left c)

private theorem leftMulAdjointable_toKSGNS (c a : A) (x : E) :
    φ.leftMulAdjointable c (φ.toKSGNS a x) = φ.toKSGNS (c * a) x := by
  rw [leftMulAdjointable, AdjointableMap.ofAdjointPair_apply, ← toKSGNSLinearMap_tmul,
    leftMulKSGNS_toKSGNSLinearMap]
  simp

private theorem adjoint_leftMulAdjointable (c : A) :
    (φ.leftMulAdjointable c).adjoint = φ.leftMulAdjointable (star c) :=
  AdjointableMap.ext fun z ↦ by simp [leftMulAdjointable]

/-- The representation `π` of `A` on the KSGNS module by adjointable operators: left
multiplication on the first factor, `π c (a ⊗ x) = (c * a) ⊗ x` (`ksgnsHom_toKSGNS`). -/
noncomputable def ksgnsHom : A →⋆ₙₐ[ℂ] AdjointableMap C φ.KSGNS φ.KSGNS where
  toFun := φ.leftMulAdjointable
  map_smul' c a := KSGNS.adjointableMap_ext fun b x ↦ by
    simp [leftMulAdjointable_toKSGNS, smul_mul_assoc]
  map_zero' := KSGNS.adjointableMap_ext fun b x ↦ by simp [leftMulAdjointable_toKSGNS]
  map_add' a b := KSGNS.adjointableMap_ext fun c x ↦ by
    simp [leftMulAdjointable_toKSGNS, add_mul]
  map_mul' a b := KSGNS.adjointableMap_ext fun c x ↦ by
    simp [leftMulAdjointable_toKSGNS, mul_assoc]
  map_star' a := (φ.adjoint_leftMulAdjointable a).symm

/-- The representation on the image of the algebraic tensor product. -/
@[simp] theorem ksgnsHom_toKSGNSLinearMap (c : A) (t : A ⊗[ℂ] E) :
    φ.ksgnsHom c (φ.toKSGNSLinearMap t) =
      φ.toKSGNSLinearMap (rTensor E (AdjointableMap.mulLeft A c) t) :=
  (AdjointableMap.ofAdjointPair_apply ..).trans (φ.leftMulKSGNS_toKSGNSLinearMap c t)

@[simp] theorem ksgnsHom_toKSGNS (c a : A) (x : E) :
    φ.ksgnsHom c (φ.toKSGNS a x) = φ.toKSGNS (c * a) x :=
  φ.leftMulAdjointable_toKSGNS c a x

/-- For a unital domain the KSGNS representation is unital. -/
@[simp] theorem ksgnsHom_one {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (ψ : D →CP AdjointableMap C E E) : ψ.ksgnsHom 1 = 1 :=
  KSGNS.adjointableMap_ext fun a x ↦ by simp

/-- The KSGNS representation is nondegenerate: the vectors `π a z` span a dense subspace. -/
theorem isNondegenerateAction_ksgnsHom : φ.ksgnsHom.IsNondegenerateAction := by
  -- Write `a = c * b`. Then `a ⊗ x = π c (b ⊗ x)`.
  choose b c _ _ _ hbc using fun a : A ↦
    CStarModule.exists_norm_le_one_op_smul_eq (A := A) a one_pos
  have hcb (a : A) : c a * b a = a := by simpa [MulOpposite.smul_eq_mul_unop] using hbc a
  refine .of_dense_span_range (b := fun p : A × E ↦ c p.1)
    (y := fun p ↦ φ.toKSGNS (b p.1) p.2) ?_
  simpa [hcb] using φ.dense_span_range_toKSGNS

end CompletelyPositiveMap
