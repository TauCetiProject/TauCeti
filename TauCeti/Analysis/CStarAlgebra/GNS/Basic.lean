/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Basic

/-!
# The GNS class map and cyclic vector

For a positive linear functional `f` on a possibly nonunital C⋆-algebra `A`, Mathlib's
`PositiveLinearMap.PreGNS` is `A` with the semi-inner product `⟪a, b⟫ = f (a⋆ b)`. Positive
functionals on C⋆-algebras are bounded, `PositiveLinearMap.exists_norm_apply_le`, so
`‖[a]‖ ^ 2 = f (a⋆ a) ≤ C ‖a‖ ^ 2` and the class map `f.toPreGNS : A → f.PreGNS` is continuous.
This lets norm-continuous families in `A`, such as orbits of point-norm continuous actions, be
transported to the GNS space. Composed with the embedding into the completion, it is the
continuous linear class map `f.toGNS : A →L[ℂ] f.GNS`, `a ↦ [a]`, which has dense range.
For a faithful functional on a finite-dimensional algebra it is bijective
(`PositiveLinearMap.toGNS_bijective_of_finiteDimensional`).
Its norm is at most the square root of the norm of `f`, so for a norm-one functional
`‖[a]‖ ≤ ‖a‖`. If `A` is separable, this dense continuous image makes `f.GNS` separable.
The GNS space is nonzero exactly when `f` is nonzero (`PositiveLinearMap.nontrivial_gns_iff`). The
GNS representation acts on classes by left multiplication, `π(a)[b] = [a * b]`.

For a unital algebra, `PositiveLinearMap.gnsVector` is the class of the unit. Its orbit under
Mathlib's GNS representation is dense and its vector functional recovers the original positive
functional. Its squared norm—and the squared operator norm of `toSpanSingleton ℂ f.gnsVector`—equals
the operator norm of `f`, so it has norm one when the functional is normalized. This identifies a
state with a concrete vector state, allowing comparison of scalar laws with spectral measures.

## References

* G. J. Murphy, *C⋆-Algebras and Operator Theory*, §3.3.
-/

public section

open scoped ComplexOrder NNReal

namespace PositiveLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The GNS pre-Hilbert class map is bounded by the square root of the norm of the functional. -/
theorem norm_toPreGNS_le (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖f.toPreGNS a‖ ≤
      Real.sqrt ‖(PositiveContinuousLinearMap.ofClass (R := ℂ) f : A →L[ℂ] ℂ)‖ * ‖a‖ := by
  calc
    ‖f.toPreGNS a‖ = Real.sqrt ‖f (star a * a)‖ := by simp [preGNS_norm_def']
    _ ≤ Real.sqrt (‖(PositiveContinuousLinearMap.ofClass f : A →L[ℂ] ℂ)‖ * ‖a‖ ^ 2) := by
      gcongr
      simpa [CStarRing.norm_star_mul_self, sq] using
        (PositiveContinuousLinearMap.ofClass f).toContinuousLinearMap.le_opNorm (star a * a)
    _ = Real.sqrt ‖(PositiveContinuousLinearMap.ofClass f : A →L[ℂ] ℂ)‖ * ‖a‖ := by
      rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The class map of a positive linear functional on a C⋆-algebra into its GNS pre-Hilbert space
is continuous. -/
@[fun_prop]
theorem continuous_toPreGNS (f : A →ₚ[ℂ] ℂ) : Continuous (f.toPreGNS : A → f.PreGNS) :=
  AddMonoidHomClass.continuous_of_bound f.toPreGNS _ (f.norm_toPreGNS_le)

/-- The class map `a ↦ [a]` of a positive linear functional on a C⋆-algebra into its GNS Hilbert
space, as a continuous linear map. -/
noncomputable def toGNS (f : A →ₚ[ℂ] ℂ) : A →L[ℂ] f.GNS :=
  UniformSpace.Completion.toComplL.comp ⟨f.toPreGNS.toLinearMap, f.continuous_toPreGNS⟩

@[simp]
theorem toGNS_apply (f : A →ₚ[ℂ] ℂ) (a : A) : f.toGNS a = (f.toPreGNS a : f.GNS) :=
  (rfl)

/-- The inner product of two GNS classes is the functional evaluated on `a⋆ b`. -/
theorem inner_toGNS (f : A →ₚ[ℂ] ℂ) (a b : A) :
    inner ℂ (f.toGNS a) (f.toGNS b) = f (star a * b) := by
  simp [preGNS_inner_def]

/-- The classes of elements of `A` are dense in the GNS Hilbert space. -/
theorem denseRange_toGNS (f : A →ₚ[ℂ] ℂ) : DenseRange f.toGNS :=
  UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- Two continuous semilinear maps from the GNS space to a Hausdorff space are equal when they
agree on the classes of the pre-GNS space, which are dense. -/
theorem gns_continuousLinearMap_ext (f : A →ₚ[ℂ] ℂ) {R : Type*} [Semiring R] {σ : ℂ →+* R}
    {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module R E]
    {T S : f.GNS →SL[σ] E} (h : ∀ c : f.PreGNS, T c = S c) : T = S := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c => exact h c

/-- Two bounded operators on the GNS Hilbert space with the same matrix coefficients on GNS
classes are equal. -/
theorem eq_of_inner_toGNS_eq (f : A →ₚ[ℂ] ℂ) {S T : f.GNS →L[ℂ] f.GNS}
    (h : ∀ a b, inner ℂ (f.toGNS a) (S (f.toGNS b)) = inner ℂ (f.toGNS a) (T (f.toGNS b))) :
    S = T := by
  ext v
  refine f.denseRange_toGNS.eq_of_inner_right ℂ fun a => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
  congr 1
  refine f.denseRange_toGNS.eq_of_inner_left ℂ fun b => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  exact h a b

/-- A separable C⋆-algebra has separable GNS Hilbert spaces for all its positive functionals. -/
instance (f : A →ₚ[ℂ] ℂ) [TopologicalSpace.SeparableSpace A] :
    TopologicalSpace.SeparableSpace f.GNS :=
  f.denseRange_toGNS.separableSpace f.toGNS.continuous

/-- The squared norm of a GNS class is the value of the functional on `a⋆a`. -/
theorem norm_toGNS_sq (f : A →ₚ[ℂ] ℂ) (a : A) :
    (‖f.toGNS a‖ ^ 2 : ℂ) = f (star a * a) := by
  simp [preGNS_norm_sq]

/-- The GNS class map is bounded by the square root of the norm of the functional. In
particular, it is contractive for a norm-one positive functional. -/
theorem norm_toGNS_le (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖f.toGNS a‖ ≤
      Real.sqrt ‖(PositiveContinuousLinearMap.ofClass (R := ℂ) f : A →L[ℂ] ℂ)‖ * ‖a‖ := by
  simpa only [toGNS_apply, UniformSpace.Completion.norm_coe] using f.norm_toPreGNS_le a

/-- A GNS class vanishes exactly when its positive square has zero mass. -/
-- Not a simp lemma: `toGNS_apply` already rewrites the class map to the completion embedding.
theorem toGNS_eq_zero_iff (f : A →ₚ[ℂ] ℂ) (a : A) :
    f.toGNS a = 0 ↔ f (star a * a) = 0 := by
  rw [← f.norm_toGNS_sq, ← Complex.ofReal_pow, Complex.ofReal_eq_zero, sq_eq_zero_iff,
    norm_eq_zero]

/-- The GNS space of a positive functional is nonzero exactly when the functional is nonzero. -/
theorem nontrivial_gns_iff (f : A →ₚ[ℂ] ℂ) : Nontrivial f.GNS ↔ f ≠ 0 := by
  rw [← not_subsingleton_iff_nontrivial, not_iff_not]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `f` vanishes on the elements `star b * b`, which span `A`.
    have hf : f.toLinearMap = 0 := LinearMap.ext_on CStarAlgebra.span_nonneg fun x hx ↦ by
      obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
      simpa using (f.toGNS_eq_zero_iff b).1 (Subsingleton.elim _ _)
    exact DFunLike.ext _ _ fun a ↦ by simpa using LinearMap.congr_fun hf a
  · rintro rfl
    exact subsingleton_of_forall_eq 0 fun v ↦ (denseRange_toGNS 0).induction_on v
      (isClosed_eq continuous_id continuous_const) fun a ↦ (toGNS_eq_zero_iff 0 a).2 (by simp)

/-- On a finite-dimensional algebra the GNS class map is onto, even without faithfulness. -/
theorem toGNS_surjective_of_finiteDimensional (f : A →ₚ[ℂ] ℂ) [FiniteDimensional ℂ A] :
    Function.Surjective f.toGNS := by
  exact fun v ↦ f.denseRange_toGNS.induction_on v
    (LinearMap.range f.toGNS.toLinearMap).isClosed_of_finiteDimensional (fun a ↦ ⟨a, rfl⟩)

/-- The GNS space of a positive functional on a finite-dimensional algebra is finite-dimensional. -/
instance (f : A →ₚ[ℂ] ℂ) [FiniteDimensional ℂ A] : FiniteDimensional ℂ f.GNS :=
  Module.Finite.of_surjective f.toGNS.toLinearMap f.toGNS_surjective_of_finiteDimensional

/-- For a faithful positive functional on a finite-dimensional C⋆-algebra, the GNS class map
`A → L²(A, f)` is bijective. -/
theorem toGNS_bijective_of_finiteDimensional (f : A →ₚ[ℂ] ℂ) [FiniteDimensional ℂ A]
    (hfaith : ∀ a, f (star a * a) = 0 → a = 0) : Function.Bijective f.toGNS :=
  ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ hfaith a ((f.toGNS_eq_zero_iff a).1 ha),
    f.toGNS_surjective_of_finiteDimensional⟩

/-- The GNS representation acts on classes by left multiplication: `π(a)[b] = [a * b]`. -/
-- Not a simp lemma: `toGNS_apply` already rewrites the class map to the completion embedding.
theorem gnsNonUnitalStarAlgHom_apply_toGNS (f : A →ₚ[ℂ] ℂ) (a b : A) :
    f.gnsNonUnitalStarAlgHom a (f.toGNS b) = f.toGNS (a * b) := by
  simp

section Unital

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The canonical cyclic vector of the GNS representation of a positive functional: the class
of the unit. It is a unit vector precisely when the functional is normalized. -/
noncomputable def gnsVector (f : B →ₚ[ℂ] ℂ) : f.GNS :=
  (f.toPreGNS 1 : f.GNS)

/-- The canonical GNS vector is the class of the unit. -/
theorem gnsVector_def (f : B →ₚ[ℂ] ℂ) : f.gnsVector = (f.toPreGNS 1 : f.GNS) := (rfl)

/-- The canonical GNS vector is the image of the unit under the class map `f.toGNS`. -/
theorem gnsVector_eq_toGNS_one (f : B →ₚ[ℂ] ℂ) : f.gnsVector = f.toGNS 1 := (rfl)

/-- Acting on the canonical GNS vector produces the class of the acting element. -/
@[simp]
theorem gnsNonUnitalStarAlgHom_apply_gnsVector (f : B →ₚ[ℂ] ℂ) (a : B) :
    f.gnsNonUnitalStarAlgHom a f.gnsVector = (f.toPreGNS a : f.GNS) := by
  simp [gnsVector_def]

/-- The range of the unital GNS representation equals the range of the non-unital GNS
representation. -/
@[simp]
theorem range_gnsStarAlgHom (f : B →ₚ[ℂ] ℂ) :
    Set.range f.gnsStarAlgHom = Set.range f.gnsNonUnitalStarAlgHom :=
  congrArg Set.range (funext f.gnsStarAlgHom_apply)

/-- Inner products of orbit vectors in the GNS representation recover the star pairing of
the original functional. -/
theorem inner_gnsStarAlgHom_gnsVector (f : B →ₚ[ℂ] ℂ) (a b : B) :
    inner ℂ (f.gnsStarAlgHom a f.gnsVector) (f.gnsStarAlgHom b f.gnsVector) =
      f (star a * b) := by
  simp [preGNS_inner_def]

/-- Pairing the canonical GNS vector with the class of `a` recovers the functional at `a`.
Together with the action formula, this identifies the functional with its GNS vector state. -/
@[simp]
theorem inner_gnsVector_coe (f : B →ₚ[ℂ] ℂ) (a : B) :
    inner ℂ f.gnsVector (f.toPreGNS a : f.GNS) = f a := by
  simp [gnsVector_def, preGNS_inner_def]

/-- The orbit of the canonical GNS vector is dense, so this vector is cyclic. -/
theorem denseRange_gnsStarAlgHom_gnsVector (f : B →ₚ[ℂ] ℂ) :
    DenseRange (fun a : B => f.gnsStarAlgHom a f.gnsVector) := by
  simpa [Function.comp_def] using
    UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
      (UniformSpace.Completion.continuous_coe f.PreGNS)

/-- Two operators in the GNS commutant that agree on the cyclic vector are equal. -/
theorem eq_of_apply_gnsVector_eq (f : B →ₚ[ℂ] ℂ) {S T : f.GNS →L[ℂ] f.GNS}
    (hS : S ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hST : S f.gnsVector = T f.gnsVector) : S = T := by
  ext v
  refine f.denseRange_gnsStarAlgHom_gnsVector.induction_on v
    (isClosed_eq S.continuous T.continuous) fun a => ?_
  calc S (f.gnsStarAlgHom a f.gnsVector)
      = (S * f.gnsNonUnitalStarAlgHom a) f.gnsVector := by
        simp [gnsStarAlgHom_apply, mul_apply_eq_comp]
    _ = f.gnsNonUnitalStarAlgHom a (S f.gnsVector) := by
        rw [← hS _ ⟨a, rfl⟩, mul_apply_eq_comp]
    _ = f.gnsNonUnitalStarAlgHom a (T f.gnsVector) := by rw [hST]
    _ = (T * f.gnsNonUnitalStarAlgHom a) f.gnsVector := by
        rw [← mul_apply_eq_comp, hT _ ⟨a, rfl⟩]
    _ = T (f.gnsStarAlgHom a f.gnsVector) := by
        simp [gnsStarAlgHom_apply, mul_apply_eq_comp]

/-- An operator in the GNS commutant that kills the cyclic vector is zero. -/
theorem eq_zero_of_apply_gnsVector_eq_zero (f : B →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hTΩ : T f.gnsVector = 0) : T = 0 :=
  f.eq_of_apply_gnsVector_eq hT (fun _ _ => by simp) (by simpa using hTΩ)

/-- The squared norm of the canonical GNS vector is the mass of the functional. -/
theorem norm_gnsVector_sq (f : B →ₚ[ℂ] ℂ) : (‖f.gnsVector‖ ^ 2 : ℂ) = f 1 := by
  simp [gnsVector_def, preGNS_norm_sq]

/-- A normalized positive functional has a unit canonical GNS vector. -/
theorem norm_gnsVector (f : B →ₚ[ℂ] ℂ) (hf : f 1 = 1) : ‖f.gnsVector‖ = 1 := by
  have h := f.norm_gnsVector_sq
  rw [hf, ← Complex.ofReal_pow, Complex.ofReal_eq_one] at h
  nlinarith [norm_nonneg f.gnsVector]

/-- `‖f.gnsVector‖ ^ 2` equals the operator norm of `f`. -/
theorem norm_gnsVector_sq_eq_opNorm (f : B →ₚ[ℂ] ℂ) :
    ‖f.gnsVector‖ ^ 2 = ‖(PositiveContinuousLinearMap.ofClass (R := ℂ) f : B →L[ℂ] ℂ)‖ := by
  let g : B →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass (R := ℂ) f
  have hg1 : (‖(g : B →L[ℂ] ℂ)‖ : ℂ) = f 1 := g.ofReal_opNorm_eq_map_one
  have hsq : ((‖f.gnsVector‖ ^ 2 : ℝ) : ℂ) = f 1 := by simpa using f.norm_gnsVector_sq
  exact Complex.ofReal_inj.mp (hsq.trans hg1.symm)

/-- The squared operator norm of `toSpanSingleton ℂ f.gnsVector` equals the operator norm of `f`. -/
theorem norm_toSpanSingleton_gnsVector_sq (f : B →ₚ[ℂ] ℂ) :
    ‖ContinuousLinearMap.toSpanSingleton ℂ f.gnsVector‖ ^ 2 =
      ‖(PositiveContinuousLinearMap.ofClass (R := ℂ) f : B →L[ℂ] ℂ)‖ := by
  have hV : ‖ContinuousLinearMap.toSpanSingleton ℂ f.gnsVector‖ = ‖f.gnsVector‖ :=
    (ContinuousLinearMap.toSpanSingletonLIE ℂ f.GNS).norm_map f.gnsVector
  rw [hV, f.norm_gnsVector_sq_eq_opNorm]

end Unital

end PositiveLinearMap

namespace PositiveContinuousLinearMap

/-- For a positive contraction `e`, the squared distance from its GNS class to the class of
the unit is at most the norm of the functional minus the real part of its value at `e`. -/
theorem norm_gnsVector_sub_toGNS_sq_le {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →P[ℂ] ℂ) {e : A} (he : 0 ≤ e) (he₁ : ‖e‖ ≤ 1) :
    ‖f.gnsVector - f.toGNS e‖ ^ 2 ≤ ‖(f : A →L[ℂ] ℂ)‖ - (f e).re := by
  rw [PositiveLinearMap.gnsVector_eq_toGNS_one, ← map_sub]
  have hnorm : ‖f.toGNS (1 - e)‖ ^ 2 = ‖f (star (1 - e) * (1 - e))‖ := by
    simpa only [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_sq,
      coe_toPositiveLinearMap] using
      congrArg norm (f.norm_toGNS_sq (1 - e))
  rw [hnorm]
  exact f.norm_map_star_one_sub_mul_one_sub_le he he₁

end PositiveContinuousLinearMap
