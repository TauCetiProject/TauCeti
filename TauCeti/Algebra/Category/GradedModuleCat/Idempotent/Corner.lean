/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.RingTheory.Idempotents.Corner.Grading
public import TauCeti.RingTheory.Morita.Corner.Exact

/-!
# The graded corner functor

Let `A` be a `k`-algebra with homogeneous pieces `𝒜 : ℤ → Submodule k A`, and let `e` be an
idempotent of degree zero. The corner `eAe` is graded by the ambient pieces
(`IsIdempotentElem.grading`). For a graded `𝒜`-module `M`, the piece `eM` is a homogeneous
submodule: multiplication by `e` has degree zero, so it commutes with the homogeneous
projections. With the grading of `M`, the piece `eM` is therefore a graded module over the
graded corner, and `M ↦ eM` is a functor

`IsIdempotentElem.gradedCornerFunctor : GradedModuleCat 𝒜 ⥤ GradedModuleCat (he.grading 𝒜)`.

Its degree-`p` piece is `e • Mₚ`. Forgetting the gradings gives the ungraded corner functor
`IsIdempotentElem.cornerFunctor`, and, like that functor, it is exact. Block idempotents of
graded algebras give graded restriction functors in this way, for instance the restriction
functors of graded cyclotomic quiver Hecke algebras.

## Main definitions

* `TauCeti.GradedModuleCat.smulGrading`: the grading of `eM` inherited from `M`, for homogeneous
  `e`.
* `IsIdempotentElem.gradedCornerObj`: the graded corner module `eM`.
* `IsIdempotentElem.gradedCornerFunctor`: the functor `M ↦ eM` on graded modules.
* `IsIdempotentElem.gradedCornerFunctorCompToModuleCatIso`: forgetting the grading of `eM` gives
  the ungraded corner of the underlying module.
* `IsIdempotentElem.gradedCornerShiftIso`: the graded corner functor commutes with the grading
  shifts.

## Main results

* `TauCeti.GradedModuleCat.isHomogeneous_smul_top`: for homogeneous `e`, `eM` is a homogeneous
  submodule.
* `TauCeti.GradedModuleCat.mem_smulGrading_piece_iff`: the degree-`p` elements of `eM` are those
  of degree `p` in `M`.
* `TauCeti.GradedModuleCat.map_subtype_smulGrading_piece`: the degree-`p` piece of `eM` is
  `e • Mₚ`.
* `TauCeti.GradedModuleCat.smulGradedDimension_eq_gradedDimension`: over a field, `gdim_e(M)` is
  the graded dimension of `eM`.
* `IsIdempotentElem.mem_gradedCornerObj_piece_iff`: the degree-`p` elements of `eM` are those of
  degree `p` in `M`.
* `IsIdempotentElem.gradedCornerFunctor_map_exact`: the graded corner functor preserves exact
  sequences, hence finite limits and finite colimits.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.2, for change of rings between categories of graded modules.
-/

public section

noncomputable section

open CategoryTheory
open scoped Pointwise

universe v uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {e : A}

namespace TauCeti.GradedModuleCat

/-- For homogeneous `e`, the piece `eM` of a graded module is a homogeneous submodule: the
homogeneous components of `e • y` are the products of `e` with those of `y`. -/
theorem isHomogeneous_smul_top {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) :
    DirectSum.SetLike.IsHomogeneous M.grading.piece (e • (⊤ : Submodule k M)) := by
  rw [Submodule.pointwise_smul_def, Submodule.map_top]
  exact (isHomogeneous_distribSMul_toLinearMap he M).isHomogeneous_range

/-- For `e` of degree zero, `e • Mₚ` consists of the elements of `eM` of degree `p`. -/
theorem smul_grading_piece_eq_inf (he₀ : e ∈ 𝒜 0) (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    e • M.grading.piece p = M.grading.piece p ⊓ e • (⊤ : Submodule k M) := by
  rw [Submodule.pointwise_smul_def, Submodule.pointwise_smul_def, Submodule.map_top]
  exact (isHomogeneous_distribSMul_toLinearMap he₀ M).map_piece_eq_inf_range_of_degree_zero p

/-- The grading of `eM` inherited from `M`, for homogeneous `e`: its degree-`p` piece consists
of the elements of `eM` of degree `p` in `M`. -/
abbrev smulGrading {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) :
    InternalGrading k ↥(e • (⊤ : Submodule k M)) ℤ :=
  M.grading.submodule _ (isHomogeneous_smul_top he M)

/-- The degree-`p` elements of `eM` are those of degree `p` in `M`. -/
theorem mem_smulGrading_piece_iff {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) {p : ℤ}
    {x : ↥(e • (⊤ : Submodule k M))} :
    x ∈ (smulGrading he M).piece p ↔ (x : M) ∈ M.grading.piece p :=
  M.grading.mem_submodule_piece _ _

/-- For `e` of degree zero, the degree-`p` piece of `eM` is `e • Mₚ`. -/
theorem map_subtype_smulGrading_piece (he₀ : e ∈ 𝒜 0) (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    ((smulGrading he₀ M).piece p).map (e • (⊤ : Submodule k M)).subtype =
      e • M.grading.piece p := by
  rw [InternalGrading.submodule_piece, LinearMap.restrictScalars_self, Submodule.map_comap_subtype,
    smul_grading_piece_eq_inf he₀, inf_comm]

/-- Over a field, the graded dimension of `e • M` is that of `eM` with its inherited grading, for
`e` of degree zero. -/
theorem smulGradedDimension_eq_gradedDimension {k : Type uk} [Field k] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} (he₀ : e ∈ 𝒜 0) (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M] :
    M.smulGradedDimension e = gradedDimension k (fun p ↦ (smulGrading he₀ M).piece p)
      (smulGrading he₀ M).hasFiniteLaurentSupport := by
  ext p
  rw [coeff_smulGradedDimension, coeff_gradedDimension, ← map_subtype_smulGrading_piece he₀ M p,
    Submodule.finrank_map_subtype_eq]

end TauCeti.GradedModuleCat

namespace IsIdempotentElem

open TauCeti TauCeti.GradedModuleCat

variable (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0)

include he₀

/-- **The graded corner module** `eM` of a graded module `M`, for an idempotent `e` of degree
zero: a graded module over the corner `eAe`, with the grading of `M`. -/
abbrev gradedCornerObj (M : GradedModuleCat.{v} 𝒜) : GradedModuleCat.{v} (he.grading 𝒜) where
  carrier := ↥(e • (⊤ : Submodule k M))
  grading := smulGrading he₀ M
  gradedSMul := ⟨fun {_ _} _ _ hb hx ↦ (M.grading.mem_submodule_piece _ _).2 <|
    SetLike.GradedSMul.smul_mem (B := M.grading.piece) ((he.mem_grading_iff 𝒜 _ _).1 hb)
      ((M.grading.mem_submodule_piece _ _).1 hx)⟩

/-- The degree-`p` elements of the graded corner module are those of degree `p` in `M`. -/
theorem mem_gradedCornerObj_piece_iff (M : GradedModuleCat.{v} 𝒜) {p : ℤ}
    {x : he.gradedCornerObj he₀ M} :
    x ∈ (he.gradedCornerObj he₀ M).grading.piece p ↔ (x : M) ∈ M.grading.piece p :=
  mem_smulGrading_piece_iff he₀ M

/-- **The graded corner functor** `M ↦ eM`, from graded `𝒜`-modules to graded modules over the
corner `eAe` of an idempotent `e` of degree zero. A morphism is restricted to the pieces. -/
@[expose]
def gradedCornerFunctor : GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{v} (he.grading 𝒜) where
  obj := he.gradedCornerObj he₀
  map {M N} f := ofHom (M := he.gradedCornerObj he₀ M) (N := he.gradedCornerObj he₀ N)
    { toFun x := ⟨f.hom x.val, he.mem_smul_top_iff_smul_eq_self.2 <| by
        rw [← map_smul, he.smul_eq_self_of_mem_smul_top x.property]⟩
      map_add' _ _ := Subtype.ext (map_add f.hom _ _)
      map_smul' _ _ := Subtype.ext (map_smul f.hom _ _) }
    (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
      rw [add_zero, mem_gradedCornerObj_piece_iff]
      exact map_mem f ((he.mem_gradedCornerObj_piece_iff he₀ M).1 hx))

/-- The graded corner functor sends `M` to the graded corner module `eM`. -/
@[simp]
theorem gradedCornerFunctor_obj (M : GradedModuleCat.{v} 𝒜) :
    (he.gradedCornerFunctor he₀).obj M = he.gradedCornerObj he₀ M :=
  (rfl)

/-- The graded corner functor restricts the underlying map of a morphism. -/
@[simp]
theorem coe_gradedCornerFunctor_map_hom_apply {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (x : he.gradedCornerObj he₀ M) :
    Subtype.val (((he.gradedCornerFunctor he₀).map f).hom x) = f.hom (Subtype.val x) :=
  (rfl)

instance : (he.gradedCornerFunctor.{v} he₀).Additive where
  map_add {M N} _ _ := by
    ext x
    rfl

instance : (he.gradedCornerFunctor.{v} he₀).Linear k where
  map_smul {M N} _ _ := by
    ext x
    rfl

/-- The graded corner functor commutes with the grading shift `M ↦ M{n}`: both composites send
`M` to `eM` with its grading shifted by `n`, so the components are identities. -/
def gradedCornerShiftIso (n : ℤ) :
    shiftFunctor n ⋙ he.gradedCornerFunctor.{v} he₀ ≅
      he.gradedCornerFunctor.{v} he₀ ⋙ shiftFunctor n :=
  NatIso.ofComponents
    (fun M ↦ isoMk (LinearEquiv.refl he.Corner (he.gradedCornerObj he₀ M)) fun p _ ↦
      ((he.mem_gradedCornerObj_piece_iff he₀ _).trans (mem_shiftObj_piece_iff M n p _)).trans
        (((he.mem_gradedCornerObj_piece_iff he₀ M).symm).trans
          (mem_shiftObj_piece_iff _ n p _).symm))
    fun _ ↦ rfl

/-- The components of `IsIdempotentElem.gradedCornerShiftIso` are identities. -/
@[simp]
theorem gradedCornerShiftIso_hom_app_hom (n : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((he.gradedCornerShiftIso he₀ n).hom.app M).hom = LinearMap.id :=
  (rfl)

/-- The inverse components of `IsIdempotentElem.gradedCornerShiftIso` are identities. -/
@[simp]
theorem gradedCornerShiftIso_inv_app_hom (n : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((he.gradedCornerShiftIso he₀ n).inv.app M).hom = LinearMap.id :=
  (rfl)

/-- The graded corner module `eM` of a module `M` finite over `k` is finite over `k`, being the
image of `M` under multiplication by `e`. -/
instance (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M] :
    Module.Finite k ((he.gradedCornerFunctor he₀).obj M) :=
  inferInstanceAs (Module.Finite k ↥(e • (⊤ : Submodule k M)))

/-- The graded corner module and the ungraded corner of `M` have the same elements: `eM` as a
`k`-submodule and as an additive subgroup. -/
def gradedCornerObjLinearEquiv (M : GradedModuleCat.{v} 𝒜) :
    he.gradedCornerObj he₀ M ≃ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ M)) where
  toFun x := ⟨x.val, he.mem_smul_top_iff_smul_eq_self.2
    ((he.mem_smul_top_iff_smul_eq_self (S := k) (M := M)).1 x.property)⟩
  invFun x := ⟨x.val, he.mem_smul_top_iff_smul_eq_self.2
    ((he.mem_smul_top_iff_smul_eq_self (S := ℤ) (M := M)).1 x.property)⟩
  -- Both corner actions apply the same ambient scalar to the subtype value.
  -- Changing the coefficient ring of the submodule only changes the membership proof,
  -- so the inverse laws reduce by proof irrelevance.
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The comparison with the ungraded corner does not change underlying elements. -/
@[simp]
theorem coe_gradedCornerObjLinearEquiv_apply (M : GradedModuleCat.{v} 𝒜)
    (x : he.gradedCornerObj he₀ M) :
    (he.gradedCornerObjLinearEquiv he₀ M x : M) = Subtype.val x :=
  (rfl)

/-- The inverse comparison with the ungraded corner does not change underlying elements. -/
@[simp]
theorem coe_gradedCornerObjLinearEquiv_symm_apply (M : GradedModuleCat.{v} 𝒜)
    (x : ↥(e • (⊤ : Submodule ℤ M))) :
    Subtype.val ((he.gradedCornerObjLinearEquiv he₀ M).symm x) = (x : M) :=
  (rfl)

/-- Forgetting the grading of the graded corner module gives the ungraded corner of the
underlying module. -/
def gradedCornerFunctorCompToModuleCatIso :
    he.gradedCornerFunctor he₀ ⋙ toModuleCat.{v} ≅ toModuleCat.{v} ⋙ he.cornerFunctor :=
  NatIso.ofComponents (fun M ↦ (he.gradedCornerObjLinearEquiv he₀ M).toModuleIso) fun f ↦ by
    ext x
    exact Subtype.ext (he.coe_cornerFunctor_map_hom_apply (toModuleCat.map f) _).symm

/-- The components of the comparison are the linear equivalences `gradedCornerObjLinearEquiv`. -/
@[simp]
theorem gradedCornerFunctorCompToModuleCatIso_hom_app (M : GradedModuleCat.{v} 𝒜) :
    (he.gradedCornerFunctorCompToModuleCatIso he₀).hom.app M =
      (he.gradedCornerObjLinearEquiv he₀ M).toModuleIso.hom :=
  NatIso.ofComponents_hom_app _ _ M

/-- The inverse components of the comparison are the inverse linear equivalences. -/
@[simp]
theorem gradedCornerFunctorCompToModuleCatIso_inv_app (M : GradedModuleCat.{v} 𝒜) :
    (he.gradedCornerFunctorCompToModuleCatIso he₀).inv.app M =
      (he.gradedCornerObjLinearEquiv he₀ M).toModuleIso.inv :=
  NatIso.ofComponents_inv_app _ _ M

/-- **The graded corner functor preserves exact sequences**, since forgetting the gradings gives
the exact ungraded corner functor. -/
theorem gradedCornerFunctor_map_exact (S : ShortComplex (GradedModuleCat.{v} 𝒜)) (hS : S.Exact) :
    (S.map (he.gradedCornerFunctor he₀)).Exact :=
  map_exact_of_compToModuleCatIso (he.gradedCornerFunctorCompToModuleCatIso he₀) hS

/-- The graded corner functor is left exact. -/
instance : Limits.PreservesFiniteLimits (he.gradedCornerFunctor.{v} he₀) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (he.gradedCornerFunctorCompToModuleCatIso he₀)).1

/-- The graded corner functor is right exact. -/
instance : Limits.PreservesFiniteColimits (he.gradedCornerFunctor.{v} he₀) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (he.gradedCornerFunctorCompToModuleCatIso he₀)).2

section ChangeScalars

variable {B : Type*} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B}
  {e' : B} (he' : IsIdempotentElem e') (f : A →ₐ[k] B)
  (hf : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → f a ∈ ℬ p) (heq : f e = e')

/-- Taking an idempotent corner before or after restriction of scalars keeps the same
ambient vectors, with the corner scalar action transported by the induced corner map. -/
def gradedCornerRestrictScalarsLinearEquiv (M : GradedModuleCat.{v} ℬ) :
    he.gradedCornerObj he₀ ((restrictScalars f hf).obj M) ≃ₗ[he.Corner]
      (restrictScalars (he.cornerAlgHom he' f heq)
        (fun _ _ ha ↦ he.cornerAlgHom_mem_grading he' f hf heq ha)).obj
          (he'.gradedCornerObj (heq ▸ hf he₀) M) where
  toFun x := ⟨x.val, he'.mem_smul_top_iff_smul_eq_self.2 (by
    rw [← heq]
    exact he.smul_eq_self_of_mem_smul_top x.property)⟩
  invFun y := ⟨y.val, he.mem_smul_top_iff_smul_eq_self.2 (by
    -- Name the ambient carrier: rewriting inside the restricted subtype cannot infer its action.
    change f e • (y.val : M) = y.val
    rw [heq]
    exact he'.smul_eq_self_of_mem_smul_top y.property)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' a x := Subtype.ext (by
    -- Both corner actions use ambient values; specify the carrier to avoid the restricted action.
    change @SMul.smul B M _ (f a.val) x.val =
      @SMul.smul B M _ (he.cornerAlgHom he' f heq a).val x.val
    rw [val_cornerAlgHom_apply])
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The corner change-of-scalars comparison fixes ambient vectors. -/
@[simp]
theorem coe_gradedCornerRestrictScalarsLinearEquiv_apply (M : GradedModuleCat.{v} ℬ) (x) :
    (he.gradedCornerRestrictScalarsLinearEquiv he₀ he' f hf heq M x).val = x.val := by
  simp only [gradedCornerRestrictScalarsLinearEquiv]
  rfl

/-- The inverse corner change-of-scalars comparison fixes ambient vectors. -/
@[simp]
theorem coe_gradedCornerRestrictScalarsLinearEquiv_symm_apply (M : GradedModuleCat.{v} ℬ) (x) :
    ((he.gradedCornerRestrictScalarsLinearEquiv he₀ he' f hf heq M).symm x).val = x.val := by
  simp only [gradedCornerRestrictScalarsLinearEquiv]
  rfl

/-- Taking a degree-zero corner commutes with restriction along a graded algebra map that
carries its idempotent to the target idempotent. Both components keep ambient vectors. -/
def gradedCornerRestrictScalarsIso :
    restrictScalars f hf ⋙ he.gradedCornerFunctor he₀ ≅
      he'.gradedCornerFunctor (heq ▸ hf he₀) ⋙
        restrictScalars (he.cornerAlgHom he' f heq)
          (fun _ _ ha ↦ he.cornerAlgHom_mem_grading he' f hf heq ha) :=
  NatIso.ofComponents
    (fun M ↦ isoMk (he.gradedCornerRestrictScalarsLinearEquiv he₀ he' f hf heq M)
      fun p x ↦ (he.mem_gradedCornerObj_piece_iff he₀ _).trans <|
        (Iff.of_eq (congrArg (fun z : M ↦ z ∈ M.grading.piece p)
          (he.coe_gradedCornerRestrictScalarsLinearEquiv_apply he₀ he' f hf heq M x))).symm.trans
            (he'.mem_gradedCornerObj_piece_iff (heq ▸ hf he₀) M).symm) fun _ ↦ by
        ext x
        rfl

/-- The components of the corner change-of-scalars comparison are the linear equivalences
`gradedCornerRestrictScalarsLinearEquiv`. -/
@[simp]
theorem gradedCornerRestrictScalarsIso_hom_app_hom (M : GradedModuleCat.{v} ℬ) :
    ((he.gradedCornerRestrictScalarsIso he₀ he' f hf heq).hom.app M).hom =
      (he.gradedCornerRestrictScalarsLinearEquiv he₀ he' f hf heq M).toLinearMap :=
  (rfl)

/-- The inverse components of the corner change-of-scalars comparison are the inverse linear
equivalences. -/
@[simp]
theorem gradedCornerRestrictScalarsIso_inv_app_hom (M : GradedModuleCat.{v} ℬ) :
    ((he.gradedCornerRestrictScalarsIso he₀ he' f hf heq).inv.app M).hom =
      (he.gradedCornerRestrictScalarsLinearEquiv he₀ he' f hf heq M).symm.toLinearMap :=
  (rfl)

end ChangeScalars

end IsIdempotentElem
