/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Module.LinearMap.End
public import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.CategoryTheory.Endomorphism

/-!
# Endomorphisms in `ModuleCat`

An automorphism of a ring as a module over itself sends one to a unit. Consequently,
the scalar comparing the images of one under two isomorphisms is a unit as well.

A natural number or integer `e` kills a module `M` exactly when the endomorphism `e • 𝟙 M`
vanishes (`ModuleCat.nsmul_id_eq_zero_iff`, `ModuleCat.zsmul_id_eq_zero_iff`). Over a commutative
ring, `r • 𝟙 M` vanishes exactly when `r` lies in the annihilator of `M`
(`ModuleCat.smul_id_eq_zero_iff_mem_annihilator`).

Conjugating an endomorphism by an isomorphism of modules does not change its trace
(`ModuleCat.trace_hom_conj`). Likewise the linear maps which a functor to modules gives for two
conjugate endomorphisms have the same determinant (`CategoryTheory.Functor.det_map_conj`).

On a module isomorphic to `ULift ℤ`, every endomorphism is multiplication by a unique integer
(`CategoryTheory.Iso.existsUnique_eq_zsmul_id_of_uliftInt`).

`TauCeti.rightRegularEndRingEquiv` identifies a ring with the endomorphism ring of its lifted right
regular module (`TauCeti.rightRegularEndRingEquiv_apply_asHom` and
`TauCeti.rightRegularEndRingEquiv_symm_apply`). Dually, `TauCeti.leftRegularEndRingEquiv` identifies
the opposite ring with the endomorphism ring of the lifted left regular module, through right
multiplication.

An `R`-linear, additive, fully faithful functor `F : ModuleCat A ⥤ ModuleCat B`, for instance a
Morita equivalence, identifies the endomorphism algebras:
`Module.End A M ≃ₐ[R] Module.End B (F M)`
(`CategoryTheory.Functor.FullyFaithful.moduleEndAlgEquiv`, with `moduleEndAlgEquiv_apply` and
`moduleEndAlgEquiv_symm_apply`).

A functor `F` to modules sends a power of an endomorphism to the power of the induced linear map
(`CategoryTheory.Functor.hom_map_asHom_pow`). If `F` is faithful and preserves zero
morphisms, this linear map is nilpotent exactly when the endomorphism is
(`CategoryTheory.Functor.isNilpotent_hom_map_asHom_iff`).
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v

/-- Left multiplication identifies a ring with the endomorphism ring of its right regular module,
lifted to the caller's module universe. -/
def rightRegularEndRingEquiv {A : Type u} [Ring A] :
    A ≃+* End (ModuleCat.of Aᵐᵒᵖ (ULift.{v} A)) :=
  ((RingEquiv.moduleEndSelfOp A).trans
    (ULift.moduleEquiv (R := Aᵐᵒᵖ) (M := A)).symm.conjRingEquiv).trans
      (ModuleCat.endRingEquiv (ModuleCat.of Aᵐᵒᵖ (ULift.{v} A))).symm

/-- The endomorphism of the lifted right regular module associated to `a` is lifted
left multiplication by `a`. -/
@[simp]
theorem rightRegularEndRingEquiv_apply_asHom {A : Type u} [Ring A] (a : A) :
    (rightRegularEndRingEquiv.{u, v} a).asHom = ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap ∘ₗ LinearMap.mulLeft Aᵐᵒᵖ a ∘ₗ
        ULift.moduleEquiv.toLinearMap) :=
  (rfl)

/-- The inverse of `TauCeti.rightRegularEndRingEquiv` evaluates an endomorphism at `ULift.up 1`. -/
@[simp]
theorem rightRegularEndRingEquiv_symm_apply {A : Type u} [Ring A]
    (f : End (ModuleCat.of Aᵐᵒᵖ (ULift.{v} A))) :
    rightRegularEndRingEquiv.{u, v}.symm f = (f.asHom (ULift.up 1)).down :=
  (rfl)

/-- Right multiplication identifies the opposite of a ring with the endomorphism ring of its left
regular module, lifted to the caller's module universe. -/
def leftRegularEndRingEquiv {A : Type u} [Ring A] :
    Aᵐᵒᵖ ≃+* End (ModuleCat.of A (ULift.{v} A)) :=
  ((RingEquiv.moduleEndSelf A).trans
    (ULift.moduleEquiv (R := A) (M := A)).symm.conjRingEquiv).trans
      (ModuleCat.endRingEquiv (ModuleCat.of A (ULift.{v} A))).symm

/-- The endomorphism of the lifted left regular module associated to `a : Aᵐᵒᵖ` is lifted right
multiplication by `a.unop`. -/
@[simp]
theorem leftRegularEndRingEquiv_apply_asHom {A : Type u} [Ring A] (a : Aᵐᵒᵖ) :
    (leftRegularEndRingEquiv.{u, v} a).asHom = ModuleCat.ofHom
      (ULift.moduleEquiv.symm.toLinearMap ∘ₗ DistribSMul.toLinearMap A A a ∘ₗ
        ULift.moduleEquiv.toLinearMap) :=
  (rfl)

/-- The inverse of `TauCeti.leftRegularEndRingEquiv` evaluates an endomorphism at `ULift.up 1`. -/
@[simp]
theorem leftRegularEndRingEquiv_symm_apply {A : Type u} [Ring A]
    (f : End (ModuleCat.of A (ULift.{v} A))) :
    leftRegularEndRingEquiv.{u, v}.symm f = MulOpposite.op (f.asHom (ULift.up 1)).down :=
  (rfl)

end TauCeti

namespace ModuleCat

universe u

variable {R : Type u} [Ring R]

/-- An automorphism of the rank-one free module sends one to a unit. -/
theorem isUnit_apply_one_of_isIso (f : ModuleCat.of R R ⟶ ModuleCat.of R R) [IsIso f] :
    IsUnit (f 1) :=
  (asIso f).toLinearEquiv.isUnit_apply_one

/-- The scalar comparing the images of one under two module isomorphisms is a unit. -/
theorem isUnit_of_apply_one_eq_smul {M : ModuleCat R}
    (f g : ModuleCat.of R R ⟶ M) [IsIso f] [IsIso g] {a : R}
    (h : g 1 = a • f 1) : IsUnit a := by
  have hu := isUnit_apply_one_of_isIso (g ≫ inv f)
  simpa only [CategoryTheory.comp_apply, h, map_smul, IsIso.hom_inv_id_apply,
    smul_eq_mul, mul_one] using hu

/-- A natural number `e` kills a module `M`, in the sense that `e • 𝟙 M = 0`, exactly when
`e • x = 0` for every element `x` of `M`. -/
theorem nsmul_id_eq_zero_iff {M : ModuleCat R} {e : ℕ} : e • 𝟙 M = 0 ↔ ∀ x : M, e • x = 0 :=
  ⟨fun h x ↦ by simpa using congr($h x), fun h ↦ by ext x; simpa using h x⟩

/-- Conjugating an endomorphism by an isomorphism of modules does not change its trace. -/
theorem trace_hom_conj {R : Type u} [CommRing R] {M N : ModuleCat.{v} R} (e : M ≅ N)
    (f : N ⟶ N) : LinearMap.trace R M (e.hom ≫ f ≫ e.inv).hom = LinearMap.trace R N f.hom := by
  simp [← LinearMap.trace_conj' f.hom e.symm.toLinearEquiv, LinearEquiv.conj_apply,
    ModuleCat.hom_comp]

/-- An integer `e` kills a module `M`, in the sense that `e • 𝟙 M = 0`, exactly when `e • x = 0`
for every element `x` of `M`. -/
theorem zsmul_id_eq_zero_iff {M : ModuleCat R} {e : ℤ} : e • 𝟙 M = 0 ↔ ∀ x : M, e • x = 0 :=
  ⟨fun h x ↦ by simpa using congr($h x), fun h ↦ by ext x; simpa using h x⟩

/-- An element `r` of a commutative ring satisfies `r • 𝟙 M = 0` exactly when it lies in the
annihilator of the module `M`. -/
theorem smul_id_eq_zero_iff_mem_annihilator {R : Type u} [CommRing R] {M : ModuleCat.{v} R}
    {r : R} : r • 𝟙 M = 0 ↔ r ∈ Module.annihilator R M := by
  rw [← ModuleCat.lsmul_eq_smul_id, ← ModuleCat.hom_injective.eq_iff]
  simp only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, Module.mem_annihilator_iff_lsmul_eq_zero]

end ModuleCat

universe w

namespace CategoryTheory.Iso

/-- On a module isomorphic to `ULift ℤ`, every endomorphism is multiplication by an integer, and
the integer is unique. -/
theorem existsUnique_eq_zsmul_id_of_uliftInt {Q : ModuleCat.{w} ℤ}
    (i : Q ≅ ModuleCat.of ℤ (ULift.{w} ℤ)) (f : Q ⟶ Q) : ∃! c : ℤ, f = c • 𝟙 Q := by
  -- Transport `f` to `ULift ℤ`, where it is multiplication by its value at `1`.
  set g := i.inv ≫ f ≫ i.hom
  have hg : g = (g.hom ⟨1⟩).down • 𝟙 _ := by
    ext ⟨n⟩
    have : (⟨n⟩ : ULift.{w} ℤ) = n • (⟨1⟩ : ULift.{w} ℤ) := by ext; simp
    rw [this, map_zsmul]
    simp [mul_comm]
  have key : ∀ c : ℤ, f = c • 𝟙 Q ↔ g = c • 𝟙 _ := fun c ↦ by
    constructor
    · rintro rfl
      simp [g]
    · intro h
      have : f = i.hom ≫ g ≫ i.inv := by simp [g]
      rw [this, h]
      simp
  refine ⟨(g.hom ⟨1⟩).down, (key _).2 hg, fun c hc ↦ ?_⟩
  have h1 := congrArg (fun φ : _ ⟶ _ ↦ (φ.hom ⟨1⟩).down) ((key c).1 hc)
  simpa using h1.symm

end CategoryTheory.Iso

open scoped ModuleCat.Algebra

namespace CategoryTheory.Functor.FullyFaithful

variable (R : Type*) [CommSemiring R] {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {F : ModuleCat.{v} A ⥤ ModuleCat.{w} B} [F.Additive] [F.Linear R] (hF : F.FullyFaithful)

/-- An `R`-linear fully faithful functor `F` between module categories, for instance a Morita
equivalence, identifies the endomorphism algebra of a module `M` with that of `F M`. -/
def moduleEndAlgEquiv (M : ModuleCat.{v} A) :
    Module.End A M ≃ₐ[R] Module.End B (F.obj M) :=
  AlgEquiv.ofCommutes (e := (ModuleCat.endRingEquiv M).symm.trans
    ((hF.ringEquivEnd M).trans (ModuleCat.endRingEquiv (F.obj M)))) fun r ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ModuleCat.endRingEquiv_apply,
      Functor.FullyFaithful.ringEquivEnd_apply_asHom]
    -- The endomorphism `algebraMap R _ r` of `M` is `r • 𝟙 M`, and `F` is `R`-linear.
    change (F.map (r • 𝟙 M)).hom = _
    rw [F.map_smul, F.map_id, ModuleCat.hom_smul, ModuleCat.hom_id,
      Module.algebraMap_end_eq_smul_id]

@[simp]
theorem moduleEndAlgEquiv_apply (M : ModuleCat.{v} A) (f : Module.End A M) :
    hF.moduleEndAlgEquiv R M f = (F.map (ModuleCat.ofHom f)).hom := by
  simp only [moduleEndAlgEquiv, AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply,
    ModuleCat.endRingEquiv_apply, Functor.FullyFaithful.ringEquivEnd_apply_asHom]
  -- `((ModuleCat.endRingEquiv M).symm f).asHom` is `ModuleCat.ofHom f` by definition of
  -- `ModuleCat.endRingEquiv`, which has no simp lemma in this form.
  rfl

@[simp]
theorem moduleEndAlgEquiv_symm_apply (M : ModuleCat.{v} A) (g : Module.End B (F.obj M)) :
    (hF.moduleEndAlgEquiv R M).symm g = (hF.preimage (ModuleCat.ofHom g)).hom := by
  rw [AlgEquiv.symm_apply_eq, moduleEndAlgEquiv_apply]
  exact congrArg ModuleCat.Hom.hom (hF.map_preimage (ModuleCat.ofHom g)).symm

end CategoryTheory.Functor.FullyFaithful

namespace CategoryTheory.Functor

variable {R : Type*} [Ring R] {C : Type*} [Category* C] (F : C ⥤ ModuleCat R) {X : C}

/-- `N ↦ (F.map N.asHom).hom` is a composite of two multiplicative maps. -/
private theorem hom_map_asHom_eq_endRingEquiv (N : End X) :
    (F.map N.asHom).hom = ModuleCat.endRingEquiv (F.obj X) (F.mapEnd X N) := by
  rw [ModuleCat.endRingEquiv_apply, F.mapEnd_apply_asHom]

/-- A functor to modules sends a power of an endomorphism to the power of the induced linear map. -/
@[simp]
theorem hom_map_asHom_pow (N : End X) (r : ℕ) :
    (F.map (N ^ r).asHom).hom = (F.map N.asHom).hom ^ r := by
  simp only [hom_map_asHom_eq_endRingEquiv, map_pow]

/-- For a faithful functor to modules that preserves zero morphisms, the linear map induced by an
endomorphism is nilpotent exactly when the endomorphism is. -/
@[simp]
theorem isNilpotent_hom_map_asHom_iff [Preadditive C] [F.PreservesZeroMorphisms] [F.Faithful]
    {N : End X} : IsNilpotent (F.map N.asHom).hom ↔ IsNilpotent N := by
  let φ : End X →*₀ Module.End R (F.obj X) :=
    { (ModuleCat.endRingEquiv (F.obj X)).toMonoidHom.comp (F.mapEnd X) with
      map_zero' := by simp }
  have hφ : Function.Injective φ :=
    (ModuleCat.endRingEquiv (F.obj X)).injective.comp
      ((F.mapEnd_injective_iff X).2 F.map_injective)
  rw [hom_map_asHom_eq_endRingEquiv]
  exact IsNilpotent.map_iff hφ

/-- Conjugate endomorphisms have the same determinant after applying a functor to modules. -/
theorem det_map_conj {R : Type*} [CommRing R] (F : C ⥤ ModuleCat R) {X Y : C} (e : X ≅ Y)
    (a : Y ⟶ Y) :
    LinearMap.det (F.map (e.hom ≫ a ≫ e.inv)).hom = LinearMap.det (F.map a).hom := by
  rw [← LinearMap.det_conj (F.map a).hom (F.mapIso e.symm).toLinearEquiv]
  congr 1
  ext x
  simp

end CategoryTheory.Functor
