/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.TangentSpace

/-!
# Infinitesimally linear functors and the module structure on tangent spaces

For an `R`-algebra `A` and `A`-modules `M`, `N`, the trivial square-zero extensions (Mathlib's
`TrivSqZeroExt`) form a pullback square of `R`-algebras

```text
A ⊕ (M × N) ⟶ A ⊕ N
     ↓            ↓
  A ⊕ M    ⟶     A.
```

A presheaf `F` on the algebraic affine site is *infinitesimally linear*
(`TauCeti.FunctorOfPoints.IsInfinitesimallyLinear F`) if it sends these squares to pullbacks
whenever `M` and `N` are finite free `A`-modules. For such `F` and a point `x : F(A)`, the tangent
space `tangentSpace F x` carries an intrinsic `A`-module structure: writing
`A[ε₁, ε₂] = A ⊕ A²`, two tangent vectors `v`, `w` determine a unique point of `F(A[ε₁, ε₂])`
restricting to `v` and `w`, and `v + w` is its image along `A[ε₁, ε₂] → A[ε]`, `εᵢ ↦ ε`; the
scalar `a` acts along `A[ε] → A[ε]`, `ε ↦ aε`. Associativity of the addition uses the square
with `M = A²` and `N = A`.

## Main declarations

* `TauCeti.FunctorOfPoints.IsInfinitesimallyLinear`: the infinitesimal linearity condition.
* `TauCeti.FunctorOfPoints.tangentSpace.instModule`: the intrinsic `A`-module structure on
  `tangentSpace F x` for infinitesimally linear `F`.
* `TauCeti.FunctorOfPoints.tangentMapLinear`: the differential of a natural transformation of
  infinitesimally linear presheaves is `A`-linear.
* `TauCeti.FunctorOfPoints.isInfinitesimallyLinear_yoneda`: affine functors `h_B` are
  infinitesimally linear.
* `TauCeti.FunctorOfPoints.tangentSpaceCorepresentableLinearEquiv'`: on `h_B`, the intrinsic
  module structure agrees with the one transported from derivations: the equivalence
  `tangentSpaceCorepresentableEquiv` is `A`-linear for the intrinsic structure. Equivalently,
  `tangentSpaceCorepresentableAddCommGroup_eq` and `tangentSpaceCorepresentableModule_smul_eq`
  identify the transported addition and scalar action with the intrinsic ones.

The condition is stated for arbitrary presheaves; it is intended for Zariski sheaves, and that
every locally representable functor is infinitesimally linear is not proved here.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques*, Tome I, Chapitre II, §4.
-/

@[expose] public section

open CategoryTheory Limits Opposite TrivSqZeroExt

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R]

section SqZeroExt

variable (A : CommAlgCat.{u} R) (M N P : Type u)
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup P] [Module A P] [Module Aᵐᵒᵖ P] [IsCentralScalar A P] [Module R P]
  [IsScalarTower R A P] [IsScalarTower R Aᵐᵒᵖ P]

/-- The trivial square-zero extension `A ⊕ M` as an object of `CommAlgCat R`. -/
abbrev sqZeroExt : CommAlgCat.{u} R :=
  CommAlgCat.of R (TrivSqZeroExt A M)

/-- The projection `A ⊕ M → A`, as a morphism of `CommAlgCat R`. -/
abbrev sqZeroExtFst : sqZeroExt A M ⟶ A :=
  CommAlgCat.ofHom (fstHom R A M)

/-- The inclusion `A → A ⊕ M`, as a morphism of `CommAlgCat R`. -/
abbrev sqZeroExtInl : A ⟶ sqZeroExt A M :=
  CommAlgCat.ofHom (inlAlgHom R A M)

variable {A M N P}

/-- The morphism `A ⊕ M → A ⊕ N` induced by an `A`-linear map `M → N`. -/
abbrev sqZeroExtMap (f : M →ₗ[A] N) : sqZeroExt A M ⟶ sqZeroExt A N :=
  CommAlgCat.ofHom ((TrivSqZeroExt.map f).restrictScalars R)

/-- The identity of `M` induces the identity of `A ⊕ M`. -/
@[simp]
lemma sqZeroExtMap_id : sqZeroExtMap (LinearMap.id : M →ₗ[A] M) = 𝟙 _ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- `sqZeroExtMap` is compatible with composition of linear maps. -/
@[simp]
lemma sqZeroExtMap_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) :
    sqZeroExtMap f ≫ sqZeroExtMap g = sqZeroExtMap (g ∘ₗ f) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- The morphism induced by a linear map lies over `A`. -/
@[simp]
lemma sqZeroExtMap_fst (f : M →ₗ[A] N) :
    sqZeroExtMap f ≫ sqZeroExtFst A N = sqZeroExtFst A M := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp

/-- The morphism induced by a linear map fixes the copy of `A`. -/
@[simp]
lemma sqZeroExtInl_map (f : M →ₗ[A] N) :
    sqZeroExtInl A M ≫ sqZeroExtMap f = sqZeroExtInl A N := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- The inclusion `A → A ⊕ M` is a section of the projection. -/
@[simp]
lemma sqZeroExtInl_fst : sqZeroExtInl A M ≫ sqZeroExtFst A M = 𝟙 A := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp

/-- The zero map `M → N` induces `A ⊕ M → A → A ⊕ N`. -/
lemma sqZeroExtMap_zero :
    sqZeroExtMap (0 : M →ₗ[A] N) = sqZeroExtFst A M ≫ sqZeroExtInl A N := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

end SqZeroExt

/-- A presheaf `F` on the algebraic affine site is *infinitesimally linear* if, for every
`R`-algebra `A` and all finite free `A`-modules `M`, `N`, it sends the square
`A ⊕ (M × N) = (A ⊕ M) ×_A (A ⊕ N)` of trivial square-zero extensions to a pullback square. -/
class IsInfinitesimallyLinear (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : Prop where
  isPullback (A : CommAlgCat.{u} R) (M N : Type u)
    [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [Module.Free A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
    [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N] [Module.Free A N] [Module.Finite A N] :
    IsPullback (F.map (sqZeroExtMap (LinearMap.fst A M N)).op.op)
      (F.map (sqZeroExtMap (LinearMap.snd A M N)).op.op)
      (F.map (sqZeroExtFst A M).op.op) (F.map (sqZeroExtFst A N).op.op)

section map

variable (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)

/-- Restricting along `f` and then `g` is restricting along `f ≫ g`. -/
lemma map_op_op_comp_apply {X Y Z : CommAlgCat.{u} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : F.obj (op (op X))) : F.map g.op.op (F.map f.op.op u) = F.map (f ≫ g).op.op u := by
  rw [op_comp, op_comp, Functor.map_comp_apply]

/-- Restricting along the morphisms induced by `f` and then `g` is restricting along the
morphism induced by `g ∘ₗ f`. -/
lemma map_sqZeroExtMap_apply {A : CommAlgCat.{u} R} {M N P : Type u}
    [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
    [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N]
    [AddCommGroup P] [Module A P] [Module Aᵐᵒᵖ P] [IsCentralScalar A P] [Module R P]
    [IsScalarTower R A P] [IsScalarTower R Aᵐᵒᵖ P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (u : F.obj (op (op (sqZeroExt A M)))) :
    F.map (sqZeroExtMap g).op.op (F.map (sqZeroExtMap f).op.op u) =
      F.map (sqZeroExtMap (g ∘ₗ f)).op.op u := by
  rw [map_op_op_comp_apply, sqZeroExtMap_comp]

end map

namespace tangentSpace

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}

/-- The image of a tangent vector along `A[ε] → A[ε]` induced by an `A`-linear map `A → A`. -/
def mapLinear (f : A →ₗ[A] A) (v : tangentSpace F x) : tangentSpace F x :=
  ⟨F.map (sqZeroExtMap f).op.op v.val, by
    rw [map_op_op_comp_apply, sqZeroExtMap_fst]
    exact v.map_val⟩

/-- The underlying point of `mapLinear f v`. -/
@[simp]
lemma mapLinear_val (f : A →ₗ[A] A) (v : tangentSpace F x) :
    (mapLinear f v).val = F.map (sqZeroExtMap f).op.op v.val :=
  rfl

/-- The zero tangent vector: the image of `x` along `A → A[ε]`. -/
instance : Zero (tangentSpace F x) where
  zero := ⟨F.map (sqZeroExtInl A A).op.op x, by
    rw [map_op_op_comp_apply, sqZeroExtInl_fst, op_id, op_id, F.map_id]
    rfl⟩

/-- The underlying point of the zero tangent vector. -/
lemma zero_val : (0 : tangentSpace F x).val = F.map (sqZeroExtInl A A).op.op x :=
  rfl

/-- The scalar action: `a` acts along `A[ε] → A[ε]`, `ε ↦ aε`. -/
instance : SMul A (tangentSpace F x) where
  smul a v := mapLinear (a • LinearMap.id) v

/-- The underlying point of `a • v`. -/
lemma smul_val (a : A) (v : tangentSpace F x) :
    (a • v).val = F.map (sqZeroExtMap (a • LinearMap.id : A →ₗ[A] A)).op.op v.val :=
  rfl

/-- Restricting a tangent vector along the map induced by `0` gives the zero tangent vector. -/
lemma mapLinear_zero_val (v : tangentSpace F x) :
    F.map (sqZeroExtMap (0 : A →ₗ[A] A)).op.op v.val = (0 : tangentSpace F x).val := by
  rw [sqZeroExtMap_zero, ← map_op_op_comp_apply, v.map_val, zero_val]

/-- Restricting a tangent vector along the map induced by the identity does nothing. -/
lemma mapLinear_id_val (v : tangentSpace F x) :
    F.map (sqZeroExtMap (LinearMap.id : A →ₗ[A] A)).op.op v.val = v.val := by
  rw [sqZeroExtMap_id, op_id, op_id, F.map_id]
  rfl

protected lemma smul_zero' (a : A) : a • (0 : tangentSpace F x) = 0 := by
  ext
  rw [smul_val, zero_val, map_op_op_comp_apply, sqZeroExtInl_map]

protected lemma zero_smul' (v : tangentSpace F x) : (0 : A) • v = 0 := by
  ext
  rw [smul_val, zero_smul, mapLinear_zero_val]

protected lemma one_smul' (v : tangentSpace F x) : (1 : A) • v = v := by
  ext
  rw [smul_val, one_smul, mapLinear_id_val]

protected lemma mul_smul' (a b : A) (v : tangentSpace F x) : (a * b) • v = a • b • v := by
  ext
  rw [smul_val, smul_val, smul_val, map_sqZeroExtMap_apply,
    show (a • LinearMap.id) ∘ₗ (b • LinearMap.id) = (a * b) • (LinearMap.id : A →ₗ[A] A) by
      ext; simp]

variable [IsInfinitesimallyLinear F]

section pair

variable {M N : Type u}
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [Module.Free A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N] [Module.Free A N] [Module.Finite A N]

variable (F) in
/-- Points of `F(A ⊕ (M × N))` agreeing on both projections are equal. -/
lemma ext_of_fst_snd {u u' : F.obj (op (op (sqZeroExt A (M × N))))}
    (h₁ : F.map (sqZeroExtMap (LinearMap.fst A M N)).op.op u =
      F.map (sqZeroExtMap (LinearMap.fst A M N)).op.op u')
    (h₂ : F.map (sqZeroExtMap (LinearMap.snd A M N)).op.op u =
      F.map (sqZeroExtMap (LinearMap.snd A M N)).op.op u') : u = u' :=
  Types.ext_of_isPullback (IsInfinitesimallyLinear.isPullback A M N) h₁ h₂

variable (F) in
/-- Points of `F(A ⊕ M)` and `F(A ⊕ N)` over the same point of `F(A)` come from a point of
`F(A ⊕ (M × N))`. -/
lemma exists_fst_snd (u₁ : F.obj (op (op (sqZeroExt A M))))
    (u₂ : F.obj (op (op (sqZeroExt A N))))
    (h : F.map (sqZeroExtFst A M).op.op u₁ = F.map (sqZeroExtFst A N).op.op u₂) :
    ∃ u : F.obj (op (op (sqZeroExt A (M × N)))),
      F.map (sqZeroExtMap (LinearMap.fst A M N)).op.op u = u₁ ∧
        F.map (sqZeroExtMap (LinearMap.snd A M N)).op.op u = u₂ :=
  Types.exists_of_isPullback (IsInfinitesimallyLinear.isPullback A M N) u₁ u₂ h

end pair

/-- The point of `F(A[ε₁, ε₂])` restricting to the tangent vectors `v` and `w`. -/
noncomputable def pair (v w : tangentSpace F x) : F.obj (op (op (sqZeroExt A (A × A)))) :=
  (exists_fst_snd F v.val w.val (v.map_val.trans w.map_val.symm)).choose

/-- The first restriction of `pair v w` is `v`. -/
lemma pair_fst (v w : tangentSpace F x) :
    F.map (sqZeroExtMap (LinearMap.fst A A A)).op.op (pair v w) = v.val :=
  (exists_fst_snd F v.val w.val (v.map_val.trans w.map_val.symm)).choose_spec.1

/-- The second restriction of `pair v w` is `w`. -/
lemma pair_snd (v w : tangentSpace F x) :
    F.map (sqZeroExtMap (LinearMap.snd A A A)).op.op (pair v w) = w.val :=
  (exists_fst_snd F v.val w.val (v.map_val.trans w.map_val.symm)).choose_spec.2

/-- `pair v w` is the unique point of `F(A[ε₁, ε₂])` restricting to `v` and `w`. -/
lemma pair_unique {v w : tangentSpace F x} {u : F.obj (op (op (sqZeroExt A (A × A))))}
    (h₁ : F.map (sqZeroExtMap (LinearMap.fst A A A)).op.op u = v.val)
    (h₂ : F.map (sqZeroExtMap (LinearMap.snd A A A)).op.op u = w.val) : pair v w = u :=
  ext_of_fst_snd F ((pair_fst v w).trans h₁.symm) ((pair_snd v w).trans h₂.symm)

/-- The fold map `A ⊕ A² → A ⊕ A`, `(m, n) ↦ m + n`. -/
abbrev fold : A × A →ₗ[A] A :=
  LinearMap.fst A A A + LinearMap.snd A A A

/-- The addition of tangent vectors: the image of `pair v w` along `A[ε₁, ε₂] → A[ε]`,
`εᵢ ↦ ε`. -/
noncomputable instance : Add (tangentSpace F x) where
  add v w := ⟨F.map (sqZeroExtMap fold).op.op (pair v w), by
    rw [map_op_op_comp_apply, sqZeroExtMap_fst, ← sqZeroExtMap_fst (LinearMap.fst A A A),
      ← map_op_op_comp_apply, pair_fst]
    exact v.map_val⟩

/-- The underlying point of `v + w`. -/
lemma add_val (v w : tangentSpace F x) :
    (v + w).val = F.map (sqZeroExtMap fold).op.op (pair v w) :=
  rfl

/-- The sum of two tangent vectors computed from any point of `F(A[ε₁, ε₂])` restricting to
them. -/
lemma add_val_of_fst_snd {v w : tangentSpace F x} (u : F.obj (op (op (sqZeroExt A (A × A)))))
    (h₁ : F.map (sqZeroExtMap (LinearMap.fst A A A)).op.op u = v.val)
    (h₂ : F.map (sqZeroExtMap (LinearMap.snd A A A)).op.op u = w.val) :
    (v + w).val = F.map (sqZeroExtMap fold).op.op u := by
  rw [add_val, pair_unique h₁ h₂]

protected lemma add_comm' (v w : tangentSpace F x) : v + w = w + v := by
  ext
  let swap : A × A →ₗ[A] A × A := LinearMap.prod (LinearMap.snd A A A) (LinearMap.fst A A A)
  rw [add_val v w, add_val_of_fst_snd (F.map (sqZeroExtMap swap).op.op (pair v w))
    (by rw [map_sqZeroExtMap_apply, LinearMap.fst_prod, pair_snd])
    (by rw [map_sqZeroExtMap_apply, LinearMap.snd_prod, pair_fst]),
    map_sqZeroExtMap_apply, show fold ∘ₗ swap = fold by ext <;> simp [swap, add_comm]]

protected lemma zero_add' (v : tangentSpace F x) : 0 + v = v := by
  ext
  rw [add_val_of_fst_snd (F.map (sqZeroExtMap (LinearMap.inr A A A)).op.op v.val)
    (by rw [map_sqZeroExtMap_apply, LinearMap.fst_comp_inr, mapLinear_zero_val])
    (by rw [map_sqZeroExtMap_apply, LinearMap.snd_comp_inr, mapLinear_id_val]),
    map_sqZeroExtMap_apply, show fold ∘ₗ LinearMap.inr A A A = LinearMap.id by ext; simp,
    mapLinear_id_val]

protected lemma add_assoc' (u v w : tangentSpace F x) : u + v + w = u + (v + w) := by
  ext
  obtain ⟨U, hU₁, hU₂⟩ := exists_fst_snd F (M := A × A) (N := A) (pair u v) w.val (by
    rw [← sqZeroExtMap_fst (LinearMap.fst A A A), ← map_op_op_comp_apply, pair_fst, u.map_val,
      w.map_val])
  have h₁ : F.map (sqZeroExtMap (LinearMap.fst A A A ∘ₗ LinearMap.fst A (A × A) A)).op.op U =
      u.val := by
    rw [← map_sqZeroExtMap_apply, hU₁, pair_fst]
  have h₂ : F.map (sqZeroExtMap (LinearMap.snd A A A ∘ₗ LinearMap.fst A (A × A) A)).op.op U =
      v.val := by
    rw [← map_sqZeroExtMap_apply, hU₁, pair_snd]
  have hvw : (v + w).val = F.map (sqZeroExtMap (fold ∘ₗ LinearMap.prod
      (LinearMap.snd A A A ∘ₗ LinearMap.fst A (A × A) A) (LinearMap.snd A (A × A) A))).op.op U := by
    rw [← map_sqZeroExtMap_apply]
    exact add_val_of_fst_snd _ (by rw [map_sqZeroExtMap_apply, LinearMap.fst_prod, h₂])
      (by rw [map_sqZeroExtMap_apply, LinearMap.snd_prod, hU₂])
  rw [add_val_of_fst_snd (F.map (sqZeroExtMap (LinearMap.prodMap fold LinearMap.id)).op.op U)
      (by rw [map_sqZeroExtMap_apply, show LinearMap.fst A A A ∘ₗ fold.prodMap LinearMap.id =
          fold ∘ₗ LinearMap.fst A (A × A) A by ext <;> simp, ← map_sqZeroExtMap_apply, hU₁,
        add_val])
      (by rw [map_sqZeroExtMap_apply, show LinearMap.snd A A A ∘ₗ fold.prodMap LinearMap.id =
          LinearMap.snd A (A × A) A by ext <;> simp, hU₂]),
    add_val_of_fst_snd (F.map (sqZeroExtMap (LinearMap.prod
        (LinearMap.fst A A A ∘ₗ LinearMap.fst A (A × A) A)
        (fold ∘ₗ LinearMap.prod (LinearMap.snd A A A ∘ₗ LinearMap.fst A (A × A) A)
          (LinearMap.snd A (A × A) A)))).op.op U)
      (by rw [map_sqZeroExtMap_apply, LinearMap.fst_prod, h₁])
      (by rw [map_sqZeroExtMap_apply, LinearMap.snd_prod, hvw]),
    map_sqZeroExtMap_apply, map_sqZeroExtMap_apply]
  congr 3
  ext <;> simp

protected lemma smul_add' (a : A) (v w : tangentSpace F x) : a • (v + w) = a • v + a • w := by
  ext
  rw [add_val_of_fst_snd (F.map (sqZeroExtMap (a • LinearMap.id : A × A →ₗ[A] A × A)).op.op
      (pair v w))
      (by rw [map_sqZeroExtMap_apply, smul_val, ← pair_fst v w, map_sqZeroExtMap_apply]; rfl)
      (by rw [map_sqZeroExtMap_apply, smul_val, ← pair_snd v w, map_sqZeroExtMap_apply]; rfl),
    smul_val, add_val, map_sqZeroExtMap_apply, map_sqZeroExtMap_apply,
    show fold ∘ₗ (a • LinearMap.id) = (a • LinearMap.id) ∘ₗ fold by ext <;> simp]

protected lemma add_smul' (a b : A) (v : tangentSpace F x) : (a + b) • v = a • v + b • v := by
  ext
  rw [add_val_of_fst_snd (F.map (sqZeroExtMap (LinearMap.prod (a • LinearMap.id)
      (b • LinearMap.id) : A →ₗ[A] A × A)).op.op v.val)
      (by rw [map_sqZeroExtMap_apply, LinearMap.fst_prod]; rfl)
      (by rw [map_sqZeroExtMap_apply, LinearMap.snd_prod]; rfl),
    smul_val, map_sqZeroExtMap_apply,
    show fold ∘ₗ LinearMap.prod (a • LinearMap.id) (b • LinearMap.id) = (a + b) • LinearMap.id by
      ext; simp]

/-- The tangent space of an infinitesimally linear presheaf is an additive commutative monoid. -/
noncomputable instance : AddCommMonoid (tangentSpace F x) where
  add_assoc := tangentSpace.add_assoc'
  zero_add := tangentSpace.zero_add'
  add_zero v := (tangentSpace.add_comm' v 0).trans (tangentSpace.zero_add' v)
  add_comm := tangentSpace.add_comm'
  nsmul := nsmulRec

/-- The intrinsic `A`-module structure on the tangent space of an infinitesimally linear
presheaf. -/
noncomputable instance instModule : Module A (tangentSpace F x) where
  one_smul := tangentSpace.one_smul'
  mul_smul := tangentSpace.mul_smul'
  smul_zero := tangentSpace.smul_zero'
  smul_add := tangentSpace.smul_add'
  add_smul := tangentSpace.add_smul'
  zero_smul := tangentSpace.zero_smul'

/-- The tangent space of an infinitesimally linear presheaf is an additive commutative group,
with negation `v ↦ (-1) • v`. -/
noncomputable instance : AddCommGroup (tangentSpace F x) :=
  Module.addCommMonoidToAddCommGroup A

end tangentSpace

section tangentMap

variable {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} [IsInfinitesimallyLinear F]
  [IsInfinitesimallyLinear G] {A : CommAlgCat.{u} R}

/-- The differential of a natural transformation is additive. -/
lemma tangentMap_add (α : F ⟶ G) (x : F.obj (op (op A))) (v w : tangentSpace F x) :
    tangentMap α x (v + w) = tangentMap α x v + tangentMap α x w := by
  ext
  rw [tangentMap_val, tangentSpace.add_val, NatTrans.naturality_apply,
    tangentSpace.add_val_of_fst_snd (α.app _ (tangentSpace.pair v w))
      (by rw [← NatTrans.naturality_apply, tangentSpace.pair_fst]; rfl)
      (by rw [← NatTrans.naturality_apply, tangentSpace.pair_snd]; rfl)]

omit [IsInfinitesimallyLinear F] [IsInfinitesimallyLinear G] in
/-- The differential of a natural transformation commutes with the scalar action. -/
lemma tangentMap_smul (α : F ⟶ G) (x : F.obj (op (op A))) (a : A) (v : tangentSpace F x) :
    tangentMap α x (a • v) = a • tangentMap α x v := by
  ext
  exact NatTrans.naturality_apply α _ v.val

/-- The differential of a natural transformation of infinitesimally linear presheaves is
`A`-linear. -/
noncomputable def tangentMapLinear (α : F ⟶ G) (x : F.obj (op (op A))) :
    tangentSpace F x →ₗ[A] tangentSpace G (α.app _ x) where
  toFun := tangentMap α x
  map_add' := tangentMap_add α x
  map_smul' := tangentMap_smul α x

/-- `tangentMapLinear α x` is `tangentMap α x`. -/
@[simp]
lemma tangentMapLinear_apply (α : F ⟶ G) (x : F.obj (op (op A))) (v : tangentSpace F x) :
    tangentMapLinear α x v = tangentMap α x v :=
  rfl

end tangentMap

section Corepresentable

variable (B : CommAlgCat.{u} R)

/-- The affine functor `h_B` is infinitesimally linear: an algebra map into `A ⊕ (M × N)` is a
pair of algebra maps into `A ⊕ M` and `A ⊕ N` with the same projection to `A`. -/
instance isInfinitesimallyLinear_yoneda : IsInfinitesimallyLinear (yoneda.obj (op B)) where
  isPullback A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    rw [Types.isPullback_iff]
    refine ⟨?_, fun ψ ψ' ⟨h₁, h₂⟩ ↦ ?_, fun ψ₁ ψ₂ h ↦ ?_⟩
    · simp only [← Functor.map_comp, ← op_comp, sqZeroExtMap_fst]
    · refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun b ↦ ?_))
      have e₁ := congrArg (fun φ : op (sqZeroExt A M) ⟶ op B ↦ φ.unop.hom b) h₁
      have e₂ := congrArg (fun φ : op (sqZeroExt A N) ⟶ op B ↦ φ.unop.hom b) h₂
      simp only [yoneda_obj_map, Quiver.Hom.unop_op] at e₁ e₂
      refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_)
      · simpa using congrArg fst e₁
      · simpa using congrArg snd e₁
      · simpa using congrArg snd e₂
    · have hfst (b : B) : fst (ψ₂.unop.hom b) = fst (ψ₁.unop.hom b) := by
        simpa using congrArg (fun φ : op A ⟶ op B ↦ φ.unop.hom b) h.symm
      let φ : B →ₐ[R] TrivSqZeroExt A (M × N) :=
        { toFun b := inl (fst (ψ₁.unop.hom b)) + inr (snd (ψ₁.unop.hom b), snd (ψ₂.unop.hom b))
          map_one' := by ext <;> simp
          map_mul' b c := by ext <;> simp [hfst]
          map_zero' := by ext <;> simp
          map_add' b c := by ext <;> simp
          commutes' r := by ext <;> simp [algebraMap_eq_inl'] }
      refine ⟨(CommAlgCat.ofHom φ).op, ?_, ?_⟩ <;>
        refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun b ↦ ?_))
      · ext <;> simp [φ]
      · ext <;> simp [φ, hfst]

variable {B} {A : CommAlgCat.{u} R}

/-- The derivation of a sum of tangent vectors of `h_B` is the sum of their derivations. -/
lemma tangentSpaceCorepresentableEquiv_add (x : (yoneda.obj (op B)).obj (op (op A)))
    (v w : tangentSpace (yoneda.obj (op B)) x) :
    tangentSpaceCorepresentableEquiv x (v + w) =
      tangentSpaceCorepresentableEquiv x v + tangentSpaceCorepresentableEquiv x w := by
  let := corepresentablePointAlgebra x
  refine Derivation.ext fun b ↦ ?_
  have e₁ := congrArg (fun φ : op (sqZeroExt A A) ⟶ op B ↦ snd (φ.unop.hom b))
    (tangentSpace.pair_fst v w)
  have e₂ := congrArg (fun φ : op (sqZeroExt A A) ⟶ op B ↦ snd (φ.unop.hom b))
    (tangentSpace.pair_snd v w)
  simp only [yoneda_obj_map, Quiver.Hom.unop_op] at e₁ e₂
  simp [tangentSpace.add_val, ← e₁, ← e₂]

/-- The derivation of `a • v` is `a` times the derivation of `v`. -/
lemma tangentSpaceCorepresentableEquiv_smul (x : (yoneda.obj (op B)).obj (op (op A))) (a : A)
    (v : tangentSpace (yoneda.obj (op B)) x) :
    tangentSpaceCorepresentableEquiv x (a • v) = a • tangentSpaceCorepresentableEquiv x v := by
  let := corepresentablePointAlgebra x
  refine Derivation.ext fun b ↦ ?_
  simp [tangentSpace.smul_val]

/-- **The two module structures agree on representables.** For the intrinsic `A`-module
structure on the tangent space of the infinitesimally linear functor `h_B`, the equivalence
`tangentSpaceCorepresentableEquiv` with `Derivation R B A` is `A`-linear. -/
noncomputable def tangentSpaceCorepresentableLinearEquiv'
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    tangentSpace (yoneda.obj (op B)) x ≃ₗ[A] Derivation R B A :=
  letI := corepresentablePointAlgebra x
  { tangentSpaceCorepresentableEquiv x with
    map_add' := tangentSpaceCorepresentableEquiv_add x
    map_smul' := tangentSpaceCorepresentableEquiv_smul x }

/-- The additive structure transported from derivations is the intrinsic one. -/
lemma tangentSpaceCorepresentableAddCommGroup_eq (x : (yoneda.obj (op B)).obj (op (op A))) :
    tangentSpaceCorepresentableAddCommGroup x =
      (inferInstance : AddCommGroup (tangentSpace (yoneda.obj (op B)) x)) := by
  refine AddCommGroup.ext (funext₂ fun v w ↦ ?_)
  apply (tangentSpaceCorepresentableEquiv x).injective
  rw [tangentSpaceCorepresentableEquiv_add]
  exact Equiv.apply_symm_apply _ _

/-- The scalar action transported from derivations is the intrinsic one. -/
lemma tangentSpaceCorepresentableModule_smul_eq (x : (yoneda.obj (op B)).obj (op (op A)))
    (a : A) (v : tangentSpace (yoneda.obj (op B)) x) :
    (tangentSpaceCorepresentableModule x).toSMul.smul a v = a • v :=
  (tangentSpaceCorepresentableEquiv x).injective <| by
    rw [tangentSpaceCorepresentableEquiv_smul]
    exact Equiv.apply_symm_apply _ _

end Corepresentable

end TauCeti.FunctorOfPoints
