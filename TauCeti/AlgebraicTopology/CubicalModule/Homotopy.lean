/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.AlgebraicTopology.CubicalModule.Normalized
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cubical homotopies

Let `φ` and `ψ` be morphisms from a cubical module `A` to a cubical module `B`. A cubical homotopy
from `φ` to `ψ` sends every `n`-cube `x` of `A` to an `(n + 1)`-cube of `B` whose faces in the first
coordinate are `φ x` at `0` and `ψ x` at `1`, and whose faces in the other coordinates are the
images of the faces of `x`. For singular cubes this is a homotopy in the usual sense, whose
parameter is the first coordinate. No compatibility with the degeneracies is required.

A cubical homotopy induces a chain homotopy between the maps of normalized complexes. It sends a
normalized cube `x` to `h x - σ₀ (ψ x)`, where `h x` is its image under the cubical homotopy: the
face of `h x` at `1` in the first coordinate is `ψ x`, and the correction makes it vanish.

## Main declarations

* `CubicalModule.CubicalHomotopy`: cubical homotopies.
* `CubicalModule.CubicalHomotopy.normalizedComplexHomotopy`: the chain homotopy between the maps of
  normalized complexes.
* `CubicalModule.CubicalHomotopy.normalizedComplexHomotopyEquiv`: the homotopy equivalence of
  normalized complexes given by a retraction which is a cubical homotopy inverse.
-/

public section

noncomputable section

universe v u

open CategoryTheory

namespace TauCeti

namespace CubicalModule

variable {R : Type u} [Ring R] {A B : CubicalModule.{v} R}

/-- A **cubical homotopy** between morphisms `φ` and `ψ` of cubical modules: linear maps from the
`n`-cubes of `A` to the `(n + 1)`-cubes of `B`, whose faces in the first coordinate are `φ` at `0`
and `ψ` at `1`, and which commute with the faces in the other coordinates. -/
@[ext]
structure CubicalHomotopy (φ ψ : A ⟶ B) where
  /-- The map from `n`-cubes to `(n + 1)`-cubes. -/
  h (n : ℕ) : A.X n →ₗ[R] B.X (n + 1)
  /-- The face at `0` in the first coordinate is `φ`. -/
  face_zero_false_comp_h (n : ℕ) : B.face 0 false ∘ₗ h n = φ.f n
  /-- The face at `1` in the first coordinate is `ψ`. -/
  face_zero_true_comp_h (n : ℕ) : B.face 0 true ∘ₗ h n = ψ.f n
  /-- The faces in the other coordinates are the images of the faces. -/
  face_succ_comp_h {n : ℕ} (i : Fin (n + 1)) (ε : Bool) :
    B.face i.succ ε ∘ₗ h (n + 1) = h n ∘ₗ A.face i ε

namespace CubicalHomotopy

variable {φ ψ : A ⟶ B} (H : CubicalHomotopy φ ψ)

/-- The face at `0` in the first coordinate of the homotopy is `φ`. -/
@[simp]
theorem face_zero_false_h (n : ℕ) (x : A.X n) : B.face 0 false (H.h n x) = φ.f n x :=
  congr($(H.face_zero_false_comp_h n) x)

/-- The face at `1` in the first coordinate of the homotopy is `ψ`. -/
@[simp]
theorem face_zero_true_h (n : ℕ) (x : A.X n) : B.face 0 true (H.h n x) = ψ.f n x :=
  congr($(H.face_zero_true_comp_h n) x)

/-- The faces of the homotopy in the other coordinates are the images of the faces. -/
@[simp]
theorem face_succ_h {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (x : A.X (n + 1)) :
    B.face i.succ ε (H.h (n + 1) x) = H.h n (A.face i ε x) :=
  congr($(H.face_succ_comp_h i ε) x)

/-- The constant homotopy, which sends a cube to its degeneracy in the first coordinate. -/
def refl (φ : A ⟶ B) : CubicalHomotopy φ φ where
  h n := B.degen 0 ∘ₗ φ.f n
  face_zero_false_comp_h n := LinearMap.ext fun x ↦ B.face_degen_self 0 false (φ.f n x)
  face_zero_true_comp_h n := LinearMap.ext fun x ↦ B.face_degen_self 0 true (φ.f n x)
  face_succ_comp_h i ε := LinearMap.ext fun x ↦ by
    simpa using B.face_succAbove_degen 0 i ε (φ.f _ x)

@[simp]
theorem refl_h_apply (φ : A ⟶ B) (n : ℕ) (x : A.X n) : (refl φ).h n x = B.degen 0 (φ.f n x) :=
  (rfl)

/-- The image of a normalized cube under the homotopy, corrected by a degenerate cube, is
normalized. -/
private theorem h_sub_degen_mem_normalized {n : ℕ} {x : A.X n} (hx : x ∈ A.normalized n) :
    H.h n x - B.degen 0 (ψ.f n x) ∈ B.normalized (n + 1) := by
  refine B.mem_normalized_succ_iff.mpr fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have h := B.face_succAbove_degen 0 i true (ψ.f (n + 1) x)
      rw [Fin.succAbove_zero] at h
      rw [map_sub, face_succ_h, h, Hom.face_f, A.mem_normalized_succ_iff.mp hx i]
      simp

/-- The chain homotopy attached to a cubical homotopy, on the normalized `n`-cubes: it sends `x` to
`h x - σ₀ (ψ x)`. -/
def normalizedHomotopy (n : ℕ) : A.normalized n →ₗ[R] B.normalized (n + 1) :=
  (H.h n - B.degen 0 ∘ₗ ψ.f n).restrict fun _ hx ↦ H.h_sub_degen_mem_normalized hx

@[simp]
theorem coe_normalizedHomotopy_apply (n : ℕ) (x : A.normalized n) :
    (H.normalizedHomotopy n x : B.X (n + 1)) = H.h n x - B.degen 0 (ψ.f n x) :=
  (rfl)

/-- In degree `0`, the boundary of the chain homotopy is the difference of the two morphisms. -/
theorem normalizedBoundary_normalizedHomotopy_zero (x : A.normalized 0) :
    (B.normalizedBoundary 0 (H.normalizedHomotopy 0 x) : B.X 0) = φ.f 0 x - ψ.f 0 x := by
  rw [coe_normalizedBoundary_apply,
    B.boundary_apply_of_mem_normalized (H.normalizedHomotopy 0 x).property]
  simp

/-- The boundary of the chain homotopy, and the chain homotopy of the boundary, add up to the
difference of the two morphisms. -/
theorem normalizedBoundary_normalizedHomotopy_succ (n : ℕ) (x : A.normalized (n + 1)) :
    (B.normalizedBoundary (n + 1) (H.normalizedHomotopy (n + 1) x) : B.X (n + 1)) +
      H.normalizedHomotopy n (A.normalizedBoundary n x) = φ.f (n + 1) x - ψ.f (n + 1) x := by
  have h (i : Fin (n + 1)) :
      B.face i.succ false (H.h (n + 1) x - B.degen 0 (ψ.f (n + 1) x)) =
        H.h n (A.face i false x) - B.degen 0 (ψ.f n (A.face i false x)) := by
    have := B.face_succAbove_degen 0 i false (ψ.f (n + 1) x)
    rw [Fin.succAbove_zero] at this
    rw [map_sub, face_succ_h, this, Hom.face_f]
    rfl
  rw [coe_normalizedBoundary_apply,
    B.boundary_apply_of_mem_normalized (H.normalizedHomotopy (n + 1) x).property,
    coe_normalizedHomotopy_apply, coe_normalizedHomotopy_apply, coe_normalizedBoundary_apply,
    A.boundary_apply_of_mem_normalized x.property, Fin.sum_univ_succ]
  simp only [h, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, smul_sub,
    Finset.sum_sub_distrib, map_sum, map_zsmul, map_sub, face_zero_false_h, face_degen_self,
    Fin.val_zero, pow_zero, one_smul]
  abel

/-- The chain homotopy attached to a cubical homotopy, as a morphism between the terms of the
normalized complexes. -/
private def normalizedHomotopyHom (n : ℕ) :
    (normalizedComplexFunctor.obj A).X n ⟶ (normalizedComplexFunctor.obj B).X (n + 1) :=
  ModuleCat.ofHom (H.normalizedHomotopy n)

/-- A cubical homotopy induces a **chain homotopy** between the maps of normalized complexes. -/
def normalizedComplexHomotopy :
    Homotopy (normalizedComplexFunctor.map φ) (normalizedComplexFunctor.map ψ) where
  hom i j := if h : i + 1 = j then
    H.normalizedHomotopyHom i ≫ eqToHom (congrArg (normalizedComplexFunctor.obj B).X h) else 0
  zero _ _ h := dite_eq_right h
  comm n := by
    rw [Homotopy.prevD_chainComplex, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
    -- In both cases `ModuleCat.hom_comp` does not rewrite the composites of `ofHom`s: their terms
    -- are `A.normalizedComplex.X _`, equal to `ModuleCat.of R (A.normalized _)` only by unfolding.
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add,
        show (normalizedComplexFunctor.obj B).d (0 + 1) 0 = _ from B.normalizedComplex_d 0]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
      exact sub_eq_iff_eq_add.mp (H.normalizedBoundary_normalizedHomotopy_zero x).symm
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        show (normalizedComplexFunctor.obj A).d (n + 1) n = _ from A.normalizedComplex_d n,
        show (normalizedComplexFunctor.obj B).d (n + 1 + 1) (n + 1) = _ from
          B.normalizedComplex_d (n + 1)]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
      exact (sub_eq_iff_eq_add.mp (H.normalizedBoundary_normalizedHomotopy_succ n x).symm).trans
        (congrArg (· + _) (add_comm _ _))

@[simp]
theorem normalizedComplexHomotopy_hom_apply (n : ℕ) (x : A.normalized n) :
    H.normalizedComplexHomotopy.hom n (n + 1) x = H.normalizedHomotopy n x := by
  have : H.normalizedComplexHomotopy.hom n (n + 1) = H.normalizedHomotopyHom n :=
    (dite_eq_left rfl).trans (Category.comp_id _)
  rw [this]
  -- The two sides differ only in the module instances on the carrier of `ModuleCat.of`.
  rfl

/-- If a morphism `f` of cubical modules has a retraction `g`, and the identity is cubically
homotopic to `g` followed by `f`, then `f` induces a homotopy equivalence of normalized
complexes. -/
def normalizedComplexHomotopyEquiv {f : A ⟶ B} {g : B ⟶ A} (hfg : f ≫ g = 𝟙 A)
    (H : CubicalHomotopy (𝟙 B) (g ≫ f)) :
    HomotopyEquiv A.normalizedComplex B.normalizedComplex where
  hom := normalizedComplexFunctor.map f
  inv := normalizedComplexFunctor.map g
  homotopyHomInvId := .ofEq ((normalizedComplexFunctor.map_comp f g).symm.trans
    ((congrArg _ hfg).trans (normalizedComplexFunctor.map_id A)))
  homotopyInvHomId := (Homotopy.ofEq (normalizedComplexFunctor.map_comp g f).symm).trans <|
    H.normalizedComplexHomotopy.symm.trans <| .ofEq (normalizedComplexFunctor.map_id B)

@[simp]
theorem normalizedComplexHomotopyEquiv_hom {f : A ⟶ B} {g : B ⟶ A} (hfg : f ≫ g = 𝟙 A)
    (H : CubicalHomotopy (𝟙 B) (g ≫ f)) :
    (normalizedComplexHomotopyEquiv hfg H).hom = normalizedComplexFunctor.map f :=
  (rfl)

@[simp]
theorem normalizedComplexHomotopyEquiv_inv {f : A ⟶ B} {g : B ⟶ A} (hfg : f ≫ g = 𝟙 A)
    (H : CubicalHomotopy (𝟙 B) (g ≫ f)) :
    (normalizedComplexHomotopyEquiv hfg H).inv = normalizedComplexFunctor.map g :=
  (rfl)

end CubicalHomotopy

end CubicalModule

end TauCeti
