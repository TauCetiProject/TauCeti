/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.WittGroup.BilinForm
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Extension of scalars of symmetric Witt groups

Let `S` be a commutative algebra over a commutative ring `R`. A nonsingular symmetric form `b` on a
finitely generated projective `R`-module `P` extends to the nonsingular symmetric form

`(s ⊗ x, t ⊗ y) ↦ s t b(x, y)`

on `S ⊗ P`. Isometries, orthogonal sums and Lagrangians extend as well, so there is an induced
homomorphism `W(R) → W(S)` of symmetric Witt groups. It is functorial in `S`. No flatness is
assumed: `S` may be a residue field of `R`.

The algebra `S` lives in the universe of `R`, so that the extended modules do too.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.baseChange`: the extension of scalars of a
  nonsingular symmetric form.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.baseChange`: the homomorphism `W(R) → W(S)`.

## Main results

* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.baseChange_self`: extension of scalars from `R`
  to itself is the identity.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.baseChange_comp_baseChange`: extension of scalars
  is transitive.
-/

public section

noncomputable section

open TensorProduct

universe u

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [CommRing R]

namespace NonsingularSymmetricForm

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The **extension of scalars** `(S ⊗ P, (s ⊗ x, t ⊗ y) ↦ s t b(x, y))` of a nonsingular symmetric
form `(P, b)` along an algebra `S`. -/
-- The body is exposed for the same reason as that of
-- `LinearMap.BilinForm.toNonsingularSymmetricForm`.
@[expose, implicit_reducible] def baseChange (X : (trivial R R).NonsingularSymmetricForm) :
    (trivial S S).NonsingularSymmetricForm :=
  (X.toBilinForm.baseChange S).toNonsingularSymmetricForm
    (LinearMap.BilinForm.isSymm_baseChange S X.isSymm_toBilinForm)

variable (X Y : (trivial R R).NonsingularSymmetricForm)

/-- The underlying module of the extension of scalars is `S ⊗ P`. -/
-- Not a `simp` lemma: rewriting the carrier would block `baseChange_form_tmul_tmul`.
theorem baseChange_carrier : (X.baseChange S).carrier = .of S (S ⊗[R] X.carrier) :=
  rfl

/-- The bilinear form of the extension of scalars is the extension of the bilinear form. -/
-- Not a `simp` lemma: `simp` evaluates the left-hand side by `baseChange_form_tmul_tmul`.
theorem toBilinForm_baseChange : (X.baseChange S).toBilinForm = X.toBilinForm.baseChange S :=
  LinearMap.BilinForm.toBilinForm_toNonsingularSymmetricForm ..

/-- The values of the extension of scalars on pure tensors. -/
@[simp]
theorem baseChange_form_tmul_tmul (s t : S) (x y : X.carrier) :
    (X.baseChange S).form (s ⊗ₜ x) (t ⊗ₜ y) = s * t * algebraMap R S (X.form x y) := by
  rw [← toBilinForm_apply, toBilinForm_baseChange, LinearMap.BilinForm.baseChange_tmul,
    toBilinForm_apply, Algebra.smul_def, mul_comm]

variable {X Y}

/-- Extension of scalars preserves isometry. -/
theorem IsIsometric.baseChange (h : IsIsometric X Y) :
    IsIsometric (X.baseChange S) (Y.baseChange S) := by
  rw [isIsometric_iff_equivalent_toBilinForm] at h ⊢
  obtain ⟨g⟩ := h
  rw [toBilinForm_baseChange, toBilinForm_baseChange]
  exact ⟨g.baseChange S⟩

/-- Extension of scalars preserves metabolic forms. -/
theorem IsMetabolic.baseChange (h : IsMetabolic X) : IsMetabolic (X.baseChange S) := by
  rw [isMetabolic_iff_exists_isLagrangian_toBilinForm] at h ⊢
  obtain ⟨N, hN⟩ := h
  rw [toBilinForm_baseChange]
  exact ⟨_, hN.baseChange S⟩

variable (X Y)

/-- Extension of scalars commutes with negation. -/
@[simp]
theorem baseChange_neg : (-X).baseChange S = -X.baseChange S := by
  rw [← (-X.baseChange S).toNonsingularSymmetricForm_toBilinForm]
  simp only [NonsingularSymmetricForm.baseChange, toBilinForm_neg,
    LinearMap.BilinForm.baseChange_neg, LinearMap.BilinForm.toBilinForm_toNonsingularSymmetricForm]

variable (R) in
/-- The extension of scalars of the zero form is zero up to isometry. -/
@[simp]
theorem isIsometric_baseChange_zero :
    IsIsometric ((0 : (trivial R R).NonsingularSymmetricForm).baseChange S) 0 := by
  have : Subsingleton ((0 : (trivial R R).NonsingularSymmetricForm).baseChange S).carrier :=
    inferInstanceAs (Subsingleton (S ⊗[R] (0 : (trivial R R).NonsingularSymmetricForm).carrier))
  exact isIsometric_iff.2 ⟨0, fun x y ↦ by simp [Subsingleton.elim x 0]⟩

/-- Extension of scalars commutes with orthogonal sums up to isometry. -/
theorem isIsometric_baseChange_orthogonalSum :
    IsIsometric ((X.orthogonalSum Y).baseChange S)
      ((X.baseChange S).orthogonalSum (Y.baseChange S)) := by
  rw [isIsometric_iff_equivalent_toBilinForm, toBilinForm_orthogonalSum, toBilinForm_baseChange,
    toBilinForm_baseChange, toBilinForm_baseChange, toBilinForm_orthogonalSum]
  exact ⟨bilinFormBaseChangeProdIsometry S _ _⟩

/-- Extension of scalars from `R` to itself does nothing up to isometry. -/
theorem isIsometric_baseChange_self : IsIsometric (X.baseChange R) X := by
  rw [isIsometric_iff_equivalent_toBilinForm, toBilinForm_baseChange]
  exact ⟨⟨TensorProduct.lid R X.carrier, fun x y ↦
    (X.toBilinForm.baseChange_self_apply x y).symm⟩⟩

/-- Extension of scalars is transitive up to isometry. -/
theorem isIsometric_baseChange_baseChange (T : Type u) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] : IsIsometric ((X.baseChange S).baseChange T) (X.baseChange T) := by
  rw [isIsometric_iff_equivalent_toBilinForm, toBilinForm_baseChange, toBilinForm_baseChange,
    toBilinForm_baseChange]
  exact ⟨⟨AlgebraTensorModule.cancelBaseChange R S T T X.carrier, fun x y ↦
    (X.toBilinForm.baseChange_baseChange_apply x y).symm⟩⟩

end NonsingularSymmetricForm

namespace SymmetricWittGroup

open NonsingularSymmetricForm

variable (R) (S : Type u) [CommRing S] [Algebra R S]

/-- The homomorphism `W(R) → W(S)` of symmetric Witt groups given by **extension of scalars**. -/
def baseChange : (trivial R R).SymmetricWittGroup →+ (trivial S S).SymmetricWittGroup :=
  lift (fun X ↦ mk (X.baseChange S))
    (fun X Y ↦ (mk_eq_mk_of_isIsometric (isIsometric_baseChange_orthogonalSum S X Y)).trans
      (mk_orthogonalSum _ _))
    fun _ h ↦ mk_eq_zero_of_isMetabolic (h.baseChange S)

/-- Extension of scalars sends the class of a form to the class of its extension. -/
@[simp]
theorem baseChange_mk (X : (trivial R R).NonsingularSymmetricForm) :
    baseChange R S (mk X) = mk (X.baseChange S) :=
  lift_mk ..

/-- Extension of scalars from `R` to itself is the identity. -/
@[simp]
theorem baseChange_self : baseChange R R = AddMonoidHom.id _ :=
  hom_ext fun X ↦ by
    rw [baseChange_mk, mk_eq_mk_of_isIsometric X.isIsometric_baseChange_self, AddMonoidHom.id_apply]

/-- **Extension of scalars is transitive**: `W(R) → W(S) → W(T)` is `W(R) → W(T)`. -/
@[simp]
theorem baseChange_comp_baseChange (T : Type u) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] : (baseChange S T).comp (baseChange R S) = baseChange R T :=
  hom_ext fun X ↦ by
    rw [AddMonoidHom.comp_apply, baseChange_mk, baseChange_mk, baseChange_mk,
      mk_eq_mk_of_isIsometric (X.isIsometric_baseChange_baseChange S T)]

end SymmetricWittGroup

end TauCeti.ModuleWithInvolution
