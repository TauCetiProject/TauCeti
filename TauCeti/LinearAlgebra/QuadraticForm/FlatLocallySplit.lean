/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Split
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Quadratic forms that split after a faithfully flat extension

Let `R` be a commutative ring, `n ≥ 1` and `q` a quadratic form on `R^{2n}`. A matrix
`P ∈ GL_{2n}(A)` over an `R`-algebra `A` *splits* `q` when it carries `q_A` to the standard split
form `q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` (`QuadraticForm.IsSplitting`), and `q` is
*flat-locally split* when such a `P` exists over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`).

Nothing is assumed of `2`. The flat-locally split forms are exactly the nondegenerate ones
(`QuadraticForm.isFlatLocallySplit_iff_isDiscrNondegenerate`, in
`TauCeti.LinearAlgebra.QuadraticForm.EtaleNormalForm`).

## Main definitions

* `QuadraticForm.IsSplitting`: `P` carries `q_A` to the split form.
* `QuadraticForm.IsFlatLocallySplit`: `q` is split by a matrix over a faithfully flat
  `R`-algebra.
* `QuadraticForm.IsSplitting.isometryEquiv`: the isometry `x ↦ P x` from `q_A` to the split form
  given by a splitting `P`.

## Main results

* `QuadraticForm.IsSplitting.map`: a splitting over `A` gives one over every algebra
  receiving a map from `A`.
* `QuadraticForm.IsFlatLocallySplit.baseChangeForm`: being flat-locally split is stable
  under base change.
* `QuadraticForm.exists_isSplitting_iff_equivalent`: `q` has a splitting over `A` exactly when
  `q_A` is isometric to the split form.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for nondegenerate quadratic
  spaces of even rank, which are split locally for the fppf topology.
-/

public section

open Matrix
open TauCeti.QuadraticForm (splitForm baseChangeForm_splitForm splitForm_two)
open scoped TensorProduct

namespace QuadraticForm

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} (q : QuadraticForm R (Fin (2 * n) → R))

/-- **A splitting of `q` over an `R`-algebra `A`**: an invertible matrix `P` over `A` which carries
`q_A` to the standard split form, `q_{2n}(P x) = q_A(x)`. -/
def IsSplitting {A : Type w} [CommRing A] [Algebra R A] (P : GL (Fin (2 * n)) A) : Prop :=
  ∀ x, splitForm A (2 * n) ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) = baseChangeForm q A x

/-- **A quadratic form is flat-locally split** when it is isometric to the standard split form over
some faithfully flat algebra. -/
def IsFlatLocallySplit : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (P : GL (Fin (2 * n)) S),
    Module.FaithfullyFlat R S ∧ IsSplitting q P

variable {q} {A : Type w} [CommRing A] [Algebra R A]

/-- Unfolding `QuadraticForm.IsSplitting`. -/
theorem isSplitting_iff {P : GL (Fin (2 * n)) A} :
    IsSplitting q P ↔ ∀ x, splitForm A (2 * n) ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
      baseChangeForm q A x :=
  Iff.rfl

/-- Unfolding `QuadraticForm.IsFlatLocallySplit`. -/
theorem isFlatLocallySplit_iff :
    IsFlatLocallySplit q ↔ ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (P : GL (Fin (2 * n)) S), Module.FaithfullyFlat R S ∧ IsSplitting q P :=
  Iff.rfl

/-- A form split over a faithfully flat algebra is flat-locally split. -/
theorem IsSplitting.isFlatLocallySplit {S : Type u} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {P : GL (Fin (2 * n)) S} (hP : IsSplitting q P) :
    IsFlatLocallySplit q :=
  ⟨S, inferInstance, inferInstance, P, inferInstance, hP⟩

/-- A splitting `P` of `q` over `A` is an isometry from `q_A` to the base change to `A` of the split
form over `R`. -/
theorem IsSplitting.baseChangeForm_splitForm_mulVec {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (x : Fin (2 * n) → A) :
    baseChangeForm (splitForm R (2 * n)) A ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
      baseChangeForm q A x := by
  rw [baseChangeForm_splitForm, isSplitting_iff.mp hP]

/-- **The isometry given by a splitting**: a splitting `P` of `q` over `A` is the isometry `x ↦ P x`
from `q_A` to the split form. -/
noncomputable def IsSplitting.isometryEquiv {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    (QuadraticForm.baseChangeForm q A).IsometryEquiv (splitForm A (2 * n)) where
  toLinearEquiv := (GeneralLinearGroup.toLin P).toLinearEquiv
  map_app' x := by simpa using hP x

/-- The isometry given by a splitting `P` is `x ↦ P x`. -/
@[simp]
theorem IsSplitting.isometryEquiv_apply {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (x : Fin (2 * n) → A) :
    hP.isometryEquiv x = (P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x :=
  Matrix.mulVecLin_apply _ _

/-- A splitting over `A` gives one over every algebra receiving a map from `A`. -/
theorem IsSplitting.map {B : Type*} [CommRing B] [Algebra R B] {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (φ : A →ₐ[R] B) :
    IsSplitting q (GeneralLinearGroup.map (φ : A →+* B) P) := fun x ↦ by
  rw [← baseChangeForm_splitForm (R := R)]
  exact baseChangeForm_map_mulVec_of_algHom φ hP.baseChangeForm_splitForm_mulVec x

/-- Splittings do not depend on the ring of coefficients: over an algebra `A` over an `R`-algebra
`S`, the splittings of `q_S` are those of `q`. -/
@[simp]
theorem isSplitting_baseChangeForm_iff {S : Type*} [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] {P : GL (Fin (2 * n)) A} :
    IsSplitting (QuadraticForm.baseChangeForm q S) P ↔ IsSplitting q P := by
  simp only [isSplitting_iff, baseChangeForm_baseChangeForm]

/-- The identity matrix splits the split form. -/
theorem isSplitting_one : IsSplitting (splitForm R (2 * n)) (1 : GL (Fin (2 * n)) A) := fun x ↦ by
  rw [Units.val_one, one_mulVec, baseChangeForm_splitForm]

/-- The split form is flat-locally split. -/
theorem isFlatLocallySplit_splitForm : IsFlatLocallySplit (splitForm R (2 * n)) :=
  (isSplitting_one (A := R)).isFlatLocallySplit

/-- **Being flat-locally split is stable under base change.** -/
protected theorem IsFlatLocallySplit.baseChangeForm (hq : IsFlatLocallySplit q) (S : Type u)
    [CommRing S] [Algebra R S] : IsFlatLocallySplit (QuadraticForm.baseChangeForm q S) := by
  obtain ⟨T, _, _, P, _, hP⟩ := hq
  obtain ⟨P', h⟩ : ∃ P' : GL (Fin (2 * n)) (S ⊗[R] T), IsSplitting q P' :=
    ⟨_, hP.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := T))⟩
  refine ⟨S ⊗[R] T, inferInstance, inferInstance, P', inferInstance, isSplitting_iff.mpr fun x ↦ ?_⟩
  rw [baseChangeForm_baseChangeForm]
  exact h x

/-- **Splittings are isometries to the split form**: some matrix over `A` splits `q` exactly when
`q_A` is isometric to the standard split form. -/
theorem exists_isSplitting_iff_equivalent :
    (∃ P : GL (Fin (2 * n)) A, IsSplitting q P) ↔
      (QuadraticForm.baseChangeForm q A).Equivalent (splitForm A (2 * n)) := by
  refine ⟨fun ⟨_, hP⟩ ↦ ⟨hP.isometryEquiv⟩,
    fun ⟨e⟩ ↦ ⟨e.toLinearEquiv.toMatrixGL (Pi.basisFun A _) (Pi.basisFun A _), fun x ↦ ?_⟩⟩
  rw [LinearEquiv.coe_toMatrixGL, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_mulVec]
  exact e.map_app x

end QuadraticForm
