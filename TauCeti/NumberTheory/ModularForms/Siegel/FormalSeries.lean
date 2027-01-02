/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Siegel.FourierIndex
public import TauCeti.RepresentationTheory.SymmetricPower
import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Covariant formal Siegel series at a split cusp

A formal series at a fixed split cusp is a function on rational binary quadratic forms supported
on the admissible Fourier indices, with covariance under the integral cusp stabilizer. The
covariance uses the determinant-normalized action on indices and the given linear representation
on coefficients. In symmetric degree `d` the coefficient module is the native symmetric power
of the standard two-dimensional module tensored with an arbitrary coefficient module.

The series have linear coefficient evaluations on all rational indices. This lets a coefficient
operator evaluate a transformed index using zero extension, including when that index has an
inadmissible denominator.

## References

Calegari–Geraghty, *Minimal modularity lifting for nonregular symplectic representations*
(2020), §8.2, pp. 56–57 (internal pagination).
-/

public section

open Matrix
open scoped MatrixGroups TensorProduct

namespace TauCeti.SiegelModularForm

section FormalSeries

variable {R : Type*} [Semiring R] {M N P : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]
variable {Γ : Subgroup SL(2, ℤ)} {D : ℕ+}
variable {ρ : Representation R Γ M} {σ : Representation R Γ N} {τ : Representation R Γ P}

/-- The submodule of formal Siegel series with denominator bound `D` and coefficient
representation `ρ` of the cusp stabilizer `Γ`. -/
noncomputable def formalSiegelSeries (D : ℕ+) (ρ : Representation R Γ M) :
    Submodule R (BinaryQuadraticForm ℚ → M) :=
  fourierCoefficientSubmodule R M D ⊓
    ⨅ (γ : Γ) (Q : BinaryQuadraticForm ℚ),
      (LinearMap.proj (Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ.val))).eqLocus
        ((ρ γ).comp (LinearMap.proj Q))

/-- A formal series is a supported coefficient function satisfying the covariance equations. -/
theorem mem_formalSiegelSeries {f : BinaryQuadraticForm ℚ → M} :
    f ∈ formalSiegelSeries D ρ ↔
      (∀ Q ∉ fourierIndices D, f Q = 0) ∧
        ∀ (γ : Γ) (Q : BinaryQuadraticForm ℚ),
          f (Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ.val)) = ρ γ (f Q) := by
  simp [formalSiegelSeries, LinearMap.mem_eqLocus]

/-- Evaluation at a rational Fourier index, with zero value outside the denominator bound
and semidefinite cone. -/
noncomputable def formalSiegelSeriesCoeff (Q : BinaryQuadraticForm ℚ) :
    formalSiegelSeries D ρ →ₗ[R] M :=
  (LinearMap.proj Q).comp (formalSiegelSeries D ρ).subtype

/-- Coefficient evaluation is evaluation of the underlying function. -/
@[simp] theorem formalSiegelSeriesCoeff_apply (Q : BinaryQuadraticForm ℚ)
    (F : formalSiegelSeries D ρ) :
    formalSiegelSeriesCoeff Q F = F.val Q := (rfl)

/-- A formal Siegel series has zero coefficient at an inadmissible index. -/
@[simp] theorem formalSiegelSeries_coeff_of_notMem (F : formalSiegelSeries D ρ)
    {Q : BinaryQuadraticForm ℚ} (hQ : Q ∉ fourierIndices D) : F.val Q = 0 :=
  (mem_formalSiegelSeries.mp F.property).1 Q hQ

/-- Coefficients transform by the stabilizer representation under normalized change of
Fourier index. -/
theorem formalSiegelSeries_coeff_normalizedAction (F : formalSiegelSeries D ρ)
    (γ : Γ) (Q : BinaryQuadraticForm ℚ) :
    F.val (Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ.val)) = ρ γ (F.val Q) :=
  (mem_formalSiegelSeries.mp F.property).2 γ Q

/-- Admissible coefficients determine a formal Siegel series. -/
@[ext] theorem formalSiegelSeries_ext {F G : formalSiegelSeries D ρ}
    (h : ∀ Q : fourierIndices D, F.val Q = G.val Q) : F = G := by
  apply Subtype.ext
  funext Q
  by_cases hQ : Q ∈ fourierIndices D
  · exact h ⟨Q, hQ⟩
  · simp [hQ]

/-- For a coefficient function on the admissible indices, covariance can be checked there
before extending it by zero to a formal series. -/
theorem extendFourierCoefficients_mem_formalSiegelSeries_iff
    (f : fourierIndices D → M) :
    (extendFourierCoefficients R M D f).val ∈ formalSiegelSeries D ρ ↔
      ∀ (γ : Γ) (Q : fourierIndices D),
        f ⟨Q.val.normalizedAction (SpecialLinearGroup.mapGL ℚ γ.val),
          (mem_fourierIndices_normalizedAction_mapGL_iff γ.val).mpr Q.property⟩ = ρ γ (f Q) := by
  rw [mem_formalSiegelSeries, and_iff_right]
  · constructor
    · intro h γ Q
      let Q' : fourierIndices D :=
        ⟨_, (mem_fourierIndices_normalizedAction_mapGL_iff γ.val).mpr Q.property⟩
      calc
        f Q' = (extendFourierCoefficients R M D f).val Q' :=
          (extendFourierCoefficients_apply_coe R M D f Q').symm
        _ = ρ γ ((extendFourierCoefficients R M D f).val Q) := h γ Q.val
        _ = ρ γ (f Q) := congrArg (ρ γ) (extendFourierCoefficients_apply_coe R M D f Q)
    · intro h γ Q
      by_cases hQ : Q ∈ fourierIndices D
      · let Q' : fourierIndices D :=
          ⟨_, (mem_fourierIndices_normalizedAction_mapGL_iff γ.val).mpr hQ⟩
        calc
          _ = f Q' := extendFourierCoefficients_apply_coe R M D f Q'
          _ = ρ γ (f ⟨Q, hQ⟩) := h γ ⟨Q, hQ⟩
          _ = _ := congrArg (ρ γ) (extendFourierCoefficients_apply_coe R M D f ⟨Q, hQ⟩).symm
      · simp [hQ]
  · exact (mem_fourierCoefficientSubmodule R M D).mp
      (extendFourierCoefficients R M D f).property

/-- An intertwining map on coefficients induces a linear map on formal Siegel series. -/
noncomputable def formalSiegelSeriesMap (D : ℕ+) (g : Representation.IntertwiningMap ρ σ) :
    formalSiegelSeries D ρ →ₗ[R] formalSiegelSeries D σ :=
  ((g.toLinearMap.compLeft _).comp (formalSiegelSeries D ρ).subtype).codRestrict
    (formalSiegelSeries D σ) fun F ↦ mem_formalSiegelSeries.mpr
      ⟨fun _ hQ ↦ (congrArg g (formalSiegelSeries_coeff_of_notMem F hQ)).trans (map_zero g),
        fun γ Q ↦ (congrArg g (formalSiegelSeries_coeff_normalizedAction F γ Q)).trans
          (g.isIntertwining ρ σ γ (F.val Q))⟩

/-- The induced map applies the coefficient map at every rational index. -/
@[simp] theorem formalSiegelSeriesMap_apply (g : Representation.IntertwiningMap ρ σ)
    (F : formalSiegelSeries D ρ) (Q : BinaryQuadraticForm ℚ) :
    (formalSiegelSeriesMap D g F).val Q = g (F.val Q) := (rfl)

/-- The identity on coefficients induces the identity on formal Siegel series. -/
@[simp] theorem formalSiegelSeriesMap_id :
    formalSiegelSeriesMap D (Representation.IntertwiningMap.id ρ) = LinearMap.id := by
  ext F Q
  simp

/-- Composition of coefficient maps agrees with composition on formal series. -/
@[simp] theorem formalSiegelSeriesMap_comp (g : Representation.IntertwiningMap ρ σ)
    (h : Representation.IntertwiningMap σ τ) :
    formalSiegelSeriesMap D (h.comp g) =
      (formalSiegelSeriesMap D h).comp (formalSiegelSeriesMap D g) := by
  ext F Q
  simp

end FormalSeries

section SymmetricPower

variable (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] [Module R M] (d : ℕ)

/-- The action of integral matrices on genus-two Fourier coefficients of symmetric degree `d`.
The matrix acts by its symmetric power on the first factor and trivially on `M`. -/
noncomputable def fourierMatrixRep :
    Representation R (Matrix (Fin 2) (Fin 2) ℤ) (Sym[R]^d(Fin 2 → R) ⊗[R] M) :=
  (Representation.symmetricPower
    (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Int.castRingHom R).mapMatrix.toMonoidHom) d).tprod
      (Representation.trivial R _ M)

/-- On a pure tensor the coefficient action is induced by column multiplication by the
entrywise image of the integral matrix. -/
@[simp] theorem fourierMatrixRep_apply_tmul (A : Matrix (Fin 2) (Fin 2) ℤ)
    (v : Sym[R]^d(Fin 2 → R)) (m : M) :
    fourierMatrixRep R M d A (v ⊗ₜ[R] m) =
      (SymmetricPower.map (ι := Fin d) ((Int.castRingHom R).mapMatrix A).mulVecLin v) ⊗ₜ[R] m := by
  have h (B : Matrix (Fin 2) (Fin 2) R) : Matrix.toLinAlgEquiv' B = B.mulVecLin :=
    LinearMap.ext fun x ↦ (Matrix.toLinAlgEquiv'_apply B x).trans (Matrix.mulVecLin_apply B x).symm
  simp [fourierMatrixRep, Representation.tprod_apply, h]

/-- The coefficient representation of an integral cusp stabilizer on symmetric-degree-`d`
Fourier coefficients. -/
noncomputable def fourierStabilizerRep (Γ : Subgroup SL(2, ℤ)) :
    Representation R Γ (Sym[R]^d(Fin 2 → R) ⊗[R] M) :=
  (fourierMatrixRep R M d).comp
    ((Units.coeHom _).comp (SpecialLinearGroup.toGL.comp Γ.subtype))

/-- Cusp stabilizers act by the same integral matrix action on the coefficients. -/
@[simp] theorem fourierStabilizerRep_apply {Γ : Subgroup SL(2, ℤ)} (γ : Γ) :
    fourierStabilizerRep R M d Γ γ = fourierMatrixRep R M d (γ.val : Matrix (Fin 2) (Fin 2) ℤ) :=
  (rfl)

variable {R M} {N : Type*} [AddCommMonoid N] [Module R N]

/-- Coefficient changes intertwine the action of every integral matrix, including singular
matrices. -/
noncomputable def fourierMatrixRepMap (g : M →ₗ[R] N) :
    Representation.IntertwiningMap (fourierMatrixRep R M d) (fourierMatrixRep R N d) where
  toLinearMap := g.lTensor _
  isIntertwining' A := by
    apply TensorProduct.ext'
    intro v m
    simp

/-- The underlying coefficient change is tensoring the identity on the symmetric power
with the given linear map. -/
@[simp] theorem fourierMatrixRepMap_toLinearMap (g : M →ₗ[R] N) :
    (fourierMatrixRepMap d g).toLinearMap = g.lTensor _ := (rfl)

/-- A coefficient-module map induces an intertwining map on the symmetric-power coefficient
modules of a cusp stabilizer. -/
noncomputable def fourierStabilizerRepMap (Γ : Subgroup SL(2, ℤ)) (g : M →ₗ[R] N) :
    Representation.IntertwiningMap (fourierStabilizerRep R M d Γ)
      (fourierStabilizerRep R N d Γ) where
  toLinearMap := (fourierMatrixRepMap d g).toLinearMap
  isIntertwining' γ := by
    simpa only [fourierStabilizerRep_apply] using
      (fourierMatrixRepMap d g).isIntertwining' (γ.val : Matrix (Fin 2) (Fin 2) ℤ)

/-- Coefficient change applies the linear map to the tensor's coefficient factor. -/
@[simp] theorem fourierStabilizerRepMap_apply_tmul (Γ : Subgroup SL(2, ℤ)) (g : M →ₗ[R] N)
    (v : Sym[R]^d(Fin 2 → R)) (m : M) :
    fourierStabilizerRepMap d Γ g (v ⊗ₜ[R] m) = v ⊗ₜ[R] g m := (rfl)

end SymmetricPower

end TauCeti.SiegelModularForm
