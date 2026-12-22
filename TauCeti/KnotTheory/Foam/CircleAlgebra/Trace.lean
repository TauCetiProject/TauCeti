/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Basis
public import TauCeti.LinearAlgebra.Basis.Grading

/-!
# The top Schur coefficient and normalized circle trace

The functional `topSchurCoeff` extracts the coefficient of the full rectangle in the
Schur basis of the equivariant circle algebra. It has quantum degree `-2a(N-a)` over
the full graded parameter ring. Multiplication by `(-1)^(a(a-1)/2) σ^a` gives the
normalized algebraic sphere trace, with the same degree when `σ` has degree zero.

These are coefficient functionals on the Chern presentation. Identification with
closed-foam evaluation and the complementary Schur dual-basis formula are separate results.
The normalization follows M. Ehrig, D. Tubbenhauer and P. Wedrich,
*Functoriality of colored link homologies*, arXiv:1703.06691v2,
Example 2.5 and Remark 2.24; the Chern presentation follows H. Wu,
*Equivariant colored sl(N)-homology for links*, arXiv:1002.2662v2, §2.3.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (N a : ℕ) (ha : a ≤ N)

/-- The coefficient of the full `a × (N-a)` rectangle in the rectangular Schur basis. -/
def topSchurCoeff : CircleAlgebra R N a →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R :=
  (schurBasis R N a ha).coord ⟨YoungDiagram.rect a (N - a), by simp⟩

/-- The top functional reads off the full rectangle's basis coordinate. -/
theorem topSchurCoeff_apply (z : CircleAlgebra R N a) :
    topSchurCoeff R N a ha z =
      (schurBasis R N a ha).repr z ⟨YoungDiagram.rect a (N - a), by simp⟩ := (rfl)

open Classical in
/-- The top coefficient is one on the full rectangle and zero on every other Schur basis class. -/
@[simp] theorem topSchurCoeff_schur (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    topSchurCoeff R N a ha (schur R N a μ) =
      if μ.val = YoungDiagram.rect a (N - a) then 1 else 0 := by
  classical
  rw [topSchurCoeff, ← schurBasis_apply R N a ha μ, Module.Basis.coord_apply,
    Module.Basis.repr_self]
  simp only [Finsupp.single_apply, Subtype.ext_iff]
  exact if_congr eq_comm rfl rfl

open Classical in
/-- The top coefficient functional is uniquely characterized by its Schur basis values. -/
theorem eq_topSchurCoeff_iff
    (f : CircleAlgebra R N a →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R) :
    f = topSchurCoeff R N a ha ↔ ∀ μ : Set.Iic (YoungDiagram.rect a (N - a)),
      f (schur R N a μ) = if μ.val = YoungDiagram.rect a (N - a) then 1 else 0 := by
  classical
  constructor
  · rintro rfl
    exact topSchurCoeff_schur R N a ha
  · intro h
    apply (schurBasis R N a ha).ext
    simpa only [schurBasis_apply, topSchurCoeff_schur] using h

/-- The top Schur coefficient lowers quantum degree by twice the area of the rectangle. -/
theorem isHomogeneous_topSchurCoeff :
    LinearMap.IsHomogeneous (topSchurCoeff R N a ha) (grading R N a)
      (coefficientGrading R N) (-(2 * (a : ℤ) * (N - a : ℕ))) := by
  have : SetLike.GradedSMul (coefficientGrading R N)
      (InternalGrading.ofDecomposition (grading R N a)).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using
      (inferInstance : SetLike.GradedSMul (coefficientGrading R N) (grading R N a))
  simpa only [topSchurCoeff, InternalGrading.ofDecomposition_piece,
    YoungDiagram.card_rect, Nat.cast_mul, mul_assoc] using
    (schurBasis R N a ha).isHomogeneous_coord_of_mem (coefficientGrading R N)
      (InternalGrading.ofDecomposition (grading R N a))
      (d := fun μ ↦ 2 * (μ.val.card : ℤ))
      (fun μ ↦ by simpa only [InternalGrading.ofDecomposition_piece] using
        schurBasis_mem_grading R N a ha μ) ⟨YoungDiagram.rect a (N - a), by simp⟩

/-- Below the top rectangular degree the top coefficient vanishes, since the parameter
ring has no negative-degree terms. -/
theorem topSchurCoeff_eq_zero_of_mem_grading {d : ℤ} {z : CircleAlgebra R N a}
    (hz : z ∈ grading R N a d) (hd : d < 2 * (a : ℤ) * (N - a : ℕ)) :
    topSchurCoeff R N a ha z = 0 := by
  have h := (isHomogeneous_topSchurCoeff R N a ha).map_mem hz
  have hw (i : Fin N) : (0 : ℤ) ≤ 2 * (i.val + 1 : ℤ) := by omega
  rw [coefficientGrading, weightedHomogeneousSubmodule_eq_bot_of_neg hw (by omega),
    Submodule.mem_bot] at h
  exact h

/-- The normalized algebraic sphere functional for a circle of label `a`.
The unit parameter scales the top coefficient by `(-1)^(a(a-1)/2) σ^a`. -/
def sphereTrace (σ : (MvPolynomial (Fin N) R)ˣ) :
    CircleAlgebra R N a →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R :=
  ((-1 : MvPolynomial (Fin N) R) ^ (a * (a - 1) / 2) * (σ : MvPolynomial (Fin N) R) ^ a) •
    topSchurCoeff R N a ha

/-- The sphere functional is the signed, normalized top Schur coefficient. -/
theorem sphereTrace_apply (σ : (MvPolynomial (Fin N) R)ˣ) (z : CircleAlgebra R N a) :
    sphereTrace R N a ha σ z =
      (-1 : MvPolynomial (Fin N) R) ^ (a * (a - 1) / 2) *
        (σ : MvPolynomial (Fin N) R) ^ a * topSchurCoeff R N a ha z := (rfl)

open Classical in
/-- The normalized trace has its prescribed top value and vanishes on the other Schur classes. -/
@[simp] theorem sphereTrace_schur (σ : (MvPolynomial (Fin N) R)ˣ)
    (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    sphereTrace R N a ha σ (schur R N a μ) =
      if μ.val = YoungDiagram.rect a (N - a) then
        (-1 : MvPolynomial (Fin N) R) ^ (a * (a - 1) / 2) *
          (σ : MvPolynomial (Fin N) R) ^ a else 0 := by
  classical
  rw [sphereTrace_apply, topSchurCoeff_schur]
  split_ifs <;> simp

open Classical in
/-- The normalized functional is determined by its values on all rectangular Schur classes. -/
theorem eq_sphereTrace_iff (σ : (MvPolynomial (Fin N) R)ˣ)
    (f : CircleAlgebra R N a →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R) :
    f = sphereTrace R N a ha σ ↔ ∀ μ : Set.Iic (YoungDiagram.rect a (N - a)),
      f (schur R N a μ) = if μ.val = YoungDiagram.rect a (N - a) then
        (-1 : MvPolynomial (Fin N) R) ^ (a * (a - 1) / 2) *
          (σ : MvPolynomial (Fin N) R) ^ a else 0 := by
  constructor
  · rintro rfl
    exact sphereTrace_schur R N a ha σ
  · intro h
    apply (schurBasis R N a ha).ext
    simpa only [schurBasis_apply, sphereTrace_schur] using h

/-- A degree-zero normalization preserves the degree of the top coefficient functional. -/
theorem isHomogeneous_sphereTrace (σ : (MvPolynomial (Fin N) R)ˣ)
    (hσ : (σ : MvPolynomial (Fin N) R) ∈ coefficientGrading R N 0) :
    LinearMap.IsHomogeneous (sphereTrace R N a ha σ) (grading R N a)
      (coefficientGrading R N) (-(2 * (a : ℤ) * (N - a : ℕ))) := by
  rw [LinearMap.isHomogeneous_def]
  intro d z hz
  rw [sphereTrace_apply]
  have hs : (-1 : MvPolynomial (Fin N) R) ^ (a * (a - 1) / 2) *
      (σ : MvPolynomial (Fin N) R) ^ a ∈ coefficientGrading R N 0 := by
    simpa using SetLike.mul_mem_graded
      (SetLike.pow_mem_graded _ ((coefficientGrading R N 0).neg_mem (SetLike.one_mem_graded _)))
      (SetLike.pow_mem_graded _ hσ)
  simpa using SetLike.mul_mem_graded hs ((isHomogeneous_topSchurCoeff R N a ha).map_mem hz)

end TauCeti.CircleAlgebra
