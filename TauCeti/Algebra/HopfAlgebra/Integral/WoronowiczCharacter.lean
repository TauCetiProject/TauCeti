/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.ModularAutomorphism
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import Mathlib.Algebra.Star.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.HopfAlgebra.Integral.CompactType
import TauCeti.Analysis.Matrix.PosDef.UnitaryDiagonal
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.End.DiagonalAction
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The Woronowicz characters of an algebraic Haar functional

Let `h` be an algebraic Haar functional (`TauCeti.AlgebraicHaar`) on a complex Hopf star algebra
`A`, with modular automorphism `θ` (`TauCeti.AlgebraicHaar.modularAut`), and write `S` for the
antipode and `ε` for the counit of `A`. This file constructs the Woronowicz characters
`f_z : A →ₐ[ℂ] ℂ` of `h`, one for every complex number `z`
(`TauCeti.AlgebraicHaar.woronowiczCharacter`), and proves their laws.

Let `u` be the coefficient matrix of a simple comodule in a basis where `u` is unitary, and let
`F` be the transpose of the normalized unitarizing matrix `Ft` of weighted Schur orthogonality,
which is positive definite. Then `f_z (u) = F ^ z`, the `z`-th power of `F`: if `F = U * D * Uᴴ`
with `U` unitary and `D` diagonal, then `f_z (u) = U * D ^ z * Uᴴ`
(`TauCeti.AlgebraicHaar.map_woronowiczCharacter_coefficientMatrix`). In particular `f_1 (u) = F`.

The characters form a one-parameter family under convolution, `f_0 = ε` and
`f_(z + w) = f_z * f_w`; they satisfy `f_z ∘ S = f_(-z)` and `f_z (a⋆) = conj (f_(-conj z) (a))`;
and they implement the modular automorphism and the square of the antipode:
`θ (a) = ∑ f_1 (a₍₁₎) a₍₂₎ f_1 (a₍₃₎)` and `S² (a) = ∑ f_1 (a₍₁₎) a₍₂₎ f_(-1) (a₍₃₎)`.

## The construction

The algebra automorphism `θ ∘ S²` acts on a unitary coefficient matrix `u` of a simple comodule by
left multiplication with `F²`, because `θ (u) = F u F` and `S² (u) F = F u`. So if
`F = U * D * Uᴴ`, the entries of `Uᴴ * u` are eigenvectors of `θ ∘ S²`, with eigenvalues the
squares of the diagonal entries of `D`, which are positive real numbers. Such coefficient matrices
span `A`, so `A` is the direct sum of the eigenspaces of `θ ∘ S²` for the eigenvalues `r ^ 2`, with
`r` a positive real number. The character `f_z` is `r ^ z * ε` on the eigenspace for `r ^ 2`.

As `θ ∘ S²` is an algebra automorphism, the product of eigenvectors for `r ^ 2` and `s ^ 2` is an
eigenvector for `(r * s) ^ 2`, and `(r * s) ^ z = r ^ z * s ^ z` for positive real numbers. This
makes every `f_z` multiplicative, and the definition involves no choice of basis.

## Main declarations

* `TauCeti.AlgebraicHaar.woronowiczCharacter`: the Woronowicz character `f_z`, characterized by
  `TauCeti.AlgebraicHaar.woronowiczCharacter_apply_of_modularAut_antipode_antipode_eq` and
  `TauCeti.AlgebraicHaar.eq_woronowiczCharacter`.
* `TauCeti.AlgebraicHaar.map_woronowiczCharacter_coefficientMatrix` and
  `TauCeti.AlgebraicHaar.map_woronowiczCharacter_one_coefficientMatrix`: `f_z (u) = F ^ z` and
  `f_1 (u) = F` on a unitary coefficient matrix `u` of a simple comodule.
* `TauCeti.AlgebraicHaar.woronowiczCharacter_zero` and
  `TauCeti.AlgebraicHaar.toConv_woronowiczCharacter_add`: `f_0 = ε` and `f_(z + w) = f_z * f_w`.
* `TauCeti.AlgebraicHaar.toConv_woronowiczCharacter_zero` and
  `TauCeti.AlgebraicHaar.toConv_woronowiczCharacter_neg`: `f_0` is the unit and `f_(-z)` is the
  inverse of `f_z` in the convolution monoid of characters of `A`.
* `TauCeti.AlgebraicHaar.woronowiczCharacter_antipode`: `f_z ∘ S = f_(-z)`.
* `TauCeti.AlgebraicHaar.woronowiczCharacter_star`: `f_z (a⋆) = conj (f_(-conj z) (a))`.
* `TauCeti.AlgebraicHaar.toConv_modularAut`: `θ` is the two-sided convolution of the identity
  with `f_1`.
* `TauCeti.AlgebraicHaar.toConv_antipode_comp_antipode`: `S²` is the convolution of the identity
  with `f_1` on the left and `f_(-1)` on the right.

## References

* S. L. Woronowicz, *Compact matrix pseudogroups*, Comm. Math. Phys. 111 (1987), 613–665.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, SMF,
  2013, Definition 1.7.1 and Theorem 1.7.3.
* T. Timmermann, *An Invitation to Quantum Groups and Duality*, EMS, 2008, Theorem 3.2.19.
-/

public section

open Module Matrix WithConv
open scoped ComplexOrder

namespace TauCeti

open Comodule

universe u

variable {A : Type u} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A] [StarCoalgebra ℂ A]

namespace AlgebraicHaar

variable (h : AlgebraicHaar A)

/-- The composite `θ ∘ S²` of the modular automorphism with the square of the antipode. On a
unitary coefficient matrix `u` of a simple comodule it is left multiplication by `F²`. -/
private noncomputable def scalingMap : Module.End ℂ A :=
  h.modularAut.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ

private theorem scalingMap_apply (a : A) :
    h.scalingMap a = h.modularAut (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a)) := (rfl)

/-- The eigenspace of `θ ∘ S²` for the eigenvalue `r ^ 2`, for a positive real number `r`. -/
private noncomputable def weightSpace (r : Set.Ioi (0 : ℝ)) : Submodule ℂ A :=
  Module.End.eigenspace h.scalingMap (((r : ℝ) : ℂ) ^ 2)

private theorem mem_weightSpace_iff {r : Set.Ioi (0 : ℝ)} {a : A} :
    a ∈ h.weightSpace r ↔ h.scalingMap a = ((r : ℝ) : ℂ) ^ 2 • a :=
  Module.End.mem_eigenspace_iff

private theorem iSupIndep_weightSpace : iSupIndep h.weightSpace :=
  (Module.End.eigenspaces_iSupIndep h.scalingMap).comp fun r s hrs ↦ Subtype.ext <|
    (pow_left_inj₀ r.property.le s.property.le two_ne_zero).mp (by exact_mod_cast hrs)

section CoefficientMatrix

variable {M ι : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ A M]
  [Fintype ι] [DecidableEq ι]

omit [StarCoalgebra ℂ A] in
/-- The transpose of the normalized unitarizing matrix is `U * D * Uᴴ` with `U` unitary and `D`
diagonal with positive real entries. This is `Matrix.PosDef.exists_unitary_diagonal` with the
coercion `ℝ → ℂ` written as `Complex.ofReal`. -/
private theorem exists_transpose_unitarizingMatrix_eq (b : Basis ι ℂ M) :
    ∃ (U : Matrix ι ι ℂ) (d : ι → ℝ), U ∈ unitary (Matrix ι ι ℂ) ∧ (∀ i, 0 < d i) ∧
      (unitarizingMatrix h.toLinearMap b)ᵀ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    (h.posDef_unitarizingMatrix b).transpose.exists_unitary_diagonal

omit [StarCoalgebra ℂ A] in
/-- If the transpose of the normalized unitarizing matrix is `U * D * Uᴴ` with `D` real diagonal,
then the entries of `D` are positive. This is
`Matrix.PosDef.pos_of_eq_mul_diagonal_mul_conjTranspose` with the coercion `ℝ → ℂ` written as
`Complex.ofReal`. -/
private theorem pos_of_transpose_unitarizingMatrix_eq (b : Basis ι ℂ M) {U : Matrix ι ι ℂ}
    {d : ι → ℝ}
    (hF : (unitarizingMatrix h.toLinearMap b)ᵀ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) (i : ι) :
    0 < d i :=
  (h.posDef_unitarizingMatrix b).transpose.pos_of_eq_mul_diagonal_mul_conjTranspose (U := U)
    (d := d) (by simpa only [RCLike.ofReal_eq_complex_ofReal] using hF) i

variable [IsSimpleOrder (Subcomodule ℂ A M)]

/-- On a unitary coefficient matrix `u` of a simple comodule, `θ ∘ S²` is left multiplication by
`F * F`, where `F` is the transpose of the normalized unitarizing matrix. -/
private theorem map_scalingMap_coefficientMatrix (b : Basis ι ℂ M)
    (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    (coefficientMatrix (C := A) b).map h.scalingMap =
      ((unitarizingMatrix h.toLinearMap b)ᵀ * (unitarizingMatrix h.toLinearMap b)ᵀ).map
        (algebraMap ℂ A) * coefficientMatrix (C := A) b := by
  set u := coefficientMatrix (C := A) b with hu_def
  set F := (unitarizingMatrix h.toLinearMap b)ᵀ with hF_def
  -- `S² u * F = F * u` and `θ u = F * u * F`.
  have hS := b.map_antipode_map_antipode_mul_transpose_of_conjTranspose_map_star_mul_mul_eq hu
    (conjTranspose_map_star_mul_unitarizingMatrix_mul h.isRightInvariantIntegral b hu)
  have hθ := h.map_modularAut_coefficientMatrix b hu
  rw [← hu_def, ← hF_def] at hS hθ
  have key : u.map h.scalingMap * F.map (algebraMap ℂ A) =
      (F * F).map (algebraMap ℂ A) * u * F.map (algebraMap ℂ A) := by
    have hone : (1 : Matrix ι ι ℂ).map (algebraMap ℂ A) = 1 := by simp
    have h2 := Matrix.map_map_algebraMap_mul_mul_map_algebraMap h.modularAut
      (1 : Matrix ι ι ℂ) ((u.map (HopfAlgebra.antipode ℂ)).map (HopfAlgebra.antipode ℂ)) F
    have h3 := Matrix.map_map_algebraMap_mul_mul_map_algebraMap h.modularAut
      F u (1 : Matrix ι ι ℂ)
    simp only [hone, Matrix.one_mul, Matrix.mul_one] at h2 h3
    have h4 : u.map h.scalingMap =
        ((u.map (HopfAlgebra.antipode ℂ)).map (HopfAlgebra.antipode ℂ)).map h.modularAut := by
      ext i j
      simp only [Matrix.map_apply, scalingMap_apply]
    -- `θ (S² u) * F = θ (S² u * F) = θ (F * u)`.
    rw [h4, ← h2, hS]
    -- `θ (F * u) = F * θ u = F * (F * u * F)`.
    rw [h3, hθ, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  exact ((h.posDef_unitarizingMatrix b).transpose.isUnit.map
    (algebraMap ℂ A).mapMatrix).mul_right_cancel key

/-- The entries of `Uᴴ * u` are eigenvectors of `θ ∘ S²`, where `F = U * D * Uᴴ` diagonalizes the
weight `F`: the entry `(i, j)` has eigenvalue `(d i) ^ 2`. -/
private theorem scalingMap_conjTranspose_mul_coefficientMatrix (b : Basis ι ℂ M)
    (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) {d : ι → ℝ}
    (hF : (unitarizingMatrix h.toLinearMap b)ᵀ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) (i j : ι) :
    h.scalingMap ((Uᴴ.map (algebraMap ℂ A) * coefficientMatrix (C := A) b) i j) =
      (d i : ℂ) ^ 2 • (Uᴴ.map (algebraMap ℂ A) * coefficientMatrix (C := A) b) i j := by
  set u := coefficientMatrix (C := A) b
  set D : Matrix ι ι ℂ := diagonal fun i ↦ (d i : ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitary_iff_conjTranspose.mp hU).1
  have hone : (1 : Matrix ι ι ℂ).map (algebraMap ℂ A) = 1 := by simp
  have h1 := Matrix.map_map_algebraMap_mul_mul_map_algebraMap h.scalingMap Uᴴ u
    (1 : Matrix ι ι ℂ)
  simp only [hone, Matrix.mul_one] at h1
  have h2 : Uᴴ * (U * D * Uᴴ * (U * D * Uᴴ)) = D * D * Uᴴ := by
    calc Uᴴ * (U * D * Uᴴ * (U * D * Uᴴ))
        = (Uᴴ * U) * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = D * D * Uᴴ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have h3 : (Uᴴ.map (algebraMap ℂ A) * u).map h.scalingMap =
      (D * D).map (algebraMap ℂ A) * (Uᴴ.map (algebraMap ℂ A) * u) := by
    -- Pull `Uᴴ` out of `θ ∘ S²` and use `θ (S² u) = F * F * u` with `F = U * D * Uᴴ`.
    rw [h1, h.map_scalingMap_coefficientMatrix b hu, hF]
    -- Collect the scalar matrices into `Uᴴ * (F * F)`, which is `D * D * Uᴴ` by `h2`.
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, h2, Matrix.map_mul, Matrix.mul_assoc]
  have h4 := congrFun (congrFun h3 i) j
  rw [Matrix.map_apply] at h4
  -- `D * D` is diagonal with entries `d i * d i`.
  rw [h4, Matrix.diagonal_mul_diagonal, Matrix.diagonal_map (map_zero _)]
  -- A diagonal matrix multiplies row `i` by its entry `i`.
  rw [Matrix.diagonal_mul, Algebra.smul_def, pow_two]

/-- The entries of a unitary coefficient matrix of a simple comodule lie in the span of the
eigenvectors of `θ ∘ S²` with positive eigenvalues. -/
private theorem coefficientMatrix_mem_iSup_weightSpace (b : Basis ι ℂ M)
    (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) (i j : ι) :
    coefficientMatrix (C := A) b i j ∈ ⨆ r, h.weightSpace r := by
  obtain ⟨U, d, hU, hd, hF⟩ := h.exists_transpose_unitarizingMatrix_eq b
  rw [← Matrix.map_mul_map_mul_of_mul_eq_one (algebraMap ℂ A)
    (Matrix.mem_unitary_iff_conjTranspose.mp hU).2 (coefficientMatrix (C := A) b),
    Matrix.mul_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [Matrix.map_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ <| Submodule.mem_iSup_of_mem ⟨d k, hd k⟩ <|
    h.mem_weightSpace_iff.mpr (h.scalingMap_conjTranspose_mul_coefficientMatrix b hu hU hF k j)

end CoefficientMatrix

private theorem iSup_weightSpace : ⨆ r, h.weightSpace r = ⊤ := by
  have key : (⨆ r, h.weightSpace r).mkQ = 0 := h.linearMap_ext fun M _ _ _ _ b hb i j ↦ by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h.coefficientMatrix_mem_iSup_weightSpace b hb i j
  rw [← Submodule.ker_mkQ (⨆ r, h.weightSpace r), key, LinearMap.ker_zero]

private theorem isInternal_weightSpace : DirectSum.IsInternal h.weightSpace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.iSupIndep_weightSpace
    h.iSup_weightSpace

/-- The Woronowicz character `f_z` as a linear functional: on the eigenspace of `θ ∘ S²` for the
eigenvalue `r ^ 2` it is `r ^ z` times the counit. -/
private noncomputable def woronowiczFunctional (z : ℂ) : A →ₗ[ℂ] ℂ :=
  Coalgebra.counit ∘ₗ h.isInternal_weightSpace.diagonalAlgHom fun r ↦ ((r : ℝ) : ℂ) ^ z

private theorem woronowiczFunctional_apply_of_mem (z : ℂ) {r : Set.Ioi (0 : ℝ)} {a : A}
    (ha : a ∈ h.weightSpace r) :
    h.woronowiczFunctional z a = ((r : ℝ) : ℂ) ^ z * Coalgebra.counit (R := ℂ) a := by
  simp [woronowiczFunctional, h.isInternal_weightSpace.diagonalAlgHom_apply_of_mem _ ha]

private theorem one_mem_weightSpace : (1 : A) ∈ h.weightSpace ⟨1, one_pos⟩ :=
  h.mem_weightSpace_iff.mpr <| by simp [scalingMap_apply]

private theorem mul_mem_weightSpace {r s : Set.Ioi (0 : ℝ)} {a b : A} (ha : a ∈ h.weightSpace r)
    (hb : b ∈ h.weightSpace s) :
    a * b ∈ h.weightSpace ⟨r * s, mul_pos r.property s.property⟩ := by
  rw [mem_weightSpace_iff] at ha hb ⊢
  have hmul : h.scalingMap (a * b) = h.scalingMap a * h.scalingMap b := by
    simp [scalingMap_apply, HopfAlgebra.antipode_mul_antidistrib]
  rw [hmul, ha, hb, smul_mul_smul_comm]
  push_cast
  rw [mul_pow]

private theorem woronowiczFunctional_one (z : ℂ) : h.woronowiczFunctional z 1 = 1 := by
  simp [h.woronowiczFunctional_apply_of_mem z h.one_mem_weightSpace]

private theorem woronowiczFunctional_mul (z : ℂ) (a b : A) :
    h.woronowiczFunctional z (a * b) = h.woronowiczFunctional z a * h.woronowiczFunctional z b := by
  induction a using h.isInternal_weightSpace.induction with
  | zero => simp
  | add a a' ha ha' => simp [add_mul, ha, ha']
  | mem r a ha =>
    induction b using h.isInternal_weightSpace.induction with
    | zero => simp
    | add b b' hb hb' => simp [mul_add, hb, hb']
    | mem s b hb =>
      rw [h.woronowiczFunctional_apply_of_mem z (h.mul_mem_weightSpace ha hb),
        h.woronowiczFunctional_apply_of_mem z ha, h.woronowiczFunctional_apply_of_mem z hb,
        Bialgebra.counit_mul]
      push_cast
      rw [Complex.ofReal_mul_cpow r.property.le]
      ring

/-- The **Woronowicz character** `f_z` of an algebraic Haar functional `h`, for a complex number
`z`. It is the character of `A` which, on an eigenvector `a` of `θ ∘ S²` with eigenvalue `r ^ 2`
for a positive real number `r`, takes the value `r ^ z * ε a`
(`TauCeti.AlgebraicHaar.woronowiczCharacter_apply_of_modularAut_antipode_antipode_eq`); here `θ` is
the modular automorphism of `h`, `S` the antipode and `ε` the counit. Such eigenvectors span `A`,
so this determines `f_z` (`TauCeti.AlgebraicHaar.eq_woronowiczCharacter`).

On a unitary coefficient matrix `u` of a simple comodule, `f_z` is the `z`-th power of the positive
definite weight `F` of weighted Schur orthogonality
(`TauCeti.AlgebraicHaar.map_woronowiczCharacter_coefficientMatrix`). -/
noncomputable def woronowiczCharacter (z : ℂ) : A →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap (h.woronowiczFunctional z) (h.woronowiczFunctional_one z)
    (h.woronowiczFunctional_mul z)

/-- The value of the Woronowicz character `f_z` on an eigenvector of `θ ∘ S²` with eigenvalue
`r ^ 2`, for a positive real number `r`, is `r ^ z` times the counit. -/
theorem woronowiczCharacter_apply_of_modularAut_antipode_antipode_eq (z : ℂ) {r : ℝ} (hr : 0 < r)
    {a : A} (ha : h.modularAut (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a)) =
      (r : ℂ) ^ 2 • a) :
    h.woronowiczCharacter z a = (r : ℂ) ^ z * Coalgebra.counit (R := ℂ) a :=
  h.woronowiczFunctional_apply_of_mem z (r := ⟨r, hr⟩) (h.mem_weightSpace_iff.mpr ha)

/-- **Uniqueness of the Woronowicz character.** A linear functional which takes the value
`r ^ z * ε a` on every eigenvector `a` of `θ ∘ S²` with eigenvalue `r ^ 2`, for every positive
real number `r`, is the Woronowicz character `f_z`. -/
theorem eq_woronowiczCharacter {z : ℂ} {φ : A →ₗ[ℂ] ℂ}
    (hφ : ∀ r : ℝ, 0 < r → ∀ a : A,
      h.modularAut (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a)) = (r : ℂ) ^ 2 • a →
        φ a = (r : ℂ) ^ z * Coalgebra.counit (R := ℂ) a) :
    φ = (h.woronowiczCharacter z).toLinearMap :=
  Submodule.hom_ext_of_iSup_eq_top h.iSup_weightSpace fun r a ha ↦ by
    have ha' := h.mem_weightSpace_iff.mp ha
    rw [hφ r r.property a ha', AlgHom.toLinearMap_apply,
      h.woronowiczCharacter_apply_of_modularAut_antipode_antipode_eq z r.property ha']

/-- The Woronowicz character `f_0` is the counit. -/
@[simp]
theorem woronowiczCharacter_zero : h.woronowiczCharacter 0 = Bialgebra.counitAlgHom ℂ A :=
  AlgHom.toLinearMap_injective
    (h.eq_woronowiczCharacter (z := 0) (φ := (Bialgebra.counitAlgHom ℂ A).toLinearMap)
      fun r _ a _ ↦ by simp).symm

section CoefficientMatrix

variable {M ι : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ A M]
  [IsSimpleOrder (Subcomodule ℂ A M)] [Fintype ι] [DecidableEq ι]

/-- **Woronowicz characters on a unitary coefficient matrix.** Let `u` be the coefficient matrix of
a simple comodule in a basis where it is unitary, and let `F`, the transpose of the normalized
unitarizing matrix of weighted Schur orthogonality, be diagonalized as `F = U * D * Uᴴ` with `U`
unitary and `D` diagonal with real entries `d i`, which are then positive. Then
`f_z (u) = U * D ^ z * Uᴴ`, where `D ^ z` is the diagonal matrix with entries `(d i) ^ z`: the
Woronowicz character `f_z` is the `z`-th power of the positive definite matrix `F`. -/
theorem map_woronowiczCharacter_coefficientMatrix (z : ℂ) (b : Basis ι ℂ M)
    (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) {d : ι → ℝ}
    (hF : (unitarizingMatrix h.toLinearMap b)ᵀ = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) :
    (coefficientMatrix (C := A) b).map (h.woronowiczCharacter z) =
      U * diagonal (fun i ↦ (d i : ℂ) ^ z) * Uᴴ := by
  set u := coefficientMatrix (C := A) b
  -- The entries of `w = Uᴴ * u` are eigenvectors of `θ ∘ S²`, and `ε (w) = Uᴴ`.
  have hw (k j : ι) : h.woronowiczCharacter z ((Uᴴ.map (algebraMap ℂ A) * u) k j) =
      (d k : ℂ) ^ z * Uᴴ k j := by
    rw [h.woronowiczCharacter_apply_of_modularAut_antipode_antipode_eq z
      (h.pos_of_transpose_unitarizingMatrix_eq b hF k)
      (h.scalingMap_conjTranspose_mul_coefficientMatrix b hu hU hF k j)]
    congr 1
    simp [Matrix.mul_apply, ← Algebra.smul_def]
  ext i j
  rw [Matrix.map_apply]
  conv_lhs => rw [← Matrix.map_mul_map_mul_of_mul_eq_one (algebraMap ℂ A)
    (Matrix.mem_unitary_iff_conjTranspose.mp hU).2 u]
  -- Both sides are sums over `k`: on the left of `f_z (U i k • w k j)`.
  rw [Matrix.mul_apply, map_sum, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- The scalar `U i k` comes out of `f_z`, and `hw` evaluates `f_z (w k j)`.
  rw [Matrix.map_apply, ← Algebra.smul_def, map_smul, hw]
  rw [Matrix.diagonal_mul, smul_eq_mul]

/-- On a unitary coefficient matrix of a simple comodule, `f_(z + w) = f_z * f_w`. -/
private theorem map_woronowiczCharacter_add_coefficientMatrix (z w : ℂ) (b : Basis ι ℂ M)
    (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    (coefficientMatrix (C := A) b).map (h.woronowiczCharacter (z + w)) =
      (coefficientMatrix (C := A) b).map (h.woronowiczCharacter z) *
        (coefficientMatrix (C := A) b).map (h.woronowiczCharacter w) := by
  obtain ⟨U, d, hU, hd, hF⟩ := h.exists_transpose_unitarizingMatrix_eq b
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitary_iff_conjTranspose.mp hU).1
  have hpow : (fun i ↦ (d i : ℂ) ^ (z + w)) = fun i ↦ (d i : ℂ) ^ z * (d i : ℂ) ^ w :=
    funext fun i ↦ Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hd i).ne')
  -- All three matrices in the form `U * D ^ _ * Uᴴ`.
  rw [h.map_woronowiczCharacter_coefficientMatrix _ b hu hU hF,
    h.map_woronowiczCharacter_coefficientMatrix z b hu hU hF,
    h.map_woronowiczCharacter_coefficientMatrix w b hu hU hF]
  -- `D ^ (z + w) = D ^ z * D ^ w`; the inner `Uᴴ * U` on the right cancels.
  rw [hpow, ← Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]

/-- On a unitary coefficient matrix `u` of a simple comodule, `f_(conj z) (u)ᴴ = f_z (u)`. -/
private theorem conjTranspose_map_woronowiczCharacter_star_coefficientMatrix (z : ℂ)
    (b : Basis ι ℂ M) (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    ((coefficientMatrix (C := A) b).map (h.woronowiczCharacter (star z)))ᴴ =
      (coefficientMatrix (C := A) b).map (h.woronowiczCharacter z) := by
  obtain ⟨U, d, hU, hd, hF⟩ := h.exists_transpose_unitarizingMatrix_eq b
  have hpow : star (fun i ↦ (d i : ℂ) ^ star z) = fun i ↦ (d i : ℂ) ^ z :=
    funext fun i ↦ by simpa using (ofReal_cpow_conj (hd i).le (star z)).symm
  -- Both sides in the form `U * D ^ _ * Uᴴ`.
  rw [h.map_woronowiczCharacter_coefficientMatrix _ b hu hU hF,
    h.map_woronowiczCharacter_coefficientMatrix z b hu hU hF]
  -- The adjoint of `U * D ^ (conj z) * Uᴴ` is `U * (D ^ (conj z))ᴴ * Uᴴ`.
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- The adjoint of the diagonal matrix `D ^ (conj z)` is `D ^ z` (`hpow`).
  rw [Matrix.diagonal_conjTranspose, hpow, Matrix.mul_assoc]

/-- **The Woronowicz character `f_1` on a unitary coefficient matrix.** If `u` is the coefficient
matrix of a simple comodule in a basis where it is unitary, then `f_1 (u) = F`, the transpose of
the normalized unitarizing matrix of weighted Schur orthogonality. -/
theorem map_woronowiczCharacter_one_coefficientMatrix (b : Basis ι ℂ M)
    (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    (coefficientMatrix (C := A) b).map (h.woronowiczCharacter 1) =
      (unitarizingMatrix h.toLinearMap b)ᵀ := by
  obtain ⟨U, d, hU, -, hF⟩ := h.exists_transpose_unitarizingMatrix_eq b
  rw [h.map_woronowiczCharacter_coefficientMatrix 1 b hu hU hF, hF]
  simp

/-- On a unitary coefficient matrix `u` of a simple comodule, `S² (u) = F * u * f_(-1) (u)`. -/
private theorem map_antipode_antipode_coefficientMatrix (b : Basis ι ℂ M)
    (hu : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    (coefficientMatrix (C := A) b).map (HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ) =
      (unitarizingMatrix h.toLinearMap b)ᵀ.map (algebraMap ℂ A) * coefficientMatrix (C := A) b *
        ((coefficientMatrix (C := A) b).map (h.woronowiczCharacter (-1))).map (algebraMap ℂ A) := by
  set u := coefficientMatrix (C := A) b
  have hS := b.map_antipode_map_antipode_mul_transpose_of_conjTranspose_map_star_mul_mul_eq hu
    (conjTranspose_map_star_mul_unitarizingMatrix_mul h.isRightInvariantIntegral b hu)
  have hinv : (unitarizingMatrix h.toLinearMap b)ᵀ * u.map (h.woronowiczCharacter (-1)) = 1 := by
    rw [← h.map_woronowiczCharacter_one_coefficientMatrix b hu,
      ← h.map_woronowiczCharacter_add_coefficientMatrix 1 (-1) b hu, add_neg_cancel,
      woronowiczCharacter_zero]
    ext i j
    simp [counit_coefficientMatrix, Matrix.one_apply]
  calc u.map (HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ)
      = (u.map (HopfAlgebra.antipode ℂ)).map (HopfAlgebra.antipode ℂ) := by
        rw [Matrix.map_map, LinearMap.coe_comp]
    _ = (u.map (HopfAlgebra.antipode ℂ)).map (HopfAlgebra.antipode ℂ) *
          ((unitarizingMatrix h.toLinearMap b)ᵀ.map (algebraMap ℂ A) *
            (u.map (h.woronowiczCharacter (-1))).map (algebraMap ℂ A)) := by
        rw [Matrix.map_mul_map_eq_one _ (algebraMap ℂ A) hinv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hS]

end CoefficientMatrix

private theorem toConv_toLinearMap_woronowiczCharacter_add (z w : ℂ) :
    toConv (h.woronowiczCharacter (z + w)).toLinearMap =
      toConv (h.woronowiczCharacter z).toLinearMap *
        toConv (h.woronowiczCharacter w).toLinearMap := by
  refine WithConv.ext (h.linearMap_ext fun M _ _ _ _ b hb i j ↦ ?_)
  have key := h.map_woronowiczCharacter_add_coefficientMatrix z w b hb
  have hmul := map_convMul_coefficientMatrix b (toConv (h.woronowiczCharacter z).toLinearMap)
    (toConv (h.woronowiczCharacter w).toLinearMap)
  simp only [AlgHom.coe_toLinearMap] at hmul
  rw [← hmul] at key
  simpa only [Matrix.map_apply, ofConv_toConv, AlgHom.toLinearMap_apply] using
    congrFun (congrFun key i) j

/-- **The Woronowicz characters form a one-parameter family under convolution**:
`f_(z + w) = f_z * f_w` in the convolution monoid of characters of `A`. -/
theorem toConv_woronowiczCharacter_add (z w : ℂ) :
    toConv (h.woronowiczCharacter (z + w)) =
      toConv (h.woronowiczCharacter z) * toConv (h.woronowiczCharacter w) :=
  WithConv.ext <| AlgHom.toLinearMap_injective <| toConv_injective <| by
    rw [AlgHom.toLinearMap_convMul]
    exact h.toConv_toLinearMap_woronowiczCharacter_add z w

/-- `f_0` is the unit of the convolution monoid of characters of `A`. -/
theorem toConv_woronowiczCharacter_zero : toConv (h.woronowiczCharacter 0) = 1 := by
  rw [woronowiczCharacter_zero]
  exact WithConv.ext (AlgHom.ext fun x ↦ by simp)

/-- `f_(-z)` is the inverse of `f_z` in the convolution monoid of characters of `A`. -/
theorem toConv_woronowiczCharacter_neg (z : ℂ) :
    toConv (h.woronowiczCharacter (-z)) = (toConv (h.woronowiczCharacter z))⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [← h.toConv_woronowiczCharacter_add, add_neg_cancel, h.toConv_woronowiczCharacter_zero]

/-- **Woronowicz characters and the antipode**: `f_z ∘ S = f_(-z)`. -/
@[simp]
theorem woronowiczCharacter_antipode (z : ℂ) (a : A) :
    h.woronowiczCharacter z (HopfAlgebra.antipode ℂ a) = h.woronowiczCharacter (-z) a := by
  -- The convolution inverse of `f_z` is `f_z ∘ S`, and it is `f_(-z)`.
  have key := WithConv.algHom_inv_apply (toConv (h.woronowiczCharacter z)) a
  rw [← h.toConv_woronowiczCharacter_neg] at key
  -- `simp only` reduces the wrapper projections: `(toConv f).ofConv` is `f` (`ofConv_toConv`).
  simp only at key
  exact key.symm

/-- **Woronowicz characters and the involution**: `f_z (a⋆) = conj (f_(-conj z) (a))`. -/
@[simp]
theorem woronowiczCharacter_star (z : ℂ) (a : A) :
    h.woronowiczCharacter z (star a) = star (h.woronowiczCharacter (-star z) a) := by
  let g : A →ₗ[ℂ] ℂ := (star (toConv (h.woronowiczCharacter (-star z)).toLinearMap)).ofConv
  -- `g` is the intrinsic star of the linear map of `f_(-conj z)`.
  have hg_apply (a : A) : g a = star (h.woronowiczCharacter (-star z) (star a)) := by
    simp only [g, LinearMap.intrinsicStar_apply, AlgHom.toLinearMap_apply]
  have hg : g = (h.woronowiczCharacter z).toLinearMap :=
    h.linearMap_ext fun M _ _ _ _ b hb i j ↦ by
      have hstar : star (coefficientMatrix (C := A) b i j) =
          HopfAlgebra.antipode ℂ (coefficientMatrix (C := A) b j i) :=
        (antipode_coefficientMatrix_of_mem_unitary b hb j i).symm
      have hadj := congrFun (congrFun
        (h.conjTranspose_map_woronowiczCharacter_star_coefficientMatrix z b hb) i) j
      rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply] at hadj
      -- Left side: `g (u i j) = conj (f_(-conj z) (S (u j i))) = conj (f_(conj z) (u j i))`.
      rw [hg_apply, hstar, woronowiczCharacter_antipode, neg_neg]
      -- This is entry `(i, j)` of the adjoint identity `hadj`.
      rw [hadj, AlgHom.toLinearMap_apply]
  simpa [hg_apply] using (congrArg (fun φ ↦ φ (star a)) hg).symm

/-- **The modular automorphism is implemented by the Woronowicz character `f_1`**:
`θ (a) = ∑ f_1 (a₍₁₎) a₍₂₎ f_1 (a₍₃₎)`, stated as an identity in the convolution algebra of linear
endomorphisms of `A`. -/
theorem toConv_modularAut :
    toConv h.modularAut.toLinearMap =
      toConv (Algebra.linearMap ℂ A ∘ₗ (h.woronowiczCharacter 1).toLinearMap) *
        toConv LinearMap.id *
          toConv (Algebra.linearMap ℂ A ∘ₗ (h.woronowiczCharacter 1).toLinearMap) :=
  WithConv.ext <| h.linearMap_ext fun M _ _ _ _ b hb i j ↦ by
    have key := map_convMul_id_convMul_coefficientMatrix (C := A) b
      (h.woronowiczCharacter 1).toLinearMap (h.woronowiczCharacter 1).toLinearMap
    rw [AlgHom.coe_toLinearMap, h.map_woronowiczCharacter_one_coefficientMatrix b hb,
      ← h.map_modularAut_coefficientMatrix b hb] at key
    simpa only [Matrix.map_apply, ofConv_toConv, AlgEquiv.toLinearMap_apply] using
      (congrFun (congrFun key i) j).symm

/-- **The square of the antipode is implemented by the Woronowicz characters `f_1` and
`f_(-1)`**: `S² (a) = ∑ f_1 (a₍₁₎) a₍₂₎ f_(-1) (a₍₃₎)`, stated as an identity in the convolution
algebra of linear endomorphisms of `A`. -/
theorem toConv_antipode_comp_antipode :
    toConv (HopfAlgebra.antipode ℂ (A := A) ∘ₗ HopfAlgebra.antipode ℂ) =
      toConv (Algebra.linearMap ℂ A ∘ₗ (h.woronowiczCharacter 1).toLinearMap) *
        toConv LinearMap.id *
          toConv (Algebra.linearMap ℂ A ∘ₗ (h.woronowiczCharacter (-1)).toLinearMap) :=
  WithConv.ext <| h.linearMap_ext fun M _ _ _ _ b hb i j ↦ by
    have key := map_convMul_id_convMul_coefficientMatrix (C := A) b
      (h.woronowiczCharacter 1).toLinearMap (h.woronowiczCharacter (-1)).toLinearMap
    rw [AlgHom.coe_toLinearMap, AlgHom.coe_toLinearMap,
      h.map_woronowiczCharacter_one_coefficientMatrix b hb,
      ← h.map_antipode_antipode_coefficientMatrix b hb] at key
    simpa only [Matrix.map_apply, ofConv_toConv] using (congrFun (congrFun key i) j).symm

end AlgebraicHaar

end TauCeti
