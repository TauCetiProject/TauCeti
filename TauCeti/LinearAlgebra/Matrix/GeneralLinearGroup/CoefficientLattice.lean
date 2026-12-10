/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
-- `Matrix.GeneralLinearGroup.innerAut` describes the stabilizer of a coefficient lattice.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Coefficient lattices and their adjoints

For `K` an algebra over `R`, `coefficientLattice` is the image of the coefficient vectors
under an invertible matrix over `K`. The polynomial-lattice specialization takes `R := k[X]`
and `K := RatFunc.CompletionAtInfty k`, with the algebra structure given by `RingHom.toAlgebra`
on the composite of the algebra maps through `RatFunc k`. The completion is defined in
`Mathlib.FieldTheory.RatFunc.Valuation`; see `TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic`
for the place at infinity underlying this completion.

The `adjointCoefficientLattice` uses `Matrix.GeneralLinearGroup.inverseTranspose`. It is
characterized as the dual lattice with respect to the standard dot product
(`Matrix.GeneralLinearGroup.mem_adjointCoefficientLattice_iff_forall_dotProduct_mem_range`). Both
lattice formulas are invariant under right multiplication by an invertible coefficient matrix, and
applying the adjoint formula twice recovers the original lattice.

The matrices preserving `coefficientLattice g` are the conjugate `g M_n(R) g⁻¹` of the matrices
with entries in `R` (`Matrix.GeneralLinearGroup.mem_map_innerAut_bot_matrix_iff`).
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {R K n : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [Fintype n] [DecidableEq n]

/-- The `R`-submodule obtained by applying `M` to vectors from `R`. For `R := k[X]`,
this is the polynomial lattice of Browning–Sawin (2020), §6, p. 937. -/
noncomputable def coefficientLattice (M : GL n K) : Submodule R (n → K) :=
  LinearMap.range (((M : Matrix n n K).mulVecLin.restrictScalars R).comp
    (Pi.algebraMap n R K))

/-- A vector belongs to `coefficientLattice M` exactly when it is the image of a coefficient
vector under `M`. -/
@[simp]
theorem mem_coefficientLattice_iff (M : GL n K) {v : n → K} :
    v ∈ (coefficientLattice M : Submodule R (n → K)) ↔
      ∃ x : n → R, (M : Matrix n n K) *ᵥ (algebraMap R K ∘ x) = v := by
  rw [coefficientLattice]
  simp only [LinearMap.mem_range, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Pi.algebraMap,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- The adjoint lattice is the coefficient lattice of the inverse transpose of `M`. For
`R := k[X]`, this is the adjoint lattice of Browning–Sawin (2020), §6, p. 937. -/
noncomputable def adjointCoefficientLattice (M : GL n K) : Submodule R (n → K) :=
  coefficientLattice (inverseTranspose M)

/-- A vector belongs to `adjointCoefficientLattice M` exactly when it is the image of a
coefficient vector under the inverse transpose of `M`. -/
@[simp]
theorem mem_adjointCoefficientLattice_iff (M : GL n K) {v : n → K} :
    v ∈ (adjointCoefficientLattice M : Submodule R (n → K)) ↔
      ∃ x : n → R, (inverseTranspose M : Matrix n n K) *ᵥ (algebraMap R K ∘ x) = v :=
  mem_coefficientLattice_iff (inverseTranspose M)

/-- The `coefficientLattice` of the inverse transpose is the adjoint of the original
coefficient lattice. -/
@[simp]
theorem coefficientLattice_inverseTranspose (M : GL n K) :
    coefficientLattice (R := R) (inverseTranspose M) = adjointCoefficientLattice M := by
  rfl

/-- Right multiplication by an invertible coefficient matrix preserves `coefficientLattice`. -/
@[simp]
theorem coefficientLattice_mul (M : GL n K) (γ : GL n R) :
    coefficientLattice (R := R)
      (M * Units.map (MonoidHom.ofClass ((algebraMap R K).mapMatrix (m := n))) γ) =
      coefficientLattice M := by
  have hsurj : Function.Surjective (γ : Matrix n n R).mulVecLin := by
    exact ((Module.End.isUnit_iff _).mp
      (γ.isUnit.map (Matrix.mulVecModuleEnd (R := R)))).surjective
  have commute (x : n → R) :
      ((algebraMap R K).mapMatrix (γ : Matrix n n R)) *ᵥ (algebraMap R K ∘ x) =
        algebraMap R K ∘ ((γ : Matrix n n R) *ᵥ x) :=
    funext fun i ↦ ((algebraMap R K).map_mulVec (γ : Matrix n n R) x i).symm
  ext v
  simp only [mem_coefficientLattice_iff, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    ← Matrix.mulVec_mulVec, commute]
  simpa only [Matrix.mulVecLin_apply] using
    (hsurj.exists (p := fun y ↦ (M : Matrix n n K) *ᵥ (algebraMap R K ∘ y) = v)).symm

/-- Right multiplication by `Matrix.GeneralLinearGroup.map (algebraMap R K) γ` preserves
`coefficientLattice`. -/
@[simp]
theorem coefficientLattice_mul_map {R K n : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Fintype n] [DecidableEq n] (M : GL n K) (γ : GL n R) :
    coefficientLattice (R := R) (M * map (algebraMap R K) γ) = coefficientLattice M := by
  simpa only [show map (algebraMap R K) γ =
      Units.map (MonoidHom.ofClass ((algebraMap R K).mapMatrix (m := n))) γ from
        Units.ext rfl] using coefficientLattice_mul M γ

/-- **The stabilizer of a coefficient lattice.** The conjugate `g M_n(R) g⁻¹` of the matrices with
entries in `R` consists of the matrices preserving the column lattice `g Rⁿ`. -/
theorem mem_map_innerAut_bot_matrix_iff (g : GL n K) {x : Matrix n n K} :
    x ∈ (⊥ : Subalgebra R K).matrix.map
        ((innerAut g).restrictScalars R : Matrix n n K →ₐ[R] Matrix n n K) ↔
      ∀ v ∈ (coefficientLattice g : Submodule R (n → K)),
        x *ᵥ v ∈ (coefficientLattice g : Submodule R (n → K)) := by
  rw [mem_map_innerAut_iff]
  set y := (↑g⁻¹ : Matrix n n K) * x * g
  have hx : x = g * y * (↑g⁻¹ : Matrix n n K) := by simp [y, ← mul_assoc]
  simp only [mem_coefficientLattice_iff]
  constructor
  · rintro hy _ ⟨c, rfl⟩
    -- the entries of `y` come from `R`, so `y` maps `Rⁿ` into itself
    choose N hN using fun i j => Algebra.mem_bot.1 (hy i j)
    have hyc : y *ᵥ (algebraMap R K ∘ c) = algebraMap R K ∘ (Matrix.of N *ᵥ c) := by
      ext i
      rw [Function.comp_apply, (algebraMap R K).map_mulVec (Matrix.of N) c i]
      congr 2
      ext i j
      exact (hN i j).symm
    refine ⟨Matrix.of N *ᵥ c, ?_⟩
    rw [← hyc, hx, mulVec_mulVec, mulVec_mulVec, mul_assoc ((g : Matrix n n K) * y),
      Units.inv_mul, mul_one]
  · intro h i j
    -- the `j`-th column of `y` is `g⁻¹ x g eⱼ`, a vector with entries in `R`
    obtain ⟨c, hc⟩ := h _ ⟨Pi.single j 1, rfl⟩
    have hcol : y *ᵥ Pi.single j 1 = algebraMap R K ∘ c := by
      have hsingle : (algebraMap R K ∘ Pi.single j (1 : R) : n → K) = Pi.single j 1 :=
        funext fun k => by
          simpa using Pi.apply_single (fun _ => algebraMap R K) (fun _ => map_zero _) j 1 k
      rw [hsingle] at hc
      calc y *ᵥ Pi.single j 1 = (↑g⁻¹ : Matrix n n K) *ᵥ (x *ᵥ (g *ᵥ Pi.single j 1)) := by
            simp only [y, mulVec_mulVec, mul_assoc]
        _ = algebraMap R K ∘ c := by rw [← hc, mulVec_mulVec, Units.inv_mul, one_mulVec]
    have := congrFun hcol i
    rw [mulVec_single_one] at this
    exact Algebra.mem_bot.2 ⟨c i, this.symm⟩

/-- Right multiplication by an invertible coefficient matrix preserves
`adjointCoefficientLattice`. -/
@[simp]
theorem adjointCoefficientLattice_mul (M : GL n K) (γ : GL n R) :
    adjointCoefficientLattice (R := R)
      (M * Units.map (MonoidHom.ofClass ((algebraMap R K).mapMatrix (m := n))) γ) =
      adjointCoefficientLattice M := by
  simp only [← coefficientLattice_inverseTranspose, map_mul, ← map_inverseTranspose]
  exact coefficientLattice_mul (inverseTranspose M) (inverseTranspose γ)

/-- Right multiplication by `Matrix.GeneralLinearGroup.map (algebraMap R K) γ` preserves
`adjointCoefficientLattice`. -/
@[simp]
theorem adjointCoefficientLattice_mul_map {R K n : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Fintype n] [DecidableEq n] (M : GL n K) (γ : GL n R) :
    adjointCoefficientLattice (R := R) (M * map (algebraMap R K) γ) =
      adjointCoefficientLattice M := by
  simpa only [show map (algebraMap R K) γ =
      Units.map (MonoidHom.ofClass ((algebraMap R K).mapMatrix (m := n))) γ from
        Units.ext rfl] using adjointCoefficientLattice_mul M γ

/-- Taking the adjoint of the lattice represented by the inverse transpose of `M` recovers
`coefficientLattice M`. -/
@[simp]
theorem adjointCoefficientLattice_inverseTranspose (M : GL n K) :
    adjointCoefficientLattice (R := R) (inverseTranspose M) = coefficientLattice M := by
  rw [← coefficientLattice_inverseTranspose, inverseTranspose_inverseTranspose]

/-- The adjoint lattice is the dual lattice for the standard dot product: a vector `w` lies in
`adjointCoefficientLattice M` iff `w ⬝ᵥ v` lies in the image of `R` for every `v` in
`coefficientLattice M`. -/
theorem mem_adjointCoefficientLattice_iff_forall_dotProduct_mem_range (M : GL n K) {w : n → K} :
    w ∈ (adjointCoefficientLattice M : Submodule R (n → K)) ↔
      ∀ v ∈ (coefficientLattice M : Submodule R (n → K)),
        dotProduct w v ∈ Set.range (algebraMap R K) := by
  rw [mem_adjointCoefficientLattice_iff]
  constructor
  · rintro ⟨y, rfl⟩ v hv
    obtain ⟨x, rfl⟩ := (mem_coefficientLattice_iff M).mp hv
    refine ⟨dotProduct y x, ?_⟩
    rw [coe_inverseTranspose, dotProduct_mulVec, ← vecMul_transpose, transpose_transpose,
      vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
    simp [dotProduct]
  · intro hw
    have hdot (j : n) : ((M : Matrix n n K)ᵀ *ᵥ w) j ∈ Set.range (algebraMap R K) := by
      have hv : (M : Matrix n n K) *ᵥ (algebraMap R K ∘ Pi.single j (1 : R)) ∈
          (coefficientLattice M : Submodule R (n → K)) :=
        (mem_coefficientLattice_iff M).mpr ⟨Pi.single j 1, rfl⟩
      have hsingle : (algebraMap R K ∘ Pi.single j (1 : R) : n → K) = Pi.single j 1 :=
        funext fun k ↦ by
          simpa using Pi.apply_single (fun _ ↦ algebraMap R K) (fun _ ↦ map_zero _) j 1 k
      rw [hsingle] at hv
      have hmul : ((M : Matrix n n K)ᵀ *ᵥ w) j =
          dotProduct w ((M : Matrix n n K) *ᵥ Pi.single j 1) := by
        rw [dotProduct_mulVec, ← vecMul_transpose]
        simp
      rw [hmul]
      exact hw _ hv
    choose y hy using hdot
    refine ⟨y, ?_⟩
    have hy' : (M : Matrix n n K)ᵀ *ᵥ w = algebraMap R K ∘ y := funext fun j ↦ (hy j).symm
    rw [coe_inverseTranspose, ← hy', mulVec_mulVec, ← Matrix.transpose_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, one_mulVec]

end Matrix.GeneralLinearGroup
