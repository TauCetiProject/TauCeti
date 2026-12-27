/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
-- `Matrix.GeneralLinearGroup.innerAut` describes the stabilizer of a coefficient lattice.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.RingTheory.Valuation.Integers

/-!
# Coefficient lattices and their adjoints

For `K` an algebra over `R`, `coefficientLattice` is the image of the coefficient vectors
under an invertible matrix over `K`, or equivalently the `R`-span of the columns of the matrix
(`Matrix.GeneralLinearGroup.span_range_col_eq_coefficientLattice`). For `R → K` injective it is the
translate of `TauCeti.ProjectiveLattice.standard` by the matrix
(`Matrix.GeneralLinearGroup.toSubmodule_smul_standard_eq_coefficientLattice`).
The polynomial-lattice specialization takes `R := k[X]`
and `K := RatFunc.CompletionAtInfty k`, with the algebra structure given by `RingHom.toAlgebra`
on the composite of the algebra maps through `RatFunc k`. The completion is defined in
`Mathlib.FieldTheory.RatFunc.Valuation`; see `TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic`
for the place at infinity underlying this completion.

The `adjointCoefficientLattice` uses `Matrix.GeneralLinearGroup.inverseTranspose`. Both lattice
formulas are invariant under right multiplication by an invertible coefficient matrix; for `R → K`
injective, two matrices have the same `coefficientLattice` only if they differ by such a factor
(`Matrix.GeneralLinearGroup.coefficientLattice_eq_coefficientLattice_iff`). Moreover,
applying the adjoint formula twice recovers the original lattice. Left multiplication by `A`
carries `coefficientLattice M` to `coefficientLattice (A * M)`
(`Matrix.GeneralLinearGroup.coefficientLattice_mul_left`). The vectors of a coefficient lattice do
not depend on the choice of a ring of integers `R` of a valuation of `K`
(`Matrix.GeneralLinearGroup.coe_coefficientLattice_integer`).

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

/-- The coefficient lattice of `M` is spanned over `R` by the columns of `M`. -/
theorem span_range_col_eq_coefficientLattice (M : GL n K) :
    Submodule.span R (Set.range (M : Matrix n n K).col) = coefficientLattice M := by
  ext v
  rw [← Fintype.range_linearCombination, LinearMap.mem_range, mem_coefficientLattice_iff]
  exact exists_congr fun x => by rw [linearCombination_col_eq_mulVec, Function.comp_def]

/-- The coefficient lattice of `M` is spanned over `R` by the translate `M • Pi.basisFun K n` of the
standard basis. -/
theorem span_range_smul_basisFun_eq_coefficientLattice (M : GL n K) :
    Submodule.span R (Set.range (M • Pi.basisFun K n)) = coefficientLattice M := by
  rw [coe_smul_basisFun, span_range_col_eq_coefficientLattice]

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
  rw [← span_range_col_eq_coefficientLattice, ← span_range_col_eq_coefficientLattice]
  simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply]
    using Matrix.span_col_mul_map_algebraMap M.val γ

/-- Left multiplication by `A` carries the coefficient lattice of `M` to that of `A * M`. -/
theorem coefficientLattice_mul_left (A M : GL n K) :
    coefficientLattice (R := R) (A * M) =
      (coefficientLattice M).map (((A : Matrix n n K).mulVecLin).restrictScalars R) := by
  ext v
  simp only [mem_coefficientLattice_iff, Submodule.mem_map, LinearMap.coe_restrictScalars,
    Matrix.mulVecLin_apply, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact ⟨fun ⟨x, hx⟩ => ⟨_, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, hx⟩, hv⟩ => ⟨x, hx ▸ hv⟩⟩

/-- If `R → K` is injective, the coefficient lattice of `M` is the image of the standard lattice
under `M`. -/
theorem toSubmodule_smul_standard_eq_coefficientLattice {R K : Type*} [CommRing R]
    [CommRing K] [Algebra R K] [FaithfulSMul R K] (M : GL n K) :
    (M • TauCeti.ProjectiveLattice.standard R K n).toSubmodule = coefficientLattice M := by
  have hmap : (Algebra.linearMap R K).compLeft n = Pi.algebraMap n R K :=
    LinearMap.ext fun x => funext fun i => by simp [Pi.algebraMap]
  rw [TauCeti.ProjectiveLattice.toSubmodule_GL_smul, TauCeti.ProjectiveLattice.toSubmodule_standard,
    ← LinearMap.range_comp, hmap, coefficientLattice]

/-- If `R → K` is injective, two invertible matrices over `K` have the same coefficient lattice
exactly when they lie in the same left coset of the image of `GL n R`. -/
theorem coefficientLattice_eq_coefficientLattice_iff {R K : Type*} [CommRing R]
    [CommRing K] [Algebra R K] [FaithfulSMul R K] {M N : GL n K} :
    (coefficientLattice M : Submodule R (n → K)) = coefficientLattice N ↔
      M⁻¹ * N ∈ (GeneralLinearGroup.map (algebraMap R K)).range := by
  rw [← TauCeti.ProjectiveLattice.smul_standard_eq_smul_standard_iff,
    ← TauCeti.ProjectiveLattice.toSubmodule_injective.eq_iff,
    toSubmodule_smul_standard_eq_coefficientLattice,
    toSubmodule_smul_standard_eq_coefficientLattice]

section Integers

variable {R K Γ₀ : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}

/-- The coefficient lattices of `M` over the integer subring of a valuation `v` and over any other
ring of integers of `v` have the same vectors. -/
theorem coe_coefficientLattice_integer (hv : v.Integers R) (M : GL n K) :
    ((coefficientLattice M : Submodule v.integer (n → K)) : Set (n → K)) =
      (coefficientLattice M : Submodule R (n → K)) := by
  ext x
  simp only [SetLike.mem_coe, mem_coefficientLattice_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨hv.equivInteger.symm ∘ y, hy ▸ congrArg _ (funext fun i ↦ ?_)⟩,
    fun ⟨y, hy⟩ ↦ ⟨hv.equivInteger ∘ y, hy ▸ congrArg _ (funext fun i ↦ ?_)⟩⟩
  · exact hv.algebraMap_equivInteger_symm_apply _
  · exact hv.coe_equivInteger_apply _

/-- The translate by `M` of the standard lattice over a ring of integers `R` of a valuation `v` has
the same vectors as the coefficient lattice of `M` over the integer subring of `v`. -/
theorem coe_smul_standard_eq_coefficientLattice_integer [FaithfulSMul R K] (hv : v.Integers R)
    (M : GL n K) :
    ((M • TauCeti.ProjectiveLattice.standard R K n : TauCeti.ProjectiveLattice R K (n → K)) :
      Set (n → K)) = (coefficientLattice M : Submodule v.integer (n → K)) := by
  rw [coe_coefficientLattice_integer hv, ← toSubmodule_smul_standard_eq_coefficientLattice,
    TauCeti.ProjectiveLattice.coe_toSubmodule]

/-- The integral matrices over the integer subring of a valuation `v` and over any other ring of
integers of `v` form the same subgroup of `GL n K`. -/
theorem range_map_algebraMap_integer (hv : v.Integers R) :
    (GeneralLinearGroup.map (n := n) (algebraMap v.integer K)).range =
      (GeneralLinearGroup.map (algebraMap R K)).range := by
  have hmap : GeneralLinearGroup.map (n := n) (algebraMap R K) =
      (GeneralLinearGroup.map (algebraMap v.integer K)).comp
        (GeneralLinearGroup.mapEquiv n hv.equivInteger).toMonoidHom := by
    ext g i j
    exact (hv.coe_equivInteger_apply _).symm
  rw [eq_comm, hmap, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (MulEquiv.surjective _),
    ← MonoidHom.range_eq_map]

end Integers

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
  simp only [← coefficientLattice_inverseTranspose, map_mul, ← RingHom.map_inverseTranspose]
  exact coefficientLattice_mul (inverseTranspose M) (inverseTranspose γ)

/-- Taking the adjoint of the lattice represented by the inverse transpose of `M` recovers
`coefficientLattice M`. -/
@[simp]
theorem adjointCoefficientLattice_inverseTranspose (M : GL n K) :
    adjointCoefficientLattice (R := R) (inverseTranspose M) = coefficientLattice M := by
  rw [← coefficientLattice_inverseTranspose, inverseTranspose_inverseTranspose]

end Matrix.GeneralLinearGroup
