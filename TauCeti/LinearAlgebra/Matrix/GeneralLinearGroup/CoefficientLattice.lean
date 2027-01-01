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
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.RingTheory.Valuation.Integers
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Valuation.Integer
import TauCeti.RingTheory.Valuation.Integers

/-!
# Coefficient lattices and their adjoints

For `K` an algebra over `R`, `coefficientLattice` is the image of the coefficient vectors
under an invertible matrix over `K`, or equivalently the `R`-span of the columns of the matrix
(`Matrix.GeneralLinearGroup.span_range_col_eq_coefficientLattice`). For `R → K` injective it is the
translate of `TauCeti.ProjectiveLattice.standard` by the matrix
(`Matrix.GeneralLinearGroup.toSubmodule_smul_standard_eq_coefficientLattice`). When `K` is the
localization of `R` away from `ξ`, a multiple `ξ ^ N • e` of a given basis `e` of `Kⁿ` consists of
the columns of an invertible matrix and lies in two given lattices
(`Matrix.GeneralLinearGroup.exists_col_eq_pow_smul_mem`).
The polynomial-lattice specialization takes `R := k[X]`
and `K := RatFunc.CompletionAtInfty k`, with the algebra structure through `RatFunc k` of
`TauCeti.FieldTheory.RatFunc.CompletionAtInfty`. The completion is defined in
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

The adjoint lattice is the dual lattice: it consists of the vectors whose dot product with every
vector of `coefficientLattice M` lies in `R`
(`Matrix.GeneralLinearGroup.mem_adjointCoefficientLattice_iff_forall_dotProduct_mem`), and it is
Mathlib's `LinearMap.BilinForm.dualSubmodule` for `dotProductBilin`
(`Matrix.GeneralLinearGroup.adjointCoefficientLattice_eq_dualSubmodule`), so the dual of the dual
is the original lattice. For `R → K` injective the columns of `M` form an `R`-basis
`Matrix.GeneralLinearGroup.coefficientLatticeBasis`, so `coefficientLattice M` and its adjoint are
free of rank `n`.

For a valuation `v` of `K`, a coefficient lattice meets every ball `{u | ∀ i, v (u i) ≤ γ}` in a
finite set as soon as the balls of `R` are finite
(`Matrix.GeneralLinearGroup.finite_setOf_mem_coefficientLattice_and_forall_le`), and left
multiplication by an integral invertible matrix does not change the number of lattice vectors in
a ball (`Matrix.GeneralLinearGroup.ncard_setOf_mem_coefficientLattice_map_mul_and_forall_le`).
These are the basic properties of the polynomial lattices of Browning–Sawin, *A geometric version
of the circle method*, §6, over `k[X] ⊂ k((T⁻¹))`.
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

/-- Let `K` be the localization of `R` away from `ξ`. For a `K`-basis `e` of `Kⁿ` and two lattices,
some multiple `ξ ^ N • e` of the basis lies in both lattices. It consists of the columns of an
invertible matrix. -/
theorem exists_col_eq_pow_smul_mem {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (ξ : R) [IsLocalization.Away ξ K] (e : Module.Basis n K (n → K))
    (Λ Λ' : TauCeti.ProjectiveLattice R K (n → K)) :
    ∃ (N : ℕ) (g : GL n K), (∀ i, g.val.col i = algebraMap R K ξ ^ N • e i) ∧
      ∀ i, g.val.col i ∈ Λ ∧ g.val.col i ∈ Λ' := by
  have hpow (m : ℕ) (x : n → K) : ξ ^ m • x = algebraMap R K ξ ^ m • x := by
    rw [← algebraMap_smul K, map_pow]
  have hfg := Submodule.fg_span (R := R) (Set.finite_range e)
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hfg.exists_smul_mem_of_le_span (F := K) (.powers ξ)
    (M := Λ.toSubmodule) (by simp)
  obtain ⟨_, ⟨N', rfl⟩, hN'⟩ := hfg.exists_smul_mem_of_le_span (F := K) (.powers ξ)
    (M := Λ'.toSubmodule) (by simp)
  let u : Kˣ := (IsLocalization.Away.algebraMap_isUnit (S := K) ξ).unit
  obtain ⟨g, hge⟩ := GeneralLinearGroup.smul_basisFun_surjective
    (e.unitsSMul fun _ ↦ u ^ (N + N'))
  beta_reduce at hge
  have hg (i : n) : g.val.col i = algebraMap R K ξ ^ (N + N') • e i := by
    rw [← GeneralLinearGroup.coe_smul_basisFun, hge, Module.Basis.unitsSMul_apply, Units.smul_def,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  refine ⟨N + N', g, hg, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hg, ← hpow, add_comm, pow_add, mul_smul]
    exact Λ.toSubmodule.smul_mem _ (hN _ (Submodule.subset_span ⟨i, rfl⟩))
  · rw [hg, ← hpow, pow_add, mul_smul]
    exact Λ'.toSubmodule.smul_mem _ (hN' _ (Submodule.subset_span ⟨i, rfl⟩))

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
      rw [← Pi.single_one_eq_algebraMap_comp R j] at hc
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

/-- **The adjoint lattice is the dual lattice.** A vector lies in the adjoint lattice of `M`
exactly when its dot product with every vector of `coefficientLattice M` comes from `R`. -/
theorem mem_adjointCoefficientLattice_iff_forall_dotProduct_mem (M : GL n K) {w : n → K} :
    w ∈ (adjointCoefficientLattice M : Submodule R (n → K)) ↔
      ∀ u ∈ (coefficientLattice M : Submodule R (n → K)),
        w ⬝ᵥ u ∈ Set.range (algebraMap R K) := by
  simp only [mem_adjointCoefficientLattice_iff, mem_coefficientLattice_iff, coe_inverseTranspose,
    forall_exists_index, forall_apply_eq_imp_iff, Set.mem_range]
  constructor
  · rintro ⟨c, rfl⟩ x
    refine ⟨c ⬝ᵥ x, ?_⟩
    rw [RingHom.map_dotProduct, mulVec_transpose, dotProduct_mulVec, vecMul_vecMul, Units.inv_mul,
      vecMul_one]
  · intro h
    choose c hc using fun j ↦ h (Pi.single j 1)
    have hc' : algebraMap R K ∘ c = (M : Matrix n n K)ᵀ *ᵥ w := by
      ext j
      rw [Function.comp_apply, hc, mulVec_transpose, dotProduct_mulVec,
        ← Pi.single_one_eq_algebraMap_comp R j, dotProduct_single, mul_one]
    refine ⟨c, ?_⟩
    rw [hc', mulVec_mulVec, ← transpose_mul, Units.mul_inv, transpose_one, one_mulVec]

section Field

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The adjoint lattice of `M` is the dual of `coefficientLattice M` for the dot product. -/
theorem adjointCoefficientLattice_eq_dualSubmodule (M : GL n K) :
    (adjointCoefficientLattice M : Submodule R (n → K)) =
      LinearMap.BilinForm.dualSubmodule (dotProductBilin K K) (coefficientLattice M) := by
  ext w
  rw [mem_adjointCoefficientLattice_iff_forall_dotProduct_mem,
    LinearMap.BilinForm.mem_dualSubmodule]
  simp only [dotProductBilin_apply_apply, Submodule.mem_one, Set.mem_range]

/-- The dual of the dual of `coefficientLattice M` for the dot product is `coefficientLattice M`.
-/
theorem dualSubmodule_dualSubmodule_coefficientLattice (M : GL n K) :
    LinearMap.BilinForm.dualSubmodule (dotProductBilin K K)
        (LinearMap.BilinForm.dualSubmodule (dotProductBilin K K)
          (coefficientLattice M : Submodule R (n → K))) =
      coefficientLattice M := by
  rw [← adjointCoefficientLattice_eq_dualSubmodule, ← coefficientLattice_inverseTranspose,
    ← adjointCoefficientLattice_eq_dualSubmodule, adjointCoefficientLattice_inverseTranspose]

end Field

section Basis

variable [FaithfulSMul R K]

/-- If `R → K` is injective, the columns of `M` form an `R`-basis of `coefficientLattice M`. -/
noncomputable def coefficientLatticeBasis (M : GL n K) :
    Module.Basis n R (coefficientLattice M : Submodule R (n → K)) :=
  (Module.Basis.span ((Matrix.linearIndependent_cols_of_isUnit M.isUnit).restrict_scalars' R)).map
    (LinearEquiv.ofEq _ _ (span_range_col_eq_coefficientLattice M))

/-- The basis vectors of `coefficientLatticeBasis M` are the columns of `M`. -/
@[simp]
theorem coe_coefficientLatticeBasis (M : GL n K) (j : n) :
    (coefficientLatticeBasis (R := R) M j : n → K) = (M : Matrix n n K).col j := by
  simp [coefficientLatticeBasis]

/-- The coordinates of a lattice vector `v` in `coefficientLatticeBasis M` are the entries of
`M⁻¹ *ᵥ v`. -/
@[simp]
theorem algebraMap_coefficientLatticeBasis_repr (M : GL n K)
    (v : (coefficientLattice M : Submodule R (n → K))) (i : n) :
    algebraMap R K ((coefficientLatticeBasis M).repr v i) =
      ((M⁻¹ : GL n K) *ᵥ (v : n → K)) i := by
  have h : (M : Matrix n n K) *ᵥ (algebraMap R K ∘ (coefficientLatticeBasis M).repr v) = v := by
    conv_rhs => rw [← (coefficientLatticeBasis M).sum_repr v]
    rw [Function.comp_def, ← linearCombination_col_eq_mulVec, Fintype.linearCombination_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, coe_coefficientLatticeBasis]
  rw [← h, inv_mulVec_mulVec, Function.comp_apply]

instance (M : GL n K) : Module.Free R (coefficientLattice M : Submodule R (n → K)) :=
  .of_basis (coefficientLatticeBasis M)

instance (M : GL n K) : Module.Finite R (coefficientLattice M : Submodule R (n → K)) :=
  .of_basis (coefficientLatticeBasis M)

instance (M : GL n K) : Module.Free R (adjointCoefficientLattice M : Submodule R (n → K)) := by
  rw [← coefficientLattice_inverseTranspose]
  infer_instance

instance (M : GL n K) : Module.Finite R (adjointCoefficientLattice M : Submodule R (n → K)) := by
  rw [← coefficientLattice_inverseTranspose]
  infer_instance

/-- If `R → K` is injective, `coefficientLattice M` is free of rank the size of `M`. -/
@[simp]
theorem finrank_coefficientLattice [Nontrivial R] (M : GL n K) :
    Module.finrank R (coefficientLattice M : Submodule R (n → K)) = Fintype.card n :=
  Module.finrank_eq_card_basis (coefficientLatticeBasis M)

/-- If `R → K` is injective, `adjointCoefficientLattice M` is free of rank the size of `M`. -/
@[simp]
theorem finrank_adjointCoefficientLattice [Nontrivial R] (M : GL n K) :
    Module.finrank R (adjointCoefficientLattice M : Submodule R (n → K)) = Fintype.card n := by
  rw [← coefficientLattice_inverseTranspose, finrank_coefficientLattice]

end Basis

/-- If a predicate on vectors is invariant under `A`, then the vectors satisfying it are equally
many in `coefficientLattice (A * M)` and in `coefficientLattice M`. -/
theorem ncard_setOf_mem_coefficientLattice_mul_left_and (A M : GL n K) {P : (n → K) → Prop}
    (hP : ∀ u, P ((A : Matrix n n K) *ᵥ u) ↔ P u) :
    {u | u ∈ (coefficientLattice (A * M) : Submodule R (n → K)) ∧ P u}.ncard =
      {u | u ∈ (coefficientLattice M : Submodule R (n → K)) ∧ P u}.ncard := by
  have h : {u | u ∈ (coefficientLattice M : Submodule R (n → K)) ∧ P u} =
      ((coefficientLattice M : Submodule R (n → K)) : Set (n → K)) ∩
        (A : Matrix n n K).mulVec ⁻¹' {u | P u} :=
    Set.ext fun u ↦ and_congr_right fun _ ↦ (hP u).symm
  rw [h, ← Set.ncard_image_of_injective (_ ∩ _) (mulVec_injective_of_isUnit A.isUnit),
    Set.image_inter_preimage, coefficientLattice_mul_left]
  simp only [Set.inter_def, ← SetLike.mem_coe, Submodule.map_coe, LinearMap.coe_restrictScalars,
    coe_mulVecLin, Set.mem_ofPred_eq]

section Ball

variable {R K Γ₀ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]

/-- **Finiteness in balls.** Let `v` be a valuation of `K` for which every closed ball of `R`
is finite. Then `coefficientLattice M` meets every closed ball `{u | ∀ i, v (u i) ≤ γ}` in a finite
set. -/
theorem finite_setOf_mem_coefficientLattice_and_forall_le [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation K Γ₀) (hR : ∀ γ : Γ₀, {r : R | v (algebraMap R K r) ≤ γ}.Finite)
    (M : GL n K) (γ : Γ₀) :
    {u | u ∈ (coefficientLattice M : Submodule R (n → K)) ∧ ∀ i, v (u i) ≤ γ}.Finite := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : n × n ↦ v ((M⁻¹ : GL n K) p.1 p.2)).bddAbove
  refine ((Set.Finite.pi' fun _ ↦ hR (C * γ)).image
    fun x ↦ (M : Matrix n n K) *ᵥ (algebraMap R K ∘ x)).subset ?_
  rintro _ ⟨hu, hγ⟩
  obtain ⟨x, rfl⟩ := (mem_coefficientLattice_iff M).1 hu
  refine ⟨x, fun i ↦ ?_, rfl⟩
  -- the coefficient vector is recovered from the lattice vector by `M⁻¹`
  have := v.map_mulVec_le (s := i) (fun b ↦ hC ⟨(i, b), rfl⟩) hγ
  rwa [inv_mulVec_mulVec] at this

/-- If every closed ball of `R` is finite for the valuation `v` of `K`, then
`coefficientLattice M` meets every open ball `{u | ∀ i, v (u i) < γ}` in a finite set. -/
theorem finite_setOf_mem_coefficientLattice_and_forall_lt [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation K Γ₀) (hR : ∀ γ : Γ₀, {r : R | v (algebraMap R K r) ≤ γ}.Finite)
    (M : GL n K) (γ : Γ₀) :
    {u | u ∈ (coefficientLattice M : Submodule R (n → K)) ∧ ∀ i, v (u i) < γ}.Finite :=
  (finite_setOf_mem_coefficientLattice_and_forall_le v hR M γ).subset
    fun _ hu ↦ ⟨hu.1, fun i ↦ (hu.2 i).le⟩

variable [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {O : Type*} [CommRing O]
  [Algebra O K]

/-- Left multiplication by an element of `GL n O`, for `O` the ring of integers of `v`, does not
change the number of vectors of a coefficient lattice in a closed ball. -/
theorem ncard_setOf_mem_coefficientLattice_map_mul_and_forall_le (hv : v.Integers O) (g : GL n O)
    (M : GL n K) (γ : Γ₀) :
    {u | u ∈ (coefficientLattice (GeneralLinearGroup.map (algebraMap O K) g * M) :
        Submodule R (n → K)) ∧ ∀ i, v (u i) ≤ γ}.ncard =
      {u | u ∈ (coefficientLattice M : Submodule R (n → K)) ∧ ∀ i, v (u i) ≤ γ}.ncard :=
  ncard_setOf_mem_coefficientLattice_mul_left_and _ M fun _ ↦ hv.forall_map_mulVec_le_iff g

/-- Left multiplication by an element of `GL n O`, for `O` the ring of integers of `v`, does not
change the number of vectors of a coefficient lattice in an open ball. -/
theorem ncard_setOf_mem_coefficientLattice_map_mul_and_forall_lt (hv : v.Integers O) (g : GL n O)
    (M : GL n K) (γ : Γ₀) :
    {u | u ∈ (coefficientLattice (GeneralLinearGroup.map (algebraMap O K) g * M) :
        Submodule R (n → K)) ∧ ∀ i, v (u i) < γ}.ncard =
      {u | u ∈ (coefficientLattice M : Submodule R (n → K)) ∧ ∀ i, v (u i) < γ}.ncard :=
  ncard_setOf_mem_coefficientLattice_mul_left_and _ M fun _ ↦ hv.forall_map_mulVec_lt_iff g

end Ball

end Matrix.GeneralLinearGroup
