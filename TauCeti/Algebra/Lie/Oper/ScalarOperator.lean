/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Oper.Miura.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal.BaseChange
public import TauCeti.Algebra.Lie.SpecialLinear.Root.PrincipalGrading
public import TauCeti.RingTheory.Derivation.ScalarOperator.Factorization
import TauCeti.Algebra.Lie.Derivation.Gauge.SpecialLinear
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.Matrix.Exponential.UpperTriangular
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Scalar operators of opers for `sl_n` and the Kupershmidt–Wilson factorization

Let `𝔤 = sl (Fin (m + 1)) K` over a field `K` of characteristic zero, with the diagonal Cartan
subalgebra `H`, and let `(B, δ)` be a commutative differential `K`-algebra. Let `(2ρ^∨, e, f)` be
the principal `sl₂` triple for which `f` is the matrix with ones on the subdiagonal and zeros
elsewhere (`TauCeti.exists_isSl2Triple_twoWeylVector_flip_isUnitUpperHessenberg`).

The matrix over `B` of a connection `δ + a` with `a ∈ f + B ⊗ 𝔟` is unit upper Hessenberg, so
elimination in the system `y' + a y = 0` gives a scalar differential operator of order `m + 1` with
coefficients in `B`, the scalar operator `δ.slScalarOperator a` of the connection. This file
compares it with the Drinfeld–Sokolov normal form.

* **Classification.** Two such connections have the same scalar operator exactly when they have the
  same normal form (`IsSl2Triple.slScalarOperator_eq_iff_normalForm_eq`): an upper unitriangular
  gauge transformation is the exponential of a strictly upper triangular matrix, which has trace
  zero. Hence the scalar operator identifies the canonical representatives `δ + f + q`, with
  `q ∈ B ⊗ ker (ad e)`, with the monic operators of order `m + 1` without a term of order `m`
  (`IsSl2Triple.bijOn_slScalarOperator`).
* **Factorization.** For `u ∈ B ⊗ H` with diagonal entries `u₀, …, uₘ`, the scalar operator of the
  Miura transform of `u` is the product `(X + u₀) (X + u₁) ⋯ (X + uₘ)`
  (`IsSl2Triple.slScalarOperator_one_tmul_f_add_miura_eq_prod`). By the classification this
  determines the Miura transform (`IsSl2Triple.miura_eq_iff_slScalarOperator_eq_prod`): in type `A`,
  the solutions `u` of the equation `t.miura δ u = q` are the factorizations of the operator of
  `δ + f + q`. This is the description of the Miura transformation by Kupershmidt and Wilson.

## Main definitions

* `Derivation.slScalarOperator`: the scalar operator of a connection for `sl (Fin (m + 1))`.
* `Derivation.slProdCoeff`: the coefficients of `(X + u₀) (X + u₁) ⋯ (X + uₘ)`.
* `IsSl2Triple.slScalarOperatorEquiv`: the bijection between the Drinfeld–Sokolov coordinates and
  the coefficients of the scalar operator. The operator of the oper with the coordinates
  `(t.slScalarOperatorEquiv hf δ p).symm l` is
  `IsSl2Triple.slScalarOperator_slScalarOperatorEquiv_symm`.

## Main results

* `Derivation.slScalarOperator_eq_X_pow_add_sum` and `Derivation.prod_X_add_C_slDiagonalEntries_eq`:
  the scalar operator and the product `(X + u₀) (X + u₁) ⋯ (X + uₘ)` in terms of their coefficients
  of `1, X, …, X ^ (m - 1)`.
* `Derivation.slScalarOperator_add_baseChange_incl`: the scalar operator of `δ + a + u`, for a
  strictly lower triangular matrix `a` and a diagonal matrix `u`, is that product.
* `Derivation.slScalarOperator_eq_iff_exists_expGauge_eq`: the scalar operator classifies gauge
  equivalence classes.
* `IsSl2Triple.slScalarOperator_normalForm`, `IsSl2Triple.slScalarOperator_eq_iff_normalForm_eq` and
  `IsSl2Triple.bijOn_slScalarOperator`: the scalar operator and the normal form.
* `IsSl2Triple.slScalarOperator_one_tmul_f_add_miura_eq_prod`,
  `IsSl2Triple.miura_eq_iff_slScalarOperator_eq_prod` and
  `IsSl2Triple.miura_eq_miura_iff_prod_eq`: the Kupershmidt–Wilson factorization.

## References

* B. A. Kupershmidt and G. Wilson, *Modifying Lax equations and the second Hamiltonian structure*,
  Invent. Math. **62** (1981), 403–436.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieAlgebra.SpecialLinear Matrix TauCeti
open TauCeti.OreExtension
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The scalar operator of a connection -/

namespace Derivation

section Ring

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (δ : Derivation R B B) {m : ℕ}

/-- **The scalar operator of a connection for `sl (Fin (m + 1))`**: the scalar differential operator
`Derivation.scalarOperator` of the matrix over `B` of `a ∈ B ⊗ sl (Fin (m + 1)) R`. -/
noncomputable def slScalarOperator (a : B ⊗[R] sl (Fin (m + 1)) R) : δ.OperatorRing :=
  δ.scalarOperator (baseChangeEquiv R B (Fin (m + 1)) a).val

/-- The scalar operator of a connection is the scalar operator of its matrix. -/
theorem slScalarOperator_def (a : B ⊗[R] sl (Fin (m + 1)) R) :
    δ.slScalarOperator a = δ.scalarOperator (baseChangeEquiv R B (Fin (m + 1)) a).val :=
  (rfl)

/-- The scalar operator of a connection has order at most `m + 1`. -/
theorem natDegree_slScalarOperator_le (a : B ⊗[R] sl (Fin (m + 1)) R) :
    (δ.slScalarOperator a).natDegree ≤ m + 1 := by
  rw [slScalarOperator_def]
  exact δ.natDegree_scalarOperator_le _

/-- The scalar operator of a connection is monic of order `m + 1`. -/
-- As `simp↓`, this and the next lemma also apply before a scalar operator is written as a product.
@[simp, simp↓]
theorem coeff_slScalarOperator_succ (a : B ⊗[R] sl (Fin (m + 1)) R) :
    coeff (δ.slScalarOperator a) (m + 1) = 1 := by
  rw [slScalarOperator_def, coeff_scalarOperator_succ]

/-- The scalar operator of a connection for `sl (Fin (m + 1))` has no term of order `m`. -/
@[simp, simp↓]
theorem coeff_slScalarOperator_eq_zero (a : B ⊗[R] sl (Fin (m + 1)) R) :
    coeff (δ.slScalarOperator a) m = 0 := by
  rw [slScalarOperator_def, coeff_scalarOperator_eq_trace, mem_sl_iff.1 (Subtype.property _)]

/-- The scalar operator of a connection is determined by its coefficients of
`1, X, …, X ^ (m - 1)`. -/
theorem slScalarOperator_eq_X_pow_add_sum (a : B ⊗[R] sl (Fin (m + 1)) R) :
    δ.slScalarOperator a =
      X ^ (m + 1) + ∑ i : Fin m, C (coeff (δ.slScalarOperator a) i) * X ^ (i : ℕ) := by
  conv_lhs => rw [eq_sum_fin_monomial fun i (hi : m + 2 ≤ i) ↦
    natDegree_le_iff.1 (δ.natDegree_slScalarOperator_le a) i hi]
  simp [Fin.sum_univ_castSucc, X_pow_eq_monomial, add_comm]

variable {B' : Type*} [CommRing B'] [Algebra R B'] {δ} {δ' : Derivation R B' B'}

/-- **Naturality of the scalar operator of a connection** in the differential algebra. -/
-- As `simp↓` it also applies before a scalar operator is written as a product.
@[simp, simp↓]
theorem map_slScalarOperator (g : B →ₐ[R] B')
    (hg : ∀ b, (g : B →+* B') (δ b) = δ' ((g : B →+* B') b)) (a : B ⊗[R] sl (Fin (m + 1)) R) :
    OperatorRing.map (g : B →+* B') hg (δ.slScalarOperator a) =
      δ'.slScalarOperator (ExtendScalars.map g LieHom.id a) := by
  rw [slScalarOperator_def, map_scalarOperator, slScalarOperator_def, coe_baseChangeEquiv_map,
    RingHom.coe_coe]

end Ring

section RatAlgebra

variable {K B : Type*} [CommRing K] [Algebra ℚ K] [CommRing B] [Algebra K B]
  (δ : Derivation K B B) {m : ℕ} {a a' x : B ⊗[K] sl (Fin (m + 1)) K}

/-- **Gauge invariance of the scalar operator**: if the matrix of `a` is unit upper Hessenberg and
the matrix of `x` is strictly upper triangular, then the gauge transformation by the exponential of
`x` does not change the scalar operator of `δ + a`. -/
theorem slScalarOperator_expGauge
    (ha : (baseChangeEquiv K B (Fin (m + 1)) a).val.IsUnitUpperHessenberg)
    (hx : (baseChangeEquiv K B (Fin (m + 1)) x).val.StrictBlockTriangular id) :
    δ.slScalarOperator ((Lie.Derivation.ofDerivation _ δ).expGauge x a) =
      δ.slScalarOperator a := by
  let _ : Algebra ℚ B := .compHom B (algebraMap ℚ K)
  rw [δ.slScalarOperator_def,
    δ.coe_baseChangeEquiv_expGauge (isNilpotent_of_apply_eq_zero_of_le hx),
    δ.slScalarOperator_def, δ.scalarOperator_matrixGauge _ ha]
  rw [UpperUnitriangularGroup.mem_iff, coe_nilpotentExpUnit]
  exact IsUpperTriangular.isUpperUnitriangular_exp hx.blockTriangular fun _ ↦ hx le_rfl

/-- **The scalar operator classifies gauge equivalence classes.** Let the matrices of `a` and `a'`
be unit upper Hessenberg. The connections `δ + a` and `δ + a'` have the same scalar operator exactly
when `δ + a'` is the gauge transform of `δ + a` by the exponential of an element with a strictly
upper triangular matrix. -/
theorem slScalarOperator_eq_iff_exists_expGauge_eq
    (ha : (baseChangeEquiv K B (Fin (m + 1)) a).val.IsUnitUpperHessenberg)
    (ha' : (baseChangeEquiv K B (Fin (m + 1)) a').val.IsUnitUpperHessenberg) :
    δ.slScalarOperator a = δ.slScalarOperator a' ↔
      ∃ x, (baseChangeEquiv K B (Fin (m + 1)) x).val.StrictBlockTriangular id ∧
        (Lie.Derivation.ofDerivation _ δ).expGauge x a = a' := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hxa⟩ ↦ hxa ▸ (δ.slScalarOperator_expGauge ha hx).symm⟩
  let _ : Algebra ℚ B := .compHom B (algebraMap ℚ K)
  obtain ⟨g, ⟨hg, hga⟩, -⟩ := δ.existsUnique_matrixGauge_eq ha ha' h
  rw [UpperUnitriangularGroup.mem_iff] at hg
  -- The logarithm of `g` is strictly upper triangular, so it has trace zero.
  have hlog : (IsNilpotent.log g.val).StrictBlockTriangular id :=
    strictBlockTriangular_iff_blockTriangular_and_eq_zero.2
      ⟨hg.isUpperTriangular.isUpperTriangular_log, fun i j hij ↦ by
        rw [id, id] at hij
        rw [hij, hg.log_apply_diag]⟩
  let X : sl (Fin (m + 1)) B := ⟨IsNilpotent.log g.val, mem_sl_iff.2 hlog.trace_eq_zero⟩
  have hX : (baseChangeEquiv K B _ ((baseChangeEquiv K B _).symm X)).val =
      IsNilpotent.log g.val := by rw [LieEquiv.apply_symm_apply]
  refine ⟨(baseChangeEquiv K B _).symm X, hX ▸ hlog,
    (baseChangeEquiv K B (Fin (m + 1))).injective (Subtype.ext ?_)⟩
  refine (δ.coe_baseChangeEquiv_expGauge
    (hX ▸ IsNilpotent.isNilpotent_log hg.isNilpotent_sub_one) a).trans ?_
  simp only [hX, g.nilpotentExpUnit_log hg.isNilpotent_sub_one]
  exact hga

end RatAlgebra

/-! ### The product of operators of order one -/

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (δ : Derivation R B B) {m : ℕ}

/-- The coefficients of `1, X, …, X ^ (m - 1)` in the product `(X + u₀) (X + u₁) ⋯ (X + uₘ)` of
operators of order one, for the diagonal entries `u₀, …, uₘ` of an element `u` of `B ⊗ H`. -/
noncomputable def slProdCoeff (u : B ⊗[R] specialLinearDiagonalCartan m R) (i : Fin m) : B :=
  coeff (List.ofFn fun k ↦ (X + C (slDiagonalEntries R B m u k) : δ.OperatorRing)).prod i

/-- The value of `Derivation.slProdCoeff` as a coefficient of a product of operators. -/
theorem slProdCoeff_def (u : B ⊗[R] specialLinearDiagonalCartan m R) (i : Fin m) :
    δ.slProdCoeff u i =
      coeff (List.ofFn fun k ↦ (X + C (slDiagonalEntries R B m u k) : δ.OperatorRing)).prod i :=
  (rfl)

/-- If the matrix of `a` is strictly lower triangular and `u ∈ B ⊗ H` has the diagonal entries
`u₀, …, uₘ`, then the scalar operator of the connection `δ + a + u` is the product
`(X + u₀) (X + u₁) ⋯ (X + uₘ)`. -/
theorem slScalarOperator_add_baseChange_incl {a : B ⊗[R] sl (Fin (m + 1)) R}
    (ha : (baseChangeEquiv R B (Fin (m + 1)) a).val.IsStrictlyLowerTriangular)
    (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    δ.slScalarOperator (a + (specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u) =
      (List.ofFn fun i ↦ (X + C (slDiagonalEntries R B m u i) : δ.OperatorRing)).prod := by
  rw [slScalarOperator_def, map_add, AddMemClass.coe_add, coe_baseChangeEquiv_baseChange_incl,
    δ.scalarOperator_eq_prod_of_isLowerTriangular
      (ha.blockTriangular.add (blockTriangular_diagonal _))]
  simp only [Matrix.add_apply, ha le_rfl, diagonal_apply_eq, zero_add]

/-- The scalar operator of the connection `δ + u`, for `u ∈ B ⊗ H` with diagonal entries
`u₀, …, uₘ`, is the product `(X + u₀) (X + u₁) ⋯ (X + uₘ)`. -/
@[simp]
theorem slScalarOperator_baseChange_incl (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    δ.slScalarOperator ((specialLinearDiagonalCartan m R).incl.toLinearMap.baseChange B u) =
      (List.ofFn fun i ↦ (X + C (slDiagonalEntries R B m u i) : δ.OperatorRing)).prod := by
  simpa using δ.slScalarOperator_add_baseChange_incl (a := 0) (by simp) u

/-- **The coefficients `Derivation.slProdCoeff` determine the product**: the product
`(X + u₀) (X + u₁) ⋯ (X + uₘ)` is monic of order `m + 1` and has no term of order `m`. -/
theorem prod_X_add_C_slDiagonalEntries_eq (u : B ⊗[R] specialLinearDiagonalCartan m R) :
    (List.ofFn fun i ↦ (X + C (slDiagonalEntries R B m u i) : δ.OperatorRing)).prod =
      X ^ (m + 1) + ∑ i : Fin m, C (δ.slProdCoeff u i) * X ^ (i : ℕ) := by
  simp only [slProdCoeff_def, ← slScalarOperator_baseChange_incl]
  exact δ.slScalarOperator_eq_X_pow_add_sum _

variable {B' : Type*} [CommRing B'] [Algebra R B'] {δ} {δ' : Derivation R B' B'}

/-- The coefficients of the product are natural in the differential algebra. -/
theorem slProdCoeff_map (g : B →ₐ[R] B') (hg : ∀ b, δ' (g b) = g (δ b))
    (u : B ⊗[R] specialLinearDiagonalCartan m R) (i : Fin m) :
    δ'.slProdCoeff (ExtendScalars.map g LieHom.id u) i = g (δ.slProdCoeff u i) := by
  have h (b : B) : (g : B →+* B') (δ b) = δ' ((g : B →+* B') b) := by simpa using (hg b).symm
  rw [slProdCoeff_def, slProdCoeff_def, ← RingHom.coe_coe g, ← OperatorRing.coeff_map _ h,
    map_list_prod, List.map_ofFn]
  simp [Function.comp_def]

end Derivation

/-! ### The scalar operator and the normal form -/

namespace IsSl2Triple

variable {m : ℕ} {K : Type*} [Field K] [CharZero K] {e f : sl (Fin (m + 1)) K}
  (t : IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan m K)).flip
    (specialLinearPositiveBase m K).flip : specialLinearDiagonalCartan m K) :
      sl (Fin (m + 1)) K) e f) (hf : f.val.IsUnitUpperHessenberg)
  {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B) {a a' : B ⊗[K] sl (Fin (m + 1)) K}

include hf

/-- **The scalar operator of a connection is the scalar operator of its normal form.** If the matrix
of `a` is not unit upper Hessenberg, this holds because then the normal form of `a` is `a` by
convention. -/
@[simp]
theorem slScalarOperator_normalForm (a : B ⊗[K] sl (Fin (m + 1)) K) :
    δ.slScalarOperator (t.normalForm δ a) = δ.slScalarOperator a := by
  by_cases ha : (baseChangeEquiv K B (Fin (m + 1)) a).val.IsUnitUpperHessenberg
  · rw [t.normalForm_def]
    exact δ.slScalarOperator_expGauge ha
      (mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_layer_two_iff_strictBlockTriangular.1
        (t.normalFormGauge_mem_layer_two δ a))
  · rw [t.normalForm_of_notMem δ (mt (isUnitUpperHessenberg_iff_sub_mem_layer_zero hf).2 ha)]

/-- **Two connections have the same scalar operator exactly when they have the same normal form**,
if their matrices are unit upper Hessenberg. -/
theorem slScalarOperator_eq_iff_normalForm_eq
    (ha : (baseChangeEquiv K B (Fin (m + 1)) a).val.IsUnitUpperHessenberg)
    (ha' : (baseChangeEquiv K B (Fin (m + 1)) a').val.IsUnitUpperHessenberg) :
    δ.slScalarOperator a = δ.slScalarOperator a' ↔ t.normalForm δ a = t.normalForm δ a' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [← t.slScalarOperator_normalForm hf, h, t.slScalarOperator_normalForm hf]⟩
  obtain ⟨x, hx, rfl⟩ := (δ.slScalarOperator_eq_iff_exists_expGauge_eq ha ha').1 h
  exact (t.normalForm_expGauge δ ((isUnitUpperHessenberg_iff_sub_mem_layer_zero hf).1 ha)
    (mem_baseChange_ofEigenspaceAd_twoWeylVector_flip_layer_two_iff_strictBlockTriangular.2
      hx)).symm

/-- **The scalar operator of a Miura transform**: the connection `δ + f + t.miura δ u` has the
scalar operator of `δ + f + u`. -/
theorem slScalarOperator_one_tmul_f_add_miura (u : B ⊗[K] sl (Fin (m + 1)) K) :
    δ.slScalarOperator (1 ⊗ₜ f + t.miura δ u) = δ.slScalarOperator (1 ⊗ₜ f + u) := by
  rw [t.one_tmul_f_add_miura, t.slScalarOperator_normalForm hf]

include t

/-- **Opers for `sl (Fin (m + 1))` are scalar differential operators.** The scalar operator is a
bijection from the canonical representatives `δ + f + q`, with `q ∈ B ⊗ ker (ad e)`, onto the monic
operators of order `m + 1` without a term of order `m`. -/
theorem bijOn_slScalarOperator :
    Set.BijOn (fun q ↦ δ.slScalarOperator (1 ⊗ₜ f + q))
      ((ad K (sl (Fin (m + 1)) K) e).ker.baseChange B : Set (B ⊗[K] sl (Fin (m + 1)) K))
      {L | L.natDegree ≤ m + 1 ∧ coeff L (m + 1) = 1 ∧ coeff L m = 0} := by
  have hker {q : B ⊗[K] sl (Fin (m + 1)) K}
      (hq : q ∈ (ad K (sl (Fin (m + 1)) K) e).ker.baseChange B) :
      (baseChangeEquiv K B (Fin (m + 1)) (1 ⊗ₜ f + q)).val.IsUnitUpperHessenberg := by
    rw [isUnitUpperHessenberg_iff_sub_mem_layer_zero hf, add_sub_cancel_left]
    exact Submodule.baseChange_mono B t.ker_ad_e_le_layer_zero hq
  refine ⟨fun q _ ↦ ⟨δ.natDegree_slScalarOperator_le _, by simp, by simp⟩, fun q hq q' hq' h ↦ ?_,
    fun L ⟨hdeg, hlead, hsub⟩ ↦ ?_⟩
  · have h' := (t.slScalarOperator_eq_iff_normalForm_eq hf δ (hker hq) (hker hq')).1 h
    rwa [← t.one_tmul_f_add_miura, ← t.one_tmul_f_add_miura, t.miura_eq_self_of_mem_ker_ad_e δ hq,
      t.miura_eq_self_of_mem_ker_ad_e δ hq', add_right_inj] at h'
  · -- `L` is the scalar operator of its companion matrix, and hence of the normal form of that.
    let A : sl (Fin (m + 1)) B := ⟨δ.operatorCompanion m L, by simp [mem_sl_iff, hsub]⟩
    have hA : (baseChangeEquiv K B _ ((baseChangeEquiv K B _).symm A)).val =
        δ.operatorCompanion m L := by rw [LieEquiv.apply_symm_apply]
    refine ⟨t.miura δ ((baseChangeEquiv K B _).symm A - 1 ⊗ₜ f), t.miura_mem_ker_ad_e δ
      ((isUnitUpperHessenberg_iff_sub_mem_layer_zero hf).1
        (hA ▸ δ.isUnitUpperHessenberg_operatorCompanion m L)), ?_⟩
    dsimp only
    rw [t.slScalarOperator_one_tmul_f_add_miura hf, add_sub_cancel,
      δ.slScalarOperator_def, hA, δ.scalarOperator_operatorCompanion hdeg hlead]

/-! ### The Kupershmidt–Wilson factorization -/

section Miura

variable (u u' : B ⊗[K] specialLinearDiagonalCartan m K)

omit hf in
/-- For `u ∈ B ⊗ H` with diagonal entries `u₀, …, uₘ`, the scalar operator of the connection
`δ + f + u` is the product `(X + u₀) (X + u₁) ⋯ (X + uₘ)` of operators of order one. -/
theorem slScalarOperator_one_tmul_f_add_baseChange_incl :
    δ.slScalarOperator
        (1 ⊗ₜ f + (specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B u) =
      (List.ofFn fun i ↦ (X + C (slDiagonalEntries K B m u i) : δ.OperatorRing)).prod := by
  refine δ.slScalarOperator_add_baseChange_incl (fun i j hij ↦ ?_) u
  have hij' : i ≤ j := OrderDual.toDual_le_toDual.1 hij
  simp [t.coe_f_apply_of_ne_succ (i := i) (j := j) (by omega)]

/-- **The Kupershmidt–Wilson factorization.** For `u ∈ B ⊗ H` with diagonal entries `u₀, …, uₘ`, the
scalar operator of the Miura transform of `u` is the product `(X + u₀) (X + u₁) ⋯ (X + uₘ)`. -/
@[simp]
theorem slScalarOperator_one_tmul_f_add_miura_eq_prod :
    δ.slScalarOperator (1 ⊗ₜ f +
        t.miura δ ((specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B u)) =
      (List.ofFn fun i ↦ (X + C (slDiagonalEntries K B m u i) : δ.OperatorRing)).prod := by
  rw [t.slScalarOperator_one_tmul_f_add_miura hf,
    t.slScalarOperator_one_tmul_f_add_baseChange_incl]

/-- **The Miura transformation is the factorization of scalar operators**: a canonical
representative `q` is the Miura transform of `u ∈ B ⊗ H`, with diagonal entries `u₀, …, uₘ`, exactly
when the scalar operator of `δ + f + q` is `(X + u₀) (X + u₁) ⋯ (X + uₘ)`. -/
theorem miura_eq_iff_slScalarOperator_eq_prod {q : B ⊗[K] sl (Fin (m + 1)) K}
    (hq : q ∈ (ad K (sl (Fin (m + 1)) K) e).ker.baseChange B) :
    t.miura δ ((specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B u) = q ↔
      δ.slScalarOperator (1 ⊗ₜ f + q) =
        (List.ofFn fun i ↦ (X + C (slDiagonalEntries K B m u i) : δ.OperatorRing)).prod := by
  rw [← t.slScalarOperator_one_tmul_f_add_miura_eq_prod hf δ u, eq_comm]
  exact ((t.bijOn_slScalarOperator hf δ).injOn.eq_iff hq (t.miura_mem_ker_ad_e δ
    (baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero _ u))).symm

omit hf in
/-- **The fibres of the Miura transformation are the factorizations of one operator**: two elements
of `B ⊗ H` have the same Miura transform exactly when their products of operators of order one
agree. This holds for every `sl₂` triple `(2ρ^∨, e, f)`, also if the entries of `f` on the
subdiagonal are not `1`. -/
theorem miura_eq_miura_iff_prod_eq :
    t.miura δ ((specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B u) =
        t.miura δ ((specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B u') ↔
      (List.ofFn fun i ↦ (X + C (slDiagonalEntries K B m u i) : δ.OperatorRing)).prod =
        (List.ofFn fun i ↦ (X + C (slDiagonalEntries K B m u' i) : δ.OperatorRing)).prod := by
  -- An automorphism `φ` which fixes `H` reduces this to the case that `f` has ones on the
  -- subdiagonal.
  obtain ⟨φ, hφ, hφf⟩ := t.exists_lieEquiv_isUnitUpperHessenberg
  have t' := t.mapLieEquiv φ
  rw [hφ] at t'
  -- The extension of `φ` to `B ⊗ sl (Fin (m + 1)) K` is injective and fixes `B ⊗ H`.
  have hinj : Function.Injective (ExtendScalars.map (AlgHom.id K B)
      (φ : sl (Fin (m + 1)) K →ₗ⁅K⁆ sl (Fin (m + 1)) K)) := fun x y h ↦ by
    simp only [LieHom.extendScalars_map_algHomId_eq_baseChange, ← LieHom.coe_baseChange,
      ← LieEquiv.toLieHom_baseChange, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom] at h
    exact (φ.baseChange B).injective h
  have hfix (v : B ⊗[K] specialLinearDiagonalCartan m K) :
      ExtendScalars.map (AlgHom.id K B) (φ : sl (Fin (m + 1)) K →ₗ⁅K⁆ sl (Fin (m + 1)) K)
        ((specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B v) =
          (specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B v := by
    have h : (φ : sl (Fin (m + 1)) K →ₗ⁅K⁆ _).toLinearMap ∘ₗ
        (specialLinearDiagonalCartan m K).incl.toLinearMap =
          (specialLinearDiagonalCartan m K).incl.toLinearMap :=
      LinearMap.ext fun x ↦ by simpa using hφ x
    rw [LieHom.extendScalars_map_algHomId_eq_baseChange, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, h]
  have hmiura (v : B ⊗[K] specialLinearDiagonalCartan m K) :=
    t.extendScalars_map_miura t' (δ := δ) (δ' := δ) (.id K B) (by simp) φ (by simp) (by simp)
      (baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero _ v)
  simp only [hfix] at hmiura
  rw [← t'.slScalarOperator_one_tmul_f_add_miura_eq_prod hφf,
    ← t'.miura_eq_iff_slScalarOperator_eq_prod hφf δ u'
    (t'.miura_mem_ker_ad_e δ
      (baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero _ u)),
    ← hmiura, ← hmiura, eq_comm]
  exact hinj.eq_iff.symm

end Miura

/-! ### The coefficients of the scalar operator as coordinates -/

section Coordinates

variable {ν : Type*} [Fintype ν] (p : Module.Basis ν K (ad K (sl (Fin (m + 1)) K) e).ker)

/-- Taking the coefficients of `1, X, …, X ^ (m - 1)` in the scalar operator of
`δ + f + ∑ j, q j ⊗ p j` is a bijection from the tuples `q` onto the tuples of length `m`. -/
private theorem bijective_coeff_slScalarOperator : Function.Bijective fun (q : ν → B) (i : Fin m) ↦
    coeff (δ.slScalarOperator (sliceConnection f (fun j ↦ (p j : sl (Fin (m + 1)) K)) q)) i := by
  refine ⟨fun q q' h ↦ sliceConnection_injective f p ?_, fun l ↦ ?_⟩
  · have hq (q : ν → B) := sliceConnection_sub_mem_baseChange f (fun j ↦ (p j).property) q
    have h' : δ.slScalarOperator (sliceConnection f (fun j ↦ (p j : sl (Fin (m + 1)) K)) q) =
        δ.slScalarOperator (sliceConnection f (fun j ↦ (p j : sl (Fin (m + 1)) K)) q') := by
      rw [δ.slScalarOperator_eq_X_pow_add_sum]
      simp only [congrFun h _]
      exact (δ.slScalarOperator_eq_X_pow_add_sum _).symm
    refine sub_left_injective ((t.bijOn_slScalarOperator hf δ).injOn (hq q) (hq q') ?_)
    simpa only [add_sub_cancel] using h'
  · -- The operator with the prescribed coefficients is that of a companion matrix.
    let L : δ.OperatorRing := δ.scalarOperator <| rowCompanion fun j : Fin (m + 1) ↦
      (-1) ^ (j : ℕ) * (Fin.snoc l 0 : Fin (m + 1) → B) j.rev
    have hL (i : Fin (m + 1)) : coeff L i = (Fin.snoc l 0 : Fin (m + 1) → B) i := by
      have h := δ.coeff_scalarOperator_rowCompanion
        (fun j : Fin (m + 1) ↦ (-1) ^ (j : ℕ) * (Fin.snoc l 0 : Fin (m + 1) → B) j.rev) i.rev
      rwa [Fin.rev_rev, TauCeti.neg_one_pow_mul_neg_one_pow_mul] at h
    obtain ⟨q, hq, hqL⟩ := (t.bijOn_slScalarOperator hf δ).surjOn
      ⟨δ.natDegree_scalarOperator_le _, δ.coeff_scalarOperator_succ _,
        by simpa only [Fin.val_last, Fin.snoc_last] using hL (Fin.last m)⟩
    obtain ⟨c, hc, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p hq
    refine ⟨c, funext fun i ↦ ?_⟩
    dsimp only at hqL ⊢
    rw [sliceConnection_def, ← hc, hqL]
    simpa using hL i.castSucc

/-- **The coefficients of the scalar operator as coordinates on opers.** For a basis `p` of
`ker (ad e)`, the tuples `q` of Drinfeld–Sokolov coordinates correspond to the tuples
`l₀, …, l_(m-1)` of coefficients of the scalar operators `X ^ (m + 1) + ∑ i, lᵢ X ^ i`: the tuple
`q` corresponds to the coefficients of the scalar operator of `δ + f + ∑ j, q j ⊗ p j`. -/
noncomputable def slScalarOperatorEquiv : (ν → B) ≃ (Fin m → B) :=
  .ofBijective _ (t.bijective_coeff_slScalarOperator hf δ p)

/-- The values of `IsSl2Triple.slScalarOperatorEquiv`. -/
@[simp]
theorem slScalarOperatorEquiv_apply (q : ν → B) (i : Fin m) :
    t.slScalarOperatorEquiv hf δ p q i =
      coeff (δ.slScalarOperator (sliceConnection f (fun j ↦ (p j : sl (Fin (m + 1)) K)) q)) i :=
  (rfl)

/-- The scalar operator of the oper with the coordinates `(t.slScalarOperatorEquiv hf δ p).symm l`
has the coefficients `l`. -/
@[simp]
theorem coeff_slScalarOperator_slScalarOperatorEquiv_symm (l : Fin m → B) (i : Fin m) :
    coeff (δ.slScalarOperator (sliceConnection f (fun j ↦ (p j : sl (Fin (m + 1)) K))
      ((t.slScalarOperatorEquiv hf δ p).symm l))) i = l i := by
  rw [← t.slScalarOperatorEquiv_apply hf, Equiv.apply_symm_apply]

/-- The scalar operator of the oper with the coordinates `(t.slScalarOperatorEquiv hf δ p).symm l`
is `X ^ (m + 1) + ∑ i, lᵢ X ^ i`. -/
theorem slScalarOperator_slScalarOperatorEquiv_symm (l : Fin m → B) :
    δ.slScalarOperator (sliceConnection f (fun j ↦ (p j : sl (Fin (m + 1)) K))
      ((t.slScalarOperatorEquiv hf δ p).symm l)) =
        X ^ (m + 1) + ∑ i : Fin m, C (l i) * X ^ (i : ℕ) := by
  rw [δ.slScalarOperator_eq_X_pow_add_sum]
  simp only [coeff_slScalarOperator_slScalarOperatorEquiv_symm]

/-- The coefficients of the scalar operator at the Drinfeld–Sokolov coordinates of a connection
`δ + a` are those of the scalar operator of `δ + a`, if the matrix of `a` is unit upper
Hessenberg. -/
theorem slScalarOperatorEquiv_normalFormCoordinates
    (ha : (baseChangeEquiv K B (Fin (m + 1)) a).val.IsUnitUpperHessenberg) (i : Fin m) :
    t.slScalarOperatorEquiv hf δ p (t.normalFormCoordinates δ p a) i =
      coeff (δ.slScalarOperator a) i := by
  rw [slScalarOperatorEquiv_apply, t.sliceConnection_normalFormCoordinates δ p
    ((isUnitUpperHessenberg_iff_sub_mem_layer_zero hf).1 ha), t.slScalarOperator_normalForm hf]

/-- **The Kupershmidt–Wilson factorization in coordinates**: at the Drinfeld–Sokolov coordinates of
`δ + f + u`, for `u ∈ B ⊗ H` with diagonal entries `u₀, …, uₘ`, the coefficients of the scalar
operator are those of `(X + u₀) (X + u₁) ⋯ (X + uₘ)`. -/
-- The priority is above that of `slScalarOperatorEquiv_apply`, which also matches the value at `i`.
@[simp high]
theorem slScalarOperatorEquiv_normalFormCoordinates_one_tmul_f_add_baseChange_incl
    (u : B ⊗[K] specialLinearDiagonalCartan m K) :
    t.slScalarOperatorEquiv hf δ p (t.normalFormCoordinates δ p
        (1 ⊗ₜ f + (specialLinearDiagonalCartan m K).incl.toLinearMap.baseChange B u)) =
      δ.slProdCoeff u := by
  ext i
  rw [t.slScalarOperatorEquiv_normalFormCoordinates hf δ p
      ((isUnitUpperHessenberg_iff_sub_mem_layer_zero hf).2 (by
        rw [add_sub_cancel_left]
        exact baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero _ u)),
    t.slScalarOperator_one_tmul_f_add_baseChange_incl, δ.slProdCoeff_def]

variable {B' : Type*} [CommRing B'] [Algebra K B'] {δ} {δ' : Derivation K B' B'}

/-- The coefficients of the scalar operator are natural in the differential algebra. -/
theorem slScalarOperatorEquiv_map (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) (q : ν → B) :
    t.slScalarOperatorEquiv hf δ' p (fun j ↦ g (q j)) =
      fun i ↦ g (t.slScalarOperatorEquiv hf δ p q i) := by
  ext i
  rw [slScalarOperatorEquiv_apply, slScalarOperatorEquiv_apply, ← map_sliceConnection,
    ← Derivation.map_slScalarOperator g fun b ↦ by simpa using (hg b).symm,
    Derivation.OperatorRing.coeff_map, RingHom.coe_coe]

/-- The coordinates of an oper with given scalar operator are natural in the differential
algebra. -/
theorem slScalarOperatorEquiv_symm_map (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b))
    (l : Fin m → B) :
    (t.slScalarOperatorEquiv hf δ' p).symm (fun i ↦ g (l i)) =
      fun j ↦ g ((t.slScalarOperatorEquiv hf δ p).symm l j) := by
  rw [Equiv.symm_apply_eq, t.slScalarOperatorEquiv_map hf p g hg, Equiv.apply_symm_apply]

end Coordinates

end IsSl2Triple
