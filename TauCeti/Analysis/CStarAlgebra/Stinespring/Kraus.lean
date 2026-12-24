/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Choi
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.EuclideanCLM
public import TauCeti.Analysis.CStarAlgebra.Stinespring.Uniqueness
public import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Kraus decompositions as Stinespring dilations

A finite Kraus family `V : ι → Matrix n m ℂ` defines the completely positive map
`Matrix.krausMap V : a ↦ ∑ k, (V k)ᴴ * a * V k` from `M_n(ℂ)` to `M_m(ℂ)`. Reading its values as
operators on `ℂ^m` (`CompletelyPositiveMap.compToEuclideanCLM`), it has an explicit Stinespring
dilation on `ℂ^(ι × n)`, the sum of `Fintype.card ι` copies of `ℂ^n`:

* the representation `CStarMatrix.krausDilationRep ι n` of `M_n(ℂ)` acts by `a` on each copy, so
  that `a ↦ 1_ι ⊗ a` (`CStarMatrix.krausDilationRep_apply`);
* the operator `Matrix.krausDilationOp V : ℂ^m → ℂ^(ι × n)` stacks the Kraus operators,
  `ξ ↦ (V k ξ)_k`, as the operator of the row stack `Matrix.rowStack V`;
* `Matrix.krausMap_dilation_eq`: `krausMap V a = (krausDilationOp V)† ∘ krausDilationRep ι n a ∘
  krausDilationOp V`.

This dilation is minimal exactly when the Kraus operators are linearly independent
(`Matrix.krausMap_dilation_minimal_iff`, for nonempty `n`), which by
`TauCeti.rank_choiMatrix_krausMap_eq_card_iff` happens exactly when `Fintype.card ι` is the rank
of the Choi matrix. In that case `LinearIndependent.krausStinespringEquiv` is the unitary from the
canonical Stinespring space onto `ℂ^(ι × n)` given by uniqueness of minimal dilations.
Consequently the minimal Stinespring space of a completely positive map
`φ : M_n(ℂ) → M_m(ℂ)` has dimension
`rank(Choi φ) * n` (`CompletelyPositiveMap.finrank_stinespring_compToEuclideanCLM`). For the Kraus
map of an arbitrary family `V` the rank of the Choi matrix is the dimension of the span of the
`V k` (`TauCeti.rank_choiMatrix_krausMap`), so this dimension is `dim (span V) * n`
(`Matrix.finrank_stinespring_compToEuclideanCLM_krausMap`).

`LinearIndependent.krausStinespringEquiv` and its simp lemmas are modelled on
`PositiveLinearMap.gnsStinespringEquiv`, the analogous unitary for the GNS dilation.

## References

* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955),
  211–216, Theorem 1.
* M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra and its
  Applications 10 (1975), 285–290.
* M. M. Wolf, *Quantum channels & operations: guided tour*, lecture notes (2012), Chapter 2.
-/

public section

open scoped CStarAlgebra ComplexOrder Matrix InnerProductSpace ComplexConjugate TensorProduct
  Kronecker
open CStarMatrix

variable {ι n m : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

namespace CStarMatrix

variable (ι n) in
/-- The unital representation `a ↦ 1_ι ⊗ a` of `M_n(ℂ)` on `ℂ^(ι × n)`: the direct sum of
`Fintype.card ι` copies of the identity representation of `M_n(ℂ)` on `ℂ^n`. It is the
representation of the Stinespring dilation of a Kraus map with Kraus operators indexed by `ι`. -/
noncomputable def krausDilationRep : CStarMatrix n n ℂ →⋆ₐ[ℂ]
    (EuclideanSpace ℂ (ι × n) →L[ℂ] EuclideanSpace ℂ (ι × n)) :=
  (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ)).toStarAlgHom.comp <|
    (Matrix.oneKroneckerStarAlgHom ℂ (m := ι) n).comp
      (ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.toStarAlgHom

/-- `krausDilationRep ι n a` is the operator of the matrix `1_ι ⊗ a`. -/
theorem krausDilationRep_apply (a : CStarMatrix n n ℂ) :
    krausDilationRep ι n a =
      Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ ofMatrix.symm a) := by
  rw [krausDilationRep, StarAlgHom.comp_apply, StarAlgHom.comp_apply,
    Matrix.oneKroneckerStarAlgHom_apply]
  -- `ofMatrixStarAlgEquiv` is `ofMatrix` bundled, by definition.
  rfl

/-- `krausDilationRep ι n a` acts by `a` on each of the `ι` copies of `ℂ^n`. -/
@[simp]
theorem krausDilationRep_apply_apply (a : CStarMatrix n n ℂ) (y : EuclideanSpace ℂ (ι × n))
    (p : ι × n) : krausDilationRep ι n a y p = ∑ j, a p.2 j * y (p.1, j) := by
  rw [krausDilationRep_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.one_kronecker_mulVec_apply]
  -- `ofMatrix.symm a` is the matrix `a`, by definition.
  rfl

end CStarMatrix

namespace Matrix

omit [DecidableEq ι] [DecidableEq n] in
/-- The operator `ℂ^m → ℂ^(ι × n)`, `ξ ↦ (V k ξ)_k`, that stacks the Kraus operators `V k`: the
operator of the row stack `Matrix.rowStack V`, with rows indexed by `ι × n`. It is the operator of
the Stinespring dilation of `Matrix.krausMap V`. -/
noncomputable def krausDilationOp (V : ι → Matrix n m ℂ) :
    EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ (ι × n) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin ((rowStack V).submatrix (Equiv.prodComm ι n) id))

omit [DecidableEq ι] [DecidableEq n] in
/-- `krausDilationOp V` is the operator of the matrix `Matrix.rowStack V`, with its rows indexed
by `ι × n`. -/
theorem krausDilationOp_eq_toEuclideanLin (V : ι → Matrix n m ℂ) :
    krausDilationOp V = LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin ((rowStack V).submatrix (Equiv.prodComm ι n) id)) :=
  (rfl)

omit [DecidableEq ι] [DecidableEq n] in
/-- The `(k, i)` coordinate of `krausDilationOp V ξ` is the `i` coordinate of `V k ξ`. -/
@[simp]
theorem krausDilationOp_apply_apply (V : ι → Matrix n m ℂ) (ξ : EuclideanSpace ℂ m)
    (p : ι × n) : krausDilationOp V ξ p = ∑ j, V p.1 p.2 j * ξ j := by
  simp [krausDilationOp_eq_toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

omit [DecidableEq ι] [DecidableEq n] in
/-- The `j` coordinate of `(krausDilationOp V)† y` is `∑ k, ∑ i, conj (V k i j) * y (k, i)`. -/
@[simp]
theorem krausDilationOp_adjoint_apply (V : ι → Matrix n m ℂ) (y : EuclideanSpace ℂ (ι × n))
    (j : m) : (krausDilationOp V).adjoint y j = ∑ k, ∑ i, conj (V k i j) * y (k, i) := by
  classical
  rw [krausDilationOp_eq_toEuclideanLin, Matrix.adjoint_toContinuousLinearMap_toEuclideanLin]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- **Kraus maps as Stinespring dilations.** `(ℂ^(ι × n), krausDilationRep ι n, krausDilationOp V)`
dilates the Kraus map of `V`: `krausMap V a = (krausDilationOp V)† ∘ krausDilationRep ι n a ∘
krausDilationOp V`. -/
theorem krausMap_dilation_eq (V : ι → Matrix n m ℂ) (a : CStarMatrix n n ℂ) :
    (krausMap V).compToEuclideanCLM a =
      (krausDilationOp V).adjoint.comp
        ((krausDilationRep ι n a).comp (krausDilationOp V)) := by
  -- The matrix identity: congruence of the block diagonal matrix `1_ι ⊗ a` by the row stack.
  have h : ((rowStack V).submatrix (Equiv.prodComm ι n) id)ᴴ *
      ((1 : Matrix ι ι ℂ) ⊗ₖ ofMatrix.symm a) * (rowStack V).submatrix (Equiv.prodComm ι n) id =
        ∑ k, (V k)ᴴ * ofMatrix.symm a * V k := by
    rw [one_kronecker, reindex_apply, conjTranspose_submatrix, Equiv.prodComm_symm,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id,
      conjTranspose_rowStack_mul_blockDiagonal_mul_rowStack]
  apply ContinuousLinearMap.coe_injective
  -- Write both sides as operators of matrices.
  rw [CompletelyPositiveMap.compToEuclideanCLM_apply, krausMap_apply,
    CStarMatrix.coe_toEuclideanCLM_eq_toEuclideanLin, Equiv.symm_apply_apply, ← h,
    krausDilationOp_eq_toEuclideanLin, adjoint_toContinuousLinearMap_toEuclideanLin,
    krausDilationRep_apply]
  -- Composition of the operators is multiplication of the matrices.
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toLpLin_mul (q := 2), toLpLin_mul (q := 2),
    LinearMap.comp_assoc]

/-- The inner product of `y` with a vector `π(a) W ξ` of the Kraus dilation, as an explicit sum. -/
private theorem inner_krausDilationRep_krausDilationOp (V : ι → Matrix n m ℂ)
    (y : EuclideanSpace ℂ (ι × n)) (a : CStarMatrix n n ℂ) (ξ : EuclideanSpace ℂ m) :
    ⟪y, krausDilationRep ι n a (krausDilationOp V ξ)⟫_ℂ =
      ∑ r, ∑ s, ∑ l, a r s * ξ l * ∑ k, conj (y (k, r)) * V k s l := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, krausDilationRep_apply_apply,
    krausDilationOp_apply_apply, RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul]
  -- Move the Kraus index `k` from the outermost to the innermost sum.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

end Matrix

namespace LinearIndependent

open Matrix

/-- The Stinespring dilation of the Kraus map of a linearly independent Kraus family is minimal:
the vectors `krausDilationRep ι n a (krausDilationOp V ξ)` span `ℂ^(ι × n)`. -/
theorem krausMap_dilation_minimal {V : ι → Matrix n m ℂ}
    (hV : LinearIndependent ℂ V) :
    (Submodule.span ℂ {x | ∃ (a : CStarMatrix n n ℂ) (ξ : EuclideanSpace ℂ m),
      x = krausDilationRep ι n a (krausDilationOp V ξ)}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_self, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  intro y hy
  -- Test `y` against `e_rs` applied to `V e_l`.
  have h (r s : n) (l : m) : ∑ k, conj (y (k, r)) * V k s l = 0 := by
    have hmem : krausDilationRep ι n (ofMatrix (Matrix.single r s 1))
        (krausDilationOp V (EuclideanSpace.single l 1)) ∈
          Submodule.span ℂ {x | ∃ (a : CStarMatrix n n ℂ) (ξ : EuclideanSpace ℂ m),
            x = krausDilationRep ι n a (krausDilationOp V ξ)} :=
      Submodule.subset_span ⟨_, _, rfl⟩
    have := Submodule.inner_left_of_mem_orthogonal hmem hy
    rw [inner_krausDilationRep_krausDilationOp] at this
    simpa [Matrix.single_apply, ite_and, Finset.sum_ite_eq] using this
  have hc (r : n) (k : ι) : conj (y (k, r)) = 0 :=
    Fintype.linearIndependent_iff.mp hV (fun k => conj (y (k, r)))
      (by ext s l; simpa [Matrix.sum_apply] using h r s l) k
  ext ⟨k, r⟩
  simpa using hc r k

end LinearIndependent

namespace Matrix

/-- **Minimal Kraus dilations.** For nonempty `n`, the Stinespring dilation
`(ℂ^(ι × n), krausDilationRep ι n, krausDilationOp V)` of the Kraus map of `V` is minimal exactly
when the Kraus operators `V k` are linearly independent. For empty `n` the space `ℂ^(ι × n)` is
zero, so the dilation is minimal for every family. -/
theorem krausMap_dilation_minimal_iff [Nonempty n] (V : ι → Matrix n m ℂ) :
    (Submodule.span ℂ {x | ∃ (a : CStarMatrix n n ℂ) (ξ : EuclideanSpace ℂ m),
      x = krausDilationRep ι n a (krausDilationOp V ξ)}).topologicalClosure = ⊤ ↔
      LinearIndependent ℂ V := by
  refine ⟨fun htop => ?_, LinearIndependent.krausMap_dilation_minimal⟩
  rw [Submodule.topologicalClosure_eq_self] at htop
  obtain ⟨r₀⟩ := ‹Nonempty n›
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc' (s : n) (l : m) : ∑ k, c k * V k s l = 0 := by
    simpa [Matrix.sum_apply] using congr($hc s l)
  -- A linear relation `∑ c k • V k = 0` gives a vector orthogonal to the dilation space.
  let y : EuclideanSpace ℂ (ι × n) :=
    WithLp.toLp 2 fun p => if p.2 = r₀ then conj (c p.1) else 0
  have hle : Submodule.span ℂ {x | ∃ (a : CStarMatrix n n ℂ) (ξ : EuclideanSpace ℂ m),
      x = krausDilationRep ι n a (krausDilationOp V ξ)} ≤
        LinearMap.ker (innerₛₗ ℂ y) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ξ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply,
      inner_krausDilationRep_krausDilationOp]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hr : r = r₀ <;> simp [y, hr, hc']
  have hy : y = 0 := inner_self_eq_zero.mp (hle (htop ▸ Submodule.mem_top))
  simpa [y] using congr($hy (k, r₀))

end Matrix

namespace LinearIndependent

open Matrix

/-- For a linearly independent Kraus family `V`, the unitary from the canonical Stinespring space
of the Kraus map of `V` onto the minimal Kraus dilation `ℂ^(ι × n)`. It sends the Stinespring
operator to `krausDilationOp V` and intertwines the Stinespring representation with
`krausDilationRep ι n`. -/
noncomputable def krausStinespringEquiv {V : ι → Matrix n m ℂ} (hV : LinearIndependent ℂ V) :
    (krausMap V).compToEuclideanCLM.Stinespring ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × n) :=
  (krausMap V).compToEuclideanCLM.stinespringEquiv (krausDilationRep ι n).toNonUnitalStarAlgHom
    (krausDilationOp V) (krausMap_dilation_eq V) hV.krausMap_dilation_minimal

/-- `krausStinespringEquiv` sends the Stinespring operator to `krausDilationOp V`. -/
@[simp]
theorem krausStinespringEquiv_stinespringOp {V : ι → Matrix n m ℂ} (hV : LinearIndependent ℂ V)
    (ξ : EuclideanSpace ℂ m) :
    krausStinespringEquiv hV ((krausMap V).compToEuclideanCLM.stinespringOp ξ) =
      krausDilationOp V ξ :=
  (krausMap V).compToEuclideanCLM.stinespringEquiv_stinespringOp
    (krausDilationRep ι n).toNonUnitalStarAlgHom (krausDilationOp V) (krausMap_dilation_eq V)
    hV.krausMap_dilation_minimal ξ

/-- `krausStinespringEquiv` intertwines the Stinespring representation with `krausDilationRep ι n`.
-/
@[simp]
theorem krausStinespringEquiv_intertwines {V : ι → Matrix n m ℂ} (hV : LinearIndependent ℂ V)
    (a : CStarMatrix n n ℂ) (x : (krausMap V).compToEuclideanCLM.Stinespring) :
    krausStinespringEquiv hV ((krausMap V).compToEuclideanCLM.stinespringHom a x) =
      krausDilationRep ι n a (krausStinespringEquiv hV x) :=
  (krausMap V).compToEuclideanCLM.stinespringEquiv_intertwines
    (krausDilationRep ι n).toNonUnitalStarAlgHom (krausDilationOp V) (krausMap_dilation_eq V)
    hV.krausMap_dilation_minimal a x

/-- `krausStinespringEquiv` on a canonical generator of the Stinespring space. -/
@[simp]
theorem krausStinespringEquiv_apply_coe {V : ι → Matrix n m ℂ} (hV : LinearIndependent ℂ V)
    (t : CStarMatrix n n ℂ ⊗[ℂ] EuclideanSpace ℂ m) :
    krausStinespringEquiv hV ((krausMap V).compToEuclideanCLM.toPreStinespring t :
        (krausMap V).compToEuclideanCLM.Stinespring) =
      (krausDilationRep ι n).toNonUnitalStarAlgHom.stinespringLiftLinear (krausDilationOp V) t :=
  (krausMap V).compToEuclideanCLM.stinespringEquiv_apply_coe
    (krausDilationRep ι n).toNonUnitalStarAlgHom (krausDilationOp V) (krausMap_dilation_eq V)
    hV.krausMap_dilation_minimal t

/-- The inverse of `krausStinespringEquiv` sends `krausDilationOp V` to the Stinespring operator.
-/
@[simp]
theorem krausStinespringEquiv_symm_krausDilationOp {V : ι → Matrix n m ℂ}
    (hV : LinearIndependent ℂ V) (ξ : EuclideanSpace ℂ m) :
    (krausStinespringEquiv hV).symm (krausDilationOp V ξ) =
      (krausMap V).compToEuclideanCLM.stinespringOp ξ :=
  (krausMap V).compToEuclideanCLM.stinespringEquiv_symm_apply_op
    (krausDilationRep ι n).toNonUnitalStarAlgHom (krausDilationOp V) (krausMap_dilation_eq V)
    hV.krausMap_dilation_minimal ξ

/-- The inverse of `krausStinespringEquiv` intertwines `krausDilationRep ι n` with the Stinespring
representation. -/
@[simp]
theorem krausStinespringEquiv_symm_intertwines {V : ι → Matrix n m ℂ}
    (hV : LinearIndependent ℂ V) (a : CStarMatrix n n ℂ) (y : EuclideanSpace ℂ (ι × n)) :
    (krausStinespringEquiv hV).symm (krausDilationRep ι n a y) =
      (krausMap V).compToEuclideanCLM.stinespringHom a ((krausStinespringEquiv hV).symm y) :=
  (krausMap V).compToEuclideanCLM.stinespringEquiv_symm_intertwines
    (krausDilationRep ι n).toNonUnitalStarAlgHom (krausDilationOp V) (krausMap_dilation_eq V)
    hV.krausMap_dilation_minimal a y

/-- Any unitary that sends the Stinespring operator to `krausDilationOp V` and intertwines the
Stinespring representation with `krausDilationRep ι n` equals `krausStinespringEquiv`. -/
theorem krausStinespringEquiv_unique {V : ι → Matrix n m ℂ} (hV : LinearIndependent ℂ V)
    (U : (krausMap V).compToEuclideanCLM.Stinespring ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × n))
    (hop : ∀ ξ, U ((krausMap V).compToEuclideanCLM.stinespringOp ξ) = krausDilationOp V ξ)
    (hrep : ∀ a x, U ((krausMap V).compToEuclideanCLM.stinespringHom a x) =
      krausDilationRep ι n a (U x)) :
    U = krausStinespringEquiv hV :=
  (krausMap V).compToEuclideanCLM.stinespringEquiv_unique
    (krausDilationRep ι n).toNonUnitalStarAlgHom (krausDilationOp V) (krausMap_dilation_eq V)
    hV.krausMap_dilation_minimal U hop hrep

end LinearIndependent

namespace CompletelyPositiveMap

/-- The minimal Stinespring space of a completely positive map `φ : M_n(ℂ) → M_m(ℂ)` has dimension
`rank(Choi φ) * n`: a Kraus decomposition of `φ` with as many operators as the rank of its Choi
matrix is linearly independent, so its dilation on `ℂ^(rank × n)` is minimal. -/
theorem finrank_stinespring_compToEuclideanCLM (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) :
    Module.finrank ℂ φ.compToEuclideanCLM.Stinespring =
      (TauCeti.choiMatrix (ofMatrix.symm ∘ φ ∘ ofMatrix)).rank * Fintype.card n := by
  obtain ⟨V, hV⟩ := φ.exists_krausMap_eq
  have hli : LinearIndependent ℂ V := by
    rw [← TauCeti.rank_choiMatrix_krausMap_eq_card_iff, hV, Fintype.card_fin]
  have h := hli.krausStinespringEquiv.toLinearEquiv.finrank_eq
  rwa [hV, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin] at h

end CompletelyPositiveMap

namespace Matrix

omit [DecidableEq ι] [DecidableEq n] in
/-- The minimal Stinespring space of the Kraus map of a family `V : ι → Matrix n m ℂ` has
dimension `d * Fintype.card n`, where `d` is the dimension of the span of the Kraus operators
`V k`. -/
theorem finrank_stinespring_compToEuclideanCLM_krausMap (V : ι → Matrix n m ℂ) :
    Module.finrank ℂ (krausMap V).compToEuclideanCLM.Stinespring =
      Module.finrank ℂ (Submodule.span ℂ (Set.range V)) * Fintype.card n := by
  classical
  rw [CompletelyPositiveMap.finrank_stinespring_compToEuclideanCLM,
    TauCeti.rank_choiMatrix_krausMap]

end Matrix

namespace LinearIndependent

omit [DecidableEq ι] [DecidableEq n] in
/-- The minimal Stinespring space of the Kraus map of a linearly independent family
`V : ι → Matrix n m ℂ` has dimension `Fintype.card ι * Fintype.card n`. -/
theorem finrank_stinespring_compToEuclideanCLM_krausMap {V : ι → Matrix n m ℂ}
    (hV : LinearIndependent ℂ V) :
    Module.finrank ℂ (Matrix.krausMap V).compToEuclideanCLM.Stinespring =
      Fintype.card ι * Fintype.card n := by
  rw [Matrix.finrank_stinespring_compToEuclideanCLM_krausMap, finrank_span_eq_card hV]

end LinearIndependent
