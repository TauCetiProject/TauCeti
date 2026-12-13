/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.GeneralLinearGroup.TensorProduct
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.ScalarOn
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Commute
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.JordanChevalley.TensorProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# The multiplicative Jordan–Chevalley decomposition of invertible matrices

For an invertible matrix `C : GL n K` over a perfect field `K`, this file transports the
multiplicative Jordan–Chevalley decomposition `LinearMap.GeneralLinearGroup.semisimplePart` /
`LinearMap.GeneralLinearGroup.unipotentPart` of `Matrix.GeneralLinearGroup.toLin C` back to
matrices, giving the commuting factorization `C = Cₛ Cᵤ` with `Cₛ` semisimple and `Cᵤ - 1`
nilpotent.

## Main definitions

* `Matrix.GeneralLinearGroup.semisimplePart`: the semisimple factor `Cₛ`.
* `Matrix.GeneralLinearGroup.unipotentPart`: the unipotent factor `Cᵤ`.

## Main results

* `Matrix.GeneralLinearGroup.semisimplePart_mul_unipotentPart`,
  `Matrix.GeneralLinearGroup.commute_semisimplePart_unipotentPart`,
  `Matrix.GeneralLinearGroup.isSemisimple_semisimplePart`,
  `Matrix.GeneralLinearGroup.isNilpotent_unipotentPart_sub_one`: the defining properties, and
  `Matrix.GeneralLinearGroup.eq_semisimplePart_and_eq_unipotentPart`: their uniqueness.
* `Matrix.GeneralLinearGroup.maxGenEigenspace_semisimplePart`: over an algebraically closed
  field, `Cₛ` and `C` have the same generalized eigenspaces.
* `Matrix.GeneralLinearGroup.semisimplePart_conj`, `semisimplePart_fromBlocksGL`,
  `semisimplePart_kroneckerHom`, `semisimplePart_inverseTranspose` and their unipotent
  counterparts: compatibility with conjugation, block-diagonal sums, Kronecker products and
  inverse transposes.
* `Matrix.GeneralLinearGroup.toLin_fromBlocksGL`, `Matrix.GeneralLinearGroup.toLin_kroneckerHom`,
  `Matrix.GeneralLinearGroup.isSemisimple_inverseTranspose`: the transport of block-diagonal
  sums and Kronecker products to automorphisms, and semisimplicity of inverse transposes.
-/

public section

open Matrix

open scoped Kronecker TensorProduct

namespace LinearMap.GeneralLinearGroup

/-- An invertible matrix is semisimple in its natural representation exactly when its matrix
acts semisimply on column vectors. -/
theorem isSemisimple_toLin_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (g : GL m R) :
    IsSemisimple (Matrix.GeneralLinearGroup.toLin g) ↔
      Module.End.IsSemisimple (g : Matrix m m R).mulVecLin := by
  rw [isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]

end LinearMap.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] [PerfectField K] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- The semisimple factor `Cₛ` of the multiplicative Jordan–Chevalley decomposition `C = Cₛ Cᵤ`
of an invertible matrix. -/
noncomputable def semisimplePart (C : GL n K) : GL n K :=
  toLin.symm (LinearMap.GeneralLinearGroup.semisimplePart (toLin C))

/-- The unipotent factor `Cᵤ` of the multiplicative Jordan–Chevalley decomposition `C = Cₛ Cᵤ`
of an invertible matrix. -/
noncomputable def unipotentPart (C : GL n K) : GL n K :=
  toLin.symm (LinearMap.GeneralLinearGroup.unipotentPart (toLin C))

/-- `toLin` carries the matrix semisimple factor to the semisimple factor of `toLin C`. -/
theorem toLin_semisimplePart (C : GL n K) :
    toLin (semisimplePart C) = LinearMap.GeneralLinearGroup.semisimplePart (toLin C) :=
  toLin.apply_symm_apply _

/-- `toLin` carries the matrix unipotent factor to the unipotent factor of `toLin C`. -/
theorem toLin_unipotentPart (C : GL n K) :
    toLin (unipotentPart C) = LinearMap.GeneralLinearGroup.unipotentPart (toLin C) :=
  toLin.apply_symm_apply _

/-- The semisimple and unipotent factors multiply to the original matrix. -/
@[simp]
theorem semisimplePart_mul_unipotentPart (C : GL n K) :
    semisimplePart C * unipotentPart C = C := by
  simp only [semisimplePart, unipotentPart, ← map_mul,
    LinearMap.GeneralLinearGroup.semisimplePart_mul_unipotentPart, MulEquiv.symm_apply_apply]

/-- The semisimple and unipotent factors commute. -/
theorem commute_semisimplePart_unipotentPart (C : GL n K) :
    Commute (semisimplePart C) (unipotentPart C) :=
  (LinearMap.GeneralLinearGroup.commute_semisimplePart_unipotentPart (toLin C)).map
    toLin.symm.toMonoidHom

/-- The semisimple factor acts semisimply on column vectors. -/
theorem isSemisimple_semisimplePart (C : GL n K) :
    Module.End.IsSemisimple (semisimplePart C : Matrix n n K).mulVecLin := by
  rw [← LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff, toLin_semisimplePart]
  exact LinearMap.GeneralLinearGroup.isSemisimple_semisimplePart _

/-- The unipotent factor minus the identity is nilpotent. -/
theorem isNilpotent_unipotentPart_sub_one (C : GL n K) :
    IsNilpotent ((unipotentPart C : Matrix n n K) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff, toLin_unipotentPart]
  exact LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart _

/-- The inverse of the unipotent factor is unipotent. -/
theorem isNilpotent_inv_unipotentPart_sub_one (C : GL n K) :
    IsNilpotent ((((unipotentPart C)⁻¹ : GL n K) : Matrix n n K) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff, map_inv, toLin_unipotentPart]
  exact (LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart _).inv

/-- Uniqueness of the multiplicative Jordan–Chevalley decomposition: a commuting factorization
`C = s u` with `s` semisimple and `u - 1` nilpotent is `C = Cₛ Cᵤ`. -/
theorem eq_semisimplePart_and_eq_unipotentPart {C s u : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin)
    (hu : IsNilpotent ((u : Matrix n n K) - 1)) (hc : Commute s u) (hmul : s * u = C) :
    s = semisimplePart C ∧ u = unipotentPart C := by
  have hjd := (LinearMap.GeneralLinearGroup.eq_jordanDecomposition_iff (toLin C) (toLin s)
    (toLin u)).2 ⟨(LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff s).2 hs,
      (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ u).2 hu,
      hc.map toLin.toMonoidHom, by rw [← map_mul, hmul]⟩
  refine ⟨toLin.injective ?_, toLin.injective ?_⟩
  · rw [toLin_semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_def, ← hjd]
  · rw [toLin_unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_def, ← hjd]

/-- A semisimple matrix is its own semisimple factor. -/
@[simp]
theorem semisimplePart_eq_self {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : semisimplePart C = C := by
  rw [semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_eq_self
    ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff C).2 hC), MulEquiv.symm_apply_apply]

/-- A semisimple matrix has trivial unipotent factor. -/
@[simp]
theorem unipotentPart_eq_one_of_isSemisimple {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : unipotentPart C = 1 := by
  rw [unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple
    ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff C).2 hC), map_one]

/-- A unipotent matrix has trivial semisimple factor. -/
@[simp]
theorem semisimplePart_eq_one_of_isUnipotent {C : GL n K}
    (hC : IsNilpotent ((C : Matrix n n K) - 1)) : semisimplePart C = 1 := by
  rw [semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_eq_one_of_isUnipotent
    ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ C).2 hC), map_one]

/-- A unipotent matrix is its own unipotent factor. -/
@[simp]
theorem unipotentPart_eq_self {C : GL n K}
    (hC : IsNilpotent ((C : Matrix n n K) - 1)) : unipotentPart C = C := by
  rw [unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_eq_self
    ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ C).2 hC), MulEquiv.symm_apply_apply]

/-- The logarithm of the unipotent factor stays nilpotent after mapping coefficients. -/
theorem isNilpotent_map_log_unipotentPart [CharZero K] {R : Type*} [CommRing R]
    (C : GL n K) (f : K →+* R) :
    IsNilpotent ((IsNilpotent.log (unipotentPart C : Matrix n n K)).map f) :=
  (IsNilpotent.isNilpotent_log (isNilpotent_unipotentPart_sub_one C)).map f.mapMatrix

/-- Scalar multiples of the unipotent logarithm are nilpotent after extending scalars. -/
theorem isNilpotent_scalar_mul_map_log_unipotentPart [CharZero K] {R : Type*} [CommRing R]
    (C : GL n K) (f : K →+* R) (r : R) :
    IsNilpotent (Matrix.scalar n r * (IsNilpotent.log (unipotentPart C : Matrix n n K)).map f) := by
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  exact (isNilpotent_map_log_unipotentPart C f).smul r

/-- The semisimple factor commutes with the logarithm of the unipotent factor. -/
theorem commute_semisimplePart_log_unipotentPart [CharZero K] (C : GL n K) :
    Commute (semisimplePart C : Matrix n n K)
      (IsNilpotent.log (unipotentPart C : Matrix n n K)) := by
  have hsub : Commute (semisimplePart C : Matrix n n K) ((unipotentPart C : Matrix n n K) - 1) :=
    ((commute_semisimplePart_unipotentPart C).map (Units.coeHom _)).sub_right
      (Commute.one_right _)
  rw [IsNilpotent.log_def]
  exact Commute.sum_right _ _ _ fun i _ ↦ (hsub.pow_right i).smul_right _

/-! ### Conjugation -/

omit [PerfectField K] [Fintype n] [DecidableEq n] in
private theorem congrLinearEquiv_toLinearEquiv (P C : LinearMap.GeneralLinearGroup K (n → K)) :
    LinearMap.GeneralLinearGroup.congrLinearEquiv P.toLinearEquiv C = P * C * P⁻¹ := by
  rw [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply]
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv K (n → K)
  -- Convert composition of equivalences into multiplication in the general linear group.
  change e.symm (e P * e C * (e P)⁻¹) = _
  rw [← map_mul, ← map_inv, ← map_mul, e.symm_apply_apply]

/-- The semisimple factor is conjugation-equivariant. -/
theorem semisimplePart_conj (P C : GL n K) :
    semisimplePart (P * C * P⁻¹) = P * semisimplePart C * P⁻¹ := by
  apply toLin.injective
  simp only [toLin_semisimplePart, map_mul, map_inv, ← congrLinearEquiv_toLinearEquiv,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv]

/-- The unipotent factor is conjugation-equivariant. -/
theorem unipotentPart_conj (P C : GL n K) :
    unipotentPart (P * C * P⁻¹) = P * unipotentPart C * P⁻¹ := by
  apply toLin.injective
  simp only [toLin_unipotentPart, map_mul, map_inv, ← congrLinearEquiv_toLinearEquiv,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.unipotentPart_congrLinearEquiv]

/-! ### Generalized eigenspaces -/

/-- Over an algebraically closed field, an invertible matrix and its semisimple factor have the
same generalized eigenspaces. -/
theorem maxGenEigenspace_semisimplePart [IsAlgClosed K] (C : GL n K) (μ : K) :
    Module.End.maxGenEigenspace (semisimplePart C : Matrix n n K).mulVecLin μ =
      Module.End.maxGenEigenspace (C : Matrix n n K).mulVecLin μ := by
  let S := (semisimplePart C : Matrix n n K).mulVecLin
  let T := (C : Matrix n n K).mulVecLin
  let U := (unipotentPart C : Matrix n n K).mulVecLin
  have hSU : S * U = T := by
    -- Bundle the matrix actions in the multiplicative map to endomorphisms.
    change mulVecModuleEnd (R := K) (semisimplePart C : Matrix n n K) *
      mulVecModuleEnd (R := K) (unipotentPart C : Matrix n n K) =
        mulVecModuleEnd (R := K) (C : Matrix n n K)
    rw [← map_mul, ← Units.val_mul, semisimplePart_mul_unipotentPart]
  have hc : Commute S U := by
    simpa [S, U, mulVecModuleEnd_apply] using
      ((commute_semisimplePart_unipotentPart C).map (Units.coeHom _)).map
        (mulVecModuleEnd (n := n) (R := K))
  have hU : Module.End.maxGenEigenspace U 1 = ⊤ := by
    have hsub : U - 1 = ((unipotentPart C : Matrix n n K) - 1).mulVecLin := by
      ext x i
      simp [U]
    obtain ⟨k, hk⟩ :=
      (Matrix.isNilpotent_mulVecLin_iff _).mpr (isNilpotent_unipotentPart_sub_one C)
    rw [eq_top_iff]
    intro v _
    refine (Module.End.mem_maxGenEigenspace U 1 v).mpr ⟨k, ?_⟩
    rw [one_smul, hsub, hk, LinearMap.zero_apply]
  have hle (ν : K) : Module.End.maxGenEigenspace S ν ≤ Module.End.maxGenEigenspace T ν := by
    simpa [hU, hSU, Module.End.maxGenEigenspace] using
      Module.End.genEigenspace_inf_le_mul S U ν 1 ⊤ ⊤ hc
  let R := ⨆ ν ∈ ({μ}ᶜ : Set K), Module.End.maxGenEigenspace S ν
  have hsup : Module.End.maxGenEigenspace S μ ⊔ R = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top S, iSup_le_iff]
    intro ν
    rcases eq_or_ne ν μ with rfl | hne
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂ (f := fun ν (_ : ν ∈ ({μ}ᶜ : Set K)) ↦
        Module.End.maxGenEigenspace S ν) ν hne)
  have hdisj : Disjoint (Module.End.maxGenEigenspace T μ) R :=
    ((Module.End.independent_maxGenEigenspace T).disjoint_biSup
      (x := μ) (y := ({μ}ᶜ : Set K)) (by simp)).mono_right (iSup₂_mono fun ν _ ↦ hle ν)
  refine le_antisymm (hle μ) ?_
  calc
    Module.End.maxGenEigenspace T μ
        = (Module.End.maxGenEigenspace S μ ⊔ R) ⊓ Module.End.maxGenEigenspace T μ := by
      rw [hsup, top_inf_eq]
    _ = Module.End.maxGenEigenspace S μ ⊔ (R ⊓ Module.End.maxGenEigenspace T μ) :=
      sup_inf_assoc_of_le _ (hle μ)
    _ ≤ Module.End.maxGenEigenspace S μ := by rw [hdisj.symm.eq_bot, sup_bot_eq]

/-! ### Block-diagonal sums -/

omit [PerfectField K] in
/-- Under `Matrix.GeneralLinearGroup.toLin`, a block-diagonal invertible matrix is the product
automorphism of the blocks, transported along `(m ⊕ n → K) ≃ (m → K) × (n → K)`. -/
theorem toLin_fromBlocksGL (g : GL n K) (h : GL m K) :
    toLin (TauCeti.fromBlocksGL (g, h)) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv
        (LinearEquiv.sumArrowLequivProdArrow n m K K).symm
        (LinearMap.GeneralLinearGroup.prodMap (toLin g) (toLin h)) := by
  apply Units.ext
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rcases i with i | j <;>
    simp [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply, TauCeti.coe_fromBlocksGL,
      Matrix.mulVec, dotProduct]

/-- The semisimple factor of a block-diagonal matrix is computed blockwise. -/
@[simp]
theorem semisimplePart_fromBlocksGL (g : GL n K) (h : GL m K) :
    semisimplePart (TauCeti.fromBlocksGL (g, h)) =
      TauCeti.fromBlocksGL (semisimplePart g, semisimplePart h) := by
  apply toLin.injective
  rw [toLin_semisimplePart, toLin_fromBlocksGL, toLin_fromBlocksGL, toLin_semisimplePart,
    toLin_semisimplePart, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.semisimplePart_prodMap]

/-- The unipotent factor of a block-diagonal matrix is computed blockwise. -/
@[simp]
theorem unipotentPart_fromBlocksGL (g : GL n K) (h : GL m K) :
    unipotentPart (TauCeti.fromBlocksGL (g, h)) =
      TauCeti.fromBlocksGL (unipotentPart g, unipotentPart h) := by
  apply toLin.injective
  rw [toLin_unipotentPart, toLin_fromBlocksGL, toLin_fromBlocksGL, toLin_unipotentPart,
    toLin_unipotentPart, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.unipotentPart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.unipotentPart_prodMap]

/-! ### Kronecker products -/

omit [PerfectField K] in
/-- Under `Matrix.GeneralLinearGroup.toLin`, a Kronecker product of invertible matrices is the
tensor product automorphism, transported along the identification of the tensor product of the
standard bases with the standard basis of `n × m → K`. -/
theorem toLin_kroneckerHom (g : GL n K) (h : GL m K) :
    toLin (kroneckerHom (g, h)) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv
        (((Pi.basisFun K n).tensorProduct (Pi.basisFun K m)).equiv (Pi.basisFun K (n × m))
          (Equiv.refl _))
        (LinearMap.GeneralLinearGroup.tensorProduct (toLin g) (toLin h)) := by
  let b₁ := Pi.basisFun K n
  let b₂ := Pi.basisFun K m
  let e := (b₁.tensorProduct b₂).equiv (Pi.basisFun K (n × m)) (Equiv.refl _)
  have he (A : Matrix n n K) (B : Matrix m m K) :
      e.toLinearMap ∘ₗ TensorProduct.map A.mulVecLin B.mulVecLin =
        (A ⊗ₖ B).mulVecLin ∘ₗ e.toLinearMap := by
    refine (b₁.tensorProduct b₂).ext fun p ↦ ?_
    have hpi (M : Matrix (n × m) (n × m) K) :
        M.mulVecLin = Matrix.toLin (Pi.basisFun K _) (Pi.basisFun K _) M := by
      rw [Matrix.toLin_eq_toLin', toLin'_apply']
    have hA : A.mulVecLin = Matrix.toLin b₁ b₁ A := by rw [Matrix.toLin_eq_toLin', toLin'_apply']
    have hB : B.mulVecLin = Matrix.toLin b₂ b₂ B := by rw [Matrix.toLin_eq_toLin', toLin'_apply']
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hA, hB, ← Matrix.toLin_kronecker, hpi]
    simp only [Matrix.toLin_self, map_sum, map_smul, e, LinearEquiv.coe_toLinearMap,
      Module.Basis.equiv_apply, Equiv.refl_apply]
  apply Units.ext
  refine LinearMap.ext fun v ↦ ?_
  have hv := LinearMap.congr_fun (he (g : Matrix n n K) (h : Matrix m m K)) (e.symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hv
  simpa [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.coe_tensorProduct, coe_toLin, e, b₁, b₂] using hv.symm

/-- The semisimple factor of a Kronecker product is the Kronecker product of the semisimple
factors. -/
@[simp]
theorem semisimplePart_kroneckerHom (g : GL n K) (h : GL m K) :
    semisimplePart (kroneckerHom (g, h)) = kroneckerHom (semisimplePart g, semisimplePart h) := by
  apply toLin.injective
  rw [toLin_semisimplePart, toLin_kroneckerHom, toLin_kroneckerHom, toLin_semisimplePart,
    toLin_semisimplePart, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.semisimplePart_tensorProduct]

/-- The unipotent factor of a Kronecker product is the Kronecker product of the unipotent
factors. -/
@[simp]
theorem unipotentPart_kroneckerHom (g : GL n K) (h : GL m K) :
    unipotentPart (kroneckerHom (g, h)) = kroneckerHom (unipotentPart g, unipotentPart h) := by
  apply toLin.injective
  rw [toLin_unipotentPart, toLin_kroneckerHom, toLin_kroneckerHom, toLin_unipotentPart,
    toLin_unipotentPart, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.unipotentPart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.unipotentPart_tensorProduct]

/-! ### Inverse transposes -/

omit [PerfectField K] in
/-- The inverse transpose of a semisimple invertible matrix is semisimple. -/
theorem isSemisimple_inverseTranspose {s : GL n K}
    (hs : Module.End.IsSemisimple (s : Matrix n n K).mulVecLin) :
    Module.End.IsSemisimple (inverseTranspose s : Matrix n n K).mulVecLin := by
  have hs_inv : Module.End.IsSemisimple ((s⁻¹ : GL n K) : Matrix n n K).mulVecLin := by
    rw [← LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff, map_inv]
    exact ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff s).2 hs).inv
  have hsq := hs_inv.minpoly_squarefree
  rw [Matrix.minpoly_mulVecLin, ← Matrix.minpoly_transpose, ← Matrix.minpoly_mulVecLin,
    ← coe_inverseTranspose] at hsq
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval _ _)

private theorem jordanParts_inverseTranspose (C : GL n K) :
    inverseTranspose (semisimplePart C) = semisimplePart (inverseTranspose C) ∧
      inverseTranspose (unipotentPart C) = unipotentPart (inverseTranspose C) := by
  refine eq_semisimplePart_and_eq_unipotentPart
    (isSemisimple_inverseTranspose (isSemisimple_semisimplePart C)) ?_
    ((commute_semisimplePart_unipotentPart C).map inverseTranspose)
    (by rw [← map_mul, semisimplePart_mul_unipotentPart])
  rw [coe_inverseTranspose, ← Matrix.transpose_one, ← Matrix.transpose_sub,
    Matrix.isNilpotent_transpose_iff]
  exact isNilpotent_inv_unipotentPart_sub_one C

/-- The semisimple factor of an inverse transpose is the inverse transpose of the semisimple
factor. -/
@[simp]
theorem semisimplePart_inverseTranspose (C : GL n K) :
    semisimplePart (inverseTranspose C) = inverseTranspose (semisimplePart C) :=
  (jordanParts_inverseTranspose C).1.symm

/-- The unipotent factor of an inverse transpose is the inverse transpose of the unipotent
factor. -/
@[simp]
theorem unipotentPart_inverseTranspose (C : GL n K) :
    unipotentPart (inverseTranspose C) = inverseTranspose (unipotentPart C) :=
  (jordanParts_inverseTranspose C).2.symm

end Matrix.GeneralLinearGroup

namespace Matrix

open Module.End

variable {K R n : Type*} [Field K] [CommSemiring R] [Algebra K R] [Fintype n]

/-- Over an algebraically closed field, an invertible matrix and its semisimple factor have the
same generalized eigenspaces, so `Matrix.scalarOn` does not distinguish them. -/
theorem scalarOn_semisimplePart [DecidableEq n] [IsAlgClosed K] (C : GL n K) (φ : K → R) :
    (GeneralLinearGroup.semisimplePart C : Matrix n n K).scalarOn φ =
      (C : Matrix n n K).scalarOn φ := by
  refine (eq_scalarOn_iff (iSup_maxGenEigenspace_eq_top _) φ _).2 fun μ v hv ↦ ?_
  rw [← GeneralLinearGroup.maxGenEigenspace_semisimplePart] at hv
  exact scalarOn_mulVec_of_mem_maxGenEigenspace (iSup_maxGenEigenspace_eq_top _) φ hv


end Matrix
