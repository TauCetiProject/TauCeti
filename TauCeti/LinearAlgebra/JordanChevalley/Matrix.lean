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
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.JordanChevalley.TensorProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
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
theorem semisimplePart_eq_self {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : semisimplePart C = C := by
  rw [semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_eq_self
    ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff C).2 hC), MulEquiv.symm_apply_apply]

/-- A semisimple matrix has trivial unipotent factor. -/
theorem unipotentPart_eq_one_of_isSemisimple {C : GL n K}
    (hC : Module.End.IsSemisimple (C : Matrix n n K).mulVecLin) : unipotentPart C = 1 := by
  rw [unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple
    ((LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff C).2 hC), map_one]

/-- A unipotent matrix has trivial semisimple factor. -/
theorem semisimplePart_eq_one_of_isUnipotent {C : GL n K}
    (hC : IsNilpotent ((C : Matrix n n K) - 1)) : semisimplePart C = 1 := by
  rw [semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_eq_one_of_isUnipotent
    ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ C).2 hC), map_one]

/-- A unipotent matrix is its own unipotent factor. -/
theorem unipotentPart_eq_self {C : GL n K}
    (hC : IsNilpotent ((C : Matrix n n K) - 1)) : unipotentPart C = C := by
  rw [unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_eq_self
    ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ _ C).2 hC), MulEquiv.symm_apply_apply]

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

/-- The semisimple factor is conjugation-equivariant. -/
theorem semisimplePart_conj (P C : GL n K) :
    semisimplePart (P * C * P⁻¹) = P * semisimplePart C * P⁻¹ := by
  refine (eq_semisimplePart_and_eq_unipotentPart (u := P * unipotentPart C * P⁻¹) ?_ ?_ ?_
    ?_).1.symm
  · rw [← LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff, map_mul, map_mul, map_inv,
      LinearMap.GeneralLinearGroup.isSemisimple_conj_iff,
      LinearMap.GeneralLinearGroup.isSemisimple_toLin_iff]
    exact isSemisimple_semisimplePart C
  · have hsub : ((P * unipotentPart C * P⁻¹ : GL n K) : Matrix n n K) - 1 =
        innerAut P ((unipotentPart C : Matrix n n K) - 1) := by
      simp [mul_sub, sub_mul, mul_assoc]
    rw [hsub]
    exact (isNilpotent_unipotentPart_sub_one C).map (innerAut P)
  · simp only [Commute, SemiconjBy, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (semisimplePart C), (commute_semisimplePart_unipotentPart C).eq, mul_assoc]
  · simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (semisimplePart C), semisimplePart_mul_unipotentPart]

/-- The unipotent factor is conjugation-equivariant. -/
theorem unipotentPart_conj (P C : GL n K) :
    unipotentPart (P * C * P⁻¹) = P * unipotentPart C * P⁻¹ := by
  have h := semisimplePart_mul_unipotentPart (P * C * P⁻¹)
  rw [semisimplePart_conj] at h
  refine mul_left_cancel (h.trans ?_)
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (semisimplePart C), semisimplePart_mul_unipotentPart]

/-! ### Generalized eigenspaces -/

private lemma mul_pow_sub_of_semisimplePart_mulVecLin_eq (C : GL n K) (μ : K) {v : n → K}
    (hv : (semisimplePart C : Matrix n n K).mulVecLin v = μ • v) (k : ℕ) :
    (((C : Matrix n n K).mulVecLin - μ • 1) ^ k) v =
      μ ^ k • (((unipotentPart C : Matrix n n K).mulVecLin - 1) ^ k) v := by
  have hc : Commute (semisimplePart C : Matrix n n K) (unipotentPart C : Matrix n n K) :=
    (commute_semisimplePart_unipotentPart C).map (Units.coeHom _)
  have hcomm_u : Commute (semisimplePart C : Matrix n n K).mulVecLin
      ((unipotentPart C : Matrix n n K).mulVecLin - 1) := by
    refine Commute.sub_right ?_ (Commute.one_right _)
    rw [commute_iff_eq]
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simp only [mul_apply_eq_comp, mulVecLin_apply, mulVec_mulVec, hc.eq]
  have hstep (w : n → K) (hw : (semisimplePart C : Matrix n n K).mulVecLin w = μ • w) :
      ((C : Matrix n n K).mulVecLin - μ • 1) w =
        μ • ((unipotentPart C : Matrix n n K).mulVecLin - 1) w := by
    have hC : (C : Matrix n n K) =
        (unipotentPart C : Matrix n n K) * (semisimplePart C : Matrix n n K) := by
      rw [← hc.eq, ← Units.val_mul, semisimplePart_mul_unipotentPart]
    have hsw : (semisimplePart C : Matrix n n K) *ᵥ w = μ • w := by
      simpa [mulVecLin_apply] using hw
    ext i
    simp only [LinearMap.sub_apply, mulVecLin_apply, LinearMap.smul_apply, one_apply_eq_self,
      hC, ← mulVec_mulVec, hsw, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : (semisimplePart C : Matrix n n K).mulVecLin
        ((((unipotentPart C : Matrix n n K).mulVecLin - 1) ^ k) v) =
        μ • ((((unipotentPart C : Matrix n n K).mulVecLin - 1) ^ k) v) := by
      have h1 := LinearMap.congr_fun (hcomm_u.pow_right k).eq v
      simp only [mul_apply_eq_comp] at h1
      rw [h1, hv, map_smul]
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstep _ hsk, smul_smul, pow_succ,
      pow_succ', mul_apply_eq_comp]

/-- Over an algebraically closed field, an invertible matrix and its semisimple factor have the
same generalized eigenspaces. -/
theorem maxGenEigenspace_semisimplePart [IsAlgClosed K] (C : GL n K) (μ : K) :
    Module.End.maxGenEigenspace (semisimplePart C : Matrix n n K).mulVecLin μ =
      Module.End.maxGenEigenspace (C : Matrix n n K).mulVecLin μ := by
  let S := (semisimplePart C : Matrix n n K).mulVecLin
  let T := (C : Matrix n n K).mulVecLin
  have hle (ν : K) : Module.End.maxGenEigenspace S ν ≤ Module.End.maxGenEigenspace T ν := by
    intro v hv
    rw [(isSemisimple_semisimplePart C).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff] at hv
    obtain ⟨k, hk⟩ :=
      (Matrix.isNilpotent_mulVecLin_iff _).mpr (isNilpotent_unipotentPart_sub_one C)
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨k, ?_⟩
    have hsub : (unipotentPart C : Matrix n n K).mulVecLin - 1 =
        ((unipotentPart C : Matrix n n K) - 1).mulVecLin := by
      ext x i; simp
    rw [mul_pow_sub_of_semisimplePart_mulVecLin_eq C ν hv k, hsub, hk, LinearMap.zero_apply,
      smul_zero]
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
theorem semisimplePart_fromBlocksGL (g : GL n K) (h : GL m K) :
    semisimplePart (TauCeti.fromBlocksGL (g, h)) =
      TauCeti.fromBlocksGL (semisimplePart g, semisimplePart h) := by
  apply toLin.injective
  rw [toLin_semisimplePart, toLin_fromBlocksGL, toLin_fromBlocksGL, toLin_semisimplePart,
    toLin_semisimplePart, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.semisimplePart_prodMap]

/-- The unipotent factor of a block-diagonal matrix is computed blockwise. -/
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
theorem semisimplePart_kroneckerHom (g : GL n K) (h : GL m K) :
    semisimplePart (kroneckerHom (g, h)) = kroneckerHom (semisimplePart g, semisimplePart h) := by
  apply toLin.injective
  rw [toLin_semisimplePart, toLin_kroneckerHom, toLin_kroneckerHom, toLin_semisimplePart,
    toLin_semisimplePart, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv,
    LinearMap.GeneralLinearGroup.semisimplePart_tensorProduct]

/-- The unipotent factor of a Kronecker product is the Kronecker product of the unipotent
factors. -/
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
  rw [Matrix.minpoly_mulVecLin] at hsq
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq ?_
  rw [coe_inverseTranspose, ← Matrix.toLin'_apply']
  refine (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := n)).toAlgHom _
    _).trans ?_
  rw [Matrix.aeval_transpose, minpoly.aeval, Matrix.transpose_zero, map_zero]

private theorem jordanParts_inverseTranspose (C : GL n K) :
    inverseTranspose (semisimplePart C) = semisimplePart (inverseTranspose C) ∧
      inverseTranspose (unipotentPart C) = unipotentPart (inverseTranspose C) := by
  refine eq_semisimplePart_and_eq_unipotentPart
    (isSemisimple_inverseTranspose (isSemisimple_semisimplePart C)) ?_
    ((commute_semisimplePart_unipotentPart C).map inverseTranspose)
    (by rw [← map_mul, semisimplePart_mul_unipotentPart])
  obtain ⟨k, hk⟩ := isNilpotent_inv_unipotentPart_sub_one C
  refine ⟨k, ?_⟩
  rw [coe_inverseTranspose, ← Matrix.transpose_one, ← Matrix.transpose_sub,
    ← Matrix.transpose_pow, hk, Matrix.transpose_zero]

/-- The semisimple factor of an inverse transpose is the inverse transpose of the semisimple
factor. -/
theorem semisimplePart_inverseTranspose (C : GL n K) :
    semisimplePart (inverseTranspose C) = inverseTranspose (semisimplePart C) :=
  (jordanParts_inverseTranspose C).1.symm

/-- The unipotent factor of an inverse transpose is the inverse transpose of the unipotent
factor. -/
theorem unipotentPart_inverseTranspose (C : GL n K) :
    unipotentPart (inverseTranspose C) = inverseTranspose (unipotentPart C) :=
  (jordanParts_inverseTranspose C).2.symm

end Matrix.GeneralLinearGroup
