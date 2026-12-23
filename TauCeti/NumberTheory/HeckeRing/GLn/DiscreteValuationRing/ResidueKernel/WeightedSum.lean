/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Submodule.QPochhammer
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel

/-!
# Weighted sums over the subspaces of the residue space

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and finite residue
field `k` with `q` elements, and let `ι` be a finite index set. For each subspace `U` of `k^ι` let
`γ_U ∈ GL_ι(K)` be the image of an integral matrix `A` with `A B = ϖ 1` for an integral `B`, whose
reduction has kernel `U`. These elements represent the single cosets of the minuscule double cosets
of `GL_ι(R)`, and the Hecke polynomial of `GL_ι` at `X` is a sum over `U` with the weights
`(-X) ^ dim U * q ^ (dim U choose 2)`.

For a matrix `y` over `K`, the product `y γ_U⁻¹` is integral exactly when `y` is integral and its
reduction kills `U`. So, by the `q`-binomial theorem, the total weight of the `U` for which
`y γ_U⁻¹` is integral is a `q`-Pochhammer product whose length is the dimension of the kernel of the
reduction of `y`. The kernels of `y` and of `yᵀ` differ in dimension by the difference of the two
sizes of `y`, which compares the sums for the two sizes.

## Main results

* `HeckeRing.GLn.exists_generalLinearGroup_residueKer_eq`: the elements `γ_U` exist, for any finite
  index type.
* `HeckeRing.GLn.forall_mul_inv_apply_mem_range_iff`: when `y γ⁻¹` is integral.
* `HeckeRing.GLn.map_det_eq_pow_finrank_residueKer`: an unramified character `χ` has the value
  `χ(π) ^ dim U` at `det γ_U`.
* `HeckeRing.GLn.sum_submodule_mul_ite_mul_inv_mem_range`: the total weight of the `U` for which
  `y γ_U⁻¹` is integral.
* `HeckeRing.GLn.sum_submodule_mul_ite_transpose_inv_mul_mem_range`: the comparison of the sums for
  the two sizes of a matrix.

## Attribution

Adapted from `New.v_mul_inv_le_one_iff` in `src/Lib/Weil/Unramified/HeckeGL.lean`, and from the
private `New.SiegelWeil.sum_heckePolyCoeff_mul_ite_integral_eq` and steps of
`New.SiegelWeil.heckePolyOp_pairWeilTarget` in `src/Lib/Weil/Unramified/HeckeTransfer.lean`, of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There `R` is
the ring of integers of a completion of a number field, and the weights are complex numbers.
-/

public section

open IsLocalRing Matrix Module TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R}
  {a ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Integrality of `y γ⁻¹` and the kernel of the reduction.** Let `γ ∈ GL_ι(K)` be the image of an
integral matrix `A` with `A B = ϖ 1` for an integral `B`. For a matrix `y` over `K`, the matrix
`y γ⁻¹` is integral exactly when `y` is the image of an integral matrix `Y` whose reduction kills
the kernel of the reduction of `A`. -/
theorem forall_mul_inv_apply_mem_range_iff (hϖ : Irreducible ϖ) {γ : GL ι K} {A B : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = γ) (hAB : A * B = ϖ • 1) (y : Matrix a ι K) :
    (∀ i j, (y * ((γ⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈ (algebraMap R K).range) ↔
      ∃ Y : Matrix a ι R, Y.map (algebraMap R K) = y ∧
        A.residueKer ≤ LinearMap.ker (Y.map (residue R)).mulVecLin := by
  have hmap (M : Matrix a ι R) (N : Matrix ι ι R) :
      (M * N).map (algebraMap R K) = M.map (algebraMap R K) * N.map (algebraMap R K) :=
    Matrix.map_mul
  constructor
  · intro h
    choose Z hZ using fun i j ↦ RingHom.mem_range.1 (h i j)
    have hZ' : (Matrix.of Z).map (algebraMap R K) = y * ((γ⁻¹ : GL ι K) : Matrix ι ι K) :=
      Matrix.ext hZ
    refine ⟨Matrix.of Z * A, ?_, fun v hv ↦ ?_⟩
    · rw [hmap, hZ', hA, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.mul_one]
    · rw [mem_residueKer] at hv
      rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.map_mul, ← mulVec_mulVec, hv, mulVec_zero]
  · rintro ⟨Y, rfl, hker⟩
    have hBA : B * A = ϖ • 1 :=
      (mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)).1 hAB
    have hϖ0 : residue R ϖ = 0 := (residue_eq_zero_iff ϖ).2 hϖ.not_isUnit
    -- the columns of the reduction of `B` lie in the kernel of that of `A`, so in that of `Y`
    have hYB : (Y * B).map (residue R) = 0 := by
      ext i j
      have hcol : (B.map (residue R)).col j ∈ A.residueKer := by
        rw [mem_residueKer]
        ext k
        have h := congrFun (congrFun (congrArg (fun M ↦ M.map (residue R)) hAB) k) j
        simpa [Matrix.map_mul, Matrix.mul_apply, mulVec, dotProduct, hϖ0] using h
      have h0 := congrFun (LinearMap.mem_ker.1 (hker hcol)) i
      rw [Matrix.map_mul]
      simpa [Matrix.mul_apply, mulVec, dotProduct] using h0
    have hdvd (i : a) (j : ι) : ϖ ∣ (Y * B) i j := by
      rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff]
      exact congrFun (congrFun hYB i) j
    choose Z hZ using hdvd
    have hYBZ : Y * B = ϖ • Matrix.of Z := Matrix.ext hZ
    -- `ϖ Y = Y B A = ϖ Z A`
    have hY : Y = Matrix.of Z * A := by
      have h : ϖ • Y = ϖ • (Matrix.of Z * A) := by
        rw [← Matrix.smul_mul, ← hYBZ, Matrix.mul_assoc, hBA, Matrix.mul_smul, Matrix.mul_one]
      ext i j
      exact mul_left_cancel₀ hϖ.ne_zero (congrFun (congrFun h i) j)
    intro i j
    have hZ' : Y.map (algebraMap R K) * ((γ⁻¹ : GL ι K) : Matrix ι ι K) =
        (Matrix.of Z).map (algebraMap R K) := by
      rw [hY, hmap, hA, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mul_one]
    rw [hZ']
    exact ⟨Z i j, rfl⟩

/-- **Representatives for the subspaces of the residue space**, for any finite index type `ι`.
Every subspace `U` of `k^ι` is the kernel of the reduction of an integral matrix `A` with
`A B = ϖ 1` for an integral `B`, and `A` is the matrix of some `γ ∈ GL_ι(K)`. -/
theorem exists_generalLinearGroup_residueKer_eq (hϖ : Irreducible ϖ)
    (hinj : Function.Injective (algebraMap R K))
    (U : Submodule (ResidueField R) (ι → ResidueField R)) :
    ∃ (γ : GL ι K) (A B : Matrix ι ι R),
      A.map (algebraMap R K) = γ ∧ A * B = ϖ • 1 ∧ A.residueKer = U := by
  let e := Fintype.equivFin ι
  let L : (ι → ResidueField R) ≃ₗ[ResidueField R] (Fin (Fintype.card ι) → ResidueField R) :=
    LinearEquiv.funCongrLeft _ _ e.symm
  obtain ⟨A, B, hAB, hU⟩ :=
    exists_mul_eq_smul_one_and_residueKer_eq hϖ (U.map L.toLinearMap)
  have hAB' : A.submatrix e e * B.submatrix e e = ϖ • 1 := by
    rw [submatrix_mul_equiv, hAB]
    ext i j
    simp [Matrix.one_apply]
  have hdet : ((A.submatrix e e).map (algebraMap R K)).det ≠ 0 := by
    intro h0
    have h := congrArg (fun M : Matrix ι ι R ↦ (M.map (algebraMap R K)).det) hAB'
    have hc : ((ϖ • (1 : Matrix ι ι R)).map (algebraMap R K)) =
        algebraMap R K ϖ • (1 : Matrix ι ι K) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    simp only [Matrix.map_mul, det_mul, h0, zero_mul, hc, det_smul, det_one, mul_one] at h
    exact pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hϖ.ne_zero) h.symm
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, A.submatrix e e, B.submatrix e e, rfl, hAB', ?_⟩
  ext v
  have hv : v ∈ U ↔ L v ∈ A.residueKer := by
    rw [hU]
    exact ⟨Submodule.mem_map_of_mem, fun ⟨u, hu, h⟩ ↦ L.injective h ▸ hu⟩
  rw [hv, mem_residueKer, mem_residueKer]
  have : (A.submatrix e e).map (residue R) *ᵥ v = (A.map (residue R) *ᵥ L v) ∘ e := by
    rw [← submatrix_map, submatrix_mulVec_equiv]
    -- `L v` is `v ∘ e.symm` by definition
    rfl
  rw [this]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i), fun h ↦ by
    rw [h, Pi.zero_comp]⟩

/-- **An unramified character at a representative.** Let `χ` be a character of `Kˣ` trivial on
`Rˣ`, and let `γ ∈ GL_ι(K)` be the image of an integral matrix `A` with `A B = ϖ 1` for an integral
`B`. Then `χ(det γ) = χ(π) ^ d`, where `d` is the dimension of the kernel of the reduction of
`A`. -/
theorem map_det_eq_pow_finrank_residueKer {M : Type*} [Monoid M] (hϖ : Irreducible ϖ)
    {π : Kˣ} (hπ : algebraMap R K ϖ = π) (χ : Kˣ →* M)
    (hχ : ∀ u : Rˣ, χ (Units.map (algebraMap R K).toMonoidHom u) = 1)
    {γ : GL ι K} {A B : Matrix ι ι R} (hA : A.map (algebraMap R K) = γ) (hAB : A * B = ϖ • 1) :
    χ (GeneralLinearGroup.det γ) = χ π ^ finrank (ResidueField R) A.residueKer := by
  obtain ⟨u, hu⟩ := (associated_det_pow_finrank_residueKer hϖ hAB).symm
  have hdet : GeneralLinearGroup.det γ =
      π ^ finrank (ResidueField R) A.residueKer * Units.map (algebraMap R K).toMonoidHom u := by
    ext
    rw [GeneralLinearGroup.val_det_apply, ← hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hu]
    simp [hπ]
  rw [hdet, map_mul, hχ, mul_one, map_pow]

variable [Finite (ResidueField R)] [Fintype (Submodule (ResidueField R) (ι → ResidueField R))]
  {S : Type*} [CommRing S]

open scoped Classical in
/-- **The `q`-binomial theorem weighted by integrality.** For each subspace `U` of `k^ι` let
`γ_U ∈ GL_ι(K)` be the image of an integral matrix `A` with `A B = ϖ 1` for an integral `B`, whose
reduction has kernel `U`. For an integral matrix `Y` with columns indexed by `ι`, the sum of
`(-X) ^ dim U * q ^ (dim U choose 2)` over the subspaces `U` such that `Y γ_U⁻¹` is integral is the
`q`-Pochhammer product `(X; q)_{|ι| - r}`, where `r` is the rank of the reduction of `Y`. -/
theorem sum_submodule_mul_ite_mul_inv_mem_range [Fintype a] (hϖ : Irreducible ϖ)
    (hinj : Function.Injective (algebraMap R K))
    {γ : Submodule (ResidueField R) (ι → ResidueField R) → GL ι K}
    (hγ : ∀ U, ∃ A B : Matrix ι ι R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (X : S) (Y : Matrix a ι R) :
    ∑ U : Submodule (ResidueField R) (ι → ResidueField R),
        (-X) ^ finrank (ResidueField R) U *
            (Nat.card (ResidueField R) : S) ^ (finrank (ResidueField R) U).choose 2 *
          (if ∀ i j, (Y.map (algebraMap R K) * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
            (algebraMap R K).range then 1 else 0) =
      qPochhammer X (Nat.card (ResidueField R) : S)
        (Fintype.card ι - (Y.map (residue R)).rank) := by
  have hiff (U : Submodule (ResidueField R) (ι → ResidueField R)) :
      (∀ i j, (Y.map (algebraMap R K) * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
        (algebraMap R K).range) ↔ U ≤ LinearMap.ker (Y.map (residue R)).mulVecLin := by
    obtain ⟨A, B, hA, hAB, hU⟩ := hγ U
    rw [forall_mul_inv_apply_mem_range_iff hϖ hA hAB, hU]
    refine ⟨fun ⟨Y', hY', h⟩ ↦ Matrix.map_injective hinj hY' ▸ h, fun h ↦ ⟨Y, rfl, h⟩⟩
  have hrank : finrank (ResidueField R) (LinearMap.ker (Y.map (residue R)).mulVecLin) =
      Fintype.card ι - (Y.map (residue R)).rank := by
    have h := (Y.map (residue R)).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, finrank_range_mulVecLin] at h
    omega
  simp only [hiff, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← hrank, ← sum_submodule_le_neg_pow_mul_pow_choose X]
  exact Finset.sum_subtype _ (by simp) _

open scoped Classical in
/-- **Comparison of the weighted sums over the subspaces of `k^a` and of `k^ι`.** Let
`|a| = |ι| + k` and let `y` be an `a × ι` matrix over `K`. With the weights
`c_X(U) = (-X) ^ dim U * q ^ (dim U choose 2)`, the sum of `c_X(U)` over the subspaces `U` of `k^a`
such that `(γ'_Uᵀ)⁻¹ y` is integral is `(X; q)_k` times the sum of `c_{X q ^ k}(U)` over the
subspaces `U` of `k^ι` such that `y γ_U⁻¹` is integral. Here `γ_U` and `γ'_U` are images of integral
matrices `A` with `A B = ϖ 1` for an integral `B`, whose reductions have kernel `U`. This is the
identity of functions behind the transfer of Hecke polynomials through the Weil representation. -/
theorem sum_submodule_mul_ite_transpose_inv_mul_mem_range [Fintype a] [DecidableEq a]
    [Fintype (Submodule (ResidueField R) (a → ResidueField R))] (hϖ : Irreducible ϖ)
    (hinj : Function.Injective (algebraMap R K))
    {γ : Submodule (ResidueField R) (ι → ResidueField R) → GL ι K}
    (hγ : ∀ U, ∃ A B : Matrix ι ι R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {γ' : Submodule (ResidueField R) (a → ResidueField R) → GL a K}
    (hγ' : ∀ U, ∃ A B : Matrix a a R,
      A.map (algebraMap R K) = γ' U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {k : ℕ} (hk : Fintype.card a = Fintype.card ι + k) (X : S) (y : Matrix a ι K) :
    ∑ U : Submodule (ResidueField R) (a → ResidueField R),
        (-X) ^ finrank (ResidueField R) U *
            (Nat.card (ResidueField R) : S) ^ (finrank (ResidueField R) U).choose 2 *
          (if ∀ i j, ((((GeneralLinearGroup.transposeMulEquiv a (γ' U)).unop⁻¹ : GL a K) :
            Matrix a a K) * y) i j ∈ (algebraMap R K).range then 1 else 0) =
      qPochhammer X (Nat.card (ResidueField R) : S) k *
        ∑ U : Submodule (ResidueField R) (ι → ResidueField R),
          (-(X * (Nat.card (ResidueField R) : S) ^ k)) ^ finrank (ResidueField R) U *
              (Nat.card (ResidueField R) : S) ^ (finrank (ResidueField R) U).choose 2 *
            (if ∀ i j, (y * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
              (algebraMap R K).range then 1 else 0) := by
  -- on the left, transpose
  have htr (U : Submodule (ResidueField R) (a → ResidueField R)) :
      (∀ i j, ((((GeneralLinearGroup.transposeMulEquiv a (γ' U)).unop⁻¹ : GL a K) :
        Matrix a a K) * y) i j ∈ (algebraMap R K).range) ↔
      ∀ i j, (yᵀ * (((γ' U)⁻¹ : GL a K) : Matrix a a K)) i j ∈ (algebraMap R K).range := by
    have h : (((GeneralLinearGroup.transposeMulEquiv a (γ' U)).unop⁻¹ : GL a K) :
        Matrix a a K) * y = (yᵀ * (((γ' U)⁻¹ : GL a K) : Matrix a a K))ᵀ := by
      rw [Matrix.transpose_mul, transpose_transpose, ← MulOpposite.unop_inv, ← map_inv,
        GeneralLinearGroup.coe_unop_transposeMulEquiv]
    rw [h]
    exact forall_comm
  simp only [htr]
  by_cases hy : ∃ Y : Matrix a ι R, Y.map (algebraMap R K) = y
  · obtain ⟨Y, rfl⟩ := hy
    have hle : (Y.map (residue R)).rank ≤ Fintype.card ι := Matrix.rank_le_card_width _
    rw [sum_submodule_mul_ite_mul_inv_mem_range hϖ hinj hγ, ← Matrix.transpose_map,
      sum_submodule_mul_ite_mul_inv_mem_range hϖ hinj hγ', Matrix.transpose_map, rank_transpose,
      ← qPochhammer_add]
    congr 1
    omega
  · -- if `y` is not integral, neither is any of the products
    have hι (U) : ¬ ∀ i j, (y * (((γ U)⁻¹ : GL ι K) : Matrix ι ι K)) i j ∈
        (algebraMap R K).range := fun h ↦ by
      obtain ⟨A, B, hA, hAB, -⟩ := hγ U
      obtain ⟨Y, hY, -⟩ := (forall_mul_inv_apply_mem_range_iff hϖ hA hAB y).1 h
      exact hy ⟨Y, hY⟩
    have ha (U) : ¬ ∀ i j, (yᵀ * (((γ' U)⁻¹ : GL a K) : Matrix a a K)) i j ∈
        (algebraMap R K).range := fun h ↦ by
      obtain ⟨A, B, hA, hAB, -⟩ := hγ' U
      obtain ⟨Y, hY, -⟩ := (forall_mul_inv_apply_mem_range_iff hϖ hA hAB yᵀ).1 h
      exact hy ⟨Yᵀ, by rw [Matrix.transpose_map, hY, transpose_transpose]⟩
    simp only [hι, ha, ite_false, mul_zero, Finset.sum_const_zero]


end HeckeRing.GLn
