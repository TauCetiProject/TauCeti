/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Adjoint
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential.Commutator

/-!
# `Ad (exp X) = exp (ad X)` and the symmetric coordinate of the adjoint model of `Sp(2n, ℝ)`

The real symplectic group `G = Sp(2n, ℝ)` acts on its Lie algebra `sp l ℝ` by
`Ad(A) X = A X A⁻¹`, and `sp l ℝ` acts on itself by `ad X Y = ⁅X, Y⁆`. In the Cartan-orthonormal
basis of `sp l ℝ` these are the matrices `TauCeti.GLSymplectic.adjointMatrix l A` and
`TauCeti.GLSymplectic.adMatrix l X`. This file proves the exponential formula

`Ad(exp X) = exp (ad X)`

(`TauCeti.GLSymplectic.coe_adjointMatrix_eq_exp_adMatrix`). Each entry of the left side pairs
`exp X * Y * exp (-X)` with a basis vector, and the adjoint series
`exp X * Y * exp (-X) = ∑ₙ (n!)⁻¹ • (ad X)ⁿ Y` of the ambient matrix algebra
(`NormedSpace.hasSum_iterate_mul_sub_mul`) sums the exponential series of `ad X` entrywise.

The formula identifies the symmetric coordinate of the adjoint model
`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, a finite central cover of the closed matrix
group `Ad(G)`, with the symmetric coordinate of the direct Cartan decomposition
`TauCeti.GLSymplectic.cartanHomeomorph` of `G`:

* for a symmetric `X ∈ sp(2n, ℝ)`, the matrix of `ad X` is symmetric and its exponential line
  `exp (t ad X) = Ad(exp (t X))` lies in `Ad(G)`, so it lies in the Hermitian part `𝔭_H` of the
  Lie algebra of `Ad(G)` (`TauCeti.GLSymplectic.adMatrix_mem_hermitianLieSubmodule`);
* if `A = k * exp X` with `k ∈ Sp(2n, ℝ) ∩ O(2n)` and `X ∈ sp(2n, ℝ)` symmetric, then
  `Ad(A) = Ad(k) * exp (ad X)` is the Cartan factorization of `Ad(A)` in `Ad(G)`, so the
  `𝔭_H`-coordinate of `A` in the adjoint model is `ad X`
  (`symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp`, in the namespace
  `TauCeti.FiniteCartanMatrixModel`); in particular, the `𝔭_H`-coordinate of every `A` is `ad` of
  its direct symmetric coordinate `log √(Aᵀ A)`
  (`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`);
* the lifted exponential `exp~` of the model sends `ad X` to `exp X`
  (`TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_adMatrix`): of the two lifts
  `± exp X` of `exp (ad X)` along `Ad`, whose kernel is `{±1}`, it is the positive definite one;
* `𝔭_H` consists exactly of the matrices of `ad X` for symmetric `X ∈ sp(2n, ℝ)`
  (`TauCeti.FiniteCartanMatrixModel.mem_hermitianLieSubmodule_range_adjointMatrix_iff`).

With the comparison of the compact coordinates
(`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`), the
Cartan decomposition `K × 𝔭_H ≃ₜ G` of the adjoint model is the direct Cartan decomposition
`U(n) × 𝔭 ≃ₜ G`, read through `U(n) ≅ Sp(2n, ℝ) ∩ O(2n)` and `X ↦ ad X`.

## Main results

* `TauCeti.GLSymplectic.coe_adjointMatrix_eq_exp_adMatrix`: `Ad(exp X) = exp (ad X)`.
* `TauCeti.GLSymplectic.adMatrix_mem_hermitianLieSubmodule`: `ad X ∈ 𝔭_H` for symmetric `X`.
* `TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`: the
  `𝔭_H`-coordinate of `A` in the adjoint model is `ad` of its direct symmetric coordinate.
* `TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_adMatrix`: `exp~ (ad X) = exp X`.
* `TauCeti.FiniteCartanMatrixModel.mem_hermitianLieSubmodule_range_adjointMatrix_iff`:
  `𝔭_H = ad(𝔭)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (the Cartan decomposition through the adjoint
  representation, Proposition 6.28 and Theorem 6.31).
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Proposition 3.35 (`Ad (e^X) = e^(ad X)`).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module
open scoped Nat

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace TauCeti.GLSymplectic

open LieAlgebra.Symplectic (sp cartanBasis toMatrix₂_cartanBasis
  twistedKillingForm_cartanInvolution_apply)

/-- The entries of the matrix of an endomorphism `T` of `sp l ℝ` in the Cartan-orthonormal basis
are the Cartan-metric pairings `⟪T (b j), b i⟫ = (2 n + 2) trace (T (b j) (b i)ᵀ)`. -/
private theorem toMatrix_cartanBasis_apply (T : sp l ℝ →ₗ[ℝ] sp l ℝ)
    (i j : Fin (finrank ℝ (sp l ℝ))) :
    LinearMap.toMatrix (cartanBasis l) (cartanBasis l) T i j =
      (2 * Fintype.card l + 2) * ((T (cartanBasis l j) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        (cartanBasis l i : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ).trace := by
  rw [LinearMap.toMatrix_apply,
    LinearMap.BilinForm.repr_apply_eq_apply_basis toMatrix₂_cartanBasis,
    twistedKillingForm_cartanInvolution_apply]

/-- The iterates of `ad X` on `sp l ℝ` are the iterated commutators with `X` in the matrices. -/
private theorem coe_ad_pow_apply (X Y : sp l ℝ) (n : ℕ) :
    (((LieAlgebra.ad ℝ (sp l ℝ) X ^ n) Y : sp l ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      (fun Z : Matrix (l ⊕ l) (l ⊕ l) ℝ ↦ (X : Matrix (l ⊕ l) (l ⊕ l) ℝ) * Z - Z * X)^[n]
        (Y : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket,
      Ring.lie_def, ih, Function.iterate_succ_apply']

/-- **`Ad (exp X) = exp (ad X)`**: if a symplectic matrix `A` is the exponential `exp X` of
`X ∈ sp(2n, ℝ)`, then the matrix of `Ad(A)` is the exponential of the matrix of `ad X`, in the
Cartan-orthonormal basis of `sp l ℝ`. -/
theorem coe_adjointMatrix_eq_exp_adMatrix {A : GLSymplectic l ℝ} {X : sp l ℝ}
    (hA : ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      NormedSpace.exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      NormedSpace.exp (adMatrix l X) := by
  have hinv : (((A : GL (l ⊕ l) ℝ)⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      NormedSpace.exp (-(X : Matrix (l ⊕ l) (l ⊕ l) ℝ)) := by
    rw [coe_units_inv, hA, Matrix.exp_neg]
  -- the exponential series of `ad X` sums to the matrix of `Ad(A)`, entry by entry: pair the
  -- adjoint series `∑ₙ (n!)⁻¹ • (ad X)ⁿ Y = exp X * Y * exp (-X)` with the basis vectors
  have hsum : HasSum (fun n ↦ (n !⁻¹ : ℝ) • adMatrix l X ^ n)
      (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
    refine Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦ ?_
    let g : Matrix (l ⊕ l) (l ⊕ l) ℝ →ₗ[ℝ] ℝ := (2 * Fintype.card l + 2 : ℝ) •
      (Matrix.traceLinearMap (l ⊕ l) ℝ ℝ ∘ₗ
        LinearMap.mulRight ℝ (cartanBasis l i : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ)
    have h := open scoped Matrix.Norms.Operator in
      (NormedSpace.hasSum_iterate_mul_sub_mul (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)
        (cartanBasis l j : Matrix (l ⊕ l) (l ⊕ l) ℝ)).map g
        (LinearMap.continuous_of_finiteDimensional g)
    convert h using 1
    · funext n
      rw [Function.comp_apply, map_smul, Matrix.smul_apply, adMatrix_apply,
        LinearMap.toMatrix_pow, toMatrix_cartanBasis_apply, coe_ad_pow_apply]
      simp only [g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        traceLinearMap_apply, smul_eq_mul]
    · rw [coe_adjointMatrix, toMatrix_cartanBasis_apply, LinearEquiv.coe_toLinearMap,
        coe_adjointAction_apply, hA, hinv]
      simp only [g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        traceLinearMap_apply, smul_eq_mul]
      -- the exponentials in `h` are taken for the topology of the operator norm, which is the
      -- product topology of the matrices by definition
      rfl
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact hsum.tsum_eq.symm

/-- `exp X` as an element of `Sp(2n, ℝ)`, for `X ∈ sp(2n, ℝ)`. -/
private def expSp (X : sp l ℝ) : GLSymplectic l ℝ :=
  ⟨(Matrix.isUnit_exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)).unit,
    mem_iff_mem_symplecticGroup.2 (exp_mem_symplecticGroup_of_mem_sp _ X.property)⟩

private theorem coe_expSp (X : sp l ℝ) :
    ((expSp X : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      NormedSpace.exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ) :=
  (rfl)

/-- **`ad` maps the symmetric part of `sp(2n, ℝ)` into `𝔭_H`**: for a symmetric `X ∈ sp(2n, ℝ)`,
the matrix of `ad X` is symmetric and its exponential line `exp (t ad X) = Ad(exp (t X))` lies in
`Ad(Sp(2n, ℝ))`. -/
theorem adMatrix_mem_hermitianLieSubmodule {X : sp l ℝ}
    (hX : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X) :
    adMatrix l X ∈ (adjointMatrix l).range.hermitianLieSubmodule := by
  rw [Subgroup.mem_hermitianLieSubmodule_iff isClosed_range_adjointMatrix]
  refine ⟨?_, fun t ↦ ⟨adjointMatrix l (expSp (t • X)), ⟨_, rfl⟩, ?_⟩⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_adMatrix_of_transpose_eq hX]
  · rw [coe_adjointMatrix_eq_exp_adMatrix (coe_expSp (t • X)), map_smul]

end TauCeti.GLSymplectic

namespace TauCeti.FiniteCartanMatrixModel

open GLSymplectic
open LieAlgebra.Symplectic (sp)

/-- **The symmetric coordinate of the adjoint model is `ad` of the symmetric coordinate**: if
`A = k * exp X` with `k ∈ Sp(2n, ℝ) ∩ O(2n)` and `X ∈ sp(2n, ℝ)` symmetric, then the
`𝔭_H`-coordinate of `A` in the Cartan decomposition of
`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint` is the matrix of `ad X`. Indeed
`Ad(A) = Ad(k) * exp (ad X)` with `Ad(k)` orthogonal, which is the Cartan factorization of `Ad(A)`
in `Ad(Sp(2n, ℝ))`. -/
theorem symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp
    {A k : GLSymplectic l ℝ} (hk : (k : GL (l ⊕ l) ℝ) ∈ GLOrthogonal (l ⊕ l) ℝ) {X : sp l ℝ}
    (hX : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X)
    (hA : ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      ((k : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        NormedSpace.exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
    ((symplecticAdjoint l).cartanHomeomorph.symm A).2 =
      ⟨adMatrix l X, adMatrix_mem_hermitianLieSubmodule hX⟩ := by
  have hAk : A = k * expSp X :=
    Subtype.ext (Units.ext (by rw [hA, Subgroup.coe_mul, Units.val_mul, coe_expSp]))
  have hkH : adjointMatrix l k ∈ unitarySubgroup (GL (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
    rw [← GLOrthogonal.eq_unitarySubgroup]
    exact (adjointMatrix_mem_GLOrthogonal_iff k).2 hk
  rw [cartanHomeomorph_symm_apply_snd]
  -- the Cartan factorization `Ad(A) = Ad(k) * exp (ad X)` in `Ad(Sp(2n, ℝ))`
  have h : ((symplecticAdjoint l).H.subgroupOfCartanHomeomorphOfIsClosed
      (symplecticAdjoint l).isClosed (symplecticAdjoint l).star_mem
      (symplecticAdjoint l).finite_connectedComponents).symm ((symplecticAdjoint l).π A) =
      (⟨⟨adjointMatrix l k, k, rfl⟩, hkH⟩,
        ⟨adMatrix l X, adMatrix_mem_hermitianLieSubmodule hX⟩) := by
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext (Units.ext ?_)
    rw [Subgroup.val_subgroupOfCartanHomeomorphOfIsClosed_apply]
    -- the size of the model is `finrank ℝ (sp l ℝ)` and its covering homomorphism is `Ad`, by
    -- definition (`coe_π_symplecticAdjoint_apply`), but the matrix type depends on the size, so
    -- that lemma cannot be rewritten here
    change (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      (adjointMatrix l k : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) *
        NormedSpace.exp (adMatrix l X)
    rw [hAk, map_mul, Units.val_mul, coe_adjointMatrix_eq_exp_adMatrix (coe_expSp X)]
  rw [h]

open scoped MatrixOrder in
/-- **The lifted exponential of `ad X` is `exp X`**: for a symmetric `X ∈ sp(2n, ℝ)`, the lift
`exp~` of the exponential of `𝔭_H` along `Ad` sends the matrix of `ad X` to `exp X`, the positive
lift of `exp (ad X) = Ad(exp X)`, rather than `-exp X`. -/
theorem coe_coverExp_symplecticAdjoint_adMatrix {X : sp l ℝ}
    (hX : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X) :
    ((((symplecticAdjoint l).coverExp ⟨adMatrix l X, adMatrix_mem_hermitianLieSubmodule hX⟩ :
      GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      NormedSpace.exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  have hXh : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hX]
  -- `exp X = 1 * exp X`, so the `𝔭_H`-coordinate of `exp X` is `ad X`, and `exp~` of it is the
  -- positive polar factor `√((exp X)ᵀ exp X) = exp X`
  have h := symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp (A := expSp X)
    (k := 1) (one_mem _) hX (by rw [coe_expSp, OneMemClass.coe_one, Units.val_one, Matrix.one_mul])
  rw [← h, coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd, coe_expSp,
    star_eq_conjTranspose, hXh.exp.eq, CFC.sqrt_mul_self _ hXh.posDef_exp.posSemidef.nonneg]

/-- **The symmetric coordinates of the two Cartan decompositions of `Sp(2n, ℝ)` correspond under
`ad`**: the `𝔭_H`-coordinate of `A` in the Cartan decomposition of the adjoint model
`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint` is the matrix of `ad X`, for `X` the symmetric
coordinate of `A` in the direct Cartan decomposition `TauCeti.GLSymplectic.cartanHomeomorph`, the
logarithm of `√(Aᵀ A)`. The compact coordinates agree by
`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`. -/
theorem coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd (A : GLSymplectic l ℝ) :
    (((symplecticAdjoint l).cartanHomeomorph.symm A).2 :
      Matrix (Fin (symplecticAdjoint l).N) (Fin (symplecticAdjoint l).N) ℝ) =
      adMatrix l ⟨_, ((GLSymplectic.cartanHomeomorph l).symm A).2.property⟩ := by
  set p := (GLSymplectic.cartanHomeomorph l).symm A with hp
  have hk : ((Subgroup.inclusion inf_le_left (polarUnitary A) : GLSymplectic l ℝ) :
      GL (l ⊕ l) ℝ) ∈ GLOrthogonal (l ⊕ l) ℝ := by
    rw [GLOrthogonal.eq_unitarySubgroup]
    exact (polarUnitary A).property.2
  have hX : (((p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)) : Matrix (l ⊕ l) (l ⊕ l) ℝ))ᵀ =
      (p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)) := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact (p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)).property
  -- `A = realify U * exp X`, and `realify U` is the orthogonal polar factor of `A`
  have hA : ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      (((Subgroup.inclusion inf_le_left (polarUnitary A) : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
        Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        NormedSpace.exp ((p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
          Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    conv_lhs => rw [← (GLSymplectic.cartanHomeomorph l).apply_symm_apply A]
    rw [GLSymplectic.val_cartanHomeomorph_apply, ← hp,
      GLSymplectic.realify_cartanHomeomorph_symm_apply_fst, Subgroup.coe_inclusion,
      coe_polarUnitary]
  exact congrArg Subtype.val
    (symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp (X := ⟨_, p.2.property⟩)
      hk hX hA)

/-- **`𝔭_H` is the image of the symmetric part of `sp(2n, ℝ)` under `ad`**: a matrix lies in the
Hermitian part `𝔭_H` of the Lie algebra of `Ad(Sp(2n, ℝ))` exactly when it is the matrix of `ad X`
for a symmetric `X ∈ sp(2n, ℝ)`. -/
theorem mem_hermitianLieSubmodule_range_adjointMatrix_iff
    {Y : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ} :
    Y ∈ (adjointMatrix l).range.hermitianLieSubmodule ↔
      ∃ X : sp l ℝ, (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X ∧ adMatrix l X = Y := by
  refine ⟨fun hY ↦ ?_, fun ⟨X, hX, hXY⟩ ↦ hXY ▸ adMatrix_mem_hermitianLieSubmodule hX⟩
  -- `Y` is the `𝔭_H`-coordinate of `exp~ Y`, which is `ad` of its direct symmetric coordinate
  set A := (symplecticAdjoint l).coverExp ⟨Y, hY⟩
  have h := coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd A
  rw [cartanHomeomorph_symm_coverExp] at h
  refine ⟨_, ?_, h.symm⟩
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact (((GLSymplectic.cartanHomeomorph l).symm A).2 :
    selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)).property

end TauCeti.FiniteCartanMatrixModel
