/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.CorepresentationMatrix
public import TauCeti.QuantumGroups.OqSL2.Basis
public import TauCeti.QuantumGroups.OqSL2.CompactType
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic

/-!
# The fundamental Woronowicz matrix of SUq(2)

The square of the antipode is conjugation by the diagonal with entries 1 and q².
The four fundamental coefficients are distinct basis monomials, so this diagonal
and the positive Woronowicz matrix differ by a scalar. The quantum determinant
fixes the positive normalization. The resulting character determines the modular
automorphism and gives the signed comparison with the fundamental ladder trace.

For the convention on the Haar modular law, see Vilenkin and Klimyk,
*Representation of Lie Groups and Special Functions*, Vol. 3, §14.8.7,
equations (1)–(2). Their parameter is the reciprocal of ours and their automorphism
appears on the opposite side of the Haar pairing.
-/

public noncomputable section

open Matrix Module WithConv

namespace TauCeti.OqSL2

variable {q : ℂ} [Fact (q ≠ 0)]

private abbrev antipodeDiagonal (q : ℂ) : Fin 2 → ℂ := ![1, q ^ 2]

private theorem antipodeDiagonal_inv_mul (q : ℂ) [Fact (q ≠ 0)] :
    diagonal ![1, (q ^ 2)⁻¹] * diagonal (antipodeDiagonal q) = 1 := by
  rw [diagonal_mul_diagonal]
  have hq : q ≠ 0 := Fact.out
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hq]

/-- The square of the antipode on the fundamental coefficients is conjugation by
the scalar diagonal with entries 1 and q². -/
theorem map_antipode_sq_fundamentalMatrix :
    (fundamentalMatrix q).map (HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ) =
      (diagonal ![1, q ^ 2]).map (algebraMap ℂ (OqSL2 q)) * fundamentalMatrix q *
        (diagonal ![1, (q ^ 2)⁻¹]).map (algebraMap ℂ (OqSL2 q)) := by
  ext i j
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hq : q ≠ 0 := Fact.out
  fin_cases i <;> fin_cases j <;>
    simp [← Algebra.commutes, ← Algebra.smul_def, smul_smul, pow_two, hq]

private def coefficientIndex : Matrix (Fin 2) (Fin 2) (ℤ × ℕ × ℕ) :=
  !![(1, 0, 0), (0, 1, 0); (0, 0, 1), (-1, 0, 0)]

private def coefficientCoord (q : ℂ) [Fact (q ≠ 0)] (i j : Fin 2) : OqSL2 q →ₗ[ℂ] ℂ :=
  FunLike.evalLinearMap ℂ (ℤ × ℕ × ℕ →₀ ℂ) (coefficientIndex i j) ∘ₗ
    (monomialBasis q).repr.toLinearMap

private theorem coefficientCoord_fundamental (i j k l : Fin 2) :
    coefficientCoord q i j (fundamentalMatrix q k l) = if i = k ∧ j = l then 1 else 0 := by
  have hmon (k l : Fin 2) : fundamentalMatrix q k l = monomial q (coefficientIndex k l) := by
    fin_cases k <;> fin_cases l <;> norm_num [coefficientIndex, monomial_def]
  rw [hmon]
  change (monomialBasis q).repr (monomial q (coefficientIndex k l))
    (coefficientIndex i j) = _
  rw [monomialBasis_repr_monomial]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [coefficientIndex, Finsupp.single_apply]

private theorem coefficientCoord_mul_eq (X : Matrix (Fin 2) (Fin 2) ℂ)
    (i j k l : Fin 2) :
    coefficientCoord q k l ((X.map (algebraMap ℂ (OqSL2 q)) * fundamentalMatrix q) i j) =
      if l = j then X i k else 0 := by
  fin_cases k <;> by_cases hl : l = j <;>
    simp [Matrix.mul_apply, ← Algebra.smul_def, coefficientCoord_fundamental, hl, eq_comm]

private theorem coefficientCoord_eq_mul (X : Matrix (Fin 2) (Fin 2) ℂ)
    (i j k l : Fin 2) :
    coefficientCoord q k l ((fundamentalMatrix q * X.map (algebraMap ℂ (OqSL2 q))) i j) =
      if k = i then X l j else 0 := by
  fin_cases l <;> by_cases hk : k = i <;>
    simp [Matrix.mul_apply, ← Algebra.commutes, ← Algebra.smul_def, coefficientCoord_fundamental,
      hk, eq_comm]

private theorem scalar_of_commutes (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.map (algebraMap ℂ (OqSL2 q)) * fundamentalMatrix q =
      fundamentalMatrix q * X.map (algebraMap ℂ (OqSL2 q))) :
    X = diagonal (fun _ ↦ X 0 0) := by
  have h (i j k l : Fin 2) := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) (OqSL2 q) ↦ coefficientCoord q k l (M i j)) hX
  simp only [coefficientCoord_mul_eq, coefficientCoord_eq_mul] at h
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simpa using h 0 0 1 0
  · simpa using (h 0 0 0 1).symm
  · simpa using h 1 0 1 0

variable [Fact (IsSelfAdjoint q)] (h : AlgebraicHaar (OqSL2 q))

local instance : Comodule ℂ (OqSL2 q) (Fin 2 → ℂ) := fundamentalComodule q

private theorem fundamentalWoronowiczMatrix_eq_diagonal_smul :
    h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2)) =
      diagonal (fun i ↦ h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2)) 0 0 *
        antipodeDiagonal q i) := by
  let A := algebraMap ℂ (OqSL2 q)
  let u := fundamentalMatrix q
  let B := Pi.basisFun ℂ (Fin 2)
  let F := h.woronowiczMatrix 1 B
  let G := h.woronowiczMatrix (-1) B
  let D := diagonal (antipodeDiagonal q)
  let E := diagonal ![1, (q ^ 2)⁻¹]
  have hg : G * F = 1 := by
    rw [show G = F⁻¹ from (h.inv_woronowiczMatrix 1 B).symm]
    exact Matrix.nonsing_inv_mul F
      ((Matrix.isUnit_iff_isUnit_det F).mp (h.isUnit_woronowiczMatrix 1 B))
  have he : E * D = 1 := antipodeDiagonal_inv_mul q
  have hs : D.map A * u * E.map A = F.map A * u * G.map A :=
    map_antipode_sq_fundamentalMatrix.symm.trans (by
      have hs := h.map_antipode_comp_antipode_coefficientMatrix_eq_woronowiczMatrix_mul_mul B
      dsimp only [B] at hs
      simpa only [coefficientMatrix_fundamentalComodule q] using hs)
  have hx : (E * F).map A * u = u * (E * F).map A := by
    have hg' : G.map A * F.map A = 1 := by
      rw [← Matrix.map_mul, hg, Matrix.map_one _ (map_zero A) (map_one A)]
    have he' : E.map A * D.map A = 1 := by
      rw [← Matrix.map_mul, he, Matrix.map_one _ (map_zero A) (map_one A)]
    rw [Matrix.map_mul]
    calc
      (E.map A * F.map A) * u = E.map A * ((F.map A * u * G.map A) * F.map A) := by
        simp only [mul_assoc, hg', mul_one]
      _ = u * (E.map A * F.map A) := by
        rw [← hs]
        calc
          E.map A * ((D.map A * u * E.map A) * F.map A) =
              (E.map A * D.map A) * (u * (E.map A * F.map A)) := by simp only [mul_assoc]
          _ = _ := by rw [he', one_mul]
  have hscalar := scalar_of_commutes (E * F) hx
  have h00 : (E * F) 0 0 = F 0 0 := by simp [E, Matrix.diagonal_mul]
  have hd : D * E = 1 := by
    simpa [D, E, Matrix.diagonal_mul_diagonal, mul_comm] using he
  calc
    F = D * (E * F) := by simp [← mul_assoc, hd]
    _ = _ := by
      rw [hscalar, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      change antipodeDiagonal q i * (E * F) 0 0 = F 0 0 * antipodeDiagonal q i
      rw [h00, mul_comm]

private theorem sq_ofReal_norm_eq_sq (q : ℂ) [Fact (IsSelfAdjoint q)] :
    (‖q‖ : ℂ) ^ 2 = q ^ 2 := by
  simpa only [← Complex.star_def, (Fact.out : IsSelfAdjoint q).star_eq, ← pow_two] using
    (Complex.mul_conj' q).symm

open scoped ComplexOrder in
/-- The positive Woronowicz matrix of the fundamental comodule has diagonal
entries ‖q‖⁻¹ and ‖q‖. This holds for every algebraic Haar functional. -/
theorem woronowiczMatrix_one_fundamental :
    h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2)) =
      diagonal ![(‖q‖ : ℂ)⁻¹, (‖q‖ : ℂ)] := by
  let B := Pi.basisFun ℂ (Fin 2)
  let F := h.woronowiczMatrix 1 B
  let scale := F 0 0
  have hf : F = diagonal (fun i ↦ scale * antipodeDiagonal q i) :=
    fundamentalWoronowiczMatrix_eq_diagonal_smul h
  have hdet := congrArg (h.woronowiczCharacter 1) (a_mul_d_sub_b_mul_c (q := q))
  simp only [map_sub, map_mul, map_smul, map_one, smul_eq_mul] at hdet
  have he (i j : Fin 2) :
      h.woronowiczCharacter 1 (fundamentalMatrix q i j) =
        diagonal (fun i ↦ scale * antipodeDiagonal q i) i j := by
    have hi := congrFun (congrFun hf i) j
    dsimp only [F, B] at hi
    simpa only [AlgebraicHaar.woronowiczMatrix_apply,
      coefficientMatrix_fundamentalComodule q] using hi
  have hscale : scale * (scale * q ^ 2) = 1 := by
    rw [← fundamentalMatrix_zero_zero, ← fundamentalMatrix_zero_one,
      ← fundamentalMatrix_one_zero, ← fundamentalMatrix_one_one] at hdet
    simp only [he] at hdet
    simpa using hdet
  have hpos : 0 < scale := by
    simpa [F, B, scale] using
      (h.posDef_woronowiczMatrix 1 B
        (coefficientMatrix_fundamentalComodule_mem_unitary q)).diag_pos (i := 0)
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr (Fact.out : q ≠ 0)
  have hs : (scale * (‖q‖ : ℂ)) ^ 2 = 1 := by
    rw [mul_pow, sq_ofReal_norm_eq_sq]
    linear_combination hscale
  have hunit : scale * (‖q‖ : ℂ) = 1 := by
    rcases sq_eq_one_iff.mp hs with h1 | h1
    · exact h1
    · have hp : 0 < scale * (‖q‖ : ℂ) := mul_pos hpos (Complex.zero_lt_real.mpr hn)
      rw [h1] at hp
      exact (not_lt_of_ge (by norm_num : (-1 : ℂ) ≤ 0) hp).elim
  have hnormal : scale = (‖q‖ : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hunit
  change F = _
  rw [hf, hnormal]
  congr 1
  funext i
  fin_cases i
  · simp
  · have hne : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [← sq_ofReal_norm_eq_sq q, pow_two, hne]

omit [Fact (IsSelfAdjoint q)] in
private theorem contract_fundamental (v : Fin 2 → ℂ) (i j : Fin 2) :
    TensorProduct.rid ℂ (Fin 2 → ℂ)
        (LinearMap.lTensor (Fin 2 → ℂ) (coefficientCoord q i j)
          (Comodule.coact (R := ℂ) (C := OqSL2 q) v)) =
      v j • Pi.basisFun ℂ (Fin 2) i := by
  let B := Pi.basisFun ℂ (Fin 2)
  conv_lhs => rw [← B.sum_repr v]
  simp only [map_sum, map_smul, B, Comodule.coact_basis_eq_sum_coefficientMatrix,
    coefficientMatrix_fundamentalComodule, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    coefficientCoord_fundamental, Pi.basisFun_repr]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

omit [Fact (IsSelfAdjoint q)] in
private theorem fundamental_isSimpleOrder :
    IsSimpleOrder (Subcomodule ℂ (OqSL2 q) (Fin 2 → ℂ)) := by
  let : Nontrivial (Subcomodule ℂ (OqSL2 q) (Fin 2 → ℂ)) :=
    Subcomodule.nontrivial_iff.mpr inferInstance
  refine ⟨fun N ↦ or_iff_not_imp_left.mpr fun hN ↦ ?_⟩
  obtain ⟨v, hv, hv0⟩ := Subcomodule.ne_bot_iff.mp hN
  have : ∃ j, v j ≠ 0 := by
    contrapose! hv0
    exact funext hv0
  obtain ⟨j, hj⟩ := this
  apply Subcomodule.toSubmodule_eq_top.mp
  apply top_le_iff.mp
  rw [← (Pi.basisFun ℂ (Fin 2)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hvi := N.rid_lTensor_coact_mem (coefficientCoord q i j) hv
  rw [contract_fundamental] at hvi
  simpa [smul_smul, hj] using N.toSubmodule.smul_mem (v j)⁻¹ hvi

/-- Evaluation of the Woronowicz character on the fundamental matrix is the
complex power of its positive diagonal normalization. -/
theorem woronowiczMatrix_fundamental (z : ℂ) :
    h.woronowiczMatrix z (Pi.basisFun ℂ (Fin 2)) =
      diagonal ![(‖q‖ : ℂ) ^ (-z), (‖q‖ : ℂ) ^ z] := by
  let := fundamental_isSimpleOrder (q := q)
  let B := Pi.basisFun ℂ (Fin 2)
  have hu := coefficientMatrix_fundamentalComodule_mem_unitary q
  let d : Fin 2 → ℝ := ![‖q‖⁻¹, ‖q‖]
  have hF : (Comodule.unitarizingMatrix h.toLinearMap B)ᵀ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (1 : Matrix _ _ ℂ)ᴴ := by
    rw [← h.map_woronowiczCharacter_one_coefficientMatrix B hu, ← h.woronowiczMatrix_def]
    dsimp only [B]
    rw [woronowiczMatrix_one_fundamental]
    simp only [one_mul, conjTranspose_one, mul_one]
    congr 1
    funext i
    fin_cases i <;> simp [d]
  rw [AlgebraicHaar.woronowiczMatrix_def,
    h.map_woronowiczCharacter_coefficientMatrix z B hu (one_mem _) hF]
  simp only [conjTranspose_one, one_mul, mul_one]
  congr 1
  funext i
  fin_cases i <;> simp [d, Complex.cpow_neg, Complex.inv_cpow_ofReal_nonneg (norm_nonneg q)]

private theorem woronowiczCharacter_fundamental_apply (z : ℂ) (i j : Fin 2) :
    h.woronowiczCharacter z (fundamentalMatrix q i j) =
      (diagonal ![(‖q‖ : ℂ) ^ (-z), (‖q‖ : ℂ) ^ z]) i j := by
  simpa only [AlgebraicHaar.woronowiczMatrix_apply, coefficientMatrix_fundamentalComodule]
    using congrFun (congrFun (woronowiczMatrix_fundamental h z) i) j

/-- The upper left generator evaluates to the negative power of ‖q‖. -/
@[simp] theorem woronowiczCharacter_a (z : ℂ) :
    h.woronowiczCharacter z (a q) = (‖q‖ : ℂ) ^ (-z) := by
  simpa using woronowiczCharacter_fundamental_apply h z 0 0

/-- The upper right generator has zero character. -/
@[simp] theorem woronowiczCharacter_b (z : ℂ) :
    h.woronowiczCharacter z (b q) = 0 := by
  simpa using woronowiczCharacter_fundamental_apply h z 0 1

/-- The lower left generator has zero character. -/
@[simp] theorem woronowiczCharacter_c (z : ℂ) :
    h.woronowiczCharacter z (c q) = 0 := by
  simpa using woronowiczCharacter_fundamental_apply h z 1 0

/-- The lower right generator evaluates to the positive power of ‖q‖. -/
@[simp] theorem woronowiczCharacter_d (z : ℂ) :
    h.woronowiczCharacter z (d q) = (‖q‖ : ℂ) ^ z := by
  simpa using woronowiczCharacter_fundamental_apply h z 1 1

/-- The adjoint of the upper left generator has the character of the lower right generator. -/
theorem woronowiczCharacter_star_a (z : ℂ) :
    h.woronowiczCharacter z (star (a q)) = (‖q‖ : ℂ) ^ z := by
  rw [h.woronowiczCharacter_star, woronowiczCharacter_a, neg_neg]
  simp only [Complex.star_def]
  have harg : ((‖q‖ : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg q)]
    exact Real.pi_ne_zero.symm
  rw [← Complex.conj_cpow _ _ harg, Complex.conj_ofReal]

/-- The character vanishes on the adjoint of the lower left generator. -/
theorem woronowiczCharacter_star_c (z : ℂ) :
    h.woronowiczCharacter z (star (c q)) = 0 := by
  rw [h.woronowiczCharacter_star, woronowiczCharacter_c, star_zero]

private theorem modularAut_fundamental_apply (i j : Fin 2) :
    h.modularAut (fundamentalMatrix q i j) =
      (![(‖q‖ : ℂ)⁻¹, (‖q‖ : ℂ)] i * ![(‖q‖ : ℂ)⁻¹, (‖q‖ : ℂ)] j) •
        fundamentalMatrix q i j := by
  let B := Pi.basisFun ℂ (Fin 2)
  have hc := Comodule.map_convMul_id_convMul_coefficientMatrix B
    (h.woronowiczCharacter 1).toLinearMap (h.woronowiczCharacter 1).toLinearMap
  rw [← h.toConv_modularAut, ofConv_toConv] at hc
  have hf : (Comodule.coefficientMatrix (C := OqSL2 q) B).map
      (h.woronowiczCharacter 1).toLinearMap = diagonal ![(‖q‖ : ℂ)⁻¹, (‖q‖ : ℂ)] := by
    rw [AlgHom.coe_toLinearMap, ← h.woronowiczMatrix_def]
    exact woronowiczMatrix_one_fundamental h
  have hu : Comodule.coefficientMatrix (C := OqSL2 q) B = fundamentalMatrix q :=
    coefficientMatrix_fundamentalComodule q
  rw [hf, hu] at hc
  have he := congrFun (congrFun hc i) j
  rw [Matrix.map_apply, AlgEquiv.toLinearMap_apply] at he
  simpa [Matrix.diagonal_map, Matrix.mul_diagonal, Matrix.diagonal_mul,
    ← Algebra.commutes, ← Algebra.smul_def, smul_smul] using he

/-- The modular automorphism scales the upper left generator by q⁻². -/
@[simp] theorem modularAut_a : h.modularAut (a q) = (q ^ 2)⁻¹ • a q := by
  simpa [← pow_two, sq_ofReal_norm_eq_sq q, inv_pow] using modularAut_fundamental_apply h 0 0

/-- The modular automorphism fixes the upper right generator. -/
@[simp] theorem modularAut_b : h.modularAut (b q) = b q := by
  have hne : (‖q‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (Fact.out : q ≠ 0)
  simpa [hne] using modularAut_fundamental_apply h 0 1

/-- The modular automorphism fixes the lower left generator. -/
@[simp] theorem modularAut_c : h.modularAut (c q) = c q := by
  have hne : (‖q‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (Fact.out : q ≠ 0)
  simpa [hne] using modularAut_fundamental_apply h 1 0

/-- The modular automorphism scales the lower right generator by q². -/
@[simp] theorem modularAut_d : h.modularAut (d q) = q ^ 2 • d q := by
  simpa [← pow_two, sq_ofReal_norm_eq_sq q] using modularAut_fundamental_apply h 1 1

/-- The KMS law on any word in the generators. Each letter on the right has the
explicit modular image given by the four generator simp lemmas. -/
theorem haar_mul_generatorWord (word : List Generator) (y : OqSL2 q) :
    h ((word.map (generator q)).prod * y) =
      h (y * (word.map (fun g ↦ h.modularAut (generator q g))).prod) := by
  rw [← h.apply_mul_modularAut]
  simp only [map_list_prod, List.map_map, Function.comp_def]

/-- The fundamental matrix has the same trace at parameters 1 and −1. The
common value is ‖q‖ + ‖q‖⁻¹. -/
theorem trace_woronowiczMatrix_fundamental :
    (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace = (‖q‖ : ℂ) + (‖q‖ : ℂ)⁻¹ ∧
      (h.woronowiczMatrix (-1) (Pi.basisFun ℂ (Fin 2))).trace = (‖q‖ : ℂ) + (‖q‖ : ℂ)⁻¹ := by
  constructor
  · rw [woronowiczMatrix_one_fundamental, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp [add_comm]
  · rw [woronowiczMatrix_fundamental, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp [Complex.cpow_neg_one]

omit [Fact (q ≠ 0)] in
private theorem ofReal_re_parameter : (q.re : ℂ) = q := by
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def]
  exact (Fact.out : IsSelfAdjoint q).star_eq

/-- For positive real q with nonzero quantum-integer denominator, the analytic
fundamental dimension is both the pivotal trace of K⁻¹ on the positive fundamental
ladder module and the second quantum integer. -/
theorem trace_woronowiczMatrix_eq_pivotal (hq : 0 < q.re) (hreg : q - q⁻¹ ≠ 0) :
    (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace =
        LinearMap.trace ℂ _ (UqSl2.LadderModule.rep q 1 1 (UqSl2.kInv q)) ∧
      (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace = quantumInteger q 2 := by
  have hn : (‖q‖ : ℂ) = q := by
    conv_lhs => rw [← ofReal_re_parameter (q := q)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, ofReal_re_parameter]
  have hd : (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace = quantumInteger q 2 := by
    rw [(trace_woronowiczMatrix_fundamental h).1, hn, quantumInteger_two hreg]
  refine ⟨?_, hd⟩
  simpa [UqSl2.LadderModule.trace_rep_kInv hreg] using hd

/-- For negative real q with nonzero quantum-integer denominator, the analytic
fundamental dimension is the negative of the pivotal trace and of the second
quantum integer. -/
theorem trace_woronowiczMatrix_eq_neg_pivotal (hq : q.re < 0) (hreg : q - q⁻¹ ≠ 0) :
    (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace =
        -LinearMap.trace ℂ _ (UqSl2.LadderModule.rep q 1 1 (UqSl2.kInv q)) ∧
      (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace = -quantumInteger q 2 := by
  have hn : (‖q‖ : ℂ) = -q := by
    conv_lhs => rw [← ofReal_re_parameter (q := q)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hq, Complex.ofReal_neg, ofReal_re_parameter]
  have hd : (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace = -quantumInteger q 2 := by
    rw [(trace_woronowiczMatrix_fundamental h).1, hn, inv_neg, quantumInteger_two hreg, neg_add]
  refine ⟨?_, hd⟩
  simpa [UqSl2.LadderModule.trace_rep_kInv hreg] using hd

/-- At either classical endpoint, the Haar modular automorphism is the identity. -/
theorem modularAut_eq_refl_of_sq_eq_one (hq : q ^ 2 = 1) :
    h.modularAut = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply OqSL2.hom_ext <;> simp [hq]

end TauCeti.OqSL2
