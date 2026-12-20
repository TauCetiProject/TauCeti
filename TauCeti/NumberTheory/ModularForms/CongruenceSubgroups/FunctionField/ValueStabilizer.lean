/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Weber
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Separation

/-!
# The multiplication matrices fixing all values at a quadratic point

Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0` with `B, C ∈ ℤ`, so that `ℤ τ + ℤ` is the image of the
quadratic order `QuadraticAlgebra ℤ (-C) (-B)`. Its level-`N` multiplication matrices act on the
field `F_N` of level-`N` modular functions with Fourier coefficients in `ℚ(ζ_N)`, through
`TauCeti.modularFunctionFieldGLAction`. This file determines the matrices `M` for which `F^M` and
`F` take the same value at `τ` for every `F ∈ F_N`: they are exactly the reductions modulo `N` of
the units of the order
(`TauCeti.forall_modularFunctionFieldGLAction_apply_ofQuotient_eq_iff_mem_unitPeriodMatrixSubgroup`).

That units act trivially on values is
`TauCeti.modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup`. For the
converse, `M` is the matrix of multiplication by some `x` modulo `N`, and on the division values
at `τ` it multiplies the division point `1 / N` by `x`. Three families of functions read off this
division value at `τ` up to a root of unity:

* where `j(τ) ≠ 0, 1728`, the Fricke functions `f_a` give it exactly;
* where `j(τ) = 1728`, every `f_a` vanishes at `τ`, and the regularized squares `f_a² / (j - 1728)`
  give its square;
* where `j(τ) = 0`, every `f_a` vanishes at `τ`, and the regularized cubes `f_a³ / j` give its cube.

In each case the root of unity relating the two division values preserves `ℤ τ + ℤ`, hence is the
image of a unit `u` of the order, and the division values of `x / N` and `u / N` agree. As `℘` is
even of degree two, `x ≡ ± u` modulo `N`, so `M` is the reduction of the unit `± u`
(`TauCeti.mem_unitPeriodMatrixSubgroup_of_weightedG2_single_vecMul_eq`). At the exceptional
points this yields the larger unit groups of `ℤ[i]` and `ℤ[(1 + √-3) / 2]`, not just `± 1`.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2 (the group
  `W_(N, τ_K)` and Proposition 2.5).
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §6.1.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite QuadraticAlgebra Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface
open scoped Matrix MatrixGroups Real UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- **A division value determines a multiplication matrix up to sign.** If the division values at
`τ ∈ ℍ` of the bottom rows of two level-`N` multiplication matrices `M` and `U` agree, and `U` is
the reduction of a unit of `QuadraticAlgebra ℤ a b`, then so is `M`. Indeed the division values
separate the nonzero residue rows up to sign, and a multiplication matrix is determined by its
bottom row. -/
theorem mem_unitPeriodMatrixSubgroup_of_weightedG2_single_vecMul_eq (τ : ℍ)
    {a b : ℤ} {M U : periodMatrixGroup (a : ZMod N) (b : ZMod N)}
    (hU : U ∈ unitPeriodMatrixSubgroup a b N)
    (h : EisensteinSeries.weightedG2
        (Pi.single (![0, 1] ᵥ* ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (1 : ℂ)) τ =
      EisensteinSeries.weightedG2
        (Pi.single (![0, 1] ᵥ* ((U : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (1 : ℂ)) τ) :
    M ∈ unitPeriodMatrixSubgroup a b N := by
  rcases eq_or_ne N 1 with rfl | hN
  · -- At level one the matrix group is trivial.
    rw [Subsingleton.elim M 1]
    exact one_mem _
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN
  have hne (g : GL (Fin 2) (ZMod N)) :
      ![0, 1] ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)) ≠ 0 := by
    intro h0
    have h1 := congrFun (Matrix.vecMul_injective_of_isUnit g.isUnit (h0.trans
      (Matrix.zero_vecMul _).symm)) 1
    simp at h1
  -- A multiplication matrix is determined by its bottom row.
  have hrow {M M' : periodMatrixGroup (a : ZMod N) (b : ZMod N)}
      (h : ![0, 1] ᵥ* ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
        ![0, 1] ᵥ* ((M' : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) :
      M = M' := by
    have h0 : ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 =
        ((M' : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun h 0
    have h1 : ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 1 =
        ((M' : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 1 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun h 1
    apply periodUnitMatrixEquiv.symm.injective
    apply Units.ext
    rw [coe_periodUnitMatrixEquiv_symm, coe_periodUnitMatrixEquiv_symm]
    ext
    exacts [h1, h0]
  rcases (EisensteinSeries.weightedG2_single_apply_eq_iff (hne _) (hne _) τ).mp h with h | h
  · rwa [hrow h]
  · obtain ⟨u, rfl⟩ := mem_unitPeriodMatrixSubgroup_iff.mp hU
    rw [hrow (M := M) (M' := unitPeriodMatrixHom a b N (-u)) (by
      rw [h, unitPeriodMatrixHom_neg, coe_neg_periodMatrixGroup, Units.val_neg,
        Matrix.vecMul_neg])]
    exact mem_unitPeriodMatrixSubgroup_iff.mpr ⟨-u, rfl⟩

/-- On a lattice with `g₂ = 0`, two complex numbers with equal cubes differ by the factor `c⁻²` of
a sixth root of unity `c` preserving the lattice. -/
private theorem exists_lattice_smul_eq_and_eq_div_sq_of_pow_three_eq {L : PeriodPair}
    (hL : L.g₂ = 0) {v w : ℂ} (h : v ^ 3 = w ^ 3) :
    ∃ c : ℂˣ, (c • L).lattice = L.lattice ∧ v = w / (c : ℂ) ^ 2 := by
  rcases eq_or_ne w 0 with hw | hw
  · refine ⟨1, by rw [one_smul], ?_⟩
    rw [hw, zero_div, ← pow_eq_zero_iff three_ne_zero, h, hw, zero_pow three_ne_zero]
  -- `ζ = v / w` is a cube root of unity, and `w / ζ² = ζ w = v`.
  set ζ := v / w with hζdef
  have hv : v = ζ * w := by rw [hζdef, div_mul_cancel₀ v hw]
  have hζ : ζ ^ 3 = 1 := by rw [hζdef, div_pow, h, div_self (pow_ne_zero 3 hw)]
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  refine ⟨Units.mk0 ζ hζ0, PeriodPair.lattice_smul_eq_self_of_g₂_eq_zero hL (by
    rw [Units.val_mk0, show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hζ, one_pow]), ?_⟩
  rw [Units.val_mk0, eq_div_iff (pow_ne_zero 2 hζ0), hv]
  linear_combination w * hζ

/-- On a lattice with `g₃ = 0`, two complex numbers with equal squares differ by the factor `c⁻²`
of a fourth root of unity `c` preserving the lattice. -/
private theorem exists_lattice_smul_eq_and_eq_div_sq_of_sq_eq {L : PeriodPair} (hL : L.g₃ = 0)
    {v w : ℂ} (h : v ^ 2 = w ^ 2) :
    ∃ c : ℂˣ, (c • L).lattice = L.lattice ∧ v = w / (c : ℂ) ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨1, by rw [one_smul], by simp [h]⟩
  -- `v = -w = w / i²`.
  refine ⟨Units.mk0 Complex.I Complex.I_ne_zero,
    PeriodPair.lattice_smul_eq_self_of_g₃_eq_zero hL (by simp), ?_⟩
  rw [Units.val_mk0, Complex.I_sq, h, div_neg, div_one]

/-- The division value at `τ` of the bottom row of a level-`N` multiplication matrix fixing every
value at `τ` of `F_N` is a division value of `1 / N` divided by `c²`, for some `c ∈ ℂˣ` preserving
the lattice `ℤ τ + ℤ`: `c = 1` where `j(τ) ≠ 0, 1728`, and a fourth, respectively sixth, root of
unity where `j(τ) = 1728`, respectively `j(τ) = 0`. -/
private theorem exists_lattice_smul_eq_and_weightedG2_eq_div {τ : ℍ}
    {M : GL (Fin 2) (ZMod N)}
    (h : ∀ F : modularFunctionField N,
      (unop (modularFunctionFieldGLAction N M) F :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) =
        (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ))) :
    ∃ c : ℂˣ, (c • τ.periodPair).lattice = τ.periodPair.lattice ∧
      EisensteinSeries.weightedG2
          (Pi.single (![0, 1] ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ =
        EisensteinSeries.weightedG2 (Pi.single (![0, 1] : Fin 2 → ZMod N) (1 : ℂ)) τ /
          (c : ℂ) ^ 2 := by
  have hΔ := _root_.ModularForm.discriminant_ne_zero τ
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  by_cases h₄ : ModularForm.E₄ τ = 0
  · -- `j(τ) = 0`: the regularized cubes give equal cubes of the division values.
    have h₆ : ModularForm.E₆ τ ≠ 0 := by
      intro h₆
      have h0 := (ModularForm.j_eq_zero_iff τ).mpr h₄
      rw [(ModularForm.j_eq_1728_iff τ).mpr h₆] at h0
      norm_num at h0
    have hF := h (frickeCubeModularFunction ![0, 1])
    simp only [unop_modularFunctionFieldGLAction_frickeCubeModularFunction,
      coe_frickeCubeModularFunction, frickeCubeMeromorphicFunction_ofQuotient_mk,
      OnePoint.coe_eq_coe, frickeCubeFunction_def] at hF
    have hc : ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 ≠ 0 := by
      simp [h₆, hΔ]
    rw [div_left_inj₀ (pow_ne_zero 6 hπ), mul_right_inj' hc] at hF
    exact exists_lattice_smul_eq_and_eq_div_sq_of_pow_three_eq
      (by rw [UpperHalfPlane.g₂_periodPair, h₄, mul_zero]) hF
  by_cases h₆ : ModularForm.E₆ τ = 0
  · -- `j(τ) = 1728`: the regularized squares give equal squares of the division values.
    have hF := h (frickeSquareModularFunction ![0, 1])
    simp only [unop_modularFunctionFieldGLAction_frickeSquareModularFunction,
      coe_frickeSquareModularFunction, frickeSquareMeromorphicFunction_ofQuotient_mk,
      OnePoint.coe_eq_coe, frickeSquareFunction_def] at hF
    have hc : ModularForm.E₄ τ ^ 2 / _root_.ModularForm.discriminant τ ≠ 0 := by
      simp [h₄, hΔ]
    rw [div_left_inj₀ (pow_ne_zero 4 hπ), mul_right_inj' hc] at hF
    exact exists_lattice_smul_eq_and_eq_div_sq_of_sq_eq
      (by rw [UpperHalfPlane.g₃_periodPair, h₆, mul_zero]) hF
  · -- `j(τ) ≠ 0, 1728`: the Fricke functions give equal division values, and `c = 1`.
    have hF := h (frickeModularFunction ![0, 1])
    simp only [unop_modularFunctionFieldGLAction_frickeModularFunction,
      coe_frickeModularFunction, frickeMeromorphicFunction_ofQuotient_mk,
      OnePoint.coe_eq_coe] at hF
    exact ⟨1, by rw [one_smul], by simp [(frickeFunction_apply_eq_iff h₄ h₆ _ _).mp hF]⟩

/-- **The common stabilizer of the values at a quadratic point.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`. A level-`N` multiplication matrix `M` in the basis `(τ, 1)` satisfies
`F^M(τ) = F(τ)` for every `F ∈ F_N` if and only if it is the reduction modulo `N` of a unit of
`QuadraticAlgebra ℤ (-C) (-B)`. This holds at every such point, including those with
`j(τ) ∈ {0, 1728}`, where the unit group has four or six elements. -/
theorem forall_modularFunctionFieldGLAction_apply_ofQuotient_eq_iff_mem_unitPeriodMatrixSubgroup
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    {M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)} :
    (∀ F : modularFunctionField N,
      (unop (modularFunctionFieldGLAction N M) F :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) =
        (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ))) ↔
      M ∈ unitPeriodMatrixSubgroup (-C) (-B) N := by
  refine ⟨fun h ↦ ?_, fun hM F ↦
    modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup hτ hM F⟩
  obtain ⟨c, hc, hv⟩ := exists_lattice_smul_eq_and_weightedG2_eq_div h
  obtain ⟨u, hu⟩ := (τ.lattice_smul_periodPair_eq_iff_exists_unit hτ c).mp hc
  refine mem_unitPeriodMatrixSubgroup_of_weightedG2_single_vecMul_eq τ
    (U := unitPeriodMatrixHom (-C) (-B) N u) (mem_unitPeriodMatrixSubgroup_iff.mpr ⟨u, rfl⟩) ?_
  have hU : ((unitPeriodMatrixHom (-C) (-B) N u : GL (Fin 2) (ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N)) =
        (u : QuadraticAlgebra ℤ (-C) (-B)).periodMulMatrix.map (Int.castRingHom (ZMod N)) := by
    simp [coe_unitPeriodMatrixHom]
  rw [hv, hU, EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply_of_isUnit hτ
    u.isUnit, hu]

end TauCeti
