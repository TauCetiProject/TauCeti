/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Weber
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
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

The matrix of a unit with image `c` divides every division value at `τ` by `c²`
(`TauCeti.EisensteinSeries.weightedG2_single_vecMul_unitPeriodMatrixHom_apply`). Conversely, the
same argument applies to a general `g ∈ GL(2, ℤ/Nℤ)` that divides every division value at `τ` by
`c²` for some `c` preserving `ℤ τ + ℤ`: it is the reduction of a unit
(`TauCeti.exists_mem_unitPeriodMatrixSubgroup_coe_eq_of_weightedG2_single_vecMul_eq_div`). At the
exceptional points, where the Fricke values vanish, the matrices preserving the values of the
regularized products `f_a f_b / (j - 1728)`, respectively `f_a f_b² / j`, are therefore exactly
the reductions of the units (`TauCeti.forall_frickePairFunction_vecMul_apply_eq_iff`,
`TauCeti.forall_frickeTripleFunction_vecMul_apply_eq_iff`): a nonzero division value fixes one
scaling factor `c⁻²` for all of them.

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
      ![0, 1] ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)) ≠ 0 :=
    g.vecMul_ne_zero fun h0 ↦ by simpa using congrFun h0 1
  rcases (EisensteinSeries.weightedG2_single_apply_eq_iff (hne _) (hne _) τ).mp h with h | h
  · rwa [periodMatrixGroup.ext_of_vecMul_eq h]
  · obtain ⟨u, rfl⟩ := mem_unitPeriodMatrixSubgroup_iff.mp hU
    rw [periodMatrixGroup.ext_of_vecMul_eq (M := M) (M' := unitPeriodMatrixHom a b N (-u)) (by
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
    have h₆ := ModularForm.E₆_ne_zero_of_E₄_eq_zero h₄
    have hF := h (frickeTripleModularFunction ![0, 1] ![0, 1] ![0, 1])
    simp only [unop_modularFunctionFieldGLAction_frickeTripleModularFunction,
      coe_frickeTripleModularFunction, frickeTripleMeromorphicFunction_ofQuotient_mk,
      OnePoint.coe_eq_coe, frickeTripleFunction_def, ← pow_three'] at hF
    have hc : ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 ≠ 0 := by
      simp [h₆, hΔ]
    rw [div_left_inj₀ (pow_ne_zero 6 hπ), mul_right_inj' hc] at hF
    exact exists_lattice_smul_eq_and_eq_div_sq_of_pow_three_eq
      (by rw [UpperHalfPlane.g₂_periodPair, h₄, mul_zero]) hF
  by_cases h₆ : ModularForm.E₆ τ = 0
  · -- `j(τ) = 1728`: the regularized squares give equal squares of the division values.
    have hF := h (frickePairModularFunction ![0, 1] ![0, 1])
    simp only [unop_modularFunctionFieldGLAction_frickePairModularFunction,
      coe_frickePairModularFunction, frickePairMeromorphicFunction_ofQuotient_mk,
      OnePoint.coe_eq_coe, frickePairFunction_def, ← pow_two] at hF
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

/-- **The matrix of a unit rescales division values.** Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0` and
let `u` be a unit of `QuadraticAlgebra ℤ (-C) (-B)`, with image `s = u.re + u.im τ`. Its
level-`N` matrix `unitPeriodMatrixHom (-C) (-B) N u` divides every division value at `τ` by
`s²`. -/
theorem EisensteinSeries.weightedG2_single_vecMul_unitPeriodMatrixHom_apply {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (u : (QuadraticAlgebra ℤ (-C) (-B))ˣ)
    (a : Fin 2 → ZMod N) :
    EisensteinSeries.weightedG2
        (Pi.single (a ᵥ* ((unitPeriodMatrixHom (-C) (-B) N u : GL (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ =
      EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ /
        (((u : QuadraticAlgebra ℤ (-C) (-B)).re : ℂ) +
          (u : QuadraticAlgebra ℤ (-C) (-B)).im * τ) ^ 2 := by
  have hU : ((unitPeriodMatrixHom (-C) (-B) N u : GL (Fin 2) (ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N)) =
        (u : QuadraticAlgebra ℤ (-C) (-B)).periodMulMatrix.map (Int.castRingHom (ZMod N)) := by
    simp [coe_unitPeriodMatrixHom]
  rw [hU, EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply_of_isUnit hτ
    u.isUnit]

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
  rw [hv, EisensteinSeries.weightedG2_single_vecMul_unitPeriodMatrixHom_apply hτ, hu]

/-- **A uniform rescaling of the division values comes from a unit.** Let `τ² + B τ + C = 0`, and
let `c ∈ ℂˣ` preserve the lattice `ℤ τ + ℤ`. If `g ∈ GL(2, ℤ/Nℤ)` divides every nonzero division
value at `τ` by `c²`, then `g` is the reduction modulo `N` of a unit of
`QuadraticAlgebra ℤ (-C) (-B)`: the unit `u` with image `c` gives the same division values, and
`u⁻¹ g` fixes them all, so it is `± 1`. -/
theorem exists_mem_unitPeriodMatrixSubgroup_coe_eq_of_weightedG2_single_vecMul_eq_div {τ : ℍ}
    {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {c : ℂˣ}
    (hc : (c • τ.periodPair).lattice = τ.periodPair.lattice) {g : GL (Fin 2) (ZMod N)}
    (h : ∀ a : Fin 2 → ZMod N, a ≠ 0 →
      EisensteinSeries.weightedG2
          (Pi.single (a ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ =
        EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (c : ℂ) ^ 2) :
    ∃ U ∈ unitPeriodMatrixSubgroup (-C) (-B) N, (U : GL (Fin 2) (ZMod N)) = g := by
  obtain ⟨u, hu⟩ := (τ.lattice_smul_periodPair_eq_iff_exists_unit hτ c).mp hc
  set U := unitPeriodMatrixHom (-C) (-B) N u
  have hUa (a : Fin 2 → ZMod N) :
      EisensteinSeries.weightedG2
          (Pi.single (a ᵥ* ((U : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
            (1 : ℂ)) τ =
        EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (c : ℂ) ^ 2 := by
    rw [← hu]
    exact EisensteinSeries.weightedG2_single_vecMul_unitPeriodMatrixHom_apply hτ u a
  -- `U⁻¹ g` fixes every nonzero division value, so it is `± 1`.
  have hpm : (U : GL (Fin 2) (ZMod N))⁻¹ * g = 1 ∨ (U : GL (Fin 2) (ZMod N))⁻¹ * g = -1 := by
    refine (Matrix.GeneralLinearGroup.forall_weightedG2_single_vecMul_apply_eq_iff _ τ).mp
      fun a ha ↦ ?_
    rw [Units.val_mul, ← Matrix.vecMul_vecMul,
      h _ (((U : GL (Fin 2) (ZMod N))⁻¹).vecMul_ne_zero ha), ← hUa, Matrix.vecMul_vecMul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
  rcases hpm with h1 | h1
  · exact ⟨U, mem_unitPeriodMatrixSubgroup_iff.mpr ⟨u, rfl⟩, inv_mul_eq_one.mp h1⟩
  · refine ⟨unitPeriodMatrixHom (-C) (-B) N (-u), mem_unitPeriodMatrixSubgroup_iff.mpr ⟨-u, rfl⟩,
      ?_⟩
    rw [unitPeriodMatrixHom_neg, coe_neg_periodMatrixGroup, inv_mul_eq_iff_eq_mul.mp h1,
      mul_neg_one]

/-- **The common stabilizer of the regularized products at `j = 1728`.** Let `τ² + B τ + C = 0`
with `j(τ) = 1728`, that is `E₆(τ) = 0`, so that every Fricke value at `τ` vanishes. Then
`g ∈ GL(2, ℤ/Nℤ)` satisfies `(f_{a g} f_{b g} / (j - 1728))(τ) = (f_a f_b / (j - 1728))(τ)` for
all nonzero `a`, `b` exactly when it is the reduction modulo `N` of a unit of
`QuadraticAlgebra ℤ (-C) (-B)`. The regularized squares alone do not suffice: at level `3`,
complex conjugation of `ℤ[i] / 3` preserves every square `℘(z)²` of a division value. -/
theorem forall_frickePairFunction_vecMul_apply_eq_iff {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₆ : ModularForm.E₆ τ = 0) (g : GL (Fin 2) (ZMod N)) :
    (∀ a b : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 →
      frickePairFunction (a ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) τ = frickePairFunction a b τ) ↔
      ∃ U ∈ unitPeriodMatrixSubgroup (-C) (-B) N, (U : GL (Fin 2) (ZMod N)) = g := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne N 1 with rfl | hN
    · exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
    have hκ : ModularForm.E₄ τ ^ 2 / _root_.ModularForm.discriminant τ ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (ModularForm.E₄_ne_zero_of_E₆_eq_zero h₆))
        (_root_.ModularForm.discriminant_ne_zero τ)
    have hπ : ((2 * π * Complex.I) ^ 4 : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    -- `g` preserves the products of two division values.
    have hG (a b : Fin 2 → ZMod N) (ha : a ≠ 0) (hb : b ≠ 0) :
        EisensteinSeries.weightedG2
            (Pi.single (a ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ *
          EisensteinSeries.weightedG2
            (Pi.single (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ =
        EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ *
          EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ := by
      have h' := h a b ha hb
      rwa [frickePairFunction_def, frickePairFunction_def, div_left_inj₀ hπ,
        mul_right_inj' hκ] at h'
    -- A nonzero division value fixes the sign of the scaling factor.
    obtain ⟨b, hb, hGb⟩ := EisensteinSeries.exists_weightedG2_single_ne_zero hN τ
    have hsq : EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ ^ 2 =
        EisensteinSeries.weightedG2
          (Pi.single (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ ^ 2 := by
      rw [sq, sq, hG b b hb hb]
    obtain ⟨c, hc, hv⟩ := exists_lattice_smul_eq_and_eq_div_sq_of_sq_eq
      (by rw [UpperHalfPlane.g₃_periodPair, h₆, mul_zero]) hsq
    have hGbg : EisensteinSeries.weightedG2
        (Pi.single (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ ≠ 0 :=
      fun h0 ↦ hGb (by rw [hv, h0, zero_div])
    refine exists_mem_unitPeriodMatrixSubgroup_coe_eq_of_weightedG2_single_vecMul_eq_div hτ hc
      fun a ha ↦ mul_right_cancel₀ hGbg ?_
    rw [hG a b ha hb, hv]
    ring
  · rintro ⟨U, hU, rfl⟩ a b - -
    simpa using modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup hτ hU
      (frickePairModularFunction a b)

/-- **The common stabilizer of the regularized products at `j = 0`.** Let `τ² + B τ + C = 0`
with `j(τ) = 0`, that is `E₄(τ) = 0`, so that every Fricke value at `τ` vanishes. Then
`g ∈ GL(2, ℤ/Nℤ)` satisfies `(f_{a g} f_{b g}² / j)(τ) = (f_a f_b² / j)(τ)` for all nonzero `a`,
`b` exactly when it is the reduction modulo `N` of a unit of `QuadraticAlgebra ℤ (-C) (-B)`. The
products `f_a f_b f_b / j` thus suffice among the regularized products `f_a f_b f_c / j`; the
units preserve all of the latter. -/
theorem forall_frickeTripleFunction_vecMul_apply_eq_iff {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₄ : ModularForm.E₄ τ = 0) (g : GL (Fin 2) (ZMod N)) :
    (∀ a b : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 →
      frickeTripleFunction (a ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) τ = frickeTripleFunction a b b τ) ↔
      ∃ U ∈ unitPeriodMatrixSubgroup (-C) (-B) N, (U : GL (Fin 2) (ZMod N)) = g := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne N 1 with rfl | hN
    · exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
    have hκ : ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 ≠ 0 :=
      div_ne_zero (pow_ne_zero 3 (ModularForm.E₆_ne_zero_of_E₄_eq_zero h₄))
        (pow_ne_zero 2 (_root_.ModularForm.discriminant_ne_zero τ))
    have hπ : ((2 * π * Complex.I) ^ 6 : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    -- `g` preserves the products `G_a G_b²` of three division values.
    have hG (a b : Fin 2 → ZMod N) (ha : a ≠ 0) (hb : b ≠ 0) :
        EisensteinSeries.weightedG2
            (Pi.single (a ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ *
          EisensteinSeries.weightedG2
            (Pi.single (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ *
          EisensteinSeries.weightedG2
            (Pi.single (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ =
        EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ *
          EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ *
          EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ := by
      have h' := h a b ha hb
      rwa [frickeTripleFunction_def, frickeTripleFunction_def, div_left_inj₀ hπ,
        mul_right_inj' hκ] at h'
    -- A nonzero division value fixes the cube root of unity of the scaling factor.
    obtain ⟨b, hb, hGb⟩ := EisensteinSeries.exists_weightedG2_single_ne_zero hN τ
    have hcube : EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ ^ 3 =
        EisensteinSeries.weightedG2
          (Pi.single (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ ^ 3 := by
      rw [pow_three, pow_three, ← mul_assoc, ← mul_assoc, hG b b hb hb]
    obtain ⟨c, hc, hv⟩ := exists_lattice_smul_eq_and_eq_div_sq_of_pow_three_eq
      (by rw [UpperHalfPlane.g₂_periodPair, h₄, mul_zero]) hcube
    have hGbg : EisensteinSeries.weightedG2
        (Pi.single (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ ≠ 0 :=
      fun h0 ↦ hGb (by rw [hv, h0, zero_div])
    have hcc : ((c * c) • τ.periodPair).lattice = τ.periodPair.lattice := by
      rw [mul_smul, PeriodPair.lattice_smul_eq_of_lattice_eq (c := c) hc, hc]
    refine exists_mem_unitPeriodMatrixSubgroup_coe_eq_of_weightedG2_single_vecMul_eq_div hτ hcc
      fun a ha ↦ mul_right_cancel₀ (mul_ne_zero hGbg hGbg) ?_
    rw [← mul_assoc, hG a b ha hb, hv, Units.val_mul]
    ring
  · rintro ⟨U, hU, rfl⟩ a b - -
    simpa using modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup hτ hU
      (frickeTripleModularFunction a b b)

end TauCeti
