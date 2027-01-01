/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Ramification at the cusps of modular curves

For a finite-index subgroup of SL₂(ℤ), the local multiplicity over X(1) at γ∞ is the
signed width. Indeed, the stabilizer upstairs in the effective group records both signs
of the conjugate of a translation. This identifies the exponents in the cusp charts of
the compactification with the arithmetic widths used in the dimension formulas.

For Γ₁(N) the multiplicity at a/c is N / gcd(c,N) except at level four, where one uses
the Γ₀(4) width. In particular the irregular cusp 1/2 has multiplicity one despite having
strict width two. The width ratio also gives the ramification index of X₁(N) → X₀(N)
at every cusp. See Diamond and Shurman, *A First Course in Modular Forms*, §§2.4, 3.8.
-/

public section

open Matrix Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint Subgroup
  Subgroup.CompactifiedQuotient CongruenceSubgroup TauCeti.RiemannSurface
open scoped MatrixGroups

namespace Subgroup

private theorem comap_map_sl2zToPSL2R (K : Subgroup SL(2, ℤ)) :
    (K.map sl2zToPSL2R).comap sl2zToPSL2R = K.adjoinNegOne := by
  rw [comap_map_eq, sl2zToPSL2R_ker, ← withCenter_def, withCenter_eq_adjoinNegOne]

/-- The multiplicity over the level-one cusp is the least positive translation exponent
at γ∞ for which either sign of the conjugated translation belongs to the subgroup. -/
@[simp]
theorem localMultiplicity_compactifiedQuotientMap_cuspOrbitOfSL2Z
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (γ : SL(2, ℤ)) :
    localMultiplicity (compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)
      (ofCusp (H.cuspOrbitOfSL2Z γ)) = H.signedWidth γ := by
  let g : psl2zToPSL2R.range := ⟨sl2zToPSL2R γ,
    TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨γ, rfl⟩⟩
  let D := TauCeti.ModularGroup.cuspDatumInfty
  have hs : stabilizer psl2zToPSL2R.range (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) =
      zpowers ((MulAut.conj g).toMonoidHom D.generator) := by
    rw [← MonoidHom.map_zpowers (MulAut.conj g).toMonoidHom, D.zpowers_generator,
      TauCeti.ModularGroup.cuspDatumInfty_cusp]
    exact stabilizer_smul_eq_stabilizer_map_conj g (∞ : OnePoint ℝ)
  let c : (H.map sl2zToPSL2R).cuspPoints := ⟨sl2zToPSL2R γ • ∞,
    mem_cuspPoints.mpr (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ)⟩
  have hc : H.cuspOrbitOfSL2Z γ = (H.map sl2zToPSL2R).cuspOrbitMk c :=
    Subtype.ext (by rw [cuspOrbitOfSL2Z_val, cuspOrbitMk_val])
  rw [hc, localMultiplicity_compactifiedQuotientMap_ofCusp_cuspOrbitMk]
  dsimp only [c]
  rw [hs]
  refine Nat.dvd_right_iff_eq.mp fun m ↦ ?_
  -- Read divisibility by the stabilizer index as membership of a power of its generator.
  rw [relIndex, ← pow_mem_iff_index_dvd _ (zpowers_mk_self_eq_top _) m]
  rw [mem_subgroupOf, coe_pow, mem_subgroupOf, ← map_pow, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  simp only [coe_mul, coe_inv, coe_pow, D, TauCeti.ModularGroup.cuspDatumInfty_generator,
    psl2zToPSL2R_mk, g]
  -- Pull the projective membership test back along SL₂(ℤ) → PSL₂(ℝ).
  rw [← map_pow, ← map_mul, ← map_inv, ← map_mul, ← mem_comap, comap_map_sl2zToPSL2R,
    signedWidth_dvd_iff]

/-- In a tower of modular curves the signed width upstairs is the signed width downstairs
times the local multiplicity of the intermediate map. -/
theorem signedWidth_eq_mul_localMultiplicity {H K : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] (h : H.map sl2zToPSL2R ≤ K.map sl2zToPSL2R)
    (γ : SL(2, ℤ)) :
    H.signedWidth γ = K.signedWidth γ *
      localMultiplicity (compactifiedQuotientMap h) (ofCusp (H.cuspOrbitOfSL2Z γ)) := by
  have hle := map_le_iff_le_comap.mp h
  rw [comap_map_sl2zToPSL2R] at hle
  have : K.FiniteIndex := K.finiteIndex_adjoinNegOne_iff.mp (finiteIndex_of_le hle)
  have hk := K.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [← localMultiplicity_compactifiedQuotientMap_cuspOrbitOfSL2Z,
    ← compactifiedQuotientMap_comp h hk]
  rw [localMultiplicity_comp_of_eventually_mdifferentiableAt
    (.of_forall (mdifferentiable_compactifiedQuotientMap hk))
    (.of_forall (mdifferentiable_compactifiedQuotientMap h)),
    compactifiedQuotientMap_ofCusp, cuspOrbitMap_cuspOrbitOfSL2Z,
    localMultiplicity_compactifiedQuotientMap_cuspOrbitOfSL2Z]

end Subgroup

namespace TauCeti

variable (N : ℕ) [NeZero N] (γ : SL(2, ℤ))

/-- At a cusp of denominator c let g = gcd(c,N). The ramification index of X₁(N) → X₀(N)
is gcd(g,N/g), except at level four where the map is an isomorphism. -/
@[simp]
theorem localMultiplicity_compactifiedQuotientMap_Gamma1_Gamma0_ofCusp :
    localMultiplicity (compactifiedQuotientMap (map_mono (f := sl2zToPSL2R) (Gamma1_le_Gamma0 N)))
      (ofCusp ((Gamma1 N).cuspOrbitOfSL2Z γ)) =
      if N = 4 then 1 else Nat.gcd (Int.gcd (γ 1 0) N) (N / Int.gcd (γ 1 0) N) := by
  apply Nat.eq_of_mul_eq_mul_left (signedWidth_pos (Γ := Gamma0 N) γ)
  rw [← signedWidth_eq_mul_localMultiplicity, signedWidth_Gamma1, signedWidth_Gamma0]
  split
  · rw [mul_one]
  · rw [cuspWidthGamma0_eq_div_mul_gcd, ← Nat.div_div_eq_div_mul,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

end TauCeti
