/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Translation
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Overlattice

/-!
# Vélu's quotient of a lattice curve is the curve of the overlattice

Let `Λ ⊆ Λ_M` be period lattices. The identity of `ℂ` induces an isogeny `E_Λ → E_{Λ_M}`
(`PeriodPair.scalarIsogeny` at `c = 1`) whose kernel `Φ` is `Λ_M / Λ` under uniformization. Vélu's
construction gives a second model of the quotient by `Φ`, the curve `veluCurve E_Λ Φ`, defined
algebraically from sums of translated coordinates. This file shows that the two quotients are
equal, not only isomorphic: they have the same Weierstrass equation, and the isogeny
`E_Λ → E_{Λ_M}` pulls the coordinates of `E_{Λ_M}` back to Vélu's coordinates.

On the torus `ℂ / Λ`, translation by the point of `w` is `f(z) ↦ f(z + w)`. So Vélu's coordinates
are the sums of `℘_Λ(z + w) - ℘_Λ(w)` and of `(℘'_Λ(z + w) - ℘'_Λ(w)) / 2` over representatives `w`
of `Λ_M / Λ`. By the distribution formulas `PeriodPair.weierstrassP_eq_tsum_quotient` and
`PeriodPair.derivWeierstrassP_eq_tsum_quotient` these are `℘_{Λ_M}(z)` and `℘'_{Λ_M}(z) / 2`. Only
one Weierstrass equation is satisfied by Vélu's coordinates, so it is the equation of `E_{Λ_M}`.
The rational form of the same formulas is in
`TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Distribution`.

Every finite subgroup of the points of `E_Λ` arises from a lattice `Λ_M` in this way
(`PeriodPair.exists_ker_toPointHom_scalarIsogeny_one_eq`).

## Main results

* `PeriodPair.scalarFunctionFieldHom_genericX`,
  `PeriodPair.scalarFunctionFieldHom_genericY`: the isogeny induced by `c Λ ⊆ Λ_M`
  pulls the coordinates back to Vélu's coordinates scaled by `c⁻²` and `c⁻³`, respectively.
* `PeriodPair.veluCurve_eq_weierstrassCurve`: Vélu's quotient curve is the curve of `Λ_M`;
  `PeriodPair.veluCurve_ker_scalarIsogeny` identifies the quotient by the kernel of multiplication
  by `c` with the curve of `c⁻¹ Λ_M`.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.12 and VI.4.
-/

public section

open TauCeti TauCeti.RiemannSurface WeierstrassCurve WeierstrassCurve.Affine

namespace PeriodPair

variable {L M : PeriodPair} (Φ : AddSubgroup (L.weierstrassCurve⁄ℂ).toAffine.Point)

attribute [local instance] Fintype.ofFinite

/-- If `Λ_M` is the inverse image of `Φ` under uniformization, then the points of `Φ` have
representatives in `Λ_M` along which the distribution formulas for `℘` and `℘'` hold. -/
private theorem exists_representatives [Finite Φ]
    (hΦ : ∀ z, Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ Φ ↔ z ∈ M.lattice) :
    ∃ r : Φ → ℂ, (∀ P, Point.equivBaseChangeSelf _ (L.weierstrassPoint (r P)) = P) ∧
      (∀ z, ℘[M] z = ∑ P, (℘[L] (z + r P) - ℘[L] (r P))) ∧
      ∀ z, ℘'[M] z = ∑ P, ℘'[L] (z + r P) := by
  have hle : L.lattice ≤ M.lattice := fun z hz ↦
    (hΦ z).mp (by rw [L.weierstrassPoint_of_mem hz, map_zero]; exact Φ.zero_mem)
  -- The class of `l` corresponds to the point of `-l`, whose translate is its summand.
  let ψ : M.lattice.toAddSubgroup →+ (L.weierstrassCurve⁄ℂ).toAffine.Point :=
    -(Point.equivBaseChangeSelf _).toAddMonoidHom.comp
      (L.weierstrassPointHom.comp M.lattice.toAddSubgroup.subtype)
  have hψ (l : M.lattice.toAddSubgroup) :
      ψ l = Point.equivBaseChangeSelf _ (L.weierstrassPoint (-l)) := by
    simp [ψ, ← weierstrassPointHom_apply]
  let φ : M.lattice.toAddSubgroup →+ Φ := ψ.codRestrict Φ fun l ↦ by
    rw [hψ, hΦ]
    exact neg_mem l.property
  have hφ_coe (l : M.lattice.toAddSubgroup) :
      (φ l : (L.weierstrassCurve⁄ℂ).toAffine.Point) =
        Point.equivBaseChangeSelf _ (L.weierstrassPoint (-l)) := by
    simp only [φ, AddMonoidHom.codRestrict_apply, hψ]
  have hφ : Function.Surjective φ := by
    rintro ⟨P, hP⟩
    obtain ⟨P, rfl⟩ := (Point.equivBaseChangeSelf _).surjective P
    obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
    exact ⟨⟨-z, neg_mem ((hΦ z).mp hP)⟩, Subtype.ext (by simp [hφ_coe])⟩
  have hker : L.lattice.toAddSubgroup.addSubgroupOf M.lattice.toAddSubgroup = φ.ker := by
    ext l
    rw [AddMonoidHom.ker_codRestrict, AddMonoidHom.mem_ker, hψ]
    simp [AddSubgroup.mem_addSubgroupOf]
  let e := (QuotientAddGroup.liftEquiv _ hφ hker).toEquiv
  have he (P : Φ) : Point.equivBaseChangeSelf _
      (L.weierstrassPoint (-((e.symm P).out : M.lattice.toAddSubgroup))) = P := by
    have h := QuotientAddGroup.liftEquiv_mk _ hφ hker (e.symm P).out
    rw [QuotientAddGroup.out_eq'] at h
    rw [← hφ_coe, ← h]
    exact congrArg Subtype.val (e.apply_symm_apply P)
  refine ⟨fun P ↦ -((e.symm P).out : M.lattice.toAddSubgroup), he, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [weierstrassP_eq_tsum_quotient hle, ← e.symm.tsum_eq, tsum_fintype]
    simp only [sub_eq_add_neg]
  · rw [derivWeierstrassP_eq_tsum_quotient hle, ← e.symm.tsum_eq, tsum_fintype]
    simp only [sub_eq_add_neg]

/-- For the isogeny induced by `c Λ ⊆ Λ_M` with kernel `Φ`, the pullback of the
`x`-coordinate is Vélu's `x`-coordinate scaled by `c⁻²`. -/
theorem scalarFunctionFieldHom_genericX [Finite Φ] (c : ℂˣ)
    (hΦ : ∀ z, Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ Φ ↔ (c : ℂ) * z ∈ M.lattice)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ M.lattice) :
    scalarFunctionFieldHom c h M.weierstrassCurve.toAffine.genericX =
      ((c : ℂ) ^ 2)⁻¹ • veluX L.weierstrassCurve.toAffine Φ := by
  rw [eq_inv_smul_iff₀ (pow_ne_zero 2 c.ne_zero)]
  obtain ⟨r, hr, hP, -⟩ := exists_representatives Φ (M := c⁻¹ • M) fun z ↦ by
    rw [hΦ, ← (c⁻¹ • M).mul_mem_lattice_smul_iff c, smul_inv_smul]
  apply L.functionFieldEquiv.injective
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes,
    functionFieldEquiv_scalarFunctionFieldHom_genericX,
    ← IsEllipticFunction.toMeromorphicFunction_const,
    ← IsEllipticFunction.toMeromorphicFunction_mul, veluX_def]
  simp only [← hr]
  refine (functionFieldEquiv_sum_translation_sub Finset.univ r
    L.isEllipticFunction_weierstrassP _ (by simp) _ (.of_forall fun z ↦ ?_)).symm
  have hs := (c⁻¹ • M).weierstrassP_smul c z
  rw [smul_inv_smul, eq_div_iff (pow_ne_zero 2 c.ne_zero), mul_comm] at hs
  simp only [Pi.mul_apply, hs, hP, Point.xCoord_equivBaseChangeSelf,
    xCoord_weierstrassPoint, Finset.sum_sub_distrib]

/-- For the isogeny induced by `c Λ ⊆ Λ_M` with kernel `Φ`, the pullback of the
`y`-coordinate is Vélu's `y`-coordinate scaled by `c⁻³`. -/
theorem scalarFunctionFieldHom_genericY [Finite Φ] (c : ℂˣ)
    (hΦ : ∀ z, Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ Φ ↔ (c : ℂ) * z ∈ M.lattice)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ M.lattice) :
    scalarFunctionFieldHom c h M.weierstrassCurve.toAffine.genericY =
      ((c : ℂ) ^ 3)⁻¹ • veluY L.weierstrassCurve.toAffine Φ := by
  rw [eq_inv_smul_iff₀ (pow_ne_zero 3 c.ne_zero)]
  obtain ⟨r, hr, -, hP⟩ := exists_representatives Φ (M := c⁻¹ • M) fun z ↦ by
    rw [hΦ, ← (c⁻¹ • M).mul_mem_lattice_smul_iff c, smul_inv_smul]
  -- The subtracted constant is `℘'_{c⁻¹ Λ_M}(0) / 2 = 0`.
  have h0 : ∑ P, ℘'[L] (r P) = 0 := by simpa using (hP 0).symm
  have h2 : L.IsEllipticFunction fun _ ↦ 2 := .const L 2
  have h2' : h2.toMeromorphicFunction = 2 := by
    rw [IsEllipticFunction.toMeromorphicFunction_const, map_ofNat]
  apply L.functionFieldEquiv.injective
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes,
    functionFieldEquiv_scalarFunctionFieldHom_genericY,
    ← mul_div_assoc, ← IsEllipticFunction.toMeromorphicFunction_const,
    ← IsEllipticFunction.toMeromorphicFunction_mul, veluY_def, ← h2',
    ← IsEllipticFunction.toMeromorphicFunction_div]
  simp only [← hr]
  refine (functionFieldEquiv_sum_translation_sub Finset.univ r
    (L.isEllipticFunction_derivWeierstrassP.div h2) _ (by
      rw [L.isEllipticFunction_derivWeierstrassP.toMeromorphicFunction_div h2, h2',
        functionFieldEquiv_genericY, toMeromorphicFunction_derivWeierstrassP]) _
    (.of_forall fun z ↦ ?_)).symm
  have hs := (c⁻¹ • M).derivWeierstrassP_smul c z
  rw [smul_inv_smul, eq_div_iff (pow_ne_zero 3 c.ne_zero), mul_comm] at hs
  simp [hs, hP, Point.yCoord_equivBaseChangeSelf, yCoord_weierstrassPoint, ← Finset.sum_div, h0]

/-- **Vélu's quotient of a lattice curve is the curve of the overlattice.** If `Λ_M` is the inverse
image of the finite subgroup `Φ` under uniformization, then Vélu's quotient of `E_Λ` by `Φ` and
the curve `E_{Λ_M}` have the same Weierstrass equation. -/
theorem veluCurve_eq_weierstrassCurve [Finite Φ]
    (hΦ : ∀ z, Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ Φ ↔ z ∈ M.lattice) :
    veluCurve L.weierstrassCurve.toAffine Φ = M.weierstrassCurve := by
  have h : ∀ z ∈ L.lattice, ((1 : ℂˣ) : ℂ) * z ∈ M.lattice := fun z hz ↦ by
    rw [Units.val_one, one_mul, ← hΦ, L.weierstrassPoint_of_mem hz, map_zero]
    exact Φ.zero_mem
  refine (eq_veluCurve_of_equation _ Φ ?_).symm
  have hΦ' : ∀ z, Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ Φ ↔
      ((1 : ℂˣ) : ℂ) * z ∈ M.lattice := by simpa using hΦ
  simpa only [scalarFunctionFieldHom_genericX Φ 1 hΦ' h, scalarFunctionFieldHom_genericY Φ 1 hΦ' h,
    Units.val_one, one_pow, inv_one, one_smul] using
    Equation.baseChange (scalarFunctionFieldHom 1 h)
      M.weierstrassCurve.toAffine.equation_genericX_genericY

/-- Vélu's quotient by the kernel of the isogeny induced by `c Λ ⊆ Λ_M` is the curve of
the inverse image lattice `c⁻¹ Λ_M`. -/
@[simp]
theorem veluCurve_ker_scalarIsogeny (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ M.lattice) :
    veluCurve L.weierstrassCurve.toAffine (scalarIsogeny c h).ker = (c⁻¹ • M).weierstrassCurve :=
  veluCurve_eq_weierstrassCurve _ fun z ↦ by
    rw [weierstrassPoint_mem_ker_scalarIsogeny_iff, ← (c⁻¹ • M).mul_mem_lattice_smul_iff c,
      smul_inv_smul]

end PeriodPair
