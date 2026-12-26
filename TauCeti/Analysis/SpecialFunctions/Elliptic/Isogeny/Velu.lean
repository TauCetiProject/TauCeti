/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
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

* `PeriodPair.scalarFunctionFieldHom_one_genericX`,
  `PeriodPair.scalarFunctionFieldHom_one_genericY`: the isogeny induced by `Λ ⊆ Λ_M`
  pulls the coordinates back to Vélu's coordinates.
* `PeriodPair.veluCurve_eq_weierstrassCurve`: Vélu's quotient curve is the curve of `Λ_M`;
  `PeriodPair.veluCurve_ker_scalarIsogeny_one` is the case of the kernel of that isogeny.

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

/-- A sum of translates by the points of `Φ`, less a constant, in terms of elliptic functions. -/
private theorem functionFieldEquiv_sum_translation_sub [Finite Φ] {r : Φ → ℂ}
    (hr : ∀ P, Point.equivBaseChangeSelf _ (L.weierstrassPoint (r P)) = P) {f F : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (hF : L.IsEllipticFunction F)
    {g : L.weierstrassCurve.toAffine.FunctionField}
    (hg : L.functionFieldEquiv g = hf.toMeromorphicFunction) (c : ℂ)
    (h : ∀ z, F z = ∑ P, f (z + r P) - c) :
    L.functionFieldEquiv ((∑ P : Φ, translation L.weierstrassCurve.toAffine P g) -
      algebraMap ℂ _ c) = hF.toMeromorphicFunction := by
  have ht (P : Φ) : L.functionFieldEquiv (translation L.weierstrassCurve.toAffine P g) =
      L.toMeromorphicFunctionAlgHom ⟨_, mem_ellipticSubalgebra.mpr (hf.comp_add_const (r P))⟩ := by
    rw [← hr P, functionFieldEquiv_translation, hg, hf.translateAlgEquiv_toMeromorphicFunction,
      toMeromorphicFunctionAlgHom_apply]
  rw [map_sub, map_sum, AlgEquiv.commutes, Finset.sum_congr rfl fun P _ ↦ ht P, ← map_sum,
    ← AlgHom.commutes L.toMeromorphicFunctionAlgHom c, ← map_sub,
    ← L.toMeromorphicFunctionAlgHom_apply ⟨F, mem_ellipticSubalgebra.mpr hF⟩]
  congr 1
  ext z
  simp [h z]

/-- **The lattice isogeny in Vélu's coordinates**: if `Λ_M` is the inverse image of `Φ` under
uniformization, then the isogeny `E_Λ → E_{Λ_M}` induced by `Λ ⊆ Λ_M` pulls the `x`-coordinate back
to Vélu's `x`-coordinate for `Φ`. -/
theorem scalarFunctionFieldHom_one_genericX [Finite Φ]
    (hΦ : ∀ z, Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ Φ ↔ z ∈ M.lattice)
    (h : ∀ z ∈ L.lattice, ((1 : ℂˣ) : ℂ) * z ∈ M.lattice) :
    scalarFunctionFieldHom 1 h M.weierstrassCurve.toAffine.genericX =
      veluX L.weierstrassCurve.toAffine Φ := by
  obtain ⟨r, hr, hP, -⟩ := exists_representatives Φ hΦ
  apply L.functionFieldEquiv.injective
  rw [functionFieldEquiv_scalarFunctionFieldHom_genericX, veluX_def]
  refine (functionFieldEquiv_sum_translation_sub Φ hr L.isEllipticFunction_weierstrassP _
    (by simp) _ fun z ↦ ?_).symm
  have hx (P : Φ) : Point.xCoord (P : (L.weierstrassCurve⁄ℂ).toAffine.Point) = ℘[L] (r P) := by
    rw [← hr P, Point.xCoord_equivBaseChangeSelf, xCoord_weierstrassPoint]
  simp only [Units.val_one, one_mul, hP, hx, Finset.sum_sub_distrib]

/-- **The lattice isogeny in Vélu's coordinates**: if `Λ_M` is the inverse image of `Φ` under
uniformization, then the isogeny `E_Λ → E_{Λ_M}` induced by `Λ ⊆ Λ_M` pulls the `y`-coordinate back
to Vélu's `y`-coordinate for `Φ`. -/
theorem scalarFunctionFieldHom_one_genericY [Finite Φ]
    (hΦ : ∀ z, Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ Φ ↔ z ∈ M.lattice)
    (h : ∀ z ∈ L.lattice, ((1 : ℂˣ) : ℂ) * z ∈ M.lattice) :
    scalarFunctionFieldHom 1 h M.weierstrassCurve.toAffine.genericY =
      veluY L.weierstrassCurve.toAffine Φ := by
  obtain ⟨r, hr, -, hP⟩ := exists_representatives Φ hΦ
  have hy (P : Φ) : Point.yCoord (P : (L.weierstrassCurve⁄ℂ).toAffine.Point) = ℘'[L] (r P) / 2 := by
    rw [← hr P, Point.yCoord_equivBaseChangeSelf, yCoord_weierstrassPoint]
  -- The subtracted constant is `℘'_{Λ_M}(0) / 2 = 0`.
  have h0 : ∑ P, ℘'[L] (r P) = 0 := by simpa using (hP 0).symm
  have h2 : L.IsEllipticFunction fun _ ↦ 2 := .const L 2
  have h2' : h2.toMeromorphicFunction = 2 := by
    rw [IsEllipticFunction.toMeromorphicFunction_const, map_ofNat]
  apply L.functionFieldEquiv.injective
  rw [functionFieldEquiv_scalarFunctionFieldHom_genericY, veluY_def, ← h2',
    ← IsEllipticFunction.toMeromorphicFunction_div]
  refine (functionFieldEquiv_sum_translation_sub Φ hr
    (L.isEllipticFunction_derivWeierstrassP.div h2) _ (by
      rw [L.isEllipticFunction_derivWeierstrassP.toMeromorphicFunction_div h2, h2',
        functionFieldEquiv_genericY, toMeromorphicFunction_derivWeierstrassP]) _ fun z ↦ ?_).symm
  simp [hP, hy, ← Finset.sum_div, h0]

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
  rw [← scalarFunctionFieldHom_one_genericX Φ hΦ h, ← scalarFunctionFieldHom_one_genericY Φ hΦ h]
  exact Equation.baseChange (scalarFunctionFieldHom 1 h)
    M.weierstrassCurve.toAffine.equation_genericX_genericY

/-- Vélu's quotient of `E_Λ` by the kernel of the isogeny induced by `Λ ⊆ Λ_M` is `E_{Λ_M}`. -/
@[simp]
theorem veluCurve_ker_scalarIsogeny_one (h : ∀ z ∈ L.lattice, ((1 : ℂˣ) : ℂ) * z ∈ M.lattice) :
    veluCurve L.weierstrassCurve.toAffine (scalarIsogeny 1 h).ker = M.weierstrassCurve :=
  veluCurve_eq_weierstrassCurve _ fun z ↦ by simp

end PeriodPair
