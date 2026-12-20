/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Endomorphism
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.ScalarMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.Algebra.Module.ZLattice.FiniteQuotient
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.Analysis.Meromorphic.Derivation
import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Germ
import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Place
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Isogenies of Weierstrass curves induced by lattice maps

For a nonzero complex scalar with `c Λ ⊆ Λ'`, `PeriodPair.scalarIsogeny` realizes multiplication
by `c` on the complex tori as an algebraic isogeny. Its function-field pullback is
`PeriodPair.scalarFunctionFieldHom` and its action on complex points is `PeriodPair.scalarPointHom`.
The degree is the index `d = [Λ' : c Λ]`, and the dual is induced by `d / c`.
For `c = 1`, the lattice inclusion induces the quotient map of tori with dual induced by `d`.
The pullback of the invariant differential is multiplication by `c`, as in the uniformizing
coordinate.

`PeriodPair.weierstrassPoint_mem_ker_scalarIsogeny_iff` identifies the kernel under
uniformization with `(c⁻¹ Λ') / Λ`, which is `Λ' / Λ` for a lattice inclusion (`c = 1`).
By `PeriodPair.existsUnique_comp_scalarIsogeny_eq_iff`, an isogeny from `E_Λ` to a complex
elliptic curve factors uniquely through the scalar isogeny exactly when it kills this subgroup.

Conversely, every isogeny `ψ : E_Λ → E_{Λ'}` is a scalar isogeny, of a unique scalar. The kernel of
`ψ` is `M / Λ` for a lattice `M ⊇ Λ`, so `ψ` differs from the quotient isogeny `E_Λ → E_M` by an
isogeny of degree one `E_M → E_{Λ'}`. That is a change of variables between lattice curves, hence
the rescaling by its scaling factor `u`, with `Λ' = u M`. Allowing the scalar `0`, the morphisms
`E_Λ → E_{Λ'}` are therefore the maps `PeriodPair.scalarHom α` of the `α ∈ ℂ` with `α Λ ⊆ Λ'`,
additively in `α` and compatibly with composition. For `Λ' = Λ` this identifies the endomorphism
ring of `E_Λ` with the multiplier ring `L.lattice.leftOrder = {α ∈ ℂ | α Λ ⊆ Λ}`, the degree of the
endomorphism of `α` being `|α|²`.

## Main results

* `PeriodPair.exists_mem_lattice_iff_toPointHom_eq_zero`: the kernel of an isogeny out of `E_Λ`
  is `M / Λ` for a lattice `M`.
* `PeriodPair.variableChangeIsogeny_eq_scalarIsogeny`: a change of variables between lattice
  curves is the scalar isogeny of its scaling factor.
* `PeriodPair.exists_ker_toPointHom_scalarIsogeny_one_eq`: every finite subgroup of the points
  of `E_Λ` is the kernel of the isogeny induced by a lattice inclusion `Λ ⊆ M`.
* `PeriodPair.exists_scalarIsogeny_eq`, `PeriodPair.scalarIsogeny_inj`,
  `PeriodPair.existsUnique_scalarIsogeny`: every isogeny `E_Λ → E_{Λ'}` is a scalar isogeny, of a
  unique scalar.
* `PeriodPair.exists_scalarHom_eq`, `PeriodPair.scalarHom_inj`, `PeriodPair.scalarHom_add`,
  `PeriodPair.scalarHom_comp`: the morphisms `E_Λ → E_{Λ'}` correspond to the `α` with
  `α Λ ⊆ Λ'`.
* `PeriodPair.leftOrderEquivHom`: the ring isomorphism from the multiplier ring of `Λ` onto the
  endomorphism ring of `E_Λ`, with `PeriodPair.degree_leftOrderEquivHom`: the endomorphism of
  `α` has degree `|α|²`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.10–11
  (the kernel and factorization of separable isogenies).
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.12
  (comparison of quotients with the same kernel).
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VI.4, in particular
  Theorem VI.4.1 (isogenies of complex tori are scalar maps).
-/

public noncomputable section

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace PeriodPair

variable {L L' : PeriodPair} (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice)

private theorem isEquiv_comap_scalarFunctionFieldHom (z : ℂ) :
    ((pointEquivDegreeOnePlace _ (L.weierstrassPoint z)).val.valuation.comap
      (scalarFunctionFieldHom c h).toRingHom).IsEquiv
        (pointEquivDegreeOnePlace _ (L'.weierstrassPoint (c * z))).val.valuation := by
  apply Valuation.isEquiv_of_val_le_one
  intro f
  simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    valuation_pointEquivDegreeOnePlace_weierstrassPoint_le_one_iff,
    functionFieldEquiv_scalarFunctionFieldHom, affineComap_apply_mk, add_zero]

/-- The isogeny of Weierstrass curves induced by `z ↦ c z` for `c Λ ⊆ Λ'`. -/
def scalarIsogeny : Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine where
  pullback := (scalarFunctionFieldHom c h).comp
    (IsScalarTower.toAlgHom ℂ L'.weierstrassCurve.toAffine.CoordinateRing
      L'.weierstrassCurve.toAffine.FunctionField)
  mapsInfinity := by
    apply (CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace _).2
    simpa only [mul_zero, weierstrassPoint_zero, Point.zero_def,
      coe_pointEquivDegreeOnePlace_zero, Place.valuation_infinity] using
      isEquiv_comap_scalarFunctionFieldHom c h 0

/-- The coordinate pullback is the restriction of the scalar map on function fields. -/
@[simp]
theorem scalarIsogeny_pullback :
    (scalarIsogeny c h).pullback = (scalarFunctionFieldHom c h).comp
      (IsScalarTower.toAlgHom ℂ L'.weierstrassCurve.toAffine.CoordinateRing
        L'.weierstrassCurve.toAffine.FunctionField) := (rfl)

/-- The pullback on function fields is precomposition with multiplication by `c` on the torus. -/
@[simp]
theorem fieldPullback_scalarIsogeny :
    (scalarIsogeny c h).fieldPullback = scalarFunctionFieldHom c h :=
  ((scalarIsogeny c h).fieldPullback_unique _ fun x ↦ by simp).symm

/-- The isogeny acts on complex points by the scalar map under uniformization. -/
@[simp]
theorem pointMap_ofIsogeny_scalarIsogeny (P : L.weierstrassCurve.toAffine.Point) :
    (Hom.ofIsogeny (scalarIsogeny c h)).pointMap P = scalarPointHom c h P := by
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [scalarPointHom_weierstrassPoint, Hom.pointMap_ofIsogeny_eq_iff, fieldPullback_scalarIsogeny]
  exact isEquiv_comap_scalarFunctionFieldHom c h z

/-- The induced homomorphism of point groups sends `P(z)` to `P'(c z)`. -/
@[simp]
theorem toPointHom_scalarIsogeny :
    (scalarIsogeny c h).toPointHom = scalarPointHom c h := by
  ext P
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, pointMap_ofIsogeny_scalarIsogeny]

/-- For `c ≠ 0` with `c Λ ⊆ Λ'`, the point represented by `z` lies in the kernel of the
scalar isogeny exactly when `c z ∈ Λ'`. -/
-- Use the lattice test before `Isogeny.mem_ker_iff` expands membership into translation invariance.
@[simp high]
theorem weierstrassPoint_mem_ker_scalarIsogeny_iff (z : ℂ) :
    Point.equivBaseChangeSelf _ (L.weierstrassPoint z) ∈ (scalarIsogeny c h).ker ↔
      (c : ℂ) * z ∈ L'.lattice := by
  rw [mem_ker_iff_toPointHom_eq_zero, toPointHom_scalarIsogeny, ← AddMonoidHom.mem_ker,
    weierstrassPoint_mem_ker_scalarPointHom_iff]

/-- For `c ≠ 0` with `c Λ ⊆ Λ'`, an isogeny from `E_Λ` to a complex elliptic curve factors
uniquely through the isogeny induced by `z ↦ c z` if and only if it kills every point
`P_Λ(z)` with `c z ∈ Λ'`. -/
theorem existsUnique_comp_scalarIsogeny_eq_iff {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (ψ : Isogeny L.weierstrassCurve.toAffine W) :
    (∃! χ : Isogeny L'.weierstrassCurve.toAffine W, χ.comp (scalarIsogeny c h) = ψ) ↔
      ∀ z : ℂ, (c : ℂ) * z ∈ L'.lattice → ψ.toPointHom (L.weierstrassPoint z) = 0 := by
  rw [existsUnique_comp_eq_iff_ker_le (scalarIsogeny c h).card_ker_eq_degree ψ,
    le_iff_mem_imp_mem, (Point.equivBaseChangeSelf L.weierstrassCurve.toAffine).surjective.forall,
    L.weierstrassPoint_surjective.forall]
  simp only [weierstrassPoint_mem_ker_scalarIsogeny_iff, ψ.mem_ker_iff_toPointHom_eq_zero]

/-- The degree is the index of `c Λ` in `Λ'`. -/
@[simp]
theorem degree_scalarIsogeny :
    (scalarIsogeny c h).degree =
      (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup := by
  rw [degree_def, fieldPullback_scalarIsogeny, finrank_fieldRange_scalarFunctionFieldHom]

/-- Multiplication by one on a torus induces the identity isogeny. -/
@[simp]
theorem scalarIsogeny_one :
    scalarIsogeny (L := L) (L' := L) 1 (fun z hz ↦ by simpa using hz) =
      Isogeny.id L.weierstrassCurve.toAffine := by
  apply Hom.ofIsogeny_injective
  rw [← Hom.id_def]
  exact Hom.ext_pointMap fun P ↦ by simp

/-- Composing scalar isogenies multiplies their scalars. -/
@[simp]
theorem scalarIsogeny_comp {L'' : PeriodPair} (d : ℂˣ)
    (h' : ∀ z ∈ L'.lattice, (d : ℂ) * z ∈ L''.lattice) :
    (scalarIsogeny d h').comp (scalarIsogeny c h) =
      scalarIsogeny (d * c) (fun z hz ↦ by rw [Units.val_mul, mul_assoc]; exact h' _ (h z hz)) := by
  apply Hom.ofIsogeny_injective
  refine Hom.ext_pointMap fun P ↦ ?_
  rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
  simp

/-- The dual is the scalar isogeny of `d / c`, where `d = [Λ' : c Λ]` is the degree. -/
theorem dual_scalarIsogeny :
    (scalarIsogeny c h).dual =
      scalarIsogeny (Units.mk0
        ((c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup / (c : ℂ))
        (relIndex_div_ne_zero c h))
        (fun z hz ↦ by rw [Units.val_mk0]; exact relIndex_div_mul_mem_lattice c hz) := by
  apply Hom.ofIsogeny_injective
  refine Hom.ext_pointMap fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := Hom.pointMap_surjective (Hom.ofIsogeny_ne_zero (scalarIsogeny c h)) Q
  rw [pointMap_dual_pointMap, degree_scalarIsogeny, pointMap_ofIsogeny_scalarIsogeny,
    pointMap_ofIsogeny_scalarIsogeny]
  simpa only [Units.val_mk0, AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply] using (DFunLike.congr_fun (scalarPointHom_dual_comp c h) P).symm

/-- For a lattice inclusion of index `n`, the dual sends `P'(z)` to `P(n z)`. -/
theorem pointMap_ofIsogeny_dual_scalarIsogeny_one_weierstrassPoint
    (hle : L.lattice ≤ L'.lattice) (z : ℂ) :
    (Hom.ofIsogeny (scalarIsogeny (L := L) (L' := L') 1
      (fun _ hz ↦ by simpa using hle hz)).dual).pointMap (L'.weierstrassPoint z) =
        L.weierstrassPoint (L.lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup * z) := by
  simp [dual_scalarIsogeny]

open KaehlerDifferential

/-- Multiplication by `c` pulls the invariant differential back to `c` times the invariant
differential, corresponding to `d(c z) = c dz` on the universal cover. -/
@[simp]
theorem pullbackDifferential_scalarIsogeny_invariantDifferential :
    (scalarIsogeny c h).pullbackDifferential (invariantDifferential L'.weierstrassCurve.toAffine) =
      (c : ℂ) • invariantDifferential L.weierstrassCurve.toAffine := by
  -- Read rational functions as meromorphic germs in the uniformizing coordinate at zero.
  let ι := (L.uniformizingGerm 0).comp L.functionFieldEquiv.toAlgHom
  let evalDeriv := (meromorphicGerms.derivation (𝕜 := ℂ) (a := 0)).liftKaehlerDifferential
  have eval {M : PeriodPair} (a : ℂˣ) (ha : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ M.lattice) :
      evalDeriv (mapSemilinear ι ((scalarIsogeny a ha).pullbackDifferential
        (invariantDifferential M.weierstrassCurve.toAffine))) = algebraMap ℂ _ (a : ℂ) := by
    -- In the germ field the numerator is d℘(a z) and the denominator is ℘'(a z).
    simp only [invariantDifferential_def, pullbackDifferential_smul, pullbackDifferential_D,
      mapSemilinear_smul, mapSemilinear_D, map_smul, evalDeriv,
      Derivation.liftKaehlerDifferential_comp_D, map_inv₀, smul_eq_mul]
    rw [inv_mul_eq_iff_eq_mul₀ (by simp [invariantDifferentialDenom_ne_zero])]
    have : CharZero (meromorphicGerms ℂ 0) :=
      charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    simp only [fieldPullback_scalarIsogeny, ι, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      invariantDifferentialDenom_def, weierstrassCurve_a₁, weierstrassCurve_a₃, map_zero,
      zero_mul, add_zero, map_mul, map_ofNat, functionFieldEquiv_scalarFunctionFieldHom_genericX,
      functionFieldEquiv_scalarFunctionFieldHom_genericY, map_div₀,
      IsEllipticFunction.uniformizingGerm_toMeromorphicFunction]
    rw [mul_div_cancel₀ _ two_ne_zero, mul_comm, ← Algebra.smul_def, meromorphicGerms.derivation_mk,
      ← meromorphicGerms.mk_smul, meromorphicGerms.mk_eq_mk_iff]
    exact .of_forall fun z ↦ by simp [deriv_comp_mul_left]
  -- The identity case normalizes the source differential. Compare coefficients in this basis.
  have h₁ := eval (M := L) 1 (fun z hz ↦ by simpa using hz)
  simp only [scalarIsogeny_one, pullbackDifferential_id, LinearMap.id_apply, Units.val_one,
    map_one] at h₁
  obtain ⟨b, hb, -⟩ := existsUnique_smul_invariantDifferential L.weierstrassCurve.toAffine
    ((scalarIsogeny c h).pullbackDifferential (invariantDifferential L'.weierstrassCurve.toAffine))
  have hc := eval c h
  rw [← hb, mapSemilinear_smul, map_smul, h₁, smul_eq_mul, mul_one, ← ι.commutes] at hc
  rw [← hb, ι.injective hc, algebraMap_smul]

/-! ### Every isogeny of complex tori is a scalar isogeny -/

section Classification

open WeierstrassCurve

/-- **A change of variables between lattice curves is a scalar isogeny**: if `C` takes `E_Λ` to
`E_{Λ'}`, then `Λ' = u Λ` for the scaling factor `u` of `C`, and the isogeny of `C` is the scalar
isogeny of `u`. -/
theorem variableChangeIsogeny_eq_scalarIsogeny {C : VariableChange ℂ}
    (hC : C • L.weierstrassCurve = L'.weierstrassCurve) :
    (variableChangeIsogeny C hC :
        Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine) =
      scalarIsogeny C.u fun z hz ↦ by
        rwa [lattice_eq_smul_of_variableChange_smul_eq hC, mul_mem_lattice_smul_iff] := by
  have hL := lattice_eq_smul_of_variableChange_smul_eq hC
  apply Hom.ofIsogeny_injective
  refine Hom.ext_pointMap fun P ↦ ?_
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [pointMap_ofIsogeny_scalarIsogeny, scalarPointHom_weierstrassPoint,
    VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, AddEquiv.cast_apply]
  -- `C` is the scaling `(x, y) ↦ (u² x, u³ y)`, which carries `P'(u z)` to `P(z)`.
  have key := smul_mk_weierstrassPoint hL z
  rw [← variableChange_eq_mk_of_smul_eq hC, TauCeti.PointedWeierstrassCurve.smul_mk,
    TauCeti.PointedWeierstrassCurve.mk.injEq] at key
  rw [Point.coe_addEquivVariableChange_symm]
  exact cast_eq_iff_heq.mpr key.2

/-- **The kernel lattice of an isogeny.** For an isogeny `ψ` out of `E_Λ`, the `z ∈ ℂ` with
`ψ(P(z)) = 0` form the lattice of a period pair `M`, so that the kernel of `ψ` is `M / Λ` under
uniformization. -/
theorem exists_mem_lattice_iff_toPointHom_eq_zero {W : Affine ℂ} [W.IsElliptic]
    (ψ : Isogeny L.weierstrassCurve.toAffine W) :
    ∃ M : PeriodPair, ∀ z, z ∈ M.lattice ↔ ψ.toPointHom (L.weierstrassPoint z) = 0 := by
  let Λ : Submodule ℤ ℂ := (ψ.toPointHom.comp L.weierstrassPointHom).ker.toIntSubmodule
  have hmem (z : ℂ) : z ∈ Λ ↔ ψ.toPointHom (L.weierstrassPoint z) = 0 := by
    rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule]
    simp
  -- `Λ` lies in the lattice `(deg ψ)⁻¹ Λ`, since the kernel of `ψ` is killed by `deg ψ`.
  have hn : (ψ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ψ.degree_ne_zero
  let c : ℂˣ := Units.mk0 (ψ.degree : ℂ)⁻¹ (inv_ne_zero hn)
  have hsub : (Λ : Set ℂ) ⊆ ((c • L).lattice : Set ℂ) := fun z hz ↦ by
    have hdeg := ψ.nsmul_eq_zero_of_mem_ker_pointMapHom (P := L.weierstrassPoint z) (by
      rw [AddMonoidHom.mem_ker, Hom.pointMapHom_apply, Hom.pointMap_ofIsogeny_eq_toPointHom]
      exact (hmem z).mp hz)
    rw [nsmul_weierstrassPoint, weierstrassPoint_eq_zero_iff] at hdeg
    simpa [c, ← mul_assoc, hn] using (L.mul_mem_lattice_smul_iff c).mpr hdeg
  have hle : L.lattice ≤ Λ := fun z hz ↦ (hmem z).mpr (by
    rw [L.weierstrassPoint_of_mem hz, map_zero])
  obtain ⟨M, hM⟩ := Submodule.exists_periodPair_lattice_eq_of_le_of_le hle hsub
  exact ⟨M, fun z ↦ by rw [hM, hmem]⟩

/-- **Every isogeny of complex tori is a scalar isogeny** (Silverman VI.4.1): for every isogeny
`ψ : E_Λ → E_{Λ'}` there is `c ∈ ℂˣ` with `c Λ ⊆ Λ'` such that `ψ` is the isogeny induced by
`z ↦ c z`. -/
theorem exists_scalarIsogeny_eq
    (ψ : Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine) :
    ∃ (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice), scalarIsogeny c h = ψ := by
  -- The kernel of `ψ` is `M / Λ` for a lattice `M ⊇ Λ`, the kernel of `E_Λ → E_M`.
  obtain ⟨M, hM⟩ := exists_mem_lattice_iff_toPointHom_eq_zero ψ
  have h₁ : ∀ z ∈ L.lattice, ((1 : ℂˣ) : ℂ) * z ∈ M.lattice := fun z hz ↦ by
    rw [Units.val_one, one_mul, hM, L.weierstrassPoint_of_mem hz, map_zero]
  have hker : (scalarIsogeny 1 h₁).ker = ψ.ker := by
    ext P
    obtain ⟨P, rfl⟩ := (Point.equivBaseChangeSelf L.weierstrassCurve.toAffine).surjective P
    obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
    rw [weierstrassPoint_mem_ker_scalarIsogeny_iff, ψ.mem_ker_iff_toPointHom_eq_zero,
      Units.val_one, one_mul, hM]
  -- Two isogenies with the same kernel differ by a change of variables, which is a rescaling.
  obtain ⟨C, ⟨hC, hψ⟩, -⟩ := existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
    (scalarIsogeny 1 h₁).card_ker_eq_degree ψ.card_ker_eq_degree hker
  rw [variableChangeIsogeny_eq_scalarIsogeny (L := M) hC, scalarIsogeny_comp] at hψ
  exact ⟨_, _, hψ⟩

/-- **The scalar of a scalar isogeny is determined by the isogeny**: it is the factor by which the
isogeny pulls back the invariant differential. -/
theorem scalarIsogeny_inj {c d : ℂˣ} (hc : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice)
    (hd : ∀ z ∈ L.lattice, (d : ℂ) * z ∈ L'.lattice) :
    scalarIsogeny c hc = scalarIsogeny d hd ↔ c = d := by
  refine ⟨fun hcd ↦ ?_, fun hcd ↦ by subst hcd; rfl⟩
  have hω := congrArg (fun φ : Isogeny _ _ ↦
    φ.pullbackDifferential (invariantDifferential L'.weierstrassCurve.toAffine)) hcd
  simp only [pullbackDifferential_scalarIsogeny_invariantDifferential] at hω
  obtain ⟨b, -, hb⟩ := existsUnique_smul_invariantDifferential L.weierstrassCurve.toAffine
    ((c : ℂ) • invariantDifferential L.weierstrassCurve.toAffine)
  have hc' := hb (algebraMap ℂ _ c) (algebraMap_smul _ _ _)
  have hd' := hb (algebraMap ℂ _ d) ((algebraMap_smul _ _ _).trans hω.symm)
  exact Units.ext ((algebraMap ℂ _).injective (hc'.trans hd'.symm))

variable (L) in
/-- Every finite subgroup of the complex points of a lattice curve is the kernel on points
of the isogeny induced by an inclusion of lattices. -/
theorem exists_ker_toPointHom_scalarIsogeny_one_eq
    (F : AddSubgroup L.weierstrassCurve.toAffine.Point) [Finite F] :
    ∃ (M : PeriodPair) (h : L.lattice ≤ M.lattice),
      (scalarIsogeny (L := L) (L' := M) 1 (fun _ hz ↦ by simpa using h hz)).toPointHom.ker = F := by
  -- Lift the finite subgroup of the torus to a full lattice in ℂ.
  let G := F.map L.weierstrassPointEquiv.symm.toAddMonoidHom
  have : Finite G := Finite.of_equiv F (L.weierstrassPointEquiv.symm.addSubgroupMap F).toEquiv
  -- The quotient takes an additive subgroup, but the lattice instance uses its ℤ-submodule.
  have : IsZLattice ℝ L.lattice.toAddSubgroup.toIntSubmodule :=
    inferInstanceAs (IsZLattice ℝ L.lattice)
  obtain ⟨M, hM⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice
    (G.comap (QuotientAddGroup.mk' L.lattice.toAddSubgroup)).toIntSubmodule
  refine ⟨M, ?_, ?_⟩
  · rw [hM, ← Submodule.toAddSubgroup_le, AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact QuotientAddGroup.le_comap_mk' _ G
  refine AddSubgroup.ext (L.weierstrassPoint_surjective.forall.mpr fun z ↦ ?_)
  rw [toPointHom_scalarIsogeny, weierstrassPoint_mem_ker_scalarPointHom_iff, Units.val_one, one_mul]
  simp only [hM, AddSubgroup.mem_toIntSubmodule, AddSubgroup.mem_comap,
    QuotientAddGroup.mk'_apply, G, AddSubgroup.mem_map_equiv, AddEquiv.symm_symm,
    weierstrassPointEquiv_mk]

variable (L) in
/-- Every algebraic isogeny between complex lattice curves is induced by a unique nonzero
complex scalar carrying the source lattice into the target lattice. -/
theorem existsUnique_scalarIsogeny
    (φ : Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine) :
    ∃! u : ℂˣ, ∃ hu : ∀ z ∈ L.lattice, (u : ℂ) * z ∈ L'.lattice, scalarIsogeny u hu = φ := by
  obtain ⟨c, h, rfl⟩ := exists_scalarIsogeny_eq φ
  exact ⟨c, ⟨h, rfl⟩, fun d ⟨hd, hdc⟩ ↦ (scalarIsogeny_inj hd h).mp hdc⟩

end Classification

/-! ### Morphisms of complex tori -/

section Hom

/-- The morphism `E_Λ → E_{Λ'}` induced by `z ↦ α z` for `α Λ ⊆ Λ'`: the scalar isogeny of `α`
when `α ≠ 0`, and the zero morphism when `α = 0`. -/
def scalarHom (α : ℂ) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    Hom L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine :=
  if hα : α = 0 then 0 else Hom.ofIsogeny (scalarIsogeny (Units.mk0 α hα) h)

/-- The morphism of a nonzero scalar is its scalar isogeny. -/
theorem scalarHom_of_ne_zero {α : ℂ} (hα : α ≠ 0) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    scalarHom α h = Hom.ofIsogeny (scalarIsogeny (Units.mk0 α hα) h) := by
  simp [scalarHom, hα]

/-- The morphism of the scalar `0` is the zero morphism. -/
@[simp]
theorem scalarHom_zero : scalarHom (L := L) (L' := L') 0 (fun z _ ↦ by simp) = 0 := by
  simp [scalarHom]

/-- The morphism of `α` acts on points by the scalar map `P(z) ↦ P'(α z)`. -/
@[simp]
theorem pointMap_scalarHom (α : ℂ) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (P : L.weierstrassCurve.toAffine.Point) :
    (scalarHom α h).pointMap P = scalarPointHom α h P := by
  obtain rfl | hα := eq_or_ne α 0
  · rw [scalarHom_zero, Hom.zero_pointMap, scalarPointHom_zero, AddMonoidHom.zero_apply]
  · rw [scalarHom_of_ne_zero hα]
    exact pointMap_ofIsogeny_scalarIsogeny (Units.mk0 α hα) h P

/-- The degree of the morphism of a nonzero scalar `α` is the index of `α Λ` in `Λ'`. -/
@[simp]
theorem degree_scalarHom {α : ℂ} (hα : α ≠ 0) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice) :
    (scalarHom α h).degree =
      (Units.mk0 α hα • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup := by
  rw [scalarHom_of_ne_zero hα, Hom.degree_ofIsogeny]
  -- As in `PeriodPair.scalarHom`, `h` is the containment proof for `Units.mk0 α hα`, whose value
  -- is `α` by definition (`Units.val_mk0`).
  exact degree_scalarIsogeny _ _

/-- The morphism of a unit `c` is the scalar isogeny of `c`. -/
theorem scalarHom_coe_units (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    scalarHom (c : ℂ) h = Hom.ofIsogeny (scalarIsogeny c h) :=
  Hom.ext_pointMap fun P ↦ by rw [pointMap_scalarHom, pointMap_ofIsogeny_scalarIsogeny]

/-- The morphism of `α` sends `P(z)` to `P'(α z)`. -/
theorem pointMap_scalarHom_weierstrassPoint (α : ℂ) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (z : ℂ) : (scalarHom α h).pointMap (L.weierstrassPoint z) = L'.weierstrassPoint (α * z) := by
  rw [pointMap_scalarHom, scalarPointHom_weierstrassPoint]

/-- Distinct scalars give distinct morphisms. -/
theorem scalarHom_inj {α β : ℂ} (hα : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (hβ : ∀ z ∈ L.lattice, β * z ∈ L'.lattice) : scalarHom α hα = scalarHom β hβ ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  obtain rfl | hα₀ := eq_or_ne α 0 <;> obtain rfl | hβ₀ := eq_or_ne β 0
  · rfl
  · rw [scalarHom_zero, scalarHom_of_ne_zero hβ₀] at h
    exact absurd h.symm (Hom.ofIsogeny_ne_zero _)
  · rw [scalarHom_zero, scalarHom_of_ne_zero hα₀] at h
    exact absurd h (Hom.ofIsogeny_ne_zero _)
  · rw [scalarHom_of_ne_zero hα₀, scalarHom_of_ne_zero hβ₀] at h
    exact congrArg Units.val ((scalarIsogeny_inj _ _).mp (Hom.ofIsogeny_injective h))

/-- **Every morphism of complex tori is a scalar map**: every morphism `E_Λ → E_{Λ'}` is induced by
`z ↦ α z` for some `α` with `α Λ ⊆ Λ'`, unique by `PeriodPair.scalarHom_inj`. -/
theorem exists_scalarHom_eq (f : Hom L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine) :
    ∃ (α : ℂ) (h : ∀ z ∈ L.lattice, α * z ∈ L'.lattice), scalarHom α h = f := by
  obtain rfl | ⟨ψ, rfl⟩ := Hom.eq_zero_or_exists_ofIsogeny f
  · exact ⟨0, _, scalarHom_zero⟩
  · obtain ⟨c, h, rfl⟩ := exists_scalarIsogeny_eq ψ
    exact ⟨c, h, scalarHom_coe_units c h⟩

/-- The morphism of a sum of scalars is the sum of their morphisms. -/
@[simp]
theorem scalarHom_add {α β : ℂ} (hα : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (hβ : ∀ z ∈ L.lattice, β * z ∈ L'.lattice) :
    scalarHom (α + β) (fun z hz ↦ by rw [add_mul]; exact add_mem (hα z hz) (hβ z hz)) =
      scalarHom α hα + scalarHom β hβ :=
  Hom.ext_pointMap fun P ↦ by
    rw [Hom.add_pointMap, pointMap_scalarHom, pointMap_scalarHom, pointMap_scalarHom,
      scalarPointHom_add hα hβ, AddMonoidHom.add_apply]

/-- The morphism of a product of scalars is the composite of their morphisms. -/
@[simp]
theorem scalarHom_comp {L'' : PeriodPair} {α β : ℂ} (hα : ∀ z ∈ L.lattice, α * z ∈ L'.lattice)
    (hβ : ∀ z ∈ L'.lattice, β * z ∈ L''.lattice) :
    (scalarHom β hβ).comp (scalarHom α hα) =
      scalarHom (β * α) (fun z hz ↦ by rw [mul_assoc]; exact hβ _ (hα z hz)) :=
  Hom.ext_pointMap fun P ↦ by
    rw [Hom.comp_pointMap, pointMap_scalarHom, pointMap_scalarHom, pointMap_scalarHom,
      scalarPointHom_scalarPointHom]

/-- The morphism of the scalar `1` is the identity. -/
@[simp]
theorem scalarHom_one :
    scalarHom (L := L) (L' := L) 1 (fun z hz ↦ by rwa [one_mul]) = Hom.id _ :=
  Hom.ext_pointMap fun P ↦ by
    rw [pointMap_scalarHom, scalarPointHom_one, Hom.id_pointMap, AddMonoidHom.id_apply]

variable (L) in
/-- **The endomorphism ring of `E_Λ` is the multiplier ring of `Λ`**: the multiplier
`α ∈ L.lattice.leftOrder = {α ∈ ℂ | α Λ ⊆ Λ}` corresponds to the endomorphism induced by
`z ↦ α z`. -/
def leftOrderEquivHom :
    L.lattice.leftOrder ≃+* Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine :=
  RingEquiv.ofBijective
    ({ toFun α := scalarHom α (Submodule.mem_leftOrder_iff.mp α.property)
       map_one' := scalarHom_one
       map_mul' α β := (scalarHom_comp _ _).symm
       map_zero' := scalarHom_zero
       map_add' α β := scalarHom_add _ _ } :
      L.lattice.leftOrder →+* Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine)
    ⟨fun α β h ↦ Subtype.ext ((scalarHom_inj _ _).mp h), fun f ↦ by
      obtain ⟨α, h, rfl⟩ := exists_scalarHom_eq f
      exact ⟨⟨α, Submodule.mem_leftOrder_iff.mpr h⟩, rfl⟩⟩

/-- The endomorphism of a multiplier `α` is the morphism induced by `z ↦ α z`. -/
theorem leftOrderEquivHom_apply (α : L.lattice.leftOrder) :
    L.leftOrderEquivHom α = scalarHom α (Submodule.mem_leftOrder_iff.mp α.property) :=
  (rfl)

/-- The endomorphism of a multiplier `α` sends `P(z)` to `P(α z)`. -/
@[simp]
theorem pointMap_leftOrderEquivHom_weierstrassPoint (α : L.lattice.leftOrder) (z : ℂ) :
    (L.leftOrderEquivHom α).pointMap (L.weierstrassPoint z) = L.weierstrassPoint (α * z) :=
  pointMap_scalarHom_weierstrassPoint _ _ z

/-- On points, the endomorphism of a multiplier `α` is the analytic endomorphism
`PeriodPair.endRingHom` of `α`. -/
@[simp]
theorem pointMapHom_leftOrderEquivHom (α : L.lattice.leftOrder) :
    (L.leftOrderEquivHom α).pointMapHom = L.endRingHom α :=
  L.pointHom_ext fun z ↦ by
    rw [Hom.pointMapHom_apply, pointMap_leftOrderEquivHom_weierstrassPoint]
    exact (L.endRingHom_weierstrassPoint α z).symm

/-- The endomorphism associated to a lattice multiplier acts on the invariant differential
by that complex multiplier. -/
@[simp]
theorem pullbackDifferential_leftOrderEquivHom_invariantDifferential (L : PeriodPair)
    (α : L.lattice.leftOrder) :
    (L.leftOrderEquivHom α).pullbackDifferential
        (invariantDifferential L.weierstrassCurve.toAffine) =
      (α : ℂ) • invariantDifferential L.weierstrassCurve.toAffine := by
  obtain rfl | hα := eq_or_ne α 0
  · simp
  · have hα' : (α : ℂ) ≠ 0 := fun h ↦ hα (Subtype.ext h)
    rw [leftOrderEquivHom_apply, scalarHom_of_ne_zero hα', Hom.pullbackDifferential_ofIsogeny]
    exact pullbackDifferential_scalarIsogeny_invariantDifferential _ _

/-- **The degree of an endomorphism is the norm**: the endomorphism of a multiplier `α` has degree
`|α|²`. -/
theorem degree_leftOrderEquivHom (α : L.lattice.leftOrder) :
    ((L.leftOrderEquivHom α).degree : ℝ) = Complex.normSq α := by
  obtain rfl | hα := eq_or_ne α 0
  · simp
  have hα' : (α : ℂ) ≠ 0 := fun h ↦ hα (Subtype.ext h)
  rw [← natCard_ker_endRingHom, ← pointMapHom_leftOrderEquivHom, leftOrderEquivHom_apply,
    scalarHom_of_ne_zero hα', Hom.degree_ofIsogeny, Isogeny.card_ker_pointMapHom_ofIsogeny]

end Hom

end PeriodPair
