/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.ScalarMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.Algebra.Module.ZLattice.FiniteQuotient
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

Conversely, every algebraic isogeny between these lattice curves comes from a unique such
scalar (`PeriodPair.existsUnique_scalarIsogeny`). Each finite subgroup of the complex points
is the kernel on points of a lattice inclusion
(`PeriodPair.exists_scalarIsogeny_one_ker_toPointHom_eq`). An isogeny with the same kernel
differs from this inclusion by a change of variables, which acts on the torus by its scale
(`PeriodPair.variableChangeIsogeny_eq_scalarIsogeny`). The pullback of the invariant
differential determines the scalar even when distinct isogenies have the same kernel.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.10–11
  (the kernel and factorization of separable isogenies).
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.12
  (comparison of quotients with the same kernel).
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VI.4.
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

/-! ### Classification of isogenies between lattice curves -/

variable (L)

/-- Every finite subgroup of the complex points of a lattice curve is the kernel on points
of the isogeny induced by an inclusion of lattices. -/
theorem exists_scalarIsogeny_one_ker_toPointHom_eq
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

-- Isogenies use affine curves, while the lattice lemmas use Weierstrass curves.
-- `Affine` abbreviates `WeierstrassCurve` and `toAffine W` abbreviates `W`, so the same
-- change-of-variables equality serves in both settings.

/-- A change of variables between lattice curves induces the scalar isogeny of its
scaling factor. -/
theorem variableChangeIsogeny_eq_scalarIsogeny {C : WeierstrassCurve.VariableChange ℂ}
    (hC : C • L.weierstrassCurve = L'.weierstrassCurve) :
    variableChangeIsogeny C hC = scalarIsogeny (L := L) (L' := L') C.u (fun z hz ↦ by
      rw [lattice_eq_smul_of_variableChange_smul_eq hC, mul_mem_lattice_smul_iff]
      exact hz) := by
  generalize_proofs h
  -- The scalar map has degree one. Its differential identifies the change of variables.
  obtain ⟨D, hD, he⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one (scalarIsogeny C.u h)
    (by rw [degree_scalarIsogeny, lattice_eq_smul_of_variableChange_smul_eq hC,
      AddSubgroup.relIndex_self])
  have hu : D.u = C.u := by
    have hmul :=
      (scalarIsogeny C.u h).existsUnique_pullbackDifferential_invariantDifferential_eq_smul
    refine Units.ext (hmul.unique ?_
      (pullbackDifferential_scalarIsogeny_invariantDifferential C.u h))
    rw [← he, pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  have hDC : D = C := by
    rw [variableChange_eq_mk_of_smul_eq hD, hu]
    exact (variableChange_eq_mk_of_smul_eq hC).symm
  subst D
  exact he

/-- Every algebraic isogeny between complex lattice curves is induced by a unique nonzero
complex scalar carrying the source lattice into the target lattice. -/
theorem existsUnique_scalarIsogeny
    (φ : Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine) :
    ∃! u : ℂˣ, ∃ hu : ∀ z ∈ L.lattice, (u : ℂ) * z ∈ L'.lattice, scalarIsogeny u hu = φ := by
  obtain ⟨M, _, hker⟩ := L.exists_scalarIsogeny_one_ker_toPointHom_eq φ.toPointHom.ker
  generalize_proofs h at hker
  have he : (scalarIsogeny 1 h).ker = φ.ker := by
    rw [ker_eq_map_ker_toPointHom, hker, φ.ker_eq_map_ker_toPointHom]
  obtain ⟨C, ⟨hC, hφ⟩, -⟩ := existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
    (scalarIsogeny 1 h).card_ker_eq_degree φ.card_ker_eq_degree he
  rw [M.variableChangeIsogeny_eq_scalarIsogeny hC, scalarIsogeny_comp] at hφ
  refine ⟨_, ⟨_, hφ⟩, ?_⟩
  rintro u ⟨hu, heq⟩
  refine Units.ext (φ.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.unique ?_ ?_)
  · rw [← heq, pullbackDifferential_scalarIsogeny_invariantDifferential]
  · rw [← hφ, pullbackDifferential_scalarIsogeny_invariantDifferential]

end PeriodPair
