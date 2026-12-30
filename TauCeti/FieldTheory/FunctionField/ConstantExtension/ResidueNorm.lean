/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.RingTheory.Norm.Units
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Norms from residue fields in a constant field extension

Let `F / k` be an algebraic function field with exact constant field `k`, let `k' / k` be a
separable algebraic extension, finite or not, and let `F' = F · k'`. The residue ring of `F'` along
a place `P` of `F / k` is `k' ⊗ F_P`, and it is the product of the residue fields of the places `P'`
of `F' / k'` over `P`:

`k' ⊗[k] F_P ≃ ∏_{P' ∣ P} F'_{P'}`.

The map is surjective because functions of `F'` that are regular along `P` have independent residues
at the places over `P` and are combinations of functions in `𝒪_P` with coefficients in `k'`. Both
sides have dimension `deg P` over `k'`. Taking norms to `k'` gives the main result: for `a ∈ F_P`,

`N_{F_P / k} (a) = ∏_{P' ∣ P} N_{F'_{P'} / k'} (a)`.

So the product of the norms of a family of elements of residue fields, one at each place of `F`,
does not change when the constants are extended. This compares Weil reciprocity over `k` and over
`k'`.

Exactness of `k` and separability of `k' / k` cannot be dropped. If `F = F₀ · k'` already contains
`k'`, then `F' = F` has the same places as `F`, and the two norms of `a` differ by `N_{k' / k}`. If
`k' = k(α)` with `α ^ p = c ∈ k` in characteristic `p`, the place `t ^ p = c` of `k(t)` has one
place over it, which is rational, and the residue `α` of `t` has norms `c` and `α` up to sign.

## Main definitions

* `TauCeti.Place.tensorResidueFieldEquiv`: the decomposition `k' ⊗[k] F_P ≃ ∏_{P' ∣ P} F'_{P'}`,
  with `TauCeti.Place.tensorResidueFieldEquiv_tmul` its value on `c ⊗ a`.

## Main results

* `TauCeti.Place.finprod_normUnits_map_algebraMap_restrict`: the norm formula at a place of `F`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.Place

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']

section Fibre

variable [Algebra.IsIntegral F F'] {P : Place k F}

/-- The residue field extension `F_P → F'_{P'}` for a place `P'` in the fibre over a fixed place
`P`. -/
private noncomputable def fibreResidueMap (P' : {P' : Place k' F' // P'.restrict k F = P}) :
    P.ResidueField →+* P'.val.ResidueField :=
  P'.property.rec (motive := fun Q _ ↦ Q.ResidueField →+* P'.val.ResidueField)
    (algebraMap (P'.val.restrict k F).ResidueField P'.val.ResidueField)

private theorem fibreResidueMap_mk_rfl (P' : Place k' F') :
    fibreResidueMap (P := P'.restrict k F) ⟨P', rfl⟩ =
      algebraMap (P'.restrict k F).ResidueField P'.ResidueField :=
  rfl

private theorem fibreResidueMap_residue (P' : {P' : Place k' F' // P'.restrict k F = P})
    (f : P.integers) (hf : algebraMap F F' f ∈ P'.val.integers) :
    fibreResidueMap P' (IsLocalRing.residue _ f) = IsLocalRing.residue P'.val.integers ⟨_, hf⟩ := by
  obtain ⟨P', rfl⟩ := P'
  rw [fibreResidueMap_mk_rfl, algebraMap_residueField_residue k F P' f hf]

private theorem fibreResidueMap_algebraMap (P' : {P' : Place k' F' // P'.restrict k F = P})
    (c : k) : fibreResidueMap P' (algebraMap k P.ResidueField c) =
      algebraMap k' P'.val.ResidueField (algebraMap k k' c) := by
  obtain ⟨P', rfl⟩ := P'
  exact algebraMap_residueField_algebraMap (F := F) P' c

variable (k' F' P) in
/-- The map from the residue ring `k' ⊗ F_P` of `F · k'` along `P` to the product of the residue
fields of the places over `P`. -/
private noncomputable def fibreMap :
    k' ⊗[k] P.ResidueField →ₐ[k']
      ∀ P' : {P' : Place k' F' // P'.restrict k F = P}, P'.val.ResidueField :=
  letI (P' : {P' : Place k' F' // P'.restrict k F = P}) : Algebra k P'.val.ResidueField :=
    ((algebraMap k' P'.val.ResidueField).comp (algebraMap k k')).toAlgebra
  haveI (P' : {P' : Place k' F' // P'.restrict k F = P}) :
      IsScalarTower k k' P'.val.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  AlgHom.pi fun P' ↦ Algebra.TensorProduct.lift (Algebra.ofId k' _)
    { fibreResidueMap P' with commutes' := fibreResidueMap_algebraMap P' }
    fun _ _ ↦ Commute.all _ _

private theorem fibreMap_tmul (c : k') (a : P.ResidueField)
    (P' : {P' : Place k' F' // P'.restrict k F = P}) :
    fibreMap k' F' P (c ⊗ₜ a) P' = algebraMap k' P'.val.ResidueField c * fibreResidueMap P' a := by
  simp [fibreMap, Algebra.ofId_apply]

end Fibre

section Equiv

variable [Algebra.IsSeparable k k'] [Algebra.IsIntegral F F']

/-- Every function in `𝒪_P · k'` has the residues at the places over `P` of an element of
`k' ⊗ F_P`. -/
private theorem exists_fibreMap_eq_residue (hF' : IsFunctionField k' F') (P : Place k F) {g : F'}
    (hg : g ∈ constantSpanIntegers k' F' P) :
    ∃ z, ∀ (P' : {P' : Place k' F' // P'.restrict k F = P}) (h : g ∈ P'.val.integers),
      fibreMap k' F' P z P' = IsLocalRing.residue P'.val.integers ⟨g, h⟩ := by
  have hmem {x : F'} (hx : x ∈ constantSpanIntegers k' F' P)
      (P' : {P' : Place k' F' // P'.restrict k F = P}) : x ∈ P'.val.integers :=
    (mem_integralClosureSubmodule_iff_forall_restrict_eq k' F' P hF').1
      (constantSpanIntegers_le_integralClosureSubmodule k' F' P hx) P'.val P'.property
  rw [constantSpanIntegers_def] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨1 ⊗ₜ IsLocalRing.residue _ ⟨f, hf⟩, fun P' h ↦ ?_⟩
    rw [fibreMap_tmul, map_one, one_mul, fibreResidueMap_residue P' ⟨f, hf⟩ h]
  | zero => exact ⟨0, fun P' h ↦ by rw [map_zero, Pi.zero_apply]; exact (map_zero _).symm⟩
  | add x y hx hy hzx hzy =>
    obtain ⟨z, hz⟩ := hzx
    obtain ⟨w, hw⟩ := hzy
    rw [← constantSpanIntegers_def] at hx hy
    refine ⟨z + w, fun P' h ↦ ?_⟩
    rw [map_add, Pi.add_apply, hz P' (hmem hx P'), hw P' (hmem hy P'), ← map_add,
      AddMemClass.mk_add_mk]
  | smul c x hx hzx =>
    obtain ⟨z, hz⟩ := hzx
    rw [← constantSpanIntegers_def] at hx
    refine ⟨c • z, fun P' h ↦ ?_⟩
    rw [map_smul, Pi.smul_apply, hz P' (hmem hx P'), Algebra.smul_def, algebraMap_residueField,
      ← map_mul]
    exact congrArg _ (Subtype.ext (Algebra.smul_def c x).symm)

variable (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
  (h : constantCompositum F k' F' = ⊤) (P : Place k F)

include hF hex h

/-- Residues at the places over `P` can be prescribed by a `k'`-combination of functions in `𝒪_P`,
and both sides of `fibreMap` have dimension `deg P` over `k'`. -/
private theorem fibreMap_bijective : Function.Bijective (fibreMap k' F' P) := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  have hsurj : Function.Surjective (fibreMap k' F' P) := fun y ↦ by
    obtain ⟨g, hg, hgy⟩ := exists_forall_residue_eq
      (P := fun P' : {P' : Place k' F' // P'.restrict k F = P} ↦ P'.val) Subtype.val_injective y
    obtain ⟨z, hz⟩ := exists_fibreMap_eq_residue hF' P <|
      integralClosureSubmodule_le_constantSpanIntegers k' F' P h <|
        (mem_integralClosureSubmodule_iff_forall_restrict_eq k' F' P hF').2
          fun P' hP' ↦ hg ⟨P', hP'⟩
    exact ⟨z, funext fun P' ↦ (hz P' (hg P')).trans (hgy P')⟩
  let := Fintype.ofFinite {P' : Place k' F' // P'.restrict k F = P}
  have := P.finiteDimensional_residueField hF
  have (P' : {P' : Place k' F' // P'.restrict k F = P}) :
      FiniteDimensional k' P'.val.ResidueField := P'.val.finiteDimensional_residueField hF'
  have hdim : finrank k' (k' ⊗[k] P.ResidueField) =
      finrank k' (∀ P' : {P' : Place k' F' // P'.restrict k F = P}, P'.val.ResidueField) := by
    rw [finrank_baseChange, finrank_pi_fintype, ← degree_eq_finrank,
      ← finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex h P,
      ← finsum_eq_sum_of_fintype]
    simp only [← degree_eq_finrank]
    exact (finsum_mem_eq_of_bijOn _ (Set.bijOn_id _) fun _ _ ↦ rfl).trans
      (finsum_set_coe_eq_finsum_mem _).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fibreMap k' F' P).toLinearMap) hdim).2 hsurj, hsurj⟩

/-- **The residue ring of a constant field extension**: let `k` be the exact constant field of the
function field `F / k`, let `k' / k` be separable and algebraic, finite or not, and let
`F' = F · k'`. For a place `P` of `F / k`, the residue ring `k' ⊗ F_P` of `F'` along `P` is the
product of the residue fields of the places of `F' / k'` over `P`. The component at `P'` of
`c ⊗ a` is `c · a` (`TauCeti.Place.tensorResidueFieldEquiv_tmul`). -/
noncomputable def tensorResidueFieldEquiv :
    k' ⊗[k] P.ResidueField ≃ₐ[k']
      ∀ P' : {P' : Place k' F' // P'.restrict k F = P}, P'.val.ResidueField :=
  AlgEquiv.ofBijective (fibreMap k' F' P) (fibreMap_bijective hF hex h P)

/-- The component of `c ⊗ a` at `P'` is the product of `c` and `a` in the residue field of `P'`. -/
@[simp]
theorem tensorResidueFieldEquiv_tmul (P' : Place k' F') (c : k')
    (a : (P'.restrict k F).ResidueField) :
    tensorResidueFieldEquiv hF hex h (P'.restrict k F) (c ⊗ₜ a) ⟨P', rfl⟩ =
      algebraMap k' P'.ResidueField c *
        algebraMap (P'.restrict k F).ResidueField P'.ResidueField a := by
  rw [tensorResidueFieldEquiv, AlgEquiv.ofBijective_apply, fibreMap_tmul, fibreResidueMap_mk_rfl]

end Equiv

section Norm

variable [Algebra.IsSeparable k k'] [Algebra.IsIntegral F F']

/-- **The norm of a residue in a constant field extension**: let `k` be the exact constant field of
the function field `F / k`, let `k' / k` be separable and algebraic, finite or not, and let
`F' = F · k'`. For every place `P` of `F / k` and `a ∈ F_Pˣ`,

`∏_{P' ∣ P} N_{F'_{P'} / k'} (a) = N_{F_P / k} (a)`,

the product over the places `P'` of `F' / k'` over `P`. The element `a` is given as the value at `P`
of a family indexed by all places of `F / k`. -/
theorem finprod_normUnits_map_algebraMap_restrict (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤)
    (a : ∀ P : Place k F, P.ResidueFieldˣ) (P : Place k F) :
    ∏ᶠ P' ∈ {P' : Place k' F' | P'.restrict k F = P}, Algebra.normUnits k'
        (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
          (P'.restrict k F).ResidueField →* P'.ResidueField) (a (P'.restrict k F))) =
      Units.map (algebraMap k k' : k →* k') (Algebra.normUnits k (a P)) := by
  have : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  let := Fintype.ofFinite {P' : Place k' F' // P'.restrict k F = P}
  have := P.finiteDimensional_residueField hF
  have (P' : {P' : Place k' F' // P'.restrict k F = P}) :
      FiniteDimensional k' P'.val.ResidueField :=
    P'.val.finiteDimensional_residueField (hF.of_constantCompositum_eq_top h)
  have hnorm := Algebra.norm_eq_of_algEquiv (tensorResidueFieldEquiv hF hex h P)
    ((1 : k') ⊗ₜ[k] (a P : P.ResidueField))
  rw [Algebra.norm_baseChange_tmul, Algebra.norm_pi] at hnorm
  rw [← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype]
  ext
  rw [Units.coe_prod, Units.coe_map, MonoidHom.coe_ofClass, Algebra.coe_normUnits, ← hnorm]
  refine Finset.prod_congr rfl fun P' _ ↦ ?_
  obtain ⟨P', rfl⟩ := P'
  rw [Algebra.coe_normUnits, tensorResidueFieldEquiv_tmul, map_one, one_mul, Units.coe_map,
    MonoidHom.coe_ofClass]

end Norm

end TauCeti.Place
