/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.RingTheory.Norm.Units
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Norms from residue fields in a constant field extension

Let `F / k` be an algebraic function field, let `k' / k` be a separable algebraic extension, finite
or not, and let `F' = F · k'`. Assume that `k'` and `F` are linearly disjoint over `k` in `F'`. This
holds if `k` is the exact constant field of `F`
(`TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn`). The residue ring of `F'` along a
place `P` of `F / k` is `k' ⊗ F_P`, and it is the product of the residue fields of the places `P'`
of `F' / k'` over `P`:

`k' ⊗[k] F_P ≃ ∏_{P' ∣ P} F'_{P'}`.

The map is surjective because functions of `F'` that are regular along `P` have independent residues
at the places over `P` and are combinations of functions in `𝒪_P` with coefficients in `k'`. Both
sides have dimension `deg P` over `k'`. Taking norms to `k'` gives the main result: for `a ∈ F_P`,

`N_{F_P / k} (a) = ∏_{P' ∣ P} N_{F'_{P'} / k'} (a)`.

So the product of the norms of a family of elements of residue fields, one at each place of `F`,
does not change when the constants are extended. This compares Weil reciprocity over `k` and over
`k'`.

Linear disjointness and separability of `k' / k` cannot be dropped. If `F = F₀ · k'` already
contains `k'`, then `F' = F` has the same places as `F`, and the two norms of `a` differ by
`N_{k' / k}`. If `k' = k(α)` with `α ^ p = c ∈ k` in characteristic `p`, the place `t ^ p = c` of
`k(t)` has one place over it, which is rational, and the residue `α` of `t` has norms `c` and `α` up
to sign.

## Main definitions

* `TauCeti.Place.tensorResidueFieldEquiv`: the decomposition `k' ⊗[k] F_P ≃ ∏_{P' ∣ P} F'_{P'}`,
  with `TauCeti.Place.tensorResidueFieldEquiv_tmul` its value on `c ⊗ a`.

## Main results

* `TauCeti.Place.finprod_normUnits_map_fibreResidueMap`: the norm formula at a place of `F`.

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

variable (k' F' P) in
/-- The map from the residue ring `k' ⊗ F_P` of `F · k'` along `P` to the product of the residue
fields of the places over `P`. -/
private noncomputable def fibreMap :
    k' ⊗[k] P.ResidueField →ₐ[k']
      ∀ P' : {P' : Place k' F' // P'.restrict k F = P}, P'.val.ResidueField :=
  letI (P' : {P' : Place k' F' // P'.restrict k F = P}) : Algebra k P'.val.ResidueField :=
    ((algebraMap k' P'.val.ResidueField).comp (algebraMap k k')).toAlgebra
  -- by definition, `k` acts on the residue field of `P'` through `k'`
  haveI (P' : {P' : Place k' F' // P'.restrict k F = P}) :
      IsScalarTower k k' P'.val.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  AlgHom.pi fun P' ↦ AlgHom.liftEquiv k k' P.ResidueField P'.val.ResidueField
    { fibreResidueMap P' with commutes' := fibreResidueMap_algebraMap P' }

private theorem fibreMap_tmul (c : k') (a : P.ResidueField)
    (P' : {P' : Place k' F' // P'.restrict k F = P}) :
    fibreMap k' F' P (c ⊗ₜ a) P' = algebraMap k' P'.val.ResidueField c * fibreResidueMap P' a := by
  simp [fibreMap, AlgHom.liftEquiv_tmul, Algebra.smul_def]

/-- Every function in `𝒪_P · k'` is regular at the places over `P` and has the residues there of an
element of `k' ⊗ F_P`. -/
private theorem exists_fibreMap_eq_residue (P : Place k F) {g : F'}
    (hg : g ∈ constantSpanIntegers k' F' P) :
    ∃ z, ∀ P' : {P' : Place k' F' // P'.restrict k F = P}, ∃ h : g ∈ P'.val.integers,
      fibreMap k' F' P z P' = IsLocalRing.residue P'.val.integers ⟨g, h⟩ := by
  rw [constantSpanIntegers_def] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨1 ⊗ₜ IsLocalRing.residue _ ⟨f, hf⟩, fun P' ↦ ?_⟩
    have h : algebraMap F F' f ∈ P'.val.integers :=
      (mem_integers_restrict_iff k F P'.val f).1 (P'.property.symm ▸ hf)
    exact ⟨h, by rw [fibreMap_tmul, map_one, one_mul, fibreResidueMap_residue]⟩
  | zero =>
    exact ⟨0, fun P' ↦ ⟨zero_mem _, by rw [map_zero, Pi.zero_apply]; exact (map_zero _).symm⟩⟩
  | add x y _ _ hzx hzy =>
    obtain ⟨z, hz⟩ := hzx
    obtain ⟨w, hw⟩ := hzy
    refine ⟨z + w, fun P' ↦ ?_⟩
    obtain ⟨hx, hzx⟩ := hz P'
    obtain ⟨hy, hwy⟩ := hw P'
    exact ⟨add_mem hx hy, by rw [map_add, Pi.add_apply, hzx, hwy, ← map_add, AddMemClass.mk_add_mk]⟩
  | smul c x _ hzx =>
    obtain ⟨z, hz⟩ := hzx
    refine ⟨c • z, fun P' ↦ ?_⟩
    obtain ⟨hx, hzx⟩ := hz P'
    have hcx : c • x = (algebraMap k' P'.val.integers c * ⟨x, hx⟩ : P'.val.integers) := by
      simp only [Algebra.smul_def, MulMemClass.coe_mul, coe_algebraMap_constants]
    refine ⟨hcx ▸ SetLike.coe_mem _, ?_⟩
    rw [map_smul, Pi.smul_apply, hzx, Algebra.smul_def, algebraMap_residueField, ← map_mul]
    exact congrArg _ (Subtype.ext hcx.symm)

end Fibre

section Equiv

variable [Algebra.IsSeparable k k'] [Algebra.IsIntegral F F']

variable (hF : IsFunctionField k F)
  (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
  (h : constantCompositum F k' F' = ⊤) (P : Place k F)

include hF H h

/-- Residues at the places over `P` can be prescribed by a `k'`-combination of functions in `𝒪_P`,
and both sides of `fibreMap` have dimension `deg P` over `k'`. -/
private theorem fibreMap_bijective : Function.Bijective (fibreMap k' F' P) := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  have hsurj : Function.Surjective (fibreMap k' F' P) := fun y ↦ by
    obtain ⟨g, hg, hgy⟩ := exists_forall_residue_eq
      (P := fun P' : {P' : Place k' F' // P'.restrict k F = P} ↦ P'.val) Subtype.val_injective y
    obtain ⟨z, hz⟩ := exists_fibreMap_eq_residue P <|
      integralClosureSubmodule_le_constantSpanIntegers k' F' P h <|
        (mem_integralClosureSubmodule_iff_forall_restrict_eq k' F' P hF').2
          fun P' hP' ↦ hg ⟨P', hP'⟩
    exact ⟨z, funext fun P' ↦ (hz P').choose_spec.trans (hgy P')⟩
  let := Fintype.ofFinite {P' : Place k' F' // P'.restrict k F = P}
  have := P.finiteDimensional_residueField hF
  have (P' : {P' : Place k' F' // P'.restrict k F = P}) :
      FiniteDimensional k' P'.val.ResidueField := P'.val.finiteDimensional_residueField hF'
  have hdim : finrank k' (k' ⊗[k] P.ResidueField) =
      finrank k' (∀ P' : {P' : Place k' F' // P'.restrict k F = P}, P'.val.ResidueField) := by
    rw [finrank_baseChange, finrank_pi_fintype, ← degree_eq_finrank,
      ← finsum_degree_restrict_eq_degree_of_linearDisjoint hF H h P,
      ← finsum_eq_sum_of_fintype]
    simp only [← degree_eq_finrank]
    exact (finsum_mem_eq_of_bijOn _ (Set.bijOn_id _) fun _ _ ↦ rfl).trans
      (finsum_set_coe_eq_finsum_mem _).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fibreMap k' F' P).toLinearMap) hdim).2 hsurj, hsurj⟩

/-- **The residue ring of a constant field extension**: let `F / k` be a function field, let
`k' / k` be separable and algebraic, finite or not, and let `F' = F · k'`, with `k'` and `F`
linearly disjoint over `k`. For a place `P` of `F / k`, the residue ring `k' ⊗ F_P` of `F'` along
`P` is the product of the residue fields of the places of `F' / k'` over `P`. The component at `P'`
of `c ⊗ a` is `c · a` (`TauCeti.Place.tensorResidueFieldEquiv_tmul`). -/
noncomputable def tensorResidueFieldEquiv :
    k' ⊗[k] P.ResidueField ≃ₐ[k']
      ∀ P' : {P' : Place k' F' // P'.restrict k F = P}, P'.val.ResidueField :=
  AlgEquiv.ofBijective (fibreMap k' F' P) (fibreMap_bijective hF H h P)

/-- The component of `c ⊗ a` at a place `P'` over `P` is the product of `c` and `a` in the residue
field of `P'`. -/
@[simp]
theorem tensorResidueFieldEquiv_tmul (c : k') (a : P.ResidueField)
    (P' : {P' : Place k' F' // P'.restrict k F = P}) :
    tensorResidueFieldEquiv hF H h P (c ⊗ₜ a) P' =
      algebraMap k' P'.val.ResidueField c * fibreResidueMap P' a := by
  rw [tensorResidueFieldEquiv, AlgEquiv.ofBijective_apply, fibreMap_tmul]

end Equiv

section Norm

variable [Algebra.IsSeparable k k'] [Algebra.IsIntegral F F']

/-- **The norm of a residue in a constant field extension**: let `F / k` be a function field, let
`k' / k` be separable and algebraic, finite or not, and let `F' = F · k'`, with `k'` and `F`
linearly disjoint over `k`. For every place `P` of `F / k` and `a ∈ F_Pˣ`,

`∏_{P' ∣ P} N_{F'_{P'} / k'} (a) = N_{F_P / k} (a)`,

the product over the places `P'` of `F' / k'` over `P`. -/
theorem finprod_normUnits_map_fibreResidueMap (hF : IsFunctionField k F)
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) (P : Place k F) (a : P.ResidueFieldˣ) :
    ∏ᶠ P' : {P' : Place k' F' // P'.restrict k F = P}, Algebra.normUnits k'
        (Units.map (fibreResidueMap P' : P.ResidueField →* P'.val.ResidueField) a) =
      Units.map (algebraMap k k' : k →* k') (Algebra.normUnits k a) := by
  have : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  let := Fintype.ofFinite {P' : Place k' F' // P'.restrict k F = P}
  have := P.finiteDimensional_residueField hF
  have (P' : {P' : Place k' F' // P'.restrict k F = P}) :
      FiniteDimensional k' P'.val.ResidueField :=
    P'.val.finiteDimensional_residueField (hF.of_constantCompositum_eq_top h)
  have hnorm := Algebra.norm_eq_of_algEquiv (tensorResidueFieldEquiv hF H h P)
    ((1 : k') ⊗ₜ[k] (a : P.ResidueField))
  rw [Algebra.norm_baseChange_tmul, Algebra.norm_pi] at hnorm
  rw [finprod_eq_prod_of_fintype]
  ext
  simpa using hnorm

end Norm

end TauCeti.Place
