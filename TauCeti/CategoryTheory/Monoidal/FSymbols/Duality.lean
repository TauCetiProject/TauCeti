/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Duality of simple objects and F-symbols

Let `S` be a split simple family with a fusion basis `φ` in a monoidal `R`-linear category, with
F-symbols `F`, and let `u` be the unit label. For labels `a` and `b`, a basis vector `φ^{ba→u}_i`
gives a morphism `S b ⊗ S a ⟶ 𝟙`, and a vector of the basis of `S u ⟶ S a ⊗ S b` dual to `φ^{ab→u}`
gives a morphism `𝟙 ⟶ S a ⊗ S b`. The two zigzags of these morphisms are scalars, and the scalars
are entries of the F-matrices: `F^{bab}_b[(u, i, 0), (u, k, 0)]` on `S b` and
`(F^{aba}_a)⁻¹[(u, i, 0), (u, k, 0)]` on `S a`.

These two scalars are equal, and `S b` is a right dual of `S a` if and only if they are a unit
of `R`. Over a nontrivial ring, `S b` can only be a right dual of `S a` if the unit occurs exactly
once in both products, that is `N_{ba}^u = N_{ab}^u = 1`.

## Main definitions

* `TauCeti.FusionBasis.evaluation` and `TauCeti.FusionBasis.coevaluation`: the two morphisms.
* `TauCeti.FusionBasis.exactPairing`: the exact pairing of `S a` and `S b`, when the zigzag scalar
  is a unit.

## Main results

* `TauCeti.FusionBasis.zigzag_right` and `TauCeti.FusionBasis.zigzag_left`: the zigzag scalars.
* `TauCeti.FusionBasis.fSymbols_F_unit_eq_Finv_unit`: the two scalars are equal.
* `TauCeti.FusionBasis.N_left_unit_eq_one` and `TauCeti.FusionBasis.N_right_unit_eq_one`: the
  multiplicity of the unit in the products of a dual pair is one.
* `TauCeti.FusionBasis.nonempty_exactPairing_iff`: the criterion for a split simple family.
* `TauCeti.FSymbols.nonempty_exactPairing_simple_iff`: the criterion for the simple objects of the
  model of F-symbols.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, eq. (186), p. 74, for the scalar over `ℂ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Module

universe w v u u'

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {ι : Type u'} {S : ι → C} {N : FusionRules ι} (φ : FusionBasis R S N)

/-- The morphism `S b ⊗ S a ⟶ 𝟙` given by the basis vector `φ^{ba→u}_i`. -/
def evaluation (a b : ι) (i : Fin (N.N b a N.unit)) : S b ⊗ S a ⟶ 𝟙_ C :=
  φ.basis b a N.unit i ≫ φ.unitIso.inv

/-- The definition of `TauCeti.FusionBasis.evaluation`. -/
theorem evaluation_def (a b : ι) (i : Fin (N.N b a N.unit)) :
    φ.evaluation a b i = φ.basis b a N.unit i ≫ φ.unitIso.inv := (rfl)

variable [HasFiniteBiproducts C] (hS : IsSplitSimpleFamily R S)

include φ hS in
private theorem exists_coevaluation (a b : ι) (k : Fin (N.N a b N.unit)) :
    ∃ η : 𝟙_ C ⟶ S a ⊗ S b, ∀ k', η ≫ φ.basis a b N.unit k' =
      (if k' = k then (1 : R) else 0) • φ.unitIso.hom := by
  obtain ⟨c, hc⟩ := hS.exists_homToDual N.unit (S a ⊗ S b) (φ.basis a b N.unit)
  refine ⟨φ.unitIso.hom ≫ c k, fun k' ↦ ?_⟩
  rw [Category.assoc, hc]
  by_cases h : k' = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- The morphism `𝟙 ⟶ S a ⊗ S b` dual to the basis vector `φ^{ab→u}_k`: its composite with
`φ^{ab→u}_{k'}` is the identification `𝟙 ≅ S u` if `k' = k` and zero otherwise
(`TauCeti.FusionBasis.coevaluation_comp_basis`). -/
def coevaluation (a b : ι) (k : Fin (N.N a b N.unit)) : 𝟙_ C ⟶ S a ⊗ S b :=
  (φ.exists_coevaluation hS a b k).choose

/-- The defining property of `TauCeti.FusionBasis.coevaluation`. -/
theorem coevaluation_comp_basis (a b : ι) (k k' : Fin (N.N a b N.unit)) :
    φ.coevaluation hS a b k ≫ φ.basis a b N.unit k' =
      (if k' = k then (1 : R) else 0) • φ.unitIso.hom :=
  (φ.exists_coevaluation hS a b k).choose_spec k'

include φ hS in
/-- Morphisms `𝟙 ⟶ S a ⊗ S b` are determined by their composites with the basis `φ^{ab→u}`. -/
theorem hom_tensorObj_ext {a b : ι} {f g : 𝟙_ C ⟶ S a ⊗ S b}
    (h : ∀ k, f ≫ φ.basis a b N.unit k = g ≫ φ.basis a b N.unit k) : f = g := by
  rw [← cancel_epi φ.unitIso.inv]
  refine hS.hom_ext_of_basis (φ.basis a b N.unit) fun k ↦ ?_
  rw [Category.assoc, Category.assoc, h]

include φ hS in
/-- There are no nonzero morphisms from the tensor unit to a member other than `S u`. -/
theorem tensorUnit_hom_eq_zero {f : ι} (hf : f ≠ N.unit) (h : 𝟙_ C ⟶ S f) : h = 0 := by
  rw [← cancel_epi φ.unitIso.inv, comp_zero]
  exact hS.homOrthogonal.eq_zero hf.symm _

variable [MonoidalPreadditive C] [MonoidalLinear R C]

include φ hS in
/-- If `S b` is a right dual of `S a`, then the unit occurs exactly once in `S b ⊗ S a`. -/
theorem N_left_unit_eq_one [StrongRankCondition R] (a b : ι) [ExactPairing (S a) (S b)] :
    N.N b a N.unit = 1 := by
  -- `Hom(S b ⊗ S a, S u) ≃ Hom(S b ⊗ S a, 𝟙) ≃ Hom(S a, S a ⊗ 𝟙) ≃ End (S a)`
  let e := (Linear.homCongr R (Iso.refl (S b ⊗ S a)) φ.unitIso.symm).trans
    ((tensorLeftHomLinearEquiv R (S a) (S a) (S b) (𝟙_ C)).trans
      (Linear.homCongr R (Iso.refl (S a)) (ρ_ (S a))))
  rw [← φ.finrank_hom, e.finrank_eq, hS.finrank_hom_self]

include φ hS in
/-- If `S b` is a right dual of `S a`, then the unit occurs exactly once in `S a ⊗ S b`. -/
theorem N_right_unit_eq_one [StrongRankCondition R] (a b : ι) [ExactPairing (S a) (S b)] :
    N.N a b N.unit = 1 := by
  obtain ⟨c, -⟩ := hS.exists_homToDual N.unit (S a ⊗ S b) (φ.basis a b N.unit)
  -- `Hom(S u, S a ⊗ S b) ≃ Hom(𝟙, S a ⊗ S b) ≃ Hom(𝟙 ⊗ S a, S a) ≃ End (S a)`
  let e := (Linear.homCongr R φ.unitIso.symm (Iso.refl (S a ⊗ S b))).trans
    ((tensorRightHomLinearEquiv R (𝟙_ C) (S a) (S b) (S a)).symm.trans
      (Linear.homCongr R (λ_ (S a)) (Iso.refl (S a))))
  rw [← hS.finrank_hom_self (R := R) a, ← e.finrank_eq, finrank_eq_card_basis c, Fintype.card_fin]

variable [Fintype ι] [DecidableEq ι]

/-- **The zigzag on `S b`** is the entry `F^{bab}_b[(u, i, 0), (u, k, 0)]`. -/
theorem zigzag_right (a b : ι) (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit)) :
    S b ◁ φ.coevaluation hS a b k ≫ (α_ (S b) (S a) (S b)).inv ≫ φ.evaluation a b i ▷ S b =
      (φ.fSymbols hS).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩ •
        ((ρ_ (S b)).hom ≫ (λ_ (S b)).inv) := by
  have hev : φ.evaluation a b i ▷ S b ≫ (λ_ (S b)).hom =
      φ.left b a b b ⟨N.unit, i, N.unitLeft b⟩ := by
    rw [left_mk, φ.basis_unitLeft, evaluation_def, comp_whiskerRight, Category.assoc]
  have hr (y : N.Right b a b b) : S b ◁ φ.coevaluation hS a b k ≫ φ.right b a b b y =
      (if y = ⟨N.unit, k, N.unitRight b⟩ then (1 : R) else 0) • (ρ_ (S b)).hom := by
    obtain ⟨f, k', l⟩ := y
    rw [right_mk, ← whiskerLeft_comp_assoc]
    by_cases hf : f = N.unit
    · subst hf
      obtain rfl := Subsingleton.elim l (N.unitRight b)
      rw [coevaluation_comp_basis, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        φ.basis_unitRight, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
        Category.id_comp]
      by_cases hk : k' = k <;> simp [hk]
    · rw [φ.tensorUnit_hom_eq_zero hS hf (φ.coevaluation hS a b k ≫ φ.basis a b f k'),
        MonoidalPreadditive.whiskerLeft_zero, zero_comp,
        ite_eq_right (by rintro ⟨⟩; exact hf rfl), zero_smul]
  rw [← cancel_mono (λ_ (S b)).hom]
  simp only [Category.assoc, Linear.smul_comp, Iso.inv_hom_id, Category.comp_id]
  rw [hev, φ.left_eq_fSymbols hS, Iso.inv_hom_id_assoc, Preadditive.comp_sum]
  simp only [Linear.comp_smul, hr, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The zigzag on `S a`** is the entry `(F^{aba}_a)⁻¹[(u, i, 0), (u, k, 0)]`. -/
theorem zigzag_left (a b : ι) (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit)) :
    φ.coevaluation hS a b k ▷ S a ≫ (α_ (S a) (S b) (S a)).hom ≫ S a ◁ φ.evaluation a b i =
      (φ.fSymbols hS).Finv a b a a ⟨N.unit, i, N.unitRight a⟩ ⟨N.unit, k, N.unitLeft a⟩ •
        ((λ_ (S a)).hom ≫ (ρ_ (S a)).inv) := by
  have hev : S a ◁ φ.evaluation a b i ≫ (ρ_ (S a)).hom =
      φ.right a b a a ⟨N.unit, i, N.unitRight a⟩ := by
    rw [right_mk, φ.basis_unitRight, evaluation_def, whiskerLeft_comp, Category.assoc]
  have hl (x : N.Left a b a a) : φ.coevaluation hS a b k ▷ S a ≫ φ.left a b a a x =
      (if x = ⟨N.unit, k, N.unitLeft a⟩ then (1 : R) else 0) • (λ_ (S a)).hom := by
    obtain ⟨e, k', j⟩ := x
    rw [left_mk, ← comp_whiskerRight_assoc]
    by_cases he : e = N.unit
    · subst he
      obtain rfl := Subsingleton.elim j (N.unitLeft a)
      rw [coevaluation_comp_basis, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        φ.basis_unitLeft, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
        Category.id_comp]
      by_cases hk : k' = k <;> simp [hk]
    · rw [φ.tensorUnit_hom_eq_zero hS he (φ.coevaluation hS a b k ≫ φ.basis a b e k'),
        MonoidalPreadditive.zero_whiskerRight, zero_comp,
        ite_eq_right (by rintro ⟨⟩; exact he rfl), zero_smul]
  rw [← cancel_mono (ρ_ (S a)).hom]
  simp only [Category.assoc, Linear.smul_comp, Iso.inv_hom_id, Category.comp_id]
  rw [hev, φ.associator_comp_right_eq_fSymbols hS, Preadditive.comp_sum]
  simp only [Linear.comp_smul, hl, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The two zigzag scalars are equal**: `F^{bab}_b[(u, i, 0), (u, k, 0)]` is the entry
`[(u, i, 0), (u, k, 0)]` of `(F^{aba}_a)⁻¹`. -/
theorem fSymbols_F_unit_eq_Finv_unit (a b : ι) (i : Fin (N.N b a N.unit))
    (k : Fin (N.N a b N.unit)) :
    (φ.fSymbols hS).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩ =
      (φ.fSymbols hS).Finv a b a a ⟨N.unit, i, N.unitRight a⟩ ⟨N.unit, k, N.unitLeft a⟩ := by
  set s := (φ.fSymbols hS).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩
  set t := (φ.fSymbols hS).Finv a b a a ⟨N.unit, i, N.unitRight a⟩ ⟨N.unit, k, N.unitLeft a⟩
  let η := φ.coevaluation hS a b k
  let ε := φ.evaluation a b i
  -- Both zigzags, closed by `ε`, are the morphism `S b ⊗ S a ⟶ 𝟙` with one `η` and two `ε`.
  have key : (S b ◁ η ≫ (α_ (S b) (S a) (S b)).inv ≫ ε ▷ S b) ▷ S a ≫
      (λ_ (S b)).hom ▷ S a ≫ ε =
      (α_ (S b) (𝟙_ C) (S a)).hom ≫ S b ◁ (η ▷ S a ≫ (α_ (S a) (S b) (S a)).hom ≫ S a ◁ ε) ≫
        S b ◁ (ρ_ (S a)).hom ≫ ε := by
    calc _ = 𝟙 _ ⊗≫ S b ◁ η ▷ S a ⊗≫ (ε ▷ (S b ⊗ S a) ≫ 𝟙_ C ◁ ε) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ S b ◁ η ▷ S a ⊗≫ ((S b ⊗ S a) ◁ ε ≫ ε ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  have h : s • ((ρ_ (S b)).hom ▷ S a ≫ ε) = t • ((ρ_ (S b)).hom ▷ S a ≫ ε) := by
    have hs := φ.zigzag_right hS a b i k
    have ht := φ.zigzag_left hS a b i k
    rw [hs, ht] at key
    simpa [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul] using key
  have h' : s • φ.basis b a N.unit i = t • φ.basis b a N.unit i := by
    have := congrArg (fun f ↦ (ρ_ (S b)).inv ▷ S a ≫ f ≫ φ.unitIso.hom) h
    simpa [ε, evaluation_def, Linear.smul_comp, Linear.comp_smul] using this
  simpa using congrArg (fun f ↦ (φ.basis b a N.unit).repr f i) h'

/-- **The standard exact pairing.** If the zigzag scalar `s = F^{bab}_b[(u, i, 0), (u, k, 0)]` is a
unit of `R`, then `S b` is a right dual of `S a`, with evaluation the basis vector `φ^{ba→u}_i` and
coevaluation the dual of `φ^{ab→u}_k` divided by `s`. -/
@[instance_reducible]
def exactPairing (a b : ι) (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit)) (s : Rˣ)
    (hs : (φ.fSymbols hS).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩ = s) :
    ExactPairing (S a) (S b) where
  coevaluation' := (↑s⁻¹ : R) • φ.coevaluation hS a b k
  evaluation' := φ.evaluation a b i
  coevaluation_evaluation' := by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, zigzag_right, hs, smul_smul,
      Units.inv_mul, one_smul]
  evaluation_coevaluation' := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, zigzag_left,
      ← fSymbols_F_unit_eq_Finv_unit, hs, smul_smul, Units.inv_mul, one_smul]

/-- The evaluation of the standard exact pairing is the basis vector `φ^{ba→u}_i`. -/
@[simp]
theorem exactPairing_evaluation (a b : ι) (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit))
    (s : Rˣ)
    (hs : (φ.fSymbols hS).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩ = s) :
    @ExactPairing.evaluation C _ _ (S a) (S b) (φ.exactPairing hS a b i k s hs) =
      φ.evaluation a b i :=
  (rfl)

/-- The coevaluation of the standard exact pairing is the dual of `φ^{ab→u}_k` divided by the
zigzag scalar. -/
@[simp]
theorem exactPairing_coevaluation (a b : ι) (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit))
    (s : Rˣ)
    (hs : (φ.fSymbols hS).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩ = s) :
    @ExactPairing.coevaluation C _ _ (S a) (S b) (φ.exactPairing hS a b i k s hs) =
      (↑s⁻¹ : R) • φ.coevaluation hS a b k :=
  (rfl)

/-- **Criterion for duality.** Let the unit occur in `S b ⊗ S a` and in `S a ⊗ S b`, and choose
basis vectors `φ^{ba→u}_i` and `φ^{ab→u}_k`. Then `S b` is a right dual of `S a` if and only if
`F^{bab}_b[(u, i, 0), (u, k, 0)]` is a unit. -/
theorem nonempty_exactPairing_iff {a b : ι} (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit)) :
    Nonempty (ExactPairing (S a) (S b)) ↔
      IsUnit ((φ.fSymbols hS).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩) := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨φ.exactPairing hS a b i k s hs.symm⟩⟩
  cases subsingleton_or_nontrivial R
  · exact isUnit_of_subsingleton _
  -- The unit occurs exactly once in both products.
  have : Subsingleton (Fin (N.N b a N.unit)) := φ.N_left_unit_eq_one hS a b ▸ inferInstance
  have : Subsingleton (Fin (N.N a b N.unit)) := φ.N_right_unit_eq_one hS a b ▸ inferInstance
  -- The evaluation and coevaluation of `p` are multiples of the standard ones.
  obtain ⟨x, hx⟩ : ∃ x : R, p.evaluation' = x • φ.evaluation a b i := by
    refine ⟨(φ.basis b a N.unit).repr (p.evaluation' ≫ φ.unitIso.hom) i, ?_⟩
    have h := (φ.basis b a N.unit).sum_repr (p.evaluation' ≫ φ.unitIso.hom)
    rw [Fintype.sum_subsingleton _ i] at h
    rw [evaluation_def, ← Linear.smul_comp, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨y, hy⟩ : ∃ y : R, p.coevaluation' ≫ φ.basis a b N.unit k = y • φ.unitIso.hom := by
    obtain ⟨y, hy⟩ := (hS.bijective_algebraMap N.unit).2
      (End.of (φ.unitIso.inv ≫ p.coevaluation' ≫ φ.basis a b N.unit k))
    refine ⟨y, ?_⟩
    have h := congrArg (fun f ↦ φ.unitIso.hom ≫ End.asHom f) hy
    simpa [End.algebraMap_asHom, Linear.comp_smul] using h.symm
  have hy' : p.coevaluation' = y • φ.coevaluation hS a b k := by
    refine φ.hom_tensorObj_ext hS fun k' ↦ ?_
    obtain rfl := Subsingleton.elim k' k
    rw [hy, Linear.smul_comp, coevaluation_comp_basis, ite_eq_left rfl, one_smul]
  -- So the zigzag identity on `S b` says that `x * y` is inverse to the zigzag scalar.
  have h := p.coevaluation_evaluation'
  rw [hx, hy', MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, φ.zigzag_right hS, smul_smul,
    smul_smul] at h
  refine IsUnit.of_mul_eq_one (y * x) ?_
  refine (hS.bijective_algebraMap b).1 ?_
  have h' := congrArg (fun f ↦ (ρ_ (S b)).inv ≫ f ≫ (λ_ (S b)).hom) h
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at h'
  rw [mul_comm]
  apply End.ext
  rw [End.algebraMap_asHom, End.algebraMap_asHom, one_smul]
  exact h'

end TauCeti.FusionBasis

namespace TauCeti.FSymbols

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}

/-- **Criterion for duality in the model.** Let the unit occur in both products of `simple a` and
`simple b`. Then `simple b` is a right dual of `simple a` if and only if
`F^{bab}_b[(u, i, 0), (u, k, 0)]` is a unit of `R`. -/
theorem nonempty_exactPairing_simple_iff (P : FSymbols R N) {a b : ι}
    (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit)) :
    Nonempty (ExactPairing (Model.simple P.toPreFSymbols a) (Model.simple P.toPreFSymbols b)) ↔
      IsUnit (P.F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩) := by
  have h := P.standardFusionBasis.nonempty_exactPairing_iff Model.isSplitSimpleFamily_simple i k
  rwa [standardFusionBasis_fSymbols] at h

end TauCeti.FSymbols
