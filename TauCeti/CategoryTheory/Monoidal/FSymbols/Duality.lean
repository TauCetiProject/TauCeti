/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.FusionBasis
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
* `TauCeti.FSymbols.IsDuality`: an involution `a ↦ ā` of the labels for which all standard pairings
  of `S a` and `S ā` exist, with the zigzag scalars `TauCeti.FSymbols.IsDuality.scalar`.
* `TauCeti.FSymbols.IsDuality.pairing`: the standard pairing of `S a` and `S ā`.

## Main results

* `TauCeti.FusionBasis.coevaluation_whiskerRight_comp_left` and
  `TauCeti.FusionBasis.coevaluation_whiskerRight_comp_right`: the composites of a coevaluation with
  the left and the right family.
* `TauCeti.FusionBasis.zigzag_right` and `TauCeti.FusionBasis.zigzag_left`: the zigzag scalars.
* `TauCeti.FusionBasis.fSymbols_F_unit_eq_Finv_unit`: the two scalars are equal.
* `TauCeti.FusionBasis.N_dual_self_unit_eq_one_of_exactPairing` and
  `TauCeti.FusionBasis.N_self_dual_unit_eq_one_of_exactPairing`: the multiplicity of the unit in
  the products of a dual pair is one, over a nontrivial ring.
* `TauCeti.FusionBasis.nonempty_exactPairing_iff`: the criterion for a split simple family.
* `TauCeti.FSymbols.nonempty_exactPairing_simple_iff`: the criterion for the simple objects of the
  model of F-symbols.
* `TauCeti.FSymbols.IsDuality.scalar_unit`: the zigzag scalar of the unit label is `1`.
* `TauCeti.FSymbols.IsDuality.pairing_coevaluation_comp_evaluation`: the loop of the standard
  pairings of `S a` and `S ā` has the value `(h.scalar a)⁻¹`.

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
@[reassoc (attr := simp)]
theorem coevaluation_comp_basis (a b : ι) (k k' : Fin (N.N a b N.unit)) :
    φ.coevaluation hS a b k ≫ φ.basis a b N.unit k' =
      (if k' = k then (1 : R) else 0) • φ.unitIso.hom :=
  (φ.exists_coevaluation hS a b k).choose_spec k'

variable [MonoidalPreadditive C] [MonoidalLinear R C]

include φ in
omit [HasFiniteBiproducts C] in
/-- Over a nontrivial ring, if `S b` is a right dual of `S a`, then the unit occurs exactly once in
`S b ⊗ S a`. -/
theorem N_dual_self_unit_eq_one_of_exactPairing [StrongRankCondition R] (a b : ι)
    [ExactPairing (S a) (S b)] : N.N b a N.unit = 1 := by
  -- `Hom(S b ⊗ S a, S u) ≃ Hom(S b ⊗ S a, 𝟙) ≃ Hom(S a, S a ⊗ 𝟙) ≃ Hom(S a ⊗ S u, S a)`
  let e := (Linear.homCongr R (Iso.refl (S b ⊗ S a)) φ.unitIso.symm).trans
    ((tensorLeftHomLinearEquiv R (S a) (S a) (S b) (𝟙_ C)).trans
      (Linear.homCongr R ((ρ_ (S a)).symm ≪≫ whiskerLeftIso (S a) φ.unitIso) (ρ_ (S a))))
  rw [← φ.finrank_hom (R := R), e.finrank_eq, φ.finrank_hom, N.N_unit_right_self]

include φ hS in
/-- Over a nontrivial ring, if `S b` is a right dual of `S a`, then the unit occurs exactly once in
`S a ⊗ S b`. This needs a split simple family: in the free `R`-linear monoidal category on an exact
pairing of `X` and `Y`, the objects `𝟙_`, `X` and `Y` have a fusion basis, but every morphism
`X ⊗ Y ⟶ 𝟙_` is zero. -/
theorem N_self_dual_unit_eq_one_of_exactPairing [StrongRankCondition R] (a b : ι)
    [ExactPairing (S a) (S b)] : N.N a b N.unit = 1 := by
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
  have hu : S b ◁ φ.unitIso.hom ≫ φ.basis b N.unit b (N.unitRight b) = (ρ_ (S b)).hom := by
    rw [φ.basis_unitRight, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp]
  have hr (y : N.Right b a b b) : S b ◁ φ.coevaluation hS a b k ≫ φ.right b a b b y =
      (if y = ⟨N.unit, k, N.unitRight b⟩ then (1 : R) else 0) • (ρ_ (S b)).hom := by
    obtain ⟨f, k', l⟩ := y
    rw [right_mk, ← whiskerLeft_comp_assoc]
    by_cases hf : f = N.unit
    · subst hf
      obtain rfl := Subsingleton.elim l (N.unitRight b)
      by_cases hk : k' = k <;> simp [hk, hu]
    · rw [φ.tensorUnit_hom_eq_zero hf (φ.coevaluation hS a b k ≫ φ.basis a b f k'),
        MonoidalPreadditive.whiskerLeft_zero, zero_comp,
        ite_eq_right (by rintro ⟨⟩; exact hf rfl), zero_smul]
  rw [← cancel_mono (λ_ (S b)).hom]
  simp only [Category.assoc, Linear.smul_comp, Iso.inv_hom_id, Category.comp_id]
  rw [hev, φ.left_eq_fSymbols hS, Iso.inv_hom_id_assoc, Preadditive.comp_sum]
  simp only [Linear.comp_smul, hr, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype ι] in
/-- The composite of the coevaluation `𝟙 ⟶ S a ⊗ S b` dual to `φ^{ab→u}_k` with a member of the left
family `(S a ⊗ S b) ⊗ S c ⟶ S c` is the left unitor for the member `(u, k, 0)`, and zero for every
other member, including the members `(u, k', 0)` with `k' ≠ k`. -/
theorem coevaluation_whiskerRight_comp_left (a b c : ι) (k : Fin (N.N a b N.unit))
    (x : N.Left a b c c) :
    φ.coevaluation hS a b k ▷ S c ≫ φ.left a b c c x =
      (if x = ⟨N.unit, k, N.unitLeft c⟩ then (1 : R) else 0) • (λ_ (S c)).hom := by
  obtain ⟨e, k', j⟩ := x
  rw [left_mk, ← comp_whiskerRight_assoc]
  by_cases he : e = N.unit
  · subst he
    obtain rfl := Subsingleton.elim j (N.unitLeft c)
    rw [coevaluation_comp_basis, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      φ.basis_unitLeft, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    by_cases hk : k' = k <;> simp [hk]
  · rw [φ.tensorUnit_hom_eq_zero he (φ.coevaluation hS a b k ≫ φ.basis a b e k'),
      MonoidalPreadditive.zero_whiskerRight, zero_comp,
      ite_eq_right (by rintro ⟨⟩; exact he rfl), zero_smul]

/-- The composite of the coevaluation `𝟙 ⟶ S a' ⊗ S a` dual to `φ^{a'a→u}_{i₀}`, the associator
and the member `y` of the right family `S a' ⊗ (S a ⊗ S b) ⟶ S b` is a scalar, the entry
`(F^{a'ab}_b)⁻¹[y, (u, i₀, 0)]`. -/
theorem coevaluation_whiskerRight_comp_right (a a' b : ι) (i₀ : Fin (N.N a' a N.unit))
    (y : N.Right a' a b b) :
    (λ_ (S b)).inv ≫ φ.coevaluation hS a' a i₀ ▷ S b ≫ (α_ (S a') (S a) (S b)).hom ≫
      φ.right a' a b b y =
        (φ.fSymbols hS).Finv a' a b b y ⟨N.unit, i₀, N.unitLeft b⟩ • 𝟙 (S b) := by
  rw [φ.associator_comp_right_eq_fSymbols hS, Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [Linear.comp_smul, coevaluation_whiskerRight_comp_left, Iso.inv_hom_id, ite_smul,
    one_smul, zero_smul, smul_ite, smul_zero, comp_ite, comp_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The zigzag on `S a`** is the entry `(F^{aba}_a)⁻¹[(u, i, 0), (u, k, 0)]`. -/
theorem zigzag_left (a b : ι) (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit)) :
    φ.coevaluation hS a b k ▷ S a ≫ (α_ (S a) (S b) (S a)).hom ≫ S a ◁ φ.evaluation a b i =
      (φ.fSymbols hS).Finv a b a a ⟨N.unit, i, N.unitRight a⟩ ⟨N.unit, k, N.unitLeft a⟩ •
        ((λ_ (S a)).hom ≫ (ρ_ (S a)).inv) := by
  have hev : S a ◁ φ.evaluation a b i ≫ (ρ_ (S a)).hom =
      φ.right a b a a ⟨N.unit, i, N.unitRight a⟩ := by
    rw [right_mk, φ.basis_unitRight, evaluation_def, whiskerLeft_comp, Category.assoc]
  have h := φ.coevaluation_whiskerRight_comp_right hS b a a k ⟨N.unit, i, N.unitRight a⟩
  rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id, ← hev] at h
  rw [← cancel_mono (ρ_ (S a)).hom]
  simpa only [Category.assoc, Linear.smul_comp, Iso.inv_hom_id, Category.comp_id] using h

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
  exact (φ.basis b a N.unit).linearIndependent.smul_left_injective i h'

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
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rw [zigzag_right, hs]
    simp only [smul_smul, Units.inv_mul, one_smul]
  evaluation_coevaluation' := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    rw [zigzag_left, ← fSymbols_F_unit_eq_Finv_unit, hs]
    simp only [smul_smul, Units.inv_mul, one_smul]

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
  have : Subsingleton (Fin (N.N b a N.unit)) :=
    φ.N_dual_self_unit_eq_one_of_exactPairing (R := R) a b ▸ inferInstance
  have : Subsingleton (Fin (N.N a b N.unit)) :=
    φ.N_self_dual_unit_eq_one_of_exactPairing hS a b ▸ inferInstance
  -- The evaluation and coevaluation of `p` are multiples of the standard ones.
  obtain ⟨x, hx⟩ : ∃ x : R, p.evaluation' = x • φ.evaluation a b i := by
    refine ⟨(φ.basis b a N.unit).repr (p.evaluation' ≫ φ.unitIso.hom) i, ?_⟩
    have h := (φ.basis b a N.unit).sum_repr (p.evaluation' ≫ φ.unitIso.hom)
    rw [Fintype.sum_subsingleton _ i] at h
    rw [evaluation_def, ← Linear.smul_comp, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨y, hy⟩ : ∃ y : R, p.coevaluation' ≫ φ.basis a b N.unit k = y • φ.unitIso.hom := by
    obtain ⟨y, hy⟩ := End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap N.unit).2
      (φ.unitIso.inv ≫ p.coevaluation' ≫ φ.basis a b N.unit k)
    exact ⟨y, by simpa [Linear.comp_smul] using congrArg (φ.unitIso.hom ≫ ·) hy.symm⟩
  have hy' : p.coevaluation' = y • φ.coevaluation hS a b k := by
    refine φ.hom_tensorObj_ext hS fun k' ↦ ?_
    obtain rfl := Subsingleton.elim k' k
    rw [hy, Linear.smul_comp, coevaluation_comp_basis, ite_eq_left rfl, one_smul]
  -- So the zigzag identity on `S b` says that `x * y` is inverse to the zigzag scalar.
  have h := p.coevaluation_evaluation'
  rw [hx, hy'] at h
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul] at h
  rw [φ.zigzag_right hS] at h
  have h' := congrArg (fun f ↦ (ρ_ (S b)).inv ≫ f ≫ (λ_ (S b)).hom) h
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at h'
  refine IsUnit.of_mul_eq_one_right (x * y) ((hS.bijective_algebraMap b).1 (End.ext ?_))
  rw [End.algebraMap_asHom, End.algebraMap_asHom, one_smul, mul_assoc]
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

namespace TauCeti.FSymbols

section IsDuality

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R] {N : FusionRules ι}

/-- The involution `a ↦ bar a` of the labels gives duals of the simple objects with
F-symbols `P`: the unit occurs exactly once in `bar a ⊗ a`, and the zigzag scalar
`F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]`, `ā = bar a`, is a unit. -/
structure IsDuality (P : FSymbols R N) (bar : ι → ι) : Prop where
  /-- The map `bar` is an involution. -/
  involutive : Function.Involutive bar
  /-- The unit occurs exactly once in `bar a ⊗ a`. -/
  N_bar_self_unit (a : ι) : N.N (bar a) a N.unit = 1
  /-- The zigzag scalar is a unit. -/
  isUnit (a : ι) (i : Fin (N.N (bar a) a N.unit)) (k : Fin (N.N a (bar a) N.unit)) :
    IsUnit (P.F (bar a) a (bar a) (bar a) ⟨N.unit, i, N.unitLeft (bar a)⟩
      ⟨N.unit, k, N.unitRight (bar a)⟩)

/-- The unit occurs exactly once in `a ⊗ bar a`. -/
theorem IsDuality.N_self_bar_unit {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (a : ι) :
    N.N a (bar a) N.unit = 1 := by
  simpa only [h.involutive a] using h.N_bar_self_unit (bar a)

/-- The dual of the unit label is the unit label. -/
theorem IsDuality.bar_unit {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) :
    bar N.unit = N.unit := by
  by_contra hne
  exact one_ne_zero ((h.N_bar_self_unit N.unit).symm.trans (N.N_unit_right_of_ne _ _ hne))

/-- The unit occurs in `a' ⊗ a` if `a' = bar a`. -/
theorem IsDuality.N_bar_self_unit_pos {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') : 0 < N.N a' a N.unit := by
  subst ha
  exact (h.N_bar_self_unit a).symm ▸ one_pos

/-- The unit occurs in `a ⊗ a'` if `a' = bar a`. -/
theorem IsDuality.N_self_bar_unit_pos {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') : 0 < N.N a a' N.unit := by
  subst ha
  exact (h.N_self_bar_unit a).symm ▸ one_pos

/-- The zigzag scalar `s_a = F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]`, as a unit. -/
def IsDuality.scalar {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (a : ι) : Rˣ :=
  (h.isUnit a ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_self_bar_unit_pos rfl⟩).unit

private theorem IsDuality.subsingleton_bar_self {P : FSymbols R N} {bar : ι → ι}
    (h : P.IsDuality bar) {a a' : ι} (ha : bar a = a') : Subsingleton (Fin (N.N a' a N.unit)) := by
  subst ha
  exact Fin.subsingleton_iff_le_one.2 (h.N_bar_self_unit a).le

private theorem IsDuality.subsingleton_self_bar {P : FSymbols R N} {bar : ι → ι}
    (h : P.IsDuality bar) {a a' : ι} (ha : bar a = a') : Subsingleton (Fin (N.N a a' N.unit)) := by
  subst ha
  exact Fin.subsingleton_iff_le_one.2 (h.N_self_bar_unit a).le

/-- The defining property of `TauCeti.FSymbols.IsDuality.scalar`. The label `a'` is `bar a`; it is a
variable, so that the lemma also applies to `bar a` and its dual `a`. -/
theorem IsDuality.F_unit_eq_scalar {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)
    {a a' : ι} (ha : bar a = a') (i : Fin (N.N a' a N.unit)) (k : Fin (N.N a a' N.unit)) :
    P.F a' a a' a' ⟨N.unit, i, N.unitLeft a'⟩ ⟨N.unit, k, N.unitRight a'⟩ = h.scalar a := by
  have := h.subsingleton_bar_self ha
  have := h.subsingleton_self_bar ha
  subst ha
  rw [Subsingleton.elim i ⟨0, h.N_bar_self_unit_pos rfl⟩,
    Subsingleton.elim k ⟨0, h.N_self_bar_unit_pos rfl⟩]
  -- `scalar` is by definition the unit with this value.
  rfl

/-- The zigzag scalar of the unit label is `1`. -/
@[simp]
theorem IsDuality.scalar_unit {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) :
    h.scalar N.unit = 1 := by
  -- The entry is the one in the triangle equation for three unit labels.
  have ht := P.triangle N.unit N.unit N.unit (N.unitLeft _) (N.unitRight _)
  rw [ite_eq_left (Subsingleton.elim _ _), h.F_unit_eq_scalar h.bar_unit] at ht
  exact Units.ext (ht.trans Units.val_one.symm)

end IsDuality

section Pairing

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [HasFiniteBiproducts C] [MonoidalPreadditive C] [MonoidalLinear R C]
variable {ι : Type u'} [Fintype ι] [DecidableEq ι] {S : ι → C} {N : FusionRules ι}
variable {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar) (φ : FusionBasis R S N)
  (hS : IsSplitSimpleFamily R S) (hP : φ.fSymbols hS = P)

/-- The standard pairing for a fusion basis with F-symbols `P`: `S a'` is a right dual of `S a` if
`a' = bar a`. -/
@[instance_reducible]
def IsDuality.pairing {a a' : ι} (ha : bar a = a') : ExactPairing (S a) (S a') :=
  φ.exactPairing hS a a' ⟨0, h.N_bar_self_unit_pos ha⟩ ⟨0, h.N_self_bar_unit_pos ha⟩ (h.scalar a)
    (by rw [hP, h.F_unit_eq_scalar ha])

/-- The evaluation of the standard pairing is the basis vector `φ^{āa→u}`. -/
theorem IsDuality.pairing_evaluation {a a' : ι} (ha : bar a = a') (i : Fin (N.N a' a N.unit)) :
    @ExactPairing.evaluation _ _ _ (S a) (S a') (h.pairing φ hS hP ha) = φ.evaluation a a' i := by
  have := h.subsingleton_bar_self ha
  rw [Subsingleton.elim i ⟨0, h.N_bar_self_unit_pos ha⟩]
  exact φ.exactPairing_evaluation ..

/-- The coevaluation of the standard pairing is the dual of the basis vector `φ^{aā→u}`, divided by
the zigzag scalar. -/
theorem IsDuality.pairing_coevaluation {a a' : ι} (ha : bar a = a') (k : Fin (N.N a a' N.unit)) :
    @ExactPairing.coevaluation _ _ _ (S a) (S a') (h.pairing φ hS hP ha) =
      (↑(h.scalar a)⁻¹ : R) • φ.coevaluation hS a a' k := by
  have := h.subsingleton_self_bar ha
  rw [Subsingleton.elim k ⟨0, h.N_self_bar_unit_pos ha⟩]
  exact φ.exactPairing_coevaluation ..

/-- The loop formed by the coevaluation of the standard pairing of `S a` with `S (bar a)` and the
evaluation of the one of `S (bar a)` with `S a` has the value `(h.scalar a)⁻¹`. -/
theorem IsDuality.pairing_coevaluation_comp_evaluation {a a' : ι} (ha : bar a = a')
    (ha' : bar a' = a) :
    @ExactPairing.coevaluation _ _ _ (S a) (S a') (h.pairing φ hS hP ha) ≫
      @ExactPairing.evaluation _ _ _ (S a') (S a) (h.pairing φ hS hP ha') =
        (↑(h.scalar a)⁻¹ : R) • 𝟙 (𝟙_ C) := by
  rw [h.pairing_coevaluation φ hS hP ha ⟨0, h.N_self_bar_unit_pos ha⟩,
    h.pairing_evaluation φ hS hP ha' ⟨0, h.N_self_bar_unit_pos ha⟩, φ.evaluation_def,
    Linear.smul_comp, φ.coevaluation_comp_basis_assoc, ite_eq_left rfl, one_smul, Iso.hom_inv_id]

end Pairing

end TauCeti.FSymbols
