/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.LowDimTopology.Instanton.Rescale

/-!
# The reduced homology of the two-generator model of the Poincaré sphere

The instanton chain complex of the Poincaré sphere `Σ(2,3,5)` with its trivial `SU(2)` bundle has
two generators, the two irreducible flat connections, in degrees `4` and `0`, and zero
differential. Frøyshov computes its reducible maps (Proposition 2): in the cohomological
convention `δ_F` is an isomorphism on `HF⁴ = ℤ` and the point-count map `v_F : HF⁰ → HF⁴` is
multiplication by `±8`. In the dual homological convention of
`TauCeti.Instanton.ReducibleMaps`, `δ'(1)` generates `C₄ = ℤ`, `δ` vanishes since `C₁ = 0`, and
`ν : C₄ → C₀` is multiplication by `±8`.

This file computes Frøyshov's reduced homology `Î = Z(I) / B(I)` of this algebraic model, over an
arbitrary ring `R`. The model (`TauCeti.Instanton.twoGeneratorReducibleMaps`) has `R` in degrees
`0` and `4`, `δ = 0`, `δ'(1) = 1`, and `ν` given by right multiplication by `a` from degree `4` to
degree `0` and by `b` from degree `0` to degree `4`. The value of `b` does not matter: the iterates
`νʲ δ'(1)` are `1` in degree `4` for `j = 0`, and left multiples of `a` in degree `0` for odd `j`,
starting with `a` itself. So

`Î₄ = 0`,  `Î₀ ≅ R ⧸ R a`,

and `Î` vanishes in the other degrees, where the complex is zero. Frøyshov's data for the
Poincaré sphere give `a = ±8` over `ℤ`, so the integral `Î₀` of the model is `ℤ/8`: it is nonzero,
although Frøyshov's cohomological reduced group of `Σ(2,3,5)` vanishes, so the two integral objects
are not dual to each other. After inverting `2` the element `±8` becomes a unit and `Î` of the
model vanishes in every degree. So does the subquotient defined by the iterates of Scaduto's
normalization `v = ν / 2`. No geometric construction ties the model to `Σ(2,3,5)` here: the results
are about the algebraic model with Frøyshov's values.

## Main definitions and results

* `TauCeti.Instanton.twoGeneratorComplex`: the chain complex with `R` in degrees `0` and `4`, zero
  in the other degrees, and zero differential.
* `TauCeti.Instanton.twoGeneratorReducibleMaps`: its reducible maps with `ν = a` from degree `4`
  to degree `0` and `ν = b` from degree `0` to degree `4`.
* `TauCeti.Instanton.reducedBoundaries_twoGeneratorReducibleMaps_four_eq_top`: `B(I)` is
  everything in degree `4`, so `Î₄ = 0`
  (`TauCeti.Instanton.subsingleton_reducedHomology_twoGeneratorReducibleMaps_four`).
* `TauCeti.Instanton.subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_ne`: `Î`
  vanishes outside degrees `0` and `4`.
* `TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquiv`: `Î₀ ≅ R ⧸ R a`.
* `TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquivZMod`: over `ℤ`, `Î₀ ≅ ZMod |a|`; for
  `a = ±8` this is `ZMod 8`
  (`TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquivZModEight`). Both send the class of a
  cycle `z` to `z` modulo `|a|`
  (`TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquivZMod_mk`,
  `TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquivZModEight_mk`).
* `TauCeti.Instanton.subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_isUnit`: when
  `a` is a unit, `Î = 0` in every degree. For `a = ±8` this gives
  `subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_eq_eight_or_eq_neg_eight_of_isUnit_two`
  once `2` is invertible, and
  `subsingleton_reducedHomology_half_twoGeneratorReducibleMaps_of_eq_eight_or_eq_neg_eight`
  for the normalization `v = ν / 2`.

## References

* K. A. Frøyshov, *Equivariant aspects of Yang–Mills Floer theory*, Topology 41 (2002),
  Section 2, Definition 1 and Proposition 2.
* C. Scaduto, *Instantons and odd Khovanov homology*, J. Topology 8 (2015), Sections 9.2–9.3.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace TauCeti.Instanton

section Ring

variable (R : Type*) [Ring R]

/-- The terms of the two-generator model complex, as submodules of `R`: all of `R` in degrees `0`
and `4`, and zero in the other degrees. -/
def twoGeneratorSubmodule (i : ZMod 8) : Submodule R R :=
  if i = 0 ∨ i = 4 then ⊤ else ⊥

lemma twoGeneratorSubmodule_eq_top {i : ZMod 8} (hi : i = 0 ∨ i = 4) :
    twoGeneratorSubmodule R i = ⊤ :=
  ite_eq_left hi

lemma twoGeneratorSubmodule_eq_bot {i : ZMod 8} (h0 : i ≠ 0) (h4 : i ≠ 4) :
    twoGeneratorSubmodule R i = ⊥ :=
  ite_eq_right (not_or.2 ⟨h0, h4⟩)

lemma mem_twoGeneratorSubmodule {i : ZMod 8} (hi : i = 0 ∨ i = 4) (r : R) :
    r ∈ twoGeneratorSubmodule R i := by
  rw [twoGeneratorSubmodule_eq_top R hi]
  exact Submodule.mem_top

/-- The **two-generator model complex**: the `ZMod 8`-graded chain complex with `R` in degrees `0`
and `4`, zero in the other degrees, and zero differential. It has the shape of the instanton chain
complex of the Poincaré sphere. -/
abbrev twoGeneratorComplex : ChainComplex (ModuleCat R) (ZMod 8) where
  X i := ModuleCat.of R (twoGeneratorSubmodule R i)
  d _ _ := 0

@[simp]
lemma twoGeneratorComplex_d (i j : ZMod 8) : (twoGeneratorComplex R).d i j = 0 := (rfl)

variable {R} (a b : R)

/-- The **reducible maps of the two-generator model**: `δ = 0`, `δ'(1) = 1` in degree `4`, and `ν`
given by right multiplication by `a` from degree `4` to degree `0` and by `b` from degree `0` to
degree `4`. For the Poincaré sphere, `a = ±8` over `ℤ` (Frøyshov, Proposition 2). -/
def twoGeneratorReducibleMaps : ReducibleMaps (twoGeneratorComplex R) where
  δ _ := 0
  δ' i := ⟨if i = 4 then 1 else 0, by
    split_ifs with h
    · exact mem_twoGeneratorSubmodule R (.inr h) 1
    · exact zero_mem _⟩
  ν i j :=
    if h : i = 4 ∧ j = 0 then
      (LinearMap.toSpanSingleton R R a).restrict fun _ _ ↦ mem_twoGeneratorSubmodule R (.inl h.2) _
    else if h : i = 0 ∧ j = 4 then
      (LinearMap.toSpanSingleton R R b).restrict fun _ _ ↦ mem_twoGeneratorSubmodule R (.inr h.2) _
    else 0
  δ_eq_zero _ _ := rfl
  δ'_eq_zero _ hi := Subtype.ext (ite_eq_right hi)
  ν_eq_zero i j hij := by
    rw [dite_eq_right (by rintro ⟨rfl, rfl⟩; exact hij (by decide)),
      dite_eq_right (by rintro ⟨rfl, rfl⟩; exact hij (by decide))]
  δ_comp_d _ _ := LinearMap.zero_comp _
  d_δ' _ _ := by simp
  comm _ _ := by simp

@[simp]
lemma twoGeneratorReducibleMaps_δ (i : ZMod 8) : (twoGeneratorReducibleMaps a b).δ i = 0 := (rfl)

lemma coe_twoGeneratorReducibleMaps_δ' (i : ZMod 8) :
    ((twoGeneratorReducibleMaps a b).δ' i : R) = if i = 4 then 1 else 0 := (rfl)

@[simp]
lemma coe_twoGeneratorReducibleMaps_δ'_four : ((twoGeneratorReducibleMaps a b).δ' 4 : R) = 1 :=
  (coe_twoGeneratorReducibleMaps_δ' a b 4).trans (ite_eq_left rfl)

/-- `ν : C₄ → C₀` is right multiplication by `a`. -/
@[simp]
lemma coe_twoGeneratorReducibleMaps_ν_four_zero (x : (twoGeneratorComplex R).X 4) :
    ((twoGeneratorReducibleMaps a b).ν 4 0 x : R) = x * a := by
  simp [twoGeneratorReducibleMaps]

/-- `ν : C₀ → C₄` is right multiplication by `b`. -/
@[simp]
lemma coe_twoGeneratorReducibleMaps_ν_zero_four (x : (twoGeneratorComplex R).X 0) :
    ((twoGeneratorReducibleMaps a b).ν 0 4 x : R) = x * b := by
  have h : ¬((0 : ZMod 8) = 4 ∧ (4 : ZMod 8) = 0) := by decide
  simp [twoGeneratorReducibleMaps, h]

/-- `ν δ'(1) = a` in degree `0`. -/
@[simp]
lemma coe_twoGeneratorReducibleMaps_δ'Iter_one_zero :
    ((twoGeneratorReducibleMaps a b).δ'Iter 1 0 : R) = a := by
  rw [(twoGeneratorReducibleMaps a b).δ'Iter_succ 0 (show (0 : ZMod 8) + 4 = 4 by decide),
    coe_twoGeneratorReducibleMaps_ν_four_zero, ReducibleMaps.δ'Iter_zero,
    coe_twoGeneratorReducibleMaps_δ'_four, one_mul]

/-- In degree `0` every iterate `νʲ δ'(1)` is a left multiple of `a`. -/
lemma coe_twoGeneratorReducibleMaps_δ'Iter_mem_span_singleton (k : ℕ) :
    ((twoGeneratorReducibleMaps a b).δ'Iter k 0 : R) ∈ Ideal.span {a} := by
  cases k with
  | zero =>
    rw [ReducibleMaps.δ'Iter_zero, coe_twoGeneratorReducibleMaps_δ', ite_eq_right (by decide)]
    exact zero_mem _
  | succ k =>
    rw [(twoGeneratorReducibleMaps a b).δ'Iter_succ k (show (0 : ZMod 8) + 4 = 4 by decide),
      coe_twoGeneratorReducibleMaps_ν_four_zero]
    exact Ideal.mem_span_singleton'.2 ⟨_, rfl⟩

/-! ### The reduced homology -/

/-- An element of `R` as a cycle of the model complex in degree `0` or `4`. -/
private def kerOfRing (i : ZMod 8) (hi : i = 0 ∨ i = 4) :
    R →ₗ[R] LinearMap.ker ((twoGeneratorComplex R).d i (i - 1)).hom :=
  LinearMap.codRestrict _
    (LinearMap.codRestrict _ LinearMap.id fun r ↦ mem_twoGeneratorSubmodule R hi r) fun _ ↦ by
      simp

/-- The underlying element of the cycle `kerOfRing i hi r` is `r`. -/
private lemma coe_kerOfRing (i : ZMod 8) (hi : i = 0 ∨ i = 4) (r : R) :
    ((kerOfRing i hi r : (twoGeneratorComplex R).X i) : R) = r :=
  rfl

/-- `kerOfRing` sends the underlying element of a cycle back to that cycle. -/
private lemma kerOfRing_coe (z : LinearMap.ker ((twoGeneratorComplex R).d 0 (0 - 1)).hom) :
    kerOfRing 0 (.inl rfl) ((z : (twoGeneratorComplex R).X 0) : R) = z :=
  Subtype.ext (Subtype.ext rfl)

/-- `B(I)` is all of the homology in degree `4`: it contains the class `δ'₀` of the generator
`δ'(1) = 1`. -/
theorem reducedBoundaries_twoGeneratorReducibleMaps_four_eq_top :
    (twoGeneratorReducibleMaps a b).reducedBoundaries 4 = ⊤ := by
  refine eq_top_iff.2 fun h _ ↦ ?_
  obtain ⟨z, rfl⟩ := (twoGeneratorComplex R).moduleCatKerHomologyClass_surjective
    (ChainComplex.next _ 4) h
  have hz : z = ((z : (twoGeneratorComplex R).X 4) : R) •
      ⟨(twoGeneratorReducibleMaps a b).δ'Iter 0 4,
        (twoGeneratorReducibleMaps a b).d_δ'Iter 0 4 (4 - 1)⟩ :=
    Subtype.ext (Subtype.ext (by simp))
  rw [hz, map_smul, ← ReducibleMaps.homologyδ'_def]
  exact Submodule.smul_mem _ _
    ((twoGeneratorReducibleMaps a b).homologyδ'_mem_reducedBoundaries 0 4)

/-- **`Î₄ = 0`** for the two-generator model. -/
theorem subsingleton_reducedHomology_twoGeneratorReducibleMaps_four :
    Subsingleton ((twoGeneratorReducibleMaps a b).reducedHomology 4) :=
  Submodule.Quotient.subsingleton_iff.2 <| by
    rw [reducedBoundaries_twoGeneratorReducibleMaps_four_eq_top, Submodule.comap_top]

/-- **`Î` vanishes outside degrees `0` and `4`**, where the model complex is zero. -/
theorem subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_ne {i : ZMod 8}
    (h0 : i ≠ 0) (h4 : i ≠ 4) :
    Subsingleton ((twoGeneratorReducibleMaps a b).reducedHomology i) := by
  have : Subsingleton (twoGeneratorSubmodule R i) :=
    Submodule.subsingleton_iff_eq_bot.2 (twoGeneratorSubmodule_eq_bot R h0 h4)
  have : Subsingleton ((twoGeneratorComplex R).homology i) :=
    (ModuleCat.isZero_iff_subsingleton.1 ((twoGeneratorComplex R).isZero_homology_of_injective_d
      (ChainComplex.next _ i) (Function.injective_of_subsingleton _)))
  have : Subsingleton ((twoGeneratorReducibleMaps a b).reducedCycles i) := inferInstance
  exact Submodule.Quotient.subsingleton_iff.2 (Subsingleton.elim _ _)

/-- Every homology class in degree `0` lies in `Z(I)`, since the complex vanishes in degree `1`. -/
private lemma mem_reducedCycles_zero (h : (twoGeneratorComplex R).homology 0) :
    h ∈ (twoGeneratorReducibleMaps a b).reducedCycles 0 := by
  rw [(twoGeneratorReducibleMaps a b).reducedCycles_eq_top (by decide) (by decide)]
  exact Submodule.mem_top

/-- The class in `Î₀` of an element of `R = C₀`. -/
private def toReducedHomologyZero : R →ₗ[R] (twoGeneratorReducibleMaps a b).reducedHomology 0 :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict _
    ((twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0) ∘ₗ
      kerOfRing 0 (.inl rfl)) fun _ ↦ mem_reducedCycles_zero a b _

/-- `toReducedHomologyZero` sends `r` to the class of the cycle `r`. -/
private lemma toReducedHomologyZero_apply (r : R) :
    toReducedHomologyZero a b r = Submodule.Quotient.mk
      ⟨(twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0)
        (kerOfRing 0 (.inl rfl) r), mem_reducedCycles_zero a b _⟩ :=
  rfl

/-- `toReducedHomologyZero` sends the underlying element of a cycle `z` to the class of `z`. -/
private lemma toReducedHomologyZero_coe
    (z : LinearMap.ker ((twoGeneratorComplex R).d 0 (0 - 1)).hom)
    (hz : (twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0) z ∈
      (twoGeneratorReducibleMaps a b).reducedCycles 0) :
    toReducedHomologyZero a b ((z : (twoGeneratorComplex R).X 0) : R) =
      Submodule.Quotient.mk
        ⟨(twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0) z, hz⟩ := by
  rw [toReducedHomologyZero_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg
    ((twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0)) (kerOfRing_coe z)))

private lemma toReducedHomologyZero_surjective :
    Function.Surjective (toReducedHomologyZero a b) := by
  intro x
  obtain ⟨⟨h, hh⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := (twoGeneratorComplex R).moduleCatKerHomologyClass_surjective
    (ChainComplex.next _ 0) h
  exact ⟨_, toReducedHomologyZero_coe a b z hh⟩

/-- `r` maps to zero in `Î₀` exactly when the homology class of the cycle `r` lies in `B(I)`. -/
private lemma mem_ker_toReducedHomologyZero_iff (r : R) :
    r ∈ LinearMap.ker (toReducedHomologyZero a b) ↔
      kerOfRing 0 (.inl rfl) r ∈ ((twoGeneratorReducibleMaps a b).reducedBoundaries 0).comap
        ((twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0)) := by
  simp only [LinearMap.mem_ker, toReducedHomologyZero_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply]

/-- The class of `r ∈ C₀` lies in `B(I)` exactly when `r` is a left multiple of `a`. -/
private lemma ker_toReducedHomologyZero :
    LinearMap.ker (toReducedHomologyZero a b) = Ideal.span {a} := by
  ext r
  have hd : LinearMap.range (Submodule.inclusion
      ((twoGeneratorComplex R).range_d_le_ker_d 0 (0 + 1) (0 - 1))) = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext fun ⟨_, y, hy⟩ ↦ Subtype.ext (by simp [← hy]))
  rw [mem_ker_toReducedHomologyZero_iff, ReducibleMaps.comap_reducedBoundaries, hd, sup_bot_eq]
  constructor
  · -- the iterates `νʲ δ'(1)` in degree `0` are left multiples of `a`
    intro h
    have hle : Submodule.span R (Set.range fun k ↦
        (⟨(twoGeneratorReducibleMaps a b).δ'Iter k 0,
          (twoGeneratorReducibleMaps a b).d_δ'Iter k 0 (0 - 1)⟩ :
            LinearMap.ker ((twoGeneratorComplex R).d 0 (0 - 1)).hom)) ≤
        Submodule.comap ((twoGeneratorSubmodule R 0).subtype ∘ₗ Submodule.subtype _)
          (Ideal.span {a}) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦ by
        simpa using coe_twoGeneratorReducibleMaps_δ'Iter_mem_span_singleton a b k)
    have h' := hle h
    rw [Submodule.mem_comap, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.subtype_apply, coe_kerOfRing] at h'
    exact h'
  · -- `s * a` is `s` times the iterate `ν δ'(1) = a`
    rintro hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have hs : kerOfRing 0 (.inl rfl) (s * a) = s •
        ⟨(twoGeneratorReducibleMaps a b).δ'Iter 1 0,
          (twoGeneratorReducibleMaps a b).d_δ'Iter 1 0 (0 - 1)⟩ :=
      Subtype.ext (Subtype.ext ((coe_kerOfRing 0 (.inl rfl) (s * a)).trans (by simp)))
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

/-- **`Î₀ ≅ R ⧸ R a`** for the two-generator model: the class of a cycle `r ∈ C₀ = R` goes to the
class of `r` (`TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquiv_mk`). -/
def twoGeneratorReducedHomologyZeroEquiv :
    (twoGeneratorReducibleMaps a b).reducedHomology 0 ≃ₗ[R] R ⧸ Ideal.span {a} :=
  ((toReducedHomologyZero a b).quotKerEquivOfSurjective
    (toReducedHomologyZero_surjective a b)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_toReducedHomologyZero a b)

/-- `TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquiv` sends the class of a cycle
`z ∈ C₀ = R` to the class of `z` in `R ⧸ R a`. It is not `@[simp]`: the differential in the type
of `z` is itself simplified to zero. -/
theorem twoGeneratorReducedHomologyZeroEquiv_mk
    (z : LinearMap.ker ((twoGeneratorComplex R).d 0 (0 - 1)).hom)
    (hz : (twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0) z ∈
      (twoGeneratorReducibleMaps a b).reducedCycles 0) :
    twoGeneratorReducedHomologyZeroEquiv a b (Submodule.Quotient.mk
        ⟨(twoGeneratorComplex R).moduleCatKerHomologyClass (ChainComplex.next _ 0) z, hz⟩) =
      Submodule.Quotient.mk ((z : (twoGeneratorComplex R).X 0) : R) := by
  have h' : ((toReducedHomologyZero a b).quotKerEquivOfSurjective
      (toReducedHomologyZero_surjective a b)).symm
        (toReducedHomologyZero a b ((z : (twoGeneratorComplex R).X 0) : R)) =
      Submodule.Quotient.mk ((z : (twoGeneratorComplex R).X 0) : R) := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [twoGeneratorReducedHomologyZeroEquiv, LinearEquiv.trans_apply,
    ← toReducedHomologyZero_coe a b z hz, h', Submodule.quotEquivOfEq_mk]

/-- **`Î = 0` when `a` is a unit**, in every degree: in degree `0` this is `R a = R`. -/
theorem subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_isUnit (ha : IsUnit a)
    (i : ZMod 8) : Subsingleton ((twoGeneratorReducibleMaps a b).reducedHomology i) := by
  by_cases h4 : i = 4
  · subst h4
    exact subsingleton_reducedHomology_twoGeneratorReducibleMaps_four a b
  by_cases h0 : i = 0
  · subst h0
    have : Subsingleton (R ⧸ Ideal.span {a}) := Submodule.Quotient.subsingleton_iff.2 <|
      (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton'.2 ⟨_, ha.unit.inv_mul⟩)
    exact (twoGeneratorReducedHomologyZeroEquiv a b).toEquiv.subsingleton
  · exact subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_ne a b h0 h4

/-- **The two-generator model with Frøyshov's value `a = ±8`, after inverting `2`**: for `a = ±8`
and `2` a unit, `Î = 0` in every degree. -/
theorem
    subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_eq_eight_or_eq_neg_eight_of_isUnit_two
    (ha : a = 8 ∨ a = -8) (h2 : IsUnit (2 : R)) (i : ZMod 8) :
    Subsingleton ((twoGeneratorReducibleMaps a b).reducedHomology i) := by
  have h8 : IsUnit (8 : R) := by simpa [show (2 : R) ^ 3 = 8 by norm_num] using h2.pow 3
  exact subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_isUnit a b
    (by rcases ha with rfl | rfl; exacts [h8, h8.neg]) i

end Ring

/-! ### The normalization `v = ν / 2` -/

/-- **The two-generator model with Frøyshov's value `a = ±8`, with Scaduto's normalization**: for
`a = ±8` over a commutative ring in which `2` is invertible, the subquotient defined by the
iterates of `v = ν / 2`, which is `±4` from degree `4` to degree `0`, vanishes in every degree. -/
theorem subsingleton_reducedHomology_half_twoGeneratorReducibleMaps_of_eq_eight_or_eq_neg_eight
    {R : Type*} [CommRing R] [Invertible (2 : R)] (a b : R) (ha : a = 8 ∨ a = -8) (i : ZMod 8) :
    Subsingleton ((twoGeneratorReducibleMaps a b).half.reducedHomology i) :=
  have :=
    subsingleton_reducedHomology_twoGeneratorReducibleMaps_of_eq_eight_or_eq_neg_eight_of_isUnit_two
      a b ha (isUnit_of_invertible 2) i
  ((twoGeneratorReducibleMaps a b).reducedHomologyHalfEquiv i).symm.toEquiv.subsingleton

/-! ### Integral coefficients -/

/-- **`Î₀ ≅ ZMod |a|`** for the integral two-generator model, as abelian groups. -/
def twoGeneratorReducedHomologyZeroEquivZMod (a b : ℤ) :
    (twoGeneratorReducibleMaps a b).reducedHomology 0 ≃+ ZMod a.natAbs :=
  AddEquiv.trans (twoGeneratorReducedHomologyZeroEquiv a b : _ ≃+ ℤ ⧸ Ideal.span {a})
    (Int.quotientSpanEquivZMod a).toAddEquiv

/-- `TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquivZMod` sends the class of a cycle
`z ∈ C₀ = ℤ` to `z` modulo `|a|`. The statement passes the module structure of `Z(I)` to
`Submodule.Quotient.mk` explicitly: over `ℤ`, instance search would find `AddCommGroup.toIntModule`
instead, which is not definitionally the structure `Î₀` is a quotient for. -/
theorem twoGeneratorReducedHomologyZeroEquivZMod_mk (a b : ℤ)
    (z : LinearMap.ker ((twoGeneratorComplex ℤ).d 0 (0 - 1)).hom)
    (hz : (twoGeneratorComplex ℤ).moduleCatKerHomologyClass (ChainComplex.next _ 0) z ∈
      (twoGeneratorReducibleMaps a b).reducedCycles 0) :
    twoGeneratorReducedHomologyZeroEquivZMod a b (@Submodule.Quotient.mk _ _ _ _
        ((twoGeneratorReducibleMaps a b).reducedCycles 0).module _
        ⟨(twoGeneratorComplex ℤ).moduleCatKerHomologyClass (ChainComplex.next _ 0) z, hz⟩) =
      (((z : (twoGeneratorComplex ℤ).X 0) : ℤ) : ZMod a.natAbs) := by
  rw [twoGeneratorReducedHomologyZeroEquivZMod, AddEquiv.trans_apply,
    AddEquiv.coe_toAddEquiv, twoGeneratorReducedHomologyZeroEquiv_mk]
  exact DFunLike.congr_fun (Int.quotientSpanEquivZMod_comp_Quotient_mk a) _

/-- **The integral reduced homology of the two-generator model with Frøyshov's value `a = ±8`**:
`Î₀ ≅ ZMod 8` as abelian groups. -/
def twoGeneratorReducedHomologyZeroEquivZModEight (a b : ℤ) (ha : a = 8 ∨ a = -8) :
    (twoGeneratorReducibleMaps a b).reducedHomology 0 ≃+ ZMod 8 :=
  (twoGeneratorReducedHomologyZeroEquivZMod a b).trans
    (ZMod.ringEquivCongr (by rcases ha with rfl | rfl <;> rfl)).toAddEquiv

/-- `TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquivZModEight` sends the class of a cycle
`z ∈ C₀ = ℤ` to `z` modulo `8`. As in
`TauCeti.Instanton.twoGeneratorReducedHomologyZeroEquivZMod_mk`, the module structure of `Z(I)` is
passed explicitly. -/
theorem twoGeneratorReducedHomologyZeroEquivZModEight_mk (a b : ℤ) (ha : a = 8 ∨ a = -8)
    (z : LinearMap.ker ((twoGeneratorComplex ℤ).d 0 (0 - 1)).hom)
    (hz : (twoGeneratorComplex ℤ).moduleCatKerHomologyClass (ChainComplex.next _ 0) z ∈
      (twoGeneratorReducibleMaps a b).reducedCycles 0) :
    twoGeneratorReducedHomologyZeroEquivZModEight a b ha (@Submodule.Quotient.mk _ _ _ _
        ((twoGeneratorReducibleMaps a b).reducedCycles 0).module _
        ⟨(twoGeneratorComplex ℤ).moduleCatKerHomologyClass (ChainComplex.next _ 0) z, hz⟩) =
      (((z : (twoGeneratorComplex ℤ).X 0) : ℤ) : ZMod 8) := by
  rw [twoGeneratorReducedHomologyZeroEquivZModEight, AddEquiv.trans_apply,
    twoGeneratorReducedHomologyZeroEquivZMod_mk]
  exact ZMod.ringEquivCongr_intCast _ _

end TauCeti.Instanton
