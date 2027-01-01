/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Algebra.Homology.MixedComplex.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero

/-!
# Flat base change fails for negative cyclic and periodic cyclic homology

Let `k` be a nonzero commutative ring and `M` the mixed complex with `M_n = k` for every `n : ℤ` and
`b = B = 0`. The polynomial ring `k[t]` is free as a `k`-module, but the base change maps

`k[t] ⊗ HC⁻_0(M) → HC⁻_0(k[t] ⊗ M)` and `k[t] ⊗ HP_0(M) → HP_0(k[t] ⊗ M)`

are not surjective. Indeed `HC⁻_0(M) = ∏_{i ≥ 0} k`, and the first map is
`k[t] ⊗ ∏ k → ∏ k[t]`. The family `(t ^ i)_i` is not in its image, because the degrees of the
coefficients of an element of the image are bounded. So in
`TauCeti.MixedComplex.negativeCyclicHomologyBaseChange_bijective` and
`TauCeti.MixedComplex.periodicCyclicHomologyBaseChange_bijective` the hypothesis that the
algebra is a finitely generated module cannot be dropped.

## Main results

* `TauCeti.Examples.MixedComplex.not_surjective_negativeCyclicHomologyBaseChange`,
  `TauCeti.Examples.MixedComplex.not_surjective_periodicCyclicHomologyBaseChange`: the base change
  maps along `k → k[t]` are not surjective for `M`.
-/

public section

open CategoryTheory Limits TensorProduct Polynomial

namespace TauCeti.Examples.MixedComplex

universe u

variable (k : Type u) [CommRing k]

/-- The mixed complex with `k` in every degree and `b = B = 0`. -/
noncomputable def constMixedComplex : TauCeti.MixedComplex (ModuleCat.{u} k) :=
  (TauCeti.MixedComplex.ofComplex _).obj { X := fun _ ↦ ModuleCat.of k k, d := fun _ _ ↦ 0 }

/-- Extension of scalars along `k → k[t]`. -/
private noncomputable abbrev ext : ModuleCat.{u} k ⥤ ModuleCat.{u} k[X] :=
  ModuleCat.extendScalars (algebraMap k k[X])

/-- The identification of `k[t] ⊗ k` with `k[t]`. -/
private noncomputable def toPolynomial :
    (ext k).obj (ModuleCat.of k k) ≃ₗ[k[X]] k[X] :=
  (ModuleCat.extendScalarsAlgebraMapIso (S := k[X]) (ModuleCat.of k k)).toLinearEquiv ≪≫ₗ
    AlgebraTensorModule.rid k k[X] k[X]

variable {k}

/-- The coefficients in `k[t]` of an element of `k[t] ⊗ P` with respect to a family of linear forms
on `P` have bounded degree. -/
private lemma exists_natDegree_toPolynomial_map_le {P : ModuleCat.{u} k}
    (f : ℕ → (P ⟶ ModuleCat.of k k)) (x : (ext k).obj P) :
    ∃ N, ∀ i, (toPolynomial k ((ext k).map (f i) x)).natDegree ≤ N := by
  have h (i) : toPolynomial k ((ext k).map (f i) x) = AlgebraTensorModule.rid k k[X] k[X]
      ((f i).hom.baseChange k[X] ((ModuleCat.extendScalarsAlgebraMapIso P).hom x)) := by
    rw [toPolynomial, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
      ModuleCat.baseChange_extendScalarsAlgebraMapIso_hom_apply]
  simp only [h]
  induction (ModuleCat.extendScalarsAlgebraMapIso (S := k[X]) P).hom x using
    TensorProduct.inductionOn with
  | tmul s p => exact ⟨s.natDegree, fun i ↦ by simpa using natDegree_smul_le _ s⟩
  | add x y hx hy =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hx hy
    exact ⟨max a b, fun i ↦ by
      rw [map_add, map_add]
      exact (natDegree_add_le _ _).trans (max_le_max (ha i) (hb i))⟩

/-- The comparison map `k[t] ⊗ CC⁻_0(M) → CC⁻_0(k[t] ⊗ M)` is not surjective: the family
`(t ^ i)_i` is not in its image. -/
private lemma not_surjective_mapNegativeCyclic_f [Nontrivial k] :
    ¬ Function.Surjective (((ext k).mapNegativeCyclic (constMixedComplex k)).f 0) := by
  intro h
  obtain ⟨y, hy⟩ := ((ext k).mapMixedComplex.obj (constMixedComplex k)).exists_negativeCyclicπ_eq
    (n := 0) fun i ↦ (toPolynomial k).symm (X ^ i)
  obtain ⟨x, rfl⟩ := h y
  obtain ⟨N, hN⟩ := exists_natDegree_toPolynomial_map_le
    (fun i ↦ (constMixedComplex k).negativeCyclicπ 0 i) x
  have h₁ := hN (N + 1)
  have h₂ : (ext k).map ((constMixedComplex k).negativeCyclicπ 0 (N + 1)) x =
      (toPolynomial k).symm (X ^ (N + 1)) :=
    (ConcreteCategory.congr_hom ((ext k).mapNegativeCyclic_f_π (constMixedComplex k) 0 (N + 1))
      x).symm.trans (hy (N + 1))
  have h₃ := (congrArg (fun z ↦ (toPolynomial k z).natDegree) h₂).symm.trans_le h₁
  rw [LinearEquiv.apply_symm_apply, natDegree_X_pow] at h₃
  omega

-- In the next two lemmas the operators of `(ext k).mapMixedComplex.obj _` are the images of those
-- of `constMixedComplex k`, which are zero, by definition.
private lemma mapMixedComplex_constMixedComplex_d (i j : ℤ) :
    ((ext k).mapMixedComplex.obj (constMixedComplex k)).complex.d i j = 0 :=
  (ext k).map_zero _ _

private lemma mapMixedComplex_constMixedComplex_B (i j : ℤ) :
    ((ext k).mapMixedComplex.obj (constMixedComplex k)).B i j = 0 :=
  (ext k).map_zero _ _

variable (k)

/-- The base change map `k[t] ⊗ HC⁻_0(M) → HC⁻_0(k[t] ⊗ M)` is not surjective for the mixed complex
`M` with `k` in every degree and zero operators, although `k[t]` is a free `k`-module. -/
theorem not_surjective_negativeCyclicHomologyBaseChange [Nontrivial k] :
    ¬ Function.Surjective ((constMixedComplex k).negativeCyclicHomologyBaseChange k[X] 0) := by
  have hd (i j : ℤ) :
      ((ext k).mapMixedComplex.obj (constMixedComplex k)).negativeCyclic.d i j = 0 :=
    ((ext k).mapMixedComplex.obj (constMixedComplex k)).negativeCyclic_d_eq_zero
      mapMixedComplex_constMixedComplex_d mapMixedComplex_constMixedComplex_B i j
  intro h
  rw [TauCeti.MixedComplex.negativeCyclicHomologyBaseChange_def, LinearMap.coe_comp] at h
  exact not_surjective_mapNegativeCyclic_f <|
    HomologicalComplex.surjective_f_of_surjective_homologyMap rfl rfl
      ((ext k).mapNegativeCyclic (constMixedComplex k)) (hd _ _) (hd _ _) h.of_comp

/-- The base change map `k[t] ⊗ HP_0(M) → HP_0(k[t] ⊗ M)` is not surjective for the mixed complex
`M` with `k` in every degree and zero operators, although `k[t]` is a free `k`-module. -/
theorem not_surjective_periodicCyclicHomologyBaseChange [Nontrivial k] :
    ¬ Function.Surjective
      (TauCeti.MixedComplex.periodicCyclicHomologyBaseChange.{u, u, u}
        (constMixedComplex k) k[X] 0) := by
  have hd (i j : ℤ) :
      ((ext k).mapMixedComplex.obj (constMixedComplex k)).periodicCyclic.d i j = 0 :=
    ((ext k).mapMixedComplex.obj (constMixedComplex k)).periodicCyclic_d_eq_zero
      mapMixedComplex_constMixedComplex_d mapMixedComplex_constMixedComplex_B i j
  intro h
  rw [TauCeti.MixedComplex.periodicCyclicHomologyBaseChange_def, LinearMap.coe_comp] at h
  have : Epi (((ext k).mapPeriodicCyclic (constMixedComplex k)).f 0) :=
    (ModuleCat.epi_iff_surjective _).2 <|
      HomologicalComplex.surjective_f_of_surjective_homologyMap rfl rfl
        ((ext k).mapPeriodicCyclic (constMixedComplex k)) (hd _ _) (hd _ _) h.of_comp
  exact not_surjective_mapNegativeCyclic_f <| (ModuleCat.epi_iff_surjective _).1 <|
    (ext k).epi_mapNegativeCyclic_f_of_epi_mapPeriodicCyclic_f (constMixedComplex k) 0

end TauCeti.Examples.MixedComplex
