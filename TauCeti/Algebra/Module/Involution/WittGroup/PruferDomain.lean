/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.WittGroup.BaseChange
public import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Localization
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Prod

/-!
# The symmetric Witt group of a Dedekind domain injects into that of its fraction field

Let `R` be a Dedekind domain, or more generally a Prüfer domain, with fraction field `K`. This file
proves that the homomorphism `W(R) → W(K)` of symmetric Witt groups given by extension of scalars is
injective. So an integral form is determined, up to adding metabolic forms, by its extension to `K`.
There is no assumption on the characteristic, and `2` may be zero or a nonunit.

There are two steps. Over a field, a form which becomes metabolic after adding a metabolic form is
itself metabolic. And a form over `R` is metabolic if its extension to `K` is: the intersection of a
Lagrangian with the integral module is a Lagrangian, and is a direct summand because finitely
generated torsion-free modules over `R` are projective. Together they show that the class of a
form over `R` vanishes only if the form itself is metabolic.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isMetabolic_baseChange_iff`: a form over
  `R` is metabolic if and only if its extension to an injective localization, such as `K`, is.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.mk_eq_zero_iff_isMetabolic`: the class of a form
  over `R` vanishes if and only if the form is metabolic.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.baseChange_injective`: the homomorphism
  `W(R) → W(K)` is injective.

## References

* M. Knebusch and W. Scharlau, *Quadratische Formen und quadratische Reziprozitätsgesetze über
  algebraischen Zahlkörpern*, Math. Z. 121 (1971), Lemma 1.4.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Proposition 2.3.1 and the proof of Corollary 2.3.16.
-/

public section

universe u

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [CommRing R] [IsDomain R] [IsPruferDomain R]

namespace NonsingularSymmetricForm

/-- Over a field, a form is metabolic if it becomes metabolic after adding a metabolic form. -/
private theorem IsMetabolic.of_orthogonalSum {K : Type u} [Field K]
    {X A : (trivial K K).NonsingularSymmetricForm} (hA : IsMetabolic A)
    (h : IsMetabolic (X.orthogonalSum A)) : IsMetabolic X := by
  rw [isMetabolic_iff_exists_toBilinForm] at hA h ⊢
  obtain ⟨N, hN⟩ := hA
  obtain ⟨L, hL⟩ := h
  rw [toBilinForm_orthogonalSum] at hL
  exact ⟨_, hL.map_fst_inf_prod A.isSymm_toBilinForm.isRefl hN⟩

/-- A nonsingular symmetric form over a Prüfer domain, for instance a Dedekind domain, is metabolic
if and only if its extension to an injective localization is, for instance to the fraction field. -/
theorem isMetabolic_baseChange_iff (S : Type u) [CommRing S] [Algebra R S] [FaithfulSMul R S]
    (p : Submonoid R) [IsLocalization p S] {X : (trivial R R).NonsingularSymmetricForm} :
    IsMetabolic (X.baseChange S) ↔ IsMetabolic X := by
  rw [isMetabolic_iff_exists_toBilinForm, isMetabolic_iff_exists_toBilinForm,
    toBilinForm_baseChange]
  exact LinearMap.BilinForm.exists_isLagrangian_baseChange_iff S p _

end NonsingularSymmetricForm

namespace SymmetricWittGroup

open NonsingularSymmetricForm

/-- **Stably metabolic forms are metabolic** over a Prüfer domain, for instance over a field or a
Dedekind domain: the class of a form in the symmetric Witt group vanishes if and only if the form is
metabolic. -/
theorem mk_eq_zero_iff_isMetabolic {X : (trivial R R).NonsingularSymmetricForm} :
    mk X = 0 ↔ IsMetabolic X := by
  refine ⟨fun h ↦ ?_, mk_eq_zero_of_isMetabolic⟩
  have h' : mk (X.baseChange (FractionRing R)) = 0 := by rw [← baseChange_mk, h, map_zero]
  obtain ⟨A, hA, hXA⟩ := mk_eq_zero_iff.1 h'
  exact (isMetabolic_baseChange_iff (FractionRing R) (nonZeroDivisors R)).1
    (hA.of_orthogonalSum hXA)

variable (R) in
/-- **The symmetric Witt group of a Dedekind domain injects into that of its fraction field**, in
every characteristic. This holds for every Prüfer domain. -/
theorem baseChange_injective (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    Function.Injective (baseChange R K) := by
  refine (injective_iff_map_eq_zero _).2 (mk_surjective.forall.2 fun X h ↦ ?_)
  rw [baseChange_mk, mk_eq_zero_iff_isMetabolic,
    isMetabolic_baseChange_iff K (nonZeroDivisors R)] at h
  exact mk_eq_zero_of_isMetabolic h

end SymmetricWittGroup

end TauCeti.ModuleWithInvolution
