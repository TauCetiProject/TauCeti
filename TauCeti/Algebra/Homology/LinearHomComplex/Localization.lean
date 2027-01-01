/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Homology.LinearHomComplex.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Localization
import TauCeti.Algebra.Category.ModuleCat.Localization

/-!
# Linear Hom complexes out of finitely presented complexes commute with localization

Let `A` be a commutative ring, `U` a submonoid of `A` and `u : J ⟶ J'` a chain map of cochain
complexes of `A`-modules which is a localization at `U` in every degree. Let `P` be a cochain
complex of finitely presented modules. Suppose that in degree `m` only finitely many `p` have both
`P.X p` and `J.X (p + m)` nonzero. Then postcomposition with `u` is a localization at `U` on the
degree-`m` terms of the linear Hom complexes `Hom^•(P, J) ⟶ Hom^•(P, J')`
(`TauCeti.isLocalizedModule_linearHomComplexPostcomp_f_of_finite`). If this holds in every
degree, it is a localization on cohomology
(`TauCeti.isLocalizedModule_homologyMap_linearHomComplexPostcomp_of_finite`). This is the case when
`P` is bounded above and `J` bounded below
(`TauCeti.isLocalizedModule_linearHomComplexPostcomp_f`,
`TauCeti.isLocalizedModule_homologyMap_linearHomComplexPostcomp`).

In degree `m` a cochain from `P` to `J` has one component `P.X p ⟶ J.X (p + m)` for each `p`.
Each component is a linear map out of a finitely presented module, for which postcomposition with
a localization is a localization
(`Module.FinitePresentation.exists_lift_of_isLocalizedModule`,
`Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule`); the denominators of the finitely
many nonzero components are multiplied together.

This is the chain-level input for the computation of `Hom_{D(A)}(K, L)` after localization, for `K`
pseudo-coherent and `L` bounded below.
-/

public section

open CategoryTheory Limits CochainComplex.HomComplex

namespace TauCeti

variable {A : Type*} [CommRing A] (U : Submonoid A)

section

variable {P J J' : CochainComplex (ModuleCat A) ℤ} (u : J ⟶ J')

/-- When `P` lies in degrees `≤ b` and `J` in degrees `≥ a`, a component `P.X p ⟶ J.X q` of a
cochain of degree `m` from `P` to `J` has zero source or zero target unless `p` lies in the window
`[a - m, b]`. -/
lemma isZero_or_isZero_of_notMem_Icc (a b m : ℤ) [P.IsStrictlyLE b] [J.IsStrictlyGE a]
    {p q : ℤ} (hpq : p + m = q) (hp : p ∉ Set.Icc (a - m) b) :
    IsZero (P.X p) ∨ IsZero (J.X q) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
  rcases hp with hp | hp
  · exact .inr (J.isZero_of_isStrictlyGE a q (by lia))
  · exact .inl (P.isZero_of_isStrictlyLE b p hp)

/-- When `P` lies in degrees `≤ b` and `J` in degrees `≥ a`, only finitely many `p` have both
`P.X p` and `J.X (p + m)` nonzero. -/
lemma finite_setOf_not_isZero_and_not_isZero (a b m : ℤ) [P.IsStrictlyLE b]
    [J.IsStrictlyGE a] : {p : ℤ | ¬ IsZero (P.X p) ∧ ¬ IsZero (J.X (p + m))}.Finite :=
  (Set.finite_Icc (a - m) b).subset fun p hp ↦ by
    by_contra h
    rcases isZero_or_isZero_of_notMem_Icc (P := P) (J := J) a b m rfl h with h' | h'
    exacts [hp.1 h', hp.2 h']

/-- **Linear Hom complexes out of finitely presented complexes commute with localization.** Let
`u : J ⟶ J'` be a localization at `U` in every degree and let `P` be a cochain complex of finitely
presented modules. If only finitely many `p` have both `P.X p` and `J.X (p + m)` nonzero, then
postcomposition with `u` is a localization at `U` from the cochains `P ⟶ J` of degree `m` to the
cochains `P ⟶ J'` of degree `m`. -/
theorem isLocalizedModule_linearHomComplexPostcomp_f_of_finite
    (hu : ∀ q, IsLocalizedModule U (u.f q).hom) [∀ p, Module.FinitePresentation A (P.X p)]
    (m : ℤ) (hfin : {p : ℤ | ¬ IsZero (P.X p) ∧ ¬ IsZero (J.X (p + m))}.Finite) :
    IsLocalizedModule U ((linearHomComplexPostcomp A P u).f m).hom := by
  classical
  set W := hfin.toFinset
  -- Outside `W`, components of cochains into `J` (and hence into `J'`) vanish.
  have hzero {p q : ℤ} (hpq : p + m = q) (hp : p ∉ W) : IsZero (P.X p) ∨ IsZero (J.X q) := by
    subst hpq
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and_or, not_not, not_not] at hp
    exact hp
  -- The product of denominators over `W` splits off the factor at each `p ∈ W`.
  have hprod (t : ℤ → U) {p : ℤ} (hp : p ∈ W) :
      ((∏ p' ∈ W, t p' : U) : A) = (∏ p' ∈ W.erase p, (t p' : A)) * t p := by
    rw [Submonoid.coe_finsetProd, Finset.prod_erase_mul _ _ hp]
  refine ⟨fun s ↦ isUnit_algebraMap_linearHomComplex_X (s : A) (fun q ↦ (hu q).map_units s) m,
    fun z' ↦ ?_, fun {x₁ x₂} hx ↦ ?_⟩
  · -- A cochain into `J'` is, up to an element of `U`, the image of a cochain into `J`.
    choose g s hg using fun (p q : ℤ) (hpq : p + m = q) ↦
      Module.FinitePresentation.exists_lift_of_isLocalizedModule U (u.f q).hom (z'.v p q hpq).hom
    let t (p : ℤ) : U := s p (p + m) rfl
    let c (p : ℤ) : A := ∏ p' ∈ W.erase p, (t p' : A)
    refine ⟨⟨Cochain.mk fun p q hpq ↦ ModuleCat.ofHom (c p • g p q hpq), ∏ p ∈ W, t p⟩, ?_⟩
    rw [Submonoid.smul_def]
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    rw [Cochain.smul_linearHomComplex_v, linearHomComplexPostcomp_f_apply_v (R := A), Cochain.mk_v]
    by_cases hp : p ∈ W
    · subst hpq
      refine ModuleCat.hom_ext ?_
      simp only [ModuleCat.hom_smul, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_smul]
      rw [hg, Submonoid.smul_def, smul_smul, hprod t hp]
    · exact ((hzero hpq hp).imp_right (ModuleCat.isZero_of_isLocalizedModule U (u.f q))).elim
        (·.eq_of_src _ _) (·.eq_of_tgt _ _)
  · -- A cochain into `J` with vanishing image is killed by an element of `U`.
    choose e he using fun (p q : ℤ) (hpq : p + m = q) ↦
      Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule U (u.f q).hom (x₁.v p q hpq).hom
        (x₂.v p q hpq).hom (by
          rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
            ← linearHomComplexPostcomp_f_apply_v (R := A),
            ← linearHomComplexPostcomp_f_apply_v (R := A), hx])
    let t (p : ℤ) : U := e p (p + m) rfl
    refine ⟨∏ p ∈ W, t p, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def]
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    rw [Cochain.smul_linearHomComplex_v, Cochain.smul_linearHomComplex_v]
    by_cases hp : p ∈ W
    · subst hpq
      refine ModuleCat.hom_ext ?_
      have h := he p (p + m) rfl
      rw [Submonoid.smul_def, Submonoid.smul_def] at h
      simp only [ModuleCat.hom_smul]
      rw [hprod t hp, mul_smul, mul_smul, h]
    · exact (hzero hpq hp).elim (·.eq_of_src _ _) (·.eq_of_tgt _ _)

/-- **Linear Hom complexes out of bounded above finitely presented complexes commute with
localization.** Let `u : J ⟶ J'` be a localization at `U` in every degree, let `P` be a cochain
complex of finitely presented modules in degrees `≤ b`, and `J` a complex in degrees `≥ a`. In every
degree `m`, postcomposition with `u` is a localization at `U` from the cochains `P ⟶ J` of degree
`m` to the cochains `P ⟶ J'` of degree `m`. -/
theorem isLocalizedModule_linearHomComplexPostcomp_f (hu : ∀ q, IsLocalizedModule U (u.f q).hom)
    (a b : ℤ) [P.IsStrictlyLE b] [J.IsStrictlyGE a]
    [∀ p, Module.FinitePresentation A (P.X p)] (m : ℤ) :
    IsLocalizedModule U ((linearHomComplexPostcomp A P u).f m).hom :=
  isLocalizedModule_linearHomComplexPostcomp_f_of_finite U u hu m
    (finite_setOf_not_isZero_and_not_isZero a b m)

/-- **Cohomology of linear Hom complexes out of finitely presented complexes commutes with
localization.** Let `u : J ⟶ J'` be a localization at `U` in every degree and let `P` be a cochain
complex of finitely presented modules. If in every degree `m` only finitely many `p` have both
`P.X p` and `J.X (p + m)` nonzero, then postcomposition with `u` induces a localization at `U` on
the cohomology of the linear Hom complexes `Hom^•(P, J) ⟶ Hom^•(P, J')` in every degree. -/
theorem isLocalizedModule_homologyMap_linearHomComplexPostcomp_of_finite
    (hu : ∀ q, IsLocalizedModule U (u.f q).hom) [∀ p, Module.FinitePresentation A (P.X p)]
    (hfin : ∀ m : ℤ, {p : ℤ | ¬ IsZero (P.X p) ∧ ¬ IsZero (J.X (p + m))}.Finite) (n : ℤ) :
    IsLocalizedModule U (HomologicalComplex.homologyMap (linearHomComplexPostcomp A P u) n).hom :=
  HomologicalComplex.isLocalizedModule_homologyMap U _
    (fun m ↦ isLocalizedModule_linearHomComplexPostcomp_f_of_finite U u hu m (hfin m)) n

/-- **Cohomology of linear Hom complexes out of bounded above finitely presented complexes commutes
with localization.** Let `u : J ⟶ J'` be a localization at `U` in every degree, let `P` be a
cochain complex of finitely presented modules in degrees `≤ b`, and `J` a complex in degrees `≥ a`.
Then postcomposition with `u` induces a localization at `U` on the cohomology of the linear Hom
complexes `Hom^•(P, J) ⟶ Hom^•(P, J')` in every degree. -/
theorem isLocalizedModule_homologyMap_linearHomComplexPostcomp
    (hu : ∀ q, IsLocalizedModule U (u.f q).hom) (a b : ℤ) [P.IsStrictlyLE b] [J.IsStrictlyGE a]
    [∀ p, Module.FinitePresentation A (P.X p)] (n : ℤ) :
    IsLocalizedModule U (HomologicalComplex.homologyMap (linearHomComplexPostcomp A P u) n).hom :=
  isLocalizedModule_homologyMap_linearHomComplexPostcomp_of_finite U u hu
    (fun m ↦ finite_setOf_not_isZero_and_not_isZero a b m) n

end

end TauCeti
