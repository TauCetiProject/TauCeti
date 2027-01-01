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

/-!
# Linear Hom complexes out of finitely presented complexes commute with localization

Let `A` be a commutative ring, `U` a submonoid of `A` and `u : J ⟶ J'` a chain map of cochain
complexes of `A`-modules which is a localization at `U` in every degree. For a cochain complex
`P` of finitely presented modules which is bounded above, and `J` bounded below, postcomposition
with `u` is a localization at `U` on the linear Hom complexes `Hom^•(P, J) ⟶ Hom^•(P, J')`, in
every degree (`TauCeti.isLocalizedModule_linearHomComplexPostcomp_f`) and hence on cohomology
(`TauCeti.isLocalizedModule_homologyMap_linearHomComplexPostcomp`).

In degree `m` a cochain from `P` to `J` has one component `P.X p ⟶ J.X (p + m)` for each `p`, and
only the finitely many `p` in `[a - m, b]` contribute when `P` lies in degrees `≤ b` and `J` in
degrees `≥ a`. Each component is a linear map out of a finitely presented module, for which
postcomposition with a localization is a localization
(`Module.FinitePresentation.exists_lift_of_isLocalizedModule`,
`Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule`); the denominators of the finitely
many components are multiplied together.

This is the chain-level input for the computation of `Hom_{D(A)}(K, L)` after localization, for `K`
pseudo-coherent and `L` bounded below.
-/

public section

open CategoryTheory Limits CochainComplex.HomComplex

namespace TauCeti

variable {A : Type*} [CommRing A] (U : Submonoid A)

section

variable {P J J' : CochainComplex (ModuleCat A) ℤ} (u : J ⟶ J')

/-- A component of a cochain out of `P.X p` into a complex `J` in degrees `≥ a` vanishes unless
`p` lies in the window `[a - m, b]`, when `P` lies in degrees `≤ b`. -/
private lemma isZero_or_isZero_of_notMem_Icc (a b m : ℤ) [P.IsStrictlyLE b] [J.IsStrictlyGE a]
    {p q : ℤ} (hpq : p + m = q) (hp : p ∉ Finset.Icc (a - m) b) :
    IsZero (P.X p) ∨ IsZero (J.X q) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
  rcases hp with hp | hp
  · exact .inr (J.isZero_of_isStrictlyGE a q (by lia))
  · exact .inl (P.isZero_of_isStrictlyLE b p hp)

/-- The target of a localization of a zero module is zero. -/
private lemma isZero_of_isLocalizedModule {M N : ModuleCat A} (f : M ⟶ N)
    [IsLocalizedModule U f.hom] (hM : IsZero M) : IsZero N := by
  have := ModuleCat.isZero_iff_subsingleton.1 hM
  exact ModuleCat.isZero_iff_subsingleton.2 (IsLocalizedModule.subsingleton_of_subsingleton U f.hom)

/-- If multiplication by `s` is invertible on every term of `K`, then it is invertible on the
cochains from `P` to `K` of every degree. -/
private lemma isUnit_algebraMap_linearHomComplex_X {K : CochainComplex (ModuleCat A) ℤ} (s : A)
    (hs : ∀ q, IsUnit (algebraMap A (Module.End A (K.X q)) s)) (m : ℤ) :
    IsUnit (algebraMap A (Module.End A ((CochainComplex.linearHomComplex A P K).X m)) s) := by
  refine (Module.End.isUnit_iff _).2 ⟨fun z z' hzz' ↦ ?_, fun z ↦ ?_⟩
  · -- Injectivity, degreewise.
    change s • (z : Cochain P K m) = s • (z' : Cochain P K m) at hzz'
    refine Cochain.ext _ _ fun p q hpq ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ((Module.End.isUnit_iff _).1 (hs q)).1 ?_)
    have := congr((Cochain.v $hzz' p q hpq).hom x)
    rw [Cochain.smul_v, Cochain.smul_v, ModuleCat.hom_smul, ModuleCat.hom_smul] at this
    exact this
  · -- Surjectivity: compose with the inverse of `s` in every degree.
    let inv (q : ℤ) : K.X q ⟶ K.X q := ModuleCat.ofHom (hs q).unit.inv
    refine ⟨Cochain.mk fun p q hpq ↦ z.v p q hpq ≫ inv q, ?_⟩
    refine Cochain.ext _ _ fun p q hpq ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change ((s • (Cochain.mk fun p q hpq ↦ z.v p q hpq ≫ inv q : Cochain P K m)).v p q
      hpq).hom x = (z.v p q hpq).hom x
    simp only [Cochain.smul_v, Cochain.mk_v, ModuleCat.hom_smul,
      LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply, inv, ModuleCat.hom_ofHom]
    exact Module.End.isUnit_apply_inv_apply_of_isUnit (hs q) _

/-- **Linear Hom complexes out of finitely presented complexes commute with localization.** Let
`u : J ⟶ J'` be a localization at `U` in every degree, let `P` be a cochain complex of finitely
presented modules in degrees `≤ b`, and `J` a complex in degrees `≥ a`. In every degree `m`,
postcomposition with `u` is a localization at `U` from the cochains `P ⟶ J` of degree `m` to the
cochains `P ⟶ J'` of degree `m`. -/
theorem isLocalizedModule_linearHomComplexPostcomp_f (hu : ∀ q, IsLocalizedModule U (u.f q).hom)
    (a b : ℤ) [P.IsStrictlyLE b] [J.IsStrictlyGE a]
    [∀ p, Module.FinitePresentation A (P.X p)] (m : ℤ) :
    IsLocalizedModule U ((linearHomComplexPostcomp A P u).f m).hom := by
  classical
  set W := Finset.Icc (a - m) b
  -- Outside the window `W`, components of cochains into `J` and into `J'` vanish.
  have hzero {p q : ℤ} (hpq : p + m = q) (hp : p ∉ W) :
      IsZero (P.X p) ∨ IsZero (J'.X q) :=
    (isZero_or_isZero_of_notMem_Icc (P := P) (J := J) a b m hpq hp).imp_right
      (isZero_of_isLocalizedModule U (u.f q))
  have hpost (z : Cochain P J m) (p q : ℤ) (hpq : p + m = q) :
      (((linearHomComplexPostcomp A P u).f m).hom z : Cochain P J' m).v p q hpq =
        z.v p q hpq ≫ u.f q :=
    linearHomComplexPostcomp_f_apply_v P u m z p q hpq
  refine ⟨fun s ↦ isUnit_algebraMap_linearHomComplex_X (s : A) (fun q ↦ (hu q).map_units s) m,
    fun z' ↦ ?_, fun {x₁ x₂} hx ↦ ?_⟩
  · -- A cochain into `J'` is, up to an element of `U`, the image of a cochain into `J`.
    choose g s hg using fun (p q : ℤ) (hpq : p + m = q) ↦
      Module.FinitePresentation.exists_lift_of_isLocalizedModule U (u.f q).hom (z'.v p q hpq).hom
    let t (p : ℤ) : U := s p (p + m) rfl
    let c (p : ℤ) : A := ∏ p' ∈ W.erase p, (t p' : A)
    refine ⟨⟨Cochain.mk fun p q hpq ↦ ModuleCat.ofHom (c p • g p q hpq), ∏ p ∈ W, t p⟩, ?_⟩
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    change (((∏ p ∈ W, t p : U) : A) • (z' : Cochain P J' m)).v p q hpq = _
    rw [hpost, Cochain.mk_v, Cochain.smul_v]
    by_cases hp : p ∈ W
    · subst hpq
      refine ModuleCat.hom_ext ?_
      rw [ModuleCat.hom_smul, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_smul,
        hg, Submonoid.smul_def, smul_smul, Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ hp]
    · rcases hzero hpq hp with h | h
      · exact h.eq_of_src _ _
      · exact h.eq_of_tgt _ _
  · -- A cochain into `J` with vanishing image is killed by an element of `U`.
    choose e he using fun (p q : ℤ) (hpq : p + m = q) ↦
      Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule U (u.f q).hom (x₁.v p q hpq).hom
        (x₂.v p q hpq).hom (by
          rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← hpost, ← hpost, hx])
    let t (p : ℤ) : U := e p (p + m) rfl
    refine ⟨∏ p ∈ W, t p, Cochain.ext _ _ fun p q hpq ↦ ?_⟩
    change (((∏ p ∈ W, t p : U) : A) • (x₁ : Cochain P J m)).v p q hpq =
      (((∏ p ∈ W, t p : U) : A) • (x₂ : Cochain P J m)).v p q hpq
    rw [Cochain.smul_v, Cochain.smul_v]
    by_cases hp : p ∈ W
    · subst hpq
      refine ModuleCat.hom_ext ?_
      have h := he p (p + m) rfl
      rw [Submonoid.smul_def, Submonoid.smul_def] at h
      rw [ModuleCat.hom_smul, ModuleCat.hom_smul, Submonoid.coe_finsetProd,
        ← Finset.prod_erase_mul _ _ hp, mul_smul, mul_smul, h]
    · rcases isZero_or_isZero_of_notMem_Icc (P := P) (J := J) a b m hpq hp with h | h
      · exact h.eq_of_src _ _
      · exact h.eq_of_tgt _ _

/-- **Cohomology of linear Hom complexes out of finitely presented complexes commutes with
localization.** Let `u : J ⟶ J'` be a localization at `U` in every degree, let `P` be a cochain
complex of finitely presented modules in degrees `≤ b`, and `J` a complex in degrees `≥ a`. Then
postcomposition with `u` induces a localization at `U` on the cohomology of the linear Hom
complexes `Hom^•(P, J) ⟶ Hom^•(P, J')` in every degree. -/
theorem isLocalizedModule_homologyMap_linearHomComplexPostcomp
    (hu : ∀ q, IsLocalizedModule U (u.f q).hom) (a b : ℤ) [P.IsStrictlyLE b] [J.IsStrictlyGE a]
    [∀ p, Module.FinitePresentation A (P.X p)] (n : ℤ) :
    IsLocalizedModule U (HomologicalComplex.homologyMap (linearHomComplexPostcomp A P u) n).hom :=
  HomologicalComplex.isLocalizedModule_homologyMap U _
    (isLocalizedModule_linearHomComplexPostcomp_f U u hu a b) n

end

end TauCeti
