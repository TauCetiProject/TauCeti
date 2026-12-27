/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Map.AcyclicResolution
public import TauCeti.Algebra.Homology.Ext.InjectiveResolution

/-!
# Exact functors and classes of cocycles of injective resolutions

Let `G : C ⥤ D` be an exact functor between abelian categories, `R` an injective resolution of
`Y : C` and `R'` an injective resolution of `G(Y)`. The complex `G(R)` is a resolution of `G(Y)`,
in general not by injective objects, and there is a chain map `φ : G(R) ⟶ R'` over the identity of
`G(Y)`. Mathlib's `CategoryTheory.InjectiveResolution.extMk` attaches a class in `Extⁿ(X, Y)` to a
cocycle `f : X ⟶ Rⁿ`. This file shows that `G` sends the class of `f` to the class of the cocycle
`G(X) ⟶ G(Rⁿ) ⟶ R'ⁿ`, the composite of `G(f)` and `φ`
(`CategoryTheory.InjectiveResolution.mapExactFunctor_extMk`).

The proof goes through the class `CochainComplex.extMk` of a cocycle of an arbitrary resolution,
built from the extension classes of the truncated resolution, for which the statement is
`CochainComplex.mapExactFunctor_extMk`. On an injective resolution the two classes agree up to a
sign depending only on the degree. In degree zero the comparison rests on
`CategoryTheory.InjectiveResolution.extMk_ι_f_zero`: the class of the augmentation `Y ⟶ R⁰`,
a cocycle of degree zero, is the identity of `Y` in `Ext⁰(Y, Y)`.

The dual statement, for projective resolutions of the first variable, is
`CategoryTheory.ProjectiveResolution.mapExactFunctor_extMk`.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press (1994), §2.2 and §10.7.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex HomComplex

universe w w' v u

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {Y : C}
  (R : InjectiveResolution Y)

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w'} D] (G : C ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Exact functors on classes of cocycles of injective resolutions.** Let `R` be an injective
resolution of `Y`, `R'` an injective resolution of `G(Y)`, for an exact functor `G`, and
`φ : G(R) ⟶ R'` a chain map over the identity of `G(Y)`. Then `G` sends the class in `Extⁿ(X, Y)`
of a cocycle `f : X ⟶ Rⁿ` to the class in `Extⁿ(G(X), G(Y))` of the cocycle
`G(X) ⟶ G(Rⁿ) ⟶ R'ⁿ`, the composite of `G(f)` and `φ`. -/
theorem mapExactFunctor_extMk (R' : InjectiveResolution (G.obj Y))
    (φ : (G.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
    (hφ : G.map (R.ι.f 0) ≫ φ.f 0 = R'.ι.f 0) {X : C} {n : ℕ} (f : X ⟶ R.cocomplex.X n)
    (m : ℕ) (hm : n + 1 = m) (hf : f ≫ R.cocomplex.d n m = 0) :
    (R.extMk f m hm hf).mapExactFunctor G = R'.extMk (G.map f ≫ φ.f n) m hm (by
      rw [Category.assoc, φ.comm, ← Category.assoc, Functor.mapHomologicalComplex_obj_d,
        ← G.map_comp, hf, G.map_zero, zero_comp]) := by
  subst hm
  have : Mono (G.map (R.ι.f 0)) := Functor.map_mono _ _
  have h := R.cocomplex_extMk_eq_negOnePow_smul
    (((n * (n + 1) / 2 : ℕ) : ℤ).negOnePow • f) (by simp [hf])
  simp only [smul_smul, Int.units_mul_self, one_smul] at h
  rw [← h, CochainComplex.mapExactFunctor_extMk G R.cocomplex
    (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ
    (CochainComplex.map_augmentation_comp_d G R.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact G R.exact₀)
    (CochainComplex.map_exactAt_succ G R.cocomplex_exactAt_succ)]
  refine (Ext.comp_mk₀_id _).symm.trans ?_
  rw [CochainComplex.extMk_comp_mk₀ _ _ _ _ (R'.ι.f 0) R'.ι_f_zero_comp_complex_d R'.exact₀
      R'.cocomplex_exactAt_succ (ψ := φ) (by rw [hφ, Category.id_comp]),
    cocomplex_extMk_eq_negOnePow_smul]
  congr 1
  rw [Functor.map_units_smul, Linear.units_smul_comp, smul_smul, Int.units_mul_self, one_smul]

end CategoryTheory.InjectiveResolution
