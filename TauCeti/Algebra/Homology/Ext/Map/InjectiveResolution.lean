/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import TauCeti.Algebra.Homology.Ext.Map.AcyclicResolution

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

omit [HasExt C] in
/-- The degree-zero cocycle `R.ι.f 0` of the cochain complex `Hom(Y, R)`, as a morphism
`Y ⟶ R` of complexes in the homotopy category, is the augmentation `R.ι'`. -/
private lemma equivHomShift_symm_fromSingleMk_ι :
    Cocycle.equivHomShift.symm (Cocycle.fromSingleMk
      (R.ι.f 0 ≫ (R.cochainComplexXIso (0 : ℕ) 0 rfl).inv) (zero_add _) ((1 : ℕ) : ℤ) (by simp)
        (by rw [R.cochainComplex_d _ _ 0 1 rfl rfl]
            simp [reassoc_of% R.ι_f_zero_comp_complex_d])) =
      ShiftedHom.mk₀ ((0 : ℕ) : ℤ) Nat.cast_zero R.ι' := by
  apply Cocycle.equivHomShift.injective
  rw [AddEquiv.apply_symm_apply]
  ext p q hpq
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = 0 := by lia
    simp [Cocycle.equivHomShift_apply, ShiftedHom.mk₀, Cochain.fromSingleMk_v, ι'_f_zero,
      Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero _), shiftFunctorZero'_eq_shiftFunctorZero,
      shiftFunctorZero_inv_app_f]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_src _ _

/-- The class of the augmentation `Y ⟶ R⁰` of an injective resolution `R` of `Y`, a cocycle of
degree zero, is the identity of `Y` in `Ext⁰(Y, Y)`. -/
lemma extMk_ι_f_zero :
    R.extMk (R.ι.f 0) 1 rfl R.ι_f_zero_comp_complex_d = Ext.mk₀ (𝟙 Y) := by
  have := HasDerivedCategory.standard C
  ext
  rw [extMk_hom, Ext.mk₀_hom, equivHomShift_symm_fromSingleMk_ι, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  simp

/-- The extension class of the `n`-th truncation `Y ⟶ R⁰ ⟶ ⋯ ⟶ Rⁿ ⟶ Zⁿ⁺¹` of an injective resolution
is Mathlib's class of the inclusion of the cocycles `Zⁿ⁺¹ ⟶ Rⁿ⁺¹`, up to the sign
`(-1)^((n + 1)(n + 2)/2)`. -/
private lemma resolutionExtClass_eq (n : ℕ) :
    R.cocomplex.resolutionExtClass (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀
      R.cocomplex_exactAt_succ n =
      R.extMk ((((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow • R.cocomplex.iCycles (n + 1))
        (n + 2) rfl (by simp) := by
  induction n with
  | zero =>
    have h := R.extClass_comp_extMk
      (R.cocomplex.shortExact_resolution_zero (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀
        R.cocomplex_exactAt_succ) (R.ι.f 0) (𝟙 _) (Category.comp_id _) 1 rfl
      ((1 : ℤ).negOnePow • R.cocomplex.iCycles 1) (by simp) 2 rfl
    rw [extMk_ι_f_zero] at h
    rw [resolutionExtClass_zero]
    exact (Ext.comp_mk₀_id _).symm.trans h
  | succ n ih =>
    have h := R.extClass_comp_extMk (R.cocomplex.shortExact_resolution_succ
        R.cocomplex_exactAt_succ n)
      ((((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow • R.cocomplex.iCycles (n + 1))
      ((((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow • 𝟙 _) (by simp) (n + 2) rfl
      ((((n + 2) * (n + 3) / 2 : ℕ) : ℤ).negOnePow • R.cocomplex.iCycles (n + 2)) (by
        have h₂ : ((n : ℤ) + 2 + n).negOnePow = 1 :=
          Int.negOnePow_even _ ⟨n + 1, by ring⟩
        have hs : (((n + 2) * (n + 3) / 2 : ℕ) : ℤ).negOnePow =
            (n : ℤ).negOnePow * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow := by
          have hn : (n + 2) * (n + 3) / 2 = (n + 1) * (n + 2) / 2 + (n + 2) := by
            have h : (n + 2) * (n + 3) = (n + 1) * (n + 2) + (n + 2) * 2 := by ring
            rw [h, Nat.add_mul_div_right _ _ (by decide)]
          rw [hn, Nat.cast_add, Int.negOnePow_add]
          have htwo : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even _ ⟨1, rfl⟩
          simp [Int.negOnePow_add, htwo, mul_comm]
        rw [hs]
        simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
          Category.id_comp, HomologicalComplex.toCycles_i, Nat.cast_add, Nat.cast_ofNat]
        rw [← mul_assoc, ← Int.negOnePow_add, h₂, one_mul]) (n + 3) rfl
    rw [resolutionExtClass_succ, ih]
    exact h

/-- Equal cocycles have equal classes; this transports the cocycle condition along the
equality, so that it can be used where rewriting the cocycle would not type-check. -/
private lemma extMk_congr {X : C} {n : ℕ} {f g : X ⟶ R.cocomplex.X n} (h : f = g) (m : ℕ)
    (hm : n + 1 = m) (hf : f ≫ R.cocomplex.d n m = 0) :
    R.extMk f m hm hf = R.extMk g m hm (h ▸ hf) := by
  subst h
  rfl

/-- The class `CochainComplex.extMk` of a cocycle of an injective resolution is Mathlib's class of
the same cocycle multiplied by the sign `(-1)^(n(n + 1)/2)`. -/
lemma cochainComplex_extMk_eq {X : C} {n : ℕ} (f : X ⟶ R.cocomplex.X n)
    (hf : f ≫ R.cocomplex.d n (n + 1) = 0) :
    R.cocomplex.extMk (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ f hf =
      R.extMk (((n * (n + 1) / 2 : ℕ) : ℤ).negOnePow • f) (n + 1) rfl (by simp [hf]) := by
  cases n with
  | zero =>
    rw [CochainComplex.extMk_of_deg_zero,
      R.extMk_congr (show ((0 * (0 + 1) / 2 : ℕ) : ℤ).negOnePow • f =
          R.exact₀.lift f hf ≫ R.ι.f 0 by
        rw [R.exact₀.lift_f]; simp),
      ← R.mk₀_comp_extMk (R.ι.f 0) 1 rfl R.ι_f_zero_comp_complex_d, extMk_ι_f_zero,
      Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (Category.comp_id _).symm
  | succ n =>
    rw [CochainComplex.extMk_of_deg_succ, resolutionExtClass_eq, R.mk₀_comp_extMk]
    exact R.extMk_congr (by rw [Linear.comp_units_smul, HomologicalComplex.liftCycles_i]) _ _ _

/-- The class of a cocycle, written as the class `CochainComplex.extMk` computed from the
truncated resolution, up to the sign `(-1)^(n(n + 1)/2)`. -/
private lemma extMk_eq_cochainComplex_extMk {X : C} {n : ℕ} (f : X ⟶ R.cocomplex.X n)
    (hf : f ≫ R.cocomplex.d n (n + 1) = 0) :
    R.extMk f (n + 1) rfl hf =
      R.cocomplex.extMk (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ
        (((n * (n + 1) / 2 : ℕ) : ℤ).negOnePow • f) (by simp [hf]) := by
  rw [cochainComplex_extMk_eq]
  exact R.extMk_congr (by rw [smul_smul, Int.units_mul_self, one_smul]) _ _ _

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
  rw [extMk_eq_cochainComplex_extMk, CochainComplex.mapExactFunctor_extMk G R.cocomplex
    (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ
    (CochainComplex.map_augmentation_comp_d G R.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact G R.exact₀)
    (CochainComplex.map_exactAt_succ G R.cocomplex_exactAt_succ)]
  refine (Ext.comp_mk₀_id _).symm.trans ?_
  rw [CochainComplex.extMk_comp_mk₀ _ _ _ _ (R'.ι.f 0) R'.ι_f_zero_comp_complex_d R'.exact₀
      R'.cocomplex_exactAt_succ (ψ := φ) (by rw [hφ, Category.id_comp]),
    cochainComplex_extMk_eq]
  exact R'.extMk_congr (by
    rw [Functor.map_units_smul, Linear.units_smul_comp, smul_smul, Int.units_mul_self,
      one_smul]) _ _ _

end CategoryTheory.InjectiveResolution
