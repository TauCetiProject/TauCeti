/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.BasicOpen
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.RingTheory.KoszulComplex.SupportedGenerator
import Mathlib.Algebra.Polynomial.Basic
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Tests for the vanishing of `M~` on basic opens

For an object `M` of `D(A)`, the derived restriction of `M~` to the basic open `D(f)` vanishes
exactly when the cohomology of `M` is `f`-power torsion. The checks:

* for `f = 1`, so that `D(f)` is all of `Spec A`, the condition says that `M` is zero;
* for `f = 0`, so that `D(f)` is empty, it holds for every `M`;
* on `Spec k[t]` with `f = t`, the restriction of `k[t]/(tⁿ)` placed in degree `0` vanishes, and
  that of `k[t]` does not;
* the statement applies to the image of `M` under the equivalence `DQCoh.affineEquiv A`;
* the statement for a family `f` supplies the hypothesis under which the shifts of the Koszul object
  of `f` detect vanishing.
-/

noncomputable section

open CategoryTheory Limits DerivedCategory AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.Coherent

universe w w' w'' u

section General

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- For `f = 1` the basic open is all of `Spec A`, and the derived restriction of `M~` to it
vanishes exactly when `M` does. -/
example [HasDerivedCategory.{w''}
      ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv 1)).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero (((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv 1)).ι.derivedRestrict.obj
      ((tilde.functor A).mapDerivedCategory.obj M)) ↔ IsZero M := by
  rw [isZero_derivedRestrict_tilde_basicOpen_iff, isZero_iff_forall_isZero_homologyFunctor_obj]
  refine forall_congr' fun n ↦ ?_
  rw [Submodule.isTorsion'_powers_iff, ModuleCat.isZero_iff_subsingleton,
    subsingleton_iff_forall_eq 0]
  simp

/-- For `f = 0` the basic open is empty, and the derived restriction of every `M~` to it
vanishes. -/
example [HasDerivedCategory.{w''}
      ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv 0)).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero (((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv 0)).ι.derivedRestrict.obj
      ((tilde.functor A).mapDerivedCategory.obj M)) :=
  (isZero_derivedRestrict_tilde_basicOpen_iff 0 M).2 fun _ _ ↦ ⟨⟨0, 1, pow_one 0⟩, zero_smul _ _⟩

/-- The statement applies verbatim to the image of `M` under `DQCoh.affineEquiv A`. -/
example (f : A)
    [HasDerivedCategory.{w''} ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    IsZero (((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv f)).ι.derivedRestrict.obj
        ((DQCoh.affineEquiv A).functor.obj M).obj) ↔
      ∀ n : ℤ, Module.IsTorsion' ((homologyFunctor (ModuleCat.{u} A) n).obj M)
        (Submonoid.powers f) := by
  rw [DQCoh.affineEquiv_functor_obj_obj]
  exact isZero_derivedRestrict_tilde_basicOpen_iff f M

/-- If `M~` vanishes on `D(f₁) ∪ ⋯ ∪ D(f_r)` and every map from a shift of the Koszul object of
`f₁, …, f_r` to `M` is zero, then `M` is zero. -/
example {r : ℕ} (f : Fin r → A)
    [HasDerivedCategory.{w''}
      (⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).toScheme.Modules]
    (M : DerivedCategory (ModuleCat.{u} A))
    (hM : IsZero ((⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).ι.derivedRestrict.obj
      ((tilde.functor A).mapDerivedCategory.obj M)))
    (h : ∀ (n : ℤ) (a : (koszulDerived f)⟦n⟧ ⟶ M), a = 0) : IsZero M :=
  koszulDerived.isZero_of_forall_shift_hom_eq_zero f
    ((isZero_derivedRestrict_tilde_iSup_basicOpen_iff f M).1 hM) h

end General

section Polynomial

variable (k : Type u) [Field k] [HasDerivedCategory.{w} (Spec (.of k[X])).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k[X]))]
  [HasDerivedCategory.{w''}
    ((Spec (.of k[X])).basicOpen ((Scheme.ΓSpecIso (.of k[X])).inv X)).toScheme.Modules]

/-- On `Spec k[t]`, the derived restriction of `k[t]/(tⁿ)` in degree `0` to `D(t)` vanishes: `tⁿ`
kills `k[t]/(tⁿ)`. -/
example (n : ℕ) :
    IsZero (((Spec (.of k[X])).basicOpen ((Scheme.ΓSpecIso (.of k[X])).inv X)).ι.derivedRestrict.obj
      ((tilde.functor (.of k[X])).mapDerivedCategory.obj ((singleFunctor _ 0).obj
        (ModuleCat.of (CommRingCat.of k[X]) (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}))))) := by
  rw [isZero_derivedRestrict_tilde_singleFunctor_basicOpen_iff, Submodule.isTorsion'_powers_iff]
  intro x
  refine ⟨n, ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(X : k[X]) ^ n}) x
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right p _ (Ideal.subset_span rfl))

/-- On `Spec k[t]`, the derived restriction of `k[t]` in degree `0` to `D(t)` does not vanish: no
power of `t` kills `1`. -/
example :
    ¬ IsZero
      (((Spec (.of k[X])).basicOpen ((Scheme.ΓSpecIso (.of k[X])).inv X)).ι.derivedRestrict.obj
      ((tilde.functor (.of k[X])).mapDerivedCategory.obj ((singleFunctor _ 0).obj
        (ModuleCat.of (CommRingCat.of k[X]) k[X])))) := by
  rw [isZero_derivedRestrict_tilde_singleFunctor_basicOpen_iff, Submodule.isTorsion'_powers_iff]
  intro h
  obtain ⟨m, hm⟩ := h (1 : k[X])
  exact pow_ne_zero m X_ne_zero (by rwa [smul_eq_mul, mul_one] at hm)

end Polynomial

end TauCeti.AlgebraicGeometry.Coherent
