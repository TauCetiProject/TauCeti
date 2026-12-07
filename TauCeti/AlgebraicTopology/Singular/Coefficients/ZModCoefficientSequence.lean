/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.LinearAlgebra.BilinearMap.Lsmul
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.Linear
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Singular homology and the mod-`m` coefficient sequence

The singular homology of a space with coefficients in `ℤ/m` can be formed in two ways: with the
integer module `ℤ/m` as coefficients in `ModuleCat ℤ`, which is how it appears in the coefficient
long exact sequence of `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/m ⟶ 0` (`TauCeti.zmodCoefficientSequence`), or with the ring
`ZMod m` as coefficients in `ModuleCat (ZMod m)`. Restriction of scalars along `ℤ → ZMod m`
preserves coproducts and homology, so the two agree (`TopCat.singularHomologyZModIso`), and
likewise for any ring `k` with `k ≃+* ZMod m` (`TopCat.singularHomologyZModIsoOfRingEquiv`), so
that one vanishes exactly when the other does (`TopCat.isZero_singularHomology_zmod_iff` and
`TopCat.isZero_singularHomology_zmod_iff_of_ringEquiv`).

The first map of the coefficient sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/m ⟶ 0` is multiplication by `m`, so it
induces multiplication by `m` on integral singular homology `Hₙ(X; ℤ)`
(`TopCat.singularHomologyFunctor_map_zmodCoefficientSequence_f_app`), and its second map induces
the reduction `ρ : Hₙ(X; ℤ) ⟶ Hₙ(X; ℤ/m)` (`TopCat.singularHomologyReductionMod`). From the
coefficient long exact sequence for `m ≠ 0` (together with `ρ = id` at `m = 0`):

* a class reduces to zero modulo `m` exactly when it is an `m`-multiple, for every `m : ℕ`
  (`TopCat.ker_singularHomologyReductionMod` and
  `TopCat.singularHomologyReductionMod_apply_eq_zero_iff`);
* for `m ≠ 0`, the reduction is onto in degree `n + 1` exactly when multiplication by `m` is
  injective on `Hₙ(X; ℤ)` (`TopCat.surjective_singularHomologyReductionMod_succ_iff`), and in
  degree one it is always onto (`TopCat.surjective_singularHomologyReductionMod_one`), so that
  `H₁(X; k) = 0` iff multiplication by `m` is onto `H₁(X; ℤ)`
  (`TopCat.subsingleton_singularHomology_one_iff_surjective_zsmul`);
* vanishing of `Hₙ(X; ℤ/m)` makes multiplication by `m` surjective on `Hₙ(X; ℤ)`
  (`TopCat.surjective_lsmul_singularHomology_of_isZero_zmod`), and for `m ≠ 0` vanishing of
  `Hₙ₊₁(X; ℤ/m)` makes multiplication by `m` injective on `Hₙ(X; ℤ)`
  (`TopCat.injective_lsmul_singularHomology_of_isZero_zmod`);
* for `m ≠ 0`, `Hₙ₊₁(X; ℤ/m)` vanishes exactly when multiplication by `m` is surjective on
  `Hₙ₊₁(X; ℤ)` and injective on `Hₙ(X; ℤ)` (`TopCat.isZero_singularHomology_zmod_succ_iff`);
* for every `m : ℕ`, vanishing of `Hₙ(X; ℤ/m)` and `Hₙ₊₁(X; ℤ/m)` makes multiplication by `m`
  bijective on `Hₙ(X; ℤ)` (`TopCat.bijective_zsmul_singularHomology_of_isZero_zmod`).

For nonzero moduli, because surjectivity and injectivity of multiplication by `m` decompose across
factors of `m`, vanishing of `Hₙ(X; ℤ/m)` transfers to every divisor `d ∣ m`
(`TopCat.isZero_singularHomology_zmod_of_dvd`), splits across products
(`TopCat.isZero_singularHomology_zmod_mul_iff`), and holds exactly when `Hₙ(X; ℤ/p)` vanishes for
every prime `p ∣ m` (`TopCat.isZero_singularHomology_zmod_iff_forall_prime`), in every degree
including degree zero.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (change of coefficients) and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u

namespace TopCat

/-! ### Comparison with homology over `ZMod m` -/

/-- **Integral homology with `ℤ/m` coefficients is `ZMod m`-homology**: the singular homology with
coefficients in the integer module `ℤ/m` is the singular homology with coefficients in the ring
`ZMod m`, with its scalars restricted to `ℤ`. -/
def singularHomologyZModIso (X : TopCat.{u}) (m n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X ≅
      (ModuleCat.restrictScalars (algebraMap ℤ (ZMod m))).obj
        (((singularHomologyFunctor (ModuleCat.{u} (ZMod m)) n).obj
          (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m)))).obj X) :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod m)))
    (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod m)
      (ULift.{u} (ZMod m))).symm n).app X

/-- The identification of integral `ℤ/m` homology with `ZMod m`-homology is the inverse of the
identification of `ℤ/m` with the restriction of `ZMod m`, followed by the inverse of the comparison
of restricted `ZMod m`-homology with integral homology. -/
theorem singularHomologyZModIso_hom (X : TopCat.{u}) (m n : ℕ) :
    (X.singularHomologyZModIso m n).hom =
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod m)
            (ULift.{u} (ZMod m))).inv).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod m)))
            (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m))) n).inv.app X :=
  Functor.singularHomologyFunctorIsoOfIso_hom_app _ _ n X

/-- The identification of integral `ℤ/m` homology with `ZMod m`-homology is natural in the space. -/
@[reassoc]
theorem singularHomologyZModIso_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).map f ≫ (Y.singularHomologyZModIso m n).hom =
      (X.singularHomologyZModIso m n).hom ≫
        (ModuleCat.restrictScalars (algebraMap ℤ (ZMod m))).map
          (((singularHomologyFunctor (ModuleCat.{u} (ZMod m)) n).obj
            (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m)))).map f) :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod m)))
    (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod m)
      (ULift.{u} (ZMod m))).symm n).hom.naturality f

/-- The inverse of `TopCat.singularHomologyZModIso` is natural in the space. -/
@[reassoc]
theorem singularHomologyZModIso_inv_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap ℤ (ZMod m))).map
        (((singularHomologyFunctor (ModuleCat.{u} (ZMod m)) n).obj
          (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m)))).map f) ≫
      (Y.singularHomologyZModIso m n).inv =
    (X.singularHomologyZModIso m n).inv ≫
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).map f :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod m)))
    (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod m)
      (ULift.{u} (ZMod m))).symm n).inv.naturality f

/-- Singular homology with coefficients in the integer module `ℤ/m` vanishes exactly when singular
homology with coefficients in the ring `ZMod m` does. -/
theorem isZero_singularHomology_zmod_iff (X : TopCat.{u}) (m n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{u} (ZMod m)) n).obj
        (ModuleCat.of (ZMod m) (ULift.{u} (ZMod m)))).obj X) := by
  rw [Iso.isZero_iff (X.singularHomologyZModIso m n), ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  rfl

/-- **Integral homology with `ℤ/m` coefficients agrees with `k`-homology for `k ≃+* ZMod m`**:
the singular homology with coefficients in the integer module `ℤ/m` is the singular homology with
coefficients in the ring `k`, with its scalars restricted to `ℤ`. -/
def singularHomologyZModIsoOfRingEquiv (X : TopCat.{u}) (m : ℕ) {k : Type u} [Ring k]
    (e : k ≃+* ZMod m) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X ≅
      (ModuleCat.restrictScalars (algebraMap ℤ k)).obj
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X) :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{u} (algebraMap ℤ k))
    ((AddEquiv.ulift.trans e.symm.toAddEquiv).toIntLinearEquiv.toModuleIso ≪≫
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).symm) n).app X

/-- The forward component of `TopCat.singularHomologyZModIsoOfRingEquiv`. -/
theorem singularHomologyZModIsoOfRingEquiv_hom (X : TopCat.{u}) (m : ℕ) {k : Type u} [Ring k]
    (e : k ≃+* ZMod m) (n : ℕ) :
    (X.singularHomologyZModIsoOfRingEquiv m e n).hom =
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
          ((AddEquiv.ulift.trans e.symm.toAddEquiv).toIntLinearEquiv.toModuleIso.hom ≫
            (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).inv)).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{u} (algebraMap ℤ k)) (ModuleCat.of k k) n).inv.app X :=
  Functor.singularHomologyFunctorIsoOfIso_hom_app _ _ n X

/-- `TopCat.singularHomologyZModIsoOfRingEquiv` is natural in the space. -/
@[reassoc]
theorem singularHomologyZModIsoOfRingEquiv_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m : ℕ)
    {k : Type u} [Ring k] (e : k ≃+* ZMod m) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).map f ≫
        (Y.singularHomologyZModIsoOfRingEquiv m e n).hom =
      (X.singularHomologyZModIsoOfRingEquiv m e n).hom ≫
        (ModuleCat.restrictScalars (algebraMap ℤ k)).map
          (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f) :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{u} (algebraMap ℤ k))
    ((AddEquiv.ulift.trans e.symm.toAddEquiv).toIntLinearEquiv.toModuleIso ≪≫
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).symm) n).hom.naturality f

/-- The inverse of `TopCat.singularHomologyZModIsoOfRingEquiv` is natural in the space. -/
@[reassoc]
theorem singularHomologyZModIsoOfRingEquiv_inv_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m : ℕ)
    {k : Type u} [Ring k] (e : k ≃+* ZMod m) (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap ℤ k)).map
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f) ≫
      (Y.singularHomologyZModIsoOfRingEquiv m e n).inv =
    (X.singularHomologyZModIsoOfRingEquiv m e n).inv ≫
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).map f :=
  (Functor.singularHomologyFunctorIsoOfIso
    (ModuleCat.restrictScalars.{u} (algebraMap ℤ k))
    ((AddEquiv.ulift.trans e.symm.toAddEquiv).toIntLinearEquiv.toModuleIso ≪≫
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).symm) n).inv.naturality f

/-- Singular homology with coefficients in the integer module `ℤ/m` vanishes exactly when singular
homology with coefficients in a ring `k ≅ ZMod m`, as a module over itself, does. For
`k = ZMod m` and a space in the lowest universe this compares `ℤ/m` and `ZMod m` themselves rather
than their lifts. -/
theorem isZero_singularHomology_zmod_iff_of_ringEquiv (X : TopCat.{u}) (m : ℕ) {k : Type u}
    [Ring k] (e : k ≃+* ZMod m) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X) := by
  rw [Iso.isZero_iff (X.singularHomologyZModIsoOfRingEquiv m e n),
    ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

/-! ### Multiplication by `m` and reduction modulo `m` -/

/-- The coefficient map `ℤ ⟶ ℤ` of the mod-`m` coefficient sequence induces multiplication by `m`
on integral singular homology. -/
theorem singularHomologyFunctor_map_zmodCoefficientSequence_f_app (X : TopCat.{u}) (m n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
        (TauCeti.zmodCoefficientSequence.{u} m).f).app X).hom =
      LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m := by
  -- Mathlib's `singularHomologyFunctor` is by definition singular chains followed by homology, and
  -- the first coefficient map is multiplication by `m` (`TauCeti.zmodCoefficientSequence_f`)
  change (HomologicalComplex.homologyMap (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map
    ((m : ℤ) • 𝟙 (ModuleCat.of ℤ (ULift.{u} ℤ)))).app X) n).hom =
      LinearMap.lsmul ℤ ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X).homology n) m
  ext x
  simp [HomologicalComplex.homologyMap_smul, Nat.cast_smul_eq_nsmul, NatTrans.app_nsmul]

/-- The **reduction modulo `m`** `Hₙ(X; ℤ) ⟶ Hₙ(X; ℤ/m)`, induced by the coefficient map
`ℤ ⟶ ℤ/m`. -/
def singularHomologyReductionMod (X : TopCat.{u}) (m n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ⟶
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
    (TauCeti.zmodCoefficientSequence.{u} m).g).app X

/-- Reduction modulo `m` is the map on singular homology induced by the coefficient reduction
`ℤ ⟶ ℤ/m`. -/
theorem singularHomologyReductionMod_def (X : TopCat.{u}) (m n : ℕ) :
    X.singularHomologyReductionMod m n =
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
        (TauCeti.zmodCoefficientSequence.{u} m).g).app X :=
  (rfl)

/-- Reduction modulo `m` is natural in the space. -/
@[reassoc]
theorem singularHomologyReductionMod_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map f ≫
        Y.singularHomologyReductionMod m n =
      X.singularHomologyReductionMod m n ≫
        ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).map f := by
  rw [singularHomologyReductionMod_def, singularHomologyReductionMod_def]
  exact ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
    (TauCeti.zmodCoefficientSequence.{u} m).g).naturality f

/-- For `m = 0`, reduction modulo `0` is `eqToHom` on singular homology (via `ZMod 0 = ℤ`). -/
theorem singularHomologyReductionMod_zero_eq (X : TopCat.{u}) (n : ℕ) :
    X.singularHomologyReductionMod 0 n =
      eqToHom (congrArg (fun M ↦ ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj M).obj X)
        TauCeti.zmodCoefficientSequence_zero_X₂_eq_X₃) := by
  have h := congrArg (fun f ↦ ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map f).app X)
    TauCeti.zmodCoefficientSequence_zero_g
  rw [eqToHom_map, eqToHom_app] at h
  rw [singularHomologyReductionMod_def]
  exact h

/-- For `m = 0`, reduction modulo `0` is an isomorphism on singular homology. -/
instance (X : TopCat.{u}) (n : ℕ) : IsIso (X.singularHomologyReductionMod 0 n) := by
  rw [X.singularHomologyReductionMod_zero_eq n]
  infer_instance

/-- For `m = 0`, reduction modulo `0` acts as the identity on integral singular homology. -/
@[simp]
theorem singularHomologyReductionMod_zero_apply (X : TopCat.{u}) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    X.singularHomologyReductionMod 0 n x = x := by
  rw [X.singularHomologyReductionMod_zero_eq n]
  -- `eqToHom rfl` acts as the identity since `ZMod 0 = ℤ` definitionally.
  rfl

/-- **The kernel of the reduction modulo `m`**: an integral homology class reduces to zero modulo
`m` exactly when it is an `m`-multiple of a class (for all `m : ℕ`, including `m = 0`). -/
theorem ker_singularHomologyReductionMod (X : TopCat.{u}) (m n : ℕ) :
    LinearMap.ker (X.singularHomologyReductionMod m n).hom =
      LinearMap.range (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 inferInstance)]
    simp
  · have : NeZero m := ⟨hm⟩
    rw [← X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app m n,
      singularHomologyReductionMod_def]
    exact ((X.singularHomology_exact_coefficient₂
      (TauCeti.zmodCoefficientSequence_shortExact.{u} m) n).moduleCat_range_eq_ker).symm

/-- **Pointwise reduction criterion**: an integral homology class reduces to zero modulo `m`
exactly when it is an `m`-multiple of a class (for all `m : ℕ`, including `m = 0`). -/
theorem singularHomologyReductionMod_apply_eq_zero_iff (X : TopCat.{u}) (m n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    X.singularHomologyReductionMod m n x = 0 ↔
      ∃ y : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X, (m : ℤ) • y = x := by
  rw [← LinearMap.mem_ker, X.ker_singularHomologyReductionMod m n, LinearMap.mem_range]
  simp only [LinearMap.lsmul_apply]
  exact exists_congr fun y ↦ Eq.to_iff (congrArg (· = x) (int_smul_eq_zsmul _ (m : ℤ) y))

/-- Reduction modulo `m` annihilates every `m`-multiple. -/
theorem singularHomologyReductionMod_nsmul (X : TopCat.{u}) (m n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    X.singularHomologyReductionMod m n (m • x) = 0 :=
  (X.singularHomologyReductionMod_apply_eq_zero_iff m n (m • x)).2 ⟨x, natCast_zsmul x m⟩

/-- Reduction modulo `m` annihilates every `(m : ℤ)`-multiple. -/
theorem singularHomologyReductionMod_zsmul (X : TopCat.{u}) (m n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    X.singularHomologyReductionMod m n ((m : ℤ) • x) = 0 :=
  (X.singularHomologyReductionMod_apply_eq_zero_iff m n ((m : ℤ) • x)).2 ⟨x, rfl⟩

/-- For `m ≠ 0`, the reduction modulo `m` is onto in degree `n + 1` exactly when multiplication by
`m` is injective on `Hₙ(X; ℤ)`. -/
theorem surjective_singularHomologyReductionMod_succ_iff (X : TopCat.{u}) (m : ℕ) [NeZero m]
    (n : ℕ) :
    Function.Surjective (X.singularHomologyReductionMod m (n + 1)) ↔
      Function.Injective (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m) := by
  have hS := TauCeti.zmodCoefficientSequence_shortExact.{u} m
  -- both conditions say that the Bockstein homomorphism vanishes
  rw [singularHomologyReductionMod_def, ← ModuleCat.epi_iff_surjective,
    (X.singularHomology_exact_coefficient₃ hS (n + 1) n).epi_f_iff,
    ← (X.singularHomology_exact_coefficient₁ hS (n + 1) n).mono_g_iff, ModuleCat.mono_iff_injective,
    ← X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app m n]

/-- The reduction modulo `m` is onto in degree one (for all `m : ℕ`): the zeroth integral homology
is a free abelian group, so multiplication by `m ≠ 0` is injective on it, and for `m = 0` reduction
is the identity. -/
theorem surjective_singularHomologyReductionMod_one (X : TopCat.{u}) (m : ℕ) :
    Function.Surjective (X.singularHomologyReductionMod m 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact fun x ↦ ⟨x, X.singularHomologyReductionMod_zero_apply 1 x⟩
  · have : NeZero m := ⟨hm⟩
    exact (X.surjective_singularHomologyReductionMod_succ_iff m 0).2
      (smul_right_injective _ (Nat.cast_ne_zero.2 hm))

open scoped Pointwise in
/-- **The first mod-`m` homology is the first integral homology modulo `m`**: reduction modulo `m`
induces a `ℤ`-linear equivalence `H₁(X; ℤ) ⧸ (m) • H₁(X; ℤ) ≃ₗ[ℤ] H₁(X; ℤ/m)` (for all
`m : ℕ`). -/
def singularHomologyOneZModLinearEquiv (X : TopCat.{u}) (m : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ⧸
        Ideal.span {(m : ℤ)} • (⊤ : Submodule ℤ (((singularHomologyFunctor
          (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X))) ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X :=
  let e := ((Submodule.quotEquivOfEq _ _
    ((Submodule.ideal_span_singleton_smul (m : ℤ) _).trans
      ((TauCeti.range_lsmul_eq_smul_top (m : ℤ)).symm.trans
        (X.ker_singularHomologyReductionMod m 1).symm))).trans
    ((X.singularHomologyReductionMod m 1).hom.quotKerEquivOfSurjective
      (X.surjective_singularHomologyReductionMod_one m)) : _ ≃+ _)
  { e with
    map_smul' := fun r x ↦ by
      rw [RingHom.id_apply, AddEquiv.toFun_eq_coe]
      exact (congrArg e (int_smul_eq_zsmul _ r x)).trans
        ((e.toAddMonoidHom.map_zsmul r x).trans (int_smul_eq_zsmul _ r (e x)).symm) }

open scoped Pointwise in
/-- Evaluating `TopCat.singularHomologyOneZModLinearEquiv` agrees with the composite of
`Submodule.quotEquivOfEq` and `LinearMap.quotKerEquivOfSurjective` (bridging the mismatch between
`Submodule.Quotient.module` on `Submodule.quotEquivOfEq` and `AddCommGroup.toIntModule` on
`≃ₗ[ℤ]`). -/
theorem singularHomologyOneZModLinearEquiv_apply (X : TopCat.{u}) (m : ℕ)
    (q : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ⧸
      Ideal.span {(m : ℤ)} • (⊤ : Submodule ℤ (((singularHomologyFunctor
        (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X))) :
    X.singularHomologyOneZModLinearEquiv m q =
      ((Submodule.quotEquivOfEq _ _
          ((Submodule.ideal_span_singleton_smul (m : ℤ) _).trans
            ((TauCeti.range_lsmul_eq_smul_top (m : ℤ)).symm.trans
              (X.ker_singularHomologyReductionMod m 1).symm))).trans
        ((X.singularHomologyReductionMod m 1).hom.quotKerEquivOfSurjective
          (X.surjective_singularHomologyReductionMod_one m))) q := by
  dsimp [singularHomologyOneZModLinearEquiv]
  rfl

open scoped Pointwise in
/-- The identification `H₁(X; ℤ) ⧸ (m) • H₁(X; ℤ) ≃ₗ[ℤ] H₁(X; ℤ/m)` sends the class of an
integral class to its reduction modulo `m`. -/
@[simp]
theorem singularHomologyOneZModLinearEquiv_mk (X : TopCat.{u}) (m : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    X.singularHomologyOneZModLinearEquiv m (Submodule.Quotient.mk x) =
      X.singularHomologyReductionMod m 1 x := by
  rw [singularHomologyOneZModLinearEquiv_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

open scoped Pointwise in
/-- The inverse of `H₁(X; ℤ) ⧸ (m) • H₁(X; ℤ) ≃ₗ[ℤ] H₁(X; ℤ/m)` recovers the quotient class of
an integral class from its reduction modulo `m`. -/
@[simp]
theorem singularHomologyOneZModLinearEquiv_symm_singularHomologyReductionMod (X : TopCat.{u})
    (m : ℕ) (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    (X.singularHomologyOneZModLinearEquiv m).symm (X.singularHomologyReductionMod m 1 x) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, singularHomologyOneZModLinearEquiv_mk]

open scoped Pointwise in
/-- The identification `H₁(X; ℤ) ⧸ (m) • H₁(X; ℤ) ≃ₗ[ℤ] H₁(X; ℤ/m)` is natural in the space `X`
with respect to `Ideal.mapQSMulTop` on the quotient of integral homology. -/
theorem singularHomologyOneZModLinearEquiv_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m : ℕ)
    (q : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ⧸
      Ideal.span {(m : ℤ)} • (⊤ : Submodule ℤ (((singularHomologyFunctor
        (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X))) :
    Y.singularHomologyOneZModLinearEquiv m
        ((Ideal.span {(m : ℤ)}).mapQSMulTop
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).map f).hom q) =
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).map f
        (X.singularHomologyOneZModLinearEquiv m q) := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    simp only [Ideal.mapQSMulTop_mk, singularHomologyOneZModLinearEquiv_mk]
    simpa using ConcreteCategory.congr_hom (singularHomologyReductionMod_naturality f m 1) x

open scoped Pointwise in
/-- The inverse of `TopCat.singularHomologyOneZModLinearEquiv` is natural in the space `X` with
respect to `Ideal.mapQSMulTop` on the quotient of integral homology. -/
theorem singularHomologyOneZModLinearEquiv_symm_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m : ℕ)
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X) :
    (Y.singularHomologyOneZModLinearEquiv m).symm
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).map f c) =
      (Ideal.span {(m : ℤ)}).mapQSMulTop
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map f).hom
        ((X.singularHomologyOneZModLinearEquiv m).symm c) := by
  rw [LinearEquiv.symm_apply_eq, singularHomologyOneZModLinearEquiv_naturality,
    LinearEquiv.apply_symm_apply]

/-- **The first mod-`m` homology vanishes exactly when `H₁(X; ℤ)` is `m`-divisible**: with
coefficients in a ring `k` isomorphic to `ZMod m`, `H₁(X; k) = 0` exactly when multiplication by
`m` is onto `H₁(X; ℤ)` (for all `m : ℕ`, including `m = 0`). -/
theorem subsingleton_singularHomology_one_iff_surjective_zsmul (X : TopCat.{u}) (m : ℕ)
    {k : Type u} [Ring k] (e : k ≃+* ZMod m) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} k) 1).obj (ModuleCat.of k k)).obj X) ↔
      Function.Surjective fun y : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ↦ (m : ℤ) • y := by
  rw [← ModuleCat.isZero_iff_subsingleton,
    ← X.isZero_singularHomology_zmod_iff_of_ringEquiv m e, ModuleCat.isZero_iff_subsingleton,
    ← (X.singularHomologyOneZModLinearEquiv m).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, Submodule.ideal_span_singleton_smul,
    ← TauCeti.range_lsmul_eq_smul_top, LinearMap.range_eq_top]
  simp only [Function.Surjective, LinearMap.lsmul_apply]
  exact forall_congr' fun _ ↦ exists_congr fun a ↦
    Eq.to_iff (congrArg (· = _) (int_smul_eq_zsmul _ (m : ℤ) a))

/-! ### Vanishing criteria and divisibility transfer -/

/-- Singular homology with coefficients in the trivial integer module `ℤ/1` vanishes in every
degree. -/
@[simp]
theorem isZero_singularHomology_zmod_one (X : TopCat.{u}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod 1)))).obj X) := by
  rw [isZero_singularHomology_zmod_iff, ModuleCat.isZero_iff_subsingleton]
  exact Module.subsingleton (ZMod 1) _

/-- **Zeroth mod-`m` homology vanishes** exactly when the space is empty or `m = 1`. -/
theorem isZero_singularHomology_zmod_zero_iff (X : TopCat.{u}) (m : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X) ↔ IsEmpty X ∨ m = 1 := by
  constructor
  · intro h
    by_cases hne : Nonempty X
    · right
      obtain ⟨x⟩ := hne
      have hz : IsZero (ModuleCat.of ℤ (ULift.{u} (ZMod m))) :=
        (IsZero.iff_id_eq_zero _).2 <| by
          rw [← TauCeti.singularHomology₀Section_singularHomology₀ε _ x,
            h.eq_of_src (X.singularHomology₀ε _) 0, Limits.comp_zero]
      have : Subsingleton (ULift.{u} (ZMod m)) := ModuleCat.isZero_iff_subsingleton.1 hz
      exact ZMod.subsingleton_iff.1 Equiv.ulift.symm.subsingleton
    · exact Or.inl (not_nonempty_iff.1 hne)
  · rintro (h | rfl)
    · exact TauCeti.isZero_singularHomology_of_isEmpty _ X 0
    · exact X.isZero_singularHomology_zmod_one 0

/-- If the singular homology of `X` with coefficients in `ℤ/m` vanishes in degree `n`, then
multiplication by `m` on the integral homology `Hₙ(X; ℤ)` is onto. -/
theorem surjective_lsmul_singularHomology_of_isZero_zmod (X : TopCat.{u}) (m n : ℕ)
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X)) :
    Function.Surjective (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m) :=
  LinearMap.range_eq_top.1 ((X.ker_singularHomologyReductionMod m n).symm.trans
    (LinearMap.ker_eq_top.2
      (LinearMap.ext fun _ ↦ (ModuleCat.isZero_iff_subsingleton.1 h).elim _ _)))

/-- If the singular homology of `X` with coefficients in `ℤ/m` vanishes in degree `n + 1`, then
multiplication by `m` on the integral homology `Hₙ(X; ℤ)` is injective. -/
theorem injective_lsmul_singularHomology_of_isZero_zmod (X : TopCat.{u}) (m : ℕ) [NeZero m]
    (n : ℕ) (h : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X)) :
    Function.Injective (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m) :=
  (X.surjective_singularHomologyReductionMod_succ_iff m n).1 fun _ ↦
    ⟨0, (ModuleCat.isZero_iff_subsingleton.1 h).elim _ _⟩

/-- **Vanishing of mod-`m` singular homology in positive degrees**: for `m ≠ 0`, `Hₙ₊₁(X; ℤ/m) = 0`
exactly when multiplication by `m` is surjective on `Hₙ₊₁(X; ℤ)` and injective on `Hₙ(X; ℤ)`. -/
theorem isZero_singularHomology_zmod_succ_iff (X : TopCat.{u}) (m : ℕ) [NeZero m] (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X) ↔
      Function.Surjective (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ)
          (n + 1)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m) ∧
        Function.Injective (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m) := by
  constructor
  · intro h
    exact ⟨X.surjective_lsmul_singularHomology_of_isZero_zmod m (n + 1) h,
      X.injective_lsmul_singularHomology_of_isZero_zmod m n h⟩
  · rintro ⟨hsurj, hinj⟩
    have hS := TauCeti.zmodCoefficientSequence_shortExact.{u} m
    have hfEpi : Epi (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).map
        (TauCeti.zmodCoefficientSequence.{u} m).f).app X) := by
      rw [ModuleCat.epi_iff_surjective]
      -- `ModuleCat.epi_iff_surjective` uses `ConcreteCategory.hom` whereas the rewrite lemma
      -- uses `ModuleCat.Hom.hom`.
      change Function.Surjective (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).map
        (TauCeti.zmodCoefficientSequence.{u} m).f).app X).hom
      rw [X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app]
      exact hsurj
    have hρ : Epi (X.singularHomologyReductionMod m (n + 1)) :=
      (ModuleCat.epi_iff_surjective _).2
        ((X.surjective_singularHomologyReductionMod_succ_iff m n).2 hinj)
    exact IsZero.of_epi_eq_zero (X.singularHomologyReductionMod m (n + 1))
      ((X.singularHomology_exact_coefficient₂ hS (n + 1)).epi_f_iff.1 hfEpi)

/-- Vanishing of mod-`m` singular homology in two adjacent degrees makes multiplication by `m`
bijective on integral singular homology in the lower degree (for all `m : ℕ`, including `m = 0`).
-/
theorem bijective_zsmul_singularHomology_of_isZero_zmod (X : TopCat.{u}) (m n : ℕ)
    (hn : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X))
    (hn' : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X)) :
    Function.Bijective fun x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ↦ (m : ℤ) • x := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hnℤ : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :=
      hn.of_iso (eqToIso (congrArg
        (fun M ↦ ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj M).obj X)
        TauCeti.zmodCoefficientSequence_zero_X₂_eq_X₃))
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) := ModuleCat.isZero_iff_subsingleton.1 hnℤ
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have : NeZero m := ⟨hm⟩
    have hcoe : ⇑(LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m) = fun x ↦ (m : ℤ) • x :=
      funext fun x ↦ (LinearMap.lsmul_apply (m : ℤ) x).trans (int_smul_eq_zsmul _ _ _)
    rw [← hcoe]
    exact ⟨X.injective_lsmul_singularHomology_of_isZero_zmod m n hn',
      X.surjective_lsmul_singularHomology_of_isZero_zmod m n hn⟩

/-- **Divisibility transfer for mod-`m` vanishing**: for `m ≠ 0` and `d ∣ m`, vanishing of
`Hₙ(X; ℤ/m)` implies vanishing of `Hₙ(X; ℤ/d)` in the same single degree `n`, with no hypothesis in
adjacent degrees. -/
theorem isZero_singularHomology_zmod_of_dvd (X : TopCat.{u}) {d m : ℕ} [NeZero m] (hdm : d ∣ m)
    (n : ℕ)
    (hm : IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod d)))).obj X) := by
  obtain ⟨k, rfl⟩ := hdm
  have : NeZero d := ⟨left_ne_zero_of_mul (NeZero.ne (d * k))⟩
  cases n with
  | zero =>
    rw [isZero_singularHomology_zmod_zero_iff] at hm ⊢
    exact hm.imp_right fun h ↦ (mul_eq_one.1 h).1
  | succ n =>
    rw [isZero_singularHomology_zmod_succ_iff] at hm ⊢
    have hmul (M : ModuleCat.{u} ℤ) (r s : ℤ) :
        LinearMap.lsmul ℤ M (r * s) = LinearMap.lsmul ℤ M r ∘ₗ LinearMap.lsmul ℤ M s :=
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.lsmul_apply, LinearMap.comp_apply]
        exact M.isModule.mul_smul r s x
    have hsurj := hm.1
    have hinj := hm.2
    rw [Nat.cast_mul, hmul, LinearMap.coe_comp] at hsurj
    rw [mul_comm, Nat.cast_mul, hmul, LinearMap.coe_comp] at hinj
    exact ⟨hsurj.of_comp, hinj.of_comp⟩

/-- **Product criterion for mod-`m` vanishing**: for `a, b ≠ 0` and every degree `n`,
`Hₙ(X; ℤ/(ab)) = 0` holds exactly when both `Hₙ(X; ℤ/a) = 0` and `Hₙ(X; ℤ/b) = 0`. -/
theorem isZero_singularHomology_zmod_mul_iff (X : TopCat.{u}) (a b : ℕ) [NeZero a] [NeZero b]
    (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod (a * b))))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} (ZMod a)))).obj X) ∧
        IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} (ZMod b)))).obj X) := by
  refine ⟨fun h ↦ ⟨X.isZero_singularHomology_zmod_of_dvd (dvd_mul_right a b) n h,
    X.isZero_singularHomology_zmod_of_dvd (dvd_mul_left b a) n h⟩, ?_⟩
  rintro ⟨ha, hb⟩
  cases n with
  | zero =>
    rw [isZero_singularHomology_zmod_zero_iff] at ha hb ⊢
    rcases ha with h | rfl
    · exact Or.inl h
    · rcases hb with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
  | succ n =>
    rw [isZero_singularHomology_zmod_succ_iff] at ha hb ⊢
    have hmul (M : ModuleCat.{u} ℤ) (r s : ℤ) :
        LinearMap.lsmul ℤ M (r * s) = LinearMap.lsmul ℤ M r ∘ₗ LinearMap.lsmul ℤ M s :=
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.lsmul_apply, LinearMap.comp_apply]
        exact M.isModule.mul_smul r s x
    simp_rw [Nat.cast_mul, hmul, LinearMap.coe_comp]
    exact ⟨ha.1.comp hb.1, ha.2.comp hb.2⟩

/-- **Prime-factor criterion for mod-`m` vanishing**: for `m ≠ 0` and every degree `n`,
`Hₙ(X; ℤ/m) = 0` holds exactly when `Hₙ(X; ℤ/p) = 0` for every prime `p ∣ m`. -/
theorem isZero_singularHomology_zmod_iff_forall_prime (X : TopCat.{u}) (m : ℕ) [NeZero m] (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod m)))).obj X) ↔
      ∀ p : ℕ, p.Prime → p ∣ m →
        IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} (ZMod p)))).obj X) := by
  refine ⟨fun h p _ hpm ↦ X.isZero_singularHomology_zmod_of_dvd hpm n h, ?_⟩
  have hm : m ≠ 0 := NeZero.ne m
  intro h
  induction m using Nat.recOnMul with
  | zero => exact (hm rfl).elim
  | one => exact X.isZero_singularHomology_zmod_one n
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    have : NeZero a := ⟨left_ne_zero_of_mul hm⟩
    have : NeZero b := ⟨right_ne_zero_of_mul hm⟩
    exact (X.isZero_singularHomology_zmod_mul_iff a b n).2
      ⟨iha (NeZero.ne a) fun p hp hpa ↦ h p hp (hpa.trans (dvd_mul_right a b)),
       ihb (NeZero.ne b) fun p hp hpb ↦ h p hp (hpb.trans (dvd_mul_left b a))⟩

end TopCat
