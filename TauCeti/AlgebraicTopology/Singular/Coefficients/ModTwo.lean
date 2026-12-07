/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Integral and mod-two singular homology

The singular homology of a space with coefficients in `ℤ/2` can be formed in two ways: with the
integer module `ℤ/2` as coefficients in `ModuleCat ℤ`, which is how it appears in the coefficient
long exact sequence of `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2 ⟶ 0`, or with the field `𝔽₂ = ZMod 2` as coefficients in
`ModuleCat 𝔽₂`, which is how mod-two homology is computed, for instance by a spectral sequence of
`𝔽₂`-vector spaces. The two agree: restriction of scalars along `ℤ → 𝔽₂` preserves coproducts and
homology, so the integer-module homology is the mod-two homology with its scalars restricted
(`TopCat.singularHomologyModTwoIso`). In particular one vanishes exactly when the other does
(`TopCat.isZero_singularHomology_modTwo_iff`, and
`TopCat.isZero_singularHomology_zmod_iff_of_ringEquiv` of
`TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField` for any coefficient ring isomorphic to
`𝔽₂`, such as `𝔽₂` itself for a space in the lowest universe).

The coefficient long exact sequence of `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2 ⟶ 0` relates integral homology to mod-two
homology. Its first map induces multiplication by two on `Hₙ(X; ℤ)` and its second map induces the
reduction `ρ : Hₙ(X; ℤ) ⟶ Hₙ(X; ℤ/2)`, the case `m = 2` of `TopCat.singularHomologyReductionMod`
of `TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField`. There exactness shows that a class
reduces to zero exactly when it is twice a class (`TopCat.ker_singularHomologyReductionMod`), and
that the reduction is onto in degree `n + 1` exactly when multiplication by two is injective on
`Hₙ(X; ℤ)` (`TopCat.surjective_singularHomologyReductionMod_succ_iff`).

The zeroth integral homology is a free abelian group, so the reduction is onto in degree one
(`TopCat.surjective_singularHomologyReductionMod_two_one`), and it identifies the first mod-two
homology with the first integral homology modulo two
(`TopCat.singularHomologyOneModTwoAddEquiv`):

`H₁(X; ℤ) ⧸ 2 H₁(X; ℤ) ≃ H₁(X; ℤ/2)`.

So the first mod-two homology vanishes exactly when multiplication by two is onto `H₁(X; ℤ)`
(`TopCat.subsingleton_singularHomology_one_iff_surjective_zsmul`).

For a space in the lowest universe the reduction can also be read with values in the homology over
the field `𝔽₂` with coefficients `𝔽₂` itself, as an additive map
`ρ : Hₙ(X; ℤ) →+ Hₙ(X; 𝔽₂)` (`TopCat.singularHomologyReductionModTwo`). It is natural in the space,
its kernel is `2 Hₙ(X; ℤ)` (`TopCat.ker_singularHomologyReductionModTwo`), and it is onto in degree
`n + 1` exactly when multiplication by two is injective on `Hₙ(X; ℤ)`
(`TopCat.surjective_singularHomologyReductionModTwo_succ_iff`).

The companion statement that mod-two acyclicity in two adjacent degrees makes multiplication by two
bijective is `TopCat.isUniquelyTwoDivisible_singularHomology_of_isZero_mod_two`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (change of coefficients) and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe u

namespace TopCat

/-! ### Comparison with homology over `𝔽₂` -/

/-- **Integral homology with `ℤ/2` coefficients is mod-two homology**: the singular homology with
coefficients in the integer module `ℤ/2` is the singular homology with coefficients in the field
`𝔽₂`, with its scalars restricted to `ℤ`. -/
def singularHomologyModTwoIso (X : TopCat.{u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).obj X ≅
      (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).obj
        (((singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj
          (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2)
        (ULift.{u} (ZMod 2))).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod 2)))
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) n).app X).symm

/-- The identification of integral `ℤ/2` homology with mod-two homology is the inverse of the
identification of `ℤ/2` with the restriction of `𝔽₂`, followed by the inverse of the comparison of
restricted mod-two homology with integral homology. -/
theorem singularHomologyModTwoIso_hom (X : TopCat.{u}) (n : ℕ) :
    (X.singularHomologyModTwoIso n).hom =
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2)
            (ULift.{u} (ZMod 2))).inv).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod 2)))
            (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) n).inv.app X :=
  (rfl)

/-- The identification of integral `ℤ/2` homology with mod-two homology is natural in the space. -/
@[reassoc]
theorem singularHomologyModTwoIso_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).map f ≫ (Y.singularHomologyModTwoIso n).hom =
      (X.singularHomologyModTwoIso n).hom ≫
        (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
          (((singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj
            (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).map f) := by
  rw [singularHomologyModTwoIso_hom, singularHomologyModTwoIso_hom, NatTrans.naturality_assoc]
  exact congrArg _ ((Functor.singularHomologyFunctorObjCompIso _ _ n).inv.naturality f)

/-- Singular homology with coefficients in the integer module `ℤ/2` vanishes exactly when singular
homology with coefficients in the field `𝔽₂` does. -/
theorem isZero_singularHomology_modTwo_iff (X : TopCat.{u}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).obj X) := by
  rw [Iso.isZero_iff (singularHomologyModTwoIso X n), ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  -- restriction of scalars does not change the underlying abelian group
  rfl

/-! ### The reduction modulo two -/

/-- The reduction modulo two is onto in degree one: the zeroth integral homology is a free abelian
group, so multiplication by two is injective on it. -/
theorem surjective_singularHomologyReductionMod_two_one (X : TopCat.{u}) :
    Function.Surjective (X.singularHomologyReductionMod 2 1) := by
  -- the zeroth integral homology is free (`ModuleCat.free_singularHomology_zero`)
  exact (X.surjective_singularHomologyReductionMod_succ_iff 2 0).2
    (smul_right_injective _ (Nat.cast_ne_zero.2 two_ne_zero))

/-- **The first mod-two homology is the first integral homology modulo two**: reduction modulo two
induces `H₁(X; ℤ) ⧸ 2 H₁(X; ℤ) ≃ H₁(X; ℤ/2)`. -/
def singularHomologyOneModTwoAddEquiv (X : TopCat.{u}) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ⧸
        LinearMap.range (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) 2)) ≃+
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).obj X :=
  ((Submodule.quotEquivOfEq _ _
      (by rw [X.ker_singularHomologyReductionMod 2 1, Nat.cast_ofNat])).trans
    ((X.singularHomologyReductionMod 2 1).hom.quotKerEquivOfSurjective
      X.surjective_singularHomologyReductionMod_two_one) : _ ≃+ _)

/-- The identification `H₁(X; ℤ) ⧸ 2 H₁(X; ℤ) ≃ H₁(X; ℤ/2)` sends the class of an integral class to
its reduction modulo two. -/
@[simp]
theorem singularHomologyOneModTwoAddEquiv_mk (X : TopCat.{u})
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    X.singularHomologyOneModTwoAddEquiv (Submodule.Quotient.mk x) =
      X.singularHomologyReductionMod 2 1 x := by
  simp [singularHomologyOneModTwoAddEquiv]

/-- **The first mod-two homology vanishes exactly when `H₁(X; ℤ)` is two-divisible**: with
coefficients in a ring `k` isomorphic to `ZMod 2`, `H₁(X; k) = 0` exactly when multiplication by
two is onto `H₁(X; ℤ)`. -/
theorem subsingleton_singularHomology_one_iff_surjective_zsmul (X : TopCat.{u}) {k : Type u}
    [CommRing k] (e : k ≃+* ZMod 2) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} k) 1).obj (ModuleCat.of k k)).obj X) ↔
      Function.Surjective fun y : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ↦ (2 : ℤ) • y := by
  rw [← ModuleCat.isZero_iff_subsingleton,
    ← X.isZero_singularHomology_zmod_iff_of_ringEquiv 2 e, ModuleCat.isZero_iff_subsingleton,
    ← X.singularHomologyOneModTwoAddEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    LinearMap.range_eq_top]
  -- the integer action of the integer module agrees with that of the abelian group
  refine Iff.of_eq (congrArg Function.Surjective (funext fun y ↦ ?_))
  simp [two_smul, two_zsmul]

/-! ### The reduction modulo two into homology over `𝔽₂` -/

section ReductionModTwo

variable (X : TopCat.{0}) (n : ℕ)

/-- The **reduction modulo two** `ρ : Hₙ(X; ℤ) →+ Hₙ(X; 𝔽₂)` from integral singular homology to
singular homology over the field `𝔽₂`: the map induced by the coefficient map `ℤ → ℤ/2`
(`TopCat.singularHomologyReductionMod`), read in homology over `𝔽₂`
(`TopCat.singularHomologyModTwoIso`), after identifying the coefficients `ℤ` and `𝔽₂` with their
lifts to the lowest universe. -/
def singularHomologyReductionModTwo :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X →+
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj X :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso.hom).app X ≫
    X.singularHomologyReductionMod 2 n ≫ (X.singularHomologyModTwoIso n).hom ≫
    (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
        (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso.hom).app X)).hom.toAddMonoidHom

variable {X n}

/-- The reduction modulo two of an integral class `x` is the reduction of `x` modulo two with
values in integral `ℤ/2` homology (`TopCat.singularHomologyReductionMod`), read in homology over
`𝔽₂` (`TopCat.singularHomologyModTwoIso`). -/
theorem singularHomologyReductionModTwo_apply
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    X.singularHomologyReductionModTwo n x =
      (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
            (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso.hom).app X)
        ((X.singularHomologyModTwoIso n).hom (X.singularHomologyReductionMod 2 n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso.hom).app X x))) :=
  (rfl)

/-- **Naturality of the reduction modulo two**: `ρ f_* x = f_* ρ x` for a continuous map `f`. -/
theorem singularHomologyReductionModTwo_naturality {Y : TopCat.{0}} (f : X ⟶ Y)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    Y.singularHomologyReductionModTwo n
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f x) =
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).map f (X.singularHomologyReductionModTwo n x) := by
  -- each step of the reduction is natural in the space
  have h := ConcreteCategory.congr_hom (show
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso.hom).app Y ≫
        Y.singularHomologyReductionMod 2 n ≫ (Y.singularHomologyModTwoIso n).hom ≫
        (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
            (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso.hom).app Y) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso.hom).app X ≫
        X.singularHomologyReductionMod 2 n ≫ (X.singularHomologyModTwoIso n).hom ≫
        (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
            (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso.hom).app X ≫
          ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
            (𝟙_ (ModuleCat.{0} (ZMod 2)))).map f) by
    rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc,
      singularHomologyModTwoIso_hom_naturality_assoc, ← Functor.map_comp, NatTrans.naturality]
    -- this is the reduction modulo two, and the unit coefficient module over `𝔽₂` is `𝔽₂`
    rfl) x
  simp only [ConcreteCategory.comp_apply] at h
  rw [singularHomologyReductionModTwo_apply, singularHomologyReductionModTwo_apply, h]
  -- restriction of scalars does not change the underlying maps
  rfl

/-- The reduction modulo two is the reduction with values in integral `ℤ/2` homology between two
isomorphisms, which identify the coefficients `ℤ` and `𝔽₂` with their lifts and read integral `ℤ/2`
homology in homology over `𝔽₂`. -/
private theorem singularHomologyReductionModTwo_eq_comp :
    ⇑(X.singularHomologyReductionModTwo n) =
      ⇑(X.singularHomologyModTwoIso n ≪≫ (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).mapIso
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).mapIso
            (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso).app X)).toLinearEquiv ∘
        X.singularHomologyReductionMod 2 n ∘
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).app X).toLinearEquiv :=
  (rfl)

/-- **The kernel of the reduction modulo two**: an integral class reduces to zero in homology over
`𝔽₂` exactly when it is twice a class. -/
theorem ker_singularHomologyReductionModTwo :
    (X.singularHomologyReductionModTwo n).ker =
      (LinearMap.range (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X) 2)).toAddSubgroup := by
  let e := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).app X
  ext x
  have hx : X.singularHomologyReductionModTwo n x = 0 ↔
      X.singularHomologyReductionMod 2 n (e.toLinearEquiv x) = 0 := by
    rw [singularHomologyReductionModTwo_eq_comp, Function.comp_apply, Function.comp_apply]
    exact EmbeddingLike.map_eq_zero_iff
  rw [AddMonoidHom.mem_ker, hx, ← LinearMap.mem_ker, ker_singularHomologyReductionMod,
    Submodule.mem_toAddSubgroup, LinearMap.mem_range, LinearMap.mem_range]
  -- transport along the identification `e : Hₙ(X; ℤ) ≅ Hₙ(X; ULift ℤ)`
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.toLinearEquiv.symm y, e.toLinearEquiv.injective ?_⟩
    simpa using hy
  · rintro ⟨y, rfl⟩
    exact ⟨e.toLinearEquiv y, by simp⟩

variable (X n) in
/-- **The reduction modulo two is onto in degree `n + 1`** exactly when multiplication by two is
injective on `Hₙ(X; ℤ)`, by the coefficient long exact sequence of `0 → ℤ → ℤ → ℤ/2 → 0`. -/
theorem surjective_singularHomologyReductionModTwo_succ_iff :
    Function.Surjective (X.singularHomologyReductionModTwo (n + 1)) ↔
      Function.Injective fun y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X ↦ (2 : ℤ) • y := by
  let e := fun m ↦ ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).app X
  have hρ : Function.Surjective (X.singularHomologyReductionModTwo (n + 1)) ↔
      Function.Surjective (X.singularHomologyReductionMod 2 (n + 1)) := by
    rw [singularHomologyReductionModTwo_eq_comp]
    exact EquivLike.comp_surjective _ _ |>.trans (EquivLike.surjective_comp _ _)
  -- transport the injectivity of `2 •` along `e : Hₙ(X; ℤ) ≅ Hₙ(X; ULift ℤ)`
  have h2 : (fun y ↦ (2 : ℤ) • y) =
      (e n).toLinearEquiv.symm ∘ LinearMap.lsmul ℤ _ ((2 : ℕ) : ℤ) ∘ (e n).toLinearEquiv := by
    ext y
    simp only [Function.comp_apply, LinearMap.lsmul_apply, LinearEquiv.map_smul,
      LinearEquiv.symm_apply_apply]
    exact_mod_cast rfl
  rw [hρ, X.surjective_singularHomologyReductionMod_succ_iff, h2, EquivLike.comp_injective,
    EquivLike.injective_comp]

end ReductionModTwo

end TopCat
