/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.OrthogonalClosed
public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Period.Module
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Analysis.Normed.Algebra.Sympathetic.Perfectoid.Base
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

/-!
# Curvature of sympathetic Vector Spaces

Let `C` be a normed extension of `ℚ_p`. Following Colmez and Nizioł, we sort sympathetic Vector
Spaces `W` over `C` by their maps to and from the basic objects `𝕍¹ : Λ ↦ Λ` and
`B_dR⁺ : Λ ↦ B_dR⁺(Λ)`. The *curvature* of `W` is

* positive if `Hom_VS(W, 𝕍¹) = 0`,
* nonnegative if `Hom_VS(W, B_dR⁺) = 0`,
* zero (one also says that `W` is *affine*) if `W` is a finite successive extension of copies of
  `𝕍¹`,
* nonpositive if `W` embeds into the period Vector Space `Λ ↦ B_dR⁺(Λ) ⊗ M` of a finitely generated
  `B_dR⁺(C)`-module `M` (`TauCeti.SympatheticVectorSpace.periodModule`),
* negative if `W` embeds into `(B_dR⁺)^d` for some natural number `d`.

We define these classes as properties of objects of the category
`TauCeti.SympatheticVectorSpace p C`, and show that there are no nonzero maps from positive to
nonpositive curvature, nor from nonnegative to negative curvature. Positive and affine curvature
need only a `ℚ_p`-algebra structure on the normed field `C`, not a normed one. Nonpositive curvature
needs the closed unit ball of `C` to be `p`-adically complete, so that `B_dR⁺(C)` is defined.

## Comparison with the source

* Colmez and Nizioł define nonpositive curvature by an embedding into a `B_dR⁺`-Module. With an
  arbitrary action of `B_dR⁺` this is no condition: every `W` embeds into
  `Λ ↦ B_dR⁺(Λ) ⊗ W(Λ)`, the tensor product being taken over `ℚ_p`. We therefore ask for an
  embedding into the period Vector Space of a finitely generated `B_dR⁺(C)`-module.
* For Banach–Colmez spaces, negative curvature is equivalently described by embeddings into
  `B_dR^d`. For arbitrary `W` we use `(B_dR⁺)^d`, and prove only that an embedding into
  `(B_dR⁺)^d` gives one into `B_dR^d`
  (`TauCeti.SympatheticVectorSpace.hasNegativeCurvature.exists_mono_bDeRham`).

## Main definitions

* `TauCeti.SympatheticVectorSpace.hasPositiveCurvature`,
  `TauCeti.SympatheticVectorSpace.hasNonnegativeCurvature`,
  `TauCeti.SympatheticVectorSpace.hasAffineCurvature`,
  `TauCeti.SympatheticVectorSpace.hasNonpositiveCurvature`,
  `TauCeti.SympatheticVectorSpace.hasNegativeCurvature`: the five classes.

## Main results

* `TauCeti.SympatheticVectorSpace.hasPositiveCurvature.hom_eq_zero`,
  `TauCeti.SympatheticVectorSpace.hasNonnegativeCurvature.hom_eq_zero`: **curvature
  orthogonality**, `Hom_VS(W, W') = 0` if `W` has positive and `W'` nonpositive curvature, or if `W`
  has nonnegative and `W'` negative curvature.
* `TauCeti.SympatheticVectorSpace.hasPositiveCurvature_le_hasNonnegativeCurvature`,
  `TauCeti.SympatheticVectorSpace.hasNegativeCurvature_le_hasNonpositiveCurvature`: positive
  curvature is nonnegative, and negative curvature is nonpositive.
* `TauCeti.SympatheticVectorSpace.hasNegativeCurvature.exists_mono_bDeRham`: a Vector Space of
  negative curvature embeds into `B_dR^d`.
* Positive and nonnegative curvature pass to quotients, extensions and colimits of any shape;
  nonpositive and negative curvature pass to subobjects and finite direct sums; affine Vector Spaces
  are closed under extensions. The zero Vector Space belongs to all five classes. These closure
  properties are instances.
* `TauCeti.SympatheticVectorSpace.hasNegativeCurvature_const`,
  `TauCeti.SympatheticVectorSpace.hasAffineCurvature_affine`,
  `TauCeti.SympatheticVectorSpace.hasAffineCurvature_bDeRhamPlusQuotientPow`: finite-dimensional
  `ℚ_p`-vector spaces have negative curvature, and `𝕍^d` and `B_m` are affine.

## References

* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), Definition 3.5 and Remark 3.6.
-/

public section

universe u v

open CategoryTheory Limits Ideal TauCeti.Huber TauCeti.Perfectoid

namespace TauCeti.SympatheticVectorSpace

open SympatheticAlgebra

attribute [local instance] Abelian.hasFiniteBiproducts

section Algebra

variable (p : ℕ) [Fact p.Prime] (C : Type u) [NormedField C] [Algebra ℚ_[p] C]

/-- A sympathetic Vector Space `W` has **positive curvature** if every map `W ⟶ 𝕍¹` is zero. -/
def hasPositiveCurvature : ObjectProperty (SympatheticVectorSpace.{u, v} p C) :=
  (ObjectProperty.singleton (affine p C 1)).leftOrthogonal

/-- A sympathetic Vector Space has **curvature zero**, or is **affine**, if it is a finite
successive extension of copies of `𝕍¹`. -/
def hasAffineCurvature : ObjectProperty (SympatheticVectorSpace.{u, v} p C) :=
  (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.singleton (affine p C 1))

variable {p C} {W W' : SympatheticVectorSpace.{u, v} p C}

/-- `W` has positive curvature if and only if every map `W ⟶ 𝕍¹` is zero. -/
theorem hasPositiveCurvature_iff :
    hasPositiveCurvature p C W ↔ ∀ f : W ⟶ affine p C 1, f = 0 := by
  simp [hasPositiveCurvature, ObjectProperty.leftOrthogonal_iff]

/-- `W` is affine if and only if it has a finite flag with graded pieces `𝕍¹`. -/
theorem hasAffineCurvature_iff :
    hasAffineCurvature p C W ↔
      (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.singleton (affine p C 1)) W := .rfl

/-! ### Closure properties of positive curvature and of affine Vector Spaces -/

/-- Positive curvature passes to quotients. -/
instance : (hasPositiveCurvature.{u, v} p C).IsClosedUnderQuotients := by
  unfold hasPositiveCurvature; infer_instance

instance : (hasPositiveCurvature.{u, v} p C).IsClosedUnderExtensions := by
  unfold hasPositiveCurvature; infer_instance

instance : (hasPositiveCurvature.{u, v} p C).ContainsZero := by
  unfold hasPositiveCurvature; infer_instance

/-- Positive curvature passes to colimits of any shape. -/
instance {J : Type*} [Category* J] :
    (hasPositiveCurvature.{u, v} p C).IsClosedUnderColimitsOfShape J := by
  unfold hasPositiveCurvature; infer_instance

instance : (hasPositiveCurvature.{u, v} p C).IsClosedUnderFiniteCoproducts where
  isClosedUnderColimitsOfShape _ _ := inferInstance

instance : (hasAffineCurvature.{u, v} p C).IsClosedUnderIsomorphisms := by
  unfold hasAffineCurvature; infer_instance

instance : (hasAffineCurvature.{u, v} p C).IsClosedUnderExtensions := by
  unfold hasAffineCurvature; infer_instance

instance : (hasAffineCurvature.{u, v} p C).ContainsZero := by
  unfold hasAffineCurvature; infer_instance

instance : (hasAffineCurvature.{u, v} p C).IsClosedUnderFiniteCoproducts := by
  unfold hasAffineCurvature; infer_instance

/-- `Hom_VS(W, W') = 0` if `W` has positive curvature and `W'` is affine. -/
theorem hasPositiveCurvature.hom_eq_zero_of_hasAffineCurvature (hW : hasPositiveCurvature p C W)
    (hW' : hasAffineCurvature p C W') (f : W ⟶ W') : f = 0 :=
  ExactStructure.hasFiniteFlag.hom_eq_zero_of_tgt hW' (fun _ hZ g ↦ hW g hZ) f

/-- An affine Vector Space of positive curvature is zero. -/
theorem hasPositiveCurvature.isZero_of_hasAffineCurvature (hW : hasPositiveCurvature p C W)
    (hW' : hasAffineCurvature p C W) : IsZero W :=
  (IsZero.iff_id_eq_zero W).mpr (hW.hom_eq_zero_of_hasAffineCurvature hW' _)

variable (p C) in
/-- `𝕍^d` is affine. -/
theorem hasAffineCurvature_affine (d : ℕ) : hasAffineCurvature p C (affine.{u, v} p C d) :=
  prop_affine (ExactStructure.le_hasFiniteFlag _ _ _ (by simp)) d

end Algebra

section NormedAlgebra

variable (p : ℕ) [Fact p.Prime] (C : Type u) [NormedField C] [NormedAlgebra ℚ_[p] C]

/-- A sympathetic Vector Space `W` has **nonnegative curvature** if every map `W ⟶ B_dR⁺` is
zero. -/
def hasNonnegativeCurvature : ObjectProperty (SympatheticVectorSpace.{u, v} p C) :=
  (ObjectProperty.singleton (bDeRhamPlus p C)).leftOrthogonal

/-- A sympathetic Vector Space has **negative curvature** if it embeds into `(B_dR⁺)^d` for some
natural number `d`. -/
def hasNegativeCurvature : ObjectProperty (SympatheticVectorSpace.{u, v} p C) :=
  fun W ↦ ∃ (d : ℕ) (i : W ⟶ ⨁ fun _ : Fin d ↦ bDeRhamPlus p C), Mono i

/-- A sympathetic Vector Space has **nonpositive curvature** if it embeds into the period Vector
Space `Λ ↦ B_dR⁺(Λ) ⊗ M` of a finitely generated module `M` over `B_dR⁺(C)`. -/
def hasNonpositiveCurvature [IsUltrametricDist C]
    [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)] :
    ObjectProperty (SympatheticVectorSpace.{u, v} p C) :=
  fun W ↦ ∃ (M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p))
    (_ : Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) M) (i : W ⟶ periodModule M), Mono i

variable {p C} {W W' : SympatheticVectorSpace.{u, v} p C}

/-- `W` has nonnegative curvature if and only if every map `W ⟶ B_dR⁺` is zero. -/
theorem hasNonnegativeCurvature_iff :
    hasNonnegativeCurvature p C W ↔ ∀ f : W ⟶ bDeRhamPlus p C, f = 0 := by
  simp [hasNonnegativeCurvature, ObjectProperty.leftOrthogonal_iff]

/-- `W` has negative curvature if and only if it embeds into some `(B_dR⁺)^d`. -/
theorem hasNegativeCurvature_iff :
    hasNegativeCurvature p C W ↔
      ∃ (d : ℕ) (i : W ⟶ ⨁ fun _ : Fin d ↦ bDeRhamPlus p C), Mono i := .rfl

/-- `W` has nonpositive curvature if and only if it embeds into the period Vector Space of a
finitely generated `B_dR⁺(C)`-module. -/
theorem hasNonpositiveCurvature_iff [IsUltrametricDist C]
    [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)] :
    hasNonpositiveCurvature p C W ↔
      ∃ (M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p))
        (_ : Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) M)
        (i : W ⟶ periodModule M), Mono i := .rfl

/-! ### Closure properties of nonnegative and negative curvature -/

/-- Nonnegative curvature passes to quotients. -/
instance : (hasNonnegativeCurvature.{u, v} p C).IsClosedUnderQuotients := by
  unfold hasNonnegativeCurvature; infer_instance

instance : (hasNonnegativeCurvature.{u, v} p C).IsClosedUnderExtensions := by
  unfold hasNonnegativeCurvature; infer_instance

instance : (hasNonnegativeCurvature.{u, v} p C).ContainsZero := by
  unfold hasNonnegativeCurvature; infer_instance

/-- Nonnegative curvature passes to colimits of any shape. -/
instance {J : Type*} [Category* J] :
    (hasNonnegativeCurvature.{u, v} p C).IsClosedUnderColimitsOfShape J := by
  unfold hasNonnegativeCurvature; infer_instance

instance : (hasNonnegativeCurvature.{u, v} p C).IsClosedUnderFiniteCoproducts where
  isClosedUnderColimitsOfShape _ _ := inferInstance

/-- Negative curvature passes to subobjects. -/
instance : (hasNegativeCurvature.{u, v} p C).IsClosedUnderSubobjects where
  prop_of_mono f _ := fun ⟨d, i, _⟩ ↦ ⟨d, f ≫ i, inferInstance⟩

instance : (hasNegativeCurvature.{u, v} p C).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, 0, 0, (isZero_zero _).mono _⟩

/-- To embed `W` into some `(B_dR⁺)^d`, it is enough to give finitely many maps `W ⟶ B_dR⁺` which
are jointly injective. -/
theorem hasNegativeCurvature_of_jointly_mono {ι : Type*} [Finite ι] (f : ι → (W ⟶ bDeRhamPlus p C))
    (hf : ∀ ⦃T : SympatheticVectorSpace.{u, v} p C⦄ (g : T ⟶ W), (∀ i, g ≫ f i = 0) → g = 0) :
    hasNegativeCurvature p C W := by
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨d, biproduct.lift fun j ↦ f (e.symm j), Preadditive.mono_of_cancel_zero _ fun g hg ↦
    hf g fun i ↦ ?_⟩
  simpa using hg =≫ biproduct.π _ (e i)

instance : (hasNegativeCurvature.{u, v} p C).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ ⟨d, i, _⟩ ⟨d', i', _⟩ ↦
    have ⟨n, ⟨e⟩⟩ := additiveClosure_iff.mp <|
      (additiveClosure (bDeRhamPlus p C)).prop_biprod_of_isClosedUnderBinaryProducts
        (additiveClosure_biproduct d) (additiveClosure_biproduct d')
    ⟨n, biprod.map i i' ≫ e.i, inferInstance⟩

instance : (hasNegativeCurvature.{u, v} p C).IsClosedUnderFiniteProducts := .mk'

/-- A Vector Space of negative curvature embeds into `B_dR^d` for some natural number `d`. -/
theorem hasNegativeCurvature.exists_mono_bDeRham (hW : hasNegativeCurvature p C W) :
    ∃ (d : ℕ) (i : W ⟶ ⨁ fun _ : Fin d ↦ bDeRham p C), Mono i :=
  have ⟨d, i, _⟩ := hW
  ⟨d, i ≫ biproduct.map fun _ ↦ bDeRhamPlusToBDeRham p C, inferInstance⟩

/-- `Hom_VS(W, W') = 0` if `W` has nonnegative and `W'` has negative curvature. -/
theorem hasNonnegativeCurvature.hom_eq_zero (hW : hasNonnegativeCurvature p C W)
    (hW' : hasNegativeCurvature p C W') (f : W ⟶ W') : f = 0 := by
  obtain ⟨d, i, _⟩ := hW'
  refine zero_of_comp_mono i <| biproduct.hom_ext _ _ fun j ↦ ?_
  simpa using hasNonnegativeCurvature_iff.mp hW (f ≫ i ≫ biproduct.π _ j)

/-- A Vector Space of nonnegative and negative curvature is zero. -/
theorem hasNonnegativeCurvature.isZero (hW : hasNonnegativeCurvature p C W)
    (hW' : hasNegativeCurvature p C W) : IsZero W :=
  (IsZero.iff_id_eq_zero W).mpr (hW.hom_eq_zero hW' _)

variable (p C)

/-- `B_dR⁺` has negative curvature. -/
theorem hasNegativeCurvature_bDeRhamPlus : hasNegativeCurvature p C (bDeRhamPlus.{u, v} p C) :=
  hasNegativeCurvature_of_jointly_mono (fun _ : Unit ↦ 𝟙 _) fun _ g hg ↦ by simpa using hg ()

/-- **The constant Vector Space of a finite-dimensional `ℚ_p`-vector space has negative
curvature.** In particular `ℚ_p` has negative curvature. -/
theorem hasNegativeCurvature_const (V : ModuleCat.{v} ℚ_[p]) [Module.Finite ℚ_[p] V] :
    hasNegativeCurvature p C ((Functor.const (SympatheticAlgebra.{u, v} p C)).obj V) := by
  let b := Module.finBasis ℚ_[p] V
  refine hasNegativeCurvature_of_jointly_mono (fun i ↦
    { app Λ := ModuleCat.ofHom ((Algebra.linearMap ℚ_[p] _).comp (b.coord i))
      naturality Λ Λ' f := by ext; simp }) fun T g hg ↦ ?_
  ext Λ x
  refine b.ext_elem fun i ↦ (algebraMap ℚ_[p] (BDeRhamPlus (powerBoundedSubring Λ) p)).injective ?_
  simpa using congr(($(hg i).app Λ).hom x)

variable {p C}

/-- `B_m` is affine. -/
theorem hasAffineCurvature_bDeRhamPlusQuotientPow (m : ℕ) :
    hasAffineCurvature p C (bDeRhamPlusQuotientPow.{u, v} p C m) :=
  prop_bDeRhamPlusQuotientPow (ExactStructure.le_hasFiniteFlag _ _ _ (by simp)) m

/-- **Positive curvature implies nonnegative curvature.** -/
theorem hasPositiveCurvature_le_hasNonnegativeCurvature :
    hasPositiveCurvature.{u, v} p C ≤ hasNonnegativeCurvature p C := fun W hW ↦
  -- A map into `B_dR⁺` is determined by its composites with the maps `B_dR⁺ ⟶ B_m`, and `B_m` is a
  -- successive extension of copies of `𝕍¹`.
  hasNonnegativeCurvature_iff.mpr fun f ↦ hom_ext_bDeRhamPlusToQuotientPow fun m ↦ by
    rw [zero_comp]
    exact hW.hom_eq_zero_of_hasAffineCurvature (hasAffineCurvature_bDeRhamPlusQuotientPow m) _

end NormedAlgebra

section Constants

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (span {(p : powerBoundedSubring C)}) (powerBoundedSubring C)]

/-- The period Vector Space of a finitely generated `B_dR⁺(C)`-module has nonpositive curvature. -/
theorem hasNonpositiveCurvature_periodModule
    (M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p))
    [Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) M] :
    hasNonpositiveCurvature p C (periodModule.{u, v} M) :=
  ⟨M, inferInstance, 𝟙 _, inferInstance⟩

/-- Nonpositive curvature passes to subobjects. -/
instance : (hasNonpositiveCurvature.{u, v} p C).IsClosedUnderSubobjects where
  prop_of_mono f _ := fun ⟨M, hM, i, _⟩ ↦ ⟨M, hM, f ≫ i, inferInstance⟩

instance : (hasNonpositiveCurvature.{u, v} p C).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, .of _ PUnit, inferInstanceAs (Module.Finite _ PUnit), 0,
    (isZero_zero _).mono _⟩

instance : (hasNonpositiveCurvature.{u, v} p C).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _
    fun W W' ⟨M, _, i, _⟩ ⟨M', _, i', _⟩ ↦ by
    have := preservesBinaryBiproducts_of_preservesBiproducts (periodModuleFunctor.{u, v} p C)
    have hM : Module.Finite (BDeRhamPlus (powerBoundedSubring C) p) ↑(M ⊞ M') :=
      .equiv (M := M × M') (ModuleCat.biprodIsoProd M M').symm.toLinearEquiv
    exact ⟨M ⊞ M', hM, biprod.map i i' ≫ ((periodModuleFunctor p C).mapBiprod M M').inv,
      inferInstance⟩

instance : (hasNonpositiveCurvature.{u, v} p C).IsClosedUnderFiniteProducts := .mk'

/-- `B_dR⁺` has nonpositive curvature. -/
theorem hasNonpositiveCurvature_bDeRhamPlus :
    hasNonpositiveCurvature p C (bDeRhamPlus.{u, v} p C) :=
  prop_of_perfectoid fun Λ _ _ _ _ ↦
    have := Λ.small_bDeRhamPlus_base
    let e := Shrink.linearEquiv.{v} (BDeRhamPlus (powerBoundedSubring C) p)
      (BDeRhamPlus (powerBoundedSubring C) p)
    have := Module.Finite.equiv e.symm
    ObjectProperty.prop_of_iso _ (periodModuleSelfIso (M := .of _ _) e)
      (hasNonpositiveCurvature_periodModule _)

/-- Negative curvature implies nonpositive curvature. -/
theorem hasNegativeCurvature_le_hasNonpositiveCurvature :
    hasNegativeCurvature.{u, v} p C ≤ hasNonpositiveCurvature p C := fun _ ⟨_, i, _⟩ ↦
  ObjectProperty.prop_of_mono _ i <| ObjectProperty.prop_of_isLimit_fan _
    (biproduct.isLimit _) fun _ ↦ hasNonpositiveCurvature_bDeRhamPlus

/-- `B_m` has nonpositive curvature. -/
theorem hasNonpositiveCurvature_bDeRhamPlusQuotientPow (m : ℕ) :
    hasNonpositiveCurvature p C (bDeRhamPlusQuotientPow.{u, v} p C m) :=
  have ⟨M, hM, ⟨e⟩⟩ := exists_isFiniteLength_periodModule_iso_bDeRhamPlusQuotientPow p C m
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  ObjectProperty.prop_of_iso _ e (hasNonpositiveCurvature_periodModule M)

/-- `𝕍^d` has nonpositive curvature. -/
theorem hasNonpositiveCurvature_affine (d : ℕ) :
    hasNonpositiveCurvature p C (affine.{u, v} p C d) :=
  prop_affine (ObjectProperty.prop_of_iso _
    (asIso (bDeRhamPlusQuotientPowTheta p C 1 one_ne_zero))
      (hasNonpositiveCurvature_bDeRhamPlusQuotientPow 1)) d

/-- The period Vector Space of a `B_dR⁺(C)`-module of finite length is affine. -/
theorem hasAffineCurvature_periodModule {M : ModuleCat.{v} (BDeRhamPlus (powerBoundedSubring C) p)}
    (hM : IsFiniteLength (BDeRhamPlus (powerBoundedSubring C) p) M) :
    hasAffineCurvature p C (periodModule M) :=
  prop_periodModule_of_isFiniteLength hM (ExactStructure.le_hasFiniteFlag _ _ _ (by simp))

variable {W W' : SympatheticVectorSpace.{u, v} p C}

/-- `Hom_VS(W, W') = 0` if `W` has positive and `W'` has nonpositive curvature. -/
theorem hasPositiveCurvature.hom_eq_zero (hW : hasPositiveCurvature p C W)
    (hW' : hasNonpositiveCurvature p C W') (f : W ⟶ W') : f = 0 := by
  obtain ⟨M, _, i, _⟩ := hW'
  have hM : (ObjectProperty.singleton W).rightOrthogonal (periodModule M) :=
    prop_periodModule_of_finite
      (by simpa [ObjectProperty.rightOrthogonal_iff] using
        hasNonnegativeCurvature_iff.mp (hasPositiveCurvature_le_hasNonnegativeCurvature _ hW))
      (by simpa [ObjectProperty.rightOrthogonal_iff] using hasPositiveCurvature_iff.mp hW)
  exact zero_of_comp_mono i (hM (f ≫ i) (by simp))

/-- A Vector Space of positive and nonpositive curvature is zero. -/
theorem hasPositiveCurvature.isZero (hW : hasPositiveCurvature p C W)
    (hW' : hasNonpositiveCurvature p C W) : IsZero W :=
  (IsZero.iff_id_eq_zero W).mpr (hW.hom_eq_zero hW' _)

end Constants

end TauCeti.SympatheticVectorSpace
