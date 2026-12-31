/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Basic
public import TauCeti.LinearAlgebra.Pi

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Sympathetic Vector Spaces

Let `C` be a normed field which is a `ℚ_p`-algebra. A *sympathetic Vector Space* over `C` is a
covariant functor from the category `TauCeti.SympatheticAlgebra p C` of sympathetic algebras to
`ℚ_p`-vector spaces. These functors, with natural transformations as morphisms, form an abelian
category in which a short complex is short exact exactly when it is short exact after evaluation
at every sympathetic algebra (`CategoryTheory.ShortComplex.shortExact_iff_forall_evaluation`).
A Banach–Colmez space is the quotient, by a finite-dimensional constant Vector Space, of an
extension of some `𝕍^d : Λ ↦ Λ^d` (`TauCeti.SympatheticVectorSpace.affine`) by a
finite-dimensional constant Vector Space. The morphisms of Vector Spaces are only `ℚ_p`-linear:
the `C`-structure of `Λ^d` is not part of the functor.

## Main definitions

* `TauCeti.SympatheticVectorSpace p C`: sympathetic Vector Spaces, the functors from sympathetic
  algebras to `ℚ_p`-vector spaces.
* `TauCeti.SympatheticVectorSpace.affineModule p C d`: the functor `Λ ↦ Λ^d` to `C`-modules, a
  continuous algebra map acting in every coordinate.
* `TauCeti.SympatheticVectorSpace.affine p C d`: the sympathetic Vector Space `𝕍^d : Λ ↦ Λ^d`.

## Main results

* `TauCeti.SympatheticVectorSpace.isZero_affine_zero`: `𝕍^0` is zero.
* `TauCeti.SympatheticVectorSpace.affineAddIso`: `𝕍^(d + e) ≅ 𝕍^d ⊞ 𝕍^e`, coordinatewise; its
  components are described by `TauCeti.SympatheticVectorSpace.affineAddIso_hom_app_fst`,
  `TauCeti.SympatheticVectorSpace.affineAddIso_hom_app_snd`,
  `TauCeti.SympatheticVectorSpace.inl_app_affineAddIso_inv_app` and
  `TauCeti.SympatheticVectorSpace.inr_app_affineAddIso_inv_app`.
* `TauCeti.SympatheticVectorSpace.prop_affine`: a property of Vector Spaces which contains zero and
  `𝕍¹` and is closed under binary products contains every `𝕍^d`.
* `TauCeti.SympatheticVectorSpace.app_ne_zero_of_app_ne_zero`: a value of a map from a constant
  Vector Space into `𝕍^d` that is nonzero over one sympathetic algebra is nonzero over every
  other one: transport it through a `C`-valued point and the structure map.
* `TauCeti.SympatheticVectorSpace.mono_of_injective_app`: so a map from a constant Vector Space
  into `𝕍^d` that is injective over one sympathetic algebra is a monomorphism.
* `TauCeti.SympatheticVectorSpace.mono_of_finrank_eq_one`: in particular, a nonzero map from a
  constant line into `𝕍^d` is a monomorphism.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439,
  §2.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.1.1.
-/

public section

universe u v

open CategoryTheory Limits

namespace TauCeti

variable (p : ℕ) (C : Type u) [NormedField C]

section

variable [Fact p.Prime]

/-- **Sympathetic Vector Spaces** over `C`: covariant functors from sympathetic `C`-algebras to
`ℚ_p`-vector spaces. Their morphisms are the natural transformations, which are `ℚ_p`-linear at
every sympathetic algebra. -/
abbrev SympatheticVectorSpace :=
  SympatheticAlgebra.{u, v} p C ⥤ ModuleCat.{v} ℚ_[p]

end

namespace SympatheticVectorSpace

/-- The functor `Λ ↦ Λ^d` from sympathetic algebras to `C`-modules: a continuous algebra map acts
in every coordinate. It is `TauCeti.SympatheticVectorSpace.affine p C d` with its `C`-linear
structure. -/
@[simps]
abbrev affineModule (d : ℕ) : SympatheticAlgebra.{u, v} p C ⥤ ModuleCat.{v} C where
  obj Λ := ModuleCat.of C (Fin d → Λ)
  map f := ModuleCat.ofHom ((f.hom : _ →ₐ[C] _).toLinearMap.compLeft (Fin d))

/-- The coordinate splitting of `Λ^(d + e)` into its first `d` and its last `e` coordinates, as
a biproduct bicone of `C`-module-valued functors. -/
private abbrev affineModuleBicone (d e : ℕ) :
    BinaryBicone (affineModule.{u, v} p C d) (affineModule.{u, v} p C e) where
  pt := affineModule p C (d + e)
  fst := { app Λ := ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.castAdd e)) }
  snd := { app Λ := ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.natAdd d)) }
  inl :=
    { app Λ := ModuleCat.ofHom
        ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inl C _ _)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp }
  inr :=
    { app Λ := ModuleCat.ofHom
        ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inr C _ _)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp }
  inl_fst := by ext; simp
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp

/-- The two coordinate projections of `Λ^(d + e)`, followed by the matching inclusions, add up to
the identity. -/
private theorem affineModuleBicone_total (d e : ℕ) :
    (affineModuleBicone p C d e).fst ≫ (affineModuleBicone p C d e).inl +
      (affineModuleBicone p C d e).snd ≫ (affineModuleBicone p C d e).inr = 𝟙 _ := by
  refine NatTrans.ext <| funext fun Λ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

variable [Fact p.Prime] [Algebra ℚ_[p] C]

/-- **The sympathetic Vector Space `𝕍^d`**: `Λ ↦ Λ^d` as a `ℚ_p`-vector space, a continuous
algebra map acting in every coordinate. -/
noncomputable abbrev affine (d : ℕ) : SympatheticVectorSpace.{u, v} p C :=
  affineModule p C d ⋙ ModuleCat.restrictScalars (algebraMap ℚ_[p] C)

variable {p C} in
/-- A continuous algebra map `f : Λ → Λ'` acts on `𝕍^d` coordinatewise. -/
theorem affine_map_apply (d : ℕ) {Λ Λ' : SympatheticAlgebra.{u, v} p C} (f : Λ ⟶ Λ')
    (x : Fin d → Λ) (i : Fin d) :
    (((affine p C d).map f).hom x : Fin d → Λ') i = f.hom (x i) :=
  (rfl)

/-- `𝕍^0` is the zero Vector Space. -/
theorem isZero_affine_zero : IsZero (affine.{u, v} p C 0) :=
  Functor.isZero _ fun Λ => (ModuleCat.restrictScalars _).map_isZero
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of C (Fin 0 → Λ)))

/-- **`𝕍^(d + e) ≅ 𝕍^d ⊞ 𝕍^e`**: the first `d` and the last `e` coordinates split `Λ^(d + e)`
naturally in the sympathetic algebra `Λ`. -/
noncomputable def affineAddIso (d e : ℕ) :
    affine.{u, v} p C (d + e) ≅ affine.{u, v} p C d ⊞ affine.{u, v} p C e :=
  have := preservesBinaryBiproduct_of_preservesBiproduct
    ((Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{v} (algebraMap ℚ_[p] C)))
    (affineModule p C d) (affineModule p C e)
  biprod.uniqueUpToIso _ _ <| isBinaryBilimitOfPreserves
    ((Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{v} (algebraMap ℚ_[p] C)))
    (isBinaryBilimitOfTotal _ (affineModuleBicone_total p C d e))

/-- The first component of `TauCeti.SympatheticVectorSpace.affineAddIso` keeps the first `d`
coordinates. -/
@[reassoc (attr := simp)]
theorem affineAddIso_hom_app_fst (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (affineAddIso p C d e).hom.app Λ ≫
        (biprod.fst : affine.{u, v} p C d ⊞ affine.{u, v} p C e ⟶ _).app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.castAdd e))) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

/-- The second component of `TauCeti.SympatheticVectorSpace.affineAddIso` keeps the last `e`
coordinates. -/
@[reassoc (attr := simp)]
theorem affineAddIso_hom_app_snd (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (affineAddIso p C d e).hom.app Λ ≫
        (biprod.snd : affine.{u, v} p C d ⊞ affine.{u, v} p C e ⟶ _).app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom (LinearMap.funLeft C Λ (Fin.natAdd d))) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

/-- The inverse of `TauCeti.SympatheticVectorSpace.affineAddIso` sends `x ∈ Λ^d` in the first
summand to `Fin.append x 0`. -/
@[reassoc (attr := simp)]
theorem inl_app_affineAddIso_inv_app (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (biprod.inl : affine.{u, v} p C d ⟶ affine.{u, v} p C d ⊞ affine.{u, v} p C e).app Λ ≫
        (affineAddIso p C d e).inv.app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom
          ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inl C _ _)) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

/-- The inverse of `TauCeti.SympatheticVectorSpace.affineAddIso` sends `y ∈ Λ^e` in the second
summand to `Fin.append 0 y`. -/
@[reassoc (attr := simp)]
theorem inr_app_affineAddIso_inv_app (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (biprod.inr : affine.{u, v} p C e ⟶ affine.{u, v} p C d ⊞ affine.{u, v} p C e).app Λ ≫
        (affineAddIso p C d e).inv.app Λ =
      (ModuleCat.restrictScalars (algebraMap ℚ_[p] C)).map
        (ModuleCat.ofHom
          ((LinearEquiv.piFinAppend C Λ d e).symm.toLinearMap ∘ₗ LinearMap.inr C _ _)) := by
  rw [← NatTrans.comp_app]
  simp [affineAddIso]

variable {p C} in
/-- A property of Vector Spaces which contains zero and `𝕍¹` and is closed under binary products
contains `𝕍^d` for every `d`. -/
theorem prop_affine {P : ObjectProperty (SympatheticVectorSpace.{u, v} p C)} [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] (h : P (affine p C 1)) (d : ℕ) : P (affine p C d) := by
  have := P.isClosedUnderIsomorphisms_of_containsZero
  induction d with
  | zero => exact P.prop_of_isZero (isZero_affine_zero p C)
  | succ d ih =>
    exact P.prop_of_iso (affineAddIso p C d 1).symm
      (P.prop_biprod_of_isClosedUnderBinaryProducts ih h)

section ConstantLine

variable {p C}

/-- A natural map from a constant Vector Space into `𝕍^d` that does not vanish at a vector `x` over
one sympathetic algebra does not vanish at `x` over any sympathetic algebra. -/
theorem app_ne_zero_of_app_ne_zero {d : ℕ} {V : ModuleCat.{v} ℚ_[p]}
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    {Λ₀ : SympatheticAlgebra.{u, v} p C} {x : V} (hx : (f.app Λ₀).hom x ≠ 0)
    (Λ : SympatheticAlgebra.{u, v} p C) : (f.app Λ).hom x ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ((f.app Λ₀).hom x : Fin d → Λ₀) i ≠ 0 :=
    not_forall.mp fun h ↦ hx (funext h)
  obtain ⟨φ, hφ⟩ := Λ₀.isSympathetic.exists_apply_ne_zero _ hi
  have : Nontrivial Λ := Λ.isSympathetic.nontrivial
  -- The continuous algebra map `Λ₀ → C → Λ` through the point `φ` and the structure map.
  let u : Λ₀ ⟶ Λ := SympatheticAlgebra.ofHom
    ((⟨Algebra.ofId C Λ, continuous_algebraMap C Λ⟩ : C →A[C] Λ).comp φ)
  have hnat :
      (f.app Λ).hom x = ((SympatheticVectorSpace.affine p C d).map u).hom ((f.app Λ₀).hom x) := by
    simpa using NatTrans.naturality_apply f u x
  intro h
  have h0 : u.hom (((f.app Λ₀).hom x : Fin d → Λ₀) i) = 0 := by
    refine (affine_map_apply d u ((f.app Λ₀).hom x) i).symm.trans ?_
    rw [← hnat]
    exact congrFun (h : ((f.app Λ).hom x : Fin d → Λ) = 0) i
  exact hφ ((algebraMap C Λ).injective (by simpa [u] using h0))

/-- **A map from a constant Vector Space into `𝕍^d` that is injective over one sympathetic
algebra is a monomorphism.** -/
theorem mono_of_injective_app {d : ℕ} {V : ModuleCat.{v} ℚ_[p]}
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    {Λ₀ : SympatheticAlgebra.{u, v} p C} (h : Function.Injective (f.app Λ₀).hom) : Mono f := by
  have (Λ : SympatheticAlgebra.{u, v} p C) : Mono (f.app Λ) := by
    refine (ModuleCat.mono_iff_injective _).mpr
      ((injective_iff_map_eq_zero (f.app Λ).hom).mpr fun x hx ↦ ?_)
    by_contra hx0
    exact app_ne_zero_of_app_ne_zero f ((map_ne_zero_iff _ h).mpr hx0) Λ hx
  exact NatTrans.mono_of_mono_app f

/-- **A nonzero map from a constant line into `𝕍^d` is a monomorphism.** -/
theorem mono_of_finrank_eq_one {d : ℕ} {V : ModuleCat.{v} ℚ_[p]} (hV : Module.finrank ℚ_[p] V = 1)
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    (hf : f ≠ 0) : Mono f := by
  have : IsSimpleModule ℚ_[p] V := isSimpleModule_iff_finrank_eq_one.mpr hV
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀, f.app Λ₀ ≠ 0 := by
    by_contra! h
    exact hf (NatTrans.ext (funext h))
  exact mono_of_injective_app f
    ((LinearMap.injective_or_eq_zero (M := V) (f.app Λ₀).hom).resolve_right
      fun h ↦ hΛ₀ (ModuleCat.hom_ext h))

end ConstantLine

end SympatheticVectorSpace

end TauCeti
