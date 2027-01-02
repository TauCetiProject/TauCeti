/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ScalarAction
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.LinearAlgebra.Exact

/-!
# The long exact cohomology sequence of sheaves of `R`-modules

Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a short exact sequence of sheaves of modules over a commutative ring
`R` on a site. The cohomology `Hⁿ(X, Fᵢ)` of the underlying abelian sheaves over an object `X` is an
`R`-module (`CategoryTheory.Sheaf.cohomologyModule`). This file shows that the connecting maps of
the long exact sequence are `R`-linear, natural and compatible with restriction, and describes the
two lowest cohomology modules of `F₁` by sections of `F₂` and `F₃`: `H⁰(X, F₁)` is the kernel of
`F₂(X) → F₃(X)`, and the cokernel of this map embeds in `H¹(X, F₁)`, with equality if the map `H¹(X,
F₁) → H¹(X, F₂)` is zero, for instance if `H¹(X, F₂) = 0`. The statement in degree zero only needs
that `F₁` is the kernel of `F₂ ⟶ F₃`.

The other statements assume that the underlying sequence of abelian sheaves is short exact. So they
need no sheafification of `R`-modules, and the ring and the objects of the site may lie in any
universes. On a small site, with `R` in the universe of the site, this holds for short exact
sequences of sheaves of `R`-modules, by
`CategoryTheory.Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat`.

## Main definitions

* `CategoryTheory.ShortComplex.ShortExact.cohomologyδLinear`: the connecting map as an `R`-linear
  map.
* `CategoryTheory.ShortComplex.ShortExact.sectionClass`: the class in `H¹(X, F₁)` of a section of
  `F₃` over `X`.
* `CategoryTheory.Sheaf.cohomologyZeroLinearEquivKer`: `H⁰(X, F₁) ≃ ker (F₂(X) → F₃(X))`, if `F₁`
  is the kernel of `F₂ ⟶ F₃`.
* `CategoryTheory.ShortComplex.ShortExact.quotRangeLinearEquivCohomologyOne`: if
  `H¹(X, F₁) → H¹(X, F₂)` is zero, then the cokernel of `F₂(X) → F₃(X)` is `H¹(X, F₁)`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exact_cohomologyMapLinear`,
  `CategoryTheory.ShortComplex.ShortExact.exact_cohomologyMapLinear_cohomologyδLinear` and
  `CategoryTheory.ShortComplex.ShortExact.exact_cohomologyδLinear_cohomologyMapLinear`: the long
  sequence is exact.
* `CategoryTheory.ShortComplex.ShortExact.ker_sectionClass` and
  `CategoryTheory.ShortComplex.ShortExact.range_sectionClass`: a section has class zero exactly when
  it lifts to `F₂(X)`, and the classes of sections are the kernel of `H¹(X, F₁) → H¹(X, F₂)`.

The additive sequence is that of
`TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Basic`.
-/

public section

open CategoryTheory Limits Opposite

-- The names agree with those in `ScalarAction`. Lean sorts the parameters of a universe level by
-- name, and with other names type checking is much slower.
universe u v w w'

noncomputable section

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
  {S T : ShortComplex (Sheaf J (ModuleCat.{v} R))}
  (hS : IsLimit (KernelFork.ofι S.f S.zero)) (hT : IsLimit (KernelFork.ofι T.f T.zero))

/-- **Degree zero**: if `F₁` is the kernel of `F₂ ⟶ F₃`, then `H⁰(X, F₁)` is the kernel of
`F₂(X) → F₃(X)`. -/
def cohomologyZeroLinearEquivKer (X : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} 0 X ≃ₗ[R]
      LinearMap.ker (S.g.hom.app (Opposite.op X)).hom :=
  -- the functor of sections over `X`: it sends `f` to `f.hom.app (op X)` by definition, so the
  -- statements about `S.map Γ` are statements about the maps on sections
  let Γ := sheafToPresheaf J (ModuleCat.{v} R) ⋙
    (evaluation Cᵒᵖ (ModuleCat.{v} R)).obj (Opposite.op X)
  have hΓ : IsLimit (KernelFork.ofι (S.map Γ).f (S.map Γ).zero) := KernelFork.mapIsLimit _ hS Γ
  have hex : Function.Exact (S.f.hom.app (Opposite.op X)).hom (S.g.hom.app (Opposite.op X)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (ShortComplex.exact_of_f_is_kernel _ hΓ)
  Sheaf.cohomologyZeroSectionsLinearEquiv S.X₁ X ≪≫ₗ
    hex.linearEquivOfInjective ((ModuleCat.mono_iff_injective _).mp (mono_of_isLimit_fork hΓ))

/-- `cohomologyZeroLinearEquivKer` sends a class to the image in `F₂(X)` of the corresponding
section of `F₁`. -/
@[simp]
theorem coe_cohomologyZeroLinearEquivKer_apply (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} 0 X) :
    (cohomologyZeroLinearEquivKer hS X x : S.X₂.obj.obj (Opposite.op X)) =
      S.f.hom.app (Opposite.op X) (Sheaf.cohomologyZeroSectionsLinearEquiv S.X₁ X x) := by
  rw [cohomologyZeroLinearEquivKer, LinearEquiv.trans_apply]
  exact Function.Exact.coe_linearEquivOfInjective_apply _ _ _

/-- The identification of `H⁰(X, F₁)` with a kernel is natural in the sequence
`F₁ ⟶ F₂ ⟶ F₃`. -/
theorem coe_cohomologyZeroLinearEquivKer_apply_cohomologyMapLinear (φ : S ⟶ T) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} 0 X) :
    (cohomologyZeroLinearEquivKer hT X (Sheaf.cohomologyMapLinear φ.τ₁ 0 X x) :
        T.X₂.obj.obj (Opposite.op X)) =
      φ.τ₂.hom.app (Opposite.op X) (cohomologyZeroLinearEquivKer hS X x) := by
  rw [coe_cohomologyZeroLinearEquivKer_apply, coe_cohomologyZeroLinearEquivKer_apply]
  refine (congrArg _ (Sheaf.cohomologyZeroSectionsLinearEquiv_cohomologyMapLinear
    φ.τ₁ X x)).trans ?_
  -- composites of morphisms of sheaves are evaluated on sections one at a time, by definition
  exact congr(($(φ.comm₁₂).hom.app (Opposite.op X)) _)

/-- The identification of `H⁰(X, F₁)` with a kernel is compatible with restriction along a morphism
of the site. -/
theorem coe_cohomologyZeroLinearEquivKer_apply_cohomologyRestrictLinear {X Y : C} (i : X ⟶ Y)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} 0 Y) :
    (cohomologyZeroLinearEquivKer hS X (Sheaf.cohomologyRestrictLinear S.X₁ 0 i x) :
        S.X₂.obj.obj (Opposite.op X)) =
      S.X₂.obj.map i.op (cohomologyZeroLinearEquivKer hS Y x) := by
  rw [coe_cohomologyZeroLinearEquivKer_apply, coe_cohomologyZeroLinearEquivKer_apply,
    Sheaf.cohomologyZeroSectionsLinearEquiv_cohomologyRestrictLinear]
  exact NatTrans.naturality_apply S.f.hom i.op _

end CategoryTheory.Sheaf

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
  {S T : ShortComplex (Sheaf J (ModuleCat.{v} R))}
  (hS : (S.map (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact)
  (hT : (T.map (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact)

/-- The connecting map of the underlying abelian sheaves commutes with scalars. It enters as a
variable `δ`, so that the scalar action on `H'` is not unfolded when `cohomologyδLinear` is
elaborated. -/
private theorem cohomologyPresheafδ_smul (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (X : C)
    (δ : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₃).H'.{w'} n₀ X →+
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} n₁ X)
    (hδ : δ = ((hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op X)).hom) (r : R)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₃).H'.{w'} n₀ X) :
    δ (r • x) = r • δ x := by
  -- multiplication by `r` on all three terms is an endomorphism of the short complex
  let φ : S ⟶ S := { τ₁ := r • 𝟙 _, τ₂ := r • 𝟙 _, τ₃ := r • 𝟙 _ }
  rw [Sheaf.cohomology_smul, Sheaf.cohomology_smul, hδ]
  -- this is naturality for `φ`, evaluated on `x` one map at a time
  exact congr(($(cohomologyPresheafδ_naturality hS hS
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapShortComplex.map φ)
    n₀ n₁ h)).app (Opposite.op X) x)

/-- The connecting map `Hⁿ(X, F₃) → Hⁿ⁺¹(X, F₁)` of a short exact sequence of sheaves of
`R`-modules is `R`-linear. Its underlying map is that of the underlying abelian sheaves. -/
def cohomologyδLinear (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (X : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₃).H'.{w'} n₀ X →ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} n₁ X :=
  IsLinearMap.mk' ((hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op X)).hom
    ⟨map_add _, cohomologyPresheafδ_smul hS n₀ n₁ h X _ rfl⟩

/-- The linear connecting map is the connecting map of the underlying abelian sheaves. -/
@[simp]
theorem cohomologyδLinear_apply (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (X : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₃).H'.{w'} n₀ X) :
    cohomologyδLinear hS n₀ n₁ h X x =
      (hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op X) x :=
  (rfl)

/-- The linear connecting map is natural in the short exact sequence. -/
theorem cohomologyδLinear_comp_cohomologyMapLinear (φ : S ⟶ T) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (X : C) :
    (cohomologyδLinear hT n₀ n₁ h X).comp (Sheaf.cohomologyMapLinear.{u, v, w, w'} φ.τ₃ n₀ X) =
      (Sheaf.cohomologyMapLinear φ.τ₁ n₁ X).comp (cohomologyδLinear hS n₀ n₁ h X) := by
  ext x
  simp only [LinearMap.comp_apply, Sheaf.cohomologyMapLinear_apply, cohomologyδLinear_apply]
  -- this is naturality for `φ`, evaluated on `x` one map at a time
  exact congr(($(cohomologyPresheafδ_naturality hS hT
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapShortComplex.map φ)
    n₀ n₁ h)).app (Opposite.op X) x)

/-- The linear connecting map commutes with restriction along a morphism of the site. -/
theorem cohomologyδLinear_comp_cohomologyRestrictLinear (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) {X Y : C}
    (i : X ⟶ Y) :
    (cohomologyδLinear hS n₀ n₁ h X).comp
        (Sheaf.cohomologyRestrictLinear.{u, v, w, w'} S.X₃ n₀ i) =
      (Sheaf.cohomologyRestrictLinear S.X₁ n₁ i).comp (cohomologyδLinear hS n₀ n₁ h Y) := by
  ext x
  simp only [LinearMap.comp_apply, Sheaf.cohomologyRestrictLinear_apply, cohomologyδLinear_apply]
  -- the connecting map is a morphism of presheaves, evaluated on `x` one map at a time
  exact congr($((hS.cohomologyPresheafδ n₀ n₁ h).naturality i.op) x)

include hS in
/-- The linear long exact cohomology sequence is exact at `Hⁿ(X, F₂)`. -/
theorem exact_cohomologyMapLinear (n : ℕ) (X : C) :
    Function.Exact (Sheaf.cohomologyMapLinear.{u, v, w, w'} S.f n X)
      (Sheaf.cohomologyMapLinear.{u, v, w, w'} S.g n X) := fun x ↦ by
  simp only [Set.mem_range, Sheaf.cohomologyMapLinear_apply]
  exact (exact_iff_forall_function_exact _).mp (exact_map_cohomologyPresheafFunctor.{w'} hS n)
    (Opposite.op X) x

/-- The linear long exact cohomology sequence is exact at `Hⁿ(X, F₃)`. -/
theorem exact_cohomologyMapLinear_cohomologyδLinear (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (X : C) :
    Function.Exact (Sheaf.cohomologyMapLinear.{u, v, w, w'} S.g n₀ X)
      (cohomologyδLinear hS n₀ n₁ h X) := fun x ↦ by
  simp only [Set.mem_range, Sheaf.cohomologyMapLinear_apply, cohomologyδLinear_apply]
  exact (exact_iff_forall_function_exact _).mp (exact_map_g_cohomologyPresheafδ.{w'} hS n₀ n₁ h)
    (Opposite.op X) x

/-- The linear long exact cohomology sequence is exact at `Hⁿ⁺¹(X, F₁)`. -/
theorem exact_cohomologyδLinear_cohomologyMapLinear (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (X : C) :
    Function.Exact (cohomologyδLinear hS n₀ n₁ h X)
      (Sheaf.cohomologyMapLinear.{u, v, w, w'} S.f n₁ X) := fun x ↦ by
  simp only [Set.mem_range, Sheaf.cohomologyMapLinear_apply, cohomologyδLinear_apply]
  exact (exact_iff_forall_function_exact _).mp (exact_cohomologyPresheafδ_map_f.{w'} hS n₀ n₁ h)
    (Opposite.op X) x

/-! ### Degrees zero and one in terms of sections -/

/-- The class in `H¹(X, F₁)` of a section of `F₃` over `X`: the obstruction to lifting it to a
section of `F₂`. -/
def sectionClass (X : C) : S.X₃.obj.obj (Opposite.op X) →ₗ[R]
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} 1 X :=
  cohomologyδLinear hS 0 1 rfl X ∘ₗ
    (Sheaf.cohomologyZeroSectionsLinearEquiv S.X₃ X).symm.toLinearMap

/-- The class of a section is its image under the connecting map. -/
theorem sectionClass_apply (X : C) (s : S.X₃.obj.obj (Opposite.op X)) :
    sectionClass hS X s =
      cohomologyδLinear hS 0 1 rfl X ((Sheaf.cohomologyZeroSectionsLinearEquiv S.X₃ X).symm s) :=
  (rfl)

/-- A section of `F₃` over `X` has class zero exactly when it lifts to a section of `F₂`. -/
theorem ker_sectionClass (X : C) :
    LinearMap.ker (sectionClass hS X) =
      LinearMap.range (S.g.hom.app (Opposite.op X)).hom :=
  -- this is the exactness at `H⁰(X, F₃)`, with the groups in degree zero replaced by sections
  (Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := Sheaf.cohomologyZeroSectionsLinearEquiv S.X₂ X)
    (e₂ := Sheaf.cohomologyZeroSectionsLinearEquiv S.X₃ X) (e₃ := LinearEquiv.refl R _)
    (LinearMap.ext fun y ↦
      (Sheaf.cohomologyZeroSectionsLinearEquiv_cohomologyMapLinear S.g X y).symm)
    (LinearMap.ext fun y ↦ by simp [sectionClass_apply])
    (exact_cohomologyMapLinear_cohomologyδLinear hS 0 1 rfl X)).linearMap_ker_eq

/-- The classes of sections of `F₃` are the classes in `H¹(X, F₁)` that vanish in `H¹(X, F₂)`. -/
theorem range_sectionClass (X : C) :
    LinearMap.range (sectionClass hS X) =
      LinearMap.ker (Sheaf.cohomologyMapLinear.{u, v, w, w'} S.f 1 X) := by
  rw [sectionClass, LinearEquiv.range_comp,
    (exact_cohomologyδLinear_cohomologyMapLinear hS 0 1 rfl X).linearMap_ker_eq]

/-- The class of a section is natural in the short exact sequence. -/
theorem sectionClass_naturality (φ : S ⟶ T) (X : C) :
    (sectionClass hT X).comp (φ.τ₃.hom.app (Opposite.op X)).hom =
      (Sheaf.cohomologyMapLinear φ.τ₁ 1 X).comp (sectionClass hS X) := by
  ext s
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sectionClass_apply, sectionClass_apply]
  exact (congrArg _ (Sheaf.cohomologyMapLinear_cohomologyZeroSectionsLinearEquiv_symm
    φ.τ₃ X s).symm).trans
      (LinearMap.congr_fun (cohomologyδLinear_comp_cohomologyMapLinear hS hT φ 0 1 rfl X) _)

/-- The class of a section commutes with restriction along a morphism of the site. -/
theorem sectionClass_map {X Y : C} (i : X ⟶ Y) (s : S.X₃.obj.obj (Opposite.op Y)) :
    sectionClass.{u, v, w, w'} hS X (S.X₃.obj.map i.op s) =
      Sheaf.cohomologyRestrictLinear S.X₁ 1 i (sectionClass hS Y s) := by
  rw [sectionClass_apply, sectionClass_apply,
    ← Sheaf.cohomologyRestrictLinear_cohomologyZeroSectionsLinearEquiv_symm]
  exact LinearMap.congr_fun (cohomologyδLinear_comp_cohomologyRestrictLinear hS 0 1 rfl i) _

/-- If the map `H¹(X, F₁) → H¹(X, F₂)` is zero, for instance if `H¹(X, F₂) = 0`, then every class in
`H¹(X, F₁)` is the class of a section of `F₃`. -/
theorem sectionClass_surjective (X : C)
    (h : Sheaf.cohomologyMapLinear.{u, v, w, w'} S.f 1 X = 0) :
    Function.Surjective (sectionClass hS X) := by
  rw [← LinearMap.range_eq_top, range_sectionClass, h, LinearMap.ker_zero]

/-- **Degree one**: if the map `H¹(X, F₁) → H¹(X, F₂)` is zero, for instance if `H¹(X, F₂) = 0`,
then `H¹(X, F₁)` is the cokernel of `F₂(X) → F₃(X)`. -/
def quotRangeLinearEquivCohomologyOne (X : C)
    (h : Sheaf.cohomologyMapLinear.{u, v, w, w'} S.f 1 X = 0) :
    (S.X₃.obj.obj (Opposite.op X) ⧸ LinearMap.range (S.g.hom.app (Opposite.op X)).hom) ≃ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj S.X₁).H'.{w'} 1 X :=
  (LinearMap.exact_iff.mpr (ker_sectionClass hS X)).linearEquivOfSurjective
    (sectionClass_surjective hS X h)

/-- `quotRangeLinearEquivCohomologyOne` sends the residue class of a section to its class. -/
@[simp]
theorem quotRangeLinearEquivCohomologyOne_mk (X : C)
    (h : Sheaf.cohomologyMapLinear.{u, v, w, w'} S.f 1 X = 0)
    (s : S.X₃.obj.obj (Opposite.op X)) :
    quotRangeLinearEquivCohomologyOne hS X h (Submodule.Quotient.mk s) = sectionClass hS X s := by
  rw [quotRangeLinearEquivCohomologyOne, Function.Exact.linearEquivOfSurjective_apply]
  exact Submodule.liftQ_apply _ _ _

end CategoryTheory.ShortComplex.ShortExact
