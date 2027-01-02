/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.LinearAlgebra.Exact
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# The long exact cohomology sequence of a short exact sequence of sheaves of modules

`TauCeti/AlgebraicGeometry/Cohomology/Basic.lean` defines the cohomology `Hⁿ(X, M)` of a sheaf
of modules on a scheme. This file adds the long exact sequence attached to a short exact
sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of `𝒪_X`-modules,

`0 ⟶ H⁰(X, M₁) ⟶ H⁰(X, M₂) ⟶ H⁰(X, M₃) ⟶ H¹(X, M₁) ⟶ H¹(X, M₂) ⟶ ⋯`

together with its consequences for global sections. Where
`TauCeti/AlgebraicGeometry/Cohomology/MayerVietoris.lean` varies the open subset, this file
varies the coefficients.

## Main declarations

* `Scheme.Modules.cohomologyMap`, a morphism of sheaves of modules as a map on cohomology;
* `Scheme.Modules.cohomologyδ`, the connecting map `Hⁿ⁰(X, M₃) ⟶ Hⁿ¹(X, M₁)`, together with the
  three exactness statements `Scheme.Modules.exact_cohomologyMap_cohomologyMap`,
  `Scheme.Modules.exact_cohomologyMap_cohomologyδ` and
  `Scheme.Modules.exact_cohomologyδ_cohomologyMap`;
* `Scheme.Modules.cohomologyMap_injective`, the injectivity in degree zero at which the sequence
  starts, and `Scheme.Modules.cohomologyMap_surjective`, the surjectivity it gives when the next
  cohomology group of `M₁` vanishes, and `Scheme.Modules.cohomologyMap_f_bijective`, the
  bijectivity of `Hⁿ(X, M₁) → Hⁿ(X, M₂)` when the adjacent cohomology groups of `M₃` vanish;
* `Scheme.Modules.subsingleton_cohomology_X₂`, `Scheme.Modules.subsingleton_cohomology_X₃` and
  `Scheme.Modules.subsingleton_cohomology_X₁`, the vanishing consequences, and
  `Scheme.Modules.cohomologyδ_surjective` and `Scheme.Modules.cohomologyδ_bijective`, the
  connecting map is onto, or bijective, when the adjacent cohomology of `M₂` vanishes;
* `Scheme.Modules.finite_cohomology_X₁`, `Scheme.Modules.finite_cohomology_X₂` and
  `Scheme.Modules.finite_cohomology_X₃`: in the long exact sequence, a cohomology group is
  finitely generated when the preceding group is finitely generated and the following group
  is Noetherian;
* `Scheme.Modules.cohomologyMap_comp_surjective` and
  `Scheme.Modules.cohomologyMap_surjective_of_kernel_of_cokernel`: a morphism is surjective on `Hⁿ`
  if its kernel has no cohomology in degree `n + 1` and its cokernel has none in degree `n`;
* `Scheme.Modules.finite_cohomology_zero_of_mono` and
  `Scheme.Modules.finite_cohomology_of_kernel_cokernel`:
  over a Noetherian base, finiteness transfers along a monomorphism in degree zero and along a
  morphism with finite cohomology of its kernel, cokernel and target in all degrees;
* `Scheme.Modules.sections_surjective`: global sections are exact on the right as soon as
  `H¹(X, M₁)` vanishes. This is the form in which the sequence is normally used. Sections over
  every open are left exact, by `AlgebraicGeometry.Scheme.Modules.exact_app_of_mono`;
* `CategoryTheory.ShortComplex.ShortExact.cohomologyMap_f_injective`: if `Hⁿ⁰(X, M₂) → Hⁿ⁰(X, M₃)`
  is surjective, then `Hⁿ¹(X, M₁) → Hⁿ¹(X, M₂)` is injective;
* `CategoryTheory.ShortComplex.Exact.cohomologyMap_f_one_injective`: if every global section of `M₃`
  lifts to `M₂`, then `H¹(X, M₁) → H¹(X, M₂)` is injective, even if `M₂ ⟶ M₃` is not an epimorphism;
* `Scheme.Modules.cohomologyδ_naturality`, the naturality of the connecting map in the short
  exact sequence, and the linearity it gives: `Scheme.Modules.cohomologyδLinear` over the ring
  of global functions and `Scheme.Modules.cohomologyδBaseLinear` over the base ring of a scheme
  over a commutative ring. The maps induced by morphisms of sheaves are already linear, so this
  makes the whole long exact sequence one of modules; a dimension count in it needs that.
  `Scheme.Modules.coe_cohomologyMapBaseLinear` and `Scheme.Modules.coe_cohomologyδBaseLinear`
  identify the underlying maps. The base-linear sequence has natural connecting maps
  (`cohomologyδBaseLinear_naturality`) and is exact at all three terms
  (`exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear`,
  `exact_cohomologyMapBaseLinear_cohomologyδBaseLinear` and
  `exact_cohomologyδBaseLinear_cohomologyMapBaseLinear`).

Additivity of the Euler characteristic, and with it Riemann-Roch, rest on this sequence. The
sequence itself is Mathlib's `CategoryTheory.Sheaf.H.longSequence`, repackaged in
`TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence`; exactness of forgetting the
module structures is in `TauCeti.AlgebraicGeometry.Modules.Sheaf`, and the comparison of
degree-zero cohomology with global sections is `Scheme.Modules.cohomologyZeroEquiv`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Scheme.Modules

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- A morphism of sheaves of modules on a scheme, as a map on degree-`n` cohomology. -/
def cohomologyMap {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    Cohomology M n →+ Cohomology N n :=
  CategoryTheory.Sheaf.H.map ((toSheaf X).map f) n

/-- The map induced on cohomology by a morphism of sheaves of modules is the map induced by the
underlying morphism of abelian sheaves. -/
lemma cohomologyMap_eq {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    cohomologyMap f n = CategoryTheory.Sheaf.H.map ((toSheaf X).map f) n :=
  (rfl)

/-- The identity morphism of a sheaf of modules induces the identity on cohomology. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMap_id (M : X.Modules) (n : ℕ) :
    cohomologyMap (𝟙 M) n = AddMonoidHom.id _ := by
  ext x
  rw [cohomologyMap_eq, CategoryTheory.Functor.map_id]
  exact CategoryTheory.Sheaf.H.map_id_apply x

@[simp]
lemma cohomologyFunctor_map {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    (cohomologyFunctor X n).map f = AddCommGrpCat.ofHom (cohomologyMap f n) :=
  by
    rw [cohomologyMap.eq_def]
    rfl

/-- Under the identification of degree-zero cohomology with global sections, the map induced on
cohomology by a morphism of sheaves of modules is the map induced on global sections. -/
@[simp]
lemma cohomologyZeroEquiv_cohomologyMap {M N : X.Modules} (f : M ⟶ N) (x : Cohomology M 0) :
    cohomologyZeroEquiv N (cohomologyMap f 0 x) = f.app ⊤ (cohomologyZeroEquiv M x) :=
  by
    have hx : (cohomologyFunctor X 0).map f x = cohomologyMap f 0 x := by
      exact congrArg
        (fun g : (cohomologyFunctor X 0).obj M ⟶ (cohomologyFunctor X 0).obj N ↦ g x)
        (cohomologyFunctor_map f 0)
    rw [← hx]
    exact cohomologyZeroEquiv_naturality f x

/-- The global-functions-linear cohomology map has the underlying additive cohomology map. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapLinear {M N : X.Modules}
    (f : M ⟶ N) (n : ℕ) :
    ⇑(cohomologyMapLinear f n) = ⇑(cohomologyMap f n) := by
  funext x
  rw [cohomologyMapLinear_apply, cohomologyFunctor_map]
  exact AddCommGrpCat.ofHom_apply (cohomologyMap f n) x

/-- A monomorphism of sheaves of modules is injective on cohomology in degree zero. -/
theorem cohomologyMap_injective {M N : X.Modules} (f : M ⟶ N) [Mono f] :
    Function.Injective (cohomologyMap f 0) :=
  CategoryTheory.Sheaf.H.map_injective ((toSheaf X).map f)

/-- An isomorphism of sheaves of modules induces a bijection on cohomology in every degree. -/
theorem cohomologyMap_bijective_of_isIso {M N : X.Modules} (f : M ⟶ N) [IsIso f] (n : ℕ) :
    Function.Bijective (cohomologyMap f n) :=
  CategoryTheory.Sheaf.H.map_bijective_of_isIso ((toSheaf X).map f) n

/-- Multiplication by a global function on cohomology is the map induced by multiplication by
that function on the coefficient sheaf. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMap_globalSectionsSmul_apply (M : X.Modules)
    (i : ℕ) (r : Γ(X, ⊤)) (x : Cohomology M i) :
    cohomologyMap (globalSectionsSmul M r) i x = r • x := by
  rw [cohomology_smul, cohomologyFunctor_map]
  rfl

section ShortExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS

/-- The connecting map `Hⁿ⁰(X, M₃) →+ Hⁿ¹(X, M₁)` of the long exact cohomology sequence of a
short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of sheaves of modules. -/
def cohomologyδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Cohomology S.X₃ n₀ →+ Cohomology S.X₁ n₁ :=
  CategoryTheory.Sheaf.H.δ (shortExact_map_toSheaf hS) n₀ n₁ h

/-- The connecting map is the connecting map of the underlying short exact sequence of abelian
sheaves. -/
lemma cohomologyδ_eq (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    cohomologyδ hS n₀ n₁ h = CategoryTheory.Sheaf.H.δ (shortExact_map_toSheaf hS) n₀ n₁ h :=
  (rfl)

/-- The long exact cohomology sequence is exact at `Hⁿ(X, M₂)`. -/
theorem exact_cohomologyMap_cohomologyMap (n : ℕ) :
    Function.Exact (cohomologyMap S.f n) (cohomologyMap S.g n) :=
  CategoryTheory.Sheaf.H.exact_map_map (shortExact_map_toSheaf hS) n

/-- The long exact cohomology sequence is exact at `Hⁿ⁰(X, M₃)`. -/
theorem exact_cohomologyMap_cohomologyδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (cohomologyMap S.g n₀) (cohomologyδ hS n₀ n₁ h) :=
  CategoryTheory.Sheaf.H.exact_map_δ (shortExact_map_toSheaf hS) n₀ n₁ h

/-- The long exact cohomology sequence is exact at `Hⁿ¹(X, M₁)`. -/
theorem exact_cohomologyδ_cohomologyMap (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (cohomologyδ hS n₀ n₁ h) (cohomologyMap S.f n₁) :=
  CategoryTheory.Sheaf.H.exact_δ_map (shortExact_map_toSheaf hS) n₀ n₁ h

/-- If `Hⁿ¹(X, M₁)` vanishes, then `Hⁿ⁰(X, M₂) →+ Hⁿ⁰(X, M₃)` is surjective. -/
theorem cohomologyMap_surjective (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₁ : Subsingleton (Cohomology S.X₁ n₁)) :
    Function.Surjective (cohomologyMap S.g n₀) :=
  CategoryTheory.Sheaf.H.map_g_surjective (shortExact_map_toSheaf hS) n₀ n₁ h h₁

/-- If `Hⁿ⁰(X, M₂) →+ Hⁿ⁰(X, M₃)` is surjective, then `Hⁿ¹(X, M₁) →+ Hⁿ¹(X, M₂)` is injective,
where `n₀ + 1 = n₁`. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.cohomologyMap_f_injective (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) (hg : Function.Surjective (cohomologyMap S.g n₀)) :
    Function.Injective (cohomologyMap S.f n₁) :=
  (shortExact_map_toSheaf hS).sheafHMap_f_injective n₀ n₁ h hg

/-- If `Hⁿ⁰(X, M₃)` and `Hⁿ¹(X, M₃)` vanish, then `Hⁿ¹(X, M₁) →+ Hⁿ¹(X, M₂)` is bijective. -/
theorem cohomologyMap_f_bijective (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (_ : Subsingleton (Cohomology S.X₃ n₀)) (h₁ : Subsingleton (Cohomology S.X₃ n₁)) :
    Function.Bijective (cohomologyMap S.f n₁) :=
  ⟨hS.cohomologyMap_f_injective n₀ n₁ h (Function.surjective_to_subsingleton _),
    fun y ↦ (exact_cohomologyMap_cohomologyMap hS n₁ y).mp (h₁.elim _ _)⟩

/-- If `Hⁿ(X, M₁)` and `Hⁿ(X, M₃)` vanish, then so does `Hⁿ(X, M₂)`. -/
theorem subsingleton_cohomology_X₂ (n : ℕ) (h₁ : Subsingleton (Cohomology S.X₁ n))
    (h₃ : Subsingleton (Cohomology S.X₃ n)) : Subsingleton (Cohomology S.X₂ n) :=
  CategoryTheory.Sheaf.H.subsingleton_X₂ (shortExact_map_toSheaf hS) n h₁ h₃

/-- If `Hⁿ⁰(X, M₂)` and `Hⁿ¹(X, M₁)` vanish, then so does `Hⁿ⁰(X, M₃)`. -/
theorem subsingleton_cohomology_X₃ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₂ : Subsingleton (Cohomology S.X₂ n₀)) (h₁ : Subsingleton (Cohomology S.X₁ n₁)) :
    Subsingleton (Cohomology S.X₃ n₀) :=
  CategoryTheory.Sheaf.H.subsingleton_X₃ (shortExact_map_toSheaf hS) n₀ n₁ h h₂ h₁

/-- If `Hⁿ⁰(X, M₃)` and `Hⁿ¹(X, M₂)` vanish, then so does `Hⁿ¹(X, M₁)`. -/
theorem subsingleton_cohomology_X₁ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₃ : Subsingleton (Cohomology S.X₃ n₀)) (h₂ : Subsingleton (Cohomology S.X₂ n₁)) :
    Subsingleton (Cohomology S.X₁ n₁) :=
  CategoryTheory.Sheaf.H.subsingleton_X₁ (shortExact_map_toSheaf hS) n₀ n₁ h h₃ h₂

/-- If `Hⁿ¹(X, M₂)` vanishes, then the connecting map `Hⁿ⁰(X, M₃) →+ Hⁿ¹(X, M₁)` is
surjective. -/
theorem cohomologyδ_surjective (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₂ : Subsingleton (Cohomology S.X₂ n₁)) : Function.Surjective (cohomologyδ hS n₀ n₁ h) :=
  CategoryTheory.Sheaf.H.δ_surjective (shortExact_map_toSheaf hS) n₀ n₁ h h₂

/-- If `Hⁿ⁰(X, M₂)` and `Hⁿ¹(X, M₂)` vanish, then the connecting map
`Hⁿ⁰(X, M₃) →+ Hⁿ¹(X, M₁)` is bijective. -/
theorem cohomologyδ_bijective (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₂₀ : Subsingleton (Cohomology S.X₂ n₀)) (h₂₁ : Subsingleton (Cohomology S.X₂ n₁)) :
    Function.Bijective (cohomologyδ hS n₀ n₁ h) :=
  CategoryTheory.Sheaf.H.δ_bijective (shortExact_map_toSheaf hS) n₀ n₁ h h₂₀ h₂₁

/-- If `H¹(X, M₁)` vanishes, then every global section of `M₃` lifts to a global section of `M₂`.
This is the form in which the long exact sequence is normally used. -/
theorem sections_surjective (h₁ : Subsingleton (Cohomology S.X₁ 1)) :
    Function.Surjective ⇑(S.g.app ⊤) := by
  intro y
  obtain ⟨x, hx⟩ := cohomologyMap_surjective hS 0 1 rfl h₁
    ((cohomologyZeroEquiv S.X₃).symm y)
  refine ⟨cohomologyZeroEquiv S.X₂ x, ?_⟩
  rw [← cohomologyZeroEquiv_cohomologyMap, hx, AddEquiv.apply_symm_apply]

end ShortExact

/-- Let `0 ⟶ K ⟶ M ⟶ P ⟶ 0` and `0 ⟶ P ⟶ N ⟶ C ⟶ 0` be short exact sequences with
`Hⁿ⁺¹(X, K) = 0` and `Hⁿ(X, C) = 0`. Then the composite `M ⟶ P ⟶ N` is surjective on `Hⁿ`. -/
theorem cohomologyMap_comp_surjective {K M P N C : X.Modules} {i : K ⟶ M} {p : M ⟶ P} {j : P ⟶ N}
    {c : N ⟶ C} {wK : i ≫ p = 0} {wC : j ≫ c = 0} (hK : (ShortComplex.mk i p wK).ShortExact)
    (hC : (ShortComplex.mk j c wC).ShortExact) (n : ℕ) (hKn : Subsingleton (Cohomology K (n + 1)))
    (hCn : Subsingleton (Cohomology C n)) : Function.Surjective (cohomologyMap (p ≫ j) n) := by
  intro y
  obtain ⟨z, rfl⟩ := (exact_cohomologyMap_cohomologyMap hC n y).mp (hCn.elim _ _)
  obtain ⟨x, rfl⟩ := cohomologyMap_surjective hK n (n + 1) rfl hKn z
  have h := (cohomologyFunctor X n).map_comp_apply p j x
  simp only [cohomologyFunctor_map] at h
  exact ⟨x, h⟩

/-- A morphism of sheaves of modules whose kernel has no cohomology in degree `n + 1` and whose
cokernel has no cohomology in degree `n` is surjective on `Hⁿ`. -/
theorem cohomologyMap_surjective_of_kernel_of_cokernel {M N : X.Modules} (f : M ⟶ N) (n : ℕ)
    (hK : Subsingleton (Cohomology (kernel f) (n + 1)))
    (hC : Subsingleton (Cohomology (cokernel f) n)) : Function.Surjective (cohomologyMap f n) := by
  have h := cohomologyMap_comp_surjective (ShortComplex.exact_kernel f).shortExact_factorThruImage
    (ShortComplex.shortExact_image_ι_cokernel_π f) n hK hC
  rwa [image.fac] at h

/-- If `M₁ ⟶ M₂ ⟶ M₃` is exact, its first map is a monomorphism and every global section of `M₃`
lifts to a global section of `M₂`, then `H¹(X, M₁) →+ H¹(X, M₂)` is injective. -/
theorem _root_.CategoryTheory.ShortComplex.Exact.cohomologyMap_f_one_injective
    {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f]
    (h : Function.Surjective ⇑(S.g.app ⊤)) : Function.Injective (cohomologyMap S.f 1) := by
  -- Global sections of the image of `M₂ ⟶ M₃` are global sections of `M₃`, so they lift too.
  have himage : Function.Surjective ⇑((factorThruImage S.g).app ⊤) := by
    rw [← image.fac S.g, Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp] at h
    exact h.of_comp_left (Scheme.Modules.Hom.app_injective_of_mono (image.ι S.g) ⊤)
  refine hS.shortExact_factorThruImage.cohomologyMap_f_injective 0 1 rfl fun z ↦ ?_
  obtain ⟨a, ha⟩ := himage (cohomologyZeroEquiv _ z)
  exact ⟨(cohomologyZeroEquiv _).symm a, (cohomologyZeroEquiv _).injective (by simp [ha])⟩

/-- The connecting map is natural in the short exact sequence: a morphism `φ : S₁ ⟶ S₂` of short
exact sequences of sheaves of modules makes the square formed by the two connecting maps and the
maps induced by `φ.τ₃` and `φ.τ₁` commute. -/
theorem cohomologyδ_naturality {S₁ S₂ : ShortComplex X.Modules} (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : Cohomology S₁.X₃ n₀) :
    cohomologyMap φ.τ₁ n₁ (cohomologyδ h₁ n₀ n₁ h x) =
      cohomologyδ h₂ n₀ n₁ h (cohomologyMap φ.τ₃ n₀ x) :=
  (CategoryTheory.Sheaf.H.δ_naturality n₀ n₁ h (shortExact_map_toSheaf h₁)
    (shortExact_map_toSheaf h₂) ((toSheaf X).mapShortComplex.map φ) x).symm

section ShortExactLinear

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS

/-- The connecting map of the long exact cohomology sequence is linear over the ring of global
functions. -/
def cohomologyδLinear (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Cohomology S.X₃ n₀ →ₗ[Γ(X, ⊤)] Cohomology S.X₁ n₁ where
  toFun := cohomologyδ hS n₀ n₁ h
  map_add' := map_add _
  map_smul' r x := by
    -- `Module.compHom` exposes its action definitionally, so the goal is the naturality of the
    -- connecting map for multiplication by `r` on all three terms.
    change cohomologyδ hS n₀ n₁ h (r • x) = r • cohomologyδ hS n₀ n₁ h x
    rw [← cohomologyMap_globalSectionsSmul_apply, ← cohomologyMap_globalSectionsSmul_apply]
    -- Multiplication by `r` on all three terms is an endomorphism of the short complex.
    exact (cohomologyδ_naturality hS hS
      { τ₁ := globalSectionsSmul S.X₁ r
        τ₂ := globalSectionsSmul S.X₂ r
        τ₃ := globalSectionsSmul S.X₃ r
        comm₁₂ := globalSectionsSmul_naturality S.f r
        comm₂₃ := globalSectionsSmul_naturality S.g r } n₀ n₁ h x).symm

@[simp]
lemma cohomologyδLinear_apply (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : Cohomology S.X₃ n₀) :
    cohomologyδLinear hS n₀ n₁ h x = cohomologyδ hS n₀ n₁ h x :=
  (rfl)

end ShortExactLinear

section Base

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  {S : ShortComplex X.Modules}

/-- For a scheme over a commutative ring, the connecting map of the long exact cohomology
sequence is linear over the base ring. -/
def cohomologyδBaseLinear (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Cohomology S.X₃ n₀ →ₗ[R] Cohomology S.X₁ n₁ where
  toFun := cohomologyδ hS n₀ n₁ h
  map_add' := map_add _
  map_smul' r x := by
    rw [base_smul_cohomology]
    -- As for `cohomologyMapBaseLinear`, normalize the restricted action to the action of global
    -- functions and apply the linearity already proved there.
    change cohomologyδLinear hS n₀ n₁ h ((baseRingToGlobalSections R X r) • x) =
      (baseRingToGlobalSections R X r) • cohomologyδLinear hS n₀ n₁ h x
    exact (cohomologyδLinear hS n₀ n₁ h).map_smul _ x

@[simp]
lemma cohomologyδBaseLinear_apply (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : Cohomology S.X₃ n₀) :
    cohomologyδBaseLinear R X hS n₀ n₁ h x = cohomologyδ hS n₀ n₁ h x :=
  (rfl)

/-- The base-linear map induced on cohomology by a morphism of sheaves of modules has the same
underlying function as `cohomologyMap`. -/
@[simp]
lemma coe_cohomologyMapBaseLinear {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    ⇑(cohomologyMapBaseLinear R X f n) = ⇑(cohomologyMap f n) := by
  funext x
  rw [cohomologyMapBaseLinear_apply, cohomologyFunctor_map]
  exact AddCommGrpCat.ofHom_apply _ x

/-- The base-linear connecting map has the same underlying function as `cohomologyδ`. -/
@[simp]
lemma coe_cohomologyδBaseLinear (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    ⇑(cohomologyδBaseLinear R X hS n₀ n₁ h) = ⇑(cohomologyδ hS n₀ n₁ h) :=
  funext (cohomologyδBaseLinear_apply R X hS n₀ n₁ h)

/-- The base-linear connecting maps are natural in the short exact sequence. -/
theorem cohomologyδBaseLinear_naturality {T : ShortComplex X.Modules}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : Cohomology S.X₃ n₀) :
    cohomologyMapBaseLinear R X φ.τ₁ n₁ (cohomologyδBaseLinear R X hS n₀ n₁ h x) =
      cohomologyδBaseLinear R X hT n₀ n₁ h (cohomologyMapBaseLinear R X φ.τ₃ n₀ x) := by
  simp only [coe_cohomologyMapBaseLinear, coe_cohomologyδBaseLinear]
  exact cohomologyδ_naturality hS hT φ n₀ n₁ h x

/-- The base-linear cohomology sequence is exact at `Hⁱ(X, M₂)`. -/
theorem exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear (hS : S.ShortExact) (i : ℕ) :
    Function.Exact (cohomologyMapBaseLinear R X S.f i)
      (cohomologyMapBaseLinear R X S.g i) := by
  rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
  exact exact_cohomologyMap_cohomologyMap hS i

/-- The long exact cohomology sequence is exact at `Hⁱ(X, M₃)`, as a sequence of modules over
the base ring. -/
theorem exact_cohomologyMapBaseLinear_cohomologyδBaseLinear (hS : S.ShortExact) (i : ℕ) :
    Function.Exact (cohomologyMapBaseLinear R X S.g i)
      (cohomologyδBaseLinear R X hS i (i + 1) rfl) := by
  rw [coe_cohomologyδBaseLinear R X hS, coe_cohomologyMapBaseLinear R X]
  exact exact_cohomologyMap_cohomologyδ hS i (i + 1) rfl

/-- The base-linear cohomology sequence is exact at `Hⁿ¹(X, M₁)` in successor degree. -/
theorem exact_cohomologyδBaseLinear_cohomologyMapBaseLinear (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (cohomologyδBaseLinear R X hS n₀ n₁ h)
      (cohomologyMapBaseLinear R X S.f n₁) := by
  rw [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
  exact exact_cohomologyδ_cohomologyMap hS n₀ n₁ h

/-- In the long exact sequence, `Hⁿ¹(X, M₁)` is finitely generated when `Hⁿ⁰(X, M₃)` is finitely
generated and `Hⁿ¹(X, M₂)` is Noetherian, where `n₀ + 1 = n₁`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_X₁
    (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    [Module.Finite R (Cohomology S.X₃ n₀)] [_root_.IsNoetherian R (Cohomology S.X₂ n₁)] :
    Module.Finite R (Cohomology S.X₁ n₁) := by
  exact (exact_cohomologyδBaseLinear_cohomologyMapBaseLinear R X hS n₀ n₁ h).moduleFinite

/-- In the long exact sequence, `Hⁱ(X, M₂)` is finitely generated when `Hⁱ(X, M₁)` is finitely
generated and `Hⁱ(X, M₃)` is Noetherian. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_X₂
    (hS : S.ShortExact) (i : ℕ) [Module.Finite R (Cohomology S.X₁ i)]
    [_root_.IsNoetherian R (Cohomology S.X₃ i)] : Module.Finite R (Cohomology S.X₂ i) := by
  exact (exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear R X hS i).moduleFinite

/-- `Hⁿ⁰(X, M₃)` sits in the exact sequence `Hⁿ⁰(X, M₂) ⟶ Hⁿ⁰(X, M₃) ⟶ Hⁿ¹(X, M₁)`, where
`n₀ + 1 = n₁`, so it is finitely generated over the base ring as soon as `Hⁿ⁰(X, M₂)` is finitely
generated and `Hⁿ¹(X, M₁)` is Noetherian; over a Noetherian base ring, as soon as both are finitely
generated. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_X₃ (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) [Module.Finite R (Cohomology S.X₂ n₀)]
    [_root_.IsNoetherian R (Cohomology S.X₁ n₁)] :
    Module.Finite R (Cohomology S.X₃ n₀) := by
  subst h
  have : Module.Finite R (cohomologyδBaseLinear R X hS n₀ (n₀ + 1) rfl).range :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS n₀).moduleFinite

variable {X}

/-- If `H⁰(X, N)` is Noetherian over the base ring, a monomorphism `M ⟶ N` makes
`H⁰(X, M)` finitely generated. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_zero_of_mono
    {M N : X.Modules} (f : M ⟶ N) [Mono f] [_root_.IsNoetherian R (Cohomology N 0)] :
    Module.Finite R (Cohomology M 0) :=
  Module.Finite.of_injective (cohomologyMapBaseLinear R X f 0)
    (by simpa only [coe_cohomologyMapBaseLinear] using cohomologyMap_injective f)

variable [IsNoetherianRing R]

private theorem finite_cohomology_image {M N : X.Modules} (f : M ⟶ N)
    (hN : ∀ q, Module.Finite R (Cohomology N q))
    (hC : ∀ q, Module.Finite R (Cohomology (cokernel f) q)) (q : ℕ) :
    Module.Finite R (Cohomology (image f) q) := by
  cases q with
  | zero =>
    have := hN 0
    have : _root_.IsNoetherian R (Cohomology N 0) :=
      isNoetherian_of_isNoetherianRing_of_finite R _
    exact finite_cohomology_zero_of_mono R (image.ι f)
  | succ q =>
    let S := ShortComplex.cokernelSequence (image.ι f)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.cokernelSequence_exact _)
      (inferInstanceAs (Mono (image.ι f)))
      (inferInstanceAs (Epi (cokernel.π (image.ι f))))
    have : Module.Finite R (Cohomology S.X₂ (q + 1)) := hN (q + 1)
    have : _root_.IsNoetherian R (Cohomology S.X₂ (q + 1)) :=
      isNoetherian_of_isNoetherianRing_of_finite R _
    have := hC q
    have : Module.Finite R (Cohomology S.X₃ q) :=
      Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R (cokernelImageι f).symm q)
    exact finite_cohomology_X₁ R X hS q (q + 1) rfl

/-- If the kernel, cokernel and target of a module morphism have finite cohomology over a
Noetherian base, so does the source. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_kernel_cokernel
    {M N : X.Modules} (f : M ⟶ N)
    (hK : ∀ q, Module.Finite R (Cohomology (kernel f) q))
    (hC : ∀ q, Module.Finite R (Cohomology (cokernel f) q))
    (hN : ∀ q, Module.Finite R (Cohomology N q)) (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  let S := ShortComplex.kernelSequence (factorThruImage f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact _)
    (inferInstanceAs (Mono (kernel.ι (factorThruImage f))))
    (inferInstanceAs (Epi (factorThruImage f)))
  have := hK q
  have : Module.Finite R (Cohomology S.X₁ q) :=
    Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R (kernelFactorThruImage f).symm q)
  have : Module.Finite R (Cohomology S.X₃ q) := finite_cohomology_image R f hN hC q
  have : _root_.IsNoetherian R (Cohomology S.X₃ q) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  exact finite_cohomology_X₂ R X hS q

end Base

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti
