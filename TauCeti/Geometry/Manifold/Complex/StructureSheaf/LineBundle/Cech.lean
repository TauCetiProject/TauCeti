/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Class
public import TauCeti.Topology.Sheaves.Cech.Colimit
import TauCeti.Topology.Sheaves.GlobalSections

/-!
# Čech cohomology of the sheaf of holomorphic sections of a vector bundle

Let `V` be a complex vector bundle with model fibre `F` over a complex manifold `X`. This file
takes the cover-colimit Čech cohomology `Hⁿ(X, 𝒪(V))` of its sheaf of holomorphic sections
`TauCeti.holomorphicSectionSheaf I F V`, with complex vector space coefficients. For `F = ℂ` and
holomorphic coordinate changes this is the Čech cohomology `Hⁿ(X, 𝒪(L))` of a holomorphic line
bundle `L` (Forster, *Lectures on Riemann Surfaces*, §29), the cohomology of line bundles on
compact Riemann surfaces.

Since `TauCeti.holomorphicSectionCechCohomology` is an abbreviation for the cover-colimit Čech
cohomology functor `Topology.cechCohomology` applied to this sheaf, its functoriality in morphisms
of sheaves of holomorphic sections, and in particular its invariance under the sheaf-level
isomorphism `TauCeti.holomorphicSectionSheaf.isoOfLinearEquiv` induced by an isomorphism of
holomorphic bundles, is that of the functor; for the vanishing of cohomology it is
`TauCeti.holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv`. Likewise its degree
zero identification with global holomorphic sections is `Topology.cechCohomologyZeroIso` applied to
`TauCeti.holomorphicSectionSheaf I F V`. This file adds the results specific to these sheaves: the
trivial line bundle has the cohomology of the holomorphic structure sheaf, and the cohomology of a
direct sum is the direct sum of the cohomologies. No hypothesis is made on `X` beyond its charted
space structure, except for the dimension count of global sections of the trivial bundle, which
needs `X` to be a nonempty compact connected complex manifold without boundary
(`IsManifold I 1 X`, `I.Boundaryless`) in universe zero.

## Main definitions

* `TauCeti.holomorphicSectionCechCohomology I F V n`: the degree `n` Čech cohomology of the sheaf
  of holomorphic sections of `V`.
* `TauCeti.holomorphicSectionCechCohomology.trivialIso`: the cohomology of the trivial line bundle
  is the cohomology of the holomorphic structure sheaf.
* `TauCeti.holomorphicSectionCechCohomology.prodIso`: the cohomology of a direct sum `V₁ ×ᵇ V₂` is
  the biproduct of the two cohomologies, and `prodLinearEquiv` the product of vector spaces.

## Main results

* `TauCeti.holomorphicSectionSheaf.cocycle_apply_add`: the pointwise form of the identity for Čech
  one-cocycles of holomorphic sections.
* `TauCeti.holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv`: isomorphic
  holomorphic vector bundles have the same vanishing of Čech cohomology in every degree.
* `TauCeti.holomorphicSectionCechCohomology.map_homOfLinearMap_one_surjective`: a holomorphic map
  from a vector bundle of finite rank which is an isomorphism on the fibres over a codiscrete set is
  onto on degree one cohomology.
* `TauCeti.holomorphicSectionCechCohomology.finrank_trivial_zero`: on a nonempty compact connected
  complex manifold the trivial line bundle has a one-dimensional `H⁰`.
* `TauCeti.holomorphicSectionCechCohomology.finrank_prod`: dimensions of finite-dimensional
  cohomologies add over direct sums. Finite direct sums are iterated binary ones.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§12, 29.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

universe u v

namespace TauCeti

namespace holomorphicSectionSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

/-- **Pointwise cocycle identity.** A Čech one-cocycle `c` of holomorphic sections of a vector
bundle satisfies `c i j + c j k = c i k` at every point of the triple overlap. -/
theorem cocycle_apply_add {ι : Type*} {U : ι → Opens (TopCat.of X)}
    (c : Topology.CechOne.cocycles₁ (holomorphicSectionSheaf I F V).obj U) (i j k : ι) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    c.val i j ⟨x, hi, hj⟩ + c.val j k ⟨x, hj, hk⟩ = c.val i k ⟨x, hi, hk⟩ := by
  have h := congrArg (fun s : (holomorphicSectionSheaf I F V).obj.obj (op (U i ⊓ U j ⊓ U k)) ↦
    s ⟨x, ⟨hi, hj⟩, hk⟩) ((Topology.CechOne.mem_cocycles₁_iff _ U).1 c.property i j k)
  simp only [add_apply, sub_apply, map_apply, zero_apply, Opens.inclusion] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- A holomorphic map from a vector bundle of finite rank which is an isomorphism on the fibres over
an open set `U` is bijective on the holomorphic sections over `U`. -/
theorem homOfLinearMap_app_bijective {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    [FiniteDimensional ℂ F]
    {V : X → Type v} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {V' : X → Type v} [TopologicalSpace (TotalSpace F' V')] [∀ x, TopologicalSpace (V' x)]
    [FiberBundle F' V'] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℂ (V' x)] [VectorBundle ℂ F' V']
    (e : ∀ x, V x →L[ℂ] V' x)
    (he : ContMDiff (I.prod 𝓘(ℂ, F)) (I.prod 𝓘(ℂ, F')) ω
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (e p.proj p.snd)))
    {U : Opens X} (hU : ∀ x ∈ U, (e x).IsInvertible) :
    Function.Bijective
      ((homOfLinearMap (fun x ↦ (e x : V x →ₗ[ℂ] V' x)) he).hom.app (op U)) := by
  have (x : X) := VectorBundle.isTopologicalAddGroup ℂ F V x
  have (x : X) := VectorBundle.continuousSMul ℂ F V x
  have (x : X) := VectorBundle.isTopologicalAddGroup ℂ F' V' x
  have (x : X) := VectorBundle.continuousSMul ℂ F' V' x
  have := FiniteDimensional.completeSpace ℂ F
  refine ⟨fun s t hst ↦ ext fun x ↦ (hU x x.property).injective ?_, fun t ↦ ?_⟩
  · exact (homOfLinearMap_app_apply _ he s x).symm.trans
      ((congrArg (fun r ↦ toFun I F' V' r x) hst).trans (homOfLinearMap_app_apply _ he t x))
  · -- the fibrewise inverses of `e` depend holomorphically on the point of `U`
    refine ⟨ofContMDiff (fun x ↦ (e x).inverse (t x)) fun x ↦ ?_, ext fun x ↦
      (homOfLinearMap_app_apply _ he _ x).trans
        ((congrArg (e x) (ofContMDiff_apply _ _ x)).trans ((hU x x.property).self_apply_inverse _))⟩
    exact ((((contMDiff_hom_bundle_iff e).2 he).comp contMDiff_subtypeVal x).clm_bundle_inverse
      (hU x x.property)).clm_bundle_apply (contMDiff t x)

end holomorphicSectionSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type v) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

/-- The degree `n` Čech cohomology `Hⁿ(X, 𝒪(V))` of the sheaf of holomorphic sections of the
vector bundle `V`: the colimit over point-neighborhood covers of `X` of the Čech cohomologies of
the covers, as a complex vector space. For a holomorphic line bundle `L` this is `Hⁿ(X, 𝒪(L))`. -/
abbrev holomorphicSectionCechCohomology (n : ℕ) : ModuleCat.{max u v} ℂ :=
  (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).obj
    (holomorphicSectionSheaf I F V).obj

namespace holomorphicSectionCechCohomology

variable {I}
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {V₁ : X → Type v} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {V₂ : X → Type v} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]

/-- **Isomorphic holomorphic vector bundles have the same vanishing of cohomology.** If fibrewise
linear isomorphisms `V₁ x ≃ V₂ x` form a complex analytic map of total spaces, and the model fibre
of `V₁` is finite-dimensional, then `Hⁿ(X, V₁)` vanishes exactly when `Hⁿ(X, V₂)` does. -/
theorem isZero_iff_of_continuousLinearEquiv [FiniteDimensional ℂ F₁]
    (e : ∀ x, V₁ x ≃L[ℂ] V₂ x)
    (he : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))) (n : ℕ) :
    IsZero (holomorphicSectionCechCohomology I F₁ V₁ n) ↔
      IsZero (holomorphicSectionCechCohomology I F₂ V₂ n) :=
  Iso.isZero_iff ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso (holomorphicSectionSheaf.isoOfLinearEquiv
      (fun x ↦ (e x).toLinearEquiv) he (contMDiff_bundle_symm e he))))

/-- **A bundle map which is generically an isomorphism is onto on `H¹`.** Let `V₁` have finite
rank. If a holomorphic bundle map `e : V₁ → V₂` is an isomorphism on the fibres over a codiscrete
set, then the map `H¹(X, V₁) → H¹(X, V₂)` it induces is surjective. For instance `V₂` may be a twist
of `V₁` by an effective divisor on a curve. -/
theorem map_homOfLinearMap_one_surjective [FiniteDimensional ℂ F₁] (e : ∀ x, V₁ x →L[ℂ] V₂ x)
    (he : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))
    (h : {x | (e x).IsInvertible} ∈ Filter.codiscrete X) :
    Function.Surjective ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) 1).map
      (holomorphicSectionSheaf.homOfLinearMap (fun x ↦ (e x : V₁ x →ₗ[ℂ] V₂ x)) he).hom) :=
  Topology.CechOne.map_cechCohomology_one_surjective_of_mem_codiscrete _ h fun _ hW ↦
    holomorphicSectionSheaf.homOfLinearMap_app_bijective e he hW

/-! ### The trivial line bundle -/

section Trivial

variable (I X)

/-- The Čech cohomology of the trivial line bundle `X × ℂ` is the Čech cohomology of the
holomorphic structure sheaf `TauCeti.holomorphicStructureSheafModules`. -/
def trivialIso (n : ℕ) :
    holomorphicSectionCechCohomology I ℂ (Trivial X ℂ) n ≅
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).obj
        (holomorphicStructureSheafModules I X).obj :=
  (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso (holomorphicSectionSheaf.trivialIso I X))

@[simp]
theorem trivialIso_hom (n : ℕ) :
    (trivialIso I X n).hom =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).map
        (holomorphicSectionSheaf.trivialIso I X).hom.hom :=
  (rfl)

@[simp]
theorem trivialIso_inv (n : ℕ) :
    (trivialIso I X n).inv =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{u} ℂ) n).map
        (holomorphicSectionSheaf.trivialIso I X).inv.hom :=
  (rfl)

/-- **`h⁰(𝒪) = 1`.** On a nonempty compact connected complex manifold without boundary, the
degree zero Čech cohomology of the trivial line bundle is one-dimensional: its global
holomorphic sections are the constant functions. -/
-- `X` is in universe zero because the global holomorphic functions are computed on the sheaf of
-- rings `holomorphicStructureSheaf`, which is defined only there.
@[simp]
theorem finrank_trivial_zero (X : Type) [TopologicalSpace X] [ChartedSpace H X]
    [I.Boundaryless] [IsManifold I 1 X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] :
    Module.finrank ℂ (holomorphicSectionCechCohomology I ℂ (Trivial X ℂ) 0) = 1 := by
  rw [← (Topology.cechCohomologyZeroIso
    (holomorphicSectionSheaf I ℂ (Trivial X ℂ))).toLinearEquiv.finrank_eq,
    Topology.finrank_obj_top_eq_of_iso (holomorphicSectionSheaf.trivialIso I X)]
  exact holomorphicStructureSheafModules.finrank_globalSections I X

end Trivial

/-! ### Direct sums -/

section Prod

variable (I F₁ V₁ F₂ V₂)

/-- The Čech cohomology of the sheaf of holomorphic sections of a direct sum `V₁ ×ᵇ V₂`, with
the maps induced by the fibrewise projections and inclusions, as a bicone over the two
cohomologies: the image of `TauCeti.holomorphicSectionSheaf.prodBicone` under Čech cohomology. -/
-- Exposed so that the cone point is visibly the cohomology of the direct sum: otherwise the legs
-- cannot be stated as the maps induced by the sheaf-level projections and inclusions below.
@[expose]
def prodBicone (n : ℕ) :
    BinaryBicone (holomorphicSectionCechCohomology I F₁ V₁ n)
      (holomorphicSectionCechCohomology I F₂ V₂ n) :=
  (sheafToPresheaf _ _ ⋙
    Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).mapBinaryBicone
      (holomorphicSectionSheaf.prodBicone I F₁ V₁ F₂ V₂)

@[simp]
theorem prodBicone_pt (n : ℕ) :
    (prodBicone I F₁ V₁ F₂ V₂ n).pt = holomorphicSectionCechCohomology I (F₁ × F₂) (V₁ ×ᵇ V₂) n :=
  (rfl)

@[simp]
theorem prodBicone_fst (n : ℕ) :
    (prodBicone I F₁ V₁ F₂ V₂ n).fst =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
        (holomorphicSectionSheaf.prodFst I F₁ V₁ F₂ V₂).hom :=
  (rfl)

@[simp]
theorem prodBicone_snd (n : ℕ) :
    (prodBicone I F₁ V₁ F₂ V₂ n).snd =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
        (holomorphicSectionSheaf.prodSnd I F₁ V₁ F₂ V₂).hom :=
  (rfl)

@[simp]
theorem prodBicone_inl (n : ℕ) :
    (prodBicone I F₁ V₁ F₂ V₂ n).inl =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
        (holomorphicSectionSheaf.prodInl I F₁ V₁ F₂ V₂).hom :=
  (rfl)

@[simp]
theorem prodBicone_inr (n : ℕ) :
    (prodBicone I F₁ V₁ F₂ V₂ n).inr =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
        (holomorphicSectionSheaf.prodInr I F₁ V₁ F₂ V₂).hom :=
  (rfl)

/-- **Additivity.** The Čech cohomology of the sheaf of holomorphic sections of a direct sum
`V₁ ×ᵇ V₂` is the biproduct of the two cohomologies, since Čech cohomology is an additive
functor of the sheaf and so preserves the biproduct
`TauCeti.holomorphicSectionSheaf.prodBiconeIsBilimit`. -/
def prodBiconeIsBilimit (n : ℕ) : (prodBicone I F₁ V₁ F₂ V₂ n).IsBilimit :=
  have := preservesBinaryBiproduct_of_preservesBiproduct
    (sheafToPresheaf _ _ ⋙ Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n)
    (holomorphicSectionSheaf I F₁ V₁) (holomorphicSectionSheaf I F₂ V₂)
  isBinaryBilimitOfPreserves _ (holomorphicSectionSheaf.prodBiconeIsBilimit I F₁ V₁ F₂ V₂)

/-- The Čech cohomology of the sheaf of holomorphic sections of a direct sum `V₁ ×ᵇ V₂` is
isomorphic to the biproduct `⊞` of the two cohomologies. -/
def prodIso (n : ℕ) :
    holomorphicSectionCechCohomology I (F₁ × F₂) (V₁ ×ᵇ V₂) n ≅
      holomorphicSectionCechCohomology I F₁ V₁ n ⊞ holomorphicSectionCechCohomology I F₂ V₂ n :=
  biprod.uniqueUpToIso _ _ (prodBiconeIsBilimit I F₁ V₁ F₂ V₂ n)

/-- The isomorphism with the biproduct is given by the maps induced by the two projections. -/
@[simp]
theorem prodIso_hom (n : ℕ) :
    (prodIso I F₁ V₁ F₂ V₂ n).hom =
      biprod.lift
        ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodFst I F₁ V₁ F₂ V₂).hom)
        ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodSnd I F₁ V₁ F₂ V₂).hom) :=
  (rfl)

/-- The inverse of the isomorphism with the biproduct is given by the maps induced by the two
inclusions. -/
@[simp]
theorem prodIso_inv (n : ℕ) :
    (prodIso I F₁ V₁ F₂ V₂ n).inv =
      biprod.desc
        ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodInl I F₁ V₁ F₂ V₂).hom)
        ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodInr I F₁ V₁ F₂ V₂).hom) :=
  (rfl)

/-- The Čech cohomology of a direct sum `V₁ ×ᵇ V₂` is the product of the two cohomologies, as
complex vector spaces. -/
def prodLinearEquiv (n : ℕ) :
    holomorphicSectionCechCohomology I (F₁ × F₂) (V₁ ×ᵇ V₂) n ≃ₗ[ℂ]
      holomorphicSectionCechCohomology I F₁ V₁ n × holomorphicSectionCechCohomology I F₂ V₂ n :=
  (prodIso I F₁ V₁ F₂ V₂ n ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

variable {I F₁ V₁ F₂ V₂}

/-- The linear equivalence with the product sends a class to its images under the maps induced
by the two projections. -/
@[simp]
theorem prodLinearEquiv_apply (n : ℕ)
    (c : holomorphicSectionCechCohomology I (F₁ × F₂) (V₁ ×ᵇ V₂) n) :
    prodLinearEquiv I F₁ V₁ F₂ V₂ n c =
      ((Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodFst I F₁ V₁ F₂ V₂).hom c,
        (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodSnd I F₁ V₁ F₂ V₂).hom c) := by
  rw [prodLinearEquiv, Iso.toLinearEquiv_apply]
  simp [biprod.lift_eq]

/-- The inverse of the linear equivalence with the product sends a pair of classes to the sum of
their images under the maps induced by the two inclusions. -/
@[simp]
theorem prodLinearEquiv_symm_apply (n : ℕ) (a : holomorphicSectionCechCohomology I F₁ V₁ n)
    (b : holomorphicSectionCechCohomology I F₂ V₂ n) :
    (prodLinearEquiv I F₁ V₁ F₂ V₂ n).symm (a, b) =
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodInl I F₁ V₁ F₂ V₂).hom a +
        (Topology.cechCohomology (TopCat.of X) (ModuleCat.{max u v} ℂ) n).map
          (holomorphicSectionSheaf.prodInr I F₁ V₁ F₂ V₂).hom b := by
  rw [prodLinearEquiv, Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply]
  simp [biprod.desc_eq, ← Category.assoc, -ModuleCat.hom_comp]

/-- The cohomology of a direct sum is finite-dimensional when both summands' are. -/
instance finiteDimensional_prod (n : ℕ)
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology I F₁ V₁ n)]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology I F₂ V₂ n)] :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology I (F₁ × F₂) (V₁ ×ᵇ V₂) n) :=
  (prodLinearEquiv I F₁ V₁ F₂ V₂ n).symm.finiteDimensional

/-- Dimensions of finite-dimensional Čech cohomologies add over direct sums of bundles. -/
theorem finrank_prod (n : ℕ)
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology I F₁ V₁ n)]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology I F₂ V₂ n)] :
    Module.finrank ℂ (holomorphicSectionCechCohomology I (F₁ × F₂) (V₁ ×ᵇ V₂) n) =
      Module.finrank ℂ (holomorphicSectionCechCohomology I F₁ V₁ n) +
        Module.finrank ℂ (holomorphicSectionCechCohomology I F₂ V₂ n) := by
  rw [(prodLinearEquiv I F₁ V₁ F₂ V₂ n).finrank_eq, Module.finrank_prod]

end Prod

end holomorphicSectionCechCohomology

end TauCeti
