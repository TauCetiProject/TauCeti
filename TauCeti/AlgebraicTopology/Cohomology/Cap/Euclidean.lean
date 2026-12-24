/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.CategoryTheory.Linear.Int

/-!
# Capping with a generating class of a star-convex compact subset of a vector space

Let `F` be a finite-dimensional real normed space of dimension `d`, let `G` be a module free of rank
one over a commutative ring `Λ`, and let `K ⊆ F` be compact and star-convex about a point `y ∈ K`.
Let `γ ∈ H_d(F, F ∖ K; G)` be a class whose restriction to `y` generates the local homology
`H_d(F, F ∖ {y}; G)`, for instance the fundamental class along `K` of a homological orientation of
`F`. Capping with `γ` is bijective

`Hᵖ(F, F ∖ K; G, L) ⟶ H_q(F; L)`,  `p + q = d`,

for every `Λ`-module `L` (`TauCeti.bijective_singularCapWith_of_starConvex`). This is the base case
`M = ℝⁿ` of Hatcher's proof of Poincaré duality for noncompact manifolds (Theorem 3.35): the duality
map of `ℝⁿ` is the direct limit of these maps over compact star-convex sets, which are cofinal among
compact sets.

The two sides are concentrated in a single degree. Removing `K` or removing `y` gives homotopy
equivalent complements, so `Hᵖ(F, F ∖ K; G, L)` is the local cohomology `Hᵖ(F, F ∖ {y}; G, L)`
(`TauCeti.isIso_singularCohomologyMap_compl_of_starConvex`), which vanishes for `p ≠ d`; and `F`
is contractible, so `H_q(F; L)` vanishes for `q ≠ 0`. By naturality of the relative cap product,
capping with `γ` corresponds to capping with its restriction to `y`. In the remaining degree
`p = d`, `q = 0`, the augmentation `ε : H₀(F; L) ⟶ L` of a cap product into degree zero is the
Kronecker pairing (`TopPair.singularCap_comp_singularHomology₀ε`). The Kronecker map identifies
`Hᵈ(F, F ∖ {y}; G, L)` with the linear maps `H_d(F, F ∖ {y}; G) → L`, and evaluation at a generator
of a module free of rank one identifies these with `L`
(`LinearEquiv.bijective_apply_of_span_eq_top`).

For an orientation `ω` of `F`, of dimension `n + 1`, capping the local orientation selected by `ω`
with the local cohomology generator selected by `ω` gives a class of augmentation one in `H₀(F; ℤ)`
(`Orientation.singularCap_localCohomologyClass_localOrientation`).

## Main results

* `Orientation.singularCap_localCohomologyClass_localOrientation`: `ε (μ₀ ⌢ u₀) = 1` for the local
  orientation `μ₀` and the local cohomology generator `u₀` selected by an orientation.
* `TauCeti.bijective_singularCapWith_of_starConvex`: capping with a class generating the local
  homology at the centre of a compact star-convex set is bijective in all degrees.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, the proof of Theorem 3.35, case `M = ℝⁿ`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module Simplicial

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace Orientation

open TauCeti

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **Capping the local orientation with the dual local cohomology generator**: for an orientation
`ω` of a real normed space `F` of dimension `n + 1`, the cap product `μ₀ ⌢ u₀` of the local
orientation `μ₀ ∈ Hₙ₊₁(F, F ∖ {0}; ℤ)` and the local cohomology generator
`u₀ ∈ Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω` has augmentation one in `H₀(F; ℤ) ≅ ℤ`. -/
theorem singularCap_localCohomologyClass_localOrientation (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) :
    (TopCat.of F).singularHomology₀ε (ModuleCat.of ℤ (ULift.{0} ℤ))
        (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCap ℤ (ρ_ _).inv (ρ_ _).hom
          (n + 1) 0 (n + 1) rfl (ω.localCohomologyClass hF)).hom
            (ω.localOrientation hF).val) = 1 :=
  (ConcreteCategory.congr_hom (TopPair.singularCap_comp_singularHomology₀ε _ ℤ (n + 1) rfl
    (ω.localCohomologyClass hF)) _).trans (ω.kronecker_localCohomologyClass hF)

end Orientation

namespace TauCeti

universe w

variable {Λ : Type w} [CommRing Λ] {G : ModuleCat.{w} Λ} {F : Type w} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}

/-- **The Kronecker pairing with a generator of local homology** identifies the top local
cohomology of a real normed space `F` of dimension `d` with the coefficients: for coefficients `G`
free of rank one and a generator `g` of `H_d(F, F ∖ {y}; G)`, the map `α ↦ ⟨α, g⟩` is a bijection
`Hᵈ(F, F ∖ {y}; G, L) → L`. -/
private theorem bijective_singularKronecker_of_span_eq_top (e : G ≃ₗ[Λ] Λ)
    (hd : finrank ℝ F = d) (L : ModuleCat.{w} Λ) {y : F}
    {g : (localHomology G ({y} : Set F) d : ModuleCat.{w} Λ)} (hg : Submodule.span Λ {g} = ⊤) :
    Function.Bijective fun α : (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of F))).singularCohomology
        G Λ L d ↦
      ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of F))).singularKronecker Λ d α).hom g := by
  have : Module.Projective Λ G := .of_equiv e.symm
  have h₁ := ((singularCohomologyComplSingletonKroneckerEquiv G L (OpenPartialHomeomorph.refl F)
    (Set.mem_univ y) d).trans ModuleCat.homLinearEquiv).bijective
  convert ((localHomologySingletonLinearEquiv G hd e y).bijective_apply_of_span_eq_top L hg).comp
    h₁ using 1
  funext α
  exact congrArg (fun φ ↦ φ.hom g) (singularCohomologyComplSingletonKroneckerEquiv_apply G L
    (OpenPartialHomeomorph.refl F) (Set.mem_univ y) d α).symm

variable [Linear Λ (ModuleCat.{w} Λ)] [ModuleCat.IsStandardLinear.{w} Λ]
  [MonoidalLinear Λ (ModuleCat.{w} Λ)]

/-- **Capping with a generating class of a bounded star-convex set is bijective.** Let `K` be a
bounded set in a finite-dimensional real normed space `F` of dimension `d`, star-convex about a
point `y ∈ K`, and let `γ ∈ H_d(F, F ∖ K; G)`, for coefficients `G` free of rank one over a
commutative ring `Λ`. If the restriction of `γ` to `y` generates `H_d(F, F ∖ {y}; G)`, then capping
with `γ` is bijective `Hᵖ(F, F ∖ K; G, L) ⟶ H_q(F; L)` for every `Λ`-module `L` and all
`p + q = d`. -/
theorem bijective_singularCapWith_of_starConvex (e : G ≃ₗ[Λ] Λ) (hd : finrank ℝ F = d)
    (L : ModuleCat.{w} Λ) {K : Set F} (hK : Bornology.IsBounded K) {y : F}
    (hKy : StarConvex ℝ y K) (hy : y ∈ K) {γ : (localHomology G K d : ModuleCat.{w} Λ)}
    (hγ : Submodule.span Λ
      {localHomologyRestriction G (Set.singleton_subset_iff.2 hy) d γ} = ⊤)
    (p q : ℕ) (h : p + q = d) :
    Function.Bijective
      ((TopPair.ofSubset (Kᶜ : Set (TopCat.of F))).singularCapWith L γ p q h) := by
  obtain rfl := ModuleCat.IsStandardLinear.eq_instLinear.{w} Λ
  let P := TopPair.ofSubset (Kᶜ : Set (TopCat.of F))
  let Q := TopPair.ofSubset ({y}ᶜ : Set (TopCat.of F))
  let f : P ⟶ Q := TopPair.ofSubsetMap (𝟙 (TopCat.of F))
    (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hy))
  let g : (localHomology G ({y} : Set F) d : ModuleCat.{w} Λ) :=
    localHomologyRestriction G (Set.singleton_subset_iff.2 hy) d γ
  -- By naturality of the cap product, capping the pull-back of a class with `γ` is capping the
  -- class with the restriction `g` of `γ` to `y`.
  have hfg : TopPair.singularCohomologyMap f p ≫ P.singularCapWith L γ p q h =
      Q.singularCapWith L g p q h := by
    have hfst : ((singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map (TopPair.Hom.fst f) =
        𝟙 _ :=
      (congrArg _ (TopPair.ofSubsetMap_fst _ _)).trans (CategoryTheory.Functor.map_id _ _)
    have hg : TopPair.singularHomologyMap f G d γ = g := by
      simp only [g, localHomologyRestriction_def]
      rfl
    have := TopPair.singularCohomologyMap_comp_singularCapWith f L γ p q h
    rwa [hfst, hg, Category.comp_id] at this
  have hf : IsIso (TopPair.singularCohomologyMap (R := G) (k := Λ) (M := L) f p) :=
    isIso_singularCohomologyMap_compl_of_starConvex _ Λ L hKy hy hK p
  refine (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := G) (k := Λ) (M := L) f p))).1 ?_
  rw [← ConcreteCategory.coe_comp, hfg]
  obtain rfl | hq := eq_or_ne q 0
  · -- In the top degree, the augmentation of the cap product with `g` is the Kronecker pairing
    -- with `g`, which identifies `Hᵈ(F, F ∖ {y}; G, L)` with `L`.
    obtain rfl : p = d := by omega
    let ε := asIso ((TopCat.of F).singularHomology₀ε L)
    refine (Function.Bijective.of_comp_iff' ε.toLinearEquiv.bijective _).1 ?_
    convert bijective_singularKronecker_of_span_eq_top e hd L hγ using 1
    funext β
    exact (congrArg ε.toLinearEquiv (Q.singularCapWith_apply L g p 0 h β)).trans
      (ConcreteCategory.congr_hom (Q.singularCap_comp_singularHomology₀ε Λ _ h β) g)
  · -- Otherwise both sides vanish: local cohomology is concentrated in degree `d`, and the
    -- homology of `F` in degree zero.
    have : Module.Projective Λ G := .of_equiv e.symm
    have h₁ : IsZero (Q.singularCohomology G Λ L p) :=
      isZero_singularCohomology_complSingleton_of_ne G L (OpenPartialHomeomorph.refl F)
        (Set.mem_univ y) hd (by omega)
    have h₂ := isZero_singularHomologyFunctor_of_contractibleSpace L (TopCat.of F) hq
    have := h₁.isIso h₂ (Q.singularCapWith L g p q h)
    exact ConcreteCategory.bijective_of_isIso _

end TauCeti
