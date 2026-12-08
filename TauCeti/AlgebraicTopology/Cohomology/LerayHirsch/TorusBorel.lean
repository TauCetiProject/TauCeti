/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel

/-!
# The Leray–Hirsch theorem for the finite Borel constructions of a torus space

Let `T = (S¹)^ι` be the torus of a finite type `ι`, let `M` be a space with a continuous action of
`T`, and let `π : ETₙ ×_T M → (CPⁿ)^ι` be its `n`-th finite Borel construction
(`TauCeti.ComplexProjectiveSpace.TorusBorel`), the bundle with fibre `M` associated with the finite
torus model `ETₙ = (S²ⁿ⁺¹)^ι → (CPⁿ)^ι`. Let `k` be a commutative ring such that the homology
`H_d(M; k)` is projective, and finitely generated for `d ≤ N`. This file proves the
**Leray–Hirsch theorem** for `π`: if classes `e d : ι' d → Hᵈ(ETₙ ×_T M; k)` restrict, along the
inclusion `v ↦ [x₀, v]` of one fibre and for every `d ≤ N`, to a basis of `Hᵈ(M; k)`, then

`⨁_{d + q = m} ⨁_{i : ι' d} H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)`,
`(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`,

is bijective in every degree `m ≤ N`
(`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective`). So in degrees up to `N`
every class of `ETₙ ×_T M` is uniquely a sum `∑ π^* a_{d,i} ⌣ e_{d,i}`. This is the finite-stage
form of the statement that the equivariant cohomology `H_T^*(M; k)` is a free `H^*(BT; k)`-module
on lifts of a basis of `H^*(M; k)`, whenever such lifts exist. The base `(CPⁿ)^ι` is compact and the
total space `(S²ⁿ⁺¹)^ι` of the torus model is path connected, so this is the Leray–Hirsch theorem
for associated bundles, `TauCeti.AssociatedBundle.lerayHirsch_bijective_of_fiberInclusion`.

Classes for one stage can be taken from the next stage. The stage inclusion
`ETₙ ×_T M → ETₙ₊₁ ×_T M` commutes with the fibre inclusions, so if classes on `ETₙ₊₁ ×_T M`
satisfy the hypothesis, then the Leray–Hirsch map of `ETₙ ×_T M` with their restrictions is
bijective in the same range
(`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_succ`).

For a trivial action such classes always exist. The Borel construction is then the product
`(CPⁿ)^ι × M`, and the pullbacks of a basis of `H^*(M; k)` along `[x, v] ↦ v` restrict to that
basis on every fibre. So trivial torus spaces, such as the fixed locus of any torus space, are
equivariantly formal at every finite stage
(`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_trivial`).

## Main results

* `TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective`: the Leray–Hirsch theorem for
  the finite Borel construction `ETₙ ×_T M → (CPⁿ)^ι`.
* `TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_succ`: classes satisfying
  the Leray–Hirsch hypothesis on the next stage restrict to classes for which the Leray–Hirsch map
  is bijective.
* `TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_trivial`: for a trivial
  action, the classes pulled back from `M` satisfy the Leray–Hirsch theorem.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Metric MonoidalCategory TauCeti.AssociatedBundle

universe w u

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type w} [Finite ι] {n : ℕ} {M : Type w} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {k : Type w} [CommRing k] {ι' : ℕ → Type u} [∀ d, DecidableEq (ι' d)]
  [∀ d, Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) d).obj
    (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M))]

/-- **The Leray–Hirsch theorem for a finite Borel construction.** Let `M` be a space with a
continuous action of the torus `T = (S¹)^ι` whose homology `H_d(M; k)` is projective, and finitely
generated for `d ≤ N`. If the classes `e d : ι' d → Hᵈ(ETₙ ×_T M; k)` restrict, along the fibre
inclusion `v ↦ [x₀, v]` and for every `d ≤ N`, to a basis of `Hᵈ(M; k)`, then the Leray–Hirsch
map `⨁_{d + q = m} ⨁_{i : ι' d} H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)`,
`(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`, is bijective in every degree `m ≤ N`. -/
theorem lerayHirsch_torusBorel_bijective (N : ℕ)
    (hM : ∀ d ≤ N, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M)))
    (e : ∀ d, ι' d → (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (x₀ : ET ι n)
    (he : ∀ d ≤ N,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d (e d i))) :
    ∀ m ≤ N, Function.Bijective (TopCat.lerayHirsch
      (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  simp only [torusBorelFiberInclusion_eq_fiberInclusion] at he
  exact lerayHirsch_bijective_of_fiberInclusion N hM e _ he

/-- **Leray–Hirsch classes restrict to the previous stage.** Let `e d : ι' d → Hᵈ(ETₙ₊₁ ×_T M; k)`
be classes restricting, along the fibre inclusion `v ↦ [x₀, v]` of `ETₙ₊₁ ×_T M` at the image of
a point `x₀` of `ETₙ` and for every `d ≤ N`, to a basis of `Hᵈ(M; k)`. Then the Leray–Hirsch map of
`ETₙ ×_T M → (CPⁿ)^ι` with the restrictions of `e` along the stage inclusion
`ETₙ ×_T M → ETₙ₊₁ ×_T M` is bijective in every degree `m ≤ N`. -/
theorem lerayHirsch_torusBorel_bijective_of_succ (N : ℕ)
    (hM : ∀ d ≤ N, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M)))
    (e : ∀ d, ι' d → (TopCat.of (TotalSpace M (TorusBorel ι (n + 1) M))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (x₀ : ET ι n)
    (he : ∀ d ≤ N,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x₀))) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x₀))) d (e d i))) :
    ∀ m ≤ N, Function.Bijective (TopCat.lerayHirsch
      (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m
      fun d i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) d (e d i)) := by
  refine lerayHirsch_bijective_of_forall_fiberInclusion N hM _ fun p d hd ↦ ?_
  obtain ⟨b, x, rfl⟩ := p
  rw [← MapFiber.totalSpaceHomeomorph_symm_apply, ← torusBorelFiberInclusion_eq_fiberInclusion]
  -- Restricting along the stage inclusion and then the fibre inclusion of `x` is restricting along
  -- the fibre inclusion of the image of `x`, which is joined to that of the image of `x₀`.
  have hcomp : TopCat.ofHom (torusBorelFiberInclusion M x) ≫
      TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩ =
        TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x)) :=
    TopCat.ext fun v ↦ congrFun (torusBorelInclusion_comp_torusBorelFiberInclusion x) v
  have hres (i : ι' d) :
      TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x)) d
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) d (e d i)) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x₀))) d (e d i) := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hcomp,
      torusBorelFiberInclusion_eq_fiberInclusion, torusBorelFiberInclusion_eq_fiberInclusion,
      singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined _ _)]
  simp only [hres]
  exact he d hd

/-- **Trivial torus spaces are equivariantly formal at the finite stages.** Let the torus act
trivially on a space `M` whose homology `H_d(M; k)` is projective, and finitely generated for
`d ≤ N`, and let `b d : ι' d → Hᵈ(M; k)` be a basis for every `d ≤ N`. Pull these classes back
along `ETₙ ×_T M ≃ₜ (CPⁿ)^ι × M → M`, `[x, v] ↦ v`. Then the Leray–Hirsch map
`⨁_{d + q = m} ⨁_{i : ι' d} H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)` of these classes is bijective in
every degree `m ≤ N`. This applies to the fixed locus of a torus space. -/
theorem lerayHirsch_torusBorel_bijective_of_trivial
    (hT : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), t • v = v) (N : ℕ)
    (hM : ∀ d ≤ N, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M)))
    (b : ∀ d, ι' d → (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) d)
    (hb : ∀ d ≤ N, LinearIndependent k (b d) ∧ ⊤ ≤ Submodule.span k (Set.range (b d))) :
    ∀ m ≤ N, Function.Bijective (TopCat.lerayHirsch
      (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m
      fun d i ↦ TopCat.singularCohomologyMap (TopCat.ofHom
        ⟨fun z ↦ (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hT z).2,
          continuous_snd.comp (prodHomeomorphOfTrivial _ hT).continuous⟩) d (b d i)) := by
  obtain ⟨x₀⟩ : Nonempty (ET ι n) :=
    ⟨fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine lerayHirsch_torusBorel_bijective N hM _ x₀ fun d hd ↦ ?_
  -- The fibre inclusion `v ↦ [x₀, v]` followed by `[x, v] ↦ v` is the identity of `M`.
  have hcomp : TopCat.ofHom (torusBorelFiberInclusion M x₀) ≫ TopCat.ofHom
      ⟨fun z ↦ (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hT z).2,
        continuous_snd.comp (prodHomeomorphOfTrivial _ hT).continuous⟩ = 𝟙 (TopCat.of M) :=
    TopCat.ext fun v ↦ by simp
  simp only [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hcomp,
    TopCat.singularCohomologyMap_id, ModuleCat.id_apply]
  exact hb d hd

end TauCeti.ComplexProjectiveSpace
