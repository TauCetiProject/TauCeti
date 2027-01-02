/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.RingTheory.Poisson.Basic
public import TauCeti.Topology.Stratification.Conical
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Symplectic.Hamiltonian.CanonicalTransformation
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Stratified symplectic spaces

A singular reduced space need not be a manifold, but it is a union of symplectic manifolds, its
strata, glued together by a Poisson algebra of functions on the whole space. Sjamaar and Lerman call
such a space a *stratified symplectic space*: a decomposed space `X` together with a subalgebra
`C^∞(X)` of the continuous functions, the *smooth functions*, and a Poisson bracket on `C^∞(X)`,
such that every stratum is a symplectic manifold and restricting the smooth functions to a stratum
is a Poisson map into the smooth functions on that stratum.

This file states the definition for a function `τ : X → ι` giving the type of a point, whose
strata are the connected components of the sets of points of a given type
(`TauCeti.stratum`), a subalgebra `A` of the real functions on `X` and a bracket `B` of real
functions on `X`.

* **Symplectic strata.** A subset `S` of `X` is a *symplectic stratum* for `A` and `B`
  (`TauCeti.IsSymplecticStratum`) if the subspace `S` carries a smooth manifold structure,
  modelled on some `ℝⁿ`, and a symplectic form `σ`, such that every function of `A` restricts to a
  smooth function on `S`, and the bracket of two functions of `A` restricts to the Poisson bracket
  of their restrictions for `σ`. The manifold structure lives on the subspace `S` itself, so its
  topology is the one induced by `X`.
* **Stratified symplectic spaces.** The triple `(τ, A, B)` is a *stratified symplectic space*
  (`TauCeti.IsStratifiedSymplecticSpace`) if `X` is Hausdorff and paracompact, `τ` is a
  cone-charted decomposition of `X` (`TauCeti.IsConeChartedDecomposition`), so that its strata are
  locally closed, locally finite and satisfy the frontier condition; the functions of `A` are
  continuous; `B` restricts to a Poisson bracket on the algebra `A` (`TauCeti.PoissonBracket`), so
  that `A` is a Poisson algebra; and every stratum is a symplectic stratum for `A` and `B`. The
  inductive conditions of Sjamaar–Lerman on the links of the cone charts are not part of this
  definition.

A symplectic stratum is most often found as a piece of a symplectic manifold `(Q, η)` embedded in
`X`: if `j : Q → X` is a topological embedding along which the functions of `A` restrict to smooth
functions and `B` restricts to the Poisson bracket of `η`, then the image under `j` of every open
subset of `Q`, such as a connected component, is a symplectic stratum
(`TauCeti.isSymplecticStratum_image`, `TauCeti.isSymplecticStratum_image_connectedComponent`).
The manifold structure on the image is the one transported from `Q` along `j`. The singular
reduced space of a proper Hamiltonian action is a stratified symplectic space in this sense
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isStratifiedSymplecticSpace_orbitType`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.StratifiedSymplectic`).

## Main definitions

* `TauCeti.IsSymplecticStratum A B S`: the subspace `S` is a symplectic manifold into which the
  functions of `A` restrict smoothly, with `B` restricting to its Poisson bracket.
* `TauCeti.IsStratifiedSymplecticSpace τ A B`: `(τ, A, B)` is a stratified symplectic space.

## Main results

* `TauCeti.IsStratifiedSymplecticSpace.bracket_mem`: the bracket of two smooth functions is
  smooth.
* `TauCeti.isSymplecticStratum_image`, `TauCeti.isSymplecticStratum_image_connectedComponent`:
  the image of an open subset, or of a connected component, of an embedded symplectic manifold
  along which `A` and `B` restrict is a symplectic stratum.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definitions 1.1 and 1.12.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Section 1.
-/

public section

noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

universe u v w

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- A subset `S` of `X` is a **symplectic stratum** for a subalgebra `A` of the real functions on
`X` and a bracket `B` of real functions on `X` if the subspace `S` carries a smooth manifold
structure, modelled on `ℝⁿ` for some `n`, and a symplectic form `σ`, such that the restriction to
`S` of every function of `A` is smooth and, for `f, g ∈ A`, the restriction of `B f g` is the
Poisson bracket for `σ` of the restrictions of `f` and `g`. -/
def IsSymplecticStratum (A : Subalgebra ℝ (X → ℝ)) (B : (X → ℝ) → (X → ℝ) → X → ℝ)
    (S : Set X) : Prop :=
  ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S)
    (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ S)
    (σ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) S), σ.IsSymplectic ∧
      (∀ f ∈ A, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (f ∘ (Subtype.val : S → X))) ∧
      ∀ f ∈ A, ∀ g ∈ A, B f g ∘ (Subtype.val : S → X) =
        σ.poissonBracket (f ∘ (Subtype.val : S → X)) (g ∘ (Subtype.val : S → X))

/-- Unfolding `TauCeti.IsSymplecticStratum`. -/
theorem isSymplecticStratum_iff {A : Subalgebra ℝ (X → ℝ)} {B : (X → ℝ) → (X → ℝ) → X → ℝ}
    {S : Set X} : IsSymplecticStratum A B S ↔
      ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S)
        (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ S)
        (σ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) S), σ.IsSymplectic ∧
          (∀ f ∈ A, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (f ∘ (Subtype.val : S → X))) ∧
          ∀ f ∈ A, ∀ g ∈ A, B f g ∘ (Subtype.val : S → X) =
            σ.poissonBracket (f ∘ (Subtype.val : S → X)) (g ∘ (Subtype.val : S → X)) :=
  Iff.rfl

/-- A **stratified symplectic space**, in a weakened form of Definition 1.12 of Sjamaar and
Lerman: `X` is Hausdorff and paracompact; the function `τ`, giving the type of a point, is a
cone-charted decomposition of `X`; the functions of the subalgebra `A`, the smooth functions on
`X`, are continuous; the bracket `B` restricts to a Poisson bracket on `A`; and every stratum of
`τ` is a symplectic stratum for `A` and `B`, so that restriction to a stratum is a Poisson map into
its smooth functions. The links of the cone charts are spaces in the universe `w`.

This is weaker than the definition of Sjamaar and Lerman: the links of the cone charts are not
required to be stratified spaces themselves. -/
structure IsStratifiedSymplecticSpace (τ : X → ι) (A : Subalgebra ℝ (X → ℝ))
    (B : (X → ℝ) → (X → ℝ) → X → ℝ) : Prop where
  /-- The space is Hausdorff. -/
  t2Space : T2Space X
  /-- The space is paracompact. -/
  paracompactSpace : ParacompactSpace X
  /-- The types decompose `X` with conical charts. -/
  isConeChartedDecomposition : IsConeChartedDecomposition.{u, v, w} τ
  /-- The smooth functions are continuous. -/
  continuous_of_mem {f : X → ℝ} : f ∈ A → Continuous f
  /-- The bracket restricts to a Poisson bracket on the smooth functions. -/
  exists_poissonBracket : ∃ π : PoissonBracket ℝ A, ∀ f g : A, (π f g : X → ℝ) = B f g
  /-- Every stratum is a symplectic manifold, and restriction to it is a Poisson map. -/
  isSymplecticStratum (x : X) : IsSymplecticStratum A B (stratum τ x)

variable {A : Subalgebra ℝ (X → ℝ)} {B : (X → ℝ) → (X → ℝ) → X → ℝ}

/-- In a stratified symplectic space, the bracket of two smooth functions is smooth. -/
theorem IsStratifiedSymplecticSpace.bracket_mem {τ : X → ι}
    (h : IsStratifiedSymplecticSpace.{u, v, w} τ A B) {f g : X → ℝ} (hf : f ∈ A) (hg : g ∈ A) :
    B f g ∈ A := by
  obtain ⟨π, hπ⟩ := h.exists_poissonBracket
  exact hπ ⟨f, hf⟩ ⟨g, hg⟩ ▸ (π ⟨f, hf⟩ ⟨g, hg⟩).property

/-- **Embedded pieces of symplectic manifolds are symplectic strata.** Let `(Q, η)` be a
symplectic manifold modelled on `ℝⁿ` and `j : Q → X` a topological embedding such that every
function of `A` restricts along `j` to a smooth function and, for `f, g ∈ A`, the bracket `B f g`
restricts along `j` to the Poisson bracket for `η` of the restrictions of `f` and `g`. Then the
image under `j` of every open subset of `Q` is a symplectic stratum for `A` and `B`. -/
theorem isSymplecticStratum_image {n : ℕ} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Q]
    {η : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Q} (hη : η.IsSymplectic) {j : Q → X}
    (hj : IsEmbedding j)
    (hA : ∀ f ∈ A, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (f ∘ j))
    (hB : ∀ f ∈ A, ∀ g ∈ A, B f g ∘ j = η.poissonBracket (f ∘ j) (g ∘ j)) (U : Opens Q) :
    IsSymplecticStratum A B (j '' U) := by
  -- Transport the manifold structure of `U` to its image along `j`.
  let e : (j '' U) ≃ₜ U := (hj.homeomorphImage (U : Set Q)).symm
  let := e.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin n))
  have := e.pullback_isManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
  let Φ := e.pullbackDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
  let ηU := SmoothForm.mpullback (Subtype.val : U → Q) contMDiff_subtypeVal η
  -- Read in `U`, the inclusion of the image is `j`.
  have hcomp (f : X → ℝ) : f ∘ Subtype.val = ((f ∘ j) ∘ Subtype.val) ∘ Φ := by
    funext x
    have hx : j (e x) = x :=
      congrArg Subtype.val ((hj.homeomorphImage (U : Set Q)).apply_symm_apply x)
    simp only [Function.comp_apply, Φ, Homeomorph.coe_pullbackDiffeomorph, hx]
  have hΦ : SmoothTwoForm.IsSymplectomorphism (SmoothForm.mpullback Φ Φ.contMDiff ηU) ηU Φ :=
    SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq.2 rfl
  refine ⟨n, _, this, SmoothForm.mpullback Φ Φ.contMDiff ηU,
    (Φ.isLocalDiffeomorph.isSymplectic_mpullback_iff Φ.surjective).2
      (hη.mpullback_subtype_val U), fun f hf ↦ ?_, fun f hf g hg ↦ funext fun x ↦ ?_⟩
  · rw [hcomp f]
    exact ((hA f hf).comp contMDiff_subtypeVal).comp Φ.contMDiff
  · rw [hcomp f, hcomp g, hcomp (B f g), hΦ.poissonBracket_comp (by simp),
      SmoothTwoForm.poissonBracket_comp_subtype_val, ← hB f hf g hg]
    rfl

/-- **Embedded components of symplectic manifolds are symplectic strata.** Let `(Q, η)` be a
symplectic manifold modelled on `ℝⁿ` and `j : Q → X` a topological embedding along which the
functions of `A` restrict to smooth functions and `B` restricts to the Poisson bracket of `η`.
Then the image under `j` of every connected component of `Q` is a symplectic stratum for `A` and
`B`. -/
theorem isSymplecticStratum_image_connectedComponent {n : ℕ} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Q]
    {η : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Q} (hη : η.IsSymplectic) {j : Q → X}
    (hj : IsEmbedding j)
    (hA : ∀ f ∈ A, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (f ∘ j))
    (hB : ∀ f ∈ A, ∀ g ∈ A, B f g ∘ j = η.poissonBracket (f ∘ j) (g ∘ j)) (s : Q) :
    IsSymplecticStratum A B (j '' connectedComponent s) :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) Q
  isSymplecticStratum_image hη hj hA hB ⟨_, isOpen_connectedComponent⟩

end TauCeti
