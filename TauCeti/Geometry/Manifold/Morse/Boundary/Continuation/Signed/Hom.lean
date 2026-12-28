/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.CoefficientChange
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Constant
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDegreeOneHomotopy

/-!
# The integral continuation morphism of Morse chain complexes

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them and orientation data `𝔬₀` and `𝔬₁`, and let `Φ` be a diffeomorphism
of `M`. The integral continuation map along `Φ`
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) preserves the Morse index, so it restricts
to the chains of each index (`TauCeti.IsAdaptedPseudoGradient.signedContinuationMapAt`). When the
pseudo-gradients are Morse–Smale and the continuation map commutes with the integral Morse
boundaries, these graded
maps form a morphism of integral Morse chain complexes
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationHom`), which induces the continuation map on
Morse homology with coefficients in `R` through `HomologicalComplex.homologyMap`. The commutation
holds when `(X₀, Φ^* X₁)` is a Morse–Smale pair of Morse–Smale pseudo-gradients
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap`),
in particular along the transition diffeomorphisms from `a` to `b` of a transverse continuation,
for `a` sufficiently negative and `b` sufficiently positive
(`TauCeti.IsTransverseContinuation.eventually_signedMorseBoundary_comp_signedContinuationMap`).

The morphism has the following properties.

* **Dependence on `Φ`.** It only depends on the integral continuation map along `Φ`
  (`TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_congr`). So for a continuation field the
  morphisms along the transition diffeomorphisms from `a` to `b` agree for all sufficiently
  negative `a` and sufficiently positive `b`
  (`TauCeti.IsContinuationField.eventually_signedContinuationHom_continuationTransition_eq`).
* **The constant path.** Along a flow map of a Morse–Smale pseudo-gradient, with the same
  orientation data at both ends, it is the identity of the integral Morse complex
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedContinuationHom_eq_id_of_coe_eq_flow`);
  so is the morphism of the constant continuation field
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedContinuationHom_constantContinuationField`),
  whose continuation map commutes with the boundary
  (`IsMorseSmale.signedMorseBoundary_comp_signedContinuationMap_constantContinuationField`, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`).
* **Homotopies.** A signed degree-one map `K` with `∂₁ ∘ K + K ∘ ∂₀ = Φ_* - Ψ_*`, for the integral
  continuation maps along `Φ` and `Ψ`, is a chain homotopy between the two continuation morphisms
  (`TauCeti.IsAdaptedPseudoGradient.signedContinuationHomotopy`), so they induce the same map on
  Morse homology (`Homotopy.homologyMap_eq`). This is how the integral digon homotopy of a family
  of continuations, `TauCeti.signedDegreeOneMap` of the rigid parametrized intersections, acts once
  its boundary identity holds.
* **Change of coefficients.** The commutation with the boundaries passes along ring homomorphisms
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedContinuationMap_of_ringHom`). For
  a homomorphism `g : R →+* S` of commutative rings, extending the scalars of the morphism over `R`
  along `g` gives the morphism over `S`, under the change of coefficients
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIso` of the Morse
  complexes (`TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_baseChange`). For a transverse
  continuation the morphism over `ℤ` along the transition diffeomorphisms from `a` to `b` therefore
  reduces modulo two to the mod-two continuation morphism `TauCeti.morseContinuationHom`, for `a`
  sufficiently negative and `b` sufficiently positive
  (`TauCeti.IsTransverseContinuation.eventually_signedContinuationHom_zmod_two`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedContinuationMapAt`: the integral continuation map between the chains of index `n`.
* `signedContinuationHom`: the integral continuation morphism of Morse chain complexes.
* `signedContinuationHomotopy`: the chain homotopy between two continuation morphisms given by a
  signed degree-one map.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mapDomain_signedContinuationMapAt`: the graded and total
  continuation maps agree.
* `TauCeti.IsAdaptedPseudoGradient.signedContinuationMapAt_single_of_signedContinuationMap_single`:
  the graded continuation of a critical point sent to a critical point.
* `TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_f_apply`,
  `TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_comp_f_hom_apply`: in degree `n` the
  morphism, and its composite with any morphism, is given by the graded continuation map.
* `TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_congr`: the morphism only depends on the
  integral continuation map.
* `TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_eq_comp`: a continuation map which is the
  composite of two others gives the composite morphism.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedContinuationHom_eq_id_of_coe_eq_flow`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedContinuationHom_constantContinuationField`:
  the constant-path identity.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedContinuationMap_of_ringHom`: the
  commutation with the boundaries passes along ring homomorphisms.
* `TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_baseChange`: compatibility with changes of
  coefficients.
* `TauCeti.IsTransverseContinuation.eventually_signedContinuationHom_zmod_two`: the reduction
  modulo two.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1–4.2 (continuation maps over `ℤ`, and their chain
  homotopies).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open CategoryTheory Filter
open scoped ContDiff Manifold TensorProduct ChangeOfRings

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The graded integral continuation map -/

section Graded

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)

/-- **The graded integral continuation map** along a diffeomorphism `Φ` of `M`, with coefficients
in a ring `R`: the `R`-linear map from the free module on the critical points of `f₀` of index `n`
to the free module on the critical points of `f₁` of index `n` sending `p` to the sum of the
critical points `q`, each weighted by the coefficient `signedContinuationCoeff`. It is the
restriction of `signedContinuationMap` to the chains of index `n`
(`TauCeti.IsAdaptedPseudoGradient.mapDomain_signedContinuationMapAt`). -/
noncomputable def signedContinuationMapAt (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (R : Type*) [Ring R]
    (n : ℕ) :
    ({p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ R) →ₗ[R]
      ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n} →₀ R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap R fun p q ↦ hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R] {n : ℕ}

/-- The coefficient of `q` in the graded continuation of a chain `c` is the sum over the critical
points `p` of index `n` of `c p` times the coefficient `signedContinuationCoeff`. -/
theorem signedContinuationMapAt_apply
    (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ R)
    (q : {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n}) :
    hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n c q =
      c.sum fun p a ↦ a * (hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_apply _ c q

/-- The coefficient of `q` in the graded continuation of `a • p` is `a` times the coefficient
`signedContinuationCoeff`. -/
@[simp]
theorem signedContinuationMapAt_single_apply
    (p : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n}) (a : R)
    (q : {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n}) :
    hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n (Finsupp.single p a) q =
      a * (hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_single_apply _ p a q

/-- **The graded and total continuation maps agree.** Including the chains of index `n` into all
Morse chains intertwines the graded integral continuation map with the total one
`signedContinuationMap`: the continuation of a chain of index `n` is a chain of index `n`. -/
@[simp]
theorem mapDomain_signedContinuationMapAt
    (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ R) :
    (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n c).mapDomain Subtype.val =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R (c.mapDomain Subtype.val) := by
  ext r
  rw [signedContinuationMap_apply,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul ..]
  by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = n
  · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨r, hr⟩).trans
      (signedContinuationMapAt_apply hX₀ hX₁ 𝔬₀ 𝔬₁ Φ hf₁ c ⟨r, hr⟩)
  · -- Outside index `n` both sides vanish: the left side by support, the right side because every
    -- continuation coefficient from index `n` to `r` is zero.
    rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ ↦ hr (hq ▸ q.property), Finsupp.sum]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    rw [signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ (by grind), Int.cast_zero,
      mul_zero]

/-- **Change of coefficients.** An additive map `g : R → R'`, for instance a ring homomorphism,
applied to the coefficients of the chains, intertwines the graded integral continuation maps with
coefficients in `R` and in `R'`. -/
theorem mapRange_signedContinuationMapAt {R' F : Type*} [Ring R'] [FunLike F R R']
    [AddMonoidHomClass F R R'] (g : F)
    (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ R) :
    Finsupp.mapRange g (map_zero g) (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n c) =
      hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R' n (Finsupp.mapRange g (map_zero g) c) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.mapRange_intMatrixMap _ g c

variable {hX₀ hX₁ 𝔬₀ 𝔬₁ Φ}

variable {hf₁} in
/-- **The graded continuation of a critical point.** If the total integral continuation map sends
the critical point `p` of index `n` to the critical point `q`, then the graded one sends `a • p` to
`a • q`. -/
theorem signedContinuationMapAt_single_of_signedContinuationMap_single
    {p : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n}}
    {q : {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n}}
    (h : hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R (Finsupp.single p.val 1) =
      Finsupp.single q.val 1) (a : R) :
    hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n (Finsupp.single p a) = Finsupp.single q a := by
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  rw [mapDomain_signedContinuationMapAt, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    ← Finsupp.smul_single_one p.val, map_smul, h, Finsupp.smul_single_one]

/-- **The graded maps only depend on the total map**: along two diffeomorphisms `Φ` and `Ψ` with
the same integral continuation map, the graded integral continuation maps agree. -/
theorem signedContinuationMapAt_congr {Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (h : hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R) (n : ℕ) :
    hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n =
      hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R n := by
  ext p : 2
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  simp [h]

/-- **The graded continuation map commutes with the graded boundaries** when the total integral
continuation map commutes with the total integral Morse boundaries. -/
theorem signedMorseBoundaryAt_comp_signedContinuationMapAt (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (n : ℕ) :
    hX₁.signedMorseBoundaryAt 𝔬₁ hf₁ R n ∘ₗ
        hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R (n + 1) =
      hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n ∘ₗ hX₀.signedMorseBoundaryAt 𝔬₀ hf₀ R n := by
  ext p : 2
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  simpa using LinearMap.congr_fun hcomm (Finsupp.single p.val 1)

end Graded

/-! ### The continuation morphism -/

section Hom

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  {Φ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁}
  {R : Type*} [Ring R] (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)

/-- **The integral continuation morphism.** An integral continuation map along `Φ`, with
coefficients in `R`, that commutes with the integral Morse boundaries, `∂₁ ∘ Φ_* = Φ_* ∘ ∂₀`, as a
morphism from the integral Morse chain complex of `(f₀, X₀)` to that of `(f₁, X₁)`; in degree `n`
it is the graded continuation map `signedContinuationMapAt`. It induces the continuation map on
Morse homology with coefficients in `R`. The commutation holds when `(X₀, Φ^* X₁)` is a Morse–Smale
pair of Morse–Smale pseudo-gradients
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap`).
-/
noncomputable def signedContinuationHom
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R) :
    h₀.signedMorseComplex 𝔬₀ hf₀ R ⟶ h₁.signedMorseComplex 𝔬₁ hf₁ R where
  f n := ModuleCat.ofHom (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n)
  comm' := by
    rintro _ n rfl
    rw [IsMorseSmale.signedMorseComplex_d, IsMorseSmale.signedMorseComplex_d]
    exact congrArg ModuleCat.ofHom
      (signedMorseBoundaryAt_comp_signedContinuationMapAt hf₁ hf₀ hcomm n)

/-- The component of the integral continuation morphism in degree `n` is the graded integral
continuation map. -/
@[simp]
theorem signedContinuationHom_f
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (n : ℕ) :
    (signedContinuationHom h₀ h₁ hcomm).f n =
      ModuleCat.ofHom (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n) :=
  (rfl)

/-- The component of the integral continuation morphism in degree `n`, applied to a chain of
index `n`, is the graded integral continuation map applied to it. -/
theorem signedContinuationHom_f_apply
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (n : ℕ) (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ R) :
    ((signedContinuationHom h₀ h₁ hcomm).f n).hom c =
      hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n c := by
  rw [signedContinuationHom_f]
  -- `ModuleCat.hom_ofHom` does not fire: the morphism is typed between the terms
  -- `(signedMorseComplex _).X n`, which are the chain modules only by definition.
  exact ModuleCat.ofHom_apply _ c

/-- The composite of the integral continuation morphism with a morphism `G` out of the target
complex, in degree `n` and applied to a chain of index `n`, is `G` applied to the graded integral
continuation of the chain. -/
theorem signedContinuationHom_comp_f_hom_apply
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    {C : ChainComplex (ModuleCat R) ℕ} (G : h₁.signedMorseComplex 𝔬₁ hf₁ R ⟶ C) (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ R) :
    ((signedContinuationHom h₀ h₁ hcomm ≫ G).f n).hom c =
      (G.f n).hom (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n c) := by
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact congrArg (G.f n).hom (signedContinuationHom_f_apply h₀ h₁ hcomm n c)

/-- **The continuation morphism only depends on the continuation map**: along two diffeomorphisms
`Φ` and `Ψ` with the same integral continuation map, the integral continuation morphisms agree. -/
theorem signedContinuationHom_congr
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hcomm' : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (h : hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R) :
    signedContinuationHom h₀ h₁ hcomm = signedContinuationHom h₀ h₁ hcomm' := by
  ext n : 1
  rw [signedContinuationHom_f, signedContinuationHom_f, signedContinuationMapAt_congr hf₁ h]

/-- **Composites of continuation morphisms.** If the integral continuation map along `Θ` from `X₀`
to `X₂` is the continuation map along `Φ` from `X₀` to `X₁` followed by that along `Ψ` from `X₁`
to `X₂`, then the integral continuation morphism along `Θ` is the continuation morphism along `Φ`
followed by that along `Ψ`, and so on Morse homology the map along `Θ` is the composite of the two
others (`HomologicalComplex.homologyMap_comp`). -/
theorem signedContinuationHom_eq_comp {f₂ : M → ℝ} {X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₂ : MorseOrientation f₂ X₂}
    {hf₂ : IsMorse 𝓘(ℝ, E) f₂} (h₂ : hX₂.IsMorseSmale) {Θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hcomm₀₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hcomm₁₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R)
    (hcomm₀₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R =
      hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (h : hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R) :
    signedContinuationHom h₀ h₂ hcomm₀₂ =
      signedContinuationHom h₀ h₁ hcomm₀₁ ≫ signedContinuationHom h₁ h₂ hcomm₁₂ := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- The components are read off by the applied lemmas rather than by rewriting: the morphisms are
  -- typed between the terms `(signedMorseComplex _).X n`, which are the chain modules only by
  -- definition. Both sides are then compared after including the chains of index `n`.
  refine (signedContinuationHom_f_apply h₀ h₂ hcomm₀₂ n c).trans <|
    .trans ?_ (signedContinuationHom_comp_f_hom_apply h₀ h₁ hcomm₀₁ _ n c).symm
  refine .trans ?_ (signedContinuationHom_f_apply h₁ h₂ hcomm₁₂ n _).symm
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  rw [mapDomain_signedContinuationMapAt hX₀ hX₂ 𝔬₀ 𝔬₂ Θ hf₂ c,
    mapDomain_signedContinuationMapAt hX₁ hX₂ 𝔬₁ 𝔬₂ Ψ hf₂,
    mapDomain_signedContinuationMapAt hX₀ hX₁ 𝔬₀ 𝔬₁ Φ hf₁ c, h, LinearMap.comp_apply]

/-- **The chain homotopy of a signed degree-one map between continuation morphisms.** Let `K` be the
signed degree-one map of a slice family `S` with signs `σ`. When `∂₁ ∘ K + K ∘ ∂₀ = Φ_* - Ψ_*` for
the integral continuation maps along `Φ` and `Ψ`, the graded degree-one maps form a chain homotopy
from the continuation morphism along `Φ` to that along `Ψ`, so the two induce the same map on Morse
homology with coefficients in `R` (`Homotopy.homologyMap_eq`). -/
noncomputable def signedContinuationHomotopy {α : Type*} {S : M → M → Set α}
    {σ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ → α → ℤ}
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hcomm' : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hK : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ signedDegreeOneMap S σ hf₁ R +
        signedDegreeOneMap S σ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R -
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R) :
    Homotopy (signedContinuationHom h₀ h₁ hcomm) (signedContinuationHom h₀ h₁ hcomm') :=
  signedDegreeOneHomotopy _ _ (signedContinuationHom_f h₀ h₁ hcomm)
    (signedContinuationHom_f h₀ h₁ hcomm')
    (fun _ ↦ mapDomain_signedContinuationMapAt hX₀ hX₁ 𝔬₀ 𝔬₁ Φ hf₁)
    (fun _ ↦ mapDomain_signedContinuationMapAt hX₀ hX₁ 𝔬₀ 𝔬₁ Ψ hf₁) hK

/-- The components of the chain homotopy between continuation morphisms are the graded degree-one
maps. -/
@[simp]
theorem signedContinuationHomotopy_hom {α : Type*} {S : M → M → Set α}
    {σ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ → α → ℤ}
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hcomm' : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hK : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ signedDegreeOneMap S σ hf₁ R +
        signedDegreeOneMap S σ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R -
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ R) (i j : ℕ) :
    (signedContinuationHomotopy h₀ h₁ hcomm hcomm' hK).hom i j =
      ModuleCat.ofHom (signedDegreeOneMapAt S σ hf₁ R i j) :=
  signedDegreeOneHomotopy_hom _ _ _ _ _ _ hK i j

end Hom

/-! ### The constant path -/

namespace IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X) {R : Type*} [Ring R]

include h in
/-- **Along a flow map, the graded integral continuation map is the identity**, for a Morse–Smale
pseudo-gradient with the same orientation data at both ends. -/
theorem signedContinuationMapAt_eq_id_of_coe_eq_flow {Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {t : ℝ}
    (hΨ : ⇑Ψ = hX.flow t) (n : ℕ) :
    hX.signedContinuationMapAt hX 𝔬 𝔬 Ψ hf R n = LinearMap.id := by
  ext p : 2
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  simp [h.signedContinuationMap_eq_id_of_coe_eq_flow hf 𝔬 hΨ R]

include h in
/-- **Along a flow map, the integral continuation map commutes with the Morse boundary**, since it
is the identity. -/
theorem signedMorseBoundary_comp_signedContinuationMap_of_coe_eq_flow
    {Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {t : ℝ} (hΨ : ⇑Ψ = hX.flow t) :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedContinuationMap hX 𝔬 𝔬 Ψ hf R =
      hX.signedContinuationMap hX 𝔬 𝔬 Ψ hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R := by
  rw [h.signedContinuationMap_eq_id_of_coe_eq_flow hf 𝔬 hΨ R, LinearMap.comp_id,
    LinearMap.id_comp]

include h in
/-- **The constant-path identity.** Along a flow map of a Morse–Smale pseudo-gradient, with the
same orientation data at both ends, the integral continuation morphism is the identity of the
integral Morse chain complex, so it induces the identity on Morse homology. -/
theorem signedContinuationHom_eq_id_of_coe_eq_flow {Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {t : ℝ}
    (hΨ : ⇑Ψ = hX.flow t)
    (hcomm : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedContinuationMap hX 𝔬 𝔬 Ψ hf R =
      hX.signedContinuationMap hX 𝔬 𝔬 Ψ hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R) :
    signedContinuationHom h h hcomm = 𝟙 (h.signedMorseComplex 𝔬 hf R) := by
  ext n : 1
  rw [signedContinuationHom_f, h.signedContinuationMapAt_eq_id_of_coe_eq_flow hf 𝔬 hΨ n,
    HomologicalComplex.id_f]
  -- The term of the integral Morse complex in degree `n` is the free module on which
  -- `LinearMap.id` acts (`IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplex_X`).
  exact ModuleCat.ofHom_id

variable {C : ℝ}
  (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
    fun z ↦ (⟨z, constantContinuationField X C z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))

include h in
/-- **The graded integral continuation map of a constant path is the identity**, for a
Morse–Smale pseudo-gradient with the same orientation data at both ends, along the transition
diffeomorphism of the constant continuation field for all times `a` and `b`. -/
@[simp]
theorem signedContinuationMapAt_constantContinuationField (a b : ℝ) (n : ℕ) :
    hX.signedContinuationMapAt hX 𝔬 𝔬 (continuationTransition C hVs a b) hf R n =
      LinearMap.id :=
  h.signedContinuationMapAt_eq_id_of_coe_eq_flow hf 𝔬
    (hX.coe_continuationTransition_constantContinuationField hVs a b) n

include h in
/-- **The integral continuation map of a constant path commutes with the Morse boundary**, since
it is the identity. -/
theorem signedMorseBoundary_comp_signedContinuationMap_constantContinuationField (a b : ℝ) :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ
        hX.signedContinuationMap hX 𝔬 𝔬 (continuationTransition C hVs a b) hf R =
      hX.signedContinuationMap hX 𝔬 𝔬 (continuationTransition C hVs a b) hf R ∘ₗ
        hX.signedMorseBoundary 𝔬 hf R := by
  rw [h.signedContinuationMap_constantContinuationField hVs hf 𝔬 a b R, LinearMap.comp_id,
    LinearMap.id_comp]

include h in
/-- **The continuation morphism of a constant path is the identity.** For a Morse–Smale
pseudo-gradient with the same orientation data at both ends, and all times `a` and `b`, the
integral continuation morphism along the transition diffeomorphism of the constant continuation
field is the identity of the integral Morse chain complex. -/
theorem signedContinuationHom_constantContinuationField (a b : ℝ)
    (hcomm : hX.signedMorseBoundary 𝔬 hf R ∘ₗ
        hX.signedContinuationMap hX 𝔬 𝔬 (continuationTransition C hVs a b) hf R =
      hX.signedContinuationMap hX 𝔬 𝔬 (continuationTransition C hVs a b) hf R ∘ₗ
        hX.signedMorseBoundary 𝔬 hf R) :
    signedContinuationHom h h hcomm = 𝟙 (h.signedMorseComplex 𝔬 hf R) :=
  h.signedContinuationHom_eq_id_of_coe_eq_flow hf 𝔬
    (hX.coe_continuationTransition_constantContinuationField hVs a b) hcomm

end IsMorseSmale

/-! ### Change of coefficients -/

section BaseChange

universe u v

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  {Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁}

/-- **The commutation with the boundaries passes along ring homomorphisms.** If the integral
continuation map along `Φ` with coefficients in `R` commutes with the integral Morse boundaries,
then so does the one with coefficients in `S`, for any ring homomorphism `g : R →+* S`: all of
these maps are given by integral matrices, and `g` applied to the coefficients intertwines them.
In particular the commutation over `ℤ` gives the commutation with coefficients in every ring,
along `Int.castRingHom`. -/
theorem signedMorseBoundary_comp_signedContinuationMap_of_ringHom {R S : Type*} [Ring R] [Ring S]
    (g : R →+* S)
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R) :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ S ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ S =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ S ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ S := by
  refine Finsupp.lhom_ext fun p a ↦ ?_
  -- `mapRange g` intertwines both composites with coefficients in `R` and in `S`, and
  -- `single p a` is `a` times the image of `single p 1`.
  have := congrArg (Finsupp.mapRange g (map_zero g))
    (LinearMap.congr_fun hcomm (Finsupp.single p 1))
  simp only [LinearMap.comp_apply, mapRange_signedMorseBoundary, mapRange_signedContinuationMap,
    Finsupp.mapRange_single, map_one] at this
  rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    this]

variable {R : Type u} {S : Type (max u v)} [CommRing R] [CommRing S] (g : R →+* S)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)

/-- **The continuation morphism commutes with changes of coefficients.** For a homomorphism
`g : R →+* S` of commutative rings, extending the scalars of the integral continuation morphism
with coefficients in `R` along `g` gives the integral continuation morphism with coefficients in
`S`, under the changes of coefficients `signedMorseComplexBaseChangeIso` of the two Morse
complexes. -/
theorem signedContinuationHom_baseChange
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R) :
    ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (signedContinuationHom h₀ h₁ hcomm) ≫
        (h₁.signedMorseComplexBaseChangeIso 𝔬₁ hf₁ g).hom =
      (h₀.signedMorseComplexBaseChangeIso 𝔬₀ hf₀ g).hom ≫
        signedContinuationHom h₀ h₁
          (signedMorseBoundary_comp_signedContinuationMap_of_ringHom g hcomm) := by
  ext n : 1
  refine ModuleCat.ExtendScalars.hom_ext
    fun (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ R) ↦ ?_
  -- The terms of the Morse complexes are the free modules on the critical points only by
  -- definition (`signedMorseComplex_X`), so rewriting the components inside the extended complex
  -- fails; the goal is restated on the underlying chains, with the composites evaluated.
  change (h₁.signedMorseComplexBaseChangeIso 𝔬₁ hf₁ g).hom.f n
      ((1 : S) ⊗ₜ[R,g] hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n c) =
    hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ S n
      ((h₀.signedMorseComplexBaseChangeIso 𝔬₀ hf₀ g).hom.f n ((1 : S) ⊗ₜ[R,g] c))
  rw [IsMorseSmale.signedMorseComplexBaseChangeIso_hom_f_one_tmul,
    IsMorseSmale.signedMorseComplexBaseChangeIso_hom_f_one_tmul]
  exact mapRange_signedContinuationMapAt hX₀ hX₁ 𝔬₀ 𝔬₁ Φ hf₁ g c

end BaseChange

end IsAdaptedPseudoGradient

/-! ### Independence of the endpoints of the slab -/

namespace IsContinuationField

variable {C : ℝ} {V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  (hV : IsContinuationField X₀ X₁ C V) {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (hC : 0 < C)
  (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
    fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {R : Type*} [Ring R]
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
include hV hC

/-- **The continuation morphism does not depend on the endpoints of the slab.** For a smooth
continuation field from `X₀` to `X₁` at rate `C > 0`, between pseudo-gradients adapted to Morse
functions, and any orientation data, for all sufficiently negative `a₀` and sufficiently positive
`b₀` the integral continuation morphism along the transition diffeomorphism from `a` to `b` is the
one from `a₀` to `b₀`, for all `a ≤ a₀` and `b ≥ b₀`. -/
theorem eventually_signedContinuationHom_continuationTransition_eq :
    ∀ᶠ a₀ in atBot, ∀ᶠ b₀ in atTop, ∀ a ≤ a₀, ∀ b, b₀ ≤ b →
      ∀ (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ
            hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R =
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R ∘ₗ
            hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
        (hcomm₀ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ
            hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a₀ b₀) hf₁ R =
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a₀ b₀) hf₁ R ∘ₗ
            hX₀.signedMorseBoundary 𝔬₀ hf₀ R),
        IsAdaptedPseudoGradient.signedContinuationHom h₀ h₁ hcomm =
          IsAdaptedPseudoGradient.signedContinuationHom h₀ h₁ hcomm₀ := by
  filter_upwards [hV.eventually_signedContinuationMap_continuationTransition_eq hX₀ hX₁ hC hVs 𝔬₀
    𝔬₁ hf₀ hf₁ R] with a₀ ha₀
  filter_upwards [ha₀] with b₀ hb₀ a ha b hb hcomm hcomm₀
  exact IsAdaptedPseudoGradient.signedContinuationHom_congr h₀ h₁ hcomm hcomm₀
    (hb₀ a ha b hb)

end IsContinuationField

/-! ### The reduction modulo two -/

namespace IsTransverseContinuation

variable {C : ℝ} {V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (hT : IsTransverseContinuation C V hX₀ hX₁) (hV : IsContinuationField X₀ X₁ C V) (hC : 0 < C)
  (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
    fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
include hT hV hC

/-- **The integral continuation morphism reduces modulo two to the mod-two continuation
morphism.** For a transverse smooth continuation field at rate `C > 0` between Morse–Smale
pseudo-gradients adapted to Morse functions, and any orientation data, extending the scalars of the
integral continuation morphism over `ℤ` along the transition diffeomorphism from `a` to `b` to
`ZMod 2` gives the mod-two continuation morphism `TauCeti.morseContinuationHom`, under the
reductions modulo two `signedMorseComplexBaseChangeIsoMorseComplex` of the Morse complexes, for all
sufficiently negative `a` and sufficiently positive `b`. -/
theorem eventually_signedContinuationHom_zmod_two
    (hcomm₂ : h₁.morseBoundary hf₁ ∘ₗ morseContinuationMap f₀ hf₁ V =
      morseContinuationMap f₀ hf₁ V ∘ₗ h₀.morseBoundary hf₀) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      ∀ hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ ℤ =
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ ℤ ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ,
        ((ModuleCat.extendScalars (algebraMap ℤ (ZMod 2))).mapHomologicalComplex
            (ComplexShape.down ℕ)).map
            (IsAdaptedPseudoGradient.signedContinuationHom h₀ h₁ hcomm) ≫
            (h₁.signedMorseComplexBaseChangeIsoMorseComplex 𝔬₁ hf₁).hom =
          (h₀.signedMorseComplexBaseChangeIsoMorseComplex 𝔬₀ hf₀).hom ≫
            morseContinuationHom h₀ hf₀ h₁ hf₁ hcomm₂ := by
  filter_upwards [hT.eventually_signedContinuationMap_eq_morseContinuationMap hV hC hVs h₀ h₁ hf₀
    hf₁ 𝔬₀ 𝔬₁] with a ha
  filter_upwards [ha] with b hb hcomm
  ext n : 1
  refine ModuleCat.ExtendScalars.hom_ext
    fun (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ ℤ) ↦ ?_
  -- As in `signedContinuationHom_baseChange`, the goal is restated on the underlying chains; the
  -- body of `morseContinuationHom` is not exposed, so its component is rewritten first.
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, morseContinuationHom_f]
  change (h₁.signedMorseComplexBaseChangeIsoMorseComplex 𝔬₁ hf₁).hom.f n
      ((1 : ZMod 2) ⊗ₜ[ℤ, algebraMap ℤ (ZMod 2)]
        hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ ℤ n c) =
    morseContinuationMapAt f₀ hf₁ V n
      ((h₀.signedMorseComplexBaseChangeIsoMorseComplex 𝔬₀ hf₀).hom.f n
        ((1 : ZMod 2) ⊗ₜ[ℤ, algebraMap ℤ (ZMod 2)] c))
  rw [IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex_hom_f_tmul,
    IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexBaseChangeIsoMorseComplex_hom_f_tmul,
    one_smul, one_smul, IsAdaptedPseudoGradient.mapRange_signedContinuationMapAt]
  -- The graded maps agree, since the total maps do.
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  rw [IsAdaptedPseudoGradient.mapDomain_signedContinuationMapAt, hb,
    mapDomain_morseContinuationMapAt]

end IsTransverseContinuation

end TauCeti
