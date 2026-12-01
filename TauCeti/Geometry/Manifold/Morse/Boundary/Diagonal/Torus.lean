/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Prod

/-!
# The integral Morse cup product of the two-torus

On the two-torus `T = S¹ × S¹`, with `S¹ = ℝ ⧸ 2πℤ`, this file computes the integral Morse cup
product of the two classes of degree one pulled back from the factors. It is graded commutative
rather than commutative: with `a` from the first factor and `b` from the second,

`(a ∪ b)[T] = 1`, `(b ∪ a)[T] = -1`, `a ∪ a = 0`, `b ∪ b = 0`,

where `[T]` is the cross product of the fundamental chains of the factors. These are the
relations of the integral exterior algebra on two generators of degree one, the cohomology ring of
the torus.

**The Morse data.** The integral Morse cup product counts Y-shaped flow lines for three Morse
functions, one at the root and one at each leaf. On each factor we use the functions
`f = cos 2θ` and `f' = cos (2θ - π / 2)` (`TauCeti.circleCosTwo 1 0` and
`TauCeti.circleCosTwo 1 (π / 4)`), whose critical points are disjoint, with arbitrary adapted
pseudo-gradients `X` and `X'` and orientation data `𝔬` and `𝔬'`. On `T` the root is the separated
sum `f ⊞ f`, the first leaf `f ⊞ f'` and the second leaf `f' ⊞ f`, with the product
pseudo-gradients and orientation data. The two leaves differ on each factor, which makes all the
Y-slices with a leaf of positive index on that factor empty, as the unit laws of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit` require. On a circle every critical point
has index `0` or `1`, its unstable manifold is the point itself at index `0` and its stable manifold
is the point itself at index `1`; so a point of such a Y-slice would be a common critical point of
two of the functions, or a critical point of `f` of both indices.

**The classes.** A cochain of degree one on a circle function that takes the value `1` on its
fundamental chain represents the generator of `H¹(S¹)`; for instance the dual of a maximum weighted
by its fundamental sign (`TauCeti.IsAdaptedPseudoGradient.fundamentalSign_mul_self`). The class `a`
is represented on each leaf by `α × ε`, for such a cochain `α` of the first factor of the leaf and
the augmentation `ε` of the second, and `b` by `ε × β`. By the product formulas of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Prod`, which evaluate such cup products on
`[T]` through the unit laws on each factor, the two cup products take the values `1` and
`(-1) ^ (1 * 1) = -1` on `[T]`, and the squares vanish because the cup product of two classes of
degree one of a circle vanishes for degree reasons.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`: `(a ∪ b)[T] = 1`.
* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_fst`: `(b ∪ a)[T] = -1`.
* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_fst`: `a ∪ a = 0`.
* `signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_snd`: `b ∪ b = 0`.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (the cup product from Y-flow lines of three Morse functions).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the Morse complex of a product).
-/

public section

open Module Set
open scoped Manifold ContDiff Real TensorProduct

namespace TauCeti

local instance morseDiagonalTorusTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-! ### Critical points on the circle -/

/-- Every critical point of a function on the circle has Morse index at most `1`. -/
private theorem manifoldMorseIndex_le_one (f : AddCircle (2 * π) → ℝ) (x : AddCircle (2 * π)) :
    manifoldMorseIndex 𝓘(ℝ) f x ≤ 1 :=
  (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, ℝ)) (f := f) (x := x)).trans_eq (finrank_self ℝ)

/-- The critical points of `cos 2θ` are zeros of `cos (2θ - π / 2) = sin 2θ`, so none of them is a
critical point of `cos (2θ - π / 2)`, which takes the values `±1` there. -/
private theorem notMem_criticalPoints_circleCosTwo_pi_div_four {x : AddCircle (2 * π)}
    (hx : x ∈ criticalPoints 𝓘(ℝ) (circleCosTwo 1 0)) :
    x ∉ criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) := by
  have key (t : ℝ) (n : ℕ) (ht : 2 * t = n * π) :
      circleCosTwo 1 (π / 4) (t : AddCircle (2 * π)) = 0 := by
    rw [circleCosTwo_coe, one_mul, show 2 * (t - π / 4) = n * π - π / 2 by linarith,
      Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi]
  have h0 : circleCosTwo 1 (π / 4) x = 0 := by
    obtain ⟨j, rfl | rfl⟩ := (mem_criticalPoints_circleCosTwo_iff_exists one_ne_zero 0).1 hx
    · rw [circleCosTwoMax_def]
      exact key _ (2 * j) (by push_cast; ring)
    · rw [circleCosTwoMin_def]
      exact key _ (2 * j + 1) (by push_cast; ring)
  intro hx'
  obtain ⟨j, rfl | rfl⟩ := (mem_criticalPoints_circleCosTwo_iff_exists one_ne_zero (π / 4)).1 hx'
  · rw [circleCosTwo_circleCosTwoMax] at h0
    exact one_ne_zero h0
  · rw [circleCosTwo_circleCosTwoMin] at h0
    norm_num at h0

namespace IsAdaptedPseudoGradient

variable {f : AddCircle (2 * π) → ℝ} {Z : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-- On the circle, the stable manifold of a critical point of positive index is the point. -/
private theorem eq_of_mem_stableSet_of_manifoldMorseIndex_ne_zero
    (hZ : IsAdaptedPseudoGradient f Z) {c : criticalPoints 𝓘(ℝ) f}
    (hc : manifoldMorseIndex 𝓘(ℝ) f c ≠ 0) {y : AddCircle (2 * π)}
    (hy : y ∈ hZ.flow.stableSet c) : y = c := by
  have h1 : manifoldMorseIndex 𝓘(ℝ) f c = finrank ℝ ℝ := by
    have := manifoldMorseIndex_le_one f c
    rw [finrank_self]
    omega
  simpa [hZ.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 c.property) h1] using hy

/-- The unstable manifold of a critical point of index `0` is the point. -/
private theorem eq_of_mem_unstableSet_of_manifoldMorseIndex_eq_zero
    (hZ : IsAdaptedPseudoGradient f Z) (hf : IsMorse 𝓘(ℝ) f) {p : criticalPoints 𝓘(ℝ) f}
    (hp : manifoldMorseIndex 𝓘(ℝ) f p = 0) {y : AddCircle (2 * π)}
    (hy : y ∈ hZ.flow.unstableSet p) : y = p := by
  simpa [hZ.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property) hp] using hy

/-! ### Transversality of the Morse data -/

variable {X X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient (circleCosTwo 1 0) X)
  (hX' : IsAdaptedPseudoGradient (circleCosTwo 1 (π / 4)) X')

/-- The pseudo-gradients of `cos 2θ` and `cos (2θ - π / 2)` form a Morse–Smale pair: on the
circle the only possible failure is a minimum of the first function at a maximum of the second, and
their critical points are disjoint. -/
private theorem isMorseSmalePair_circleCosTwo : IsMorseSmalePair hX hX' :=
  IsMorseSmalePair.of_manifoldMorseIndex_eq_zero_or_eq_finrank
    (isMorse_circleCosTwo one_ne_zero 0)
    (fun x _ ↦ by have := manifoldMorseIndex_le_one (circleCosTwo 1 0) x; rw [finrank_self]; omega)
    (fun x _ ↦ by
      have := manifoldMorseIndex_le_one (circleCosTwo 1 (π / 4)) x; rw [finrank_self]; omega)
    fun _ hx _ hx' _ ↦ notMem_criticalPoints_circleCosTwo_pi_div_four
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx')

/-- The Y-slices with root and one leaf along `X` are empty at the critical points of positive
index of a leaf along `X'`. -/
private theorem false_of_mem_stableSet_circleCosTwo_pi_div_four {p q : AddCircle (2 * π)}
    (hp : p ∈ criticalPoints 𝓘(ℝ) (circleCosTwo 1 0))
    (hq : q ∈ criticalPoints 𝓘(ℝ) (circleCosTwo 1 0))
    (hpq : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p =
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) q)
    {c : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4))}
    (hc : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) c ≠ 0) {y : AddCircle (2 * π)}
    (hyp : y ∈ hX.flow.unstableSet p) (hyq : y ∈ hX.flow.stableSet q)
    (hyc : y ∈ hX'.flow.stableSet c) : False := by
  obtain rfl := hX'.eq_of_mem_stableSet_of_manifoldMorseIndex_ne_zero hc hyc
  -- The point `c` is `p` if `p` has index `0`, and `q` otherwise.
  by_cases hp0 : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p = 0
  · have := hX.eq_of_mem_unstableSet_of_manifoldMorseIndex_eq_zero
      (isMorse_circleCosTwo one_ne_zero 0) (p := ⟨p, hp⟩) hp0 hyp
    exact notMem_criticalPoints_circleCosTwo_pi_div_four (this ▸ hp) c.property
  · have := hX.eq_of_mem_stableSet_of_manifoldMorseIndex_ne_zero (c := ⟨q, hq⟩) (hpq ▸ hp0) hyq
    exact notMem_criticalPoints_circleCosTwo_pi_div_four (this ▸ hq) c.property

/-- The Y-slices with root along `X` and a leaf along `X'` are empty at the critical points of
positive index of a leaf along `X`. -/
private theorem false_of_mem_stableSet_circleCosTwo_zero {p r : AddCircle (2 * π)}
    (hp : p ∈ criticalPoints 𝓘(ℝ) (circleCosTwo 1 0))
    (hr : r ∈ criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)))
    (hpr : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p =
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) r)
    {c : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0)}
    (hc : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) c ≠ 0) {y : AddCircle (2 * π)}
    (hyp : y ∈ hX.flow.unstableSet p) (hyr : y ∈ hX'.flow.stableSet r)
    (hyc : y ∈ hX.flow.stableSet c) : False := by
  obtain rfl := hX.eq_of_mem_stableSet_of_manifoldMorseIndex_ne_zero hc hyc
  -- If `p` has index `0` it is the point `c` of positive index; otherwise `c` is `r`.
  by_cases hp0 : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p = 0
  · have := hX.eq_of_mem_unstableSet_of_manifoldMorseIndex_eq_zero
      (isMorse_circleCosTwo one_ne_zero 0) (p := ⟨p, hp⟩) hp0 hyp
    exact hc (this ▸ hp0)
  · have := hX'.eq_of_mem_stableSet_of_manifoldMorseIndex_ne_zero (c := ⟨r, hr⟩) (hpr ▸ hp0) hyr
    exact notMem_criticalPoints_circleCosTwo_pi_div_four c.property (this ▸ hr)

/-! ### The cup products -/

variable {𝔬 : MorseOrientation (circleCosTwo 1 0) X}
  {𝔬' : MorseOrientation (circleCosTwo 1 (π / 4)) X'}
  (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) {R : Type*} [CommRing R]

/-- **`(a ∪ b)[T] = 1` on the two-torus.** Let `α` and `β` be cochains of `cos 2θ` taking the value
`1` on its fundamental chain, for an orientation `oS` of the circle. Then the cup product of
`a = α × ε` and `b = ε × β`, for the root `f ⊞ f` and the leaves `f ⊞ f'` and `f' ⊞ f`, takes the
value `1` on the cross product `[T]` of the fundamental chains of the factors. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd
    (α β : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) →₀ R) →ₗ[R] R)
    (hα : α (hX.signedMorseFundamentalChain 𝔬
      oS (isMorse_circleCosTwo one_ne_zero 0) R) = 1)
    (hβ : β (hX.signedMorseFundamentalChain 𝔬
      oS (isMorse_circleCosTwo one_ne_zero 0) R) = 1) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable α
          (𝔬'.signedMorseAugmentation R))
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable
          (𝔬'.signedMorseAugmentation R) β)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hX.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬
              oS (isMorse_circleCosTwo one_ne_zero 0) R ⊗ₜ
            hX.signedMorseFundamentalChain 𝔬
              oS (isMorse_circleCosTwo one_ne_zero 0) R)) = 1 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  rw [signedMorseCupProduct_morseCrossProduct_augmentation_fst_snd_signedMorseFundamentalChain
      (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
      hf hf hf' hf hf' hf _ _ ((isMorseSmalePair_self_iff hX).2 hXs) hXs hXs
      (fun p q hpq c hc ↦ eq_empty_iff_forall_notMem.2 fun _ hy ↦
        false_of_mem_stableSet_circleCosTwo_pi_div_four hX hX' p.property q.property hpq hc
          ((mem_morseYSlice _ _ _).1 hy).1 ((mem_morseYSlice _ _ _).1 hy).2.1
          ((mem_morseYSlice _ _ _).1 hy).2.2)
      ((isMorseSmalePair_self_iff hX).2 hXs) hXs hXs
      (fun p r hpr c hc ↦ eq_empty_iff_forall_notMem.2 fun _ hy ↦
        false_of_mem_stableSet_circleCosTwo_pi_div_four hX hX' p.property r.property hpr hc
          ((mem_morseYSlice _ _ _).1 hy).1 ((mem_morseYSlice _ _ _).1 hy).2.2
          ((mem_morseYSlice _ _ _).1 hy).2.1)
      α β, hα, hβ, mul_one]

/-- **`(b ∪ a)[T] = -1` on the two-torus.** Let `α'` and `β'` be cochains of degree one of
`cos (2θ - π / 2)` taking the value `1` on its fundamental chain, for an orientation `oS` of the
circle. Then the cup product of `b = ε × β'` and `a = α' × ε`, for the Morse data of
`signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`, takes the value `-1` on the cross
product `[T]` of the fundamental chains of the factors: exchanging the two classes of degree one
costs the sign `(-1) ^ (1 * 1)`. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_fst
    (α' β' : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) →₀ R) →ₗ[R] R)
    (hα' : ∀ r : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) r ≠ 1 → α' (Finsupp.single r 1) = 0)
    (hβ' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) q ≠ 1 → β' (Finsupp.single q 1) = 0)
    (hα'1 : α' (hX'.signedMorseFundamentalChain 𝔬' oS
      (isMorse_circleCosTwo one_ne_zero (π / 4)) R) = 1)
    (hβ'1 : β' (hX'.signedMorseFundamentalChain 𝔬' oS
      (isMorse_circleCosTwo one_ne_zero (π / 4)) R) = 1) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable
          (𝔬.signedMorseAugmentation R) β')
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable α'
          (𝔬.signedMorseAugmentation R))
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hX.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS
              (isMorse_circleCosTwo one_ne_zero 0) R ⊗ₜ
            hX.signedMorseFundamentalChain 𝔬 oS
              (isMorse_circleCosTwo one_ne_zero 0) R)) = -1 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hX's := hX'.isMorseSmale_of_finrank_eq_one hf' (finrank_self ℝ)
  rw [signedMorseCupProduct_morseCrossProduct_augmentation_snd_fst_signedMorseFundamentalChain
      (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
      hf hf hf' hf hf' hf _ _ (isMorseSmalePair_circleCosTwo hX hX') hXs hX's
      (fun p r hpr c hc ↦ eq_empty_iff_forall_notMem.2 fun _ hy ↦
        false_of_mem_stableSet_circleCosTwo_zero hX hX' p.property r.property hpr hc
          ((mem_morseYSlice _ _ _).1 hy).1 ((mem_morseYSlice _ _ _).1 hy).2.2
          ((mem_morseYSlice _ _ _).1 hy).2.1)
      (isMorseSmalePair_circleCosTwo hX hX') hXs hX's
      (fun p q hpq c hc ↦ eq_empty_iff_forall_notMem.2 fun _ hy ↦
        false_of_mem_stableSet_circleCosTwo_zero hX hX' p.property q.property hpq hc
          ((mem_morseYSlice _ _ _).1 hy).1 ((mem_morseYSlice _ _ _).1 hy).2.1
          ((mem_morseYSlice _ _ _).1 hy).2.2)
      β' α' hβ' hα', hα'1, hβ'1]
  norm_num

/-- **`a ∪ a = 0` on the two-torus.** For cochains `α` of `cos 2θ` and `α'` of `cos (2θ - π / 2)`
of degree one, the cup product of `α × ε` and `α' × ε`, for the Morse data of
`signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`, vanishes: its first factor is a cup
product of degree two on the circle. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_fst
    (α : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) →₀ R) →ₗ[R] R)
    (α' : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) →₀ R) →ₗ[R] R)
    (hα : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) q ≠ 1 → α (Finsupp.single q 1) = 0)
    (hα' : ∀ r : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) r ≠ 1 → α' (Finsupp.single r 1) = 0) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable α
          (𝔬'.signedMorseAugmentation R))
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable α'
          (𝔬.signedMorseAugmentation R)) = 0 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  exact signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_left_lt_add
    (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
    hf hf hf' hf hf' hf (l := 0) _ _ _ _ hα
    (fun q hq ↦ by simp [𝔬'.augmentationSign_of_morseIndex_ne_zero hq]) hα' (by simp)

/-- **`b ∪ b = 0` on the two-torus.** For cochains `β'` of `cos (2θ - π / 2)` and `β` of `cos 2θ`
of degree one, the cup product of `ε × β'` and `ε × β`, for the Morse data of
`signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd`, vanishes: its second factor is a
cup product of degree two on the circle. -/
theorem signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_snd
    (β' : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) →₀ R) →ₗ[R] R)
    (β : (criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) →₀ R) →ₗ[R] R)
    (hβ' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) q ≠ 1 → β' (Finsupp.single q 1) = 0)
    (hβ : ∀ r : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) r ≠ 1 → β (Finsupp.single r 1) = 0) :
    (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        ((isMorse_circleCosTwo one_ne_zero 0).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero (π / 4)))
        ((isMorse_circleCosTwo one_ne_zero (π / 4)).comp_fst_add_comp_snd_chartedSpaceProd
          (isMorse_circleCosTwo one_ne_zero 0)) R
        (morseCrossProduct _ _ R hX.mdifferentiable hX'.mdifferentiable
          (𝔬.signedMorseAugmentation R) β')
        (morseCrossProduct _ _ R hX'.mdifferentiable hX.mdifferentiable
          (𝔬'.signedMorseAugmentation R) β) = 0 := by
  have hf := isMorse_circleCosTwo one_ne_zero 0
  have hf' := isMorse_circleCosTwo one_ne_zero (π / 4)
  exact signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_right_lt_add
    (hX₀ := hX) (hX₁ := hX) (hX₂ := hX') (hY₀ := hX) (hY₁ := hX') (hY₂ := hX)
    hf hf hf' hf hf' hf (k := 0) _ _ _ _ hβ'
    (fun r hr ↦ by simp [𝔬'.augmentationSign_of_morseIndex_ne_zero hr]) hβ (by simp)

end IsAdaptedPseudoGradient

end TauCeti
