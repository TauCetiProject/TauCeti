/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Hom
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap
public import TauCeti.LinearAlgebra.Finsupp.Transvection
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.Bott.Flow
import TauCeti.LinearAlgebra.Finsupp.TriangularIntMatrix

/-!
# Two pseudo-gradients of one Morse function, and handle slides

Let `f` be a Morse function on a compact boundaryless manifold `M`, and `X₀`, `X₁` two Morse–Smale
pseudo-gradients adapted to `f` forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), with orientation data `𝔬₀` and `𝔬₁`. The
signed pair map `TauCeti.IsAdaptedPseudoGradient.signedPairMap` counts the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with signs, and commutes with the integral Morse boundaries
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedPairMap`); it is
the integral continuation map along the identity of `M`
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap_refl`). This file shows that, because both
fields decrease the same function, it is an isomorphism, and computes how the integral Morse
boundary changes when it is an elementary matrix, the algebraic form of the handle-slide chain
change.

* **Triangularity.** The function `f` decreases along the flows of both fields, strictly away from
  the critical points. So a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with `p ≠ q` forces `f q < f p`
  (`TauCeti.IsAdaptedPseudoGradient.value_lt_of_mem_unstableSet_inter_stableSet`), and
  `W^u_{X₀}(p) ∩ W^s_{X₁}(p) = {p}`
  (`TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_stableSet_eq_singleton`). Hence the
  coefficient of `q` in the image of `p` vanishes when `p ≠ q` and `f p ≤ f q`
  (`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff_eq_zero_of_ne_of_value_le`), and for a
  Morse–Smale pair the coefficient of `p` in its own image is the sign `±1` of the single point `p`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedPairCoeff_self_eq_one_or_eq_neg_one`).
* **Invertibility.** Ordered by decreasing critical value, the matrix of the pair map is triangular
  with diagonal entries `±1`, so the map is bijective over every ring
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.bijective_signedPairMap`). The continuation
  morphism along the identity is therefore an isomorphism between the integral Morse chain
  complexes of `(f, X₀)` and of `(f, X₁)`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseComplexIso`), not merely a homotopy
  equivalence, and so induces isomorphisms on Morse homology through
  `HomologicalComplex.homologyMapIso`.
* **Handle slides.** In a generic one-parameter family of pseudo-gradients of `f`, the Morse–Smale
  condition fails at isolated handle-slide events, where a trajectory appears between two critical
  points `p` and `q` of equal index. The integral Morse complexes on either side are then
  classically related by an elementary change of basis. This file proves the algebraic half of
  that chain change: if the pair map is the identity except for one coefficient `ε` from `p` to
  `q ≠ p`, it is the transvection `p ↦ p + ε q`
  (`TauCeti.IsAdaptedPseudoGradient.signedPairMap_eq_transvection`), which conjugates one integral
  Morse boundary into the other
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_transvection`). In
  coefficients this is the handle-slide formula
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundaryCoeff_handleSlide`): the
  boundary of `p` loses `ε` times the boundary of `q`, the coefficient of `q` in the boundary of
  every other critical point `r` gains `ε` times the coefficient of `p`, and all other
  coefficients are unchanged. The diagonal coefficients can always be made `1` by reversing
  orientations (`IsMorseSmalePair.signedPairCoeff_reverse_self_eq_one`). That the pair map across
  a handle-slide event has this elementary form is a statement about the family, not proved here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `value_lt_of_mem_unstableSet_inter_stableSet`, `unstableSet_inter_stableSet_eq_singleton`: the
  intersections of the unstable manifolds of `X₀` with the stable manifolds of `X₁` descend in `f`.
* `signedPairCoeff_eq_zero_of_ne_of_value_le`, `value_lt_of_signedPairCoeff_ne_zero`: the matrix of
  the pair map is triangular for the critical values.
* `IsMorseSmalePair.signedPairCoeff_self_eq_one_or_eq_neg_one`,
  `IsMorseSmalePair.isUnit_signedPairCoeff_self`: its diagonal entries are `±1`, and
  `IsMorseSmalePair.signedPairCoeff_reverse_self_eq_one` makes them `1` by reversing orientations.
* `IsMorseSmalePair.bijective_signedPairMap`,
  `IsMorseSmalePair.bijective_signedContinuationMapAt_refl`: the pair map and its graded pieces are
  bijective.
* `IsMorseSmalePair.signedMorseComplexIso`: the isomorphism of integral Morse chain complexes given
  by the continuation morphism along the identity.
* `signedPairMap_eq_transvection`, `IsMorseSmalePair.signedMorseBoundary_comp_transvection`: an
  elementary pair map is a transvection intertwining the integral Morse boundaries.
* `IsMorseSmalePair.signedMorseBoundaryCoeff_handleSlide`: the handle-slide formula for the
  boundary coefficients.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps over `ℤ`).
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), 5–173 (handle slides in generic
  one-parameter families).
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965 (handle
  slides as elementary changes of basis of the cellular chains).
-/

public section

open CategoryTheory Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### Intersections descend in the function -/

section Intersection

variable (hX₀ : IsAdaptedPseudoGradient f X₀) (hX₁ : IsAdaptedPseudoGradient f X₁)

/-- **An intersection of an unstable and a stable manifold descends.** For two pseudo-gradients
`X₀` and `X₁` adapted to the same function `f`, if `W^u_{X₀}(p)` and `W^s_{X₁}(q)` meet with
`p ≠ q`, then `f q < f p`: `f` decreases along both flows, strictly at the common point, which is
not critical. -/
theorem value_lt_of_mem_unstableSet_inter_stableSet {p q y : M}
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) (hpq : p ≠ q) : f q < f p := by
  have hyp : y ≠ p := by
    rintro rfl
    exact hpq (hX₁.eq_of_mem_stableSet_of_mfderiv_eq_zero
      (hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1) hy.2)
  have hlt := hX₀.isBottAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_of_ne
    (hX₀.isBottAdaptedPseudoGradient_flow ▸ hy.1) hyp
  exact (Flow.le_of_mem_stableSet_of_antitone hy.2
    hX₁.mdifferentiable.continuous.continuousAt (hX₁.antitone_flow y)).trans_lt hlt

/-- **The unstable manifold of a critical point for one field meets its stable manifold for the
other only at the point itself**, for two pseudo-gradients adapted to the same function. -/
theorem unstableSet_inter_stableSet_eq_singleton {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) :
    hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet p = {p} := by
  refine eq_singleton_iff_unique_mem.2 ⟨⟨(hX₀.mem_unstableSet_inter_stableSet_self hp).1,
    (hX₁.mem_unstableSet_inter_stableSet_self hp).2⟩, fun y hy ↦ ?_⟩
  by_contra hyp
  have h₀ := hX₀.isBottAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_of_ne
    (hX₀.isBottAdaptedPseudoGradient_flow ▸ hy.1) hyp
  have h₁ := hX₁.isBottAdaptedPseudoGradient.lt_apply_of_mem_stableSet_of_ne
    (hX₁.isBottAdaptedPseudoGradient_flow ▸ hy.2) hyp
  exact h₀.not_gt h₁

end Intersection

/-! ### The matrix of the pair map is triangular -/

section Coeff

variable {hX₀ : IsAdaptedPseudoGradient f X₀} {hX₁ : IsAdaptedPseudoGradient f X₁}
  {𝔬₀ : MorseOrientation f X₀} {𝔬₁ : MorseOrientation f X₁}

/-- **The pair map of two pseudo-gradients of one function is triangular**: the coefficient of `q`
in the image of `p ≠ q` vanishes unless the critical value drops from `p` to `q`. -/
theorem signedPairCoeff_eq_zero_of_ne_of_value_le {p q : criticalPoints 𝓘(ℝ, E) f} (hpq : p ≠ q)
    (hle : f p ≤ f q) : hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q = 0 := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q
  · rw [signedPairCoeff_of_morseIndex_eq hind, signedPairCount_def,
      eq_empty_of_forall_notMem fun y hy ↦
        (value_lt_of_mem_unstableSet_inter_stableSet hX₀ hX₁ hy
          (Subtype.coe_injective.ne hpq)).not_ge hle,
      finsum_mem_empty]
  · exact signedPairCoeff_eq_zero_of_morseIndex_ne hind

/-- A nonzero coefficient of the pair map between distinct critical points of one function joins
them with strictly decreasing critical value. -/
theorem value_lt_of_signedPairCoeff_ne_zero {p q : criticalPoints 𝓘(ℝ, E) f} (hpq : p ≠ q)
    (h : hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q ≠ 0) : f q < f p :=
  lt_of_not_ge fun hle ↦ h (signedPairCoeff_eq_zero_of_ne_of_value_le hpq hle)

/-- **The diagonal of the pair map.** For a Morse–Smale pair of pseudo-gradients adapted to the
same Morse function, the coefficient of a critical point `p` in its own image is `1` or `-1`: it is
the sign of `p`, the only point of `W^u_{X₀}(p) ∩ W^s_{X₁}(p)`, where the two manifolds are
transverse. -/
theorem IsMorseSmalePair.signedPairCoeff_self_eq_one_or_eq_neg_one
    (h : IsMorseSmalePair hX₀ hX₁) (hf : IsMorse 𝓘(ℝ, E) f) (p : criticalPoints 𝓘(ℝ, E) f) :
    hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p p = 1 ∨ hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p p = -1 := by
  have hp := mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property
  rw [signedPairCoeff_of_morseIndex_eq rfl, signedPairCount_def,
    unstableSet_inter_stableSet_eq_singleton hX₀ hX₁ hp, finsum_mem_singleton]
  exact pairSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart p) h hf
    ⟨(hX₀.mem_unstableSet_inter_stableSet_self hp).1,
      (hX₁.mem_unstableSet_inter_stableSet_self hp).2⟩

/-- For a Morse–Smale pair of pseudo-gradients adapted to the same Morse function, the diagonal
coefficients of the pair map are units of `ℤ`. -/
theorem IsMorseSmalePair.isUnit_signedPairCoeff_self (h : IsMorseSmalePair hX₀ hX₁)
    (hf : IsMorse 𝓘(ℝ, E) f) (p : criticalPoints 𝓘(ℝ, E) f) :
    IsUnit (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p p) :=
  (h.signedPairCoeff_self_eq_one_or_eq_neg_one hf p).elim (· ▸ isUnit_one) (· ▸ isUnit_one.neg)

open scoped Classical in
/-- **Normalizing the diagonal.** Reversing the orientations of `𝔬₁` at the critical points where
the diagonal coefficient of the pair map is `-1` makes every diagonal coefficient `1`. -/
theorem IsMorseSmalePair.signedPairCoeff_reverse_self_eq_one (h : IsMorseSmalePair hX₀ hX₁)
    (hf : IsMorse 𝓘(ℝ, E) f) (p : criticalPoints 𝓘(ℝ, E) f) :
    hX₀.signedPairCoeff hX₁ 𝔬₀ (𝔬₁.reverse {a | hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a a = -1}) p p =
      1 := by
  have h' := signedPairCoeff_reverse (hX₀ := hX₀) (hX₁ := hX₁) (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) ∅
    {a | hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a a = -1} p p
  rw [MorseOrientation.reverse_empty] at h'
  rw [h']
  rcases h.signedPairCoeff_self_eq_one_or_eq_neg_one (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) hf p with h1 | h1 <;>
    simp [h1]

end Coeff

/-! ### The pair map is an isomorphism -/

section Iso

variable {hX₀ : IsAdaptedPseudoGradient f X₀} {hX₁ : IsAdaptedPseudoGradient f X₁}
  {𝔬₀ : MorseOrientation f X₀} {𝔬₁ : MorseOrientation f X₁} {hf : IsMorse 𝓘(ℝ, E) f}
  {R : Type*} [Ring R]

/-- **The pair map of two pseudo-gradients of one Morse function is bijective**, for a Morse–Smale
pair and with coefficients in any ring: its matrix is triangular for the critical values, with
diagonal entries `±1`. -/
theorem IsMorseSmalePair.bijective_signedPairMap (h : IsMorseSmalePair hX₀ hX₁) :
    Bijective (hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf R) := by
  have := hf.finite_criticalPoints.to_subtype
  have heq : hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf R =
      Finsupp.intMatrixMap R (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁) :=
    Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by simp
  rw [heq]
  exact Finsupp.bijective_intMatrixMap_of_forall_ne_of_le (fun p : criticalPoints 𝓘(ℝ, E) f ↦ f p)
    (fun _ _ ↦ signedPairCoeff_eq_zero_of_ne_of_value_le) (h.isUnit_signedPairCoeff_self hf)

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)

include h h₀ h₁ in
/-- The integral continuation map along the identity, which is the signed pair map, commutes with
the integral Morse boundaries of a Morse–Smale pair of Morse–Smale pseudo-gradients. -/
theorem IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_refl :
    hX₁.signedMorseBoundary 𝔬₁ hf R ∘ₗ
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf R ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf R := by
  rw [signedContinuationMap_refl]
  exact h.signedMorseBoundary_comp_signedPairMap h₀ h₁ hf hf 𝔬₀ 𝔬₁

include h in
/-- **The graded pair maps of two pseudo-gradients of one Morse function are bijective**: for a
Morse–Smale pair, the graded integral continuation map along the identity, between the chains of
index `n`, is bijective with coefficients in any ring. -/
theorem IsMorseSmalePair.bijective_signedContinuationMapAt_refl (n : ℕ) :
    Bijective (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf R n) := by
  have := hf.finite_criticalPoints.to_subtype
  have heq : hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf R n =
      Finsupp.intMatrixMap R fun p q ↦ hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p.val q.val :=
    Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by simp
  rw [heq]
  exact Finsupp.bijective_intMatrixMap_of_forall_ne_of_le
    (fun p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} ↦ f p.val)
    (fun _ _ hpq ↦ signedPairCoeff_eq_zero_of_ne_of_value_le (Subtype.coe_injective.ne hpq))
    fun p ↦ h.isUnit_signedPairCoeff_self hf p.val

include h in
private theorem IsMorseSmalePair.isIso_signedContinuationHom_refl :
    IsIso (signedContinuationHom h₀ h₁
      (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf := hf)
        (R := R) h₀ h₁)) := by
  have (n : ℕ) : IsIso ((signedContinuationHom h₀ h₁
      (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf := hf)
        (R := R) h₀ h₁)).f n) := by
    rw [signedContinuationHom_f]
    exact (ConcreteCategory.isIso_iff_bijective _).2 (h.bijective_signedContinuationMapAt_refl n)
  exact HomologicalComplex.Hom.isIso_of_components _

end Iso

section ComplexIso

variable {hX₀ : IsAdaptedPseudoGradient f X₀} {hX₁ : IsAdaptedPseudoGradient f X₁}
  {hf : IsMorse 𝓘(ℝ, E) f}

/-- **Pseudo-gradients of one Morse function forming a Morse–Smale pair have isomorphic integral
Morse complexes.** For a Morse–Smale pair `(X₀, X₁)` of Morse–Smale pseudo-gradients adapted to the
same Morse function `f`, and orientation data `𝔬₀` and `𝔬₁`, the integral continuation morphism
along the identity of `M`, whose components count the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with
signs, is an isomorphism from the integral Morse chain complex of `(f, X₀)` to that of `(f, X₁)`,
with coefficients in any ring `R`. -/
noncomputable def IsMorseSmalePair.signedMorseComplexIso (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (𝔬₀ : MorseOrientation f X₀)
    (𝔬₁ : MorseOrientation f X₁) (R : Type*) [Ring R] :
    h₀.signedMorseComplex 𝔬₀ hf R ≅ h₁.signedMorseComplex 𝔬₁ hf R :=
  haveI := h.isIso_signedContinuationHom_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf := hf) (R := R) h₀ h₁
  asIso (signedContinuationHom h₀ h₁
    (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf := hf) h₀ h₁))

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (𝔬₀ : MorseOrientation f X₀) (𝔬₁ : MorseOrientation f X₁) (R : Type*) [Ring R]

/-- The isomorphism is the integral continuation morphism along the identity. -/
@[simp]
theorem IsMorseSmalePair.signedMorseComplexIso_hom :
    (h.signedMorseComplexIso (hf := hf) h₀ h₁ 𝔬₀ 𝔬₁ R).hom =
      signedContinuationHom h₀ h₁
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf := hf)
          h₀ h₁) :=
  (rfl)

end ComplexIso

/-! ### Handle slides -/

section HandleSlide

variable {hX₀ : IsAdaptedPseudoGradient f X₀} {hX₁ : IsAdaptedPseudoGradient f X₁}
  {𝔬₀ : MorseOrientation f X₀} {𝔬₁ : MorseOrientation f X₁} {hf : IsMorse 𝓘(ℝ, E) f}
  {R : Type*} [Ring R] {p q : criticalPoints 𝓘(ℝ, E) f}

/-- **An elementary pair map is a transvection.** If the coefficients of the pair map are `1` on
the diagonal and vanish off it, except possibly for the coefficient from `p` to `q ≠ p`, then the
pair map is the transvection `p ↦ p + ε q`, `ε` being that coefficient, with coefficients in any
ring. -/
theorem signedPairMap_eq_transvection (hpq : p ≠ q)
    (hdiag : ∀ a, hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a a = 1)
    (hoff : ∀ a b, a ≠ b → (a, b) ≠ (p, q) → hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a b = 0) :
    hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf R =
      (Finsupp.transvection hpq (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q : R)).toLinearMap := by
  classical
  refine Finsupp.lhom_ext fun a r ↦ Finsupp.ext fun b ↦ ?_
  simp only [signedPairMap_single_apply, LinearEquiv.coe_toLinearMap, Finsupp.transvection_apply,
    add_apply, Finsupp.single_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬(a = p ∧ q = a) := fun h ↦ hpq (h.1 ▸ h.2).symm
    rw [hdiag]
    split_ifs <;> simp_all
  · simp only [Ne.symm hab, ↓reduceIte, zero_add]
    by_cases hpq' : a = p ∧ b = q
    · obtain ⟨rfl, rfl⟩ := hpq'
      simp
    · rw [hoff a b hab fun h ↦ hpq' (Prod.ext_iff.1 h)]
      split_ifs <;> simp_all [eq_comm]

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
include h h₀ h₁

/-- **The handle-slide chain change.** For a Morse–Smale pair of Morse–Smale pseudo-gradients
adapted to the same Morse function, whose pair map is the identity except for the coefficient `ε`
from `p` to `q ≠ p`, the transvection `T : p ↦ p + ε q` intertwines the integral Morse boundaries,
`∂₁ ∘ T = T ∘ ∂₀`, with coefficients in any ring; so `∂₁ = T ∘ ∂₀ ∘ T⁻¹`. -/
theorem IsMorseSmalePair.signedMorseBoundary_comp_transvection (hpq : p ≠ q)
    (hdiag : ∀ a, hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a a = 1)
    (hoff : ∀ a b, a ≠ b → (a, b) ≠ (p, q) → hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a b = 0) :
    hX₁.signedMorseBoundary 𝔬₁ hf R ∘ₗ
        (Finsupp.transvection hpq (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q : R)).toLinearMap =
      (Finsupp.transvection hpq (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q : R)).toLinearMap ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf R := by
  rw [← signedPairMap_eq_transvection hpq hdiag hoff]
  exact h.signedMorseBoundary_comp_signedPairMap h₀ h₁ hf hf 𝔬₀ 𝔬₁

open scoped Classical in
/-- **The handle-slide formula.** For a Morse–Smale pair of Morse–Smale pseudo-gradients adapted to
the same Morse function, whose pair map is the identity except for the coefficient `ε` from `p` to
`q ≠ p`, the integral boundary coefficients `∂₁` of `X₁` are obtained from those `∂₀` of `X₀` as
follows: the coefficient of `s` in the boundary of `r` is

* `∂₀(p, s) - ε ∂₀(q, s)` when `r = p`: the boundary of `p` loses `ε` times that of `q`;
* `∂₀(r, q) + ε ∂₀(r, p)` when `r ≠ p` and `s = q`: the coefficient of `q` gains `ε` times that
  of `p`;
* `∂₀(r, s)` otherwise. -/
theorem IsMorseSmalePair.signedMorseBoundaryCoeff_handleSlide (hf : IsMorse 𝓘(ℝ, E) f)
    (hpq : p ≠ q) (hdiag : ∀ a, hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a a = 1)
    (hoff : ∀ a b, a ≠ b → (a, b) ≠ (p, q) → hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ a b = 0)
    (r s : criticalPoints 𝓘(ℝ, E) f) :
    hX₁.signedMorseBoundaryCoeff 𝔬₁ r s =
      if r = p then
        hX₀.signedMorseBoundaryCoeff 𝔬₀ p s -
          hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q * hX₀.signedMorseBoundaryCoeff 𝔬₀ q s
      else if s = q then
        hX₀.signedMorseBoundaryCoeff 𝔬₀ r q +
          hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q * hX₀.signedMorseBoundaryCoeff 𝔬₀ r p
      else hX₀.signedMorseBoundaryCoeff 𝔬₀ r s := by
  set ε := hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q
  -- The intertwining relation `∂₁ ∘ T = T ∘ ∂₀` over `ℤ`, evaluated on the generator `r` at `s`.
  have key (r s : criticalPoints 𝓘(ℝ, E) f) :
      hX₁.signedMorseBoundaryCoeff 𝔬₁ r s +
          Finsupp.single r (1 : ℤ) p * ε * hX₁.signedMorseBoundaryCoeff 𝔬₁ q s =
        hX₀.signedMorseBoundaryCoeff 𝔬₀ r s +
          Finsupp.single q (hX₀.signedMorseBoundaryCoeff 𝔬₀ r p * ε) s := by
    have := Finsupp.ext_iff.1 (LinearMap.congr_fun
      (h.signedMorseBoundary_comp_transvection (hf := hf) (R := ℤ) h₀ h₁ hpq hdiag hoff)
      (Finsupp.single r 1)) s
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.transvection_apply,
      map_add, add_apply, signedMorseBoundary_single_apply, Int.cast_id, one_mul] using
      this
  -- No boundary coefficient joins `p` to itself, nor `q` to `p` when `ε ≠ 0`, since `p` and `q`
  -- then have the same index.
  have hpp : hX₀.signedMorseBoundaryCoeff 𝔬₀ p p = 0 :=
    signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by omega)
  have hqp : hX₀.signedMorseBoundaryCoeff 𝔬₀ q p * ε = 0 := by
    by_cases hε : ε = 0
    · rw [hε, mul_zero]
    · have hind := morseIndex_eq_of_signedPairCoeff_ne_zero hε
      rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by omega), zero_mul]
  have hq : hX₁.signedMorseBoundaryCoeff 𝔬₁ q s = hX₀.signedMorseBoundaryCoeff 𝔬₀ q s := by
    simpa [Finsupp.single_apply, hpq.symm, hqp] using key q s
  have hr := key r s
  by_cases hrp : r = p
  · subst hrp
    simp only [Finsupp.single_eq_same, one_mul, hq, hpp, zero_mul, Finsupp.single_zero,
      zero_apply, add_zero] at hr
    simp only [↓reduceIte]
    linarith
  · simp only [Finsupp.single_apply, Ne.symm hrp, ↓reduceIte, zero_mul, add_zero] at hr
    simp only [hrp, ↓reduceIte]
    by_cases hsq : s = q
    · subst hsq
      simp only [↓reduceIte] at hr ⊢
      rw [hr, mul_comm]
    · simp only [hsq, ↓reduceIte, add_zero] at hr ⊢
      exact hr

end HandleSlide

end IsAdaptedPseudoGradient

end TauCeti
