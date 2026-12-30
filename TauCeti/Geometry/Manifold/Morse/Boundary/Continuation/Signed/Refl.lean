/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SameFunction
import TauCeti.LinearAlgebra.Finsupp.TriangularIntMatrix

/-!
# The continuation map along the identity and the Morse cohomology comparison map

Let `f` be a Morse function on a compact boundaryless manifold `M`, and `X₀`, `X₁` two Morse–Smale
pseudo-gradients adapted to `f` forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), with orientation data `𝔬₀` and `𝔬₁`. The
integral continuation map along the identity of `M` is the signed pair map
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap_refl`), which is bijective because both
fields decrease the same function
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.bijective_signedPairMap`). This file shows that
the continuation morphism along the identity is therefore an isomorphism between the integral Morse
chain complexes of `(f, X₀)` and of `(f, X₁)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseComplexIso`), not merely a homotopy
equivalence, and so induces isomorphisms on Morse homology through
`HomologicalComplex.homologyMapIso`.

More generally, for two Morse functions `f₀` and `f₁` which may differ, with a Morse–Smale pair
`(X₀, X₁)` of Morse–Smale pseudo-gradients adapted to them, the continuation map along the
identity still commutes with the integral Morse boundaries, and so induces a comparison map
`H^n(f₁, X₁; R) → H^n(f₀, X₀; R)` on integral Morse cohomology with coefficients in any ring `R`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseCohomologyComparison`). For a single
Morse datum it is the identity
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyComparison_self`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_refl`: the continuation map along
  the identity commutes with the integral Morse boundaries, for two Morse functions which may
  differ.
* `IsMorseSmalePair.signedMorseCohomologyComparison`: the map induced on integral Morse cohomology
  by the continuation map along the identity, for two Morse functions which may differ, with
  `IsMorseSmale.signedMorseCohomologyComparison_self`: it is the identity for a single Morse datum.
* `IsMorseSmalePair.signedMorseCohomologyComparison_homologyπ`,
  `IsMorseSmalePair.signedMorseCohomologyComparison_homologyπ_moduleCatCyclesMk`: its values on
  classes of cocycles; the class of a cocycle `a` goes to the class of `a ∘ κ`, where `κ` is the
  graded continuation map along the identity.
* `IsMorseSmalePair.bijective_signedContinuationMapAt_refl`: for one Morse function `f`, the graded
  continuation map along the identity is bijective.
* `IsMorseSmalePair.signedMorseComplexIso`: the isomorphism of integral Morse chain complexes given
  by the continuation morphism along the identity.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps).
-/

public section

open CategoryTheory Function
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- The integral continuation map along the identity, which is the signed pair map, commutes with
the integral Morse boundaries of a Morse–Smale pair of Morse–Smale pseudo-gradients, adapted to
Morse functions which may differ. -/
theorem IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_refl {f₀ f₁ : M → ℝ}
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {hf₀ : IsMorse 𝓘(ℝ, E) f₀}
    {hf₁ : IsMorse 𝓘(ℝ, E) f₁} (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) {R : Type*} [Ring R] :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₁ R ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  rw [signedContinuationMap_refl]
  exact h.signedMorseBoundary_comp_signedPairMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁

section Cohomology

variable {f₀ f₁ : M → ℝ} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (R : Type*) [Ring R] (n : ℕ)

/-- **The comparison map on integral Morse cohomology.** For a Morse–Smale pair `(X₀, X₁)` of
Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁`, the map
`H^n(f₁, X₁; R) → H^n(f₀, X₀; R)` induced by the integral continuation cochain map along the
identity of `M`, which counts the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with signs. -/
noncomputable def IsMorseSmalePair.signedMorseCohomologyComparison :
    (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology n →ₗ[R]
      (h₀.signedMorseCochainComplex 𝔬₀ hf₀ R).homology n :=
  (HomologicalComplex.homologyMap (signedContinuationCochainMap h₀ h₁
    (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf₀)
      (hf₁ := hf₁) h₀ h₁) R) n).hom

/-- The comparison map is induced by the integral continuation cochain map along the identity. -/
theorem IsMorseSmalePair.signedMorseCohomologyComparison_def :
    h.signedMorseCohomologyComparison h₀ h₁ 𝔬₀ 𝔬₁ hf₀ hf₁ R n =
      (HomologicalComplex.homologyMap (signedContinuationCochainMap h₀ h₁
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf₀)
          (hf₁ := hf₁) h₀ h₁) R) n).hom :=
  (rfl)

/-- The comparison map sends the class of a cycle to the class of its image under the integral
continuation cochain map along the identity. -/
@[simp]
theorem IsMorseSmalePair.signedMorseCohomologyComparison_homologyπ
    (x : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).cycles n) :
    h.signedMorseCohomologyComparison h₀ h₁ 𝔬₀ 𝔬₁ hf₀ hf₁ R n
        (((h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homologyπ n).hom x) =
      ((h₀.signedMorseCochainComplex 𝔬₀ hf₀ R).homologyπ n).hom
        (HomologicalComplex.cyclesMap (signedContinuationCochainMap h₀ h₁
          (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
            (hf₀ := hf₀) (hf₁ := hf₁) h₀ h₁) R) n x) := by
  rw [signedMorseCohomologyComparison_def]
  exact HomologicalComplex.moduleCat_homologyMap_homologyπ _ n x

/-- **The comparison map on the class of a cocycle**: it sends the class of a cocycle `a` of
`(f₁, X₁)` to the class of `a ∘ κ`, where `κ` is the graded integral continuation map along the
identity, which counts the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with signs. -/
theorem IsMorseSmalePair.signedMorseCohomologyComparison_homologyπ_moduleCatCyclesMk
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n} →₀ ℤ) →ₗ[ℤ] R)
    (m : ℕ) (hm : (ComplexShape.up ℕ).next n = m)
    (ha : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).d n m a = 0) :
    h.signedMorseCohomologyComparison h₀ h₁ 𝔬₀ 𝔬₁ hf₀ hf₁ R n
        (((h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homologyπ n).hom
          ((h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).moduleCatCyclesMk a m hm ha)) =
      ((h₀.signedMorseCochainComplex 𝔬₀ hf₀ R).homologyπ n).hom
        ((h₀.signedMorseCochainComplex 𝔬₀ hf₀ R).moduleCatCyclesMk
          (a ∘ₗ hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₁ ℤ n) m hm
          (by
            rw [← signedContinuationCochainMap_f_apply h₀ h₁
              (h.signedMorseBoundary_comp_signedContinuationMap_refl h₀ h₁) R n a]
            exact HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero
              (signedContinuationCochainMap h₀ h₁
                (h.signedMorseBoundary_comp_signedContinuationMap_refl h₀ h₁) R) n m a ha)) := by
  rw [signedMorseCohomologyComparison_def]
  refine (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk _ _ _ _ _).trans ?_
  congr 2
  exact signedContinuationCochainMap_f_apply h₀ h₁ _ R n a

/-- **The comparison map of a single Morse datum is the identity.** -/
@[simp]
theorem IsMorseSmale.signedMorseCohomologyComparison_self (h : IsMorseSmalePair hX₀ hX₀) :
    h.signedMorseCohomologyComparison h₀ h₀ 𝔬₀ 𝔬₀ hf₀ hf₀ R n = LinearMap.id := by
  rw [IsMorseSmalePair.signedMorseCohomologyComparison_def,
    h₀.signedContinuationCochainMap_eq_id_of_coe_eq_flow R (t := 0)
      (funext fun x ↦ (hX₀.flow.map_zero_apply x).symm),
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id]

end Cohomology

section Iso

variable {hX₀ : IsAdaptedPseudoGradient f X₀} {hX₁ : IsAdaptedPseudoGradient f X₁}
  {𝔬₀ : MorseOrientation f X₀} {𝔬₁ : MorseOrientation f X₁} {hf : IsMorse 𝓘(ℝ, E) f}
  {R : Type*} [Ring R]

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)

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
      (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf)
        (hf₁ := hf) (R := R) h₀ h₁)) := by
  have (n : ℕ) : IsIso ((signedContinuationHom h₀ h₁
      (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf)
        (hf₁ := hf) (R := R) h₀ h₁)).f n) := by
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
    (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
      (hf₀ := hf) (hf₁ := hf) h₀ h₁))

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (𝔬₀ : MorseOrientation f X₀) (𝔬₁ : MorseOrientation f X₁) (R : Type*) [Ring R]

/-- The isomorphism is the integral continuation morphism along the identity. -/
@[simp]
theorem IsMorseSmalePair.signedMorseComplexIso_hom :
    (h.signedMorseComplexIso (hf := hf) h₀ h₁ 𝔬₀ 𝔬₁ R).hom =
      signedContinuationHom h₀ h₁
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
          (hf₀ := hf) (hf₁ := hf) h₀ h₁) :=
  (rfl)

end ComplexIso
end IsAdaptedPseudoGradient

end TauCeti
