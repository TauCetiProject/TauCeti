/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Digon.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDegreeOneHomotopy
public import TauCeti.Geometry.Manifold.Morse.Stable.ChartChange
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The integral digon homotopy: signs of rigid parametrized intersections

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them, and let `Φ : ℝ → M → M` be a one-parameter family of maps. The
parametrized intersection from `p` to `q`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is the set of pairs `(λ, y)` with
`λ ∈ [0, 1]`, `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)`. For the transition maps of a family of
continuation fields `V λ`, these are the digon trajectories
(`TauCeti.IsContinuationFamily.eventually_bijOn_morseDigonSlice`), and the mod-two digon homotopy
(`TauCeti.morseDigonHomotopy`) counts them modulo two when they are rigid, that is when
`ind q = ind p + 1`. This file counts them with signs, which is what the digon homotopy over `ℤ`
needs.

Fix Morse charts `φp` at `p`, in which `X₀` is linear, and `φq` at `q`, in which `X₁` is linear,
and orientations `op` and `oq` of their spaces `Vp` and `Vq` of coordinates of negative weight. At a
point `z = (λ, y)` of the parametrized intersection, let `Fp = hX₀.unstableFrame φp y` be the
unstable frame of `W^u_{X₀}(p)` and `Nq = hX₁.stableNormal φq (Φ λ y)` the normal coordinates of
`W^s_{X₁}(q)`. The **comparison map**
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison`)

`ℝ × Vp → Vq`, `(μ, v) ↦ Nq (dΦ_z (μ, Fp v))`,

reads the derivative of `(λ, y) ↦ Φ λ y` on the parameter direction and the tangent space of
`W^u_{X₀}(p)` in the normal coordinates of `W^s_{X₁}(q)`. When the family is Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`) it is onto at every point of the
parametrized intersection
(`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`), and so an isomorphism
when `ind q = ind p + 1` (`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison`).
The **sign** of `z` (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign`) is the sign
`Orientation.linearMapSign` of the comparison map, from the orientation of `ℝ × Vp` given by the
standard orientation of the parameter line followed by `op`, to `oq`: the parameter direction comes
first. With this convention:

* every point of a rigid parametrized intersection of a Morse–Smale family has sign `±1`
  (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign_eq_one_or_eq_neg_one`);
* reversing either orientation reverses every sign
  (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign_neg_left`,
  `TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign_neg_right`);
* the signs do not depend on the Morse charts, only on the orientations of the unstable manifolds
  which they induce (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign_map_negativeChange`).

**The integral digon homotopy.** Given orientation data `𝔬₀ : TauCeti.MorseOrientation f₀ X₀` and
`𝔬₁ : TauCeti.MorseOrientation f₁ X₁`, the signs of the rigid parametrized intersections
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairDegreeOneSign`) form a signed slice family, and
its signed degree-one map `K = TauCeti.signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ) σ hf₁ R`
is the candidate for the digon homotopy over a ring `R`. It has the expected properties:

* with coefficients in `ZMod 2` it is the mod-two degree-one map of the parametrized intersections
  (`IsParametrizedMorseSmalePair.signedDegreeOneMap_zmod_two`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`). For a transverse family of continuation fields `V`, with `Φ`
  the transition maps from a very negative time `a` to a very positive time `b`, it is therefore
  the mod-two digon homotopy `morseDegreeOneMap f₀ hf₁ (morseDigonSlice V)` of
  `TauCeti.morseDigonHomotopy`
  (`TauCeti.IsContinuationFamily.eventually_signedDegreeOneMap_zmod_two_eq_morseDegreeOneMap`);
* reversing the orientations at the critical points of sets `S₀` and `S₁` conjugates it by the
  involutions `Finsupp.signReversal`
  (`TauCeti.IsAdaptedPseudoGradient.signedDegreeOneMap_parametrizedPairDegreeOneSign_reverse`);
* when the family is Morse–Smale, `(λ, y) ↦ Φ λ y` is continuous, and differentiable at the points
  of the rigid parametrized intersections, `∂₁ ∘ K + K ∘ ∂₀ = G` holds exactly when, between any
  critical points `p` of `f₀` and `q` of `f₁`, the signed counts of the configurations broken at
  the target and at the source add up to the `q`-coefficient of `G p`
  (`IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff`, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`), and likewise for the transition maps of a
  transverse family of continuation fields
  (`eventually_signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff`, in the namespace
  `TauCeti.IsContinuationFamily`).

For the digon homotopy, `G` is `E₀ - E₁`, the signed edge map of the edge `λ = 0` minus that of
the edge `λ = 1`. The oriented count of the ends of the one-dimensional parametrized
intersections, in `TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SignedEnds`, shows
that the broken counts add up to the difference of the signed counts of the points over the edges
(`finsum_mem_brokenDegreeOneSign_eq_parametrizedEdgeCoeff_sub`), so that
`∂₁ ∘ K + K ∘ ∂₀ = E₀ - E₁`
(`signedMorseBoundary_comp_signedDegreeOneMap_add_eq_parametrizedEdgeMap_sub`), both in the
namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`. When `Φ 0` and `Φ 1` are
diffeomorphisms and `(λ, y) ↦ Φ λ y` is differentiable along the edges, `E₀` and `E₁` are the
integral continuation maps along them; for a smooth family with transverse edges and a smooth
inverse family, between Morse–Smale pseudo-gradients adapted to Morse functions, `K` is then a
chain homotopy between the two continuation morphisms over `R`
(`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Digon`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `parametrizedPairComparison`: the comparison map `ℝ × Vp → Vq` at a point of a parametrized
  intersection.
* `parametrizedPairSign`: the sign of such a point.
* `parametrizedPairDegreeOneSign`: the signs of the rigid parametrized intersections between
  critical points, for orientation data at both ends.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `parametrizedPairComparison_apply_zero_mk`: on the unstable directions, the comparison map of a
  point `(l, y)` reads only the derivative of `Φ l`.
* `pairComparison_comp_snd_eq`: the comparison map of a pair, on the unstable directions, is that of
  the constant family.
* `surjective_parametrizedPairComparison`, `bijective_parametrizedPairComparison`: for a
  Morse–Smale family, the comparison map is onto, and an isomorphism on rigid parametrized
  intersections.
* `parametrizedPairSign_eq_one_or_eq_neg_one`: the signs are `±1` there.
* `parametrizedPairSign_of_bijective`, `exists_parametrizedPairSign_eq_and_map_eq`,
  `parametrizedPairSign_eq_of_map_eq`: the sign is `1` or `-1` according as the comparison map
  preserves or reverses the orientations.
* `parametrizedPairSign_neg_left`, `parametrizedPairSign_neg_right`: reversing an orientation
  reverses the signs.
* `parametrizedPairSign_map_negativeChange`: the signs do not depend on the Morse charts.
* `IsParametrizedMorseSmalePair.signedDegreeOneMap_zmod_two`: the mod-two reduction.
* `signedDegreeOneMap_parametrizedPairDegreeOneSign_reverse`: change of orientations.
* `IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff`: the degree
  one identity in terms of the signed broken configurations.

In the namespace `TauCeti.IsContinuationFamily`:

* `eventually_signedDegreeOneMap_zmod_two_eq_morseDegreeOneMap`: for a transverse family of
  continuation fields, the integral digon homotopy reduces modulo two to the mod-two digon
  homotopy.
* `eventually_signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff`: the integral degree-one
  identity for the digon homotopy of a smooth transverse family, in terms of the signed broken
  configurations.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and signs) and §4.2 (homotopic
  continuations give chain homotopic continuation maps, by counting index `-1` trajectories in a
  one-parameter family).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The comparison map and the sign of a point -/

section Sign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁) {p q : M}
  (φp : MorseChart E f₀ p) (φq : MorseChart E f₁ q) (Φ : ℝ → M → M)

/-- The **comparison map** of a family of pairs at a point `z = (λ, y)`: it sends a parameter
velocity `μ` and a vector `v` of coordinates of negative weight of the Morse chart `φp` of `f₀` to
the normal coordinates of `W^s_{X₁}(q)` at `Φ λ y`, read in the Morse chart `φq` of `f₁`, of the
derivative of `(λ, y) ↦ Φ λ y` at `z` on `μ` and on the vector of the unstable frame of
`W^u_{X₀}(p)` on `v`. -/
noncomputable def parametrizedPairComparison (z : ℝ × M) :
    ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φq.weight i < 0} → ℝ) :=
  (hX₁.stableNormal φq (Φ z.1 z.2)).comp
    ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)))

/-- The comparison map is the normal coordinates of the derivative of the family on the parameter
velocity and the unstable frame. -/
@[simp]
theorem parametrizedPairComparison_apply (z : ℝ × M) (w : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    hX₀.parametrizedPairComparison hX₁ φp φq Φ z w =
      hX₁.stableNormal φq (Φ z.1 z.2)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z
          (w.1, hX₀.unstableFrame φp z.2 w.2)) :=
  (rfl)

/-- **On the unstable directions, the comparison map reads the derivative of `Φ l` alone.** At a
point `(l, y)` where `(λ, y) ↦ Φ λ y` is differentiable, the comparison map sends `(0, v)` to the
normal coordinates of `W^s_{X₁}(q)` at `Φ l y` of the image under the derivative of `Φ l` of the
unstable frame of `p` on `v`. -/
theorem parametrizedPairComparison_apply_zero_mk {l : ℝ} {y : M}
    (hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (l, y))
    (v : {i // φp.weight i < 0} → ℝ) :
    hX₀.parametrizedPairComparison hX₁ φp φq Φ (l, y) (0, v) =
      hX₁.stableNormal φq (Φ l y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ l) y (hX₀.unstableFrame φp y v)) := by
  rw [parametrizedPairComparison_apply]
  exact congrArg (hX₁.stableNormal φq (Φ l y)) (hd.mfderiv_uncurry_apply_zero_mk _)

/-- The comparison map of a pair of pseudo-gradients, on the unstable directions of `ℝ × Vp`, is the
comparison map of the constant family `(t, v) ↦ v`. -/
theorem pairComparison_comp_snd_eq (x : ℝ × M) :
    (hX₀.pairComparison hX₁ φp φq x.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ({i // φp.weight i < 0} → ℝ)) =
      hX₀.parametrizedPairComparison hX₁ φp φq (fun _ v ↦ v) x := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  -- The constant family is uncurried to `Prod.snd` by definition.
  have h : mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry fun (_ : ℝ) (v : M) ↦ v) x =
      ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ) x.1) (TangentSpace 𝓘(ℝ, E) x.2) := mfderiv_snd
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', pairComparison_apply,
    parametrizedPairComparison_apply, h]
  rfl

/-- The **sign of a point** `z` of a parametrized intersection from `p` to `q`, where
`ind q = ind p + 1`, for orientations `op` and `oq` of the unstable manifolds of `X₀` at `p` and of
`X₁` at `q`: the sign `Orientation.linearMapSign` of the comparison map, from the orientation of
`ℝ × Vp` given by the standard orientation of `ℝ` followed by `op`, to `oq`, reindexed. It is `1`
when the comparison map is an isomorphism carrying the first orientation to the second, `-1` when
it is an isomorphism reversing them, and `0` when it is not an isomorphism. The last case does not
happen on the parametrized intersections of a Morse–Smale family, when `f₀` is Morse and the
pseudo-gradients are linear in the charts
(`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison`). -/
noncomputable def parametrizedPairSign
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) (z : ℝ × M) :
    ℤ :=
  ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
      φp.finrank_negativeWeight_fun).linearMapSign
    (Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _))) oq)
    (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap

/-- The sign of a point is the sign of the comparison map, from the parameter line followed by the
source orientation to the target orientation reindexed. -/
theorem parametrizedPairSign_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) (z : ℝ × M) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z =
      ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun).linearMapSign
        (Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _))) oq)
        (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap :=
  (rfl)

variable {hX₀ hX₁ φp φq Φ}
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1} {z : ℝ × M}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The index `1 + ind p` of the orientations of `ℝ × Vp` is the dimension of `Vq`. -/
private theorem card_fin_eq_finrank (φq : MorseChart E f₁ q)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) :
    Fintype.card (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p)) =
      Module.finrank ℝ ({i // φq.weight i < 0} → ℝ) := by
  rw [Fintype.card_fin, φq.finrank_negativeWeight_fun]
  omega

/-- **The sign of a point is `±1`** wherever the comparison map is an isomorphism. -/
theorem parametrizedPairSign_eq_one_or_eq_neg_one_of_bijective
    (h : Bijective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z = 1 ∨
      hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z = -1 :=
  Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective h

/-- Where the comparison map is not an isomorphism, the sign is `0`. -/
theorem parametrizedPairSign_of_not_bijective
    (h : ¬Bijective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z = 0 :=
  Orientation.linearMapSign_of_not_bijective h

open scoped Classical in
/-- Where the comparison map is an isomorphism, the sign compares the orientation it carries the
standard orientation of the parameter line followed by `op` to with `oq`, reindexed. -/
theorem parametrizedPairSign_of_bijective
    (h : Bijective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z =
      if Orientation.map _
          (LinearEquiv.ofBijective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap h)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun) =
          Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _))) oq then 1 else -1 :=
  Orientation.linearMapSign_of_bijective h

/-- **The sign as a unit.** Where the comparison map is an isomorphism, it carries the standard
orientation of the parameter line followed by `op` to `oq`, reindexed, scaled by a unit sign `u`,
and the sign of the point is `u`. -/
theorem exists_parametrizedPairSign_eq_and_map_eq
    (h : Bijective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    ∃ u : ℤˣ, hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z = u ∧
      Orientation.map _
          (LinearEquiv.ofBijective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap h)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun) =
        Units.map (Int.castRingHom ℝ).toMonoidHom u •
          Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _))) oq :=
  Orientation.exists_linearMapSign_eq_and_map_eq (card_fin_eq_finrank φq hpq) h

/-- **Reading off the sign.** If a linear equivalence `L` agrees with the comparison map and
carries the standard orientation of the parameter line followed by `op` to `oq`, reindexed, scaled
by a unit sign `u`, the sign of the point is `u`. -/
theorem parametrizedPairSign_eq_of_map_eq
    (L : (ℝ × ({i // φp.weight i < 0} → ℝ)) ≃ₗ[ℝ] ({i // φq.weight i < 0} → ℝ))
    (hL : ∀ w, L w = hX₀.parametrizedPairComparison hX₁ φp φq Φ z w) {u : ℤˣ}
    (hu : Orientation.map _ L
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u •
        Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _))) oq) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z = u :=
  Orientation.linearMapSign_eq_of_map_eq L hL hu

/-- **Reversing the orientation at the source reverses the sign.** -/
@[simp]
theorem parametrizedPairSign_neg_left (z : ℝ × M) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ (-op) oq hpq z =
      -hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z := by
  rw [parametrizedPairSign_def, parametrizedPairSign_def, Orientation.prod_neg_right]
  exact Orientation.linearMapSign_neg_left (card_fin_eq_finrank φq hpq)

/-- **Reversing the orientation at the target reverses the sign.** -/
@[simp]
theorem parametrizedPairSign_neg_right (z : ℝ × M) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ op (-oq) hpq z =
      -hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z := by
  rw [parametrizedPairSign_def, parametrizedPairSign_def, Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right (card_fin_eq_finrank φq hpq)

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-- **The comparison map of a Morse–Smale family is onto.** At every point `z = (λ, y)` of a
parametrized intersection from `p` to `q`, the comparison map `ℝ × Vp → Vq` is surjective: every
vector of `Vq` is the normal coordinates of a tangent vector at `Φ λ y`, which splits as the image
under the derivative of the family of a parameter velocity and a tangent vector of `W^u_{X₀}(p)`,
plus a tangent vector of `W^s_{X₁}(q)`, on which the normal coordinates vanish. -/
theorem surjective_parametrizedPairComparison (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z) := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  intro w
  obtain ⟨u, rfl⟩ := hX₁.surjective_stableNormal_of_mem hφq hzs w
  -- Tangent vectors at `Φ λ y` are read as vectors of the model space `E`.
  obtain ⟨u', hu'⟩ : ∃ u' : E, u = u' := ⟨_, rfl⟩
  have hu : u' ∈ (((⊤ : Submodule ℝ ℝ).prod
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z.2))).map
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) (Φ z.1 z.2)) := by
    rw [h.map_sup_span_mtangentConeAt_eq_top hz]
    exact Submodule.mem_top
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Submodule.mem_sup.1 hu
  obtain ⟨⟨μ, v₁⟩, hv₁, hd⟩ := Submodule.mem_map.1 hu₁
  obtain ⟨v, rfl⟩ := (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hzu) v₁).2
    (Submodule.mem_prod.1 hv₁).2
  have hN : hX₁.stableNormal φq (Φ z.1 z.2) u' = hX₁.stableNormal φq (Φ z.1 z.2) u₁ := by
    rw [← hu₁₂]
    exact stableNormal_add_of_mem_span hφq hzs u₁ hu₂
  refine ⟨(μ, v), ?_⟩
  rw [hu', hN, ← hd]
  exact parametrizedPairComparison_apply hX₀ hX₁ φp φq Φ z (μ, v)

/-- **The comparison map is an isomorphism on a rigid parametrized intersection.** Let the family be
Morse–Smale, `f₀` Morse, and `p`, `q` critical points of `f₀` and `f₁` with `ind q = ind p + 1`,
with Morse charts in which `X₀` and `X₁` are linear. At every point of the parametrized
intersection from `p` to `q`, the comparison map `ℝ × Vp → Vq` is bijective: it is onto
(`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`) between spaces of the same
dimension `1 + ind p`. -/
theorem bijective_parametrizedPairComparison (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    Bijective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z) := by
  have hs := surjective_parametrizedPairComparison hφp hφq h hf₀ hz
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [φp.finrank_prod_negativeWeight_fun, φq.finrank_negativeWeight_fun, hpq, add_comm]

/-- **The sign of a point of a rigid parametrized intersection is `±1`**, for a Morse–Smale family
and a Morse function `f₀`. -/
theorem parametrizedPairSign_eq_one_or_eq_neg_one (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z = 1 ∨
      hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z = -1 :=
  parametrizedPairSign_eq_one_or_eq_neg_one_of_bijective
    (bijective_parametrizedPairComparison hφp hφq h hf₀ hpq hz)

end Sign

/-! ### Changing the Morse charts -/

section ChartChange

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p q : M}
  {φp φp' : MorseChart E f₀ p} {φq φq' : MorseChart E f₁ q} {Φ : ℝ → M → M} {z : ℝ × M}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφp' : ∀ y ∈ φp'.toChart.source,
    φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart y (X₀ y)) =
      fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφq' : ∀ y ∈ φq'.toChart.source,
    φq'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq'.toChart y (X₁ y)) =
      fun i ↦ -(φq'.weight i * φq'.coord (φq'.toChart y) i))
include hφp hφp' hφq hφq'

/-- **The comparison map in other Morse charts.** At a point of a parametrized intersection from `p`
to `q`, replacing the Morse charts `φp` and `φq` by `φp'` and `φq'` composes the comparison map
with `id × (change of negative coordinates)` at the source and the change of negative coordinates at
the target. -/
theorem parametrizedPairComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (w : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    hX₀.parametrizedPairComparison hX₁ φp' φq' Φ z ((LinearEquiv.refl ℝ ℝ).prodCongr
        (φp.negativeChange φp') w) =
      φq.negativeChange φq' (hX₀.parametrizedPairComparison hX₁ φp φq Φ z w) := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  rw [LinearEquiv.prodCongr_apply, parametrizedPairComparison_apply,
    parametrizedPairComparison_apply, LinearEquiv.refl_apply,
    unstableFrame_negativeChange hφp hφp' hf₀ hzu]
  exact (negativeChange_stableNormal hφq hφq' hzs _).symm

/-- **The sign of a point does not depend on the Morse charts.** At a point of a parametrized
intersection from `p` to `q`, the sign for the orientations `op` and `oq` in the charts `φp` and
`φq` is the sign in the charts `φp'` and `φq'` for the orientations transported along the changes
of negative coordinates. -/
theorem parametrizedPairSign_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    hX₀.parametrizedPairSign hX₁ φp' φq' Φ (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φq.negativeChange φq') oq) hpq z =
      hX₀.parametrizedPairSign hX₁ φp φq Φ op oq hpq z := by
  have hprod : (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (Orientation.map _ (φp.negativeChange φp') op) (Module.finrank_self ℝ)
        φp'.finrank_negativeWeight_fun =
      Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp'))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) := by
    rw [Orientation.map_prod, Orientation.map_refl, Equiv.refl_apply]
  rw [parametrizedPairSign_def, parametrizedPairSign_def, hprod, ← Orientation.map_reindex]
  exact Orientation.linearMapSign_map_map _ _
    (parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz)

end ChartChange

/-! ### The signed slice family of the rigid parametrized intersections -/

section Map

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (Φ : ℝ → M → M)

/-- The **sign of a point `z` of a rigid parametrized intersection** from the critical point `p` of
`f₀` to the critical point `q` of `f₁`, for the orientation data `𝔬₀` and `𝔬₁`:
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign` in their Morse charts and orientations when
`ind q = ind p + 1`, and `0` otherwise. These are the signs `σ` of the signed slice family
`hX₀.parametrizedPairSlice hX₁ Φ` whose signed degree-one map `TauCeti.signedDegreeOneMap` is the
integral digon homotopy. -/
noncomputable def parametrizedPairDegreeOneSign (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (z : ℝ × M) : ℤ :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 then
    hX₀.parametrizedPairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
      (𝔬₁.orientation q) hpq z
  else 0

variable {hX₀ hX₁ 𝔬₀ 𝔬₁ Φ} {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
  {z : ℝ × M}

/-- When `ind q = ind p + 1`, the sign is that of the comparison map in the charts and
orientations of the orientation data. -/
theorem parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) :
    hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ p q z =
      hX₀.parametrizedPairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
        (𝔬₁.orientation q) hpq z :=
  dite_eq_left hpq

/-- The sign vanishes unless `ind q = ind p + 1`. -/
@[simp]
theorem parametrizedPairDegreeOneSign_eq_zero_of_morseIndex_ne_add_one
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) :
    hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ p q z = 0 :=
  dite_eq_right hpq

/-- **The signs are supported on the rigid parametrized intersections**: a nonzero sign joins
critical points with `ind q = ind p + 1`. -/
theorem morseIndex_eq_add_one_of_parametrizedPairDegreeOneSign_ne_zero
    (h : hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ p q z ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 := by
  by_contra hpq
  exact h (parametrizedPairDegreeOneSign_eq_zero_of_morseIndex_ne_add_one hpq)

/-- **Reversing orientations changes the signs.** Reversing the orientations of `𝔬₀` at the
critical points of `S₀` and those of `𝔬₁` at the critical points of `S₁` multiplies the sign of a
point of the parametrized intersection from `p` to `q` by `-1` for `p ∈ S₀` and by `-1` for
`q ∈ S₁`. -/
theorem parametrizedPairDegreeOneSign_reverse (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀))
    [DecidablePred (· ∈ S₀)] (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)]
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁) (z : ℝ × M) :
    hX₀.parametrizedPairDegreeOneSign hX₁ (𝔬₀.reverse S₀) (𝔬₁.reverse S₁) Φ p q z =
      (if p ∈ S₀ then -1 else 1) * (if q ∈ S₁ then -1 else 1) *
        hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ p q z := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1
  · rw [parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one hpq,
      parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one hpq,
      MorseOrientation.reverse_orientation, MorseOrientation.reverse_orientation]
    by_cases hp : p ∈ S₀ <;> by_cases hq : q ∈ S₁ <;>
      simp [hp, hq, MorseOrientation.reverse_chart]
  · simp [hpq]

/-- **The signs of a Morse–Smale family are `±1`** at the points of the rigid parametrized
intersections, when `f₀` is Morse. -/
theorem IsParametrizedMorseSmalePair.parametrizedPairDegreeOneSign_eq_one_or_eq_neg_one
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ p q z = 1 ∨
      hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ p q z = -1 := by
  rw [parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one hpq]
  exact parametrizedPairSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) h hf₀ hz

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R]

/-- **The mod-two reduction of the integral digon homotopy.** For a Morse–Smale family and a Morse
function `f₀`, the signed degree-one map of the parametrized intersections with coefficients in
`ZMod 2` is their mod-two degree-one map, whatever the orientations. -/
theorem IsParametrizedMorseSmalePair.signedDegreeOneMap_zmod_two
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
        (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ (ZMod 2) =
      morseDegreeOneMap f₀ hf₁ (hX₀.parametrizedPairSlice hX₁ Φ) :=
  TauCeti.signedDegreeOneMap_zmod_two hf₁ fun _ _ hpq _ hz ↦
    h.parametrizedPairDegreeOneSign_eq_one_or_eq_neg_one hf₀ hpq hz

variable (𝔬₀ 𝔬₁) in
/-- **Reversing orientations conjugates the integral digon homotopy.** The signed degree-one map of
the parametrized intersections for the orientations reversed at the critical points of `S₀` and
`S₁` is the original map composed on both sides with the involutions `Finsupp.signReversal`
negating the coefficients on `S₀` and on `S₁`. -/
theorem signedDegreeOneMap_parametrizedPairDegreeOneSign_reverse
    (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀)) [DecidablePred (· ∈ S₀)]
    (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)] :
    signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
        (hX₀.parametrizedPairDegreeOneSign hX₁ (𝔬₀.reverse S₀) (𝔬₁.reverse S₁) Φ) hf₁ R =
      (Finsupp.signReversal R S₁).toLinearMap ∘ₗ
        signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
          (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R ∘ₗ
        (Finsupp.signReversal R S₀).toLinearMap :=
  signedDegreeOneMap_eq_signReversal_comp hf₁ S₀ S₁
    (parametrizedPairDegreeOneSign_reverse S₀ S₁)

variable (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (h₁ : hX₁.IsMorseSmale)

include h₀ hf₀ h₁ in
/-- **The degree-one identity for a Morse–Smale family.** Let the family be Morse–Smale, with
`(λ, y) ↦ Φ λ y` continuous, and differentiable at the points of the rigid parametrized
intersections, between Morse–Smale pseudo-gradients adapted to Morse functions. The signed
degree-one map `K` of the parametrized intersections with coefficients in a ring `R` satisfies
`∂₁ ∘ K + K ∘ ∂₀ = G` exactly when, between any critical point `p` of `f₀` and any critical point
`q` of `f₁`, the signs of the configurations from `p` to `q` broken at the target and at the source
add up in `R` to the `q`-coefficient of `G p`. -/
theorem IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hΦc : Continuous (uncurry Φ))
    (hΦ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 →
        ∀ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q,
          MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z)
    {G : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₁ →₀ R)} :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
        (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R +
        signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
          (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ R = G ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
        ((∑ᶠ x ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q,
          hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
            p q x : ℤ) : R) +
          ((∑ᶠ x ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q,
            hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
              p q x : ℤ) : R) = G (Finsupp.single p 1) q :=
  TauCeti.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff h₀ hf₀ h₁ hf₁
    (fun p q hpq ↦ h.finite_parametrizedPairSlice h₀ h₁ hf₀ hf₁ hΦc (hΦ p q hpq) hpq.ge)

end Map

end IsAdaptedPseudoGradient

/-! ### The integral digon homotopy of a family of continuation fields -/

namespace IsContinuationFamily

open IsAdaptedPseudoGradient

variable {C : ℝ} {V : ℝ → (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  (hV : IsContinuationFamily X₀ X₁ C V) {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁) (hC : 0 < C)
  (hVs : ∀ l ∈ Icc (0 : ℝ) 1, ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent 1
    fun z ↦ (⟨z, V l z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)

include hV hC hVs hf₀ in
/-- **The integral digon homotopy reduces to the mod-two digon homotopy.** Let `V` be a transverse
family of `C¹` continuation fields from `X₀` to `X₁` at rate `C > 0`, and `f₀` Morse. For every
sufficiently negative time `a` and every sufficiently positive time `b`, the signed degree-one map
of the parametrized intersections of the transition maps `λ ↦ φ^λ_{a, b}`, with coefficients in
`ZMod 2`, is the mod-two digon homotopy of `V`, whatever the orientations. -/
theorem eventually_signedDegreeOneMap_zmod_two_eq_morseDegreeOneMap
    (htr : IsTransverseContinuationFamily C V hX₀ hX₁) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      signedDegreeOneMap
          (hX₀.parametrizedPairSlice hX₁
            fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b)
          (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁
            fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b) hf₁ (ZMod 2) =
        morseDegreeOneMap f₀ hf₁ (morseDigonSlice V) := by
  filter_upwards [isTransverseContinuationFamily_iff.1 htr,
    hV.eventually_morseDegreeOneMap_morseDigonSlice_eq hX₀ hX₁ hC hVs hf₁] with a htra ha
  filter_upwards [htra, ha] with b htrb hb
  rw [htrb.signedDegreeOneMap_zmod_two hf₁ hf₀, hb]
  exact congrArg _ (funext₂ fun _ _ ↦ morseDigonTransitionSlice_eq_parametrizedPairSlice.symm)

include hf₀ hf₁ in
/-- **The integral degree-one identity for the digon homotopy of a smooth transverse family.** Let
`V` be a family of fields on `M × ℝ`, jointly `C¹` in the parameter and the point, whose family
of transition maps is Morse–Smale from `X₀` to `X₁`, between Morse–Smale pseudo-gradients adapted
to Morse functions. For every sufficiently negative time `a` and every sufficiently positive time
`b`, the signed degree-one map `K` of the parametrized intersections of the transition maps
`λ ↦ φ^λ_{a, b}`, with coefficients in a ring `R`, satisfies `∂₁ ∘ K + K ∘ ∂₀ = G` exactly when,
between any critical point `p` of `f₀` and any critical point `q` of `f₁`, the signs of the
configurations from `p` to `q` broken at the target and at the source add up in `R` to the
`q`-coefficient of `G p`. -/
theorem eventually_signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hVj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ))) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent 1
      fun w : ℝ × (M × ℝ) ↦ (⟨w.2, V w.1 w.2⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (htr : IsTransverseContinuationFamily C V hX₀ hX₁) {R : Type*} [Ring R]
    (G : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₁ →₀ R)) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      let Φ : ℝ → M → M := fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b
      (hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
          (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R +
          signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
            (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R ∘ₗ
            hX₀.signedMorseBoundary 𝔬₀ hf₀ R = G ↔
        ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
          ((∑ᶠ x ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q,
            hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
              p q x : ℤ) : R) +
            ((∑ᶠ x ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q,
              hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℤ) : R) = G (Finsupp.single p 1) q) := by
  filter_upwards [isTransverseContinuationFamily_iff.1 htr] with a htra
  filter_upwards [htra] with b htrb
  have hΦ := contMDiff_uncurry_timeDependentFlowOf_continuationSpaceField (C := C) (n := 1)
    le_rfl (hVj.of_le (by simp)) a b
  exact htrb.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff hf₁ h₀ hf₀ h₁
    hΦ.continuous fun _ _ _ z _ ↦ (hΦ z).mdifferentiableAt one_ne_zero

end IsContinuationFamily

end TauCeti
