/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.RationalSingularity.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Limits.SpreadOut.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Basic

/-!
# Rational singularities on modifications

Let `A` be a Noetherian local normal domain of dimension two which defines a rational singularity,
and `X ⟶ Spec A` a modification from a normal scheme with an affine morphism to a projective
spectrum, for instance one projective over `A`. Then the local ring of `X` at a point `x` at which
it has dimension two again defines a rational singularity
(`TauCeti.AlgebraicGeometry.IsModification.isRationalSingularity_stalk_of_isAffineHom_to_proj`).
This is Stacks, Lemma 54.8.4 (0BG0), for the local rings of such modifications. Stacks assumes
moreover that `A` is Nagata, and states the result for any normal local domain `B` of dimension
two, essentially of finite type over `A` with the same fraction field: it realises `B` as a local
ring of a projective modification of `Spec A` and uses the Nagata hypothesis to make the
normalization of that modification finite, which reduces it to this case. The theorem here needs
no Nagata hypothesis, as `X` is given as normal. In Lipman's resolution of two-dimensional schemes
it shows that rationality of a singularity passes to the local rings of its normal projective
modifications, such as sequences of normalized blowups.

The argument has a part which only concerns `X`: the local ring `𝒪_{X,x}` defines a rational
singularity as soon as `R¹ q_* 𝒪_{X'} = 0` for every modification `q : X' ⟶ X` from a normal
scheme which is an isomorphism away from `x`
(`TauCeti.isRationalSingularity_stalk_of_forall_isZero_higherDirectImage`). Indeed, let
`Y ⟶ Spec 𝒪_{X,x}` be a modification from a normal scheme.

* It is an isomorphism over the punctured spectrum, whose points are generizations of codimension
  at most one, as `𝒪_{X,x}` is normal of dimension two
  (`AlgebraicGeometry.Scheme.Hom.centre_subset_closedPoints`).
* So it is the base change of a modification `q : X' ⟶ X` which is an isomorphism away from `x`
  (`AlgebraicGeometry.Scheme.Hom.exists_isModification_isPullback_fromSpecStalk`, Stacks 0B3X and
  0BFN), and `X'` is normal (`CategoryTheory.IsPullback.isNormalScheme_of_fromSpecStalk`).
* By flat base change along `Spec 𝒪_{X,x} ⟶ X`, `H¹(Y, 𝒪_Y)` is computed by `R¹ q_* 𝒪_{X'}`
  (`CategoryTheory.IsPullback.subsingleton_cohomology_pullback_of_isZero`), so it vanishes.

When `A` defines a rational singularity and `X` is projective over `A`, every such `X'` is a normal
modification of `Spec A`, so `H¹(X', 𝒪_{X'}) = 0`, and since `q` changes only the point `x`, this
forces `R¹ q_* 𝒪_{X'} = 0`
(`TauCeti.AlgebraicGeometry.IsModification.isZero_higherDirectImage_one_of_isAffineHom_to_proj`).
The criterion also serves the reduction to rational singularities (Stacks, Lemma 54.8.5 (0B4P)),
where the vanishing of `R¹ q_* 𝒪_{X'}` comes instead from a normal modification `X` maximizing the
length of `H¹(X, 𝒪_X)`.

The affine morphism to a projective spectrum enters through the vanishing of `H²` of
quasi-coherent sheaves on `X`
(`IsModification.subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj`),
which makes `H¹(X', 𝒪_{X'}) ⟶ H⁰(X, R¹ q_* 𝒪_{X'})` surjective.

## Main results

* `TauCeti.isRationalSingularity_stalk_of_forall_isZero_higherDirectImage`: the local ring of a
  normal locally Noetherian scheme at a closed point of dimension two defines a rational
  singularity if `R¹ q_* 𝒪_{X'} = 0` for every normal modification `q : X' ⟶ X` that is an
  isomorphism away from that point.
* `IsModification.isRationalSingularity_stalk_of_isAffineHom_to_proj`: the local rings of
  dimension two of a normal projective modification of a rational singularity define rational
  singularities.

## References

* [The Stacks Project, Lemma 54.8.4 (0BG0)](https://stacks.math.columbia.edu/tag/0BG0) and
  [Lemma 54.8.5 (0B4P)](https://stacks.math.columbia.edu/tag/0B4P).
* J. Lipman, *Rational singularities, with applications to algebraic surfaces and unique
  factorization*, Publ. Math. IHÉS 36 (1969), 195–279.
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

open CategoryTheory Limits

universe u

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti

/-- **A criterion for the local ring at a point of a surface to define a rational singularity.**
Let `X` be a normal locally Noetherian scheme and `x` a closed point of `X` whose local ring has
dimension two. If `R¹ q_* 𝒪_{X'} = 0` for every modification `q : X' ⟶ X` from a normal scheme
which is an isomorphism away from `x`, then `𝒪_{X,x}` defines a rational singularity. -/
theorem isRationalSingularity_stalk_of_forall_isZero_higherDirectImage {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormalScheme X] {x : X} (hx : IsClosed {x})
    (hdim : ringKrullDim (X.presheaf.stalk x) = 2)
    (hR : ∀ (X' : Scheme.{u}) [IsNormalScheme X'] (q : X' ⟶ X) [IsModification q],
      IsIso (q ∣_ ⟨{x}ᶜ, hx.isOpen_compl⟩) →
        IsZero ((q.higherDirectImage 1).obj (InvertibleSheaf.trivial X').obj)) :
    IsRationalSingularity (X.presheaf.stalk x) := by
  refine { ringKrullDim_eq_two := hdim, subsingleton_cohomology_one := fun Y _ h _ ↦ ?_ }
  let U : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hU : (U : Set X)ᶜ ⊆ {x} := by simp [U]
  -- A modification of the spectrum of the normal local ring of dimension two at `x` is an
  -- isomorphism away from the closed point, that is, over the preimage of `U`.
  have : IsIso (h ∣_ X.fromSpecStalk x ⁻¹ᵁ U) := by
    refine h.disjoint_centre_iff.mp (Set.disjoint_left.mpr fun z hz hzc ↦ ?_)
    have hdim' : topologicalKrullDim (Spec (X.presheaf.stalk x)) ≤ 2 :=
      (topologicalKrullDim_Spec _).trans_le hdim.le
    have hzm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mp
      (h.centre_subset_closedPoints hdim' hzc)
    obtain rfl : z = IsLocalRing.closedPoint _ :=
      PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hzm)
    -- The closed point maps to `x`, which is not in `U`.
    have hxU := Scheme.Hom.mem_preimage (X.fromSpecStalk x) |>.mp (SetLike.mem_coe.mp hz)
    rw [Scheme.fromSpecStalk_closedPoint] at hxU
    simp [U] at hxU
  -- Every normal modification of `Spec 𝒪_{X,x}` is the base change of a normal modification `q`
  -- of `X` changing only `x`, and flat base change computes its `H¹(𝒪)` from `R¹ q_* 𝒪_{X'}`.
  obtain ⟨X', q, b, _, _, hqU, H⟩ := h.exists_isModification_isPullback_fromSpecStalk hU
  have : IsNormalScheme X' := H.isNormalScheme_of_fromSpecStalk hU
  have := H.subsingleton_cohomology_pullback_of_isZero _ 1 (hR X' q hqU)
  exact (Scheme.Modules.cohomologyAddEquivOfIso (InvertibleSheaf.pullbackTrivialObjIso b)
    1).symm.injective.subsingleton

end TauCeti

namespace TauCeti.AlgebraicGeometry.IsModification

/-- **Rational singularities pass to the local rings of normal projective modifications** (Stacks,
Lemma 54.8.4 (0BG0)). Let `A` define a rational singularity and let `p : X ⟶ Spec A` be a
modification from a normal scheme with an affine morphism to a projective spectrum, as for `X`
projective over `A`. Then the local ring of `X` at every point at which it has dimension two
defines a rational singularity. -/
@[stacks 0BG0 "for the local rings of a normal modification with an affine morphism to a
projective spectrum, without the Nagata hypothesis"]
theorem isRationalSingularity_stalk_of_isAffineHom_to_proj {A : Type u} [CommRing A]
    [IsRationalSingularity A] {X : Scheme.{u}} [IsNormalScheme X] (p : X ⟶ Spec (.of A))
    [IsModification p]
    {B : Type u} {σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : ℕ → σ}
    [GradedRing 𝒜] (f : X ⟶ Proj 𝒜) [IsAffineHom f] {x : X}
    (hdim : ringKrullDim (X.presheaf.stalk x) = 2) :
    IsRationalSingularity (X.presheaf.stalk x) := by
  have : IsNoetherian X := isNoetherian_of_finiteType p
  -- A point of codimension two is closed, since `X` has dimension at most `dim A = 2`.
  have hx : IsClosed {x} := by
    refine isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2)
      (((IsModification.topologicalKrullDim_le p).trans_eq
        (topologicalKrullDim_Spec (.of A))).trans_eq IsRationalSingularity.ringKrullDim_eq_two) ?_
    have h : (Order.coheight x : WithBot ℕ∞) = (2 : ℕ∞) := by
      rw [← ringKrullDim_stalk_eq_coheight, hdim]
      norm_cast
    exact (WithBot.coe_injective h).ge
  refine isRationalSingularity_stalk_of_forall_isZero_higherDirectImage hx hdim
    fun X' _ q _ _ ↦ ?_
  -- `X'` is a normal modification of `Spec A`, so it has no `H¹(𝒪)`.
  have : Subsingleton (Cohomology (InvertibleSheaf.trivial X').obj 1) :=
    IsRationalSingularity.subsingleton_cohomology_one X' (q ≫ p)
  exact isZero_higherDirectImage_one_of_isAffineHom_to_proj p f
    (by rw [IsRationalSingularity.ringKrullDim_eq_two]) q (U := ⟨{x}ᶜ, hx.isOpen_compl⟩)
    (x := x) (by simp) _

end TauCeti.AlgebraicGeometry.IsModification
