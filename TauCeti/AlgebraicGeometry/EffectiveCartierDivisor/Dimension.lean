/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sober

/-!
# The dimension of an effective Cartier divisor

On any scheme, the closed subscheme `D = V(I)` of an effective Cartier divisor has dimension at
least one less than the ambient scheme: if `dim X ≤ d + 1` then `dim D ≤ d`. At a point of `D`,
the local ring of `D` is the quotient of the ambient local ring by a nonzerodivisor, which lowers
the Krull dimension by at least one (Mathlib's `ringKrullDim_quotient_succ_le_of_nonZeroDivisor`,
which needs no Noetherian hypothesis), and the dimension of a scheme is the supremum of the
dimensions of its local rings. On a locally Noetherian scheme the drop in local dimension
is exactly one. For instance, an effective Cartier divisor
on a surface is a curve or empty, and one on a curve is zero-dimensional. The generic points of
the irreducible components of an effective Cartier divisor on a locally Noetherian scheme are points
of codimension one, so every point of the divisor specializes from a codimension-one point lying on
it (`IsEffectiveCartier.mem_support_iff_exists_codimensionOnePoint`). If the inverse image of a
closed subscheme along a morphism from a locally Noetherian scheme is an effective Cartier divisor,
this gives codimension-one points of the source through each point mapping into the subscheme
(`IsEffectiveCartier.exists_codimensionOnePoint_specializes_of_comap`). This applies to the inverse
image of an effective Cartier divisor along a morphism from an integral scheme whose generic point
does not map into the divisor
(`IsEffectiveCartier.exists_codimensionOnePoint_specializes_map_mem_support`).

## References

* [The Stacks Project, Tag 00KW](https://stacks.math.columbia.edu/tag/00KW):
  in the Noetherian case the dimension of a local ring drops by exactly one modulo a
  nonzerodivisor.
* [The Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ):
  the dimension of a local ring of a scheme is the codimension of its point.
* Adapted from QPainleve (Apache-2.0),
  [`EffectiveCartierDivisor/Dimension.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/Dimension.lean),
  the dimension comparison for effective Cartier divisors and its codimension-one points.
-/

public section

open AlgebraicGeometry Order

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {I : X.IdealSheafData}

/-- At each point of an effective Cartier divisor `V(I)`, the local ring of the divisor has
dimension at least one less than the ambient local ring. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_subscheme_add_one_le (hI : I.IsEffectiveCartier)
    (z : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk z) + 1 ≤
      ringKrullDim (X.presheaf.stalk (I.subschemeι z)) := by
  obtain ⟨a, ha, hIa⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι z)
  rw [← ringKrullDim_eq_of_ringEquiv (I.stalkQuotientStalkIdealEquiv z), hIa]
  exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors

/-- At a point of an effective Cartier divisor on a locally Noetherian scheme, the local
ring of the divisor has dimension exactly one less than the ambient local ring. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_subscheme_add_one [IsLocallyNoetherian X]
    (hI : I.IsEffectiveCartier) (z : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk z) + 1 =
      ringKrullDim (X.presheaf.stalk (I.subschemeι z)) := by
  have hz : I.subschemeι z ∈ I.support := by
    rw [← SetLike.mem_coe, ← I.range_subschemeι]
    exact Set.mem_range_self z
  obtain ⟨a, ha, hIa⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι z)
  have hmax := IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top _).mp hz)
  rw [← ringKrullDim_eq_of_ringEquiv (I.stalkQuotientStalkIdealEquiv z), hIa]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors
    (hmax (hIa ▸ Ideal.mem_span_singleton_self a))

/-- **An effective Cartier divisor has smaller dimension.** On a scheme of dimension at most
`d + 1`, the closed subscheme of an effective Cartier divisor has dimension at most `d`. This
includes the empty divisor. -/
theorem IsEffectiveCartier.topologicalKrullDim_subscheme_le (hI : I.IsEffectiveCartier) {d : ℕ}
    (hX : topologicalKrullDim X ≤ (d + 1 : ℕ)) : topologicalKrullDim I.subscheme ≤ d := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun z ↦ ?_
  have h := hI.ringKrullDim_stalk_subscheme_add_one_le z
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  refine (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp ?_
  rw [Nat.cast_one]
  exact h.trans ((TauCeti.coheight_le_topologicalKrullDim _).trans (by simpa using hX))

/-- Away from codimension one on a scheme of dimension at most one, an effective
Cartier divisor has unit stalk. -/
theorem IsEffectiveCartier.stalkIdeal_eq_top_of_coheight_ne_one
    (hI : I.IsEffectiveCartier) (hdim : topologicalKrullDim X ≤ 1)
    {x : X} (hx : coheight x ≠ 1) : I.stalkIdeal x = ⊤ := by
  apply hI.stalkIdeal_eq_top_of_coheight_eq_zero
  have hxle : coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans hdim
  exact Order.lt_one_iff.mp (lt_of_le_of_ne hxle hx)

/-- The support of an effective Cartier divisor on a scheme of dimension at most
one consists of codimension-one points. -/
theorem IsEffectiveCartier.coheight_eq_one_of_mem_support
    (hI : I.IsEffectiveCartier) (hdim : topologicalKrullDim X ≤ 1)
    {x : X} (hx : x ∈ I.support) : coheight x = 1 := by
  by_contra h
  exact (I.mem_support_iff_stalkIdeal_ne_top x).mp hx
    (hI.stalkIdeal_eq_top_of_coheight_ne_one hdim h)

/-- The points of an effective Cartier divisor on a scheme of dimension at most one
are closed. -/
theorem IsEffectiveCartier.isClosed_singleton_of_mem_support
    (hI : I.IsEffectiveCartier) (hdim : topologicalKrullDim X ≤ 1)
    {x : X} (hx : x ∈ I.support) : IsClosed {x} :=
  TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
    (fun y ↦ by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hdim)
    (hI.coheight_eq_one_of_mem_support hdim hx)

/-- **The components of an effective Cartier divisor have codimension one.** On a locally
Noetherian scheme, a point of an effective Cartier divisor with no proper generization in the
divisor, that is the generic point of one of its irreducible components, is a point of
codimension one of the ambient scheme. -/
theorem IsEffectiveCartier.coheight_subschemeι_of_isMax [IsLocallyNoetherian X]
    (hI : I.IsEffectiveCartier) {z : I.subscheme} (hz : IsMax z) :
    coheight (I.subschemeι z) = 1 := by
  have h := hI.ringKrullDim_stalk_subscheme_add_one z
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    coheight_eq_zero.mpr hz, WithBot.coe_zero, zero_add, ← WithBot.coe_one, WithBot.coe_inj] at h
  exact h.symm

/-- **Points of an effective Cartier divisor lie on its prime components.** On a locally
Noetherian scheme, a point lies on an effective Cartier divisor exactly when it is a
specialization of a codimension-one point lying on the divisor. -/
theorem IsEffectiveCartier.mem_support_iff_exists_codimensionOnePoint [IsLocallyNoetherian X]
    (hI : I.IsEffectiveCartier) {x : X} :
    x ∈ I.support ↔
      ∃ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint X, (p : X) ∈ I.support ∧ (p : X) ⤳ x := by
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp, hpx⟩ ↦ hpx.mem_closed I.support.isClosed hp⟩
  -- Take a generization of `x` that is maximal in the divisor, the generic point of a component.
  obtain ⟨z, hz, hzx, hmax⟩ := I.support.isClosed.exists_maximal_specializes hx
  obtain ⟨w, rfl⟩ : z ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  refine ⟨⟨I.subschemeι w, hI.coheight_subschemeι_of_isMax fun y hy ↦ ?_⟩, hz, hzx⟩
  have hyw : I.subschemeι y = I.subschemeι w := hmax _
    (I.range_subschemeι ▸ Set.mem_range_self y)
    ((Scheme.le_iff_specializes.mp hy).map I.subschemeι.continuous)
  exact (I.subschemeι.isClosedEmbedding.injective hyw).le

/-- Let `φ : Y ⟶ X` be a morphism from a locally Noetherian scheme such that the inverse image of
the closed subscheme `V(I)` is an effective Cartier divisor on `Y`. If `φ y` lies on `V(I)`, then so
does `φ w` for some codimension-one generization `w` of `y`. -/
theorem IsEffectiveCartier.exists_codimensionOnePoint_specializes_of_comap {Y : Scheme}
    [IsLocallyNoetherian Y] {φ : Y ⟶ X} (h : (I.comap φ).IsEffectiveCartier) {y : Y}
    (hy : φ y ∈ I.support) :
    ∃ w : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y, (w : Y) ⤳ y ∧ φ w ∈ I.support := by
  have hcomap (y' : Y) : y' ∈ (I.comap φ).support ↔ φ y' ∈ I.support := by
    rw [← SetLike.mem_coe, support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      SetLike.mem_coe]
  obtain ⟨w, hw, hwy⟩ :=
    h.mem_support_iff_exists_codimensionOnePoint.mp ((hcomap y).mpr hy)
  exact ⟨w, hwy, (hcomap w).mp hw⟩

/-- **Pulling back an effective Cartier divisor.** Let `φ : Y ⟶ X` be a morphism from a locally
Noetherian integral scheme whose generic point does not map into an effective Cartier divisor `I`.
If `φ y` lies on `I`, then so does `φ w` for some codimension-one generization `w` of `y`. -/
theorem IsEffectiveCartier.exists_codimensionOnePoint_specializes_map_mem_support
    (hI : I.IsEffectiveCartier) {Y : Scheme} [IsIntegral Y] [IsLocallyNoetherian Y] (φ : Y ⟶ X)
    {y : Y} (hy : φ y ∈ I.support) (hgen : φ (genericPoint Y) ∉ I.support) :
    ∃ w : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y, (w : Y) ⤳ y ∧ φ w ∈ I.support :=
  (hI.comap_of_isIntegral φ hgen).exists_codimensionOnePoint_specializes_of_comap hy

end AlgebraicGeometry.Scheme.IdealSheafData
