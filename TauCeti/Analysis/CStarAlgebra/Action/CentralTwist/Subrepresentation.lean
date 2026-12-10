/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Covariant
public import TauCeti.Analysis.CStarAlgebra.Representation.Compression
import Mathlib.Algebra.FreeAlgebra

/-!
# Twisted covariant subpairs and the size of their Hilbert spaces

Let `(π, U)` be a twisted covariant pair for a central multiplier cocycle `ω` of a point-norm
continuous action `α` of `G` on a possibly nonunital C⋆-algebra `A`, on a Hilbert space `H`, and
let `V : K → H` be a linear isometry from another Hilbert space whose range is invariant under every
`π(a)` and every `U_s`. The range is closed, so nondegeneracy of `π` makes it invariant under the
multiplier extension `π'` as well, and hence under `U_s* = π'(ω(s⁻¹, s)*) U_{s⁻¹}`. The
compressions `V† π(a) V` and `V† U_s V` therefore form a twisted covariant pair on `K`,
`CentralCovariantPair.restrict`: the compressed coefficient representation is nondegenerate, the
compressed `U_s` are unitary, and the projective law `U_s U_t = π'(ω(s, t)) U_{s * t}` survives
because the multiplier extension of the compression is the compression of `π'`. The isometry `V`
intertwines the restricted pair, and its integrated forms, with the original ones.

Every vector `ξ ∈ H` lies in such an invariant range with `K` in the universe `max u v`, where
`G : Type u` and `A : Type v`, whatever the universe of `H`,
`CentralCovariantPair.exists_isometry_mapsTo_mem_range`: the operators of the pair generate a
representation of the free algebra on `A ⊕ G`, and the closure of the orbit of `ξ` under it is
invariant and has a Hilbert basis indexed in that universe.

This is the universe control for the full twisted crossed product: twisted covariant pairs on
Hilbert spaces in the universe `max u v` already detect the norms of the integrated forms of all
twisted covariant pairs.

## Main definitions

* `TauCeti.CStarAction.CentralCovariantPair.restrict`: the compression of a twisted covariant pair
  to an invariant range of a linear isometry.

## Main statements

* `TauCeti.CStarAction.CentralCovariantPair.restrict_integratedOperator_apply`: the isometry
  intertwines the integrated forms.
* `TauCeti.CStarAction.CentralCovariantPair.exists_isometry_mapsTo_mem_range`: every vector lies in
  an invariant range of an isometry from a Hilbert space in the universe `max u v`.

## References

* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2, for the reduction of the universal
  norm to a set of cyclic representations of bounded size, in the untwisted case, whose
  construction in `TauCeti.Analysis.CStarAlgebra.Action.Covariant.Subrepresentation` this file
  adapts.
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace TauCeti.CStarAction.CentralCovariantPair

variable {G A H K : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {α : CStarAction G A} {ω : CentralCocycle α} {P : CentralCovariantPair H α ω}
  {V : K →ₗᵢ[ℂ] H}

variable (hπ : ∀ a, Set.MapsTo (P.pi a) (Set.range V) (Set.range V))
  (hU : ∀ s, Set.MapsTo (P.unitaryMap s : H →L[ℂ] H) (Set.range V) (Set.range V))

include hπ hU in
/-- A range invariant under the coefficient representation and the unitaries of a twisted covariant
pair is invariant under the adjoints of the unitaries, since
`U_s* = π'(ω(s⁻¹, s)*) U_{s⁻¹}`. -/
private theorem mapsTo_star_unitaryMap (s : G) :
    Set.MapsTo ⇑(star (P.unitaryMap s : H →L[ℂ] H)) (Set.range V) (Set.range V) := by
  have h := P.star_unitaryMap_inv s⁻¹
  rw [inv_inv] at h
  rw [h, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
  exact (NonUnitalStarAlgHom.mapsTo_multiplierExtension_range hπ P.nondegenerate _).comp (hU s⁻¹)

/-- The compression `V† U_s V` of the unitaries of a twisted covariant pair to an invariant
range. -/
private def restrictUnitary (s : G) : unitary (K →L[ℂ] K) :=
  ⟨(P.unitaryMap s : H →L[ℂ] H).compression V.toContinuousLinearMap,
    ContinuousLinearMap.compression_mem_unitary V (P.unitaryMap s).property (hU s)
      (mapsTo_star_unitaryMap hπ hU s)⟩

private theorem coe_restrictUnitary (s : G) :
    (restrictUnitary hπ hU s : K →L[ℂ] K) =
      (P.unitaryMap s : H →L[ℂ] H).compression V.toContinuousLinearMap :=
  (rfl)

/-- The twisted covariant pair on `K` obtained by compressing `(π, U)` along a linear isometry
`V : K → H` whose range is invariant under every `π(a)` and every `U_s`. -/
def restrict : CentralCovariantPair K α ω where
  pi := P.pi.compression V hπ
  nondegenerate := NonUnitalStarAlgHom.isNondegenerate_compression hπ P.nondegenerate
  unitaryMap := restrictUnitary hπ hU
  at_one := Subtype.ext <| by
    rw [coe_restrictUnitary, unitaryMap_one, Submonoid.coe_one, ContinuousLinearMap.compression_one,
      Submonoid.coe_one]
  strong_continuous ξ :=
    ((ContinuousLinearMap.adjoint V.toContinuousLinearMap).continuous.comp
      (P.strong_continuous (V ξ))).congr fun s => by
        rw [coe_restrictUnitary, ContinuousLinearMap.compression_apply,
          LinearIsometry.coe_toContinuousLinearMap, Function.comp_apply]
  covariance s a := by
    have hstar : star (restrictUnitary hπ hU s : K →L[ℂ] K) =
        (star (P.unitaryMap s : H →L[ℂ] H)).compression V.toContinuousLinearMap := by
      rw [coe_restrictUnitary, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_compression, ContinuousLinearMap.star_eq_adjoint]
    rw [hstar, coe_restrictUnitary, NonUnitalStarAlgHom.compression_apply,
      NonUnitalStarAlgHom.compression_apply, ← ContinuousLinearMap.compression_mul_of_mapsTo _ _
        (hπ a), ← ContinuousLinearMap.compression_mul_of_mapsTo _ _
        (mapsTo_star_unitaryMap hπ hU s), P.covariance]
  projective s t := by
    rw [coe_restrictUnitary, coe_restrictUnitary, coe_restrictUnitary,
      ← ContinuousLinearMap.compression_mul_of_mapsTo _ _ (hU t), P.projective,
      ContinuousLinearMap.compression_mul_of_mapsTo _ _ (hU (s * t)),
      NonUnitalStarAlgHom.multiplierExtension_compression hπ P.nondegenerate,
      StarAlgHom.compression_apply]

theorem restrict_pi : (P.restrict hπ hU).pi = P.pi.compression V hπ :=
  (rfl)

theorem coe_restrict_unitaryMap (s : G) :
    ((P.restrict hπ hU).unitaryMap s : K →L[ℂ] K) =
      (P.unitaryMap s : H →L[ℂ] H).compression V.toContinuousLinearMap :=
  (rfl)

/-- The isometry intertwines the restricted coefficient representation with the original one. -/
@[simp]
theorem restrict_pi_apply (a : A) (x : K) :
    V ((P.restrict hπ hU).pi a x) = P.pi a (V x) :=
  P.pi.apply_compression_apply V hπ a x

/-- The isometry intertwines the restricted unitaries with the original ones. -/
@[simp]
theorem restrict_unitaryMap_apply (s : G) (x : K) :
    V (((P.restrict hπ hU).unitaryMap s : K →L[ℂ] K) x) = (P.unitaryMap s : H →L[ℂ] H) (V x) := by
  rw [coe_restrict_unitaryMap, ContinuousLinearMap.compression_apply]
  exact V.apply_adjoint_apply_of_mem_range (hU s ⟨x, rfl⟩)

/-- The isometry intertwines the integrated forms of the restricted and the original twisted
covariant pairs. -/
@[simp]
theorem restrict_integratedOperator_apply [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C_c(G, A)) (x : K) :
    V ((P.restrict hπ hU).integratedOperator μ f x) = P.integratedOperator μ f (V x) := by
  rw [integratedOperator_apply, integratedOperator_apply, ← V.integral_comp_comm]
  simp only [restrict_pi_apply, restrict_unitaryMap_apply]

universe u v w

/-- Every vector of a twisted covariant pair lies in the range of a linear isometry from a Hilbert
space in the universe `max u v` whose range is invariant under the pair, where `G : Type u` and
`A : Type v`. -/
theorem exists_isometry_mapsTo_mem_range {G : Type u} {A : Type v} {H : Type w} [Group G]
    [TopologicalSpace G] [NonUnitalCStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {α : CStarAction G A} {ω : CentralCocycle α}
    (P : CentralCovariantPair H α ω) (ξ : H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : K →ₗᵢ[ℂ] H),
        (∀ a, Set.MapsTo (P.pi a) (Set.range V) (Set.range V)) ∧
        (∀ s, Set.MapsTo (P.unitaryMap s : H →L[ℂ] H) (Set.range V) (Set.range V)) ∧
        ξ ∈ Set.range V := by
  -- The operators of the pair generate a representation of the free algebra on `A ⊕ G`.
  let ρ : FreeAlgebra ℂ (A ⊕ G) →ₐ[ℂ] (H →L[ℂ] H) :=
    FreeAlgebra.lift ℂ (Sum.elim (fun a => P.pi a) fun s => (P.unitaryMap s : H →L[ℂ] H))
  obtain ⟨K, _, _, _, V, hV, hξ⟩ := ρ.exists_isometry_mapsTo_mem_range ξ
  exact ⟨K, inferInstance, inferInstance, inferInstance, V,
    fun a => by simpa [ρ] using hV (FreeAlgebra.ι ℂ (.inl a)),
    fun s => by simpa [ρ] using hV (FreeAlgebra.ι ℂ (.inr s)), hξ⟩

end TauCeti.CStarAction.CentralCovariantPair
