/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Covariant
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Analysis.CStarAlgebra.Representation.Compression
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Small
import TauCeti.Topology.Sequences.Small

/-!
# Subrepresentations of central twisted covariant pairs

A closed subspace invariant for the coefficient representation and all the projective unitaries
carries a twisted covariant pair by restriction. Invariance under the adjoints follows from
nondegeneracy and the projective inverse formula.

The closed span of the vectors `π(a) U_s ξ` contains `ξ` and carries such a subrepresentation.
Its Hilbert space can be taken in the universe of `G × A`. This controls the universe of
representations needed to compute the full twisted crossed-product norm.

The restriction and universe arguments are the twisted counterparts of
`CovariantRepresentation.restrict` and `CovariantRepresentation.exists_isometry_mapsTo_mem_range`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped CompactlySupported MultiplierAlgebra CStarAlgebra

namespace TauCeti.CStarAction.CentralCovariantPair

variable {G A H K : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {α : CStarAction G A} {ω : CentralCocycle α}
  {P : CentralCovariantPair H α ω} {V : K →ₗᵢ[ℂ] H}

variable (hπ : ∀ a, Set.MapsTo (P.pi a) (Set.range V) (Set.range V))
  (hU : ∀ s, Set.MapsTo (P.unitaryMap s : H →L[ℂ] H) (Set.range V) (Set.range V))

private theorem isNondegenerate_compression :
    (P.pi.compression V hπ).IsNondegenerate := by
  refine NonUnitalStarAlgHom.isNondegenerate_iff_forall_apply_eq_zero.2 fun x hx ↦
    V.injective (by
      rw [map_zero]
      refine NonUnitalStarAlgHom.isNondegenerate_iff_forall_apply_eq_zero.1
        P.nondegenerate (V x) fun a ↦ ?_
      rw [← P.pi.apply_compression_apply V hπ, hx a, map_zero])

private theorem apply_multiplierExtension_compression_apply (m : 𝓜(ℂ, A)) (x : K) :
    V ((P.pi.compression V hπ).multiplierExtension (isNondegenerate_compression hπ) m x) =
      P.pi.multiplierExtension P.nondegenerate m (V x) := by
  let π := P.pi.compression V hπ
  have hπn : π.IsNondegenerate := isNondegenerate_compression hπ
  have heq : V.toContinuousLinearMap ∘L π.multiplierExtension hπn m =
      P.pi.multiplierExtension P.nondegenerate m ∘L V.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on
      (NonUnitalStarAlgHom.isNondegenerate_iff_dense.1 hπn) fun _ hx ↦ ?_
    obtain ⟨a, y, rfl⟩ := Set.mem_iUnion.1 hx
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      NonUnitalStarAlgHom.multiplierExtension_apply_apply,
      π, NonUnitalStarAlgHom.apply_compression_apply]
  exact congr($heq x)

include hπ hU in
private theorem mapsTo_star_unitaryMap (s : G) :
    Set.MapsTo (⇑(star (P.unitaryMap s : H →L[ℂ] H))) (Set.range V) (Set.range V) := by
  have hs := P.star_unitaryMap_inv s⁻¹
  rw [inv_inv] at hs
  rw [hs]
  intro _ hx
  obtain ⟨y, hy⟩ := hU s⁻¹ hx
  rw [mul_apply_eq_comp, ← hy,
    ← apply_multiplierExtension_compression_apply hπ]
  exact Set.mem_range_self _

private def restrictUnitary (s : G) : unitary (K →L[ℂ] K) :=
  ⟨(P.unitaryMap s : H →L[ℂ] H).compression V.toContinuousLinearMap, by
    have hstar : star ((P.unitaryMap s : H →L[ℂ] H).compression V.toContinuousLinearMap) =
        (star (P.unitaryMap s : H →L[ℂ] H)).compression V.toContinuousLinearMap := by
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_compression]
    have hmem (x : K) := hU s (Set.mem_range_self x)
    have hmemStar (x : K) := mapsTo_star_unitaryMap hπ hU s (Set.mem_range_self x)
    constructor <;> ext x <;> apply V.injective <;>
      simp only [hstar, mul_apply_eq_comp, one_apply_eq_self, ContinuousLinearMap.compression_apply,
        LinearIsometry.coe_toContinuousLinearMap, V.apply_adjoint_apply_of_mem_range (hmem _),
        V.apply_adjoint_apply_of_mem_range (hmemStar _)]
    · have hu := DFunLike.congr_fun (Unitary.coe_star_mul_self (P.unitaryMap s)) (V x)
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hu
      rw [hu]
      exact V.apply_adjoint_apply_of_mem_range (Set.mem_range_self x)
    · have hu := DFunLike.congr_fun
        (Unitary.mul_star_self_of_mem (P.unitaryMap s).property) (V x)
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hu
      rw [hu]
      exact V.apply_adjoint_apply_of_mem_range (Set.mem_range_self x)⟩

private theorem apply_restrictUnitary (s : G) (x : K) :
    V ((restrictUnitary hπ hU s : K →L[ℂ] K) x) = (P.unitaryMap s : H →L[ℂ] H) (V x) :=
  (congrArg V (ContinuousLinearMap.compression_apply _ _ x)).trans
    (V.apply_adjoint_apply_of_mem_range (hU s (Set.mem_range_self x)))

/-- Restrict a central twisted covariant pair along a linear isometry whose closed range is
invariant under the coefficient representation and the projective unitary family. -/
def restrict : CentralCovariantPair K α ω where
  pi := P.pi.compression V hπ
  nondegenerate := isNondegenerate_compression hπ
  unitaryMap := restrictUnitary hπ hU
  at_one := by
    apply Subtype.ext
    ext x
    apply V.injective
    simp [apply_restrictUnitary]
  strong_continuous x :=
    V.isometry.isEmbedding.continuous_iff.2 <| by
      simpa only [Function.comp_def, apply_restrictUnitary] using P.strong_continuous (V x)
  covariance s a := by
    have h : (restrictUnitary hπ hU s : K →L[ℂ] K) * P.pi.compression V hπ a =
        P.pi.compression V hπ (α s a) * (restrictUnitary hπ hU s : K →L[ℂ] K) := by
      ext x
      apply V.injective
      simp only [mul_apply_eq_comp, apply_restrictUnitary,
        NonUnitalStarAlgHom.apply_compression_apply, P.unitaryMap_apply_pi_apply]
    rw [h, mul_assoc, Unitary.mul_star_self_of_mem (restrictUnitary hπ hU s).property, mul_one]
  projective s t := by
    ext x
    apply V.injective
    simp only [mul_apply_eq_comp, apply_restrictUnitary,
      apply_multiplierExtension_compression_apply]
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (P.projective s t) (V x)

/-- The isometry intertwines the restricted coefficient representation. -/
@[simp]
theorem restrict_pi_apply (a : A) (x : K) :
    V ((restrict hπ hU).pi a x) = P.pi a (V x) :=
  P.pi.apply_compression_apply V hπ a x

/-- The isometry intertwines the restricted projective unitaries. -/
@[simp]
theorem restrict_unitaryMap_apply (s : G) (x : K) :
    V (((restrict hπ hU).unitaryMap s : K →L[ℂ] K) x) = (P.unitaryMap s : H →L[ℂ] H) (V x) :=
  apply_restrictUnitary hπ hU s x

/-- The isometry intertwines the integrated forms of the restricted and original pairs. -/
theorem restrict_integratedOperator_apply [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C_c(G, A)) (x : K) :
    V ((restrict hπ hU).integratedOperator μ f x) = P.integratedOperator μ f (V x) := by
  rw [integratedOperator_apply, integratedOperator_apply, ← LinearIsometry.integral_comp_comm]
  exact integral_congr_ae (.of_forall fun s ↦ by simp)

universe u v w

/-- Each vector of a central twisted covariant pair lies in the range of a linear isometry from
a Hilbert space in the universe of `G × A`, invariant under the coefficient representation and
the projective unitary family. -/
theorem exists_isometry_mapsTo_mem_range {G : Type u} {A : Type v} {H : Type w}
    [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α : CStarAction G A} {ω : CentralCocycle α} (P : CentralCovariantPair H α ω) (ξ : H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : K →ₗᵢ[ℂ] H),
        (∀ a, Set.MapsTo (P.pi a) (Set.range V) (Set.range V)) ∧
        (∀ s, Set.MapsTo (P.unitaryMap s : H →L[ℂ] H) (Set.range V) (Set.range V)) ∧
        ξ ∈ Set.range V := by
  let v : A × G → H := fun (a, s) ↦ P.pi a ((P.unitaryMap s : H →L[ℂ] H) ξ)
  let S := Submodule.span ℂ (Set.range v)
  let W := S.topologicalClosure
  have invariant {T : H →L[ℂ] H} (hT : Set.MapsTo T (Set.range v) (Set.range v)) :
      Set.MapsTo T W W := by
    have hS : S.map T.toLinearMap ≤ S := by
      rw [Submodule.map_span]
      exact Submodule.span_mono hT.image_subset
    have hs : Set.MapsTo (⇑T) (S : Set H) (S : Set H) := fun x hx ↦ hS ⟨x, hx, rfl⟩
    simpa only [W, Submodule.topologicalClosure_coe] using hs.closure T.continuous
  have : Small.{max u v} (Set.range v) := small_range v
  have : Small.{max u v} S := Submodule.small_span _
  have : Small.{max u v} (W : Set H) := Set.small_closure (S : Set H)
  obtain ⟨L, _, _, _, V, hV⟩ := W.exists_linearIsometry_range_eq
  refine ⟨L, inferInstance, inferInstance, inferInstance, V, fun a ↦ ?_, fun s ↦ ?_, ?_⟩
  all_goals rw [hV]
  · refine invariant (T := P.pi a) ?_
    rintro _ ⟨⟨b, t⟩, rfl⟩
    exact ⟨(a * b, t), by simp [v, map_mul, mul_apply_eq_comp]⟩
  · refine invariant (T := (P.unitaryMap s : H →L[ℂ] H)) ?_
    rintro _ ⟨⟨b, t⟩, rfl⟩
    refine ⟨((ω.value s t : 𝓜(ℂ, A)).snd (α s b), s * t), ?_⟩
    have h := congr($(P.projective s t) ξ)
    simp only [mul_apply_eq_comp] at h
    simp only [v, P.unitaryMap_apply_pi_apply, h]
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun
      (P.pi.mul_multiplierExtension_eq_snd P.nondegenerate (ω.value s t) (α s b)).symm
      ((P.unitaryMap (s * t) : H →L[ℂ] H) ξ)
  · let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    have hl := CStarAlgebra.increasingApproximateUnit A
    have := hl.neBot
    have h := (NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
      hl.tendsto_mul_right).1 P.nondegenerate ξ
    exact mem_closure_of_tendsto h (.of_forall fun a ↦ Submodule.subset_span
      ⟨(a, 1), by simp [v]⟩)

end TauCeti.CStarAction.CentralCovariantPair
