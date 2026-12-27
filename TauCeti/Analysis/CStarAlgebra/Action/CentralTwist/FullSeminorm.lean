/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Integrated
public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Normed
import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Regular
import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Subrepresentation
import TauCeti.Analysis.CStarAlgebra.Representation.GNS
import TauCeti.Analysis.CStarAlgebra.Seminorm

/-!
# The full C⋆-seminorm of a central multiplier cocycle

Let `α` be a point-norm continuous action of a locally compact group `G : Type u` on a possibly
nonunital C⋆-algebra `A : Type v`, let `ω` be a normalized continuous central multiplier cocycle of
`α`, and let `μ` be a left Haar measure on `G`. The *full* (or *universal*) seminorm of `f` in the
cocycle-twisted convolution algebra `ω.ConvolutionAlgebra μ` on `C_c(G, A)` is

`‖f‖ᵤ = sup ‖(π ⋊ U)(f)‖`,

the supremum over all twisted covariant pairs `(π, U)` for `(α, ω)` of the norms of their
integrated forms. The full twisted crossed product `A ⋊_(α, ω) G` is the completion of the
convolution algebra for this seminorm.

To avoid quantifying over all universes, the supremum ranges over twisted covariant pairs on
Hilbert spaces in the universe `max u v`. This loses nothing: every vector of a twisted covariant
pair on a Hilbert space in any universe lies in an invariant subspace isometric to a Hilbert space
in the universe `max u v`, `CentralCovariantPair.exists_isometry_mapsTo_mem_range`. So the
integrated form of every twisted covariant pair, in any universe, is bounded by the full seminorm.

Every integrated form is bounded by the L¹ norm, so the supremum is finite and dominated by the L¹
norm. Since every integrated form is a ⋆-homomorphism into a C⋆-algebra of bounded operators, the
supremum is a submultiplicative, star-invariant seminorm satisfying the C⋆-identity
`‖f⋆ * f‖ᵤ = ‖f‖ᵤ * ‖f‖ᵤ`. Every C⋆-algebra has a faithful nondegenerate representation `ρ`, and
the integrated twisted regular pair induced by `ρ` is injective, so the full seminorm is a norm
whenever `μ` is inner regular for compact sets on sets of finite measure.

## Main definitions

* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.fullSeminorm`: the full C⋆-seminorm `‖·‖ᵤ`
  on the cocycle-twisted convolution algebra.

## Main statements

* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.norm_integratedStarAlgHom_le_fullSeminorm`:
  every integrated form, on a Hilbert space in any universe, is bounded by the full seminorm.
* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.fullSeminorm_le_iff`: the full seminorm is
  the least such bound.
* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.fullSeminorm_le_norm`: the full seminorm
  is bounded by the L¹ norm.
* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.fullSeminorm_mul_le`,
  `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.fullSeminorm_star` and
  `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.fullSeminorm_star_mul_self`: the full
  seminorm is a C⋆-seminorm.
* `TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.fullSeminorm_eq_zero_iff`: the full
  seminorm is definite.

## References

* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2 (the universal norm and the full
  crossed product in the untwisted case, whose construction in
  `TauCeti.Analysis.CStarAlgebra.Action.Covariant.FullSeminorm` this file follows).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra

universe u v w

variable {G : Type u} {A : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {α : CStarAction G A} {ω : CentralCocycle α} {μ : Measure G} [μ.IsHaarMeasure]

variable (ω μ) in
/-- The seminorms `f ↦ ‖(π ⋊ U)(f)‖` of the integrated forms of twisted covariant pairs on Hilbert
spaces in the universe `max u v`. -/
private def integratedSeminorms : Set (Seminorm ℂ (ω.ConvolutionAlgebra μ)) :=
  {p | ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (P : CentralCovariantPair H α ω),
      p = (normSeminorm ℂ (H →L[ℂ] H)).comp
        (P.integratedStarAlgHom μ : ω.ConvolutionAlgebra μ →ₗ[ℂ] (H →L[ℂ] H))}

private theorem bddAbove_integratedSeminorms : BddAbove (integratedSeminorms ω μ) :=
  ⟨normSeminorm ℂ _, by
    rintro _ ⟨H, _, _, _, P, rfl⟩ f
    exact P.norm_integratedStarAlgHom_le_norm μ f⟩

variable (ω μ) in
/-- The full C⋆-seminorm `‖f‖ᵤ = sup ‖(π ⋊ U)(f)‖` on the cocycle-twisted convolution algebra: the
supremum of the norms of the integrated forms of all twisted covariant pairs for `(α, ω)` on
Hilbert spaces in the universe `max u v`. Its completion is the full twisted crossed product
`A ⋊_(α, ω) G`. -/
def fullSeminorm : Seminorm ℂ (ω.ConvolutionAlgebra μ) :=
  sSup (integratedSeminorms ω μ)

/-- The full seminorm at `f` is the supremum of the norms at `f` of the integrated forms of twisted
covariant pairs on Hilbert spaces in the universe `max u v`. -/
theorem fullSeminorm_apply (f : ω.ConvolutionAlgebra μ) :
    fullSeminorm ω μ f =
      sSup {r | ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (P : CentralCovariantPair H α ω),
          ‖P.integratedStarAlgHom μ f‖ = r} := by
  rw [fullSeminorm, Seminorm.sSup_apply bddAbove_integratedSeminorms, iSup]
  congr 1
  ext r
  simp [integratedSeminorms]

/-- The integrated form of every twisted covariant pair, on a Hilbert space in any universe, is
bounded by the full seminorm. -/
theorem norm_integratedStarAlgHom_le_fullSeminorm {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : CentralCovariantPair H α ω)
    (f : ω.ConvolutionAlgebra μ) : ‖P.integratedStarAlgHom μ f‖ ≤ fullSeminorm ω μ f := by
  -- Each vector lies in an invariant subspace isometric to a Hilbert space in the universe
  -- `max u v`, on which the integrated form is one of those defining the full seminorm.
  refine (P.integratedStarAlgHom μ f).opNorm_le_bound (apply_nonneg _ f) fun ξ => ?_
  obtain ⟨K, _, _, _, V, hπ, hU, η, rfl⟩ := P.exists_isometry_mapsTo_mem_range ξ
  have hK : ‖(P.restrict hπ hU).integratedStarAlgHom μ f‖ ≤ fullSeminorm ω μ f :=
    le_csSup bddAbove_integratedSeminorms ⟨K, _, _, _, P.restrict hπ hU, rfl⟩ f
  rw [CentralCovariantPair.integratedStarAlgHom_apply] at hK ⊢
  rw [← CentralCovariantPair.restrict_integratedOperator_apply hπ hU, V.norm_map, V.norm_map]
  exact ((P.restrict hπ hU).integratedOperator μ f.ofConv).le_of_opNorm_le hK η

/-- The twisted covariant pair on a zero Hilbert space. -/
private def zeroPair (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Subsingleton H] : CentralCovariantPair H α ω where
  pi := 0
  nondegenerate := NonUnitalStarAlgHom.isNondegenerate_of_subsingleton_space 0
  unitaryMap _ := 1
  at_one := rfl
  strong_continuous _ := continuous_const
  covariance _ _ := Subsingleton.elim _ _
  projective _ _ := Subsingleton.elim _ _

/-- The full seminorm is the least bound for the integrated forms of twisted covariant pairs on
Hilbert spaces in the universe `max u v`. -/
theorem fullSeminorm_le_iff {f : ω.ConvolutionAlgebra μ} {c : ℝ} :
    fullSeminorm ω μ f ≤ c ↔
      ∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (P : CentralCovariantPair H α ω), ‖P.integratedStarAlgHom μ f‖ ≤ c :=
  ⟨fun h _ _ _ _ P => (norm_integratedStarAlgHom_le_fullSeminorm P f).trans h,
    fun h => by
      have hc : 0 ≤ c :=
        (norm_nonneg _).trans (h (EuclideanSpace ℂ PEmpty.{max u v + 1}) (zeroPair _))
      exact Seminorm.sSup_apply_le bddAbove_integratedSeminorms hc
        fun _ ⟨H, _, _, _, P, hp⟩ => hp ▸ h H P⟩

/-- The full seminorm is bounded by the L¹ norm. -/
theorem fullSeminorm_le_norm (f : ω.ConvolutionAlgebra μ) : fullSeminorm ω μ f ≤ ‖f‖ :=
  fullSeminorm_le_iff.2 fun _ _ _ _ P => P.norm_integratedStarAlgHom_le_norm μ f

/-- The full seminorm is submultiplicative for cocycle-twisted convolution. -/
theorem fullSeminorm_mul_le (f g : ω.ConvolutionAlgebra μ) :
    fullSeminorm ω μ (f * g) ≤ fullSeminorm ω μ f * fullSeminorm ω μ g :=
  Seminorm.sSup_mul_le bddAbove_integratedSeminorms (fun _ ⟨_, _, _, _, P, hp⟩ f g => by
    simpa [hp] using norm_mul_le (P.integratedStarAlgHom μ f) (P.integratedStarAlgHom μ g)) f g

/-- The full seminorm is invariant under the cocycle-twisted involution. -/
@[simp]
theorem fullSeminorm_star (f : ω.ConvolutionAlgebra μ) :
    fullSeminorm ω μ (star f) = fullSeminorm ω μ f :=
  Seminorm.sSup_star bddAbove_integratedSeminorms (fun _ ⟨_, _, _, _, P, hp⟩ f => by
    simp [hp, map_star]) f

/-- The full seminorm satisfies the C⋆-identity `‖f⋆ * f‖ᵤ = ‖f‖ᵤ * ‖f‖ᵤ`. -/
theorem fullSeminorm_star_mul_self (f : ω.ConvolutionAlgebra μ) :
    fullSeminorm ω μ (star f * f) = fullSeminorm ω μ f * fullSeminorm ω μ f :=
  Seminorm.sSup_star_mul_self bddAbove_integratedSeminorms (fun _ ⟨_, _, _, _, P, hp⟩ f => by
    simp [hp, CStarRing.norm_star_mul_self]) f

/-- If `μ` is inner regular for compact sets on sets of finite measure, the full seminorm is
definite: `‖f‖ᵤ = 0 ↔ f = 0`. -/
theorem fullSeminorm_eq_zero_iff [μ.InnerRegularCompactLTTop] {f : ω.ConvolutionAlgebra μ} :
    fullSeminorm ω μ f = 0 ↔ f = 0 := by
  -- The integrated twisted regular pair on `L²(G, H)` induced by a faithful nondegenerate
  -- representation of `A` on `H` is injective and bounded by the full seminorm.
  refine ⟨fun hf => ext ?_, fun hf => hf ▸ map_zero _⟩
  obtain ⟨H, _, _, _, ρ, hρi, hρ⟩ :=
    TauCeti.CStarAlgebra.exists_faithful_nondegenerate_representation A
  refine CentralCovariantPair.injective_integratedOperator_regular (α := α) (ω := ω) (hρ := hρ)
    (μ := μ) hρi ?_
  rw [ofConv_zero, map_zero, ← CentralCovariantPair.integratedStarAlgHom_apply,
    ← norm_le_zero_iff, ← hf]
  exact norm_integratedStarAlgHom_le_fullSeminorm (CentralCovariantPair.regular α ω ρ hρ μ) f

end TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra
