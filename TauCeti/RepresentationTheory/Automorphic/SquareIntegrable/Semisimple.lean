/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.JointModule.FixedType
public import TauCeti.RepresentationTheory.Automorphic.SquareIntegrable.Petersson
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.InvariantForm

/-!
# Spaces of square-integrable automorphic forms are semisimple

Let `U` be a space of smooth functions of finite level on `G × D` that transform by a unitary
character `χ` under a subgroup `Δ` and are square integrable over `Δ \ (G × D)` with all their
derivatives. Suppose that `U` is stable under the Lie algebra of `G`, a maximal compact subgroup `K`
and the group `D` of finite adelic points. If the measure on the quotient is invariant under right
translation, then the Petersson form is an invariant positive definite form on `U`. So `U` is
semisimple as soon as its vectors are finite under the centre of the enveloping algebra and its
fixed types are finite: every stable subspace is complemented by its orthogonal.

This applies to the automorphic forms with character `χ` if the quotient is compact. For cusp forms
the square integrability follows from rapid decay; for `GLₙ` over `ℚ` it is
`TauCeti.AdelicGL.mem_smoothSquareIntegrable_of_mem_cuspForms`.

## Main definitions

* `TauCeti.adelicSmoothFunctions.toSmoothSquareIntegrable`: the inclusion of `U` in
  `smoothSquareIntegrable I χ ν`.

## Main results

* `TauCeti.adelicSmoothFunctions.isInvariantSesqForm_peterssonForm_toSmoothSquareIntegrable`: the
  Petersson form is invariant under the joint action on `U`.
* `TauCeti.adelicSmoothFunctions.isSemisimple_submodule_kFiniteAction`: the semisimplicity of `U`.
* `TauCeti.adelicSmoothFunctions.isSemisimple_automorphicForms_inf_leftEquivariant_of_compactSpace`:
  automorphic forms with a unitary character on a compact quotient are semisimple.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.4–4.6.
-/

public section

noncomputable section

open MeasureTheory MulAction
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

open GKModule GKModule.CommutingAction _root_.TauCeti.UniversalEnvelopingAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {K : Subgroup G} {Δ : Subgroup (G × D)} {χ : Δ →* Circle}
  [MeasurableSpace (orbitRel.Quotient Δ (G × D))] [BorelSpace (orbitRel.Quotient Δ (G × D))]
  {ν : Measure (orbitRel.Quotient Δ (G × D))}

/-! ### The Petersson form on a joint module -/

section Form

variable [IsTopologicalGroup D] {U : GKSubmodule (kFiniteModule I D K.subtype)}

/-- The inclusion of a module of square-integrable functions in `smoothSquareIntegrable I χ ν`. -/
def toSmoothSquareIntegrable (hL : ∀ f ∈ U, f.val ∈ smoothSquareIntegrable I χ ν) :
    U.toLieSubmodule →ₗ[ℂ] smoothSquareIntegrable I χ ν :=
  (realization U).toLinearMap.codRestrict _ fun f ↦ by simpa using hL f.val f.property

variable {hL : ∀ f ∈ U, f.val ∈ smoothSquareIntegrable I χ ν}

/-- As a function, the image of `f` in `smoothSquareIntegrable I χ ν` is `f`. -/
@[simp]
theorem coe_toSmoothSquareIntegrable (f : U.toLieSubmodule) :
    (toSmoothSquareIntegrable hL f).val = f.val.val := by
  simp [toSmoothSquareIntegrable]

/-- The inclusion in `smoothSquareIntegrable I χ ν` is injective. -/
theorem toSmoothSquareIntegrable_injective :
    Function.Injective (toSmoothSquareIntegrable hL) := fun f g h ↦
  Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))

/-- The inclusion in `smoothSquareIntegrable I χ ν` commutes with the action of the Lie algebra. -/
@[simp]
theorem toSmoothSquareIntegrable_lie (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : U.toLieSubmodule) :
    toSmoothSquareIntegrable hL ⁅X, f⁆ = ⁅X, toSmoothSquareIntegrable hL f⁆ :=
  Subtype.ext (by simp [← lie_eq_derivedAction])

variable [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Δ (G × D)) ν]

/-- The inclusion in `smoothSquareIntegrable I χ ν` carries the action of `K` to right
translation. -/
@[simp]
theorem toSmoothSquareIntegrable_submodule_ρ (k : K) (f : U.toLieSubmodule) :
    toSmoothSquareIntegrable hL (((kFiniteModule I D K.subtype).submodule U).ρ k f) =
      smoothSquareIntegrableRepresentation I χ ν (k, 1) (toSmoothSquareIntegrable hL f) :=
  Subtype.ext (by simp)

/-- The inclusion in `smoothSquareIntegrable I χ ν` carries the action of the finite adelic points
to right translation. -/
@[simp]
theorem toSmoothSquareIntegrable_submodule_kFiniteAction_ρ
    (hU : (kFiniteAction I D K.subtype).IsStable U) (t : D) (f : U.toLieSubmodule) :
    toSmoothSquareIntegrable hL (((kFiniteAction I D K.subtype).submodule U hU).ρ t f) =
      smoothSquareIntegrableRepresentation I χ ν (1, t) (toSmoothSquareIntegrable hL f) :=
  Subtype.ext (by simp)

/-- **The Petersson form is invariant under the joint action** of the Lie algebra, of `K` and of the
finite adelic points on a stable space of square-integrable functions, if the measure on the
quotient is invariant under right translation. -/
theorem isInvariantSesqForm_peterssonForm_toSmoothSquareIntegrable
    (hU : (kFiniteAction I D K.subtype).IsStable U) :
    ((kFiniteAction I D K.subtype).submodule U hU).IsInvariantSesqForm
      (((peterssonForm I χ ν).comp (toSmoothSquareIntegrable hL)).compl₂
        (toSmoothSquareIntegrable hL)) where
  isInvariantSesqForm_gkModule_ρ := Representation.isInvariantSesqForm_iff.2 fun k f f' ↦ by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, toSmoothSquareIntegrable_submodule_ρ]
    exact isInvariantSesqForm_peterssonForm.apply _ _ _
  isInvariantSesqForm_action_ρ := Representation.isInvariantSesqForm_iff.2 fun t f f' ↦ by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      toSmoothSquareIntegrable_submodule_kFiniteAction_ρ]
    exact isInvariantSesqForm_peterssonForm.apply _ _ _
  apply_one_tmul_lie X f f' := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, toSmoothSquareIntegrable_lie]
    exact peterssonForm_lie_one_tmul_left X _ _

end Form

/-! ### Semisimplicity -/

variable [NonarchimedeanGroup D] [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Δ (G × D)) ν]
  [ν.IsOpenPosMeasure]

/-- **Spaces of square-integrable automorphic forms are semisimple.** Let `U` be a stable space of
functions that are square integrable with all their derivatives and finite under the centre of the
enveloping algebra, and suppose that its fixed types are finite. Then every stable subspace of `U`
has a stable complement. -/
theorem isSemisimple_submodule_kFiniteAction [WeaklyLocallyCompactSpace D]
    {U : GKSubmodule (kFiniteModule I D K.subtype)}
    (hU : (kFiniteAction I D K.subtype).IsStable U)
    (hL : ∀ f ∈ U, f.val ∈ smoothSquareIntegrable I χ ν)
    (hZ : ∀ f ∈ U, IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f.val)
    (hfin : ((kFiniteAction I D K.subtype).submodule U hU).HasFiniteFixedTypes) :
    ((kFiniteAction I D K.subtype).submodule U hU).IsSemisimple := by
  have : ((kFiniteAction I D K.subtype).submodule U hU).ρ.IsSmooth :=
    (isSubquotientOf_submodule (kFiniteAction I D K.subtype) U hU).isSmooth
  have := LinearMap.IsPosDef.comp_compl₂ (peterssonForm I χ ν)
    (toSmoothSquareIntegrable_injective (hL := hL))
  exact (isInvariantSesqForm_peterssonForm_toSmoothSquareIntegrable (hL := hL) hU).isSemisimple hfin
    fun f ↦ .of_injective (f := realization U) (by simpa using hZ f.val f.property)
      (realization_injective U)

/-- **Automorphic forms with a unitary character on a compact quotient are semisimple.** Let `χ` be
a unitary character of a subgroup `Δ` such that the quotient of `G × D` by `Δ` is compact and has a
finite right invariant measure that is positive on nonempty open sets. Then the automorphic forms
for `Γ` that transform by `χ` under `Δ` are a semisimple module for the joint action. In the
application `Δ` is generated by `Γ` and the split component of the centre. -/
theorem isSemisimple_automorphicForms_inf_leftEquivariant_of_compactSpace [LocallyCompactSpace D]
    [CompactSpace (orbitRel.Quotient Δ (G × D))] [IsFiniteMeasure ν]
    {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)}
    (hK : ∃ C : Lie.ReductiveCartanDatum I G, C.fixedSubgroup = K) :
    ((kFiniteAction I D K.subtype).submodule
      (automorphicFormsGKSubmodule hK H Γ ⊓
        leftEquivariantGKSubmodule K.subtype (Circle.toUnits.comp χ))
      (isStable_automorphicFormsGKSubmodule.inf
        isStable_leftEquivariantGKSubmodule)).IsSemisimple := by
  have hf {f : kFiniteFunctions I D K.subtype} (h : f ∈ automorphicFormsGKSubmodule hK H Γ ⊓
      leftEquivariantGKSubmodule K.subtype (Circle.toUnits.comp χ)) :=
    (GKSubmodule.mem_inf.1 h).imp mem_automorphicFormsGKSubmodule.1
      mem_leftEquivariantGKSubmodule.1
  refine isSemisimple_submodule_kFiniteAction (χ := χ) (ν := ν) _
    (fun f h ↦ ?_) (fun f h ↦ (hf h).1.centerFinite) ?_
  · rw [smoothSquareIntegrable_eq_leftEquivariant]
    exact (hf h).2
  · exact hasFiniteFixedTypes_of_compactSpace hK _ (fun f h ↦ (hf h).1) fun f h ↦ (hf h).2

end TauCeti.adelicSmoothFunctions
