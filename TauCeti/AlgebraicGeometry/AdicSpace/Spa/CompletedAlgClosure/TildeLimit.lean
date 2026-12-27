/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.CompletedAlgClosure
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.FiniteSubextension

/-!
# The geometric point as a tilde-limit of finite separable extensions

Let `K` be a complete nontrivially normed ultrametric field, `Kˢ` its separable closure inside
`SpectralAlgClosure K` and `C = CompletedAlgClosure K` its completed algebraic closure. The
inclusion `Kˢ ⊆ C` makes `Spa(C, C°)` a cone over the adic spectra `Spa(E, E°)` of the finite
subextensions `E` of `Kˢ/K` (`TauCeti.AdicSpace.finiteSubextensionSpaCone`), lying over
`Spa(K, K°)`.

This cone is a tilde-limit in Huber's sense, `Spa(C, C°) ∼ lim_E Spa(E, E°)`, by the general
criterion `TauCeti.AdicSpace.isTildeLimit_finiteSubextensionSpaCone`, since `Kˢ` is dense in `C`
also when `K` is imperfect (`TauCeti.CompletedAlgClosure.denseRange_separableClosure`).

On the integral side, the integer rings of the finite subextensions have colimit the integers
of `Kˢ`, whose completion is the integer ring of `C`, with finite-stage detection of principal
ideals (`TauCeti.CompletedAlgClosure.separableClosurePowerBoundedCompletionEquiv`,
`TauCeti.CompletedAlgClosure.comap_span_singleton_finiteSubextensionPowerBoundedHom`).

## Main definitions

* `TauCeti.CompletedAlgClosure.separableClosureSpaCone`: the cone from `Spa(C, C°)` over the
  adic spectra of the finite subextensions of `Kˢ/K`.

## Main results

* `TauCeti.CompletedAlgClosure.isTildeLimit_separableClosureSpaCone`:
  `Spa(C, C°) ∼ lim_E Spa(E, E°)`.
* `TauCeti.CompletedAlgClosure.separableClosureSpaCone_π_app_comp_normedFieldMap`: the cone
  lies over `Spa(K, K°)`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Definition 2.4.2.
* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*,
  Documenta Math. 1 (1996), §3.6.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite UniformSpace

namespace TauCeti.CompletedAlgClosure

open TauCeti.AdicSpace
open TauCeti.IntermediateField (FiniteSubextension)

universe u

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The cone from `Spa(C, C°)` over the adic spectra of the finite subextensions of `Kˢ/K`,
induced by the inclusion `Kˢ ⊆ SpectralAlgClosure K ⊆ C`. It is reducible, like
`TauCeti.AdicSpace.finiteSubextensionSpaCone`, so that its projections are maps of adic spectra
of fields. -/
abbrev separableClosureSpaCone :
    Cone (finiteSubextensionSpaDiagram K (separableClosure K (SpectralAlgClosure K))) :=
  finiteSubextensionSpaCone K
    (Completion.coeRingHom.comp (separableClosure K (SpectralAlgClosure K)).val.toRingHom)
    (Completion.continuous_coe _ |>.comp continuous_subtypeVal)

/-- The cone lies over `Spa(K, K°)`: each projection `Spa(C, C°) ⟶ Spa(E, E°)`, followed by the
structure map of `E`, is the structure map `adicPoint K` of `C`. -/
@[reassoc]
theorem separableClosureSpaCone_π_app_comp_normedFieldMap
    (E : (FiniteSubextension K (separableClosure K (SpectralAlgClosure K)))ᵒᵖ) :
    (separableClosureSpaCone K).π.app E ≫ normedFieldMap K E.unop.val = adicPoint K := by
  rw [normedFieldMap_eq_comapOfNormedField, adicPoint, normedFieldMap_eq_comapOfNormedField,
    finiteSubextensionSpaCone_π_app]
  exact (comapOfNormedField_comp _ _ _ _ _ _ fun _ ↦ by
    simp [UniformSpace.Completion.algebraMap_def]).symm

/-- **The geometric point is a tilde-limit of finite separable extensions.** For a complete
nontrivially normed ultrametric field `K`, `Spa(C, C°) ∼ lim_E Spa(E, E°)` over the finite
subextensions `E` of `Kˢ/K`, in any characteristic. -/
theorem isTildeLimit_separableClosureSpaCone : IsTildeLimit (separableClosureSpaCone K) :=
  isTildeLimit_finiteSubextensionSpaCone K _ _ (denseRange_separableClosure K)

end TauCeti.CompletedAlgClosure
