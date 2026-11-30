/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Sum
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Constant
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The first cohomology of a pullback along a constant map from `ℂℙ¹` vanishes

Let `V` be a vector bundle with finite-dimensional complex model fibre over a complex manifold `X`,
and let `u : ℂℙ¹ → X` be a constant holomorphic map. The pullback `u* V` is holomorphically
the sum `⨁ₗ 𝒪(0)` of copies of the trivial line bundle
(`Projectivization.exists_continuousLinearEquiv_pullback_twistSumCore_zero_of_forall_eq`), and
`H¹(ℂℙ¹, 𝒪(0)) = 0`, so the first Čech cohomology of the sheaf of holomorphic sections of `u* V`
vanishes (`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_of_forall_eq`).

For the tangent bundle of `X` this is the vanishing of `H¹(C, u* TX)` on a contracted component
`C ≅ ℂℙ¹` of a genus-zero stable map `u`, the component on which `u` is constant
(`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_forall_eq`).
Together with the vanishing along a line
(`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_map_tangentSpace`), this
gives `H¹ = 0` on each component of a genus-zero stable map in the class of a line of `ℂPⁿ`: the
one line component and the contracted ones. Passing from the components to the nodal curve itself
is not treated here.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, proof of Lemma 10 (`μ* T_X` is trivial on the contracted components).
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§12, 29.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Module TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {H : Type*} [TopologicalSpace H] {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- **`H¹(ℂℙ¹, u* V) = 0` for a constant map `u`.** Let `V` be a vector bundle with
finite-dimensional complex model fibre `F` over a complex manifold `X`, and `u : ℂℙ¹ → X` a
holomorphic map with constant value `c`. The first Čech cohomology of the sheaf of holomorphic
sections of the pullback `u* V` vanishes: `u* V ≅ ⨁ₗ 𝒪(0)` and `H¹(ℂℙ¹, 𝒪(0)) = 0`. -/
theorem isZero_holomorphicSectionCechCohomology_one_pullback_of_forall_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : ModelWithCorners ℂ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    (u : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); I, X⟯) {c : X} (hu : ∀ x, u x = c) :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) F
      ((u : ℙ ℂ (Fin 2 → ℂ) → X) *ᵖ V) 1) := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_pullback_twistSumCore_zero_of_forall_eq
    (F := F) (V := V) u hu
  exact (isZero_holomorphicSectionCechCohomology_one_twistSumCore_of_neg_one_le
    (k := (0 : Fin (finrank ℂ F) → ℤ)) fun _ ↦ by norm_num).of_iso
    ((Topology.cechCohomology (TopCat.of (ℙ ℂ (Fin 2 → ℂ))) (ModuleCat.{0} ℂ) 1).mapIso
      ((sheafToPresheaf _ _).mapIso (holomorphicSectionSheaf.isoOfLinearEquiv
        (fun x ↦ (e x).toLinearEquiv) he (contMDiff_bundle_symm e he))))

/-- **`H¹(ℂℙ¹, u* TX) = 0` for a constant map `u`.** For a constant holomorphic map `u : ℂℙ¹ → X`
into a complex manifold with finite-dimensional model, the first Čech cohomology of the sheaf of
holomorphic sections of the pullback `u* TX` of the tangent bundle vanishes. -/
theorem isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_forall_eq
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {I : ModelWithCorners ℂ E H} [IsManifold I 1 X]
    (u : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); I, X⟯) {c : X} (hu : ∀ x, u x = c) :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) E
      ((u : ℙ ℂ (Fin 2 → ℂ) → X) *ᵖ (TangentSpace I)) 1) :=
  isZero_holomorphicSectionCechCohomology_one_pullback_of_forall_eq u hu

end Projectivization
