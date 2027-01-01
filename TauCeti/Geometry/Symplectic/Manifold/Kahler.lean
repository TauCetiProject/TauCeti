/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The Kähler condition on the real carrier

A smooth real two-form `ω` on a manifold is **Kähler** for a smooth almost complex structure `J`
when `ω` is closed, `ω` is compatible with `J` (invariant under `J` and positive on complex lines,
`TauCeti.SmoothTwoForm.Compatible`), and the Nijenhuis tensor of `J` vanishes. On a manifold
without boundary (`BoundarylessManifold I M`), the Newlander–Nirenberg theorem says that the last
condition makes `J` come from a complex atlas; the first two then say that the Hermitian metric
`g(u, v) = ω(u, J v)` of that complex structure has a closed fundamental form `ω`. The predicate
itself does not assume boundarylessness, and without it there need be no complex atlas: the
closed half-plane with its standard form and complex structure satisfies all three conditions,
but a boundary point has no neighbourhood homeomorphic to an open subset of `ℂ`. The predicate
is stated on the real carrier `SmoothTwoForm I M` with `TauCeti.SmoothForm.IsClosed`,
`TauCeti.SmoothTwoForm.Compatible` and `TauCeti.SmoothAlmostComplexStructure.nijenhuis`.

## Main declarations

* `TauCeti.SmoothTwoForm.IsKahler`: the Kähler condition on a two-form and an almost complex
  structure.
* `TauCeti.SmoothTwoForm.isKahler_iff`: it is the conjunction of the three conditions.
* `TauCeti.SmoothTwoForm.IsKahler.isSymplectic`: a Kähler form is symplectic.
* `TauCeti.SmoothTwoForm.isKahler_ofComplexManifold_iff`: on a complex manifold, a two-form is
  Kähler for the almost complex structure of the manifold exactly when it is closed and
  compatible, since that structure is integrable.
* `TauCeti.SmoothTwoForm.IsKahler.pullback`: Kähler pairs pull back along diffeomorphisms, possibly
  between manifolds with different models.
* `TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`: the pullback of a Kähler form
  along a holomorphic immersion of complex manifolds, in particular its restriction to a complex
  submanifold, is Kähler.
* `TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold_of_injective_mfderiv`: the same with
  injectivity assumed for the complex instead of the real derivative.
* `TauCeti.SymplecticForm.isKahler_constSmooth_iff`: a constant pair on a vector space is Kähler
  exactly when the underlying linear pair is compatible.
* `TauCeti.isKahler_constSmooth_stdSymplecticForm_product`: the flat Kähler structure
  `(ω₀, J₀)` on `W × W`, in particular on `ℝ²ⁿ = ℂⁿ`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Section 2.2.
-/

public section

open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- The **Kähler condition** on the real carrier: a closed real two-form compatible with a smooth
almost complex structure (invariant and positive on complex lines) whose Nijenhuis tensor
vanishes. When `M` has no boundary (`BoundarylessManifold I M`), the Newlander–Nirenberg theorem
makes `J` the almost complex structure of a complex manifold, on which the condition says that
`g(u, v) = ω(u, J v)` is a Kähler metric. Boundarylessness is not part of the predicate: on the
closed half-plane the standard form and complex structure satisfy all three conditions, but a
boundary point has no neighbourhood homeomorphic to an open subset of `ℂ`. -/
structure IsKahler (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop where
  /-- A Kähler form is closed. -/
  isClosed : form.IsClosed
  /-- A Kähler form is compatible with the almost complex structure. -/
  compatible : form.Compatible J
  /-- The almost complex structure of a Kähler pair is integrable: its Nijenhuis tensor vanishes. -/
  nijenhuis_eq_zero : J.nijenhuis = 0

/-- The Kähler condition is the conjunction of closedness, compatibility, and vanishing of the
Nijenhuis tensor. -/
theorem isKahler_iff :
    form.IsKahler J ↔ form.IsClosed ∧ form.Compatible J ∧ J.nijenhuis = 0 :=
  ⟨fun h ↦ ⟨h.isClosed, h.compatible, h.nijenhuis_eq_zero⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A Kähler form is fiberwise nondegenerate. -/
theorem IsKahler.isNondegenerate (h : form.IsKahler J) : form.IsNondegenerate :=
  h.compatible.isNondegenerate

/-- **A Kähler form is symplectic.** -/
theorem IsKahler.isSymplectic (h : form.IsKahler J) : form.IsSymplectic :=
  ⟨h.isClosed, h.isNondegenerate⟩

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {σ : SmoothTwoForm I' N} {K : SmoothAlmostComplexStructure I' N}

/-- **Kähler pairs pull back along diffeomorphisms**: if `(σ, K)` is a Kähler pair on `N` and
`h : M ≃ₘ N` is a diffeomorphism, then `(h^* σ, h^* K)` is a Kähler pair on `M`. -/
theorem IsKahler.pullback (hσ : σ.IsKahler K) (h : M ≃ₘ⟮I, I'⟯ N) :
    IsKahler (SmoothForm.mpullback h h.contMDiff σ) (K.pullback h) :=
  ⟨hσ.isClosed.mpullback h h.contMDiff, hσ.compatible.pullback h,
    (SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero_iff h K).2 hσ.nijenhuis_eq_zero⟩

end SmoothTwoForm

namespace SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M}

/-- On a complex manifold, whose almost complex structure is integrable, a real two-form is Kähler
exactly when it is closed and compatible with multiplication by `i`. -/
theorem isKahler_ofComplexManifold_iff :
    form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M) ↔
      form.IsClosed ∧ form.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
  rw [isKahler_iff, SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold, and_iff_left rfl]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {u : M' → M}

/-- **Kähler forms pull back along holomorphic immersions.** If `form` is a Kähler form on the
complex manifold `M` and `u : M' → M` is a holomorphic map of complex manifolds whose real
derivative is injective at every point, then `u^* form` is a Kähler form on `M'`. In particular the
restriction of a Kähler form to a complex submanifold is Kähler. -/
theorem IsKahler.mpullback_ofComplexManifold
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hu : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ u) (hhol : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) u)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) u x)) :
    IsKahler (SmoothForm.mpullback u hu form)
      (SmoothAlmostComplexStructure.ofComplexManifold E' M') :=
  isKahler_ofComplexManifold_iff.2 ⟨hform.isClosed.mpullback u hu, hform.compatible.mpullback hu
    (isPseudoholomorphic_ofComplexManifold_iff.2 hhol) hinj⟩

/-- **Kähler forms pull back along holomorphic maps with injective complex derivative.** This is
`TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold` with injectivity assumed for the
complex derivative, which implies it for the real one. -/
theorem IsKahler.mpullback_ofComplexManifold_of_injective_mfderiv
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hhol : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) u)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) u x)) :
    IsKahler (SmoothForm.mpullback u hhol.contMDiff_real form)
      (SmoothAlmostComplexStructure.ofComplexManifold E' M') :=
  hform.mpullback_ofComplexManifold _ hhol fun x ↦ by
    have h := injective_mfderiv_restrictScalars ℝ (hinj x)
    rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h

end SmoothTwoForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace SymplecticForm

/-- A pair of constant smooth structures on a vector space is Kähler exactly when the underlying
linear pair is compatible. -/
@[simp]
theorem isKahler_constSmooth_iff {omegaForm : SymplecticForm V} {J : AlmostComplexStructure V} :
    omegaForm.constSmooth.IsKahler J.constSmooth ↔ omegaForm.Compatible J := by
  rw [SmoothTwoForm.isKahler_iff, compatible_constSmooth_iff,
    AlmostComplexStructure.nijenhuis_constSmooth]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨isClosed_constSmooth omegaForm, h, rfl⟩⟩

end SymplecticForm

/-- **Flat Kähler space.** On the doubled space `W × W` of a finite-dimensional real inner product
space, the constant standard symplectic form `ω₀` is Kähler for the constant product almost complex
structure `J₀(x, y) = (-y, x)`. For `W = ℝⁿ` this is the standard Kähler structure on
`ℝ²ⁿ = ℂⁿ`. -/
theorem isKahler_constSmooth_stdSymplecticForm_product {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (stdSymplecticForm (V := W)).constSmooth.IsKahler
      (AlmostComplexStructure.product W).constSmooth :=
  SymplecticForm.isKahler_constSmooth_iff.mpr stdSymplecticForm_compatible_product

end TauCeti

end
