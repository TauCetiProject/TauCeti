/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Logarithmic.Basic

/-!
# The logarithmic Dolbeault algebra

Let `X` be an open subset of a complex manifold `M`, for instance the complement of a divisor with
normal crossings. The smooth forms on `X` with logarithmic singularities along `M ∖ X`
(`TauCeti.smoothLogForms`) contain their type components and are stable under complex conjugation,
`∂` and `∂bar`. They therefore form a real Dolbeault algebra `TauCeti.logDolbeaultAlgebra`, all of
whose structure is inherited from the forms on `X`. In particular the Hodge filtration, the twisted
real forms and the Deligne complexes of `TauCeti.Hodge.DolbeaultAlgebra` are available for it.

The motivation is a theorem of Burgos. If `M` is a smooth compactification of a quasi-projective `X`
with normal crossings boundary, then the Deligne complexes of the algebra of forms which are
logarithmic in terms of the coordinate functions cutting out the boundary compute the real
Deligne–Beilinson cohomology of `X`. That algebra is contained in the one defined here
(`TauCeti.isLogarithmicAt_of_mem_logAdjoin`). The equality of the two is not proved here, and
neither is the computation of cohomology.

Holomorphic maps `g : N → M` with `g(Y) ⊆ X` act by pullback. Pullback is a morphism of real
Dolbeault complexes, is multiplicative and unital, and is functorial.

## Main definitions

* `TauCeti.logDolbeaultAlgebra`: the logarithmic Dolbeault algebra of `X ⊆ M`.
* `TauCeti.logDolbeaultInclusion`: its inclusion into the Dolbeault algebra of `X`.
* `TauCeti.logPullbackHom`: pullback along a holomorphic map of pairs.

## Main results

* `TauCeti.isHomogeneous_smoothLogForms`: the algebra of logarithmic forms is bigraded by type.
* `TauCeti.coe_logDolbeaultAlgebra_d`: its differential is the exterior derivative on `X`.
* `TauCeti.logDolbeaultInclusion_injective`, `TauCeti.logDolbeaultInclusion_top_bijective`: the
  inclusion is injective, and bijective if the boundary is empty.
* `TauCeti.logDolbeaultInclusion_comp_logPullbackHom`: the inclusion is natural.
* `TauCeti.logPullbackHom_id`, `TauCeti.logPullbackHom_comp`: functoriality of the pullback.

## References

* J. I. Burgos, *A C^∞ logarithmic Dolbeault complex*, Compositio Mathematica 92 (1994), 61–86, §2.
* J. I. Burgos Gil, J. Kramer and U. Kühn, *Cohomological arithmetic Chow rings*, Journal of the
  Institute of Mathematics of Jussieu 6 (2007), 1–172, §5.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold DirectSum TauCeti.ComplexManifold

namespace TauCeti

open Hodge SmoothForm SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℂ, F) ∞ P]
  {X : Opens M} {Y : Opens N} {Z : Opens P} {g : N → M}

/-! ### Stability of the logarithmic forms -/

/-- The complex conjugate of a form logarithmic at a point is logarithmic there. -/
theorem IsLogarithmicAt.conj {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) :
    IsLogarithmicAt X ((dolbeaultAlgebraOfComplexManifold E X).conj.toEquiv η) x := by
  obtain ⟨U, hxU, hU⟩ := isLogarithmicAt_iff.1 hη
  refine isLogarithmicAt_iff.2 ⟨U, hxU, ?_⟩
  rw [restrictForms_conj]
  exact conj_mem_logAdjoin hU

/-- If a form is logarithmic at a point, then so is its image under `∂`. -/
theorem IsLogarithmicAt.del {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) :
    IsLogarithmicAt X ((dolbeaultAlgebraOfComplexManifold E X).del η) x := by
  obtain ⟨U, hxU, hU⟩ := isLogarithmicAt_iff.1 hη
  refine isLogarithmicAt_iff.2 ⟨U, hxU, ?_⟩
  rw [restrictForms_del]
  exact del_mem_logAdjoin hU

/-- If a form is logarithmic at a point, then so is its image under `∂bar`. -/
theorem IsLogarithmicAt.delBar {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) :
    IsLogarithmicAt X ((dolbeaultAlgebraOfComplexManifold E X).delBar η) x := by
  have h := hη.conj.del.conj
  rwa [DolbeaultComplex.conj_del, Conjugation.apply_apply] at h

/-- If a form is logarithmic at a point, then so is its exterior derivative. -/
theorem IsLogarithmicAt.d {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) :
    IsLogarithmicAt X ((dolbeaultAlgebraOfComplexManifold E X).d η) x := by
  rw [DolbeaultComplex.d_apply]
  exact hη.del.add hη.delBar

/-- The type components of a form logarithmic at a point are logarithmic there. -/
theorem IsLogarithmicAt.decompose {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) (i : ℤ × ℤ) :
    IsLogarithmicAt X (DirectSum.decompose (ofComplexManifold E X).typePiece η i :
      ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) x := by
  obtain ⟨U, hxU, hU⟩ := isLogarithmicAt_iff.1 hη
  refine isLogarithmicAt_iff.2 ⟨U, hxU, ?_⟩
  have h := DirectSum.map_decompose_shift (ofComplexManifold E X).typePiece
    (ofComplexManifold E (X.comap U.subtypeVal)).typePiece
    (restrictForms (E := E) X U).toLinearMap.toAddMonoidHom id Function.injective_id
    (fun _ _ ↦ restrictForms_mem_typePiece X U) i η
  simp only [id_eq, LinearMap.toAddMonoidHom_coe, AlgHom.toLinearMap_apply] at h
  rw [h]
  exact isHomogeneous_logAdjoin i hU

/-- The algebra of logarithmic forms is bigraded by type. -/
theorem isHomogeneous_smoothLogForms :
    DirectSum.SetLike.IsHomogeneous (ofComplexManifold E X).typePiece (smoothLogForms E X) :=
  fun i _ hη ↦ mem_smoothLogForms.2 fun x ↦ (mem_smoothLogForms.1 hη x).decompose i

/-! ### The logarithmic Dolbeault algebra -/

/-! The next three instances are those of a subalgebra. They are restated because typeclass search
for them otherwise first explores the normed structures, and times out. -/

/-- The ring of logarithmic forms. -/
instance smoothLogFormsRing : Ring (smoothLogForms E X) := Subalgebra.toRing _

/-- The complex algebra of logarithmic forms. -/
instance smoothLogFormsAlgebra : Algebra ℂ (smoothLogForms E X) := Subalgebra.algebra _

/-- The complex vector space of logarithmic forms. -/
instance smoothLogFormsModule : Module ℂ (smoothLogForms E X) := Algebra.toModule

/-- The decomposition of the logarithmic forms into their types. -/
instance smoothLogFormsGradedAlgebra :
    GradedAlgebra ((smoothLogForms E X).grading (ofComplexManifold E X).typePiece) :=
  Subalgebra.gradedAlgebra isHomogeneous_smoothLogForms

variable (E X) in
/-- **The logarithmic Dolbeault algebra** of a complex manifold `M` and an open subset `X`, for
example the complement of a divisor with normal crossings: the forms on `X` which are logarithmic at
every point of `M` (`TauCeti.smoothLogForms`), with the wedge product, the types, complex
conjugation and the operators `∂` and `∂bar` of the smooth forms on `X`. -/
def logDolbeaultAlgebra :
    DolbeaultAlgebra ((smoothLogForms E X).grading (ofComplexManifold E X).typePiece) :=
  (dolbeaultAlgebraOfComplexManifold E X).restrict (smoothLogForms E X)
    (fun _ hη ↦ mem_smoothLogForms.2 fun x ↦ (mem_smoothLogForms.1 hη x).conj)
    fun _ hη ↦ mem_smoothLogForms.2 fun x ↦ (mem_smoothLogForms.1 hη x).del

/-- The conjugation of the logarithmic Dolbeault algebra is that of the smooth forms on `X`. -/
@[simp]
theorem coe_logDolbeaultAlgebra_conj (η : smoothLogForms E X) :
    ((logDolbeaultAlgebra E X).conj.toEquiv η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).conj.toEquiv η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_conj _ _ η

/-- The operator `∂` of the logarithmic Dolbeault algebra is that of the smooth forms on `X`. -/
@[simp]
theorem coe_logDolbeaultAlgebra_del (η : smoothLogForms E X) :
    ((logDolbeaultAlgebra E X).del η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).del η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_del _ _ η

/-- The operator `∂bar` of the logarithmic Dolbeault algebra is that of the smooth forms on `X`. -/
@[simp]
theorem coe_logDolbeaultAlgebra_delBar (η : smoothLogForms E X) :
    ((logDolbeaultAlgebra E X).delBar η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).delBar η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_delBar _ _ η

/-- The total differential of the logarithmic Dolbeault algebra is that of the smooth forms on
`X`, the exterior derivative. -/
@[simp]
theorem coe_logDolbeaultAlgebra_d (η : smoothLogForms E X) :
    ((logDolbeaultAlgebra E X).d η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).d η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_d _ _ η

variable (E X) in
/-- The inclusion of the logarithmic Dolbeault algebra into the smooth forms on `X`, as a morphism
of Dolbeault complexes. -/
def logDolbeaultInclusion :
    DolbeaultComplex.Hom (logDolbeaultAlgebra E X).toDolbeaultComplex
      (dolbeaultAlgebraOfComplexManifold E X).toDolbeaultComplex :=
  (dolbeaultAlgebraOfComplexManifold E X).restrictSubtype _ _

/-- The inclusion of the logarithmic Dolbeault algebra is the coercion. -/
@[simp]
theorem logDolbeaultInclusion_apply (η : smoothLogForms E X) :
    logDolbeaultInclusion E X η = (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :=
  (dolbeaultAlgebraOfComplexManifold E X).restrictSubtype_apply _ _ η

/-- The inclusion of the logarithmic Dolbeault algebra into the smooth forms on `X` is
injective. -/
theorem logDolbeaultInclusion_injective : Function.Injective (logDolbeaultInclusion E X) :=
  fun η θ h ↦ Subtype.ext <| by simpa only [logDolbeaultInclusion_apply] using h

/-- If the boundary is empty, the inclusion identifies the logarithmic Dolbeault algebra with the
Dolbeault algebra of all smooth forms. -/
theorem logDolbeaultInclusion_top_bijective :
    Function.Bijective (logDolbeaultInclusion E (⊤ : Opens M)) :=
  ⟨logDolbeaultInclusion_injective, fun η ↦
    ⟨⟨η, smoothLogForms_top (E := E) (M := M) ▸ Algebra.mem_top⟩, logDolbeaultInclusion_apply _⟩⟩

/-! ### Functoriality -/

/-- **Pullback of the logarithmic Dolbeault algebra** along a holomorphic map `g : N → M` with
`g(Y) ⊆ X`, as a morphism of Dolbeault complexes. -/
def logPullbackHom (g : N → M) (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    DolbeaultComplex.Hom (logDolbeaultAlgebra E X).toDolbeaultComplex
      (logDolbeaultAlgebra E' Y).toDolbeaultComplex :=
  DolbeaultAlgebra.restrictHom _ _ _ _ (pairPullbackHom g hg h) fun η hη ↦ by
    rw [pairPullbackHom_apply]
    exact pairPullback_mem_smoothLogForms hg h hη

/-- Pullback of logarithmic forms is pullback of forms. -/
@[simp]
theorem coe_logPullbackHom_apply (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : smoothLogForms E X) : (logPullbackHom g hg h η : ⨁ k, SmoothForm 𝓘(ℝ, E') Y ℂ k) =
      pairPullback g hg h η :=
  (DolbeaultAlgebra.coe_restrictHom_apply _ _ _ _ _ _ η).trans (pairPullbackHom_apply hg h η)

/-- The inclusion of the logarithmic forms into all smooth forms is natural for holomorphic maps of
pairs. -/
theorem logDolbeaultInclusion_comp_logPullbackHom (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g)
    (h : MapsTo g Y X) :
    (logDolbeaultInclusion E' Y).comp
        (logPullbackHom (E := E) (E' := E') (X := X) (Y := Y) g hg h) =
      (pairPullbackHom (E := E) (E' := E') (X := X) (Y := Y) g hg h).comp
        (logDolbeaultInclusion E X) :=
  DolbeaultComplex.Hom.ext fun η ↦ by
    rw [DolbeaultComplex.Hom.comp_apply, DolbeaultComplex.Hom.comp_apply,
      logDolbeaultInclusion_apply, logDolbeaultInclusion_apply, coe_logPullbackHom_apply,
      pairPullbackHom_apply]

/-- Pullback of logarithmic forms is multiplicative. -/
@[simp]
theorem logPullbackHom_mul (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η θ : smoothLogForms E X) :
    logPullbackHom g hg h (η * θ) = logPullbackHom g hg h η * logPullbackHom g hg h θ :=
  Subtype.ext <| by
    rw [coe_logPullbackHom_apply, Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul,
      coe_logPullbackHom_apply, coe_logPullbackHom_apply]

/-- Pullback of logarithmic forms preserves the constant function `1`. -/
@[simp]
theorem logPullbackHom_one (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    logPullbackHom g hg h (1 : smoothLogForms E X) = 1 :=
  Subtype.ext <| by
    rw [coe_logPullbackHom_apply, Subalgebra.coe_one, Subalgebra.coe_one, map_one]

/-- Pullback of logarithmic forms along the identity is the identity. -/
@[simp]
theorem logPullbackHom_id (h : MapsTo id (X : Set M) X) :
    logPullbackHom id mdifferentiable_id h =
      DolbeaultComplex.Hom.id (logDolbeaultAlgebra E X).toDolbeaultComplex :=
  DolbeaultComplex.Hom.ext fun η ↦ Subtype.ext <| by
    simp only [coe_logPullbackHom_apply, pairPullback_id, AlgHom.id_apply,
      DolbeaultComplex.Hom.id_apply]

/-- Pullback of logarithmic forms along a composition is the composition of the pullbacks. -/
theorem logPullbackHom_comp {f : M → P} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f)
    (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (hXZ : MapsTo f X Z) (hYX : MapsTo g Y X) :
    logPullbackHom (f ∘ g) (hf.comp hg) (hXZ.comp hYX) =
      (logPullbackHom (E := E) (E' := E') (X := X) (Y := Y) g hg hYX).comp
        (logPullbackHom (E := F) (E' := E) (X := Z) (Y := X) f hf hXZ) :=
  DolbeaultComplex.Hom.ext fun η ↦ Subtype.ext <| by
    rw [coe_logPullbackHom_apply, pairPullback_comp hf hg hXZ hYX, AlgHom.comp_apply,
      DolbeaultComplex.Hom.comp_apply, coe_logPullbackHom_apply, coe_logPullbackHom_apply]

end TauCeti
