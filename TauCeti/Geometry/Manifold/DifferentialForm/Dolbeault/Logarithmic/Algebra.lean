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
(`TauCeti.logForms`) contain their type components and are stable under complex conjugation, `∂`
and `∂bar`. They therefore form a real Dolbeault algebra `TauCeti.logDolbeaultAlgebra`, all of
whose structure is inherited from the forms on `X`. In particular the Hodge filtration, the twisted
real forms and the Deligne complexes of `TauCeti.Hodge.DolbeaultAlgebra` are available for it. These
complexes compute the Deligne–Beilinson cohomology of a quasi-projective `X` when `M` is a smooth
compactification with normal crossings boundary, which is the reason for considering forms with
logarithmic singularities instead of all forms on `X`.

Holomorphic maps `g : N → M` with `g(Y) ⊆ X` act by pullback. Pullback is a morphism of real
Dolbeault complexes, is multiplicative and unital, and is functorial.

## Main definitions

* `TauCeti.logDolbeaultAlgebra`: the logarithmic Dolbeault algebra of `X ⊆ M`.
* `TauCeti.logPullbackHom`: pullback along a holomorphic map of pairs.

## Main results

* `TauCeti.isHomogeneous_logForms`: the algebra of logarithmic forms is bigraded by type.
* `TauCeti.coe_logDolbeaultAlgebra_d`: its differential is the exterior derivative on `X`.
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

/-- Pullback of forms along a holomorphic map `g : N → M` with `g(Y) ⊆ X`, as a morphism of
Dolbeault complexes. -/
def pairPullbackHom (g : N → M) (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    DolbeaultComplex.Hom (dolbeaultAlgebraOfComplexManifold E X).toDolbeaultComplex
      (dolbeaultAlgebraOfComplexManifold E' Y).toDolbeaultComplex :=
  mpullbackDolbeaultHom _ _ (pairMap g h) (mdifferentiable_pairMap hg h).contMDiff_real
    (isPseudoholomorphic_ofComplexManifold_iff.2 (mdifferentiable_pairMap hg h))

/-- The morphism of Dolbeault complexes induced by a map of pairs is pullback of forms. -/
@[simp]
theorem pairPullbackHom_apply (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) : pairPullbackHom g hg h η = pairPullback g hg h η := by
  rw [pairPullbackHom, mpullbackDolbeaultHom_apply, pairPullback_eq_mpullbackAlgHom]

/-! ### Stability of the logarithmic forms -/

/-- The complex conjugate of a form logarithmic at a point is logarithmic there. -/
theorem IsLogarithmicAt.conj {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) :
    IsLogarithmicAt X ((dolbeaultAlgebraOfComplexManifold E X).conj.toEquiv η) x := by
  obtain ⟨U, hxU, hU⟩ := isLogarithmicAt_iff.1 hη
  refine isLogarithmicAt_iff.2 ⟨U, hxU, ?_⟩
  rw [restrictForms, ← pairPullbackHom_apply, DolbeaultComplex.Hom.map_conj, pairPullbackHom_apply]
  exact conj_mem_logAdjoin hU

/-- If a form is logarithmic at a point, then so is its image under `∂`. -/
theorem IsLogarithmicAt.del {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) :
    IsLogarithmicAt X ((dolbeaultAlgebraOfComplexManifold E X).del η) x := by
  obtain ⟨U, hxU, hU⟩ := isLogarithmicAt_iff.1 hη
  refine isLogarithmicAt_iff.2 ⟨U, hxU, ?_⟩
  rw [restrictForms, ← pairPullbackHom_apply, DolbeaultComplex.Hom.map_del, pairPullbackHom_apply]
  exact del_mem_logAdjoin hU

/-- If a form is logarithmic at a point, then so is its image under `∂bar`. -/
theorem IsLogarithmicAt.delBar {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) :
    IsLogarithmicAt X ((dolbeaultAlgebraOfComplexManifold E X).delBar η) x := by
  have h := hη.conj.del.conj
  rwa [DolbeaultComplex.conj_del, Conjugation.apply_apply] at h

/-- The type components of a form logarithmic at a point are logarithmic there. -/
theorem IsLogarithmicAt.decompose {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) (i : ℤ × ℤ) :
    IsLogarithmicAt X (DirectSum.decompose (ofComplexManifold E X).typePiece η i :
      ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) x := by
  obtain ⟨U, hxU, hU⟩ := isLogarithmicAt_iff.1 hη
  refine isLogarithmicAt_iff.2 ⟨U, hxU, ?_⟩
  have hmem {i : ℤ × ℤ} {y} (hy : y ∈ (ofComplexManifold E X).typePiece i) :
      restrictForms X U y ∈ (ofComplexManifold E (traceOpens X U)).typePiece i := by
    rw [restrictForms, ← pairPullbackHom_apply]
    exact DolbeaultComplex.Hom.map_mem _ hy
  have h := DirectSum.map_decompose_shift (ofComplexManifold E X).typePiece
    (ofComplexManifold E (traceOpens X U)).typePiece
    (restrictForms (E := E) X U).toLinearMap.toAddMonoidHom id Function.injective_id
    (fun _ _ ↦ hmem) i η
  exact h ▸ isHomogeneous_logAdjoin i hU

/-- The algebra of logarithmic forms is bigraded by type. -/
theorem isHomogeneous_logForms :
    DirectSum.SetLike.IsHomogeneous (ofComplexManifold E X).typePiece (logForms E X) :=
  fun i _ hη ↦ mem_logForms.2 fun x ↦ (mem_logForms.1 hη x).decompose i

/-! ### The logarithmic Dolbeault algebra -/

/-! The next three instances are those of a subalgebra. They are restated because typeclass search
for them otherwise first explores the normed structures, and times out. -/

/-- The ring of logarithmic forms. -/
instance logFormsRing : Ring (logForms E X) := Subalgebra.toRing _

/-- The complex algebra of logarithmic forms. -/
instance logFormsAlgebra : Algebra ℂ (logForms E X) := Subalgebra.algebra _

/-- The complex vector space of logarithmic forms. -/
instance logFormsModule : Module ℂ (logForms E X) := Algebra.toModule

/-- The decomposition of the logarithmic forms into their types. -/
instance logFormsGradedAlgebra :
    GradedAlgebra ((logForms E X).grading (ofComplexManifold E X).typePiece) :=
  let _ : GradedAlgebra (ofComplexManifold E X).typePiece :=
    { typePiece_gradedMonoid _, typePieceDecomposition _ with }
  Subalgebra.gradedAlgebra isHomogeneous_logForms

variable (E X) in
/-- **The logarithmic Dolbeault algebra** of a complex manifold `M` and an open subset `X`, for
example the complement of a divisor with normal crossings: the forms on `X` with logarithmic
singularities along the complement of `X`, with the wedge product, the types, complex conjugation
and the operators `∂` and `∂bar` of the smooth forms on `X`. -/
def logDolbeaultAlgebra :
    DolbeaultAlgebra ((logForms E X).grading (ofComplexManifold E X).typePiece) :=
  (dolbeaultAlgebraOfComplexManifold E X).restrict (logForms E X)
    (fun _ hη ↦ mem_logForms.2 fun x ↦ (mem_logForms.1 hη x).conj)
    fun _ hη ↦ mem_logForms.2 fun x ↦ (mem_logForms.1 hη x).del

/-- The conjugation of the logarithmic Dolbeault algebra is that of the smooth forms on `X`. -/
@[simp]
theorem coe_logDolbeaultAlgebra_conj (η : logForms E X) :
    ((logDolbeaultAlgebra E X).conj.toEquiv η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).conj.toEquiv η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_conj _ _ η

/-- The operator `∂` of the logarithmic Dolbeault algebra is that of the smooth forms on `X`. -/
@[simp]
theorem coe_logDolbeaultAlgebra_del (η : logForms E X) :
    ((logDolbeaultAlgebra E X).del η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).del η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_del _ _ η

/-- The operator `∂bar` of the logarithmic Dolbeault algebra is that of the smooth forms on `X`. -/
@[simp]
theorem coe_logDolbeaultAlgebra_delBar (η : logForms E X) :
    ((logDolbeaultAlgebra E X).delBar η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).delBar η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_delBar _ _ η

/-- The total differential of the logarithmic Dolbeault algebra is that of the smooth forms on
`X`, the exterior derivative. -/
@[simp]
theorem coe_logDolbeaultAlgebra_d (η : logForms E X) :
    ((logDolbeaultAlgebra E X).d η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) =
      (dolbeaultAlgebraOfComplexManifold E X).d η :=
  (dolbeaultAlgebraOfComplexManifold E X).coe_restrict_d _ _ η

/-! ### Functoriality -/

/-- **Pullback of the logarithmic Dolbeault algebra** along a holomorphic map `g : N → M` with
`g(Y) ⊆ X`, as a morphism of Dolbeault complexes. -/
def logPullbackHom (g : N → M) (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    DolbeaultComplex.Hom (logDolbeaultAlgebra E X).toDolbeaultComplex
      (logDolbeaultAlgebra E' Y).toDolbeaultComplex :=
  DolbeaultAlgebra.restrictHom _ _ _ _ (pairPullbackHom g hg h) fun η hη ↦ by
    rw [pairPullbackHom_apply]
    exact pairPullback_mem_logForms hg h hη

/-- Pullback of logarithmic forms is pullback of forms. -/
@[simp]
theorem coe_logPullbackHom_apply (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η : logForms E X) : (logPullbackHom g hg h η : ⨁ k, SmoothForm 𝓘(ℝ, E') Y ℂ k) =
      pairPullback g hg h η :=
  (DolbeaultAlgebra.coe_restrictHom_apply _ _ _ _ _ _ η).trans (pairPullbackHom_apply hg h η)

/-- Pullback of logarithmic forms is multiplicative. -/
theorem logPullbackHom_mul (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (η θ : logForms E X) :
    logPullbackHom g hg h (η * θ) = logPullbackHom g hg h η * logPullbackHom g hg h θ :=
  Subtype.ext <| (coe_logPullbackHom_apply hg h _).trans <|
    (map_mul (pairPullback g hg h) (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) θ).trans <|
      congrArg₂ (· * ·) (coe_logPullbackHom_apply hg h η).symm
        (coe_logPullbackHom_apply hg h θ).symm

/-- Pullback of logarithmic forms preserves the constant function `1`. -/
@[simp]
theorem logPullbackHom_one (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    logPullbackHom g hg h (1 : logForms E X) = 1 :=
  Subtype.ext <| (coe_logPullbackHom_apply hg h _).trans (map_one (pairPullback g hg h))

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
