/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle

/-!
# Lines of complex projective space as pseudoholomorphic embeddings

The line `TauCeti.ComplexProjectiveSpace.line A hA` of an injective linear map `A : ℂ² → ℂⁿ⁺²` is
the map `[x] ↦ [A x]` from the Riemann sphere to `CPⁿ⁺¹`. This file shows that it is a smooth
embedding, of every order `r ≥ 1`, for the complex manifold structures
(`TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_line`) and for the underlying real ones
(`TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_line_real`). Read through the identifications of
the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and of `CPⁿ⁺¹` with `ℙ ℂ (Fin (n + 2) → ℂ)`, it is the
map of projective spaces induced by `A`, which is a smooth embedding by
`Projectivization.isSmoothEmbedding_map`, and the two identifications are diffeomorphisms.

The bundled real embedding `TauCeti.ComplexProjectiveSpace.lineEmbedding` is pseudoholomorphic for
the almost complex structures of the two complex manifolds
(`TauCeti.ComplexProjectiveSpace.isPseudoholomorphic_lineEmbedding`), so its tangent planes are
complex lines (`TauCeti.ComplexProjectiveSpace.mapsTo_tangentRange_lineEmbedding`). These are the
inputs under which the normal Cauchy–Riemann operator, the complex normal bundle and the incidence
sign of an embedded pseudoholomorphic curve (`TauCeti.SmoothEmbedding.normalIncidenceSign`) are
defined, so the lines of `CP²` become curves to which the theory of embedded pseudoholomorphic
curves applies.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.lineEmbedding`: the line of `A`, as a `C^r` embedding of the
  real manifold underlying the Riemann sphere into the one underlying `CPⁿ⁺¹`.

## Main results

* `TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_line`,
  `TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_line_real`: the line is a smooth embedding.
* `TauCeti.ComplexProjectiveSpace.isPseudoholomorphic_lineEmbedding`: it is pseudoholomorphic.
* `TauCeti.ComplexProjectiveSpace.mapsTo_tangentRange_lineEmbedding`: its tangent planes are
  invariant under the almost complex structure of `CPⁿ⁺¹`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1 (the
  lines of projective space).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Example 1.3.4 (projective space as an almost complex manifold
  with its holomorphic lines).
-/

public section

noncomputable section

open Function Manifold TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

/-- **A line of `CPⁿ⁺¹` is a holomorphic embedding.** The line `[x] ↦ [A x]` of an injective
linear map `A : ℂ² → ℂⁿ⁺²` is a `C^r` embedding of the Riemann sphere into `CPⁿ⁺¹`, with their
complex manifold structures, for every `r ≥ 1`, including the analytic order `ω`. -/
theorem isSmoothEmbedding_line (hA : Injective A) {r : ℕ∞ω} (hr : 1 ≤ r) :
    IsSmoothEmbedding 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r (line A hA) := by
  have : IsManifold 𝓘(ℂ) r (OnePoint ℂ) := IsManifold.of_le le_top
  -- The identification of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` is a smooth embedding.
  have he : IsSmoothEmbedding 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) r (OnePoint.equivProjectivization ℂ) := by
    simpa using (OnePoint.diffeomorphProjectivization ℂ r).isSmoothEmbedding_comp hr
      IsSmoothEmbedding.id
  have h := isSmoothEmbedding_diffeomorph_comp
    (Projectivization.isSmoothEmbedding_map (𝕜' := ℂ) A hA hr)
    (diffeomorphProjectivization (n + 1) r).symm
  rw [coe_diffeomorphProjectivization_symm] at h
  -- The line is the composite of these, pointwise by `line_apply`.
  have hline : ⇑(line A hA) = (homeomorphProjectivization (n + 1)).symm ∘
      Projectivization.map A hA ∘ OnePoint.equivProjectivization ℂ :=
    funext (line_apply hA)
  rw [hline]
  exact h.comp he hr

/-- **A line of `CPⁿ⁺¹` is a smooth embedding of real manifolds.** The line of an injective linear
map `A : ℂ² → ℂⁿ⁺²` is a `C^r` embedding, for every `r ≥ 1`, of the real surface underlying the
Riemann sphere into the real manifold underlying `CPⁿ⁺¹`. -/
theorem isSmoothEmbedding_line_real (hA : Injective A) {r : ℕ∞ω} (hr : 1 ≤ r) :
    IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) r (line A hA) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.1 hr
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable hr0).1
      (isSmoothEmbedding_line hA hr)).1

variable (A) in
/-- **The line of an injective linear map** `A : ℂ² → ℂⁿ⁺²`, `[x] ↦ [A x]`, as a `C^r` embedding,
`r ≠ 0`, of the real surface underlying the Riemann sphere into the real manifold underlying
`CPⁿ⁺¹`. This is the form in which embedded pseudoholomorphic curves are taken. -/
def lineEmbedding (hA : Injective A) (r : ℕ∞ω) (hr : r ≠ 0) :
    SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) r (OnePoint ℂ)
      (ComplexProjectiveSpace (n + 1)) :=
  SmoothEmbedding.ofIsSmoothEmbedding (line A hA)
    (isSmoothEmbedding_line_real hA (ENat.one_le_iff_ne_zero_withTop.2 hr))

@[simp]
theorem coe_lineEmbedding (hA : Injective A) (r : ℕ∞ω) (hr : r ≠ 0) :
    ⇑(lineEmbedding A hA r hr) = line A hA :=
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- **The line embedding is pseudoholomorphic** for the almost complex structures of the Riemann
sphere and of `CPⁿ⁺¹` as complex manifolds. -/
theorem isPseudoholomorphic_lineEmbedding (hA : Injective A) (r : ℕ∞ω) (hr : r ≠ 0) :
    IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ))
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))
      (lineEmbedding A hA r hr) := by
  rw [coe_lineEmbedding]
  exact isPseudoholomorphic_ofComplexManifold_iff.2 (mdifferentiable_line hA)

/-- **The tangent planes of a line are complex lines**: the almost complex structure of `CPⁿ⁺¹`
maps the tangent plane of the line embedding at every point to itself. This is the hypothesis under
which the complex structure of the normal bundle of the line, and with it its normal Cauchy–Riemann
operator, is defined. -/
theorem mapsTo_tangentRange_lineEmbedding (hA : Injective A) (r : ℕ∞ω) (hr : r ≠ 0)
    (x : OnePoint ℂ) :
    Set.MapsTo (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))
        (lineEmbedding A hA r hr x))
      ((lineEmbedding A hA r hr).isImmersion.tangentRange x hr)
      ((lineEmbedding A hA r hr).isImmersion.tangentRange x hr) :=
  SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hr
    ((isPseudoholomorphic_lineEmbedding hA r hr).isPseudoholomorphicAt x)

end TauCeti.ComplexProjectiveSpace
