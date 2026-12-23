/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Composition

/-!
# Isotopy orbits of smooth almost complex structures

On a fixed smooth real manifold, pullback along diffeomorphisms smoothly ambient isotopic to the
identity gives an orbit relation. If `f` pulls `J` back to `K` and `g` pulls `K` back to `L`, then
`f ∘ g` pulls `J` back to `L`.

## Main declarations

* `ModelWithCorners.almostComplexIsotopySetoid` is the setoid of these orbits.
* `ModelWithCorners.almostComplexIsotopySetoid_r_iff` gives the relation on representatives.
-/

public section

open scoped Manifold ContDiff

namespace ModelWithCorners

open TauCeti TauCeti.SmoothAlmostComplexStructure

universe uE uH uM

variable {E : Type uE} {H : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type uM)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two smooth almost complex structures are related when the second is the pullback of the first
along a diffeomorphism smoothly ambient isotopic to the identity. -/
def almostComplexIsotopySetoid : Setoid (SmoothAlmostComplexStructure I M) where
  r J K := ∃ f : M ≃ₘ⟮I, I⟯ M,
    SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap ∧
      pullback f J = K
  iseqv := by
    constructor
    · intro J
      exact ⟨Diffeomorph.refl I M ∞, SmoothAmbientIsotopic.refl _, pullback_refl J⟩
    · rintro J K ⟨f, hf, hJK⟩
      refine ⟨f.symm, ?_, pullback_symm_eq_of_pullback_eq hJK⟩
      simpa only [← Diffeomorph.toContMDiffMap_trans, Diffeomorph.refl_trans,
        Diffeomorph.self_trans_symm] using hf.symm.postcomp f.symm
    · rintro J K L ⟨f, hf, hJK⟩ ⟨g, hg, hKL⟩
      refine ⟨g.trans f, ?_, by rw [pullback_trans, hJK, hKL]⟩
      have hgf : SmoothAmbientIsotopic (g.trans f).toContMDiffMap f.toContMDiffMap := by
        simpa only [← Diffeomorph.toContMDiffMap_trans, Diffeomorph.refl_trans] using hg.postcomp f
      exact hgf.trans hf

variable {I M} in
/-- The isotopy relation from `J` to `K` is witnessed by a diffeomorphism isotopic to the identity
whose pullback sends `J` to `K`. -/
@[simp]
theorem almostComplexIsotopySetoid_r_iff {J K : SmoothAlmostComplexStructure I M} :
    (I.almostComplexIsotopySetoid M).r J K ↔ ∃ f : M ≃ₘ⟮I, I⟯ M,
      SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap ∧
        pullback f J = K :=
  Iff.rfl

end ModelWithCorners
