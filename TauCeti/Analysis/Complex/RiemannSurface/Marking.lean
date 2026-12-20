/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
public import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Basic
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Composition

/-!
# Marked Riemann surfaces and smooth equivalence

A marking identifies a fixed oriented real surface with the underlying smooth surface of a
complex curve, respecting the canonical complex orientation. A biholomorphism witnesses
equivalence of marked surfaces if the transported marking is smoothly isotopic to the other
marking. For two diffeomorphisms, the ambient isotopy of their underlying smooth maps gives
a family of diffeomorphisms by composing the time slices with the initial map. Biholomorphisms
are represented by diffeomorphisms over `ℂ`, whose maps and inverses are both holomorphic.
Precomposition with `φ` gives an equivalent marking exactly when the isotopy class of the
conjugate of `φ` on the complex curve contains a biholomorphism. Equivalently, two marked
surfaces realize almost complex structures on the reference surface related by pullback along
a diffeomorphism smoothly isotopic to the identity.

## Main declarations

* `TauCeti.MarkedRiemannSurface`: a Riemann surface with an orientation-preserving marking.
* `TauCeti.MarkedRiemannSurface.Equivalent` and `TauCeti.MarkedRiemannSurface.setoid`: smooth
  equivalence of marked surfaces, related by `TauCeti.MarkedRiemannSurface.setoid_r_iff`.
* `TauCeti.MarkedRiemannSurface.equivalent_precomp_iff`: the biholomorphic automorphism criterion
  for a change of marking on a fixed Riemann surface.

* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure`: the smooth almost complex structure
  realized on the reference surface by a marking.
* `TauCeti.MarkedRiemannSurface.equivalent_iff_pullbackComplexStructure`: the source isotopy
  criterion for equivalence in terms of these structures.

* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure_apply`: its defining equation on
  tangent vectors.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.3.
* The `Marking` and `Space` modules in
  [lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller)
  provide comparison interfaces for bundling the carrier and comparing its markings.
* `MarkedMetricQuotient.lean` in the same public reference gives the analogous pullback criterion
  for metrics and homotopy classes.
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

universe v uE uH uS

variable {E : Type uE} {H : Type uH} {S : Type uS}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- A Riemann surface together with an orientation-preserving smooth diffeomorphism from a fixed
oriented real surface. The marking uses the smooth structure induced by the holomorphic atlas. -/
structure MarkedRiemannSurface (o : Manifold.Orientation I S (Fin 2)) where
  /-- The carrier of the Riemann surface. -/
  carrier : Type v
  /-- The topology of the Riemann surface. -/
  [topology : TopologicalSpace carrier]
  /-- The charts of the Riemann surface. -/
  [chartedSpace : ChartedSpace ℂ carrier]
  /-- The holomorphic compatibility of the atlas. -/
  [isManifold : IsManifold 𝓘(ℂ, ℂ) 1 carrier]
  /-- The smooth diffeomorphism underlying the marking. -/
  marking : S ≃ₘ⟮I, 𝓘(ℂ, ℂ).restrictScalars ℝ⟯ carrier
  /-- The marking carries the reference orientation to the canonical complex orientation. -/
  orientation_preserving : ∀ x,
    o.IsOrientationPreservingAt
      ((𝓘(ℂ, ℂ).complexManifoldOrientation carrier).reindex (finCongr (by simp))) marking x

namespace MarkedRiemannSurface

attribute [instance] topology chartedSpace isManifold

variable {o : Manifold.Orientation I S (Fin 2)}

/-- Two marked Riemann surfaces are equivalent if a biholomorphism carries the first marking to a
smoothly isotopic representative of the second. Restriction of scalars makes both the holomorphic
map and its holomorphic inverse smooth over `ℝ`. -/
def Equivalent (X Y : MarkedRiemannSurface.{v} o) : Prop :=
  ∃ f : X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y.carrier,
    SmoothAmbientIsotopic (X.marking.trans (f.restrictScalars ℝ)).toContMDiffMap
      Y.marking.toContMDiffMap

/-- Equivalence is witnessed by a biholomorphism and an isotopy of the transported marking. -/
theorem equivalent_iff {X Y : MarkedRiemannSurface.{v} o} :
    X.Equivalent Y ↔ ∃ f : X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y.carrier,
      SmoothAmbientIsotopic (X.marking.trans (f.restrictScalars ℝ)).toContMDiffMap
        Y.marking.toContMDiffMap :=
  Iff.rfl

/-- The identity biholomorphism witnesses reflexivity. -/
@[refl]
theorem equivalent_refl (X : MarkedRiemannSurface.{v} o) : X.Equivalent X := by
  refine ⟨Diffeomorph.refl 𝓘(ℂ, ℂ) X.carrier ∞, ?_⟩
  simpa only [Diffeomorph.restrictScalars_refl, Diffeomorph.trans_refl] using
    SmoothAmbientIsotopic.refl X.marking.toContMDiffMap

/-- The inverse biholomorphism witnesses symmetry. -/
@[symm]
theorem Equivalent.symm {X Y : MarkedRiemannSurface.{v} o} (h : X.Equivalent Y) :
    Y.Equivalent X := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, ?_⟩
  have hi := hf.symm.postcomp (f.symm.restrictScalars ℝ)
  simpa only [← Diffeomorph.toContMDiffMap_trans, Diffeomorph.trans_assoc,
    ← Diffeomorph.restrictScalars_symm, Diffeomorph.self_trans_symm,
    Diffeomorph.trans_refl] using hi

/-- Composition of the witnessing biholomorphisms gives transitivity. -/
@[trans]
theorem Equivalent.trans {X Y Z : MarkedRiemannSurface.{v} o} (hXY : X.Equivalent Y)
    (hYZ : Y.Equivalent Z) : X.Equivalent Z := by
  obtain ⟨f, hf⟩ := hXY
  obtain ⟨g, hg⟩ := hYZ
  refine ⟨f.trans g, ?_⟩
  have hi : SmoothAmbientIsotopic ((X.marking.trans (f.restrictScalars ℝ)).trans
      (g.restrictScalars ℝ)).toContMDiffMap
      (Y.marking.trans (g.restrictScalars ℝ)).toContMDiffMap := by
    simpa only [Diffeomorph.toContMDiffMap_trans] using hf.postcomp (g.restrictScalars ℝ)
  simpa only [Diffeomorph.trans_assoc, Diffeomorph.restrictScalars_trans] using hi.trans hg

/-- Smooth equivalence defines a setoid of marked Riemann surfaces with fixed reference surface. -/
def setoid (o : Manifold.Orientation I S (Fin 2)) : Setoid (MarkedRiemannSurface.{v} o) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, Equivalent.symm, Equivalent.trans⟩

/-- The relation of the marked-surface setoid is smooth equivalence. -/
@[simp]
theorem setoid_r_iff {X Y : MarkedRiemannSurface.{v} o} :
    (setoid o).r X Y ↔ X.Equivalent Y :=
  Iff.rfl

/-- Change the marking by precomposing it with an orientation-preserving self-diffeomorphism. -/
@[expose]
def precomp (X : MarkedRiemannSurface.{v} o) (φ : S ≃ₘ⟮I, I⟯ S)
    (hφ : ∀ x, o.IsOrientationPreservingAt o φ x) : MarkedRiemannSurface.{v} o :=
  { X with
    marking := φ.trans X.marking
    orientation_preserving := fun x ↦ (X.orientation_preserving (φ x)).comp (hφ x) }

/-- The marking of the re-marked surface is the composite with the source diffeomorphism. -/
@[simp]
theorem precomp_marking (X : MarkedRiemannSurface.{v} o) (φ : S ≃ₘ⟮I, I⟯ S)
    (hφ : ∀ x, o.IsOrientationPreservingAt o φ x) :
    (X.precomp φ hφ).marking = φ.trans X.marking :=
  rfl

/-- Changing the marking by `φ` gives an equivalent marked surface exactly when
`m ∘ φ ∘ m⁻¹` is smoothly isotopic to a biholomorphic automorphism of the target. -/
theorem equivalent_precomp_iff (X : MarkedRiemannSurface.{v} o) (φ : S ≃ₘ⟮I, I⟯ S)
    (hφ : ∀ x, o.IsOrientationPreservingAt o φ x) :
    X.Equivalent (X.precomp φ hφ) ↔
      ∃ f : X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ X.carrier,
        SmoothAmbientIsotopic (X.marking.diffCongr φ).toContMDiffMap
          (f.restrictScalars ℝ).toContMDiffMap := by
  rw [equivalent_iff]
  -- Precomposition changes the marking while leaving the carrier and its atlas available
  -- definitionally. Use the same target instances explicitly before comparing endpoints.
  change (∃ f : X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ X.carrier,
      SmoothAmbientIsotopic (X.marking.trans (f.restrictScalars ℝ)).toContMDiffMap
        (φ.trans X.marking).toContMDiffMap) ↔ _
  refine exists_congr fun f ↦ ?_
  rw [← SmoothAmbientIsotopic.precomp_iff_of_surjective X.marking.symm.toContMDiffMap
        X.marking.symm.surjective (f := (X.marking.trans (f.restrictScalars ℝ)).toContMDiffMap)
        (g := (φ.trans X.marking).toContMDiffMap)]
  simp only [← Diffeomorph.toContMDiffMap_trans]
  rw [← Diffeomorph.trans_assoc X.marking.symm X.marking, Diffeomorph.symm_trans_self,
    Diffeomorph.refl_trans, Diffeomorph.diffCongr_apply,
    Diffeomorph.trans_assoc X.marking.symm φ X.marking]
  exact ⟨SmoothAmbientIsotopic.symm, SmoothAmbientIsotopic.symm⟩

/-- The marking read in the standard real model of the complex line. -/
private def realMarking (X : MarkedRiemannSurface.{v} o) :
    S ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ X.carrier where
  toEquiv := X.marking.toEquiv
  contMDiff_toFun := by
    simpa [modelWithCornersSelf_restrictScalars] using X.marking.contMDiff
  contMDiff_invFun := by
    simpa [modelWithCornersSelf_restrictScalars] using X.marking.symm.contMDiff

private theorem coe_realMarking (X : MarkedRiemannSurface.{v} o) :
    ⇑X.realMarking = X.marking := by
  change ⇑X.marking.toEquiv = X.marking
  exact Diffeomorph.coe_toEquiv X.marking

variable [IsManifold I ∞ S]

/-- The smooth almost complex structure on the reference surface realized by its marking. -/
def pullbackComplexStructure (X : MarkedRiemannSurface.{v} o) :
    SmoothAlmostComplexStructure I S := by
  let := X.isManifold.of_ne_zero (n := ∞) (by simp)
  exact SmoothAlmostComplexStructure.pullback X.realMarking
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ X.carrier)

/-- At a tangent vector, the structure realized by a marking is conjugation of multiplication
by `i` by the differential of the marking. -/
theorem pullbackComplexStructure_apply (X : MarkedRiemannSurface.{v} o) (x : S)
    (v : TangentSpace I x) :
    X.pullbackComplexStructure x v =
      (mfderiv I 𝓘(ℝ, ℂ) X.marking x).inverse
        (Complex.I * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) X.marking x v)) := by
  simp only [pullbackComplexStructure, SmoothAlmostComplexStructure.pullback_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
  change (mfderiv I 𝓘(ℝ, ℂ) X.realMarking x).inverse
    (Complex.I * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) X.realMarking x v)) = _
  rw [coe_realMarking]

/-- Two marked surfaces are equivalent exactly when their realized almost complex structures
are related by a source diffeomorphism smoothly isotopic to the identity. -/
theorem equivalent_iff_pullbackComplexStructure (X Y : MarkedRiemannSurface.{v} o) :
    X.Equivalent Y ↔ ∃ φ : S ≃ₘ⟮I, I⟯ S,
      SmoothAmbientIsotopic φ.toContMDiffMap (Diffeomorph.refl I S ∞).toContMDiffMap ∧
        SmoothAlmostComplexStructure.pullback φ Y.pullbackComplexStructure =
          X.pullbackComplexStructure := by
  let := X.isManifold.of_ne_zero (n := ∞) (by simp)
  let := Y.isManifold.of_ne_zero (n := ∞) (by simp)
  let m := X.realMarking
  let n := Y.realMarking
  let JX := SmoothAlmostComplexStructure.ofComplexManifold ℂ X.carrier
  let JY := SmoothAlmostComplexStructure.ofComplexManifold ℂ Y.carrier
  change X.Equivalent Y ↔ ∃ φ : S ≃ₘ⟮I, I⟯ S,
    SmoothAmbientIsotopic φ.toContMDiffMap (Diffeomorph.refl I S ∞).toContMDiffMap ∧
      SmoothAlmostComplexStructure.pullback φ (SmoothAlmostComplexStructure.pullback n JY) =
        SmoothAlmostComplexStructure.pullback m JX
  constructor
  · rintro ⟨f, hf⟩
    let fr : X.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y.carrier :=
      { toEquiv := f.toEquiv
        contMDiff_toFun := f.contMDiff_modelWithCornersSelf_restrictScalars (𝕜 := ℝ)
        contMDiff_invFun := f.symm.contMDiff_modelWithCornersSelf_restrictScalars (𝕜 := ℝ) }
    have hfJ : JX = SmoothAlmostComplexStructure.pullback fr JY :=
      (SmoothAlmostComplexStructure.eq_pullback_iff_isPseudoholomorphic fr JY).2
        (isPseudoholomorphic_ofComplexManifold_iff.2 (f.mdifferentiable (by simp)))
    refine ⟨(m.trans fr).trans n.symm, ?_, ?_⟩
    · have hi := hf.postcomp Y.marking.symm
      convert hi using 1 <;> ext x <;> simp [m, n, fr, realMarking] <;> rfl
    · rw [← SmoothAlmostComplexStructure.pullback_trans,
        Diffeomorph.trans_assoc, Diffeomorph.symm_trans_self, Diffeomorph.trans_refl,
        SmoothAlmostComplexStructure.pullback_trans, ← hfJ]
  · rintro ⟨φ, hφ, hJ⟩
    let fr := (m.symm.trans φ).trans n
    have hfJ : SmoothAlmostComplexStructure.pullback fr JY = JX := by
      dsimp [fr]
      rw [SmoothAlmostComplexStructure.pullback_trans,
        SmoothAlmostComplexStructure.pullback_trans, hJ,
        SmoothAlmostComplexStructure.pullback_symm_pullback]
    let f : X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y.carrier :=
      { toEquiv := fr.toEquiv
        contMDiff_toFun := MDifferentiable.contMDiff
          (isPseudoholomorphic_ofComplexManifold_iff.1
            ((SmoothAlmostComplexStructure.eq_pullback_iff_isPseudoholomorphic fr JY).1
              hfJ.symm))
        contMDiff_invFun := MDifferentiable.contMDiff
          (isPseudoholomorphic_ofComplexManifold_iff.1
            ((SmoothAlmostComplexStructure.eq_pullback_iff_isPseudoholomorphic fr.symm JX).1
              (SmoothAlmostComplexStructure.pullback_symm_eq_of_pullback_eq hfJ).symm)) }
    refine ⟨f, ?_⟩
    -- Transport the source isotopy by the second marking.
    have hi := hφ.postcomp Y.marking
    convert hi using 1
    · ext x
      simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_trans,
        Diffeomorph.coe_restrictScalars, Function.comp_apply]
      change fr (X.marking x) = Y.marking (φ x)
      simp only [fr, Diffeomorph.coe_trans, Function.comp_apply]
      change Y.marking (φ (X.marking.symm (X.marking x))) = Y.marking (φ x)
      rw [X.marking.symm_apply_apply]
    · ext x
      rfl

end MarkedRiemannSurface

end TauCeti
