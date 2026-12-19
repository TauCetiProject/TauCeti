/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Complex.Orientation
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
conjugate of `φ` on the complex curve contains a biholomorphism.

## Main declarations

* `TauCeti.MarkedRiemannSurface`: a Riemann surface with an orientation-preserving marking.
* `TauCeti.MarkedRiemannSurface.Equivalent` and `TauCeti.MarkedRiemannSurface.setoid`: smooth
  equivalence of marked surfaces, related by `TauCeti.MarkedRiemannSurface.setoid_r_iff`.
* `TauCeti.MarkedRiemannSurface.equivalent_precomp_iff`: the biholomorphic automorphism criterion
  for a change of marking on a fixed Riemann surface.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.3.
* The `Marking` and `Space` modules in
  [lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller)
  provide comparison interfaces for bundling the carrier and comparing its markings.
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

end MarkedRiemannSurface

end TauCeti
