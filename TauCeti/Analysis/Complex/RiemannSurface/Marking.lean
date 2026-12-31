/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Diffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
public import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Basic
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Composition
import Mathlib.Tactic.TypeStar

/-!
# Marked Riemann surfaces and smooth equivalence

A marking identifies a fixed oriented real surface with the underlying smooth surface of a
complex curve, respecting the canonical complex orientation. A biholomorphism witnesses
equivalence of marked surfaces if the transported marking is smoothly isotopic to the other
marking. For two diffeomorphisms, the ambient isotopy of their underlying smooth maps gives
a family of diffeomorphisms by composing the time slices with the initial map. Biholomorphisms
are represented by diffeomorphisms over `ℂ`, whose maps and inverses are both holomorphic.
Biholomorphisms that intertwine the markings transport equivalence between target universes.
Precomposing with an orientation-preserving self-diffeomorphism gives an equivalent marking
exactly when its conjugate on the complex curve is smoothly ambient isotopic to a biholomorphism.
Changing the reference surface by an orientation-preserving diffeomorphism gives a contravariant
equivalence on marked classes that depends only on the smooth ambient isotopy class of the
diffeomorphism. Two marked surfaces are equivalent exactly when the almost complex structures
their markings pull back to the reference surface are related by pullback along a diffeomorphism
smoothly isotopic to the identity.

## Main declarations

* `TauCeti.MarkedRiemannSurface`: a Riemann surface with an orientation-preserving marking.
* `TauCeti.MarkedRiemannSurface.instIsManifoldTop`: smoothness of the carrier's holomorphic atlas.
* `TauCeti.MarkedRiemannSurface.Equivalent` and `TauCeti.MarkedRiemannSurface.setoid`: smooth
  equivalence of marked surfaces, related by `TauCeti.MarkedRiemannSurface.setoid_r_iff`.
* `TauCeti.MarkedRiemannSurface.Equivalent.of_marking_intertwining` transports smooth marked
  equivalence along biholomorphisms that intertwine the markings.
* `Diffeomorph.changeReference` gives contravariant change of reference surface on the quotient by
  smooth marked equivalence.
* `Diffeomorph.changeReference_changeReference` composes two preserving changes of reference.
* `Diffeomorph.changeReference_eq_of_smoothAmbientIsotopic` identifies the equivalences induced by
  smoothly ambient isotopic reference diffeomorphisms.
* `TauCeti.MarkedRiemannSurface.equivalent_precomp_iff`: the biholomorphic automorphism criterion
  for a change of marking on a fixed Riemann surface.
* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure`: the smooth almost complex structure
  realized on the reference surface by a marking.
* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure_apply`: the action of the pulled-back
  complex structure on a tangent vector.
* `TauCeti.MarkedRiemannSurface.pullbackComplexStructure_precomp`: naturality under a change
  of marking.
* `TauCeti.MarkedRiemannSurface.equivalent_iff_pullbackComplexStructure`: the source isotopy
  criterion for equivalence in terms of these structures.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.3.
* The `Marking` and `Space` modules in
  [lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller)
  provide comparison interfaces for bundling the carrier and comparing its markings.
* `MarkedMetricQuotient.lean` in the same public reference gives the analogous pullback criterion
  for metrics and homotopy classes.
* The public reference treats changes of marking by orientation-preserving smooth automorphisms
  up to free homotopy. [`MappingClass.lean`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/MappingClass.lean#L98-L216)
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

universe v w uE uH uS

variable {E : Type uE} {H : Type uH} {S : Type uS}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S]

variable [IsManifold I 1 S] in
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

section

variable [IsManifold I 1 S] {o : Manifold.Orientation I S (Fin 2)}

/-- The holomorphic atlas of the carrier of a marked Riemann surface is smooth. -/
instance instIsManifoldTop (X : MarkedRiemannSurface.{v} o) : IsManifold 𝓘(ℂ, ℂ) ∞ X.carrier :=
  X.isManifold.of_ne_zero (n := ∞) one_ne_zero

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

/-- Biholomorphisms that intertwine the markings transport smooth marked equivalence, including
when the new targets are in a different universe. -/
theorem Equivalent.of_marking_intertwining
    {X Y : MarkedRiemannSurface.{v} o} {X' Y' : MarkedRiemannSurface.{w} o}
    (h : X.Equivalent Y) (e : X'.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ X.carrier)
    (d : Y.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y'.carrier)
    (he : ∀ x, e (X'.marking x) = X.marking x) (hd : ∀ x, d (Y.marking x) = Y'.marking x) :
    X'.Equivalent Y' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(e.trans f).trans d, ?_⟩
  have hX : X'.marking.trans (e.restrictScalars ℝ) = X.marking := by
    apply Diffeomorph.ext
    simpa only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_restrictScalars]
      using he
  have hY : Y.marking.trans (d.restrictScalars ℝ) = Y'.marking := by
    apply Diffeomorph.ext
    simpa only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_restrictScalars]
      using hd
  simpa only [← Diffeomorph.toContMDiffMap_trans, Diffeomorph.restrictScalars_trans,
    ← Diffeomorph.trans_assoc, hX, hY] using hf.postcomp (d.restrictScalars ℝ)

/-- Smooth equivalence defines a setoid of marked Riemann surfaces with fixed reference surface. -/
def setoid (o : Manifold.Orientation I S (Fin 2)) : Setoid (MarkedRiemannSurface.{v} o) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, Equivalent.symm, Equivalent.trans⟩

/-- The relation of the marked-surface setoid is smooth equivalence. -/
@[simp]
theorem setoid_r_iff {X Y : MarkedRiemannSurface.{v} o} :
    (setoid o).r X Y ↔ X.Equivalent Y :=
  Iff.rfl

section ChangeReference

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' 1 S']
  {o' : Manifold.Orientation I' S' (Fin 2)}

/-- Change the reference surface by precomposing the marking with an orientation-preserving
diffeomorphism into the original reference surface. -/
@[expose]
def precomp (X : MarkedRiemannSurface.{v} o) (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) : MarkedRiemannSurface.{v} o' :=
  { X with
    marking := φ.trans X.marking
    orientation_preserving := fun x ↦ (X.orientation_preserving (φ x)).comp (hφ x) }

/-- The marking after change of reference is the composite with the source diffeomorphism. -/
@[simp]
theorem precomp_marking (X : MarkedRiemannSurface.{v} o) (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) :
    (X.precomp φ hφ).marking = φ.trans X.marking :=
  rfl

/-- Precomposition with the identity leaves a marked surface unchanged. -/
@[simp]
theorem precomp_refl (X : MarkedRiemannSurface.{v} o) :
    X.precomp (Diffeomorph.refl I S ∞) (by
      simpa only [Diffeomorph.coe_refl] using Manifold.Orientation.isOrientationPreservingAt_id o) =
    X := by
  cases X
  rfl

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' 1 S'']
  {o'' : Manifold.Orientation I'' S'' (Fin 2)}

/-- Precomposing twice agrees with precomposing by the composite reference map. -/
@[simp]
theorem precomp_precomp (X : MarkedRiemannSurface.{v} o)
    (φ : S' ≃ₘ⟮I', I⟯ S) (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationPreservingAt o' ψ x) :
    (X.precomp φ hφ).precomp ψ hψ =
      X.precomp (ψ.trans φ) (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp (hψ x)) :=
  rfl

/-- A common change of reference preserves and reflects smooth marked equivalence. -/
@[simp]
theorem precomp_equivalent_precomp_iff (X Y : MarkedRiemannSurface.{v} o)
    (φ : S' ≃ₘ⟮I', I⟯ S) (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) :
    (X.precomp φ hφ).Equivalent (Y.precomp φ hφ) ↔ X.Equivalent Y := by
  rw [equivalent_iff, equivalent_iff]
  -- Use the original target atlases to compare both sides with the same biholomorphism.
  change (∃ f : X.carrier ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Y.carrier,
    SmoothAmbientIsotopic ((φ.trans X.marking).trans (f.restrictScalars ℝ)).toContMDiffMap
      (φ.trans Y.marking).toContMDiffMap) ↔ _
  refine exists_congr fun f ↦ ?_
  rw [Diffeomorph.trans_assoc, Diffeomorph.toContMDiffMap_trans φ,
    Diffeomorph.toContMDiffMap_trans φ]
  exact SmoothAmbientIsotopic.precomp_iff_of_surjective φ.toContMDiffMap φ.surjective

/-- An orientation-preserving diffeomorphism into the original reference surface gives an
equivalence of marked classes by precomposition of the markings. -/
def _root_.Diffeomorph.changeReference (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) :
    Quotient (setoid.{v} o) ≃ Quotient (setoid.{v} o') :=
  Quotient.congr
    { toFun := fun X ↦ X.precomp φ hφ
      invFun := fun X ↦ X.precomp φ.symm (fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp))
      left_inv := fun X ↦ by
        simp only [precomp_precomp, Diffeomorph.symm_trans_self, precomp_refl]
      right_inv := fun X ↦ by
        simp only [precomp_precomp, Diffeomorph.self_trans_symm, precomp_refl] }
    (fun X Y ↦ setoid_r_iff.trans
      ((precomp_equivalent_precomp_iff X Y φ hφ).symm.trans setoid_r_iff.symm))

/-- On representatives, change of reference precomposes the marking by the reference map. -/
@[simp]
theorem _root_.Diffeomorph.changeReference_mk (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) (X : MarkedRiemannSurface.{v} o) :
    φ.changeReference hφ (Quotient.mk (setoid o) X) = Quotient.mk (setoid o') (X.precomp φ hφ) := by
  rw [Diffeomorph.changeReference, Quotient.congr_mk]
  rfl

/-- The inverse equivalence changes reference along the inverse diffeomorphism. -/
@[simp]
theorem _root_.Diffeomorph.changeReference_symm (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) :
    (Diffeomorph.changeReference.{v} φ hφ).symm =
      φ.symm.changeReference (fun x ↦ (hφ (φ.symm x)).diffeomorph_symm (by simp)) := by
  unfold Diffeomorph.changeReference
  -- The inverse of `Quotient.congr e h` is definitionally the congruence of `e.symm`.
  -- In the congruence here, `φ.symm.symm` reduces to `φ`.
  rfl

/-- Changing reference along a diffeomorphism and then its inverse recovers the original
marked class. -/
theorem _root_.Diffeomorph.changeReference_symm_apply_apply (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x)
    (hφ_symm : ∀ x, o.IsOrientationPreservingAt o' φ.symm x) (q : Quotient (setoid.{v} o)) :
    φ.symm.changeReference hφ_symm (φ.changeReference hφ q) = q := by
  simpa only [Diffeomorph.changeReference_symm] using (φ.changeReference hφ).symm_apply_apply q

/-- Changing reference along the inverse and then along the diffeomorphism recovers the original
marked class. -/
theorem _root_.Diffeomorph.changeReference_apply_symm_apply (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x)
    (hφ_symm : ∀ x, o.IsOrientationPreservingAt o' φ.symm x) (q : Quotient (setoid.{v} o')) :
    φ.changeReference hφ (φ.symm.changeReference hφ_symm q) = q := by
  simpa only [Diffeomorph.changeReference_symm] using (φ.changeReference hφ).apply_symm_apply q

/-- The identity of the reference surface induces the identity on marked classes. -/
@[simp]
theorem _root_.Diffeomorph.changeReference_refl :
    (Diffeomorph.refl I S ∞).changeReference (by
      simpa only [Diffeomorph.coe_refl] using Manifold.Orientation.isOrientationPreservingAt_id o) =
    Equiv.refl (Quotient (setoid.{v} o)) :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun X ↦ by
    rw [Diffeomorph.changeReference_mk, precomp_refl, Equiv.refl_apply]

/-- Change of reference on marked classes is contravariant under composition. -/
@[simp]
theorem _root_.Diffeomorph.changeReference_trans (φ : S' ≃ₘ⟮I', I⟯ S)
    (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationPreservingAt o' ψ x) :
    (Diffeomorph.changeReference.{v} φ hφ).trans (ψ.changeReference hψ) =
      (ψ.trans φ).changeReference (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp (hψ x)) :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun X ↦ by
    simp only [Equiv.trans_apply, Diffeomorph.changeReference_mk, precomp_precomp]

/-- Applying two preserving changes of reference gives the change along the composite. -/
@[simp]
theorem _root_.Diffeomorph.changeReference_changeReference (φ : S' ≃ₘ⟮I', I⟯ S)
    (ψ : S'' ≃ₘ⟮I'', I'⟯ S')
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x)
    (hψ : ∀ x, o''.IsOrientationPreservingAt o' ψ x)
    (q : Quotient (setoid.{v} o)) :
    ψ.changeReference hψ (φ.changeReference hφ q) =
      (ψ.trans φ).changeReference (by
        simpa only [Diffeomorph.coe_trans] using fun x ↦ (hφ (ψ x)).comp (hψ x)) q := by
  simpa only [Equiv.trans_apply] using Equiv.congr_fun (φ.changeReference_trans ψ hφ hψ) q

/-- Smoothly ambient isotopic reference diffeomorphisms induce the same change of reference. -/
theorem _root_.Diffeomorph.changeReference_eq_of_smoothAmbientIsotopic (φ ψ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) (hψ : ∀ x, o'.IsOrientationPreservingAt o ψ x)
    (h : SmoothAmbientIsotopic φ.toContMDiffMap ψ.toContMDiffMap) :
    Diffeomorph.changeReference.{v} φ hφ = ψ.changeReference hψ :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun X ↦ by
    rw [Diffeomorph.changeReference_mk, Diffeomorph.changeReference_mk]
    apply Quotient.sound
    refine setoid_r_iff.mpr ⟨Diffeomorph.refl 𝓘(ℂ, ℂ) X.carrier ∞, ?_⟩
    -- Use the original carrier's atlas on both sides to simplify the identity biholomorphism.
    change SmoothAmbientIsotopic
      ((φ.trans X.marking).trans
        ((Diffeomorph.refl 𝓘(ℂ, ℂ) X.carrier ∞).restrictScalars ℝ)).toContMDiffMap
      (ψ.trans X.marking).toContMDiffMap
    rw [Diffeomorph.restrictScalars_refl, Diffeomorph.trans_refl,
      Diffeomorph.toContMDiffMap_trans, Diffeomorph.toContMDiffMap_trans]
    exact h.postcomp X.marking

end ChangeReference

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

end

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S (Fin 2)}

open SmoothAlmostComplexStructure

/-- The smooth almost complex structure on the reference surface realized by its marking. -/
def pullbackComplexStructure (X : MarkedRiemannSurface.{v} o) :
    SmoothAlmostComplexStructure I S :=
  pullback X.marking.toRestrictScalarsSelfModel (ofComplexManifold ℂ X.carrier)

/-- The structure realized by a marking is the pullback of the carrier's canonical structure. -/
theorem pullbackComplexStructure_def (X : MarkedRiemannSurface.{v} o) :
    X.pullbackComplexStructure =
      pullback X.marking.toRestrictScalarsSelfModel (ofComplexManifold ℂ X.carrier) :=
  (rfl)

/-- At a tangent vector, the structure realized by a marking is conjugation of multiplication
by `i` by the differential of the marking. -/
theorem pullbackComplexStructure_apply (X : MarkedRiemannSurface.{v} o) (x : S)
    (v : TangentSpace I x) :
    X.pullbackComplexStructure x v =
      (mfderiv I 𝓘(ℝ, ℂ) X.marking x).inverse
        (Complex.I * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) X.marking x v)) := by
  rw [X.pullbackComplexStructure_def, pullback_apply, ofComplexManifold_apply_tangentSpace,
    Diffeomorph.coe_toRestrictScalarsSelfModel, smul_eq_mul]

/-- The derivative of a marking intertwines its pulled-back structure with multiplication
by `i`. -/
@[simp]
theorem mfderiv_marking_pullbackComplexStructure_apply (X : MarkedRiemannSurface.{v} o)
    (x : S) (v : TangentSpace I x) :
    (show ℂ from mfderiv I 𝓘(ℝ, ℂ) X.marking x (X.pullbackComplexStructure x v)) =
      Complex.I * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) X.marking x v) := by
  rw [X.pullbackComplexStructure_def, ← Diffeomorph.coe_toRestrictScalarsSelfModel ℝ X.marking,
    mfderiv_pullback_apply, ofComplexManifold_apply_tangentSpace, smul_eq_mul]

/-- The structure realized by a marking is characterized by the intertwining identity for its
derivative on every tangent vector. -/
theorem eq_pullbackComplexStructure_iff (X : MarkedRiemannSurface.{v} o)
    {J : SmoothAlmostComplexStructure I S} :
    J = X.pullbackComplexStructure ↔ ∀ (x : S) (v : TangentSpace I x),
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) X.marking x (J x v)) =
        Complex.I * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) X.marking x v) := by
  rw [X.pullbackComplexStructure_def, eq_pullback_iff]
  refine forall_congr' fun x ↦ forall_congr' fun v ↦ ?_
  rw [ofComplexManifold_apply_tangentSpace, Diffeomorph.coe_toRestrictScalarsSelfModel,
    smul_eq_mul]
  -- The self model's tangent space has underlying type ℂ.
  exact Iff.rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o' : Manifold.Orientation I' S' (Fin 2)} in
/-- Precomposing a marking pulls back its realized structure along the source diffeomorphism. -/
@[simp]
theorem pullbackComplexStructure_precomp (X : MarkedRiemannSurface.{v} o) (φ : S' ≃ₘ⟮I', I⟯ S)
    (hφ : ∀ x, o'.IsOrientationPreservingAt o φ x) :
    (X.precomp φ hφ).pullbackComplexStructure = pullback φ X.pullbackComplexStructure := by
  simp only [pullbackComplexStructure_def, ← pullback_trans]
  -- Unfold the carrier and atlas projections together so that both pullbacks have the same
  -- target manifold and the same canonical structure.
  change pullback ((φ.trans X.marking).toRestrictScalarsSelfModel)
    (ofComplexManifold ℂ X.carrier) = _
  rw [Diffeomorph.toRestrictScalarsSelfModel_trans]

/-- Two marked surfaces are equivalent exactly when their realized almost complex structures
are related by a source diffeomorphism smoothly isotopic to the identity. -/
theorem equivalent_iff_pullbackComplexStructure (X Y : MarkedRiemannSurface.{v} o) :
    X.Equivalent Y ↔ ∃ φ : S ≃ₘ⟮I, I⟯ S,
      SmoothAmbientIsotopic φ.toContMDiffMap (Diffeomorph.refl I S ∞).toContMDiffMap ∧
        pullback φ Y.pullbackComplexStructure = X.pullbackComplexStructure := by
  simp only [X.pullbackComplexStructure_def, Y.pullbackComplexStructure_def]
  let m := X.marking.toRestrictScalarsSelfModel
  let n := Y.marking.toRestrictScalarsSelfModel
  constructor
  · rintro ⟨f, hf⟩
    let fr := f.restrictScalarsSelf ℝ
    refine ⟨(m.trans fr).trans n.symm, ?_, ?_⟩
    · -- Postcomposing by the inverse of the second marking transports the isotopy to the source.
      convert hf.postcomp Y.marking.symm using 1
      · exact ContMDiffMap.ext fun x ↦ by
          simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_trans,
            Function.comp_apply, m, n, fr, Diffeomorph.coe_toRestrictScalarsSelfModel,
            Diffeomorph.coe_toRestrictScalarsSelfModel_symm, Diffeomorph.coe_restrictScalarsSelf,
            Diffeomorph.coe_restrictScalars]
      · exact ContMDiffMap.ext fun x ↦ (Y.marking.symm_apply_apply x).symm
    · rw [← pullback_trans, Diffeomorph.trans_assoc, Diffeomorph.symm_trans_self,
        Diffeomorph.trans_refl, pullback_trans, f.pullback_ofComplexManifold_restrictScalarsSelf]
  · rintro ⟨φ, hφ, hJ⟩
    let fr := (m.symm.trans φ).trans n
    have hfJ : pullback fr (ofComplexManifold ℂ Y.carrier) = ofComplexManifold ℂ X.carrier := by
      dsimp only [fr]
      rw [pullback_trans, pullback_trans, hJ, pullback_symm_pullback]
    refine ⟨fr.ofComplexStructurePullback hfJ, ?_⟩
    -- Postcomposing by the second marking transports the source isotopy to its carrier.
    convert hφ.postcomp Y.marking using 1
    · exact ContMDiffMap.ext fun x ↦ by
        simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_trans,
          Function.comp_apply, Diffeomorph.coe_restrictScalars,
          Diffeomorph.coe_ofComplexStructurePullback, fr, m, n,
          Diffeomorph.coe_toRestrictScalarsSelfModel_symm,
          Diffeomorph.coe_toRestrictScalarsSelfModel, Diffeomorph.symm_apply_apply]
    · exact ContMDiffMap.ext fun x ↦ by
        simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_refl, id_eq]

end MarkedRiemannSurface

end TauCeti
