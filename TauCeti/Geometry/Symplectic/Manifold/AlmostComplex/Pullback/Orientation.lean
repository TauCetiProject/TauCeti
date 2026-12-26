/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Topology

/-!
# Pullback of orientation-compatible almost complex structures

A smooth almost complex structure is compatible with a surface orientation when every tangent
basis of the form `(v, J v)` is positive. The differential of an orientation-preserving
diffeomorphism identifies the adapted bases and their orientations under pullback. Pullback
then gives a homeomorphism between the compatible loci in the covering-frame topologies.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.IsOrientationCompatible.pullback` transports
  compatibility along an orientation-preserving smooth diffeomorphism.
* `TauCeti.SmoothAlmostComplexStructure.pullbackOrientationCompatibleHomeomorph` is the restricted
  pullback homeomorphism for an orientation-preserving diffeomorphism between surfaces.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section

variable {E' H' N : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Pullback along an orientation-preserving smooth diffeomorphism preserves compatibility with
the surface orientations. -/
theorem IsOrientationCompatible.pullback {o : Manifold.Orientation I M (Fin 2)}
    {o' : Manifold.Orientation I' N (Fin 2)} {J : SmoothAlmostComplexStructure I' N}
    (hJ : J.IsOrientationCompatible o') (f : M ≃ₘ⟮I, I'⟯ N)
    (hf : ∀ x, o.IsOrientationPreservingAt o' f x) :
    (J.pullback f).IsOrientationCompatible o := by
  refine isOrientationCompatible_iff.mpr fun x b hb ↦ ?_
  obtain ⟨e, he, _⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff o o' f x).mp (hf x)
  have hdb (i : Fin 2) : mfderiv I I' f x (b i) = b.map e.toLinearEquiv i := by
    simp only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, ← he,
      ContinuousLinearEquiv.coe_coe]
  -- The derivative takes an adapted basis to an adapted basis and preserves its orientation.
  refine ((Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b _ hdb).mp (hf x)).mpr
    (isOrientationCompatible_iff.mp hJ (f x) (b.map e.toLinearEquiv) ?_)
  rw [← hdb 1, ← hdb 0, hb, mfderiv_pullback_apply]

end

open Bundle Set TopologicalSpace

variable (o : Manifold.Orientation I M (Fin 2))

variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

variable {E' H' N κ : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (o' : Manifold.Orientation I' N (Fin 2))
  (e' : κ → Trivialization (E' →L[ℝ] E')
    (π (E' →L[ℝ] E') (fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens N) (hU' : ∀ j, (U' j : Set N) ⊆ (e' j).baseSet)

/-- Pullback by an orientation-preserving diffeomorphism is a homeomorphism between the
orientation-compatible loci in the respective covering-frame topologies. -/
noncomputable def pullbackOrientationCompatibleHomeomorph (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcover' : ∀ y, ∃ j, y ∈ U' j)
    (f : M ≃ₘ⟮I, I'⟯ N) (hf : ∀ x, o.IsOrientationPreservingAt o' f x) :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    OrientationCompatible o' ≃ₜ OrientationCompatible o := by
  let _ := frameTopology e' U' hU'
  let _ := frameTopology e U hU
  let F := (isHomeomorph_pullback_frameTopology e U hU e' U' hU' hcover hcover' f).homeomorph
  refine F.subtype fun J ↦ ?_
  simp only [F, IsHomeomorph.homeomorph_apply]
  refine ⟨fun hJ ↦ hJ.pullback f hf, fun hJ ↦ ?_⟩
  have hinv (y : N) : o'.IsOrientationPreservingAt o f.symm y :=
    (hf (f.symm y)).diffeomorph_symm (by simp)
  simpa only [pullback_symm_pullback] using hJ.pullback f.symm hinv

/-- On underlying structures, the restricted homeomorphism applies the usual pullback. -/
@[simp]
theorem coe_pullbackOrientationCompatibleHomeomorph_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcover' : ∀ y, ∃ j, y ∈ U' j) (f : M ≃ₘ⟮I, I'⟯ N)
    (hf : ∀ x, o.IsOrientationPreservingAt o' f x) (J : OrientationCompatible o') :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    (pullbackOrientationCompatibleHomeomorph o e U hU o' e' U' hU' hcover hcover' f hf J :
      SmoothAlmostComplexStructure I M) = J.val.pullback f := by
  let _ := frameTopology e' U' hU'
  let _ := frameTopology e U hU
  rw [pullbackOrientationCompatibleHomeomorph, Homeomorph.subtype_apply_coe,
    IsHomeomorph.homeomorph_apply]

end TauCeti.SmoothAlmostComplexStructure
