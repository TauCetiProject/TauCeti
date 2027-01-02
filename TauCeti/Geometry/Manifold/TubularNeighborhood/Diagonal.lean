/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Diagonal.Orientation
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass

/-!
# A tube around the diagonal

The diagonal of a smooth manifold `X` without boundary, not necessarily compact, is the core of a
tube: there are a vector bundle over `X` with fibre the model space of `X` and an open embedding of
its total space into `X × X` restricting to the diagonal on the zero section. The bundle is the
normal bundle of the diagonal, and it has an orientation when `X` is orientable.

## Main results

* `TauCeti.SmoothEmbedding.exists_tube_diagonal`: a tube around the diagonal.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11.
-/

public section

open Bundle Module Set Topology

namespace TauCeti.SmoothEmbedding

open scoped _root_.Manifold ContDiff

variable {X EX H : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace H]
  (I : ModelWithCorners ℝ EX H) [I.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]

include I in
/-- **A tube around the diagonal.** There are a vector bundle over `X` with fibre the model space
and an open embedding of its total space into `X × X` restricting to the diagonal on the zero
section. For an orientable `X` the bundle has an orientation. -/
theorem exists_tube_diagonal {n : ℕ} (hn : finrank ℝ EX = n) :
    ∃ (E : X → Type) (_ : ∀ x, AddCommGroup (E x)) (_ : ∀ x, Module ℝ (E x))
      (_ : TopologicalSpace (TotalSpace EX E)) (_ : ∀ x, TopologicalSpace (E x))
      (_ : FiberBundle EX E) (_ : VectorBundle ℝ EX E) (Φ : C(TotalSpace EX E, X × X)),
      IsOpenEmbedding Φ ∧ (∀ x, Φ (zeroSection EX E x) = (x, x)) ∧
        (Orientable I X → Nonempty (VectorBundleOrientation EX E (Fin n))) := by
  let δ : SmoothEmbedding I (I.prod I) ∞ X (X × X) := SmoothEmbedding.diagonal
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ EX = finrank ℝ (EX × EX) - finrank ℝ EX := by simp [finrank_prod]
  let := δ.instTopologicalSpaceNormalBundle (K := EX) h0
  let := δ.normalSpaceFiberBundle h0 hdim
  have := δ.normalSpaceVectorBundle h0 hdim
  refine ⟨fun x ↦ δ.isImmersion.NormalSpace x h0, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, δ.tube hdim, δ.isOpenEmbedding_tube hdim,
    fun x ↦ (δ.tube_zeroSection hdim x).trans (SmoothEmbedding.diagonal_apply x), fun _ ↦ ?_⟩
  obtain ⟨o'⟩ := Orientable.nonempty_orientation (I := I) (M := X)
  exact ⟨SmoothEmbedding.diagonalNormalOrientation (o'.reindex (finCongr hn))⟩

end TauCeti.SmoothEmbedding
