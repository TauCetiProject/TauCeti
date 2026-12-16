/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant
import TauCeti.Topology.VectorBundle.Orientation.Cover

/-!
# Orientation of a continuous orthonormal frame

A continuous family of orthonormal tangent frames along a curve has locally constant orientation
with respect to a fixed manifold orientation. The proof pulls back the clopen section of the
orientation double cover cut out by the orientation; on a connected parameter space this pullback
is all of the parameter space.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- A continuous family of orthonormal tangent frames along a curve has the same orientation at
every parameter as it has at `0`. -/
theorem orientation_eq_of_continuous_orthonormalBasis {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) {γ : ℝ → M}
    (e : ∀ t, OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ t)))
    (hγ : Continuous γ)
    (he : ∀ i, Continuous fun t ↦ (⟨γ t, e t i⟩ : TangentBundle I M))
    (h0 : (e 0).toBasis.orientation = o.orientationAt (γ 0)) (t : ℝ) :
    (e t).toBasis.orientation = o.orientationAt (γ t) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let S : Set (TauCeti.VectorBundleOrientationCover E
      (fun x : M => TangentSpace I x) (Fin m)) :=
    {p | p.orientation = o.toVectorBundleOrientation p.proj}
  let f : ℝ → TauCeti.VectorBundleOrientationCover E
      (fun x : M => TangentSpace I x) (Fin m) :=
    fun s ↦ ⟨γ s, (e s).toBasis.orientation⟩
  have hf : Continuous f := by
    refine TauCeti.VectorBundleOrientationCover.continuous_mk_basis_orientation
      (F := E) (E := fun x : M => TangentSpace I x) (ι := Fin m) hγ
      (fun s ↦ (e s).toBasis) (fun i ↦ ?_)
    simpa using he i
  have hS : IsClopen S :=
    o.toVectorBundleOrientation.isClopen_setOf_orientation_eq o.card_eq
  have hpre : IsClopen (f ⁻¹' S) := hS.preimage hf
  have hmem0 : 0 ∈ f ⁻¹' S := by
    simpa [f, S] using h0
  have hpre_univ : f ⁻¹' S = Set.univ := hpre.eq_univ ⟨0, hmem0⟩
  have ht : t ∈ f ⁻¹' S := by
    rw [hpre_univ]
    exact Set.mem_univ t
  simpa [f, S] using ht

/-- The linear isometry sending one orthonormal basis to another has positive determinant when
the two bases have the same orientation. -/
theorem det_pos_of_orthonormalBasis_orientation_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b0 b1 : OrthonormalBasis ι ℝ V)
    (h : b1.toBasis.orientation = b0.toBasis.orientation) :
    0 < LinearMap.det
      (((b0.equiv b1 (Equiv.refl ι)).toLinearEquiv : V →ₗ[ℝ] V)) := by
  change 0 < LinearMap.det (b0.equiv b1 (Equiv.refl ι)).toLinearIsometry.toLinearMap
  rw [OrthonormalBasis.det_equiv_refl]
  exact (Module.Basis.orientation_eq_iff_det_pos b0.toBasis b1.toBasis).mp h.symm

end TauCeti.Manifold
