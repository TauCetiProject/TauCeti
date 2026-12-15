/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop
public import TauCeti.Geometry.Manifold.Riemannian.Synge.OrthonormalFrameOrientation
public import TauCeti.Geometry.Manifold.Riemannian.Synge.Holonomy
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The orientation character of a manifold and orientation-reversing loops

Let `M` be a `C¹` manifold modelled on a finite-dimensional real normed space `E`, with
`I : ModelWithCorners ℝ E H`. The orientation character of `M` at `x : M` is the orientation
character of its tangent bundle:
`w₁ : π₁(M, x) →* ℤˣ`, sending a loop to the sign of the permutation of the two orientations of
`TₓM` obtained by parallel transporting them around the loop. The main results of this file are:

* `TauCeti.Manifold.Synge.orientable_iff_tangentOrientationCharacter_eq_one`:
  a connected manifold is orientable (`TauCeti.Orientable I M`) exactly when its tangent
  orientation character is trivial.
* `TauCeti.Manifold.Synge.exists_tangentOrientationCharacter_eq_neg_one_of_not_orientable`:
  if `M` is connected and not orientable, there is a fundamental group element with orientation
  character `-1`. This is the loop-existence input to the odd-dimensional Synge argument.
* `TauCeti.Manifold.Synge.exists_path_tangentOrientationCharacter_eq_neg_one`:
  the same stated with an actual loop `γ : Path x x`.
* `TauCeti.Manifold.Synge.not_joined_const_of_tangentOrientationCharacter_eq_neg_one`:
  a loop with orientation character `-1` is not freely homotopic to a constant loop, so its free
  homotopy class is nontrivial. We also record the equivalent statements in terms of
  `ConjClasses`, `ZerothHomotopy` and `pathComponent`.
* `TauCeti.Manifold.Synge.not_joined_const_of_freeLoopOrientationCharacter_eq_neg_one`,
  `TauCeti.Manifold.Synge.freeLoopOrientationCharacter_eq_neg_one_of_joined` and
  `TauCeti.Manifold.Synge.not_mem_pathComponent_const_of_freeLoopOrientationCharacter_eq_neg_one`:
  the same statements for an arbitrary free loop `f : C(S¹, M)`; loops freely homotopic to an
  orientation-reversing free loop again have character `-1`.
* `TauCeti.Manifold.Synge.exists_freeLoop_orientationCharacter_eq_neg_one_and_not_joined_const`:
  there is a free loop with orientation character `-1` and no constant loop in its free homotopy
  class.
* `TauCeti.Manifold.Synge.holonomy_sign_eq_tangentOrientationCharacter`,
  `TauCeti.Manifold.Synge.holonomy_det_neg_of_tangentOrientationCharacter_eq_neg_one`:
  for a `1`-periodic all-time geodesic, the sign of the holonomy determinant is the orientation
  character of its loop (from `TauCeti.Manifold.Synge/Holonomy.lean`).

The orientation character is `TauCeti.VectorBundleOrientationCover.orientationCharacter` for the
tangent bundle `TangentSpace I` of the manifold. The bridge between the sign of the holonomy
determinant and this topological orientation character is obtained in the last section from
`TauCeti.Manifold.Synge/Holonomy.lean`.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section


namespace TauCeti.Manifold.Synge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The **orientation character of the manifold `M` at `x`**: the orientation character of the
tangent bundle. It is a homomorphism `π₁(M, x) →* ℤˣ`. -/
abbrev tangentOrientationCharacter (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (x : M) :
    FundamentalGroup M x →* ℤˣ :=
  TauCeti.VectorBundleOrientationCover.orientationCharacter E
    (fun x : M => TangentSpace I x)
    (Fintype.card_fin (Module.finrank ℝ E)) x

@[simp]
theorem tangentOrientationCharacter_apply (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (x : M) (g : FundamentalGroup M x) :
    tangentOrientationCharacter I x g =
      TauCeti.VectorBundleOrientationCover.orientationCharacter E
    (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) x g :=
  rfl

private theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by
  intro h
  have := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at this

/-- **Orientability is triviality of the orientation character.** A connected manifold is
orientable exactly when its tangent orientation character is trivial. -/
theorem orientable_iff_tangentOrientationCharacter_eq_one [ConnectedSpace M] (x : M) :
    TauCeti.Orientable I M ↔ tangentOrientationCharacter I x = 1 := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  exact (TauCeti.orientable_iff_nonempty_vectorBundleOrientation (I := I) (M := M)).trans
    (TauCeti.VectorBundleOrientation.nonempty_iff_orientationCharacter_eq_one
      (Fintype.card_fin (Module.finrank ℝ E)) x)

/-- **Orientability forces the orientation character to be trivial.** An orientable manifold has
orientation character `1` on every loop. -/
theorem tangentOrientationCharacter_eq_one_of_orientable (h : TauCeti.Orientable I M)
    (x : M) (g : FundamentalGroup M x) :
    tangentOrientationCharacter I x g = 1 := by
  obtain ⟨o⟩ := (TauCeti.orientable_iff_nonempty_vectorBundleOrientation (I := I) (M := M)).mp h
  exact o.orientationCharacter_eq_one (hι := Fintype.card_fin (Module.finrank ℝ E)) (b := x) g

/-- **Existence of an orientation-reversing loop.** If a connected manifold is not orientable,
some loop in the fundamental group has orientation character `-1`. -/
theorem exists_tangentOrientationCharacter_eq_neg_one_of_not_orientable
    [ConnectedSpace M] (h : ¬ TauCeti.Orientable I M) (x : M) :
    ∃ g : FundamentalGroup M x, tangentOrientationCharacter I x g = -1 := by
  have hne : tangentOrientationCharacter I x ≠ 1 := by
    intro h1
    exact h ((orientable_iff_tangentOrientationCharacter_eq_one x).mpr h1)
  by_contra hnone
  apply hne
  refine MonoidHom.ext fun g => ?_
  rcases Int.units_eq_one_or (tangentOrientationCharacter I x g) with h1 | h1
  · simpa using h1
  · exact (hnone ⟨g, h1⟩).elim

/-- **Existence of an orientation-reversing loop, `Path` form.** If a connected manifold is not
orientable, there is a loop `γ : Path x x` whose based homotopy class has orientation character
`-1`. -/
theorem exists_path_tangentOrientationCharacter_eq_neg_one
    [ConnectedSpace M] (h : ¬ TauCeti.Orientable I M) (x : M) :
    ∃ γ : Path x x,
      tangentOrientationCharacter I x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1 := by
  obtain ⟨g, hg⟩ := exists_tangentOrientationCharacter_eq_neg_one_of_not_orientable h x
  refine ⟨Quotient.out g.toPath, ?_⟩
  rwa [FundamentalGroup.fromPath_mk_out g]

/-- **A manifold is non-orientable exactly when an orientation-reversing loop exists.** -/
theorem not_orientable_iff_exists_tangentOrientationCharacter_eq_neg_one
    [ConnectedSpace M] (x : M) :
    ¬ TauCeti.Orientable I M ↔
      ∃ g : FundamentalGroup M x, tangentOrientationCharacter I x g = -1 := by
  refine ⟨fun h ↦ exists_tangentOrientationCharacter_eq_neg_one_of_not_orientable h x, ?_⟩
  rintro ⟨g, hg⟩ hO
  have h1 := tangentOrientationCharacter_eq_one_of_orientable hO x g
  rw [h1] at hg
  exact neg_one_ne_one_units hg.symm

/-! ### Nontriviality of the free homotopy class -/

/-- A fundamental group element with orientation character `-1` is not the identity. -/
theorem tangentOrientationCharacter_ne_one_of_eq_neg_one {x : M} {g : FundamentalGroup M x}
    (hg : tangentOrientationCharacter I x g = -1) : g ≠ 1 := by
  intro h1
  rw [h1, map_one] at hg
  exact neg_one_ne_one_units hg.symm

/-- A fundamental group element with orientation character `-1` is not conjugate to the
identity. -/
theorem not_isConj_one_of_tangentOrientationCharacter_eq_neg_one {x : M}
    {g : FundamentalGroup M x} (hg : tangentOrientationCharacter I x g = -1) :
    ¬ IsConj g 1 := by
  intro h
  exact tangentOrientationCharacter_ne_one_of_eq_neg_one hg (isConj_one_left.mp h)

/-- The conjugacy class of a fundamental group element with orientation character `-1` is
nontrivial. -/
theorem conjClasses_mk_ne_one_of_tangentOrientationCharacter_eq_neg_one {x : M}
    {g : FundamentalGroup M x} (hg : tangentOrientationCharacter I x g = -1) :
    ConjClasses.mk g ≠ ConjClasses.mk (1 : FundamentalGroup M x) := by
  intro h
  exact not_isConj_one_of_tangentOrientationCharacter_eq_neg_one hg
    (ConjClasses.mk_eq_mk_iff_isConj.mp h)

/-- **An orientation-reversing loop is not freely homotopic to a constant loop.** The free loop
`γ.toCircle` is not joined in `C(S¹, M)` to any constant loop. -/
theorem not_joined_const_of_tangentOrientationCharacter_eq_neg_one {x : M} (γ : Path x x)
    (hγ : tangentOrientationCharacter I x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1)
    (y : M) : ¬ Joined γ.toCircle (ContinuousMap.const Circle y) := by
  intro h
  have hfree :
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) γ.toCircle =
        TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) (ContinuousMap.const Circle y) :=
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined
      (Fintype.card_fin (Module.finrank ℝ E)) h
  rw [TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle,
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_const] at hfree
  change tangentOrientationCharacter I x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 at hfree
  rw [hγ] at hfree
  exact neg_one_ne_one_units hfree

/-- **An orientation-reversing free loop is not freely homotopic to a constant loop.** The free
loop `f` is not joined in `C(S¹, M)` to any constant loop. -/
theorem not_joined_const_of_freeLoopOrientationCharacter_eq_neg_one {f : C(Circle, M)}
    (hf : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1)
    (y : M) : ¬ Joined f (ContinuousMap.const Circle y) := by
  intro h
  have hfree :
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) f =
        TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) (ContinuousMap.const Circle y) :=
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined
      (Fintype.card_fin (Module.finrank ℝ E)) h
  rw [hf, TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_const] at hfree
  exact neg_one_ne_one_units hfree

/-- **The orientation character is a free homotopy invariant.** Loops in the free homotopy class
of an orientation-reversing free loop also have orientation character `-1`. -/
theorem freeLoopOrientationCharacter_eq_neg_one_of_joined {f g : C(Circle, M)}
    (hf : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1)
    (h : Joined f g) :
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) g = -1 := by
  have hfg :
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) f =
        TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) g :=
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined
      (Fintype.card_fin (Module.finrank ℝ E)) h
  rw [← hfg]
  exact hf

/-- **From a free loop to its based loop.** If a free loop `f : C(S¹, M)` has orientation
character `-1`, then the class of the based loop `f.toBasedLoop` at `f 1` has orientation
character `-1` as well. This is the bridge from the free loop form of the existence statement to
the based-loop form used for holonomy. -/
theorem tangentOrientationCharacter_toBasedLoop_eq_neg_one {f : C(Circle, M)}
    (hf : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1) :
    tangentOrientationCharacter I (f 1)
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk f.toBasedLoop)) = -1 := by
  have h :
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) f.toBasedLoop.toCircle =
        (TauCeti.VectorBundleOrientationCover.orientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) (f 1))
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk f.toBasedLoop)) :=
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle
      (Fintype.card_fin (Module.finrank ℝ E)) f.toBasedLoop
  rw [ContinuousMap.toBasedLoop_toCircle] at h
  rw [tangentOrientationCharacter_apply]
  exact h.symm.trans hf

/-- **The free homotopy class of an orientation-reversing free loop is nontrivial**: such a free
loop is not in the path component of any constant loop. -/
theorem not_mem_pathComponent_const_of_freeLoopOrientationCharacter_eq_neg_one {f : C(Circle, M)}
    (hf : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1)
    (y : M) : f ∉ pathComponent (ContinuousMap.const Circle y) := by
  rw [mem_pathComponent_iff]
  exact fun h ↦ not_joined_const_of_freeLoopOrientationCharacter_eq_neg_one hf y h.symm

/-- The path component of an orientation-reversing free loop is a nonzero element of
`π₀(C(S¹, M))`: it differs from the class of every constant loop. -/
theorem zerothHomotopy_ne_const_of_freeLoopOrientationCharacter_eq_neg_one {f : C(Circle, M)}
    (hf : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1)
    (y : M) : ZerothHomotopy.mk f ≠ ZerothHomotopy.mk (ContinuousMap.const Circle y) := by
  intro h
  exact not_joined_const_of_freeLoopOrientationCharacter_eq_neg_one hf y
    (ZerothHomotopy.mk_eq_mk_iff.mp h)

/-- **The free homotopy class of an orientation-reversing loop is nontrivial**: it is not the
path component of any constant loop in the free loop space. -/
theorem not_mem_pathComponent_const_of_tangentOrientationCharacter_eq_neg_one {x : M}
    (γ : Path x x)
    (hγ : tangentOrientationCharacter I x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1)
    (y : M) : γ.toCircle ∉ pathComponent (ContinuousMap.const Circle y) := by
  rw [mem_pathComponent_iff]
  exact fun h ↦ not_joined_const_of_tangentOrientationCharacter_eq_neg_one γ hγ y h.symm

/-- **The free homotopy class of an orientation-reversing loop is a nonzero element of
`π₀(C(S¹, M))`**: it differs from the class of every constant loop. -/
theorem zerothHomotopy_toCircle_ne_const_of_tangentOrientationCharacter_eq_neg_one {x : M}
    (γ : Path x x)
    (hγ : tangentOrientationCharacter I x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1)
    (y : M) :
    ZerothHomotopy.mk γ.toCircle ≠ ZerothHomotopy.mk (ContinuousMap.const Circle y) := by
  intro h
  exact not_joined_const_of_tangentOrientationCharacter_eq_neg_one γ hγ y
    (ZerothHomotopy.mk_eq_mk_iff.mp h)

/-- **Existence of an orientation-reversing free loop.** On a connected non-orientable manifold
there is a free loop with orientation character `-1`. -/
theorem exists_freeLoop_orientationCharacter_eq_neg_one [ConnectedSpace M]
    (h : ¬ TauCeti.Orientable I M) (x : M) :
    ∃ f : C(Circle, M),
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1 := by
  obtain ⟨γ, hγ⟩ := exists_path_tangentOrientationCharacter_eq_neg_one h x
  refine ⟨γ.toCircle, ?_⟩
  rw [TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle]
  change tangentOrientationCharacter I x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1
  exact hγ

/-- **Existence of a nontrivial free homotopy class with orientation character `-1`.** On a
connected non-orientable manifold there is a free loop whose orientation character is `-1` and
which is not freely homotopic to any constant loop. -/
theorem exists_freeLoop_orientationCharacter_eq_neg_one_and_not_joined_const
    [ConnectedSpace M] (h : ¬ TauCeti.Orientable I M) (x : M) :
    ∃ f : C(Circle, M),
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1 ∧
      ∀ y : M, ¬ Joined f (ContinuousMap.const Circle y) := by
  obtain ⟨γ, hγ⟩ := exists_path_tangentOrientationCharacter_eq_neg_one h x
  refine ⟨γ.toCircle, ?_, fun y ↦ ?_⟩
  · rw [TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle]
    change tangentOrientationCharacter I x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1
    exact hγ
  · exact not_joined_const_of_tangentOrientationCharacter_eq_neg_one γ hγ y

/-! ### The sign of the holonomy determinant is the orientation character -/

section HolonomyBridge

open TauCeti.Manifold

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {γ : ℝ → M}

/-- **The sign of the holonomy determinant is the tangent orientation character.** For a
`1`-periodic all-time geodesic `γ`, the sign of the determinant of its holonomy isometry
`T_{γ 0} → T_{γ 0}` equals the orientation character of the loop `t ↦ γ t`. -/
theorem holonomy_sign_eq_tangentOrientationCharacter (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    (if 0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0))
      then (1 : ℤˣ) else -1) =
      tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) := by
  simpa only [tangentOrientationCharacter_apply] using
    holonomy_sign_eq_orientationCharacter (I := I) (γ := γ) hγ hper

/-- The holonomy of a `1`-periodic all-time geodesic preserves orientation exactly when the
tangent orientation character of its loop is trivial. -/
theorem holonomy_det_pos_iff_tangentOrientationCharacter_eq_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) ↔
      tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = 1 := by
  simpa only [tangentOrientationCharacter_apply] using
    holonomy_det_pos_iff_orientationCharacter_eq_one (I := I) (γ := γ) hγ hper

/-- **An orientation-reversing geodesic loop has negative holonomy determinant.** -/
theorem holonomy_det_neg_of_tangentOrientationCharacter_eq_neg_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0)
    (hchar : tangentOrientationCharacter I (γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1) :
    LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0 :=
  holonomy_det_neg_of_orientationCharacter_eq_neg_one (I := I) (γ := γ) hγ hper
    (by simpa only [tangentOrientationCharacter_apply] using hchar)

/-- The holonomy determinant is negative exactly for loops of orientation character `-1`. -/
theorem holonomy_det_neg_iff_tangentOrientationCharacter_eq_neg_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0 ↔
      tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1 := by
  simpa only [tangentOrientationCharacter_apply] using
    holonomy_det_neg_iff_orientationCharacter_eq_neg_one (I := I) (γ := γ) hγ hper

end HolonomyBridge

end TauCeti.Manifold.Synge
