/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Irreducible.Covering.Basic
public import TauCeti.Geometry.Manifold.Orientation.Basic

/-!
# Supplied-cover consumers of irreducibility descent

These ordinary imports exercise arbitrary supplied Euclidean and spherical covers,
finite covers, smooth orientable boundaryless three-manifolds, successive coverings,
and homeomorphism transport. The filling statements retain their exact standard
disk boundary equations. The identity sphere cover is only a consistency check.
-/

public section

open Set Topology Metric
open scoped Manifold ContDiff

universe u

section EuclideanCover

variable {N M : Type u} [TopologicalSpace N] [TopologicalSpace M] [T2Space M]

-- No finite-fibre, regularity, compactness, or simply connected total-space assumption.
example {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (e : N ≃ₜ EuclideanSpace ℝ (Fin 3)) : TauCeti.IsSphereBoundsBall M :=
  hp.isSphereBoundsBall_of_homeomorph_euclideanSpace hs e

example {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (e : N ≃ₜ (TopCat.sphere 3 : TopCat.{u})) : TauCeti.IsSphereBoundsBall M :=
  hp.isSphereBoundsBall_of_homeomorph_topCatSphere hs e

example {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (e : N ≃ₜ EuclideanSpace ℝ (Fin 3))
    (f : C((TopCat.sphere 2 : TopCat.{u}), M)) (hf : IsClosedEmbedding f)
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f) :
    ∃ b : C((TopCat.disk 3 : TopCat.{u}), M), IsClosedEmbedding b ∧
      b.comp (TopCat.diskBoundaryInclusion 3).hom = f :=
  (TauCeti.isSphereBoundsBall_iff M).mp
    (hp.isSphereBoundsBall_of_homeomorph_euclideanSpace hs e) f hf hflat

end EuclideanCover

section FiniteCover

variable {N M : Type u} [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

example {p : N → M} (hp : TauCeti.IsFiniteCover p) (hN : TauCeti.IsSphereBoundsBall N) :
    TauCeti.IsSphereBoundsBall M := hp.isSphereBoundsBall hN

end FiniteCover

section SmoothCover

-- The topological theorem applies directly to the native smooth manifold model.
example {N M : Type u} [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M]
    [TauCeti.Orientable (𝓡 3) M]
    {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hN : TauCeti.IsSphereBoundsBall N) : TauCeti.IsSphereBoundsBall M :=
  hp.isSphereBoundsBall hs hN

end SmoothCover

section Transport

variable {N L M : Type u} [TopologicalSpace N] [TopologicalSpace L] [TopologicalSpace M]
    [T2Space M]

example [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    {p : N → L} {q : L → M} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hps : Function.Surjective p) (hqs : Function.Surjective q)
    (hN : TauCeti.IsSphereBoundsBall N)
    (f : C((TopCat.sphere 2 : TopCat.{u}), M)) (hf : IsClosedEmbedding f)
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f) :
    ∃ b : C((TopCat.disk 3 : TopCat.{u}), M), IsClosedEmbedding b ∧
      b.comp (TopCat.diskBoundaryInclusion 3).hom = f :=
  (TauCeti.isSphereBoundsBall_iff M).mp
    (hp.isSphereBoundsBall_comp hq hps hqs hN) f hf hflat

example {p : N → M} (hp : IsCoveringMap p) (e : M ≃ₜ L) :
    IsCoveringMap (e ∘ p) := hp.homeomorph_comp e

example {p : N → M} (hp : IsCoveringMap p) (e : L ≃ₜ N) :
    IsCoveringMap (p ∘ e) := hp.comp_homeomorph e

example [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {p : N → M} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hN : TauCeti.IsSphereBoundsBall N) (e : M ≃ₜ L)
    (f : C((TopCat.sphere 2 : TopCat.{u}), M))
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f) :
    ∃ b : C((TopCat.disk 3 : TopCat.{u}), L), IsClosedEmbedding b ∧
      b.comp (TopCat.diskBoundaryInclusion 3).hom = e.toContinuousMap.comp f :=
  hp.exists_disk_extension_homeomorph_comp hs hN e f hflat

end Transport

example : TauCeti.IsSphereBoundsBall (TopCat.sphere.{u} 3) :=
  IsCoveringMap.id.isSphereBoundsBall_of_homeomorph_topCatSphere
    Function.surjective_id (Homeomorph.refl _)

example : ¬ TauCeti.IsSphereBoundsBall (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TauCeti.not_isSphereBoundsBall_circle_prod_sphere
