/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Riemannian

/-!
# The normal exponential of a smooth embedding

For a smooth embedding into a finite-dimensional Riemannian manifold, every intrinsic normal
class has a unique representative orthogonal to the tangent space of the embedded submanifold.
The **normal exponential** sends that representative through the ambient Riemannian exponential.
Its natural domain consists of the classes whose representatives lie in the domain of the
ambient exponential map. This domain contains the zero section and is star-convex in each fibre.

The definitions use only the individual normal spaces of a `C^n` embedding with `n ≠ 0`.
The model fibre `P` of the total space is arbitrary. A `C²` ambient manifold with a `C¹` metric
suffices to define the map. For a `C³` ambient manifold with a `C²` metric it restricts to the
original embedding on the zero section, even with boundary and without a Hausdorff assumption.

The Riemannian tubular neighbourhood theorem uses a restriction of the normal exponential
that maps a neighbourhood of the zero section diffeomorphically onto a neighbourhood of
the embedded submanifold.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
* M. W. Hirsch, *Differential Topology*, Chapter 4, Theorem 6.3.
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)

section Domain

variable [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-! ### The natural domain -/

/-- The intrinsic normal classes whose orthogonal representatives lie in the domain of the
ambient Riemannian exponential. -/
def normalExpDomain : Set (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :=
  {p | f.normalRepresentative p.proj hn p.snd ∈ Manifold.expDomain J N (f p.proj)}

/-- Membership in the natural normal-exponential domain means that the orthogonal representative
lies in the natural domain of the ambient exponential at its base point. -/
@[simp]
theorem mem_normalExpDomain (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    p ∈ f.normalExpDomain hn ↔
      f.normalRepresentative p.proj hn p.snd ∈ Manifold.expDomain J N (f p.proj) :=
  Iff.rfl

/-- On an orthogonal normal fibre, the normal-exponential domain is the preimage of the
ambient exponential domain under the inclusion into the tangent space. -/
theorem normalExpDomain_fiber_eq_preimage (x : M) :
    {v : (f.isImmersion.tangentRange x hn)ᗮ |
      ⟨x, f.isImmersion.normalClass x hn v⟩ ∈ f.normalExpDomain (P := P) hn} =
      Subtype.val ⁻¹' Manifold.expDomain J N (f x) := by
  ext v
  simp only [mem_ofPred_eq, mem_normalExpDomain, normalRepresentative_normalClass,
    Submodule.starProjection_mem_subspace_eq_self, mem_preimage]

/-- The zero normal class at every point lies in the natural domain of the normal exponential. -/
theorem zeroSection_mem_normalExpDomain (x : M) :
    zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x ∈ f.normalExpDomain hn := by
  simp only [mem_normalExpDomain, zeroSection_snd, map_zero, Manifold.zero_mem_expDomain]

/-- Every fibre slice of the natural normal-exponential domain is star-convex at zero. -/
theorem starConvex_normalExpDomain_fiber (x : M) :
    StarConvex ℝ 0
      {v : f.isImmersion.NormalSpace x hn | ⟨x, v⟩ ∈ f.normalExpDomain (P := P) hn} := by
  -- The set of classes in this fibre is the preimage under the linear representative map.
  simp only [mem_normalExpDomain]
  refine StarConvex.linear_preimage (f.normalRepresentative x hn).toLinearMap
    (s := Manifold.expDomain J N (f x)) ?_
  rw [map_zero]
  exact Manifold.starConvex_expDomain (f x)

end Domain

/-! ### The normal exponential -/

section Definition

variable [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y)]

/-- The normal exponential sends an intrinsic normal class to the ambient exponential of its
orthogonal representative. On a boundaryless ambient manifold it takes the value `f x` outside
its natural domain over `x`. -/
def normalExp (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) : N :=
  Manifold.riemannianExp J N (f p.proj) (f.normalRepresentative p.proj hn p.snd)

/-- The normal exponential is the ambient Riemannian exponential of the orthogonal
representative. -/
theorem normalExp_apply (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    f.normalExp hn p =
      Manifold.riemannianExp J N (f p.proj) (f.normalRepresentative p.proj hn p.snd) :=
  (rfl)

/-- On the class of an ambient tangent vector, the normal exponential uses its orthogonal
projection to the normal directions. -/
@[simp]
theorem normalExp_normalClass (x : M) (v : TangentSpace J (f x)) :
    f.normalExp (P := P) hn ⟨x, f.isImmersion.normalClass x hn v⟩ =
      Manifold.riemannianExp J N (f x)
        ((Submodule.orthogonal (f.isImmersion.tangentRange x hn)).starProjection v) := by
  simp only [normalExp_apply, normalRepresentative_normalClass]

/-- On an orthogonal normal vector, the normal exponential agrees with the ambient
Riemannian exponential without an additional projection. -/
-- The general normal-class and orthogonal-projection simp lemmas already normalize this.
theorem normalExp_normalClass_orthogonal (x : M) (v : (f.isImmersion.tangentRange x hn)ᗮ) :
    f.normalExp (P := P) hn ⟨x, f.isImmersion.normalClass x hn v⟩ =
      Manifold.riemannianExp J N (f x) v := by
  simp only [normalExp_normalClass, Submodule.starProjection_mem_subspace_eq_self]

end Definition

variable [IsManifold J 3 N]
  [IsContMDiffRiemannianBundle J 2 V (fun y : N ↦ TangentSpace J y)] in
/-- The normal exponential sends the zero section to the original embedding. -/
@[simp]
theorem normalExp_zeroSection (x : M) :
    f.normalExp hn (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) = f x := by
  rw [normalExp_apply]
  exact Bundle.riemannianExp_fiberwise_zeroSection (fun x ↦ f.normalRepresentative x hn) x

variable [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- Outside its natural domain, the normal exponential takes the value of the embedding at
the base point. -/
@[simp]
theorem normalExp_of_notMem_normalExpDomain [J.Boundaryless]
    {p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)}
    (hp : p ∉ f.normalExpDomain hn) : f.normalExp hn p = f p.proj := by
  rw [normalExp_apply]
  exact Manifold.riemannianExp_of_notMem_expDomain (mt (f.mem_normalExpDomain hn p).2 hp)

end TauCeti.SmoothEmbedding
