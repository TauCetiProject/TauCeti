/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal

import TauCeti.Algebra.DirectSum.HomogeneousExtend

/-!
# Linear maps with a sign on each graded piece

Let `M` be a graded module, `T : M → N` a linear map and `s` a function from the degrees to the
signs. The map `G.signTwist s T` is `s μ • T` on the piece of degree `μ`. The signs are arbitrary;
for the signs given by a bilinear pairing, which act on `M` alone, see
`TauCeti.InternalGrading.signOperator`.

## Main definitions

* `TauCeti.InternalGrading.signTwist`: the linear map `T` with the sign `s μ` in degree `μ`.

## Main results

* `TauCeti.InternalGrading.signTwist_apply_of_mem`: the value on a homogeneous element.
* `TauCeti.InternalGrading.apply_mem_of_forall_signTwist_mem`: a map sends a homogeneous submodule
  into a submodule if the map with signs does.
* `LinearMap.IsHomogeneous.signTwist`: signs do not change the degree of a homogeneous map.
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

variable {R M N ι : Type*} [DecidableEq ι] [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (G : InternalGrading R M ι)

/-- The linear map `T` multiplied by the sign `s μ` on the piece of degree `μ`. -/
def signTwist (s : ι → ℤˣ) (T : M →ₗ[R] N) : M →ₗ[R] N :=
  DirectSum.homogeneousExtend G.piece fun μ => s μ • T ∘ₗ (G.piece μ).subtype

/-- On an element `x` of degree `μ`, the map `G.signTwist s T` has the value `s μ • T x`. -/
theorem signTwist_apply_of_mem (s : ι → ℤˣ) (T : M →ₗ[R] N) {μ : ι} {x : M} (hx : x ∈ G.piece μ) :
    G.signTwist s T x = s μ • T x :=
  DirectSum.homogeneousExtend_of_mem G.piece _ hx

/-- Trivial signs do not change a linear map. -/
@[simp]
theorem signTwist_one (T : M →ₗ[R] N) : G.signTwist 1 T = T :=
  G.linearMap_ext fun μ x hx => by simp [G.signTwist_apply_of_mem 1 T hx]

/-- Signs applied one after the other multiply. -/
@[simp]
theorem signTwist_signTwist (s s' : ι → ℤˣ) (T : M →ₗ[R] N) :
    G.signTwist s (G.signTwist s' T) = G.signTwist (s * s') T :=
  G.linearMap_ext fun μ x hx => by simp [G.signTwist_apply_of_mem _ _ hx, mul_smul]

variable {G}

/-- If `T` with signs sends the homogeneous submodule `P` into `L`, then so does `T`. -/
theorem apply_mem_of_forall_signTwist_mem {P : Submodule R M} {L : Submodule R N}
    (hP : DirectSum.SetLike.IsHomogeneous G.piece P) {s : ι → ℤˣ} {T : M →ₗ[R] N}
    (hT : ∀ x ∈ P, G.signTwist s T x ∈ L) {x : M} (hx : x ∈ P) : T x ∈ L := by
  classical
  rw [← DirectSum.sum_support_decompose G.piece x, map_sum]
  refine sum_mem fun μ _ => (L.smul_mem_iff' (s μ)).1 ?_
  rw [← G.signTwist_apply_of_mem s T (DirectSum.decompose G.piece x μ).property]
  exact hT _ (hP μ hx)

/-- A homogeneous linear map with signs is homogeneous of the same degree. -/
theorem _root_.LinearMap.IsHomogeneous.signTwist [Add ι] {H : InternalGrading R N ι} {ν : ι}
    {T : M →ₗ[R] N} (hT : LinearMap.IsHomogeneous T G.piece H.piece ν) (s : ι → ℤˣ) :
    LinearMap.IsHomogeneous (G.signTwist s T) G.piece H.piece ν :=
  LinearMap.isHomogeneous_def.2 fun μ _ hx => by
    rw [G.signTwist_apply_of_mem s T hx]
    exact Submodule.smul_of_tower_mem _ (s μ) (hT.map_mem hx)

end TauCeti.InternalGrading
