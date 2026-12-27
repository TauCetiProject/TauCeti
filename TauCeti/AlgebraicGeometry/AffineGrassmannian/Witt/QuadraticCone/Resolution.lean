/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Splitting
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.QuadraticCone.Chart
import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Picard
import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.ShortExact

/-!
# The Demazure resolution of the quadratic cone

The quadratic cone `x ^ 2 = y z` is a chart of the bounded piece `Gr_{≤(2,0)}` of the Witt vector
affine Grassmannian of `GL₂` (`TauCeti.AffineGrassmannian.quadraticConeChart`). This file describes
the Demazure resolution `D_{(2,0)}` of `Gr_{≤(2,0)}` over a perfect ring `S` of characteristic `p`.

A point of `D_{(2,0)}` is a chain `W(S)² = L 0 ⊇ L 1 ⊇ L 2`. The first step `L 1` is a line `K` in
`S²` with invertible quotient, that is, a point of the projective line
(`TauCeti.AffineGrassmannian.wittFirstStep_bijective`). There `K` is the tautological line `𝒪(-1)`,
and `S² ⧸ K` is its inverse `𝒪(1)`
(`TauCeti.AffineGrassmannian.nonempty_wittFirstStep_tensor_quotient_linearEquiv`). The second step
is a quotient of rank one of `L 1 ⧸ p L 1`, and the Teichmüller splitting identifies this module
with `K × S² ⧸ K`. So the fibres of `D_{(2,0)} → D_{(1,0)}` are those of the projective bundle of
`𝒪(-1) ⊕ 𝒪(1)` over the projective line
(`isFiber_wittDemazureResolutionReductionFiberMap_wittLatticeSplitting_quadraticCone`).

The map `D_{(2,0)} → Gr_{≤(2,0)}` sends a chain to `L 2`. The chains over the vertex of the cone are
those whose second step is the summand `S² ⧸ K`
(`TauCeti.AffineGrassmannian.lattice_eq_quadraticConeLattice_zero_iff`). So over each line `K` there
is one of them, given by the quotient `K` of `K × S² ⧸ K`.

## Main results

* `TauCeti.AffineGrassmannian.nonempty_wittFirstStep_tensor_quotient_linearEquiv`: the line `K` and
  its quotient `S² ⧸ K` are inverse to each other.
* `TauCeti.AffineGrassmannian.lattice_eq_quadraticConeLattice_zero_iff`: the chains over the vertex.
* `isFiber_wittDemazureResolutionReductionFiberMap_wittLatticeSplitting_quadraticCone`:
  the fibres of `D_{(2,0)} → D_{(1,0)}`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B, B.10–B.11.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open CategoryTheory Finset Module TensorProduct TauCeti.CommAlgCat
open scoped Module.Grassmannian

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Ring

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))] {μ : Fin 2 → ℕ}
  (x : DemazureSublattice (Ideal.span {(p : WittVector p S)}) μ
    (standard (WittVector p S) (Localization.Away (p : WittVector p S)) (Fin 2)))

/-- **The first step and its quotient are inverse lines.** If exactly one part of `μ` is nonzero,
the first step `K ⊆ S²` satisfies `K ⊗ S² ⧸ K ≅ S`, as both sides are the determinant of `S²`. -/
theorem nonempty_wittFirstStep_tensor_quotient_linearEquiv (hμ : #{j | 0 < μ j} = 1) :
    Nonempty ((wittFirstStep x).toSubmodule ⊗[S]
      ((Fin 2 → S) ⧸ (wittFirstStep x).toSubmodule) ≃ₗ[S] S) := by
  have := invertible_wittFirstStep (x := x) (by simp [hμ])
  have := invertible_quotient_wittFirstStep x hμ
  have h := CommRing.Pic.mk_eq_mk_iff.2 ⟨projectiveDeterminantShortExactEquiv
    (Submodule.injective_subtype _) (LinearMap.exact_subtype_mkQ (wittFirstStep x).toSubmodule)
      (Submodule.mkQ_surjective _)⟩
  rw [CommRing.Pic.mk_tensor] at h
  rw [← CommRing.Pic.mk_eq_one_iff, CommRing.Pic.mk_tensor]
  simpa using h

/-- **The chains over the vertex of the cone.** Let the parts of `μ` be at most two. A chain ends in
the lattice `p W(S)²` of the vertex of the cone exactly when its second step is the summand
`S² ⧸ K` of `K × S² ⧸ K`. -/
theorem lattice_eq_quadraticConeLattice_zero_iff [Module.Invertible S (wittFirstStep x).toSubmodule]
    (hμ : ∀ j, μ j ≤ 2) :
    x.lattice = quadraticConeLattice p ⟨0, zero_mem_quadraticCone⟩ ↔
      (wittSecondStep x).toSubmodule = Submodule.snd S _ _ := by
  rw [← step_two_eq_smul_step_zero_iff, x.step_eq_of_forall_le hμ, x.step_zero, SetLike.ext_iff,
    SetLike.ext_iff]
  refine forall_congr' fun v ↦ iff_congr mem_toSubmodule.symm ?_
  simp only [mem_quadraticConeLattice_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, mem_toSubmodule]

end Ring

section Fiber

variable {k : Type u} [CommRing k] {S : PerfectFpAlgCat.{u} p k} [CharP S.obj p]

/-- The first step of a point of type `(1, 0)`, the truncation of the type `(2, 0)`, is a line in
`S²`. -/
instance invertible_wittFirstStep_quadraticCone
    (y : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) (fun j ↦ min (![2, 0] j) 1)
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2))) :
    Module.Invertible S.obj (wittFirstStep y).toSubmodule :=
  invertible_wittFirstStep (by decide)

variable (y : DemazureSublattice (Ideal.span {(p : WittVector p S.obj)}) (fun j ↦ min (![2, 0] j) 1)
    (standard (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj)) (Fin 2)))

/-- **The fibres of `D_{(2,0)} → D_{(1,0)}` are projective lines.** Let `y` be a point of
`D_{(1,0)}` over a perfect ring `S`, given by a line `K ⊆ S²`. The fibre of `D_{(2,0)} → D_{(1,0)}`
over `y` is the functor on perfect `S`-algebras `T` of the quotients of `T ⊗ (K × S² ⧸ K)` which are
finite projective of rank one over `T`. The rank appears as the number of parts of `(2, 0)` greater
than one. -/
theorem isFiber_wittDemazureResolutionReductionFiberMap_wittLatticeSplitting_quadraticCone :
    FunctorOfPoints.Perfect.IsFiber
      (perfectAlgebraWittDemazureResolutionTruncation p 2 ![2, 0] 1 k) y
      (wittDemazureResolutionReductionFiberMap (by decide) y
        (wittLatticeSplitting_surjective y) (ker_wittLatticeSplitting y)) :=
  isFiber_wittDemazureResolutionReductionFiberMap_wittLatticeSplitting (by decide) y

end Fiber

end TauCeti.AffineGrassmannian
