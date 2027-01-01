/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Connected
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Fiber
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Proper
import TauCeti.AlgebraicGeometry.Frobenius.ConnectedFibers
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Fiber

/-!
# The Demazure resolution has connected fibres

Let `p` be a prime, `μ : Fin n → ℕ`, and let `k` be a commutative ring. Let `Y` be a `k`-scheme with
`p = 0` in all residue fields, with a map to the bounded piece `Gr_{≤μ}` of the Witt vector affine
Grassmannian, and let `f : Z ⟶ Y` be a morphism of `k`-schemes which represents the base change
`D_μ ×_{Gr_{≤μ}} Y ⟶ Y` of the Demazure resolution on points over perfect `k`-algebras.

The fibre of `f` over a geometric point `Λ` is the Demazure functor of `W(K)ⁿ ⧸ Λ`. This functor is
connected, so `f` is geometrically connected
(`geometricallyConnected_of_isPullback_perfectAlgebraWittDemazureResolution`). It is also
universally closed (`universallyClosed_of_isPullback_perfectAlgebraWittDemazureResolution`). If
`p = 0` on `Y`, it follows that its perfection satisfies `f_* 𝒪_Z = 𝒪_Y`
(`isIso_app_perfection_of_isPullback_perfectAlgebraWittDemazureResolution`).
There is always such an `f`, which can be chosen projective, by
`exists_isProjective_surjective_isPullback_perfectAlgebraWittDemazureResolution`.

The equality `f_* 𝒪_Z = 𝒪_Y` implies that pullback along the perfection of `f` is fully faithful on
vector bundles, so that a line bundle on the perfection of `Y` is determined by its pullback to the
Demazure resolution.

## Main results

* `geometricallyConnected_of_isPullback_perfectAlgebraWittDemazureResolution`: the base changes of
  `D_μ → Gr_{≤μ}` are geometrically connected.
* `isIso_app_perfection_of_isPullback_perfectAlgebraWittDemazureResolution`: their perfections
  satisfy `f_* 𝒪_Z = 𝒪_Y`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat TauCeti.CommAlgCat TauCeti.ProjectiveLattice

universe u

namespace TauCeti.AffineGrassmannian

variable {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type u} [CommRing k]
  {Z Y : Over (Spec (.of k))} {f : Z ⟶ Y}
  {x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k}
  {y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraSchubertWittLattice p n μ k}

/-- **The Demazure resolution has geometrically connected fibres.** Let `Y` be a `k`-scheme with
`p = 0` in all residue fields and a map to `Gr_{≤μ}`. Every morphism of `k`-schemes `f : Z ⟶ Y`
whose points are the base change of `D_μ → Gr_{≤μ}` along this map is geometrically connected. -/
theorem geometricallyConnected_of_isPullback_perfectAlgebraWittDemazureResolution
    (hY : ∀ t : Y.left, (p : Y.left.residueField t) = 0)
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y) :
    GeometricallyConnected f.left := by
  refine geometricallyConnected_left_of_isPullback hY h (T := ULift Bool) fun K _ _ _ hK Λ ↦ ?_
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hK.natCast_eq_zero
  have hΛ := isFiber_perfectAlgebraWittDemazureResolutionToSchubert Λ
  refine ⟨_, _, hΛ, fun g ↦ existsUnique_wittDemazureFunctor_app_eq_const ?_ g⟩
  -- The fibre has a point because `D_μ → Gr_{≤μ}` is surjective on points over `K`.
  obtain ⟨z, hz⟩ :=
    (Field.toIsField K).perfectAlgebraWittDemazureResolutionToSchubert_app_surjective Λ
  obtain ⟨F, -⟩ := (hΛ.mem_range_iff (T := .self _)
    (y := (perfectAlgebraWittDemazureResolution p n μ k).map (perfectStructureMap _) z)).2
      (by rw [NatTrans.naturality_apply, hz])
  exact ⟨F⟩

/-- **`f_* 𝒪 = 𝒪` for the Demazure resolution.** Let `Y` be a `k`-scheme with `p = 0` and a map to
`Gr_{≤μ}`, and let `f : Z ⟶ Y` be a morphism of `k`-schemes whose points are the base change of
`D_μ → Gr_{≤μ}` along this map. Then the perfection of `f` induces isomorphisms on functions over
all open subsets of the perfection of `Y`. -/
theorem isIso_app_perfection_of_isPullback_perfectAlgebraWittDemazureResolution
    (hY : (p : Γ(Y.left, ⊤)) = 0)
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y)
    (U : (Y.left.perfection p hY).Opens) :
    IsIso ((f.left.perfection p (Scheme.natCast_eq_zero_of_hom f.left hY) hY).app U) := by
  have hres {X : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0) (t : X) : (p : X.residueField t) = 0 := by
    simpa using congrArg (X.Γevaluation t) hX
  have := geometricallyConnected_of_isPullback_perfectAlgebraWittDemazureResolution (hres hY) h
  have := universallyClosed_of_isPullback_perfectAlgebraWittDemazureResolution
    (hres (Scheme.natCast_eq_zero_of_hom f.left hY)) h
  exact f.left.isIso_app_perfection_of_geometricallyConnected p _ hY U

end TauCeti.AffineGrassmannian
