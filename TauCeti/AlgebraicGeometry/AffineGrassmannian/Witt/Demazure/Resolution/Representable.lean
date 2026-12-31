/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Truncation
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Grassmannian

/-!
# The Demazure resolution is a perfect scheme

Let `p` be a prime and `μ : Fin n → ℕ`. The Demazure resolution `D_μ` of Bhatt and Scholze is the
functor of chains of lattices `W(S)ⁿ = L 0 ⊇ L 1 ⊇ ⋯` of type `μ`. This file shows that on the
perfect algebras over a commutative ring `k` it is a perfect scheme, in the sense of functors of
points
(`TauCeti.AffineGrassmannian.isLocallyCorepresentable_perfectAlgebraWittDemazureResolution`): it is
a Zariski sheaf, and it is covered by open subfunctors corepresented by perfect `k`-algebras.
Neither perfectness of `k` nor `p = 0` in `k` is assumed; the test algebras have characteristic `p`.

The chains of a type with one column less are the truncations of the chains of type `μ`, and the
fibres of this truncation are the perfections of Grassmannians of quotients
(`TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionFiberMap`). So `D_μ` is obtained from a
point by successive fibrations in perfected Grassmannians, one for each column of `μ`.

If `p = 0` in `k`, then `D_μ` is the perfection of a smooth projective scheme
(`TauCeti.AffineGrassmannian.exists_smooth_isProjective_perfectAlgebraWittDemazureResolution_iso`).
For every `k`, after base change to a scheme over `Gr_{≤μ}` with `p = 0` in its residue fields, its
map to `Gr_{≤μ}` is given by a projective surjective morphism, up to perfection
(`exists_isProjective_surjective_isPullback_perfectAlgebraWittDemazureResolution`).

## Main results

* `TauCeti.AffineGrassmannian.isLocallyCorepresentable_perfectAlgebraWittDemazureResolution`: `D_μ`
  is a perfect scheme.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory Finset Module

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

/-- **The Demazure resolution is a perfect scheme.** For every type `μ : Fin n → ℕ` and commutative
ring `k`, the functor `D_μ` on perfect `k`-algebras of characteristic `p` is a Zariski sheaf with a
family of corepresentable open charts through which every point over a perfect field factors. -/
theorem isLocallyCorepresentable_perfectAlgebraWittDemazureResolution (p n : ℕ) [Fact p.Prime]
    (μ : Fin n → ℕ) (k : Type u) [CommRing k] :
    FunctorOfPoints.Perfect.IsLocallyCorepresentable
      (perfectAlgebraWittDemazureResolution.{u, u} p n μ k) := by
  -- Induct on a bound for the parts of `μ`.
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, μ j ≤ m := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction m generalizing μ with
  | zero =>
    have h (S : TauCeti.CommAlgCat.PerfectFpAlgCat.{u} p k) :
        Nonempty (Unique ((perfectAlgebraWittDemazureResolution p n μ k).obj S)) :=
      DemazureSublattice.nonempty_unique_of_forall_eq_zero fun j ↦ Nat.le_zero.1 (hm j)
    refine .of_nonempty_iff_map_eq_top ⊤ (fun S ↦ ?_) fun S ↦ ?_
    · obtain ⟨_⟩ := h S
      infer_instance
    · obtain ⟨_⟩ := h S
      exact iff_of_true inferInstance (Ideal.map_top _)
  | succ m ih =>
    exact .of_isFiber (π := perfectAlgebraWittDemazureResolutionTruncation p n μ m k)
      (ih _ fun _ ↦ min_le_right _ _) fun S y ↦
        ⟨_, _, isFiber_wittDemazureResolutionFiberMap hm y,
          (Grassmannian.isLocallyRepresentable (R := WittVector p S.obj)
            (M := (DemazureSublattice.lattice y).toSubmodule) (k := _))
              |>.isLocallyCorepresentable_perfect p WittVector.constantCoeff⟩

end TauCeti.AffineGrassmannian
