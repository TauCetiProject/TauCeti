/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Fiber
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Grassmannian
import TauCeti.RingTheory.Support.BaseChange

/-!
# The Demazure functor of a finite Witt vector module is a perfect scheme

Let `p` be a prime, `R` a commutative ring and `Q` a finite module over `W(R)`. For every type `μ`,
the functor `Dem_μ(Q)` on perfect `R`-algebras of characteristic `p` is a perfect scheme, in the
sense of functors of points
(`TauCeti.AffineGrassmannian.isLocallyCorepresentable_wittDemazureFunctor`): it is a Zariski sheaf
and it is covered by open subfunctors corepresented by perfect `R`-algebras. Neither perfectness of
`R` nor `p = 0` in `R` is assumed.

`Dem_μ(Q)` is fibred over the perfection of a Grassmannian by the first step, with fibres the
functors `Dem_{μ - 1}(Q')`, so that it is an iterated fibration in perfected Grassmannians. For
`μ = 0` it is the perfection of the open subscheme of `Spec R` on which `R ⊗ Q` vanishes, where
`R ⊗ Q` is the base change of `Q` along `W(R) → R`.

## Main results

* `TauCeti.AffineGrassmannian.isLocallyCorepresentable_wittDemazureFunctor`: `Dem_μ(Q)` is a perfect
  scheme.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open CategoryTheory Finset Module TensorProduct CommAlgCat

universe u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

namespace TauCeti.AffineGrassmannian

/-- **The Demazure functor of a finite Witt vector module is a perfect scheme.** For a finite
`W(R)`-module `Q` and any type `μ`, the functor `Dem_μ(Q)` on perfect `R`-algebras of characteristic
`p` is a Zariski sheaf with a family of corepresentable open charts through which every point over
a perfect field factors. -/
theorem isLocallyCorepresentable_wittDemazureFunctor {ι : Type*} [Fintype ι] (μ : ι → ℕ)
    {R : Type u} [CommRing R] (Q : Type u) [AddCommGroup Q] [Module (𝕎 R) Q]
    [Module.Finite (𝕎 R) Q] :
    FunctorOfPoints.Perfect.IsLocallyCorepresentable (wittDemazureFunctor (R := R) p μ Q) := by
  -- Induct on a bound for the parts of `μ`.
  obtain ⟨n, hn⟩ : ∃ n, ∀ j, μ j ≤ n := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction n generalizing μ R Q with
  | zero =>
    have hμ (j) : μ j = 0 := Nat.le_zero.1 (hn j)
    refine .of_nonempty_iff_map_eq_top ((annihilator (𝕎 R) Q).map WittVector.constantCoeff)
      (fun A ↦ ?_) fun A ↦ ?_
    · refine ⟨fun F G ↦ ?_⟩
      have := Ideal.DemazureFiltration.subsingleton_of_forall_eq_zero F hμ
      exact Ideal.DemazureFiltration.ext fun i ↦ Subsingleton.elim _ _
    · exact (Ideal.DemazureFiltration.nonempty_iff_of_forall_eq_zero hμ).trans
        (Module.annihilator_map_eq_top_iff_subsingleton_tensorProduct.symm.trans
          (map_algebraMap_wittVector_eq_top_iff A.property.natCast_eq_zero))
  | succ n ih =>
    refine .of_isFiber (π := wittDemazureToGrassmannian p μ Q)
      ((Grassmannian.isLocallyRepresentable (R := 𝕎 R) (M := Q) (k := _))
        |>.isLocallyCorepresentable_perfect p WittVector.constantCoeff) fun S g ↦ ?_
    obtain ⟨K, _, hK, j, hj, _⟩ := exists_isFiber_wittDemazureToGrassmannian S g
    have := hK inferInstance
    exact ⟨_, j, hj, ih (μ - 1) K fun i ↦ Nat.sub_le_iff_le_add.2 (hn i)⟩

end TauCeti.AffineGrassmannian
