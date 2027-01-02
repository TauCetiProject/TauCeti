/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation

/-!
# Points of the twist of a group by an action over the ground field

Let `G` be an affine group over a field `k`, let `L/k` be an algebraic extension, and let
`ψ : G_L ≃ G₁_L` be a form of `G` whose cocycle at an automorphism `σ` of `L` over `k` is the base
change of an automorphism `a` of `G` over `k`. Then `ψ` identifies the action of `σ` on `G₁(L)` with
the composite of the actions of `σ` and of `a` on `G(L)`. If this holds for every `σ`, and `L/k` is
a Galois extension, then `G₁(k)` is the group of fixed points of these twisted actions.

Affine groups are represented by their coordinate Hopf algebras, and `a` is the value `ρ θ` of an
action `ρ` on the coordinate algebra of `G`. On points, `θ` acts through
`TauCeti.CommHopfAlgCat.pointsAction`.

## Main results

* `TauCeti.GaloisPoints.equiv_symm_mapOver_inv_smul`: the Galois action on `G₁(L)` is the twisted
  action on `G(L)`.
* `TauCeti.GaloisPoints.mem_range_mapOver_inv_comp_ofRational_iff`: the image of `G₁(k)` in `G(L)`
  consists of the fixed points.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {H H₁ : _root_.CommHopfAlgCat.{u} k} {Θ : Type*} [Monoid Θ] {ρ : Θ →* Aut H}
  {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}

/-- **The Galois action on the points of a twist.** If the cocycle of a form `ψ : G_L ≃ G₁_L` at `σ`
is the base change of the automorphism `ρ θ` of `G`, then `ψ⁻¹` carries the action of `σ` on `G₁(L)`
to the action of `σ` followed by the action of `θ` on `G(L)`. -/
theorem equiv_symm_mapOver_inv_smul [Algebra.IsIntegral k L] {σ : L ≃ₐ[k] L} {θ : Θ}
    (h : e.formCocycle σ = baseChangeAction L ρ θ) (x : GaloisPoints k H₁ L) :
    (equiv k H L).symm (mapOver e.inv (σ • x)) =
      pointsAction ρ L θ ((equiv k H L).symm (σ • mapOver e.inv x)) := by
  rw [← MulEquiv.symm_apply_eq]
  ext a
  rw [pointsAction_symm_apply_apply, equiv_symm_mapOver_apply, inv_hom_one_tmul_eq_smul h,
    baseChangeEquiv_smul_apply_smul, equiv_symm_smul_apply, equiv_symm_mapOver_apply]

/-- **The rational points of a twist.** Let `f θ` be automorphisms of `L` over `k`, where every
automorphism occurs, and suppose that the cocycle of a form `ψ : G_L ≃ G₁_L` at `f θ` is the base
change of the automorphism `ρ θ` of `G`. Then `ψ⁻¹` identifies `G₁(k)` with the points of `G(L)`
which are fixed by the action of `f θ` followed by that of `θ`, for all `θ`. -/
theorem mem_range_mapOver_inv_comp_ofRational_iff [IsGalois k L] {f : Θ → (L ≃ₐ[k] L)}
    (hf : Function.Surjective f) (h : ∀ θ, e.formCocycle (f θ) = baseChangeAction L ρ θ)
    {y : GaloisPoints k H L} :
    y ∈ ((mapOver e.inv).comp (ofRational k H₁ L)).range ↔
      ∀ θ, pointsAction ρ L θ ((equiv k H L).symm (f θ • y)) = (equiv k H L).symm y := by
  have hinj : Function.Injective (mapOver e.inv) :=
    Function.LeftInverse.injective (mapOver_hom_mapOver_inv e)
  obtain ⟨x, rfl⟩ : ∃ x, mapOver e.inv x = y := ⟨_, mapOver_inv_mapOver_hom e y⟩
  rw [MonoidHom.range_comp, Subgroup.mem_map_iff_mem hinj, mem_range_ofRational_iff, hf.forall]
  refine forall_congr' fun θ ↦ ?_
  rw [← equiv_symm_mapOver_inv_smul (h θ), EmbeddingLike.apply_eq_iff_eq, hinj.eq_iff]

end TauCeti.GaloisPoints
