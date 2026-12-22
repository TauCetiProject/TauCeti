/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.MultiplicativeGroup

/-!
# Nonreduced points of the loop Grassmannian of the multiplicative group

For the multiplicative group `𝔾ₘ`, with coordinate Hopf algebra `k[T, T⁻¹]`, loops over `R` are
the units of `R⸨t⸩` (`TauCeti.MultiplicativeGroup.pointsMulEquiv`). If `ε ∈ R` is nilpotent, then
`1 + ε t⁻¹` is such a unit. Its class in the loop Grassmannian
`TauCeti.HopfAlgebra.loopGrassmannian k k[T;T⁻¹]` maps to the base point along every algebra map
killing `ε`, but it is not the base point when `ε ≠ 0`, because `1 + ε t⁻¹` is not a power
series, so the loop is not a positive loop. Over the dual numbers `k[ε]/(ε²)`, for a nontrivial
`k`, this gives a point of the loop Grassmannian of `𝔾ₘ` that is not the base point but reduces to
it modulo `ε`; points of this kind distinguish the loop Grassmannian of `𝔾ₘ` from its reduced
ind-scheme, which over a field is the constant scheme `ℤ` of the classes of the `tⁿ`.

## Main results

Both results concern an element `ε` for which `1 + ε t⁻¹` is a unit of `R⸨t⸩`, so that it defines
a loop of `𝔾ₘ`; this holds for nilpotent `ε`.

* `loopGrassmannianProjection_app_ne_basePoint_of_one_add_single_neg_one`, in the namespace
  `TauCeti.MultiplicativeGroup`: if `ε ≠ 0`, the class of the loop `1 + ε t⁻¹` is not the base
  point.
* `loopGrassmannian_map_projection_app_eq_basePoint_of_map_eq_zero`, in the same namespace: the
  image of this class along an algebra map killing `ε` is the base point.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3,
  Example 1.3.12(i): the Grassmannian of `𝔾ₘ` is nonreduced, with reduced ind-scheme `ℤ`.
-/

public section

open CategoryTheory Opposite HahnSeries TauCeti.HopfAlgebra
open scoped LaurentPolynomial

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.MultiplicativeGroup

universe u

variable {k : Type u} [CommRing k]

/-- **A loop of `𝔾ₘ` with a pole is not a positive loop.** If `ε ≠ 0`, the class of a loop of
`𝔾ₘ` whose unit is `1 + ε t⁻¹` is not the base point: the value at `T` has the coefficient `ε` at
`t⁻¹`. Such a loop exists exactly when `1 + ε t⁻¹` is a unit of `R⸨t⸩`, for instance when `ε` is
nilpotent (`exists_pointsMulEquiv_eq_one_add_single_neg_one`). -/
theorem loopGrassmannianProjection_app_ne_basePoint_of_one_add_single_neg_one
    {R : CommAlgCat.{u} k} {ε : R} (hε : ε ≠ 0) {g : (loopGroup k k[T;T⁻¹]).obj R}
    (hg : ((pointsMulEquiv g : (LaurentSeries R)ˣ) : LaurentSeries R) = 1 + single (-1) ε) :
    (loopGrassmannianProjection k k[T;T⁻¹]).app (op (op R)) (ULift.up g) ≠
      loopGrassmannianBasePoint k k[T;T⁻¹] (op (op R)) := by
  intro h
  have h₁ := mem_range_positiveLoopToLoop_app_iff.mp
    ((loopGrassmannianProjection_app_eq_basePoint_iff k k[T;T⁻¹] (op (op R)) g).mp h)
    (LaurentPolynomial.T 1) (-1) (by decide)
  -- The value at `T` is the unit `1 + ε t⁻¹`, whose coefficient at `t⁻¹` is `ε`.
  have h₂ : (1 + single (-1) ε : LaurentSeries R).coeff (-1) = 0 :=
    (congrArg (HahnSeries.coeff · (-1)) ((ofConv_T_one g).trans hg)).symm.trans h₁
  exact hε (by simpa using h₂)

/-- **The class of `1 + ε t⁻¹` maps to the base point under a map killing `ε`.** If `ψ : R ⟶ S`
sends `ε` to `0`, the class of a loop of `𝔾ₘ` over `R` whose unit is `1 + ε t⁻¹` maps to the base
point over `S`. -/
theorem loopGrassmannian_map_projection_app_eq_basePoint_of_map_eq_zero
    {R S : CommAlgCat.{u} k} (ψ : R ⟶ S) {ε : R} (hψ : ψ ε = 0) {g : (loopGroup k k[T;T⁻¹]).obj R}
    (hg : ((pointsMulEquiv g : (LaurentSeries R)ˣ) : LaurentSeries R) = 1 + single (-1) ε) :
    (loopGrassmannian k k[T;T⁻¹]).obj.map ψ.op.op
        ((loopGrassmannianProjection k k[T;T⁻¹]).app (op (op R)) (ULift.up g)) =
      loopGrassmannianBasePoint k k[T;T⁻¹] (op (op S)) := by
  rw [TauCeti.CategoryTheory.cosetSheaf.map_π_app.{u + 1}, ← loopGrassmannianProjection_app_one]
  congr 2
  -- The unit `1 + ε t⁻¹` maps to `1 + ψ(ε) t⁻¹ = 1`.
  have hmap : pointsMulEquiv ((loopGroup k k[T;T⁻¹]).map ψ g) = 1 := by
    refine ((congrArg pointsMulEquiv (loopGroup_map_apply k k[T;T⁻¹] ψ g)).trans
      (pointsMulEquiv_mapValue _ g)).trans (Units.ext ?_)
    simp [hg, hψ]
  exact pointsMulEquiv.injective (hmap.trans (map_one _).symm)

/-- The check over the dual numbers `k[ε]`: the class of `1 + ε t⁻¹` reduces modulo `ε` to the
base point of the loop Grassmannian of `𝔾ₘ`, but is not the base point. -/
example [Nontrivial k] :
    ∃ g : (loopGroup k k[T;T⁻¹]).obj (CommAlgCat.of k (DualNumber k)),
      (loopGrassmannian k k[T;T⁻¹]).obj.map
          (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)).op.op
          ((loopGrassmannianProjection k k[T;T⁻¹]).app
            (op (op (CommAlgCat.of k (DualNumber k)))) (ULift.up g)) =
        loopGrassmannianBasePoint k k[T;T⁻¹] (op (op (CommAlgCat.of k k))) ∧
      (loopGrassmannianProjection k k[T;T⁻¹]).app (op (op (CommAlgCat.of k (DualNumber k))))
          (ULift.up g) ≠
        loopGrassmannianBasePoint k k[T;T⁻¹] (op (op (CommAlgCat.of k (DualNumber k)))) := by
  have hε : IsNilpotent (DualNumber.eps : DualNumber k) := ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩
  obtain ⟨g, hg⟩ := exists_pointsMulEquiv_eq_one_add_single_neg_one k hε
  refine ⟨g, loopGrassmannian_map_projection_app_eq_basePoint_of_map_eq_zero _ (by simp) hg,
    loopGrassmannianProjection_app_ne_basePoint_of_one_add_single_neg_one (fun h ↦ ?_) hg⟩
  simpa using congrArg TrivSqZeroExt.snd h

end TauCeti.MultiplicativeGroup
