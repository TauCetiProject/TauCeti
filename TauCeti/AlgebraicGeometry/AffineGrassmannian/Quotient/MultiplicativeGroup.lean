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

* `TauCeti.MultiplicativeGroup.loopGrassmannianProjection_app_ne_basePoint`: for `ε ≠ 0`, the
  class of `1 + ε t⁻¹` is not the base point.
* `TauCeti.MultiplicativeGroup.loopGrassmannian_map_projection_app_eq_basePoint`: its image along
  an algebra map killing `ε` is the base point.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1,
  the loop Grassmannian of `𝔾ₘ`.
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
theorem loopGrassmannianProjection_app_ne_basePoint {R : CommAlgCat.{u} k} {ε : R} (hε : ε ≠ 0)
    {g : (loopGroup k k[T;T⁻¹]).obj R}
    (hg : ((pointsMulEquiv g : (LaurentSeries R)ˣ) : LaurentSeries R) = 1 + single (-1) ε) :
    (loopGrassmannianProjection k k[T;T⁻¹]).app (op (op R)) (ULift.up g) ≠
      loopGrassmannianBasePoint k k[T;T⁻¹] (op (op R)) := by
  intro h
  have h₁ := (mem_range_positiveLoopToLoop_app_iff k k[T;T⁻¹] g).mp
    ((loopGrassmannianProjection_app_eq_basePoint_iff k k[T;T⁻¹] (op (op R)) g).mp h)
    (LaurentPolynomial.T 1) (-1) (by decide)
  -- The value of a point of `𝔾ₘ` at `T` is its unit; here `1 + ε t⁻¹`, with coefficient `ε` at
  -- `t⁻¹`. The computation is stated for points valued in `R⸨t⸩`, the carrier of the loop group.
  have hcoeff (g' : WithConv (k[T;T⁻¹] →ₐ[k] LaurentSeries R))
      (hg' : ((pointsMulEquiv g' : (LaurentSeries R)ˣ) : LaurentSeries R) = 1 + single (-1) ε) :
      (g'.ofConv (LaurentPolynomial.T 1)).coeff (-1) = ε := by
    rw [pointsMulEquiv_apply, laurentEvalEquiv_symm_apply] at hg'
    rw [hg']
    simp
  exact hε ((hcoeff g hg).symm.trans h₁)

/-- **Loops of `𝔾ₘ` with a nilpotent pole reduce to the base point.** If `ψ : R ⟶ S` kills `ε`,
the class of the loop `1 + ε t⁻¹` of `𝔾ₘ` over `R` maps to the base point over `S`. -/
theorem loopGrassmannian_map_projection_app_eq_basePoint {R S : CommAlgCat.{u} k} (ψ : R ⟶ S)
    {ε : R} (hψ : ψ ε = 0) {g : (loopGroup k k[T;T⁻¹]).obj R}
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
  refine ⟨g, loopGrassmannian_map_projection_app_eq_basePoint _ (by simp) hg,
    loopGrassmannianProjection_app_ne_basePoint (fun h ↦ ?_) hg⟩
  simpa using congrArg TrivSqZeroExt.snd h

end TauCeti.MultiplicativeGroup
