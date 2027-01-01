/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Algebroid.Symmetry
public import TauCeti.Algebra.DualNumber.Iterated

/-!
# The bracket of the isomonodromy algebroid as a commutator

Let `G = Spec H` be an affine group over `R` and let `B` be a commutative `R`-algebra. For a pair
`z = (X, ∂)` of a tangent vector `X ∈ Lie(G)(B)` and a derivation `∂` of `B`, and for a parameter
`s ∈ B` of square zero, let `1 + s z = (1 + s X, 1 + s ∂)` in `G(B) ⋊ Aut_R(B)`
(`Derivation.firstOrderPair`). For two parameters `s` and `t` that are killed by `s ∂` and
`t ∂'`, this file proves

`⁅1 + s z, 1 + t w⁆ = 1 + s t ⁅z, w⁆`,  `⁅(X, ∂), (Y, ∂')⁆ = (⁅X, Y⁆ + ∂Y - ∂'X, ⁅∂, ∂'⁆)`

(`Derivation.commutatorElement_firstOrderPair`). For `B[ε₁, ε₂]`, realized as `B[ε][ε]`, and pairs
`z`, `w` over `B`, the commutator determines the bracket
(`Derivation.eq_lie_iff_commutatorElement_firstOrderPair`).

## The sign

In terms of gauge labels `x = -X` and `y = -Y` the four composable steps `x`, `y`, `-x`, `-y`, each
transported to the target of the preceding one, have the gauge product

`1 + s t (-⁅x, y⁆ + ∂y - ∂'x)`

(`Derivation.mapValue_commutatorElement_firstOrderAlgEquiv_mul_firstOrderPoint`). This product is
the inverse of the component in `G(B)` of the commutator `⁅1 + s z, 1 + t w⁆`. If `z` and `w` belong
to the isomonodromy algebroid of a connection `D + A` and `D s = D t = 0`, then `1 + s z` and
`1 + t w` are symmetries of `D + A` (`Derivation.firstOrderPair_mem_symmetryGroup`), and the product
is the label of their commutator path in the gauge groupoid
(`Derivation.gauge_symmetryHom_commutatorElement_firstOrderPair`).

The derivatives of the labels come from the transport. Without them, for constant labels, the
product is `(1 + t y)⁻¹ (1 + s x)⁻¹ (1 + t y) (1 + s x) = 1 - s t ⁅x, y⁆`: gauge transformations
compose from right to left, so the first step stands on the right and the sign is opposite to that
of `Lie(G)`.

## Main definitions

* `Derivation.semiDirectSumDualNumberMap`: the constant extension of pairs over `B` to `B[ε]`, a
  homomorphism of Lie algebras.

## Main results

* `Derivation.commutatorElement_firstOrderPair`: the commutator of first-order pairs.
* `Derivation.mapValue_commutatorElement_firstOrderAlgEquiv_mul_firstOrderPoint`,
  `Derivation.inv_mul_inv_mul_firstOrderPoint`: the mixed gauge product, for general and for
  constant gauge labels.
* `Derivation.inv_mul_inv_mul_firstOrderPoint_add_smul`: the mixed gauge product for labels with
  given first-order terms, without a transport of the labels along derivations of `B`.
* `Derivation.gauge_symmetryHom_commutatorElement_firstOrderPair`: the label of the commutator path
  of two first-order symmetries in the gauge groupoid.
* `Derivation.eq_lie_iff_commutatorElement_firstOrderPair`: over `B[ε₁, ε₂]` the commutator
  characterizes the bracket.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.3, Lemmas
  4.3.1 and 4.3.2.
* M. Demazure, P. Gabriel, *Groupes algébriques* (1970), Chapter II, §4, for the bracket as a
  commutator of points.
-/

public section

open CategoryTheory TauCeti LieAlgebra WithConv TrivSqZeroExt DualNumber
open scoped commutatorElement

namespace Derivation

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]
  {s t : B} (hs : s * s = 0) (ht : t * t = 0)
  {z w : Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆ Derivation R B B}

/-- **The bracket of pairs is a commutator.** Let `z = (X, ∂)` and `w = (Y, ∂')`. If `s ∂` and
`t ∂'` kill the square-zero parameters `s` and `t`, then in `G(B) ⋊ Aut_R(B)`
`⁅1 + s z, 1 + t w⁆ = 1 + s t ⁅z, w⁆`. -/
theorem commutatorElement_firstOrderPair (hzs : s * z.right s = 0) (hzt : s * z.right t = 0)
    (hws : t * w.right s = 0) (hwt : t * w.right t = 0) :
    ⁅firstOrderPair s hs z hzs, firstOrderPair t ht w hwt⁆ =
      firstOrderPair (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) ⁅z, w⁆
        (mul_mul_commutator_apply_mul_eq_zero hzs hzt hws hwt) := by
  have hst : s * t * t = 0 := by rw [mul_assoc, ht, mul_zero]
  have hts : s * t * s = 0 := by rw [mul_right_comm, hs, zero_mul]
  have hsts : s * t * (s * t) = 0 := by rw [← mul_assoc, hts, zero_mul]
  have hds := mul_mul_commutator_apply_eq_zero hzt hws hzs hws
  have hdt := mul_mul_commutator_apply_eq_zero hzt hws hzt hwt
  have hl := commutatorElement_firstOrderPoint s hs ht z.left w.left
  have hr := commutatorElement_firstOrderAlgEquiv hs ht hzs hzt hws hwt
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc] at hl hr ⊢
  refine SemidirectProduct.ext ?_ (by simpa using hr)
  -- `1 + s ∂` moves `1 + t Y` by `1 + s t ∂Y` and `1 + t ∂'` moves `1 + s X` by `1 + s t ∂'X`. All
  -- points with parameter `s t` commute with the others and are fixed by `1 + s t ⁅∂, ∂'⁆`.
  simp only [SemidirectProduct.mul_left, firstOrderPair_left, firstOrderPair_right,
    AlgEquiv.mapValueMulAut_apply_apply, lie_semiDirectSum_tangentLieHom]
  rw [mapValue_firstOrderAlgEquiv_firstOrderPoint s hs ht z.right _ hzt,
    mapValue_firstOrderAlgEquiv_firstOrderPoint t ht hs w.right _ hws, map_mul, map_mul,
    mapValue_firstOrderAlgEquiv_firstOrderPoint_of_mul_eq_zero _ hsts ht _ _ hdt hst,
    mapValue_firstOrderAlgEquiv_firstOrderPoint_of_mul_eq_zero _ hsts hs _ _ hds hts]
  simp only [mul_comm t s]
  rw [mapValue_firstOrderAlgEquiv_firstOrderPoint_of_mul_eq_zero _ hsts hsts _ _
      (mul_mul_commutator_apply_mul_eq_zero hzs hzt hws hwt) hsts, sub_eq_add_neg,
    firstOrderPoint_add, firstOrderPoint_add, firstOrderPoint_neg,
    ← mul_assoc (firstOrderPoint s hs z.left), hl]
  have hcomm (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
      Commute (firstOrderPoint (s * t) hsts x)
        (firstOrderPoint t ht w.left * firstOrderPoint s hs z.left) :=
    (commute_firstOrderPoint _ hsts ht hst x _).mul_right
      (commute_firstOrderPoint _ hsts hs hts x _)
  rw [mul_assoc, ← (hcomm _).eq, ← mul_assoc (firstOrderPoint t ht w.left), ← (hcomm _).eq]
  group

/-- **The mixed gauge product.** Let `x` and `y` be gauge labels over the derivations `d` and `d'`,
so that the first steps are `1 + s x` over `σ = 1 + s d` and `1 + t y` over `τ = 1 + t d'`. If `s d`
and `t d'` kill the square-zero parameters `s` and `t`, then the product of the labels of the four
composable steps `x`, `y`, `-x`, `-y`, each transported to the target of the preceding one, is
`1 + s t (-⁅x, y⁆ + d y - d' x)`. -/
theorem mapValue_commutatorElement_firstOrderAlgEquiv_mul_firstOrderPoint
    (x y : Derivation R H (Bialgebra.CounitAlgebra R H B))
    {d d' : Derivation R B B} (hds : s * d s = 0) (hdt : s * d t = 0) (hds' : t * d' s = 0)
    (hdt' : t * d' t = 0) :
    letI σ := firstOrderAlgEquiv s hs d hds
    letI τ := firstOrderAlgEquiv t ht d' hdt'
    AlgHom.mapValue ((⁅σ, τ⁆ : B ≃ₐ[R] B) : B →ₐ[R] B) (firstOrderPoint t ht y)⁻¹ *
        AlgHom.mapValue ((σ * τ * σ⁻¹ : B ≃ₐ[R] B) : B →ₐ[R] B) (firstOrderPoint s hs x)⁻¹ *
          AlgHom.mapValue (σ : B →ₐ[R] B) (firstOrderPoint t ht y) * firstOrderPoint s hs x =
      firstOrderPoint (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul])
        (-⁅x, y⁆ + d.tangentDeriv y - d'.tangentDeriv x) := by
  have h := congrArg (fun u ↦ u.left⁻¹) (commutatorElement_firstOrderPair hs ht
    (z := (⟨-x, d⟩ : _ ⋊⁅tangentLieHom R H B⁆ _)) (w := (⟨-y, d'⟩ : _ ⋊⁅tangentLieHom R H B⁆ _))
    hds hdt hds' hdt')
  simp only [firstOrderPair_left, ← firstOrderPoint_neg, neg_lie_left_mk_neg_mk_neg] at h
  rw [← h]
  simp only [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.inv_right, firstOrderPair_left, firstOrderPair_right,
    ← AlgEquiv.mapValueMulAut_apply_apply, firstOrderPoint_neg, mul_inv_rev,
    inv_inv, map_inv, map_mul, MulAut.mul_apply, mul_assoc]

/-- **The commutator path of first-order symmetries.** Let `z = (X, ∂)` and `w = (Y, ∂')`, let `s ∂`
and `t ∂'` kill the square-zero parameters `s` and `t`, and let `1 + s z` and `1 + t w` be
symmetries of the connection `D + A`; if `D s = D t = 0`, they are symmetries for `z` and `w` in the
isomonodromy algebroid (`Derivation.firstOrderPair_mem_symmetryGroup`). In the gauge groupoid the
composite of the consecutive arrows of `1 + s z`, `1 + t w` and their inverses, starting at `A`, has
the label `1 - s t Z`, where `Z` is the component of `⁅z, w⁆` in `Lie(G)(B)`. -/
theorem gauge_symmetryHom_commutatorElement_firstOrderPair {D : Derivation R B B}
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hzs : s * z.right s = 0) (hzt : s * z.right t = 0)
    (hws : t * w.right s = 0) (hwt : t * w.right t = 0)
    (hu : firstOrderPair s hs z hzs ∈ symmetryGroup D A)
    (hv : firstOrderPair t ht w hwt ∈ symmetryGroup D A) :
    GaugeGroupoid.gauge (symmetryHom (one_mem _) hu ≫ symmetryHom (mul_mem (one_mem _) hu) hv ≫
        symmetryHom (mul_mem (mul_mem (one_mem _) hu) hv) (inv_mem hu) ≫
          symmetryHom (mul_mem (mul_mem (mul_mem (one_mem _) hu) hv) (inv_mem hu)) (inv_mem hv)) =
      firstOrderPoint (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) (-⁅z, w⁆.left) := by
  rw [gauge_symmetryHom_commutatorElement, commutatorElement_firstOrderPair hs ht hzs hzt hws hwt,
    ← AlgEquiv.mapValueMulAut_apply_apply, SemidirectProduct.one_right, map_one, MulAut.one_apply,
    firstOrderPair_left, firstOrderPoint_neg]

/-- **Constant gauge labels**: the mixed coefficient of
`(1 + t y)⁻¹ (1 + s x)⁻¹ (1 + t y) (1 + s x)` is `-⁅x, y⁆`. -/
theorem inv_mul_inv_mul_firstOrderPoint (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (firstOrderPoint t ht y)⁻¹ * (firstOrderPoint s hs x)⁻¹ * firstOrderPoint t ht y *
        firstOrderPoint s hs x =
      firstOrderPoint (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) (-⁅x, y⁆) := by
  have h := commutatorElement_firstOrderPoint t ht hs (-y) (-x)
  rw [commutatorElement_def, firstOrderPoint_neg, firstOrderPoint_neg, inv_inv, inv_inv, neg_lie,
    lie_neg, neg_neg, ← lie_skew] at h
  simpa only [mul_comm t s] using h

/-- **Gauge labels which change along the path**: if the label `y` of the second step has the
first-order term `s y'`, and the label `x` of the third step has the first-order term `t x'`, the
mixed coefficient of the four steps is `-⁅x, y⁆ + y' - x'`. -/
theorem inv_mul_inv_mul_firstOrderPoint_add_smul
    (x y x' y' : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (firstOrderPoint t ht y)⁻¹ * (firstOrderPoint s hs (x + t • x'))⁻¹ *
        firstOrderPoint t ht (y + s • y') * firstOrderPoint s hs x =
      firstOrderPoint (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) (-⁅x, y⁆ + y' - x') := by
  have hst : s * t * t = 0 := by rw [mul_assoc, ht, mul_zero]
  have hts : s * t * s = 0 := by rw [mul_right_comm, hs, zero_mul]
  have hsts : s * t * (s * t) = 0 := by rw [← mul_assoc, hts, zero_mul]
  rw [sub_eq_add_neg, firstOrderPoint_add _ hsts, firstOrderPoint_add _ hsts,
    firstOrderPoint_neg _ hsts x', ← inv_mul_inv_mul_firstOrderPoint hs ht, firstOrderPoint_add,
    firstOrderPoint_add, firstOrderPoint_smul, firstOrderPoint_smul]
  simp only [mul_comm t s, mul_inv_rev]
  -- the points with parameter `s t` commute with all others
  have hy := commute_firstOrderPoint _ hsts hs hts y' x
  have hx (z : Derivation R H (Bialgebra.CounitAlgebra R H B)) :=
    ((commute_firstOrderPoint _ hsts hs hts x' z).inv_right.mul_right
      (((commute_firstOrderPoint _ hsts ht hst x' y).mul_right
        (commute_firstOrderPoint _ hsts hsts (by rw [hsts]) x' y')).mul_right
          (commute_firstOrderPoint _ hsts hs hts x' z))).inv_left.eq
  simp only [mul_assoc] at hx ⊢
  rw [hx, hy.left_comm]

/-! ### Two dual numbers -/

section DualNumber

variable (R H B) in
/-- The pairs over `B` as constant pairs over the dual numbers: `(X, ∂)` goes to `X` with values in
`B ⊆ B[ε]` and to `∂` extended coefficientwise. -/
noncomputable def semiDirectSumDualNumberMap :
    (Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆ Derivation R B B) →ₗ⁅R⁆
      Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) ⋊⁅tangentLieHom R H B[ε]⁆
        Derivation R B[ε] B[ε] where
  toFun z := ⟨mapValue (inlAlgHom R B B) z.left, z.right.mapCoeffsToDualNumber⟩
  map_add' z w := SemiDirectSum.ext (map_add _ _ _) (by ext <;> simp)
  map_smul' r z := SemiDirectSum.ext ((mapValue _).map_smul _ _) (by ext <;> simp)
  map_lie' {z w} := by
    simp only [lie_semiDirectSum_tangentLieHom]
    refine SemiDirectSum.ext ?_ (by ext <;> simp [commutator_apply])
    simp only [map_sub, map_add, mapValue_lie]
    rw [mapValue_tangentDeriv z.right (inlAlgHom R B B) z.right.mapCoeffsToDualNumber (by simp),
      mapValue_tangentDeriv w.right (inlAlgHom R B B) w.right.mapCoeffsToDualNumber (by simp)]

@[simp]
theorem semiDirectSumDualNumberMap_apply :
    semiDirectSumDualNumberMap R H B z =
      ⟨mapValue (inlAlgHom R B B) z.left, z.right.mapCoeffsToDualNumber⟩ :=
  (rfl)

/-- The first-order pair over `B[ε]` of a pair `(X, ∂)` over `B` is `(1 + ε X, 1 + ε ∂)`. -/
theorem firstOrderPair_eps_semiDirectSumDualNumberMap :
    firstOrderPair (ε : B[ε]) eps_mul_eps (semiDirectSumDualNumberMap R H B z) (by simp) =
      ⟨z.left.dualNumberPoint, z.right.toDualNumberAut⟩ := by
  refine SemidirectProduct.ext ?_ ?_
  · simp [firstOrderPoint_eps_mapValue_inlAlgHom]
  · simp [firstOrderAlgEquiv_eps_mapCoeffsToDualNumber]

/-- Different pairs over `B` have different constant extensions to `B[ε]`. -/
theorem semiDirectSumDualNumberMap_injective :
    Function.Injective (semiDirectSumDualNumberMap R H B) := fun z w h ↦ by
  simp only [semiDirectSumDualNumberMap_apply, SemiDirectSum.mk.injEq] at h
  exact SemiDirectSum.ext (mapValue_injective inl_injective h.1)
    (Derivation.ext fun b ↦ by simpa using congrArg fst (DFunLike.congr_fun h.2 (inl b)))

/-- A pair over `B` belongs to the isomonodromy algebroid of `D + A` exactly when its constant
extension to `B[ε]` belongs to that of the constant extension of the connection. -/
theorem semiDirectSumDualNumberMap_mem_isomonodromyAlgebroid_iff {D : Derivation R B B}
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    semiDirectSumDualNumberMap R H B z ∈
        isomonodromyAlgebroid D.mapCoeffsToDualNumber (mapValue (inlAlgHom R B B) A) ↔
      z ∈ isomonodromyAlgebroid D A := by
  rw [mem_isomonodromyAlgebroid_iff_lie_eq_zero, mem_isomonodromyAlgebroid_iff_lie_eq_zero,
    ← map_eq_zero_iff (semiDirectSumDualNumberMap R H B) semiDirectSumDualNumberMap_injective,
    LieHom.map_lie, semiDirectSumDualNumberMap_apply (z := ⟨A, D⟩)]

/-- **The bracket over `B[ε₁, ε₂]`**: for pairs `z` and `w` over `B` and the independent parameters
`ε₁ = inl ε` and `ε₂ = ε` of `B[ε][ε]`, `⁅1 + ε₁ z, 1 + ε₂ w⁆ = 1 + ε₁ ε₂ ⁅z, w⁆`. -/
theorem commutatorElement_firstOrderPair_dualNumber :
    ⁅firstOrderPair (inl ε : B[ε][ε]) inl_eps_mul_inl_eps
          (semiDirectSumDualNumberMap R H B[ε] (semiDirectSumDualNumberMap R H B z)) (by simp),
        firstOrderPair (ε : B[ε][ε]) eps_mul_eps
          (semiDirectSumDualNumberMap R H B[ε] (semiDirectSumDualNumberMap R H B w)) (by simp)⁆ =
      firstOrderPair (inl ε * ε : B[ε][ε]) (by rw [mul_mul_mul_comm, eps_mul_eps, mul_zero])
        (semiDirectSumDualNumberMap R H B[ε] (semiDirectSumDualNumberMap R H B ⁅z, w⁆))
        (by simp) := by
  simp only [LieHom.map_lie]
  exact commutatorElement_firstOrderPair _ _ (by simp) (by simp) (by simp) (by simp)

/-- **The mixed first-order pair determines the pair**: over `B[ε₁, ε₂]`, the element
`1 + ε₁ ε₂ z` of `G(B[ε₁, ε₂]) ⋊ Aut(B[ε₁, ε₂])` determines the pair `z` over `B`. -/
theorem firstOrderPair_inl_eps_mul_eps_injective :
    Function.Injective fun z ↦ firstOrderPair (inl ε * ε : B[ε][ε])
      (by rw [mul_mul_mul_comm, eps_mul_eps, mul_zero])
      (semiDirectSumDualNumberMap R H B[ε] (semiDirectSumDualNumberMap R H B z)) (by simp) := by
  intro z w h
  refine SemiDirectSum.ext ?_ (Derivation.ext fun b ↦ ?_)
  · have h' := congrArg (·.left) h
    simp only [firstOrderPair_left, semiDirectSumDualNumberMap_apply,
      firstOrderPoint_inl_eps_mul_eps_mapValue_inlAlgHom] at h'
    exact dualNumberPoint_injective (AlgHom.mapValue_injective (epsMulEpsAlgHom_injective R B) h')
  · have h' := DFunLike.congr_fun (congrArg (·.right) h) (epsMulEpsAlgHom R B (inl b))
    simp only [firstOrderPair_right, semiDirectSumDualNumberMap_apply,
      firstOrderAlgEquiv_inl_eps_mul_eps_epsMulEpsAlgHom] at h'
    simpa using congrArg snd (epsMulEpsAlgHom_injective R B h')

/-- **The commutator characterizes the bracket**: `v = ⁅z, w⁆` exactly when `1 + ε₁ ε₂ v` is the
commutator of `1 + ε₁ z` and `1 + ε₂ w`. -/
theorem eq_lie_iff_commutatorElement_firstOrderPair
    {v : Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆
      Derivation R B B} :
    v = ⁅z, w⁆ ↔
      firstOrderPair (inl ε * ε : B[ε][ε]) (by rw [mul_mul_mul_comm, eps_mul_eps, mul_zero])
          (semiDirectSumDualNumberMap R H B[ε] (semiDirectSumDualNumberMap R H B v)) (by simp) =
        ⁅firstOrderPair (inl ε : B[ε][ε]) inl_eps_mul_inl_eps
            (semiDirectSumDualNumberMap R H B[ε] (semiDirectSumDualNumberMap R H B z)) (by simp),
          firstOrderPair (ε : B[ε][ε]) eps_mul_eps
            (semiDirectSumDualNumberMap R H B[ε] (semiDirectSumDualNumberMap R H B w))
            (by simp)⁆ := by
  rw [commutatorElement_firstOrderPair_dualNumber]
  exact firstOrderPair_inl_eps_mul_eps_injective.eq_iff.symm

end DualNumber

end Derivation
