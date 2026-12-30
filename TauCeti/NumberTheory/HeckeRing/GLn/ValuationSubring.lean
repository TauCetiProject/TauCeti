/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Symmetric
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Gelfand's trick and the support of Hecke functions for `GL_n` over a valuation subring

Let `O : ValuationSubring F` be a valuation subring of a field `F`, and let
`K = HeckeRing.GLn.integralGL O F n` be the subgroup of `O`-integral matrices in `GL n F`.
Combining the symmetrizing right factor over a valuation pair
(`Subring.IsValuationPair.exists_isSymm_mul_map`) with inverse transpose
(`Matrix.GeneralLinearGroup.inverseTranspose`), we establish:

* `ValuationSubring.exists_inverseTranspose_inv_eq`: every `g : GL n F` satisfies
  `inverseTranspose g⁻¹ = inverseTranspose k * g * k` for some `k ∈ integralGL O F n`.
* `ValuationSubring.exists_inverseTranspose_inv_mem_doubleCoset`: every `g : GL n F` satisfies
  `inverseTranspose g⁻¹ ∈ integralGL O F n * g * integralGL O F n`.
* `Subgroup.IsHeckeFunction.dual_integralGL`: the dual `g ↦ σ (f g⁻¹)` of a Hecke function for
  `integralGL O F n` is again a Hecke function.
* `Subgroup.IsHeckeFunction.heckeOp_adjoint_integralGL`: adjointness of spherical Hecke operators
  for `(GL n F, integralGL O F n)`.
* `Subgroup.IsHeckeFunction.heckeConv_comm_integralGL`: commutativity of Hecke convolution for
  `(GL n F, integralGL O F n)`.
* `Subgroup.IsHeckeFunction.heckeOp_comm_integralGL`: commutativity of spherical Hecke operators
  on `integralGL O F n`-fixed vectors.
* `Representation.doubleCosetOperator_apply_comm_integralGL`: commutativity of the double coset
  operators of `integralGL O F n` on `integralGL O F n`-fixed vectors.
* `Subgroup.HeckeFunctionAlgebra.instCommSemiringIntegralGL`: the algebra of Hecke functions of
  `(GL n F, integralGL O F n)` over a commutative semiring is commutative.
* `ValuationSubring.isMulCommutative_heckeAlgebraLevel_integralGL`: the Hecke algebra of level
  `integralGL O F n` over a commutative ring is commutative.
* `Valuation.integralGL_integer_eq`: the integral points over the ring of integers of a
  valuation are those over its valuation subring.
* `Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`: the Hecke algebra of level
  `integralGL v.integer F n` over a commutative ring is commutative, for a valuation `v` of `F`.

Counting cosets of transvections, we also restrict the support of Hecke functions:

* `Subgroup.IsHeckeFunction.inv_apply_mul_apply_mem_of_apply_ne_zero`: if the residue field of `O`
  is infinite, a Hecke function for `integralGL O F n` is supported on matrices `g` for which
  conjugation by `g⁻¹` preserves the matrices over `O`.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* T. Tamagawa, *On the ζ-functions of a division algebra*, Ann. of Math. **77** (1963), 387–405.
* Adapted from `src/Lib/General/LinearAlgebra/IntegralLattices.lean` in `grh-lean`
  (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn

universe u

namespace ValuationSubring

/-- **Gelfand's double-coset condition for `GL_n(F)` over a valuation subring `O`.**
For every `g ∈ GL n F`, there is `k ∈ integralGL O F n` such that `gᵀ = (kᵀ)⁻¹ * g * k`
(written via `inverseTranspose g⁻¹ = inverseTranspose k * g * k`). -/
theorem exists_inverseTranspose_inv_eq {n : Type u} [Fintype n] [DecidableEq n] {F : Type*}
    [Field F] (O : ValuationSubring F) (g : GL n F) :
    ∃ k ∈ integralGL O F n, inverseTranspose g⁻¹ = inverseTranspose k * g * k := by
  obtain ⟨k, hk⟩ := O.isValuationPair_toSubring.exists_isSymm_mul_map g.val
  refine ⟨GeneralLinearGroup.map (algebraMap O F) k, ⟨k, rfl⟩, ?_⟩
  -- `hk` is about `O.toSubring.subtype`, which is `algebraMap O F` by definition (and
  -- `↥O.toSubring` is `↥O`), so it is the symmetry of the matrix of `g * k`
  have hk' : ((g * GeneralLinearGroup.map (algebraMap O F) k : GL n F) : Matrix n n F).IsSymm := by
    rw [Units.val_mul]
    exact hk
  -- `g * k` is symmetric, that is `kᵀ * gᵀ = g * k`
  have h := inverseTranspose_inv_eq_iff_isSymm.mpr hk'
  rw [_root_.mul_inv_rev, map_mul] at h
  rw [mul_assoc, ← h, ← mul_assoc, ← map_mul]
  simp

/-- For every `g ∈ GL n F`, `inverseTranspose g⁻¹` lies in the double coset
`integralGL O F n * g * integralGL O F n`. -/
theorem exists_inverseTranspose_inv_mem_doubleCoset {n : Type u} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (O : ValuationSubring F) (g : GL n F) :
    ∃ a ∈ integralGL O F n, ∃ b ∈ integralGL O F n, inverseTranspose g⁻¹ = a * g * b := by
  obtain ⟨k, hk, h⟩ := O.exists_inverseTranspose_inv_eq g
  exact ⟨inverseTranspose k, inverseTranspose_mem_integralGL_iff.2 hk, k, hk, h⟩

end ValuationSubring

section GLnValuation

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The dual `g ↦ σ (f g⁻¹)` of a Hecke function for `(GL n F, integralGL O F n)` is again a
Hecke function. -/
theorem Subgroup.IsHeckeFunction.dual_integralGL {A F : Type*} [CommSemiring A] [Field F]
    (O : ValuationSubring F) {f : GL n F → A} (hf : (integralGL O F n).IsHeckeFunction f)
    (σ : A →+* A) :
    (integralGL O F n).IsHeckeFunction (fun g ↦ σ (f g⁻¹)) :=
  hf.dual σ inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- **Gelfand's trick (adjointness) for `GL_n(F)` over a valuation subring `O`.** -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_integralGL {A W W' Z F : Type*} [CommSemiring A]
    [AddCommMonoid W] [Module A W] [AddCommMonoid W'] [Module A W'] [AddCommMonoid Z] [Module A Z]
    [Field F] (O : ValuationSubring F) {f : GL n F → A}
    (hf : (integralGL O F n).IsHeckeFunction f) {σ : A →+* A}
    {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v : W} {v' : W'}
    (hv : ∀ k ∈ integralGL O F n, π k v = v)
    (hv' : ∀ k ∈ integralGL O F n, π' k v' = v')
    (hB : ∀ (g : GL n F) (x : W) (y : W'), B (π g x) (π' g y) = B x y) :
    B (π.heckeOp (integralGL O F n) f v) v' =
      B v (π'.heckeOp (integralGL O F n) (fun g ↦ σ (f g⁻¹)) v') :=
  hf.heckeOp_adjoint inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset B hv hv' hB

/-- **Gelfand's trick (commutativity of convolution) for `GL_n(F)` over a valuation subring `O`.**
-/
theorem Subgroup.IsHeckeFunction.heckeConv_comm_integralGL {A F : Type*} [CommSemiring A] [Field F]
    (O : ValuationSubring F) {f f' : GL n F → A}
    (hf : (integralGL O F n).IsHeckeFunction f)
    (hf' : (integralGL O F n).IsHeckeFunction f') :
    (integralGL O F n).heckeConv f f' = (integralGL O F n).heckeConv f' f :=
  hf.heckeConv_comm hf' inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- **Gelfand's trick (commutativity) for `GL_n(F)` over a valuation subring `O`.** -/
theorem Subgroup.IsHeckeFunction.heckeOp_comm_integralGL {A W F : Type*} [CommSemiring A]
    [AddCommMonoid W] [Module A W] [Field F] (O : ValuationSubring F) {f f' : GL n F → A}
    {π : Representation A (GL n F) W} {v : W}
    (hf : (integralGL O F n).IsHeckeFunction f)
    (hf' : (integralGL O F n).IsHeckeFunction f')
    (hv : ∀ k ∈ integralGL O F n, π k v = v) :
    π.heckeOp (integralGL O F n) f (π.heckeOp (integralGL O F n) f' v) =
      π.heckeOp (integralGL O F n) f' (π.heckeOp (integralGL O F n) f v) :=
  hf.heckeOp_comm hf' hv inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- `Subgroup.IsHeckeFunction.inv_apply_mul_apply_mem_of_apply_ne_zero` for `i ≠ j`: if some product
of entries were not in `O`, then the products `xᵢⱼ(c) g` with the transvections over `O` would lie
in infinitely many left cosets of `integralGL O F n`. -/
private theorem inv_apply_mul_apply_mem_of_apply_ne_zero_of_ne {A F : Type*} [CommSemiring A]
    [Field F] {O : ValuationSubring F} [Infinite (IsLocalRing.ResidueField O)] {f : GL n F → A}
    (hf : (integralGL O F n).IsHeckeFunction f) {g : GL n F} (hg : f g ≠ 0) {i j : n}
    (hij : i ≠ j) (a b : n) :
    ((g⁻¹ : GL n F) : Matrix n n F) a i * (g : Matrix n n F) j b ∈ O := by
  choose ρ hρ using IsLocalRing.residue_surjective (R := O)
  have hT (c : O) : TauCeti.transvectionUnit hij (c : F) ∈ integralGL O F n :=
    O.algebraMap_apply c ▸ transvectionUnit_algebraMap_mem_integralGL hij c
  have := hf.finite_support.to_subtype
  obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun x : IsLocalRing.ResidueField O ↦
      (⟨((TauCeti.transvectionUnit hij (ρ x : F) * g : GL n F) : GL n F ⧸ integralGL O F n),
        (QuotientGroup.apply_out_mk (fun g _ hk ↦ hf.mul_right g hk) _).trans_ne
          ((hf.mul_left g (hT (ρ x))).trans_ne hg)⟩ : {q : GL n F ⧸ integralGL O F n | f q.out ≠ 0})
  have hd : IsUnit (-ρ x + ρ y) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_neg, hρ, hρ, neg_add_eq_sub,
      sub_ne_zero]
    exact hxy.symm
  have hmem := QuotientGroup.eq.1 (congrArg Subtype.val h)
  have hprod : (TauCeti.transvectionUnit hij (ρ x : F) * g)⁻¹ *
      (TauCeti.transvectionUnit hij (ρ y : F) * g) =
        g⁻¹ * TauCeti.transvectionUnit hij ((-ρ x + ρ y : O) : F) * g := by
    push_cast
    rw [TauCeti.transvectionUnit_add, ← TauCeti.transvectionUnit_inv]
    simp [mul_assoc]
  rw [hprod] at hmem
  have hentry := (mem_integralGL_iff_forall_apply_mem.1 hmem).1 a b
  rw [TauCeti.coe_inv_mul_transvectionUnit_mul_apply, mul_right_comm] at hentry
  have hone : (1 : Matrix n n F) a b ∈ O := by
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  replace hentry := (O.valuation_le_one_iff _).2 ((add_mem_cancel_left hone).1 hentry)
  rwa [map_mul, (O.valuation_eq_one_iff _).1 hd, mul_one, O.valuation_le_one_iff] at hentry

/-- **The support of a Hecke function over an infinite residue field.** Let `f` be a Hecke function
for `(GL n F, integralGL O F n)`, where the residue field of `O` is infinite. If `f g ≠ 0`, then the
products of an entry of `g⁻¹` and an entry of `g` are in `O`, that is, `g⁻¹ Eᵢⱼ g` is a matrix over
`O` for all `i` and `j`. -/
theorem Subgroup.IsHeckeFunction.inv_apply_mul_apply_mem_of_apply_ne_zero {A F : Type*}
    [CommSemiring A] [Field F] {O : ValuationSubring F} [Infinite (IsLocalRing.ResidueField O)]
    {f : GL n F → A} (hf : (integralGL O F n).IsHeckeFunction f) {g : GL n F} (hg : f g ≠ 0)
    (a i j b : n) :
    ((g⁻¹ : GL n F) : Matrix n n F) a i * (g : Matrix n n F) j b ∈ O := by
  obtain hij | rfl := ne_or_eq i j
  · exact inv_apply_mul_apply_mem_of_apply_ne_zero_of_ne hf hg hij a b
  by_cases hn : ∃ k, i ≠ k
  · -- insert `∑ l, g k l * g⁻¹ l k = 1` for an index `k ≠ i`
    obtain ⟨k, hk⟩ := hn
    have h1 : ∑ l, (g : Matrix n n F) k l * ((g⁻¹ : GL n F) : Matrix n n F) l k = 1 := by
      rw [← Matrix.mul_apply, Units.mul_inv, Matrix.one_apply_eq]
    rw [← mul_one (_ * _), ← h1, Finset.mul_sum]
    refine sum_mem fun l _ ↦ ?_
    convert mul_mem (inv_apply_mul_apply_mem_of_apply_ne_zero_of_ne hf hg hk a l)
      (inv_apply_mul_apply_mem_of_apply_ne_zero_of_ne hf hg hk.symm l b) using 1
    ring
  · push Not at hn
    have h1 : ((g⁻¹ : GL n F) : Matrix n n F) i i * (g : Matrix n n F) i i = 1 := by
      rw [← Matrix.one_apply_eq (α := F) i, ← Units.inv_mul g, Matrix.mul_apply,
        Finset.sum_eq_single i (fun k _ hk ↦ absurd (hn k).symm hk) (by simp)]
    rw [← hn a, ← hn b, h1]
    exact one_mem _

/-- **Gelfand's trick for double coset operators of `GL_n(F)` over a valuation subring `O`.** If
every double coset of `K = integralGL O F n` is a finite union of left cosets, then on `K`-fixed
vectors the double coset operators `[K g K]` and `[K g' K]` commute. -/
theorem Representation.doubleCosetOperator_apply_comm_integralGL {A W F : Type*} [CommSemiring A]
    [AddCommMonoid W] [Module A W] [Field F] (O : ValuationSubring F)
    [TauCeti.FiniteStabilizerOrbits (GL n F) (GL n F ⧸ integralGL O F n)]
    {π : Representation A (GL n F) W} {v : W} (hv : ∀ k ∈ integralGL O F n, π k v = v)
    (g g' : GL n F) :
    π.doubleCosetOperator (integralGL O F n) g
        (π.doubleCosetOperator (integralGL O F n) g' v) =
      π.doubleCosetOperator (integralGL O F n) g'
        (π.doubleCosetOperator (integralGL O F n) g v) := by
  have hg := (integralGL O F n).isHeckeFunction_indicator_doubleCoset (A := A) g
  have hg' := (integralGL O F n).isHeckeFunction_indicator_doubleCoset (A := A) g'
  rw [doubleCosetOperator_def, doubleCosetOperator_def,
    heckeOperator_apply_eq_heckeOp _ hg.finite_support,
    heckeOperator_apply_eq_heckeOp _ hg'.finite_support,
    heckeOperator_apply_eq_heckeOp _ hg.finite_support,
    heckeOperator_apply_eq_heckeOp _ hg'.finite_support]
  exact hg.heckeOp_comm_integralGL O hg' hv

/-- **Gelfand's trick (commutativity of the Hecke algebra) for `GL_n(F)` over a valuation subring
`O`.** The algebra of Hecke functions of `(GL n F, integralGL O F n)` over a commutative semiring
`A` is commutative. -/
instance Subgroup.HeckeFunctionAlgebra.instCommSemiringIntegralGL {A F : Type*} [CommSemiring A]
    [Field F] (O : ValuationSubring F) :
    CommSemiring ((integralGL O F n).HeckeFunctionAlgebra A) where
  mul_comm :=
    commute_of_inv_mem_doubleCoset inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- **The Hecke algebra of level `GL_n(O)` is commutative**, for a valuation subring `O` of a
field `F` such that every double coset of `GL_n(O)` in `GL_n(F)` is a finite union of left
cosets. -/
instance ValuationSubring.isMulCommutative_heckeAlgebraLevel_integralGL {A F : Type*} [CommRing A]
    [Field F] (O : ValuationSubring F)
    [TauCeti.FiniteStabilizerOrbits (GL n F) (GL n F ⧸ integralGL O F n)] :
    IsMulCommutative (TauCeti.HeckeAlgebraLevel (GL n F) (integralGL O F n) A) :=
  (Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv
    (integralGL O F n) A).toMulEquiv.isMulCommutative.1 ⟨⟨mul_comm⟩⟩

/-- The integral points over the ring of integers `v.integer` of a valuation are the integral
points over its valuation subring, which has the same elements. -/
theorem Valuation.integralGL_integer_eq {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) :
    integralGL v.integer F n = integralGL v.valuationSubring F n :=
  (rfl)

/-- **The Hecke algebra of level `GL_n(𝒪)` is commutative**, for the ring of integers
`𝒪 = v.integer` of a valuation `v` on a field `F`, such as `𝒪[F]`, when every double coset of
`GL_n(𝒪)` in `GL_n(F)` is a finite union of left cosets. -/
instance Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer {A F Γ₀ : Type*}
    [CommRing A] [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [h : TauCeti.FiniteStabilizerOrbits (GL n F) (GL n F ⧸ integralGL v.integer F n)] :
    IsMulCommutative (TauCeti.HeckeAlgebraLevel (GL n F) (integralGL v.integer F n) A) := by
  revert h
  rw [v.integralGL_integer_eq]
  intro _
  infer_instance

end GLnValuation

end
