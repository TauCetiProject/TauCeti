/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Basic
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Basic

/-!
# Crossed systems with commutative coefficients

The library has two crossed products. `TauCeti.CrossedSystem.Algebra` takes a coefficient algebra,
which need not be commutative, automorphisms of it indexed by a monoid `G`, and unit factors. The
automorphisms compose up to inner conjugation by the unit factors. If the coefficients are
commutative, then the automorphisms form an action of `G`. `TauCeti.CrossedProduct` takes a
`2`-cocycle of the group of all `k`-algebra automorphisms of a commutative `k`-algebra `L`. If the
coefficients of a crossed system are commutative, then the factors along a multiplicative section
of the action form such a cocycle. If the action identifies `G` with that automorphism group, then
the two algebras are isomorphic. No finiteness and no Galois hypothesis is necessary.

The isomorphism follows the construction of `TauCeti.CrossedSystem.Algebra.congr`. It reindexes the
basis along `G ≃* Aut_k(L)` and does not transport the coefficients.

## Main definitions

* `TauCeti.CrossedSystem.toTwoCocycle`: the `2`-cocycle of a crossed system.
* `TauCeti.CrossedSystem.Algebra.equivCrossedProduct`: the isomorphism of the two crossed products.
-/

public section

namespace TauCeti.CrossedSystem

variable {k L G : Type*} [CommSemiring k] [CommRing L] [_root_.Algebra k L] [Monoid G]
  (c : CrossedSystem k L G)

/-- A crossed system with commutative coefficients, restricted along a multiplicative section of
its action, is a `2`-cocycle of the automorphisms of the coefficients. -/
def toTwoCocycle (s : (L ≃ₐ[k] L) →* G) (hs : ∀ σ, c.action (s σ) = σ) : TwoCocycle k L where
  toFun σ τ := c.factor (s σ) (s τ)
  isMulCocycle₂ := fun σ τ ρ ↦ by
    have h := c.factor_assoc (s σ) (s τ) (s ρ)
    rw [hs, ← map_mul, ← map_mul] at h
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, mul_comm]
    simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
    exact h

/-- The values of the cocycle of a crossed system are its factors along the section. -/
@[simp]
theorem toTwoCocycle_toFun (s : (L ≃ₐ[k] L) →* G) (hs : ∀ σ, c.action (s σ) = σ)
    (σ τ : L ≃ₐ[k] L) : (c.toTwoCocycle s hs).toFun σ τ = c.factor (s σ) (s τ) := (rfl)

namespace Algebra

variable (q : G ≃* (L ≃ₐ[k] L)) (hq : ∀ g, c.action g = q g)

/-- The comparison map of the two crossed products. -/
private noncomputable def toCrossedProduct :
    Algebra c →ₐ[k] CrossedProduct (c.toTwoCocycle (q.symm : (L ≃ₐ[k] L) →* G)
      fun σ ↦ (hq _).trans (q.apply_symm_apply σ)) :=
  lift ⟨(CrossedProduct.inc _, fun g ↦ CrossedProduct.basis _ (q g)),
    fun g d ↦ by simp only [CrossedProduct.basis_mul_inc, hq],
    fun g h ↦ by
      simp only [map_mul]
      rw [CrossedProduct.basis_mul_basis, toTwoCocycle_toFun]
      simp only [MonoidHom.coe_ofClass, q.symm_apply_apply],
    by
      simp only [map_one, CrossedProduct.basis_one, toTwoCocycle_toFun, c.factor_one_left,
        Units.val_one]⟩

/-- The comparison map is the change of basis along `q`, so it is bijective. -/
private theorem coe_toCrossedProduct :
    ⇑(toCrossedProduct c q hq) =
      (basis c).equiv (CrossedProduct.basis (c.toTwoCocycle (q.symm : (L ≃ₐ[k] L) →* G)
        fun σ ↦ (hq _).trans (q.apply_symm_apply σ))) q.toEquiv := by
  funext a
  induction a using induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_basis g d =>
    simp only [toCrossedProduct, lift_smul_basis, map_smul, Module.Basis.equiv_apply,
      CrossedProduct.smul_def, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]

/-- **The two crossed products agree.** Let a crossed system have commutative coefficients `L`, and
let its action identify its monoid with `Aut_k(L)`. Then its algebra is the crossed product of its
cocycle. -/
noncomputable def equivCrossedProduct :
    Algebra c ≃ₐ[k] CrossedProduct (c.toTwoCocycle (q.symm : (L ≃ₐ[k] L) →* G)
      fun σ ↦ (hq _).trans (q.apply_symm_apply σ)) :=
  AlgEquiv.ofBijective (toCrossedProduct c q hq) <| by
    rw [coe_toCrossedProduct]
    exact LinearEquiv.bijective _

/-- The comparison restricts to the inclusion of the coefficients. -/
@[simp]
theorem equivCrossedProduct_inc (d : L) :
    equivCrossedProduct c q hq (inc c d) = CrossedProduct.inc _ d := by
  simp only [equivCrossedProduct, AlgEquiv.ofBijective_apply, toCrossedProduct, lift_inc]

/-- The comparison sends the basis element of `g` to the basis element of `q g`. -/
@[simp]
theorem equivCrossedProduct_basis (g : G) :
    equivCrossedProduct c q hq (basis c g) = CrossedProduct.basis _ (q g) := by
  simp only [equivCrossedProduct, AlgEquiv.ofBijective_apply, toCrossedProduct, lift_basis]

/-- The comparison is linear over the coefficients. -/
@[simp]
theorem equivCrossedProduct_smul (d : L) (a : Algebra c) :
    equivCrossedProduct c q hq (d • a) = d • equivCrossedProduct c q hq a := by
  rw [smul_def, map_mul, equivCrossedProduct_inc, CrossedProduct.smul_def]

/-- The comparison reindexes the coordinates along `q`. -/
@[simp]
theorem repr_equivCrossedProduct (a : Algebra c) (σ : L ≃ₐ[k] L) :
    (CrossedProduct.basis _).repr (equivCrossedProduct c q hq a) σ =
      (basis c).repr a (q.symm σ) := by
  obtain ⟨g, rfl⟩ := q.surjective σ
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul_basis h d => simp [Finsupp.single_apply_left q.injective]

/-- The inverse comparison restricts to the inclusion of the coefficients. -/
@[simp]
theorem equivCrossedProduct_symm_inc (d : L) :
    (equivCrossedProduct c q hq).symm (CrossedProduct.inc _ d) = inc c d :=
  (equivCrossedProduct c q hq).symm_apply_eq.mpr (equivCrossedProduct_inc c q hq d).symm

/-- The inverse comparison sends the basis element of `σ` to the basis element of `q.symm σ`. -/
@[simp]
theorem equivCrossedProduct_symm_basis (σ : L ≃ₐ[k] L) :
    (equivCrossedProduct c q hq).symm (CrossedProduct.basis _ σ) = basis c (q.symm σ) := by
  rw [AlgEquiv.symm_apply_eq, equivCrossedProduct_basis, q.apply_symm_apply]

/-- The inverse comparison is linear over the coefficients. -/
@[simp]
theorem equivCrossedProduct_symm_smul (d : L)
    (a : CrossedProduct (c.toTwoCocycle (q.symm : (L ≃ₐ[k] L) →* G)
      fun σ ↦ (hq _).trans (q.apply_symm_apply σ))) :
    (equivCrossedProduct c q hq).symm (d • a) = d • (equivCrossedProduct c q hq).symm a := by
  rw [AlgEquiv.symm_apply_eq, equivCrossedProduct_smul, AlgEquiv.apply_symm_apply]

/-- The inverse comparison reindexes the coordinates along `q.symm`. -/
@[simp]
theorem repr_equivCrossedProduct_symm
    (a : CrossedProduct (c.toTwoCocycle (q.symm : (L ≃ₐ[k] L) →* G)
      fun σ ↦ (hq _).trans (q.apply_symm_apply σ))) (g : G) :
    (basis c).repr ((equivCrossedProduct c q hq).symm a) g =
      (CrossedProduct.basis _).repr a (q g) := by
  rw [← q.symm_apply_apply g, ← repr_equivCrossedProduct c q hq, AlgEquiv.apply_symm_apply,
    q.symm_apply_apply]

end Algebra

end TauCeti.CrossedSystem
