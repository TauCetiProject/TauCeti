/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Cyclic.Basic
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module

/-!
# Modules over cyclic crossed products

For the cyclic crossed system of `(S, σ, b)`, a semilinear action on an `S`-module `V` is the
same as one operator `Φ` with `Φ(s v) = σ(s) Φ(v)` and `Φ^n = b`.

## Main declarations

* `TauCeti.CrossedSystem.cyclicSemilinearActionEquiv`: actions are operators `Φ`.

## References

* G. Karpilovsky, *Projective Representations of Finite Groups* (1985), for crossed systems over
  noncommutative coefficients and their semilinear modules.
-/

public section

namespace TauCeti.CrossedSystem

universe u v z

section Operator

variable {k : Type u} {S : Type v} [CommSemiring k] [Semiring S] [_root_.Algebra k S]
  (σ : S ≃ₐ[k] S) (n : ℕ) [NeZero n] (b : Sˣ) (hb : σ b = b)
  (hσ : ∀ s, (σ ^ n) s * b = b * s)
  {V : Type z} [AddCommMonoid V] [Module k V] [Module S V] [IsScalarTower k S V]

/-- The semilinear action of the cyclic crossed system given by an operator `Φ` with
`Φ(s v) = σ(s) Φ(v)` and `Φ^n = b`, when `σ b = b`, `σ^n(s) b = b s` and `n ≠ 0`. -/
noncomputable def cyclicSemilinearAction (Φ : Module.End k V)
    (hsmul : ∀ (s : S) v, Φ (s • v) = σ s • Φ v) (hpow : ∀ v, (Φ ^ n) v = (b : S) • v) :
    SemilinearAction (cyclic σ n b hb hσ) V :=
  .ofAlgHom (cyclicLift σ n b hb hσ ⟨(_root_.Algebra.lsmul k k V, Φ),
    fun s ↦ LinearMap.ext (hsmul s), LinearMap.ext hpow⟩) fun s ↦ cyclicLift_inc _ _ _ _ _ _ s

variable (Φ : Module.End k V) (hsmul : ∀ (s : S) v, Φ (s • v) = σ s • Φ v)
  (hpow : ∀ v, (Φ ^ n) v = (b : S) • v)

/-- In the action given by `Φ`, the generator `U` acts as `Φ`. -/
@[simp]
theorem cyclicSemilinearAction_toAlgHom_cyclicGen :
    (cyclicSemilinearAction σ n b hb hσ Φ hsmul hpow).toAlgHom (cyclicGen σ n b hb hσ) = Φ := by
  rw [cyclicSemilinearAction, SemilinearAction.toAlgHom_ofAlgHom, cyclicLift_cyclicGen]

/-- In the action given by `Φ`, the class of `i`, with `0 ≤ i < n`, acts as `Φ^i`. -/
@[simp]
theorem cyclicSemilinearAction_operator (g : Multiplicative (ZMod n)) :
    (cyclicSemilinearAction σ n b hb hσ Φ hsmul hpow).operator g = Φ ^ g.toAdd.val := by
  rw [← SemilinearAction.toAlgHom_basis, basis_cyclic_eq_cyclicGen_pow, map_pow,
    cyclicSemilinearAction_toAlgHom_cyclicGen]

/-- Semilinear actions of the cyclic crossed system, for `σ b = b`, `σ^n(s) b = b s` and
`n ≠ 0`, are the operators `Φ` with `Φ(s v) = σ(s) Φ(v)` and `Φ^n = b`. -/
noncomputable def cyclicSemilinearActionEquiv :
    {Φ : Module.End k V // (∀ (s : S) v, Φ (s • v) = σ s • Φ v) ∧
        ∀ v, (Φ ^ n) v = (b : S) • v} ≃ SemilinearAction (cyclic σ n b hb hσ) V where
  toFun Φ := cyclicSemilinearAction σ n b hb hσ Φ.val Φ.property.1 Φ.property.2
  invFun a := ⟨a.toAlgHom (cyclicGen σ n b hb hσ),
    fun s v ↦ by
      have h := DFunLike.congr_fun
        (congrArg a.toAlgHom (cyclicGen_mul_inc σ n b hb hσ s)) v
      simpa only [map_mul, mul_apply_eq_comp, SemilinearAction.toAlgHom_inc,
        _root_.Algebra.lsmul_apply] using h,
    fun v ↦ by
      rw [← map_pow, cyclicGen_pow_card, SemilinearAction.toAlgHom_inc,
        _root_.Algebra.lsmul_apply]⟩
  left_inv Φ := Subtype.ext (cyclicSemilinearAction_toAlgHom_cyclicGen ..)
  right_inv a := by
    ext g : 2
    rw [cyclicSemilinearAction_operator, ← map_pow, ← basis_cyclic_eq_cyclicGen_pow,
      SemilinearAction.toAlgHom_basis]

/-- The correspondence sends `Φ` to the action given by `Φ`. -/
@[simp]
theorem cyclicSemilinearActionEquiv_apply
    (Φ : {Φ : Module.End k V // (∀ (s : S) v, Φ (s • v) = σ s • Φ v) ∧
      ∀ v, (Φ ^ n) v = (b : S) • v}) :
    cyclicSemilinearActionEquiv σ n b hb hσ Φ =
      cyclicSemilinearAction σ n b hb hσ Φ.val Φ.property.1 Φ.property.2 := (rfl)

/-- The inverse correspondence evaluates the action at `U`. -/
@[simp]
theorem cyclicSemilinearActionEquiv_symm_apply_coe
    (a : SemilinearAction (cyclic σ n b hb hσ) V) :
    ((cyclicSemilinearActionEquiv σ n b hb hσ).symm a).val =
      a.toAlgHom (cyclicGen σ n b hb hσ) := (rfl)

end Operator

end TauCeti.CrossedSystem
