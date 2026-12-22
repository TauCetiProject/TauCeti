/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Cyclic
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Modules over cyclic crossed products

For the cyclic crossed system of `(S, σ, b)`, a semilinear action on an `S`-module `V` is the
same as one operator `Φ` with `Φ(s v) = σ(s) Φ(v)` and `Φ^n = b`.

The main example is a Frobenius polynomial block. Let `τ` be an `F`-algebra automorphism of `L`
with `τ^n = 1`, let `m` be a polynomial over `F` with unit constant coefficient, and let `Φ` be a
`τ`-semilinear operator on an `L`-module `V` with `m(Φ^n) = 0`. Then the cyclic algebra of
`(L ⊗[F] F[X]/(m), τ ⊗ 1, 1 ⊗ X)` acts on `V`, with `U` acting as `Φ`. So such operators can be
studied as modules over one algebra.

## Main declarations

* `TauCeti.CrossedSystem.cyclicSemilinearActionEquiv`: actions are operators `Φ`.
* `TauCeti.CrossedSystem.cyclicBlockLift`: the action on a Frobenius polynomial block.
-/

public section

namespace TauCeti.CrossedSystem

open _root_.Polynomial
open scoped TensorProduct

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
theorem toAlgHom_cyclicSemilinearAction_cyclicGen :
    (cyclicSemilinearAction σ n b hb hσ Φ hsmul hpow).toAlgHom (cyclicGen σ n b hb hσ) = Φ := by
  have h : (cyclicSemilinearAction σ n b hb hσ Φ hsmul hpow).toAlgHom =
      cyclicLift σ n b hb hσ ⟨(_root_.Algebra.lsmul k k V, Φ),
        fun s ↦ LinearMap.ext (hsmul s), LinearMap.ext hpow⟩ :=
    Algebra.algHom_ext
      (fun s ↦ by rw [SemilinearAction.toAlgHom_inc, cyclicLift_inc])
      (fun g ↦ by
        rw [SemilinearAction.toAlgHom_basis, cyclicSemilinearAction,
          SemilinearAction.ofAlgHom_operator])
  rw [h, cyclicLift_cyclicGen]

/-- In the action given by `Φ`, the class of `i`, with `0 ≤ i < n`, acts as `Φ^i`. -/
@[simp]
theorem cyclicSemilinearAction_operator (g : Multiplicative (ZMod n)) :
    (cyclicSemilinearAction σ n b hb hσ Φ hsmul hpow).operator g = Φ ^ g.toAdd.val := by
  rw [← SemilinearAction.toAlgHom_basis, basis_cyclic_eq_cyclicGen_pow, map_pow,
    toAlgHom_cyclicSemilinearAction_cyclicGen]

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
  left_inv Φ := Subtype.ext (toAlgHom_cyclicSemilinearAction_cyclicGen ..)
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

section Block

variable {F : Type u} {L : Type v} [CommRing F] [CommRing L] [_root_.Algebra F L]
  (τ : L ≃ₐ[F] L) (n : ℕ) [NeZero n] (hτ : τ ^ n = 1) (m : F[X]) (hm0 : IsUnit (m.coeff 0))
  {V : Type z} [AddCommGroup V] [Module F V] [Module L V] [IsScalarTower F L V]
  (Φ : Module.End F V) (hsmul : ∀ (l : L) v, Φ (l • v) = τ l • Φ v)
  (hm : aeval (Φ ^ n) m = 0)

/-- The **action on a Frobenius polynomial block**. Let `τ^n = 1` with `n ≠ 0`, let the constant
coefficient of `m` be a unit, and let `Φ(l v) = τ(l) Φ(v)` with `m(Φ^n) = 0`. Then the cyclic
algebra of `(L ⊗[F] F[X]/(m), τ ⊗ 1, 1 ⊗ X)` acts on `V`: `L` acts by scalars, `X` as `Φ^n`
and `U` as `Φ`. -/
noncomputable def cyclicBlockLift :
    Algebra (cyclic (ScalarAut.toAlgAut (A := AdjoinRoot m) τ) n
      (Units.map ((_root_.Algebra.TensorProduct.includeRight :
          AdjoinRoot m →ₐ[F] L ⊗[F] AdjoinRoot m) : AdjoinRoot m →* L ⊗[F] AdjoinRoot m)
        (AdjoinRoot.isUnit_root_of_isUnit_coeff_zero hm0).unit)
      (by simp) fun s ↦ by rw [← map_pow, hτ, map_one, AlgEquiv.one_apply, mul_comm]) →ₐ[F]
      Module.End F V :=
  let ρ := (AdjoinRoot.algHomEquiv (Module.End F V) m).symm ⟨Φ ^ n, hm⟩
  have hΦ (l : L) : Φ * _root_.Algebra.lsmul F F V l = _root_.Algebra.lsmul F F V (τ l) * Φ :=
    LinearMap.ext (hsmul l)
  have hl (l : L) : Commute (_root_.Algebra.lsmul F F V l) (Φ ^ n) := by
    have h := pow_mul_map_eq_map_pow_mul _ _ hΦ n l
    rw [hτ, AlgEquiv.one_apply] at h
    exact h.symm
  have hρ {a : Module.End F V} (ha : Commute a (Φ ^ n)) (x : AdjoinRoot m) : Commute a (ρ x) := by
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      simp only [ρ, AdjoinRoot.algHomEquiv_symm_apply_mk]
      exact _root_.Algebra.commute_of_mem_adjoin_singleton_of_commute
        (aeval_mem_adjoin_singleton F (Φ ^ n)) ha
  cyclicLift _ _ _ _ _
    ⟨(_root_.Algebra.TensorProduct.lift (_root_.Algebra.lsmul F F V) ρ fun l x ↦ hρ (hl l) x, Φ),
      fun s ↦ by
        dsimp only
        induction s using TensorProduct.inductionOn with
        | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht]
        | tmul l x =>
          simp only [ScalarAut.toAlgAut_tmul, _root_.Algebra.TensorProduct.lift_tmul]
          rw [← mul_assoc, hΦ, mul_assoc, (hρ (Commute.self_pow Φ n) x).eq, mul_assoc],
      by
        have h : ρ (AdjoinRoot.root m) = Φ ^ n := AdjoinRoot.algHomEquiv_symm_apply_root _
        simp [h]⟩

/-- In the block action, `l ⊗ p(X)` sends `v` to `l p(Φ^n) v`. -/
@[simp]
theorem cyclicBlockLift_inc_tmul_mk (l : L) (p : F[X]) (v : V) :
    cyclicBlockLift τ n hτ m hm0 Φ hsmul hm
        (Algebra.inc _ (l ⊗ₜ[F] AdjoinRoot.mk m p)) v = l • aeval (Φ ^ n) p v := by
  rw [cyclicBlockLift, cyclicLift_inc]
  dsimp only
  rw [_root_.Algebra.TensorProduct.lift_tmul, mul_apply_eq_comp,
    _root_.Algebra.lsmul_apply, AdjoinRoot.algHomEquiv_symm_apply_mk]

/-- In the block action, the generator `U` acts as `Φ`. -/
@[simp]
theorem cyclicBlockLift_cyclicGen :
    cyclicBlockLift τ n hτ m hm0 Φ hsmul hm (cyclicGen ..) = Φ := by
  rw [cyclicBlockLift, cyclicLift_cyclicGen]

end Block

end TauCeti.CrossedSystem
