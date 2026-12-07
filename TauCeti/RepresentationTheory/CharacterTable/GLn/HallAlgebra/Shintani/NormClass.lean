/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Shintani norm classes and characterization of Shintani descent

For an extension of finite fields `k ⊆ k'`, `Γ = Gal(k'/k)`, and `σ ∈ Γ` with fixed field `k₀`,
the *Shintani norm* of `δ ∈ GL_n(k')` along `σ` is the twisted norm
`Nm_σ(δ) := δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)`, which equals `(δσ)^(ord σ)` inside the semidirect
product `GalSemidirect k k' n = GL_n(k') ⋊ Γ`.

By the existence of twisted roots (`TauCeti.exists_isTwistedRoot_glMapMulAut`), every `Nm_σ(δ)` is
conjugate in `GL_n(k')` to an element `γ ∈ GL_n(k₀)`. By Krull-Schmidt cancellation over `k₀[X]`,
this element `γ` is unique up to conjugacy in `GL_n(k₀)`, so for any `X ∈ HallAlgebra k₀` the
*Shintani lift* `shintaniLift σ hσ X δ := X(γ)` is well-defined and independent of the choice of
`γ`.

A class function `Ψ` on `GalSemidirect k k' n` descends to `X` over the coset of `σ` if and only
if `Ψ(δσ) = shintaniLift σ hσ X δ` for every `δ ∈ GL_n(k')`. Moreover, when `k' ≠ k`, the relation
`LiftsTo Z A A'` does not determine `A'` from `A`: adding the character induced from the trivial
character of the normal subgroup `GL_m(k')` shows that `LiftsTo Z A A'` implies
`LiftsTo Z A (A' + |Γ| • constOne)`.

## Main definitions

* `TauCeti.HallAlgebra.shintaniNorm`: the twisted norm `Nm_σ(δ) = δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)` in
  `GL_n(k')`.
* `TauCeti.HallAlgebra.shintaniLift`: the Shintani lift `Sh_σ(X)(δ) = X(γ_δ)` of `X` along `σ`.

## Main results

* `TauCeti.HallAlgebra.exists_equiv_of_prod_equiv`: if a bijection `ι × s ≃ ι × t` with finite
  nonempty `ι` preserves a `Setoid` on `s ⊕ t`, then a bijection `s ≃ t` already preserves it.
* `TauCeti.HallAlgebra.nonempty_linearEquiv_of_fun_linearEquiv`: Krull-Schmidt cancellation of a
  finite nonempty direct-power factor `(ι → M) ≃ₗ[A] (ι → N)` for a finite-length module `M` and
  an Artinian module `N`.
* `TauCeti.HallAlgebra.nonempty_aeval'_map_linearEquiv_fun`: scalar restriction of the
  `k'[X]`-module of `γ.map (algebraMap k₀ k')` is isomorphic over `k₀[X]` to
  `Fin (finrank k₀ k') → AEval' γ.mulVecLin`.
* `TauCeti.HallAlgebra.isConj_of_map`: two elements of `GL_n(k₀)` conjugate in `GL_n(k')` for a
  finite extension `k₀ ⊆ k'` are already conjugate in `GL_n(k₀)`.
* `TauCeti.HallAlgebra.inl_mul_inr_pow_eq_twistedNorm`,
  `TauCeti.HallAlgebra.inl_mul_inr_pow_orderOf_eq_shintaniNorm`,
  `TauCeti.HallAlgebra.shintaniNorm_twisted_conj`: twisted-norm powers in `GalSemidirect k k' n`
  and behavior of `Nm_σ` under `σ`-twisted conjugation.
* `TauCeti.HallAlgebra.exists_isConj_map_shintaniNorm`: `Nm_σ(δ)` is conjugate in `GL_n(k')` to
  the image of some `γ ∈ GL_n(k₀)`.
* `TauCeti.HallAlgebra.shintaniLift_eq_of_isConj`, `TauCeti.HallAlgebra.shintaniLift_eq_of_eq`,
  `TauCeti.HallAlgebra.shintaniLift_twisted_conj`: independence of `Sh_σ(X)(δ)` from the chosen
  norm-class representative `γ ∈ GL_n(k₀)` and invariance under `σ`-twisted conjugation.
* `TauCeti.HallAlgebra.descendsOnCoset_iff_forall_shintaniLift`,
  `TauCeti.HallAlgebra.descendsTo_iff_forall_shintaniLift`: characterization of coset descent and
  `DescendsTo` in terms of `shintaniLift`.
* `TauCeti.HallAlgebra.LiftsTo.zero_card_aut_smul_constOne`,
  `TauCeti.HallAlgebra.LiftsTo.add_card_aut_smul_constOne`: for a nontrivial extension `k ⊊ k'`,
  `LiftsTo Z 0 (|Γ| • constOne)` holds, so `LiftsTo Z A A'` implies
  `LiftsTo Z A (A' + |Γ| • constOne)`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Extends `TauCeti/RepresentationTheory/CharacterTable/GLn/HallAlgebra/Shintani/Lift.lean`
  (adapted from `src/Lib/LocalGL/Shintani/CosetDescent.lean` of https://github.com/lsernau/grh-lean
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix Module Polynomial SemidirectProduct TauCeti
open scoped BigOperators DirectSum

namespace TauCeti.HallAlgebra

/-! ### Krull-Schmidt power cancellation and conjugacy descent -/

section ConjugacyDescent

/-- If a bijection `ι × s ≃ ι × t` with finite nonempty `ι` matches each `s`-coordinate with a
`Setoid`-equivalent `t`-coordinate, then there is already a matching bijection `s ≃ t`. -/
theorem exists_equiv_of_prod_equiv {ι s t : Type*} [Finite ι] [Nonempty ι] [Finite s] [Finite t]
    (r : Setoid (s ⊕ t)) (eMatch : ι × s ≃ ι × t)
    (heMatch : ∀ p : ι × s, r (.inl p.snd) (.inr (eMatch p).snd)) :
    ∃ e : s ≃ t, ∀ i : s, r (.inl i) (.inr (e i)) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite s
  let := Fintype.ofFinite t
  let clsL : s → Quotient r := fun i ↦ Quotient.mk r (.inl i)
  let clsR : t → Quotient r := fun j ↦ Quotient.mk r (.inr j)
  have hcard (c : Quotient r) :
      Fintype.card {i : s // clsL i = c} = Fintype.card {j : t // clsR j = c} := by
    refine Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := ι)) ?_
    have hL : Fintype.card {p : ι × s // clsL p.snd = c} =
        Fintype.card ι * Fintype.card {i : s // clsL i = c} :=
      (Fintype.card_congr (Equiv.mk (fun ⟨⟨k, i⟩, hi⟩ ↦ (k, ⟨i, hi⟩))
        (fun ⟨k, ⟨i, hi⟩⟩ ↦ ⟨(k, i), hi⟩) (fun _ ↦ rfl) (fun _ ↦ rfl))).trans
        (Fintype.card_prod _ _)
    have hR : Fintype.card {q : ι × t // clsR q.snd = c} =
        Fintype.card ι * Fintype.card {j : t // clsR j = c} :=
      (Fintype.card_congr (Equiv.mk (fun ⟨⟨k, j⟩, hj⟩ ↦ (k, ⟨j, hj⟩))
        (fun ⟨k, ⟨j, hj⟩⟩ ↦ ⟨(k, j), hj⟩) (fun _ ↦ rfl) (fun _ ↦ rfl))).trans
        (Fintype.card_prod _ _)
    rw [← hL, ← hR]
    refine Fintype.card_congr (Equiv.subtypeEquiv eMatch fun p ↦ ?_)
    have hclsp : clsL p.snd = clsR (eMatch p).snd := Quotient.sound (heMatch p)
    rw [hclsp]
  let e : s ≃ t := (Equiv.sigmaFiberEquiv clsL).symm.trans <|
    (Equiv.sigmaCongrRight fun c ↦ Fintype.equivOfCardEq (hcard c)).trans
      (Equiv.sigmaFiberEquiv clsR)
  exact ⟨e, fun i ↦ Quotient.exact (by simpa [e, Equiv.sigmaFiberEquiv] using
    ((Fintype.equivOfCardEq (hcard (clsL i))) ⟨i, rfl⟩).property.symm)⟩

/-- **Krull-Schmidt cancellation of a finite nonempty power**: if `M` has finite length, `N` is
Artinian, and `(ι → M) ≃ₗ[A] (ι → N)` for a finite nonempty index type `ι`, then `M ≃ₗ[A] N`. -/
theorem nonempty_linearEquiv_of_fun_linearEquiv {A M N ι : Type*} [Ring A]
    [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
    [AddCommGroup N] [Module A N] [IsArtinian A N]
    [Finite ι] [Nonempty ι] (e : (ι → M) ≃ₗ[A] (ι → N)) : Nonempty (M ≃ₗ[A] N) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨s, hs, ⟨d₁⟩⟩ := exists_linearEquiv_directSum_isIndecomposableModule (A := A) (M := M)
  obtain ⟨t, ht, ⟨d₂⟩⟩ := exists_linearEquiv_directSum_isIndecomposableModule (A := A) (M := N)
  let eSumM : (ι → M) ≃ₗ[A] ⨁ p : ι × s, (p.snd : Submodule A M) :=
    (LinearEquiv.piCongrRight fun _ : ι ↦
      d₁.trans (DirectSum.linearEquivFunOnFintype A s _)).trans <|
      ({ toFun := fun f p ↦ f p.fst p.snd, invFun := fun g i j ↦ g (i, j),
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        (ι → (x : s) → (x : Submodule A M)) ≃ₗ[A] ((p : ι × s) → (p.snd : Submodule A M))).trans
      (DirectSum.linearEquivFunOnFintype A (ι × s) _).symm
  let eSumN : (ι → N) ≃ₗ[A] ⨁ q : ι × t, (q.snd : Submodule A N) :=
    (LinearEquiv.piCongrRight fun _ : ι ↦
      d₂.trans (DirectSum.linearEquivFunOnFintype A t _)).trans <|
      ({ toFun := fun f q ↦ f q.fst q.snd, invFun := fun g i j ↦ g (i, j),
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        (ι → (y : t) → (y : Submodule A N)) ≃ₗ[A] ((q : ι × t) → (q.snd : Submodule A N))).trans
      (DirectSum.linearEquivFunOnFintype A (ι × t) _).symm
  obtain ⟨eMatch, heMatch⟩ := exists_equiv_linearEquiv_of_directSum eSumM (e.trans eSumN)
    (fun p : ι × s ↦ hs p.snd p.snd.property) (fun q : ι × t ↦ ht q.snd q.snd.property)
  let iso : Setoid (s ⊕ t) :=
    { r := fun a b ↦ match a, b with
        | .inl i, .inl i' => Nonempty ((i : Submodule A M) ≃ₗ[A] (i' : Submodule A M))
        | .inl i, .inr j => Nonempty ((i : Submodule A M) ≃ₗ[A] (j : Submodule A N))
        | .inr j, .inl i => Nonempty ((j : Submodule A N) ≃ₗ[A] (i : Submodule A M))
        | .inr j, .inr j' => Nonempty ((j : Submodule A N) ≃ₗ[A] (j' : Submodule A N))
      iseqv := ⟨fun a ↦ by cases a <;> exact ⟨LinearEquiv.refl _ _⟩,
        fun {a b} h ↦ by cases a <;> cases b <;> obtain ⟨f⟩ := h <;> exact ⟨f.symm⟩,
        fun {a b c} h₁ h₂ ↦ by cases a <;> cases b <;> cases c <;>
          obtain ⟨f₁⟩ := h₁ <;> obtain ⟨f₂⟩ := h₂ <;> exact ⟨f₁.trans f₂⟩⟩ }
  obtain ⟨eST, heST⟩ := exists_equiv_of_prod_equiv iso eMatch heMatch
  exact ⟨d₁.trans <| (DirectSum.lequivCongrLeft A eST).trans <|
    (DFinsupp.mapRange.linearEquiv fun j ↦
      (heST (eST.symm j)).some.trans (LinearEquiv.ofEq _ _ (by rw [eST.apply_symm_apply]))).trans
      d₂.symm⟩

variable {k₀ k' n : Type*} [Field k₀] [Field k'] [Algebra k₀ k'] [Module.Finite k₀ k']
  [Fintype n] [DecidableEq n]

/-- Restricting scalars of the polynomial evaluation module of `γ.map (algebraMap k₀ k')` from
`k'[X]` to `k₀[X]` yields `[k' : k₀]` copies of the base evaluation module `AEval' γ.mulVecLin`. -/
theorem nonempty_aeval'_map_linearEquiv_fun (γ : GL n k₀) :
    Nonempty (AEval' (((γ.map (algebraMap k₀ k') : GL n k') :
        Matrix n n k').mulVecLin.restrictScalars k₀)
      ≃ₗ[k₀[X]] (Fin (Module.finrank k₀ k') → AEval' (γ : Matrix n n k₀).mulVecLin)) := by
  let b := Module.finBasis k₀ k'
  let d := Module.finrank k₀ k'
  let coordEquiv : (n → k') ≃ₗ[k₀] (Fin d → n → k₀) :=
    { toFun := fun v j i ↦ b.equivFun (v i) j, invFun := fun w i ↦ b.equivFun.symm fun j ↦ w j i,
      map_add' := fun _ _ ↦ by ext j i; simp, map_smul' := fun _ _ ↦ by ext j i; simp,
      left_inv := fun _ ↦ by ext i; simp,
      right_inv := fun w ↦ by
        ext j i; exact congrFun (b.equivFun.apply_symm_apply fun j ↦ w j i) j }
  let ψ := (AEval'.of (((γ.map (algebraMap k₀ k') : GL n k') :
      Matrix n n k').mulVecLin.restrictScalars k₀)).symm.trans
    (coordEquiv.trans (LinearEquiv.piCongrRight fun _ : Fin d ↦
      AEval'.of (γ : Matrix n n k₀).mulVecLin))
  have hX (w : n → k') : ψ ((Polynomial.X : k₀[X]) • AEval'.of _ w) =
      (Polynomial.X : k₀[X]) • ψ (AEval'.of _ w) := by
    ext j
    simpa [ψ, AEval'.X_smul_of] using congrArg (AEval'.of (γ : Matrix n n k₀).mulVecLin) <|
      funext fun i ↦ by
        simp only [coordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, ← Algebra.smul_def, map_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨{
    toFun := ψ
    invFun := ψ.symm
    map_add' := ψ.map_add
    left_inv := ψ.left_inv
    right_inv := ψ.right_inv
    map_smul' := fun p x ↦ ?_ }⟩
  obtain ⟨v, rfl⟩ := (AEval'.of _).surjective x
  simp only [RingHom.id_apply]
  induction p using Polynomial.induction_on' generalizing v with
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | monomial m c =>
    induction m generalizing v with
    | zero => ext j; simp [ψ, Polynomial.monomial_zero_left]
    | succ m ih =>
      have hstep : Polynomial.monomial (m + 1) c = Polynomial.monomial m c * Polynomial.X := by
        rw [mul_comm, Polynomial.X_mul_monomial]
      rw [hstep, mul_smul, mul_smul, AEval'.X_smul_of, ih, ← AEval'.X_smul_of, hX]

/-- Two elements of `GL_n(k₀)` that are conjugate in `GL_n(k')` for a finite field extension
`k₀ ⊆ k'` are already conjugate in `GL_n(k₀)`. -/
theorem isConj_of_map {γ₁ γ₂ : GL n k₀}
    (h : IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k'))) : IsConj γ₁ γ₂ := by
  classical
  obtain ⟨P, hP⟩ := isConj_iff.mp h
  let f₁ : Module.End k₀ (n → k₀) := (γ₁ : Matrix n n k₀).mulVecLin
  let f₂ : Module.End k₀ (n → k₀) := (γ₂ : Matrix n n k₀).mulVecLin
  have hPmul : (P : Matrix n n k') * (γ₁.map (algebraMap k₀ k') : Matrix n n k') =
      (γ₂.map (algebraMap k₀ k') : Matrix n n k') * (P : Matrix n n k') := by
    have h' := congrArg (fun u : GL n k' ↦ (u : Matrix n n k')) (eq_mul_inv_iff_mul_eq.mp hP.symm)
    simpa [mul_assoc] using h'.symm
  let eP : (n → k') ≃ₗ[k₀] (n → k') :=
    (LinearEquiv.ofLinearMap (P : Matrix n n k').mulVecLin
      ((P⁻¹ : GL n k') : Matrix n n k').mulVecLin
      (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.mulVecLin_one])).restrictScalars k₀
  obtain ⟨eG⟩ := AEval'.nonempty_linearEquiv_iff
    (f := ((γ₁.map (algebraMap k₀ k') : GL n k') : Matrix n n k').mulVecLin.restrictScalars k₀)
    (g := ((γ₂.map (algebraMap k₀ k') : GL n k') : Matrix n n k').mulVecLin.restrictScalars k₀)
    |>.mpr ⟨eP, fun v ↦ by
      simp only [eP, LinearEquiv.restrictScalars_apply, LinearEquiv.coe_ofLinearMap,
        LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPmul]⟩
  obtain ⟨e₁⟩ := nonempty_aeval'_map_linearEquiv_fun (k' := k') γ₁
  obtain ⟨e₂⟩ := nonempty_aeval'_map_linearEquiv_fun (k' := k') γ₂
  have : FiniteDimensional k₀ (AEval' f₁) := (AEval'.of f₁).finiteDimensional
  have : FiniteDimensional k₀ (AEval' f₂) := (AEval'.of f₂).finiteDimensional
  have : IsNoetherian k₀[X] (AEval' f₁) :=
    isNoetherian_of_tower k₀ (inferInstance : IsNoetherian k₀ (AEval' f₁))
  have : IsArtinian k₀[X] (AEval' f₁) :=
    isArtinian_of_tower k₀ (inferInstance : IsArtinian k₀ (AEval' f₁))
  have : IsArtinian k₀[X] (AEval' f₂) :=
    isArtinian_of_tower k₀ (inferInstance : IsArtinian k₀ (AEval' f₂))
  have : Nonempty (Fin (Module.finrank k₀ k')) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨e₀, he₀⟩ := AEval'.nonempty_linearEquiv_iff.mp
    (nonempty_linearEquiv_of_fun_linearEquiv (e₁.symm.trans (eG.trans e₂)))
  let Q : GL n k₀ :=
    ⟨LinearMap.toMatrix' e₀.toLinearMap, LinearMap.toMatrix' e₀.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩
  refine isConj_iff.mpr ⟨Q, Units.ext ?_⟩
  have hQmul : (Q : Matrix n n k₀) * (γ₁ : Matrix n n k₀) =
      (γ₂ : Matrix n n k₀) * (Q : Matrix n n k₀) :=
    Matrix.toLin'.injective <| LinearMap.ext fun v ↦ by
      simpa [Q, f₁, f₂, Matrix.toLin'_apply', Matrix.mulVecLin_mul] using he₀ v
  rw [Units.val_mul, Units.val_mul, hQmul, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

end ConjugacyDescent

/-! ### Shintani norm and norm classes -/

section NormClasses

variable {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [Fintype n] [DecidableEq n]

/-- The Shintani norm `Nm_σ(δ) = δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)` in `GL_n(k')`. -/
noncomputable def shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') : GL n k' :=
  MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ

/-- `(inl δ * inr σ) ^ m = inl (twistedNorm σ m δ) * inr (σ ^ m)` in `GalSemidirect k k' n`. -/
theorem inl_mul_inr_pow_eq_twistedNorm (σ : k' ≃ₐ[k] k') (m : ℕ) (δ : GL n k') :
    (inl δ * inr σ : GalSemidirect k k' n) ^ m =
      inl (MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom m δ) *
        inr (σ ^ m) := by
  induction m with
  | zero => simp [MonoidHom.twistedNorm_zero]
  | succ m ih =>
    rw [pow_succ', ih, pow_succ', MonoidHom.twistedNorm_succ]
    refine SemidirectProduct.ext ?_ (by simp [mul_assoc])
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inl, SemidirectProduct.right_inr,
      map_one, mul_one, one_mul, mul_assoc]
    congr 1

/-- Inside `GalSemidirect k k' n`, `(inl δ * inr σ) ^ orderOf σ = inl (shintaniNorm σ δ)`. -/
@[simp]
theorem inl_mul_inr_pow_orderOf_eq_shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    (inl δ * inr σ : GalSemidirect k k' n) ^ orderOf σ = inl (shintaniNorm σ δ) := by
  rw [inl_mul_inr_pow_eq_twistedNorm, pow_orderOf_eq_one, map_one, mul_one, shintaniNorm]

/-- The Shintani norm of a `σ`-twisted conjugate of `δ` is conjugate to `shintaniNorm σ δ` in
`GL_n(k')`. -/
theorem shintaniNorm_twisted_conj (σ : k' ≃ₐ[k] k') (g δ : GL n k') :
    shintaniNorm σ (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      g * shintaniNorm σ δ * g⁻¹ := by
  have hpow :
      (inl (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) * inr σ :
        GalSemidirect k k' n) ^ orderOf σ =
      inl g * (inl δ * inr σ : GalSemidirect k k' n) ^ orderOf σ * (inl g)⁻¹ := by
    rw [← conj_pow, ← TauCeti.inl_mul_inl_mul_inr_mul_inv]
  rw [inl_mul_inr_pow_orderOf_eq_shintaniNorm, inl_mul_inr_pow_orderOf_eq_shintaniNorm] at hpow
  exact SemidirectProduct.inl_injective (by simpa [map_mul, map_inv] using hpow)

variable [Finite k']

/-- **Existence of Shintani norm classes.** For `σ ∈ Gal(k'/k)` with fixed field `k₀`, the Shintani
norm `Nm_σ(δ)` of every `δ ∈ GL_n(k')` is conjugate in `GL_n(k')` to an element of `GL_n(k₀)`. -/
theorem exists_isConj_map_shintaniNorm (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (δ : GL n k') :
    ∃ γ : GL n k₀, IsConj (γ.map (algebraMap k₀ k')) (shintaniNorm σ δ) := by
  have hord : orderOf (MulAction.toPermHom (k' ≃ₐ[k] k') k' σ) = orderOf σ :=
    orderOf_injective _ (fun _ _ h ↦ AlgEquiv.ext fun x ↦ Equiv.congr_fun h x) σ
  obtain ⟨ρ, hρ, -⟩ := exists_isTwistedRoot_glMapMulAut (n := n) (L := k') σ hord
  obtain ⟨g, γ₀, hg⟩ := hρ.exists_inl_mul_mul_inv_eq (inl δ * inr σ) (by simp)
  let e := fixedSubgroupGlMapMulAutEquiv (n := n) (L := k') (G := k' ≃ₐ[k] k') (by simpa using hσ)
  let γ : GL n k₀ := e.symm γ₀
  have hγ : γ.map (algebraMap k₀ k') = (γ₀ : GL n k') := by
    rw [← coe_fixedSubgroupGlMapMulAutEquiv_apply (n := n) (L := k') (G := k' ≃ₐ[k] k')
      (by simpa using hσ) γ]
    exact congrArg Subtype.val (e.apply_symm_apply γ₀)
  refine ⟨γ, isConj_iff.mpr ⟨g, ?_⟩⟩
  have hpow := congrArg (· ^ orderOf σ) hg
  rw [conj_pow, hρ.inl_mul_inr_pow_orderOf, inl_mul_inr_pow_orderOf_eq_shintaniNorm, ← hγ] at hpow
  exact SemidirectProduct.inl_injective (by simpa [map_mul, map_inv] using hpow)

/-- The *Shintani lift* `Sh_σ(X)(δ) := X(γ_δ)` of `X ∈ HallAlgebra k₀` along `σ ∈ Gal(k'/k)` with
fixed field `k₀`, where `γ_δ ∈ GL_n(k₀)` is any element whose image in `GL_n(k')` is conjugate to
`Nm_σ(δ)`. -/
noncomputable def shintaniLift (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (δ : GL n k') : ℂ :=
  (X.toClassFunction n).val (exists_isConj_map_shintaniNorm σ hσ δ).choose

/-- `shintaniLift σ hσ X δ` evaluates `X` at any `γ ∈ GL_n(k₀)` whose image in `GL_n(k')` is
conjugate to `Nm_σ(δ)`. -/
theorem shintaniLift_eq_of_isConj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : IsConj (γ.map (algebraMap k₀ k')) (shintaniNorm σ δ)) :
    shintaniLift σ hσ X δ = (X.toClassFunction n).val γ := by
  have : Module.Finite k₀ k' := Module.Finite.of_finite
  have hchoose := (exists_isConj_map_shintaniNorm σ hσ δ).choose_spec
  exact ClassFunction.eq_of_isConj (X.toClassFunction n) (isConj_of_map (hchoose.trans hγ.symm))

/-- If `Nm_σ(δ)` is already the image of `γ ∈ GL_n(k₀)`, then `Sh_σ(X)(δ) = X(γ)`. -/
theorem shintaniLift_eq_of_eq (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) {δ : GL n k'} {γ : GL n k₀}
    (hγ : shintaniNorm σ δ = γ.map (algebraMap k₀ k')) :
    shintaniLift σ hσ X δ = (X.toClassFunction n).val γ :=
  shintaniLift_eq_of_isConj σ hσ X (hγ ▸ IsConj.refl _)

/-- The Shintani lift `Sh_σ(X)` is invariant under `σ`-twisted conjugation on `GL_n(k')`. -/
theorem shintaniLift_twisted_conj (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (X : HallAlgebra k₀) (g δ : GL n k') :
    shintaniLift σ hσ X (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      shintaniLift σ hσ X δ := by
  obtain ⟨γ, hγ⟩ := exists_isConj_map_shintaniNorm σ hσ δ
  rw [shintaniLift_eq_of_isConj σ hσ X hγ]
  exact shintaniLift_eq_of_isConj σ hσ X
    (by rw [shintaniNorm_twisted_conj]; exact hγ.trans (isConj_iff.mpr ⟨g, rfl⟩))

/-! ### Characterization of descent and non-uniqueness of lifts -/

/-- A function `Ψ` on `GalSemidirect k k' n` invariant under conjugation by `GL_n(k')` descends to
`X` over the coset of `σ` if and only if `Ψ (inl δ * inr σ) = Sh_σ(X)(δ)` for all `δ ∈ GL_n(k')`.
-/
theorem descendsOnCoset_iff_forall_shintaniLift (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    {Ψ : GalSemidirect k k' n → ℂ}
    (hΨ : ∀ (g : GL n k') (s : GalSemidirect k k' n), Ψ (inl g * s * (inl g)⁻¹) = Ψ s)
    {X : HallAlgebra k₀} :
    (∀ (s : GalSemidirect k k' n) (γ : GL n k₀),
      s.right = σ → s ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) →
      Ψ s = (X.toClassFunction n).val γ) ↔
      ∀ δ : GL n k', Ψ (inl δ * inr σ) = shintaniLift σ hσ X δ := by
  constructor
  · intro hdesc δ
    have hord : orderOf (MulAction.toPermHom (k' ≃ₐ[k] k') k' σ) = orderOf σ :=
      orderOf_injective _ (fun _ _ h ↦ AlgEquiv.ext fun x ↦ Equiv.congr_fun h x) σ
    obtain ⟨ρ, hρ, -⟩ := exists_isTwistedRoot_glMapMulAut (n := n) (L := k') σ hord
    obtain ⟨g, γ₀, hg⟩ := hρ.exists_inl_mul_mul_inv_eq (inl δ * inr σ) (by simp)
    let e := fixedSubgroupGlMapMulAutEquiv (n := n) (L := k') (G := k' ≃ₐ[k] k') (by simpa using hσ)
    let γ : GL n k₀ := e.symm γ₀
    have hγ : γ.map (algebraMap k₀ k') = (γ₀ : GL n k') := by
      rw [← coe_fixedSubgroupGlMapMulAutEquiv_apply (n := n) (L := k') (G := k' ≃ₐ[k] k')
        (by simpa using hσ) γ]
      exact congrArg Subtype.val (e.apply_symm_apply γ₀)
    have hpow : (inl (ρ γ₀) * inr σ : GalSemidirect k k' n) ^ orderOf σ =
        inl (γ.map (algebraMap k₀ k')) := by
      rw [hρ.inl_mul_inr_pow_orderOf, hγ]
    have hconj : IsConj (γ.map (algebraMap k₀ k')) (shintaniNorm σ δ) := by
      refine isConj_iff.mpr ⟨g, ?_⟩
      have h' := congrArg (· ^ orderOf σ) hg
      rw [conj_pow, hpow, inl_mul_inr_pow_orderOf_eq_shintaniNorm] at h'
      exact SemidirectProduct.inl_injective (by simpa [map_mul, map_inv] using h')
    rw [shintaniLift_eq_of_isConj σ hσ X hconj, ← hg, hΨ]
    exact hdesc _ γ (by simp) hpow
  · intro hval s γ hs hpow
    have hs_eq : s = inl s.left * inr σ := by
      rw [← hs]; exact (SemidirectProduct.inl_left_mul_inr_right s).symm
    rw [hs_eq] at hpow ⊢
    rw [inl_mul_inr_pow_orderOf_eq_shintaniNorm] at hpow
    rw [hval, shintaniLift_eq_of_eq σ hσ X (SemidirectProduct.inl_injective hpow)]

/-- A function `Ψ` on `GalSemidirect k k' n` invariant under conjugation by `GL_n(k')` satisfies
`DescendsTo Ψ X` if and only if `Ψ (inl δ * inr σ) = Sh_σ(X)(δ)` for every `σ` with fixed field
`k₀` and every `δ ∈ GL_n(k')`. -/
theorem descendsTo_iff_forall_shintaniLift {Ψ : GalSemidirect k k' n → ℂ}
    (hΨ : ∀ (g : GL n k') (s : GalSemidirect k k' n), Ψ (inl g * s * (inl g)⁻¹) = Ψ s)
    {X : HallAlgebra k₀} :
    DescendsTo Ψ X ↔
      ∀ (σ : k' ≃ₐ[k] k') (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
        (δ : GL n k'), Ψ (inl δ * inr σ) = shintaniLift σ hσ X δ := by
  rw [descendsTo_iff_forall]
  exact forall_congr' fun σ ↦ forall_congr' fun hσ ↦
    descendsOnCoset_iff_forall_shintaniLift σ hσ hΨ

/-- For a nontrivial extension of finite fields `k ⊊ k'`, the zero function on `k` lifts to
`|Gal(k'/k)| • constOne` on `k'`, witnessed by the character induced from the trivial character
of the normal subgroup `GL_m(k')`. -/
theorem LiftsTo.zero_card_aut_smul_constOne {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (hproper : ¬Function.Surjective (algebraMap k k')) :
    LiftsTo Z (0 : HallAlgebra k)
      ((Nat.card (k' ≃ₐ[k] k') : ℂ) • (HallAlgebra.constOne : HallAlgebra k')) := by
  classical
  rw [liftsTo_iff_forall]
  intro m
  let H : Subgroup (GalSemidirect k k' (Fin m)) :=
    (SemidirectProduct.inl (N := GL (Fin m) k') (G := k' ≃ₐ[k] k')
      (φ := glMapMulAut (Fin m) k' (k' ≃ₐ[k] k'))).range
  have : H.Normal := ⟨fun x ⟨a, ha⟩ g ↦ ⟨g.left * glMapMulAut (Fin m) k' (k' ≃ₐ[k] k') g.right a *
    g.left⁻¹, by subst ha; ext <;> simp [SemidirectProduct.mul_left, mul_assoc]⟩⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [hasCommonLift_iff]
  refine ⟨H.indClassFun (1 : H → ℂ),
    Subgroup.indClassFun_mem_span_character H one_mem_span_character, ?_, ?_⟩
  · rw [descendsTo_iff_forall]
    intro σ hσ s γ hs _
    have hσ1 : σ ≠ 1 := fun h1 ↦ hproper fun x ↦ hσ.ge (by simp [h1, Function.IsFixedPt])
    have hsH : s ∉ H := fun ⟨a, ha⟩ ↦
      hσ1 (by simpa [hs] using (congrArg SemidirectProduct.right ha).symm)
    simp [Subgroup.indClassFun_apply_of_notMem H (1 : H → ℂ) hsH]
  · rw [descendsTo_self_iff]
    funext g
    rw [Subgroup.indClassFun_apply]
    have hterm (t : GalSemidirect k k' (Fin m) ⧸ H) :
        (if ht : (Quotient.out t)⁻¹ * inl g * Quotient.out t ∈ H then
          (1 : H → ℂ) ⟨(Quotient.out t)⁻¹ * inl g * Quotient.out t, ht⟩ else 0) = 1 := by
      have ht : (Quotient.out t)⁻¹ * inl g * Quotient.out t ∈ H := by
        simpa [mul_assoc] using ‹H.Normal›.conj_mem' _ ⟨g, rfl⟩ (Quotient.out t)
      simp [ht]
    let := Fintype.ofFinite (GalSemidirect k k' (Fin m) ⧸ H)
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      toClassFunction_apply, HallAlgebra.smul_apply, HallAlgebra.constOne_apply]
    congr 1
    rw [← Nat.card_eq_fintype_card]
    have hker : SemidirectProduct.rightHom.ker = H := by
      ext s
      simp only [MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right, H, MonoidHom.mem_range]
      exact ⟨fun hs ↦ ⟨s.left, by ext <;> simp [hs]⟩, fun ⟨a, ha⟩ ↦ by simp [← ha]⟩
    exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ fun σ ↦ ⟨inr σ, by simp⟩)).toEquiv

/-- For a nontrivial extension of finite fields `k ⊊ k'`, the relation `LiftsTo Z A A'` does not
determine `A'` from `A`: it also implies `LiftsTo Z A (A' + |Gal(k'/k)| • constOne)`. -/
theorem LiftsTo.add_card_aut_smul_constOne {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (hproper : ¬Function.Surjective (algebraMap k k')) {A : HallAlgebra k} {A' : HallAlgebra k'}
    (h : LiftsTo Z A A') :
    LiftsTo Z A (A' + (Nat.card (k' ≃ₐ[k] k') : ℂ) • (HallAlgebra.constOne : HallAlgebra k')) := by
  simpa using h.add (LiftsTo.zero_card_aut_smul_constOne hproper)

end NormClasses

end TauCeti.HallAlgebra
