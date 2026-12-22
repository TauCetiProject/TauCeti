/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional

/-!
# Theta functionals of coordinatewise split spaces are products

Let `W` be Weil data for a CM type of a CM field `E`. Consider a family of hermitian spaces `S t`
with an adelic frame, one for every finite set `n` and every labelling `t : n → P` of its elements,
the coordinate with label `p` having sign `sgn p`, and rank-one spaces `S₁ p` for `p : P`. Suppose
that the rational vectors of `S t` split off one coordinate at a time: those of `S t` are the
rational vectors of `S₁ (t i)` and of the space `S t'` on the remaining coordinates.

Then a theta functional of `S t` agrees on the Heisenberg translates `ϱ(y) vac` of the vacuum with
a unit-modulus multiple of the product over the coordinates of theta functionals of the rank-one
spaces, by induction on the number of coordinates. Dividing by that scalar gives a theta functional
of `S t` whose values there are exactly the products.

The labels allow families that exist only for some sign vectors: the standard spaces have a single
label, of sign `1`, and the signed spaces have the two signs as labels.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_of_split`: a theta
  functional of `S t` is a unit-modulus multiple of the product on translates of the vacuum.
* `TauCeti.WeilData.exists_isThetaFunctional_apply_dataHeisenbergRep_dataVacuum_of_split`: there is
  a theta functional of `S t` equal to the product on translates of the vacuum.

## Provenance

The induction was first carried out for the standard spaces, adapted from
`New.Parameters.intVacuum_finVec_eq_prod` in
`grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel

universe u

/-- For a set `k` with one element and `i₀ : n`, the bijection `k ⊕ {j // j ≠ i₀} ≃ n` sending `k`
to `i₀`. -/
private theorem exists_equiv_sum_ne {k n : Type*} [Fintype k]
    (hk : Fintype.card k = 1) (i₀ : n) : ∃ e : k ⊕ {j : n // j ≠ i₀} ≃ n,
      (∀ a, e (Sum.inl a) = i₀) ∧ ∀ j, e (Sum.inr j) = j.val := by
  classical
  obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.1 hk
  let ek : k ≃ {j : n // j = i₀} :=
    { toFun := fun _ ↦ ⟨i₀, rfl⟩, invFun := fun _ ↦ a₀,
      left_inv := fun x ↦ (ha₀ x).symm, right_inv := fun x ↦ Subtype.ext x.property.symm }
  exact ⟨(ek.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· = i₀)),
    fun a ↦ by simp [ek], fun j ↦ by simp⟩

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {P : Type*} {sgn : P → ℤˣ}
  {S : ∀ {m : Type u} [Fintype m] [DecidableEq m] (t : m → P),
    FramedHermitianSpace E (fun i ↦ sgn (t i))}
  {k : Type*} [Fintype k] [DecidableEq k] {S₁ : ∀ p : P, FramedHermitianSpace E fun _ : k ↦ sgn p}

/-- **Theta functionals of coordinatewise split spaces are products up to a scalar**: if the
rational vectors of the spaces `S t` split off one coordinate at a time, every theta functional of
`S t` agrees on Heisenberg translates of the vacuum with a unit-modulus multiple of the
coordinatewise product of the rank-one theta functionals `θ₁ (t i)`. -/
theorem exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_of_split
    (hk : Fintype.card k = 1)
    (hS : ∀ {m m' : Type u} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {t : m → P}
      {t' : m' → P} {p : P} (e : k ⊕ m' ≃ m), t ∘ e = Sum.elim (fun _ ↦ p) t' →
      ∀ q : (k → E) × (m' → E),
        (S t).rationalVectors (((Equiv.sumArrowEquivProdArrow k m' E).symm.trans
          (Equiv.arrowCongr e (Equiv.refl E))) q) =
          adelicSplitEquiv E e ((S₁ p).rationalVectors q.1, (S t').rationalVectors q.2))
    {ν₁ : ∀ p, Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (S₁ p).rationalVectors.range)}
    [∀ p, IsProbabilityMeasure (ν₁ p)] [∀ p, (ν₁ p).IsAddRightInvariant]
    {θ₁ : ∀ p, W.spaceOfData (fun _ : k ↦ sgn p) →L[ℂ] ℂ}
    (hθ₁ : ∀ p, IsThetaFunctional (S₁ p).rationalVectors (ν₁ p) (θ₁ p))
    {n : Type u} [Fintype n] [DecidableEq n] {t : n → P}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ (S t).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (fun i ↦ sgn (t i)) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S t).rationalVectors ν θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
      θ (W.dataHeisenbergRep _ y (W.dataVacuum _)) =
        u * ∏ i : n, θ₁ (t i) (W.dataHeisenbergRep (fun _ : k ↦ sgn (t i))
          (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
  -- Induct on `Fintype.card n` by peeling off one coordinate `i₀` at each step.
  generalize hm : Fintype.card n = m
  induction m generalizing n with
  | zero =>
    -- Base case: `n` is empty, so `y = 0` and `‖θ vac‖ = 1`.
    have : IsEmpty n := Fintype.card_eq_zero_iff.1 hm
    have hnorm : ‖θ (W.dataVacuum _)‖ = 1 := by
      rw [dataVacuum_eq, hθ.norm_apply_vacuum]
    exact ⟨θ (W.dataVacuum _), hnorm, fun y ↦ by
      simp [Subsingleton.elim y 0, dataHeisenbergRep_eq]⟩
  | succ m ih =>
    -- Inductive step: split `n` as `k ⊕ {j // j ≠ i₀}` and factor `θ` over the splitting.
    have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
    let i₀ : n := Classical.arbitrary n
    let n' := {j : n // j ≠ i₀}
    have hcard' : Fintype.card n' = m := by
      simp only [n', ne_eq, Fintype.card_subtype_compl, hm, Fintype.card_unique, Nat.add_sub_cancel]
    obtain ⟨e, he_inl, he_inr⟩ := exists_equiv_sum_ne hk i₀
    let t' : n' → P := fun j ↦ t j.val
    have ht : t ∘ e = Sum.elim (fun _ : k ↦ t i₀) t' := by
      funext x
      cases x <;> simp [he_inl, he_inr, t']
    have hs : (fun i ↦ sgn (t i)) ∘ e =
        Sum.elim (fun _ : k ↦ sgn (t i₀)) fun j ↦ sgn (t' j) := by
      funext x
      cases x <;> simp [he_inl, he_inr, t']
    obtain ⟨ν', θ', _, _, hθ'⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (S t')
    obtain ⟨u₁, hu₁, hbox⟩ :=
      hθ.exists_norm_eq_one_apply_boxProd hs _ (hS e ht) (hθ₁ (t i₀)) hθ'
    obtain ⟨u₂, hu₂, hprod'⟩ := ih hθ' hcard'
    refine ⟨u₁ * u₂, by rw [norm_mul, hu₁, hu₂, one_mul], fun y ↦ ?_⟩
    have h1 : ((adelicSplitEquiv E e).symm y).1 = (fun _ ↦ y.1 i₀, fun _ ↦ y.2 i₀) := by
      rw [adelicSplitEquiv_symm_apply]
      ext <;> simp [he_inl]
    have h2 : ((adelicSplitEquiv E e).symm y).2 = (fun j ↦ y.1 j.val, fun j ↦ y.2 j.val) := by
      rw [adelicSplitEquiv_symm_apply]
      ext <;> simp [he_inr]
    rw [← W.boxProd_dataVacuum (hs := hs), W.dataHeisenbergRep_boxProd, hbox, h1, h2, hprod',
      Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    ring

/-- **Product theta functional on a coordinatewise split space**: if the rational vectors of the
spaces `S t` split off one coordinate at a time, there is a theta functional of `S t` whose values
on Heisenberg translates of the vacuum are the coordinatewise products of those of the rank-one
theta functionals `θ₁ (t i)`. -/
theorem exists_isThetaFunctional_apply_dataHeisenbergRep_dataVacuum_of_split
    (hk : Fintype.card k = 1)
    (hS : ∀ {m m' : Type u} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {t : m → P}
      {t' : m' → P} {p : P} (e : k ⊕ m' ≃ m), t ∘ e = Sum.elim (fun _ ↦ p) t' →
      ∀ q : (k → E) × (m' → E),
        (S t).rationalVectors (((Equiv.sumArrowEquivProdArrow k m' E).symm.trans
          (Equiv.arrowCongr e (Equiv.refl E))) q) =
          adelicSplitEquiv E e ((S₁ p).rationalVectors q.1, (S t').rationalVectors q.2))
    {ν₁ : ∀ p, Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (S₁ p).rationalVectors.range)}
    [∀ p, IsProbabilityMeasure (ν₁ p)] [∀ p, (ν₁ p).IsAddRightInvariant]
    {θ₁ : ∀ p, W.spaceOfData (fun _ : k ↦ sgn p) →L[ℂ] ℂ}
    (hθ₁ : ∀ p, IsThetaFunctional (S₁ p).rationalVectors (ν₁ p) (θ₁ p))
    {n : Type u} [Fintype n] [DecidableEq n] (t : n → P)
    (ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ (S t).rationalVectors.range))
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] :
    ∃ θ : W.spaceOfData (fun i ↦ sgn (t i)) →L[ℂ] ℂ,
      IsThetaFunctional (S t).rationalVectors ν θ ∧
      ∀ y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]),
        θ (W.dataHeisenbergRep _ y (W.dataVacuum _)) =
          ∏ i : n, θ₁ (t i) (W.dataHeisenbergRep (fun _ : k ↦ sgn (t i))
            (fun _ ↦ y.1 i, fun _ ↦ y.2 i) (W.dataVacuum _)) := by
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : W.spaceOfData (fun i ↦ sgn (t i)) →L[ℂ] ℂ,
      IsThetaFunctional (S t).rationalVectors ν θ₀ :=
    exists_isThetaFunctional (W.isSelfDualLattice_rationalVectors (S t))
  obtain ⟨u, hu, hprod⟩ :=
    W.exists_norm_eq_one_apply_dataHeisenbergRep_dataVacuum_of_split hk hS hθ₁ hθ₀
  have hu_ne : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨u⁻¹ • θ₀, hθ₀.smul (by rw [norm_inv, hu, inv_one]), fun y ↦ ?_⟩
  simp only [_root_.smul_apply, smul_eq_mul, hprod, inv_mul_cancel_left₀ hu_ne]

end TauCeti.WeilData
