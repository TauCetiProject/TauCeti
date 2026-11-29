/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignType
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar
import TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.NumberTheory.NumberField.CMField.AdjoinRoot
import TauCeti.NumberTheory.NumberField.CMField.SignPrescription

/-!
# Changing the signs of an elliptic similitude by a finite adelic frame

Let `E` be a CM field with a CM type `Φ`, and let `y` be an elliptic similitude of a form `β`
with multiplier `ν` (`Matrix.IsEllipticSimilitude`), with characteristic polynomial `P`. Number
the complex roots of `P` under each embedding `Φ_w` of `Φ` (`Polynomial.rootEnumeration`). For
signs `η w i` at the numbered roots with product `1`, there is a frame `U ∈ GL_n(𝔸_f)` such that
for all `ν`, `ε`, `F` and `x`, the pair `(y, x)` has type `(ε * η, ν, F)` exactly when `(y, U x)`
has type `(ε, ν, F)` (`Matrix.HasSignType`), and `U` commutes with every matrix commuting with `y`
(`Matrix.IsEllipticSimilitude.exists_hasSignType_mul_iff`).

The frame is `U = g(y)` for a polynomial `g` over `𝔸_f` produced by class field theory in the CM
field `L = E[X]/(P)` (`AdjoinRoot.isCMField`), in which the root `X` satisfies `conj X * X = ν`. The
embeddings of `L` over `Φ_w` send `X` to the numbered roots, and they lie over distinct infinite
places of `L`; so the signs `η` are signs at infinite places of `L`, of product `1`. Sign
prescription in `L`
(`TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one`) gives
`a ∈ L^×` with these signs and a finite idele `z` of `L` with `a * z * conj z = 1`. A
polynomial `δ` over `E` represents `a`, a polynomial `c` over `E` represents `conj X = ν / X`,
and, through the presentation of the finite adeles of `L` as `𝔸_f[X]/(P)`
(`AdjoinRoot.aeval_finiteAdele_eq_zero_iff`, `AdjoinRoot.aeval_finiteAdele_map_star_comp`), a
polynomial `g` over `𝔸_f` represents `z⁻¹`. These satisfy the hypotheses of the change of signs
`Matrix.hasSignType_mul_iff_hasSignType_mul` (`Matrix.IsEllipticSimilitude.exists_sign_dvd`).

## Main results

* `Matrix.IsEllipticSimilitude.exists_sign_dvd`: the polynomials `δ`, `c` and `g`.
* `Matrix.IsEllipticSimilitude.exists_hasSignType_mul_iff`: **change of signs** by a finite adelic
  frame commuting with the centraliser of `y`.

## Provenance

The statements follow the shorter formal proof of the ShortGRH family, grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/Adelic/TraceFormula/ChangingSigns.lean` (`New.Variety.exists_coprime_sign_dvd_norm_sub`,
`New.Variety.exists_aeval_hasSignType_mul_iff`), from which the indexing of the signs of `L` by the
numbered roots is taken.
-/

public section

open Polynomial NumberField NumberField.InfinitePlace Finset
open scoped NumberField.AdeleRing ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {E : Type*} [Field E] [NumberField E] [IsCMField E] {y β : Matrix n n E} {ν : ℚ}

/-- **The polynomials of the change of signs.** Let `y` be an elliptic similitude over the CM
field `E` with multiplier `ν`, `Φ` a CM type and `η w i` signs at the numbered complex roots of
the characteristic polynomial `P` of `y` under the embeddings `Φ_w`, of product `1`. Then there
are polynomials `δ` and `c` over `E` and `g` over the finite adeles `𝔸_f` of `E` such that
`η w i * δ^{Φ_w}(r_{w,i}) > 0` at the `i`-th root `r_{w,i}`, `X * c ≡ ν'` modulo `P` for every
`ν'` with `conj r * r = ν'` at all complex roots `r` of `P`, and `(conj g)(c) * g ≡ δ` modulo `P`
over `𝔸_f`. -/
theorem IsEllipticSimilitude.exists_sign_dvd (h : y.IsEllipticSimilitude β ν)
    (Φ : TauCeti.CMType E) {η : InfinitePlace E → n → SignType} (hη : ∏ w, ∏ i, η w i = 1) :
    ∃ (δ c : E[X]) (g : 𝔸ᶠ[E][X]),
      (∀ w i, 0 < (η w i : ℂ) * (δ.map (Φ.embedding w)).eval
        ((y.charpoly.map (Φ.embedding w)).rootEnumeration ℂ n i)) ∧
      (∀ ν' : ℚ, (∀ φ : E →+* ℂ, ∀ r ∈ (y.charpoly.map φ).roots, star r * r = ν') →
        y.charpoly ∣ X * c - C (ν' : E)) ∧
      y.charpoly.map (algebraMap E 𝔸ᶠ[E]) ∣
        (g.map (starRingEnd 𝔸ᶠ[E])).comp (c.map (algebraMap E 𝔸ᶠ[E])) * g -
          δ.map (algebraMap E 𝔸ᶠ[E]) := by
  classical
  set P := y.charpoly
  have : Fact (Irreducible P) := ⟨h.irreducible_charpoly⟩
  have : IsCMField (AdjoinRoot P) := AdjoinRoot.isCMField h.star_mul_self_of_mem_roots
  set r : InfinitePlace E → n → ℂ := fun w ↦ (P.map (Φ.embedding w)).rootEnumeration ℂ n
  have hr (w : InfinitePlace E) (i : n) : P.eval₂ (Φ.embedding w) (r w i) = 0 :=
    eval₂_charpoly_rootEnumeration_charpoly_map (IsAlgClosed.splits _) i
  -- The embeddings `ψ w i` of `L = E[X]/(P)` over `Φ_w` sending `X` to the `i`-th root.
  let ψ (w : InfinitePlace E) (i : n) : AdjoinRoot P →+* ℂ := AdjoinRoot.lift _ _ (hr w i)
  -- They lie over distinct infinite places of `L`.
  have hinj (p q : InfinitePlace E × n)
      (hpq : InfinitePlace.mk (ψ p.1 p.2) = InfinitePlace.mk (ψ q.1 q.2)) : p = q :=
    AdjoinRoot.mk_lift_embedding_injective Φ hr (fun w ↦ injective_rootEnumeration_charpoly_map
      (IsAlgClosed.splits _) h.separable_charpoly.map) hpq
  -- The signs at the infinite places of `L`, with product `1`.
  let s (v : InfinitePlace (AdjoinRoot P)) : SignType :=
    ∏ p ∈ univ.filter (fun p : InfinitePlace E × n ↦ InfinitePlace.mk (ψ p.1 p.2) = v),
      η p.1 p.2
  have hs : ∏ v, s v = 1 := by
    rw [prod_fiberwise univ (fun p : InfinitePlace E × n ↦ InfinitePlace.mk (ψ p.1 p.2))
      (fun p ↦ η p.1 p.2), ← univ_product_univ, prod_product, hη]
  have hs_eq (w : InfinitePlace E) (i : n) : s (InfinitePlace.mk (ψ w i)) = η w i :=
    prod_eq_single_of_mem (w, i) (by simp) fun p hp hne ↦
      absurd (hinj p (w, i) (mem_filter.mp hp).2) hne
  obtain ⟨a, ha, z, hz⟩ :=
    TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one s hs
  obtain ⟨δ, hδ⟩ := AdjoinRoot.mk_surjective (a : AdjoinRoot P)
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_surjective (star (AdjoinRoot.root P))
  obtain ⟨g, hg⟩ := AdjoinRoot.aeval_finiteAdele_surjective (P := P)
    ((z⁻¹ : (𝔸ᶠ[AdjoinRoot P])ˣ) : 𝔸ᶠ[AdjoinRoot P])
  refine ⟨δ, c, g, fun w i ↦ ?_, fun ν' hν' ↦ ?_, ?_⟩
  · -- `δ^{Φ_w}(r_{w,i}) = ψ w i a`, which is real of sign `η w i`.
    have hval : (δ.map (Φ.embedding w)).eval (r w i) = ψ w i a := by
      rw [← hδ, AdjoinRoot.lift_mk, eval_map]
    obtain ⟨him, hsign⟩ := ha (ψ w i)
    rw [hs_eq] at hsign
    set x := ψ w i a
    have hx : x = (x.re : ℂ) := Complex.ext rfl (by simp [him])
    have hx0 : x ≠ 0 := (_root_.map_ne_zero (ψ w i)).2 a.ne_zero
    have hre : x.re ≠ 0 := fun h0 ↦ hx0 (by rw [hx, h0, Complex.ofReal_zero])
    have hcast : ((SignType.sign x.re : SignType) : ℂ) = ((SignType.sign x.re : ℝ) : ℂ) := by
      cases SignType.sign x.re <;> simp
    rw [hval, hx, ← hsign, hcast, ← Complex.ofReal_mul, sign_mul_self, Complex.zero_lt_real]
    exact abs_pos.2 hre
  · -- `X * conj X = ν'` in `L`.
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, AdjoinRoot.mk_X, hc, AdjoinRoot.mk_C,
      map_ratCast, mul_comm, AdjoinRoot.star_root_mul_root hν', sub_self]
  · -- In the finite adeles of `L` the difference is `star z⁻¹ * z⁻¹ - a = 0`.
    rw [← AdjoinRoot.aeval_finiteAdele_eq_zero_iff, map_sub, map_mul,
      AdjoinRoot.aeval_finiteAdele_map_star_comp hc, AdjoinRoot.aeval_finiteAdele_map, hg, hδ,
      sub_eq_zero]
    rw [mul_assoc, ← Units.coe_star, ← Units.val_mul] at hz
    rw [Units.eq_inv_of_mul_eq_one_right hz, _root_.mul_inv_rev, Units.val_mul, Units.coe_star_inv]

/-- **Change of signs by a finite adelic frame.** Let `y` be an elliptic similitude over the CM
field `E` and `η w i` signs at the numbered complex roots of its characteristic polynomial under
the embeddings `Φ_w` of a CM type `Φ`, of product `1`. Then there is `U ∈ GL_n(𝔸_f)` such that
for all `ν'`, `ε`, `F` and `x`, the pair `(y, x)` has type `(ε * η, ν', F)` if and only if
`(y, U x)` has type `(ε, ν', F)`, and `U` commutes with every matrix over `E` that commutes with
`y`. -/
theorem IsEllipticSimilitude.exists_hasSignType_mul_iff (h : y.IsEllipticSimilitude β ν)
    (Φ : TauCeti.CMType E) {η : InfinitePlace E → n → SignType} (hη : ∏ w, ∏ i, η w i = 1) :
    ∃ U : GL n 𝔸ᶠ[E],
      (∀ (ν' : ℚ) (ε : InfinitePlace E → n → SignType) (F : Set (Matrix n n 𝔸ᶠ[E]))
        (x : GL n 𝔸ᶠ[E]), y.HasSignType x Φ (ε * η) ν' F ↔ y.HasSignType (U * x) Φ ε ν' F) ∧
      ∀ z : Matrix n n E, Commute y z →
        Commute (z.map (algebraMap E 𝔸ᶠ[E])) (U : Matrix n n 𝔸ᶠ[E]) := by
  obtain ⟨δ, c, g, hδ, hc, hg⟩ := h.exists_sign_dvd Φ hη
  -- `δ(y)` is invertible, as `δ` vanishes at no root.
  have hδu : IsUnit (aeval y δ) := by
    let w : InfinitePlace E := .mk (Classical.choice inferInstance)
    refine (isUnit_aeval_iff_forall_eval_rootEnumeration_ne_zero (φ := Φ.embedding w)
      (IsAlgClosed.splits _) δ).2 fun i h0 ↦ lt_irrefl (0 : ℂ) ?_
    simpa only [h0, mul_zero] using hδ w i
  obtain ⟨U, hU⟩ := isUnit_aeval_map_of_dvd hδu hg
  refine ⟨U, fun ν' ε F x ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hν' : ∀ φ : E →+* ℂ, ∀ r ∈ (y.charpoly.map φ).roots, star r * r = ν'
    · exact hasSignType_mul_iff_hasSignType_mul hδ (hc ν' hν') hg hU ε F x
    · -- Otherwise `y` is an elliptic similitude of no form with multiplier `ν'`.
      have hno {x' : GL n 𝔸ᶠ[E]} {ε' : InfinitePlace E → n → SignType} :
          ¬y.HasSignType x' Φ ε' ν' F := fun hs ↦ by
        obtain ⟨_, h', -⟩ := hasSignType_iff.1 hs
        exact hν' h'.star_mul_self_of_mem_roots
      exact iff_of_false hno hno
  · have hzy : y.map (algebraMap E 𝔸ᶠ[E]) * z.map (algebraMap E 𝔸ᶠ[E]) =
        z.map (algebraMap E 𝔸ᶠ[E]) * y.map (algebraMap E 𝔸ᶠ[E]) := by
      rw [← Matrix.map_mul, hz.eq, Matrix.map_mul]
    rw [Commute, SemiconjBy, hU]
    exact (aeval_mul_eq_mul_aeval hzy g).symm

end Matrix
