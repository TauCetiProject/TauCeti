/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignType
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.AdjoinRoot
import TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.NumberTheory.NumberField.CMField.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.Roots
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.AdjoinRoot
import TauCeti.NumberTheory.NumberField.CMType.AdjoinRoot
import TauCeti.NumberTheory.NumberField.CMField.SignPrescription
import TauCeti.Data.SignType.Complex

/-!
# Changing the signs of an elliptic similitude by a finite adelic frame

Let `E` be a CM field with a CM type `Φ` and `P` a polynomial over `E`. Number the complex roots
of `P` under each embedding `Φ_w` of `Φ` (`Polynomial.rootEnumeration`). For signs `η w i` at the
numbered roots with product `1`, there is one polynomial `g` over `𝔸_f` such that for every matrix
`y` with characteristic polynomial `P`, the frame `U = g(y)` lies in `GL_n(𝔸_f)`, for all `ν`,
`ε`, `F` and `x` the pair `(y, x)` has type `(ε * η, ν, F)` exactly when `(y, U x)` has type
`(ε, ν, F)` (`Matrix.HasSignType`), and `U` commutes with every finite adelic matrix commuting with
the diagonal image of `y` (`Matrix.exists_hasSignType_mul_iff_hasSignType_mul_and_commute`).
Choosing `g` from `P` alone makes the frames of conjugate matrices compatible.

If no matrix with characteristic polynomial `P` is an elliptic similitude, `g = 1` suffices.
Otherwise `P` is irreducible and its complex roots satisfy `conj r * r = ν`, so the field
`L = E[X]/(P)` is CM (`NumberField.IsCMField.of_aeval_eq_zero_of_forall_star_mul_self_eq`), and `g`
is produced by class field theory in `L`.
The embeddings of `L` over `Φ_w` send `X` to the numbered roots, and they lie over distinct
infinite places of `L`; so the signs `η` are signs at infinite places of `L`, of product `1`. Sign
prescription in `L`
(`TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one`) gives
`a ∈ L^×` with these signs and a finite idele `z` of `L` with `a * z * conj z = 1`. A
polynomial `δ` over `E` represents `a`, a polynomial `c` over `E` represents `conj X`,
and, through the presentation of the finite adeles of `L` as `𝔸_f[X]/(P)`
(`AdjoinRoot.aeval_finiteAdele_eq_zero_iff`, `AdjoinRoot.aeval_finiteAdele_map_star_comp`), a
polynomial `g` over `𝔸_f` represents `z⁻¹`. These satisfy the hypotheses of the change of signs
`Matrix.hasSignType_mul_iff_hasSignType_mul` (`Polynomial.exists_sign_mul_eval_pos_and_dvd`).

## Main results

* `Polynomial.exists_sign_mul_eval_pos_and_dvd`: the polynomials `δ`, `c` and `g`.
* `Matrix.exists_hasSignType_mul_iff_hasSignType_mul_and_commute`: **change of signs**
  by a finite adelic frame `g(y)`, with `g` depending only on the characteristic polynomial,
  commuting with the full finite adelic centralizer of the diagonal image of `y`.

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

namespace Polynomial

variable {n : Type*} [Fintype n]
  {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **The polynomials of the change of signs.** Let `P` be an irreducible polynomial over the CM
field `E` of degree `#n` such that `E[X]/(P)` is CM, `Φ` a CM type and `η w i` signs at the
numbered complex roots of `P` under the embeddings `Φ_w`, of product `1`. Then there are
polynomials `δ` and `c` over `E` and `g` over the finite adeles `𝔸_f` of `E` such that
`η w i * δ^{Φ_w}(r_{w,i}) > 0` at the `i`-th root `r_{w,i}`, `X * c ≡ ν'` modulo `P` for every
`ν'` with `conj r * r = ν'` at all complex roots `r` of `P`, and `(conj g)(c) * g ≡ δ` modulo `P`
over `𝔸_f`. -/
theorem exists_sign_mul_eval_pos_and_dvd (P : E[X]) [Fact (Irreducible P)]
    [IsCMField (AdjoinRoot P)] (hdeg : P.natDegree = Fintype.card n) (Φ : TauCeti.CMType E)
    {η : InfinitePlace E → n → SignType} (hη : ∏ w, ∏ i, η w i = 1) :
    ∃ (δ c : E[X]) (g : 𝔸ᶠ[E][X]),
      (∀ w i, 0 < (η w i : ℂ) * (δ.map (Φ.embedding w)).eval
        ((P.map (Φ.embedding w)).rootEnumeration ℂ n i)) ∧
      (∀ ν' : ℚ, (∀ φ : E →+* ℂ, ∀ r ∈ (P.map φ).roots, star r * r = ν') →
        P ∣ X * c - C (ν' : E)) ∧
      P.map (algebraMap E 𝔸ᶠ[E]) ∣
        (g.map (starRingEnd 𝔸ᶠ[E])).comp (c.map (algebraMap E 𝔸ᶠ[E])) * g -
          δ.map (algebraMap E 𝔸ᶠ[E]) := by
  classical
  have hP : Irreducible P := Fact.out
  set r : InfinitePlace E → n → ℂ := fun w ↦ (P.map (Φ.embedding w)).rootEnumeration ℂ n
  have henum (w) : (P.map (Φ.embedding w)).IsRootEnumeration (r w) :=
    isRootEnumeration_rootEnumeration ((exists_isRootEnumeration_iff_splits (by
      simp only [Algebra.algebraMap_self, Polynomial.map_id,
        natDegree_map_eq_of_injective (Φ.embedding w).injective, hdeg])).2 (IsAlgClosed.splits _))
  have hr (w i) : P.eval₂ (Φ.embedding w) (r w i) = 0 := by
    simpa only [aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp] using
      (henum w).aeval_eq_zero i
  -- The embeddings `ψ w i` of `L = E[X]/(P)` over `Φ_w` sending `X` to the `i`-th root.
  let ψ (w : InfinitePlace E) (i : n) : AdjoinRoot P →+* ℂ := AdjoinRoot.lift _ _ (hr w i)
  -- They lie over distinct infinite places of `L`.
  have hinj : Function.Injective fun p : InfinitePlace E × n ↦ InfinitePlace.mk (ψ p.1 p.2) :=
    Φ.infinitePlace_mk_lift_injective hr fun w ↦
      ((henum w).injective_iff_separable (by
        rw [natDegree_map_eq_of_injective (Φ.embedding w).injective, hdeg])
        (Polynomial.map_ne_zero hP.ne_zero)).2 hP.separable.map
  obtain ⟨a, ha, z, hz⟩ :=
    TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one_of_injective
      (fun p : InfinitePlace E × n ↦ ψ p.1 p.2) hinj (η := fun p ↦ η p.1 p.2)
      (by rwa [← univ_product_univ, prod_product])
  obtain ⟨δ, hδ⟩ := AdjoinRoot.mk_surjective (a : AdjoinRoot P)
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_surjective (star (AdjoinRoot.root P))
  obtain ⟨g, hg⟩ := AdjoinRoot.aeval_finiteAdele_surjective (P := P) (↑z⁻¹ : 𝔸ᶠ[AdjoinRoot P])
  refine ⟨δ, c, g, fun w i ↦ ?_, fun ν' hν' ↦ ?_, ?_⟩
  · -- `δ^{Φ_w}(r_{w,i}) = ψ w i a`, which is real of sign `η w i`.
    have hval : (δ.map (Φ.embedding w)).eval (r w i) = ψ w i a := by
      rw [← hδ, AdjoinRoot.lift_mk, eval_map]
    obtain ⟨him, hsign⟩ := ha (w, i)
    rw [hval, ← hsign]
    exact Complex.sign_re_mul_pos him ((_root_.map_ne_zero (ψ w i)).2 a.ne_zero)
  · -- `X * conj X = ν'` in `L`, as one complex embedding sends `X` to a root of `P`.
    let φ : AdjoinRoot P →+* ℂ := Classical.choice inferInstance
    have hφ : star (φ (AdjoinRoot.root P)) * φ (AdjoinRoot.root P) = φ (ν' : AdjoinRoot P) := by
      rw [map_ratCast]
      exact hν' _ _ (AdjoinRoot.apply_root_mem_roots_map φ (Polynomial.map_ne_zero hP.ne_zero))
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, AdjoinRoot.mk_X, hc, AdjoinRoot.mk_C,
      map_ratCast, mul_comm, IsCMField.star_apply_mul_apply_eq_apply_iff.mp hφ, sub_self]
  · -- In the finite adeles of `L` the difference is `star z⁻¹ * z⁻¹ - a = 0`.
    rw [← AdjoinRoot.aeval_finiteAdele_eq_zero_iff, map_sub, map_mul,
      AdjoinRoot.aeval_finiteAdele_map_star_comp hc, AdjoinRoot.aeval_finiteAdele_map, hg, hδ,
      sub_eq_zero]
    rw [mul_assoc, ← Units.coe_star, ← Units.val_mul] at hz
    rw [Units.eq_inv_of_mul_eq_one_right hz, _root_.mul_inv_rev, Units.val_mul, Units.coe_star_inv]

end Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Change of signs by a finite adelic frame.** Let `P` be a polynomial over the CM field `E`
and `η w i` signs at the numbered complex roots of `P` under the embeddings `Φ_w` of a CM type
`Φ`, of product `1`. Then there is one polynomial `g` over `𝔸_f` such that for every matrix `y`
with characteristic polynomial `P`, `U = g(y)` lies in `GL_n(𝔸_f)`, for all `ν'`, `ε`, `F` and `x`
the pair `(y, x)` has type `(ε * η, ν', F)` if and only if `(y, U x)` has type `(ε, ν', F)`, and
`U` commutes with every finite adelic matrix commuting with the diagonal image of `y`.
If no matrix with characteristic polynomial `P` is an elliptic similitude, take `g = 1`. -/
theorem exists_hasSignType_mul_iff_hasSignType_mul_and_commute (P : E[X])
    (Φ : TauCeti.CMType E) {η : InfinitePlace E → n → SignType} (hη : ∏ w, ∏ i, η w i = 1) :
    ∃ g : 𝔸ᶠ[E][X], ∀ y : Matrix n n E, y.charpoly = P → ∃ U : GL n 𝔸ᶠ[E],
      (U : Matrix n n 𝔸ᶠ[E]) = aeval (y.map (algebraMap E 𝔸ᶠ[E])) g ∧
      (∀ (ν' : ℚ) (ε : InfinitePlace E → n → SignType) (F : Set (Matrix n n 𝔸ᶠ[E]))
        (x : GL n 𝔸ᶠ[E]), y.HasSignType x Φ (ε * η) ν' F ↔ y.HasSignType (U * x) Φ ε ν' F) ∧
      ∀ z : Matrix n n 𝔸ᶠ[E], Commute (y.map (algebraMap E 𝔸ᶠ[E])) z →
        Commute z (U : Matrix n n 𝔸ᶠ[E]) := by
  classical
  by_cases hP : Irreducible P ∧ P.natDegree = Fintype.card n ∧
    ∃ ν : ℚ, ∀ φ : E →+* ℂ, ∀ r ∈ (P.map φ).roots, star r * r = ν
  swap
  · -- No matrix with characteristic polynomial `P` has a sign type, so `U = 1` works.
    refine ⟨1, fun y hy ↦ ⟨1, by simp, fun ν' ε F x ↦ ?_, fun z _ ↦ Commute.one_right z⟩⟩
    have hno {x' : GL n 𝔸ᶠ[E]} {ε' : InfinitePlace E → n → SignType} :
        ¬y.HasSignType x' Φ ε' ν' F := fun hs ↦
      hP ⟨hy ▸ hs.irreducible_charpoly, hy ▸ charpoly_natDegree_eq_dim y, ν',
        hy ▸ hs.star_mul_self_of_mem_roots⟩
    exact iff_of_false hno hno
  obtain ⟨hirr, hdeg, ν, hν⟩ := hP
  have : Fact (Irreducible P) := ⟨hirr⟩
  have : IsCMField (AdjoinRoot P) :=
    NumberField.IsCMField.of_aeval_eq_zero_of_forall_star_mul_self_eq hirr.ne_zero
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      (by
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact top_unique fun x _ ↦ by
          induction x using AdjoinRoot.induction_on with | ih q => exact ⟨q, AdjoinRoot.aeval_eq q⟩)
      (a := (ν : E)) (by simpa only [map_ratCast] using hν)
  obtain ⟨δ, c, g, hδ, hc, hg⟩ := P.exists_sign_mul_eval_pos_and_dvd hdeg Φ hη
  refine ⟨g, fun y hy ↦ ?_⟩
  subst hy
  let w : InfinitePlace E := .mk (Classical.choice inferInstance)
  have hδu : IsUnit (aeval y δ) := isUnit_aeval_of_mul_eval_pos (IsAlgClosed.splits _) (hδ w)
  obtain ⟨U, hU⟩ := isUnit_aeval_map_of_dvd hδu hg
  refine ⟨U, hU, fun ν' ε F x ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hν' : ∀ φ : E →+* ℂ, ∀ r ∈ (y.charpoly.map φ).roots, star r * r = ν'
    · exact hasSignType_mul_iff_hasSignType_mul hδ (hc ν' hν') hg hU ε F x
    · -- Otherwise `y` is an elliptic similitude of no form with multiplier `ν'`.
      have hno {x' : GL n 𝔸ᶠ[E]} {ε' : InfinitePlace E → n → SignType} :
          ¬y.HasSignType x' Φ ε' ν' F := fun hs ↦ hν' hs.star_mul_self_of_mem_roots
      exact iff_of_false hno hno
  · rw [Commute, SemiconjBy, hU]
    exact (aeval_mul_eq_mul_aeval hz.eq g).symm

end Matrix
