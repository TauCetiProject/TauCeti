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
import TauCeti.NumberTheory.NumberField.CMType.AdjoinRoot
import TauCeti.NumberTheory.NumberField.CMField.SignPrescription

/-!
# Changing the signs of an elliptic similitude by a finite adelic frame

Let `E` be a CM field with a CM type `Φ`, and let `y` be any matrix with characteristic
polynomial `P`. Number
the complex roots of `P` under each embedding `Φ_w` of `Φ` (`Polynomial.rootEnumeration`). For
signs `η w i` at the numbered roots with product `1`, there is a frame `U ∈ GL_n(𝔸_f)` such that
for all `ν`, `ε`, `F` and `x`, the pair `(y, x)` has type `(ε * η, ν, F)` exactly when `(y, U x)`
has type `(ε, ν, F)` (`Matrix.HasSignType`), and `U` commutes with every finite adelic matrix
commuting with the diagonal image of `y`
(`Matrix.exists_hasSignType_mul_iff_hasSignType_mul_and_commute`).

If `y` has no elliptic-similitude witness, the identity frame suffices. Otherwise the frame
is `U = g(y)` for a polynomial `g` over `𝔸_f` produced by class field theory in the CM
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
`Matrix.hasSignType_mul_iff_hasSignType_mul` (`Polynomial.exists_sign_mul_eval_pos_and_dvd`).

## Main results

* `Polynomial.exists_sign_mul_eval_pos_and_dvd`: the polynomials `δ`, `c` and `g`.
* `Matrix.exists_hasSignType_mul_iff_hasSignType_mul_and_commute`: **change of signs**
  by a finite adelic frame commuting with the full finite adelic centralizer of the diagonal
  image of `y`.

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
  {E : Type*} [Field E] [NumberField E] [IsCMField E] {P : E[X]} {ν : ℚ}

private theorem sign_mul_pos {x : ℂ} (him : x.im = 0) (hx : x ≠ 0) :
    0 < (SignType.sign x.re : ℂ) * x := by
  have hre : x.re ≠ 0 := fun h0 ↦ hx (Complex.ext h0 him)
  have hcast : (SignType.sign x.re : ℂ) = ((SignType.sign x.re : ℝ) : ℂ) := by
    cases SignType.sign x.re <;> simp
  have hxreal : x = (x.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm him
  calc
    0 < (((SignType.sign x.re : ℝ) * x.re : ℝ) : ℂ) :=
      Complex.zero_lt_real.2 (by rw [sign_mul_self]; exact abs_pos.2 hre)
    _ = (SignType.sign x.re : ℂ) * x := by
      rw [Complex.ofReal_mul, ← hcast]
      exact congrArg (fun t : ℂ ↦ (SignType.sign x.re : ℂ) * t) hxreal.symm

/-- **The polynomials of the change of signs.** Let `P` be an irreducible polynomial over the CM
field `E` of degree `#n`, whose complex roots have rational squared norm `ν`, `Φ` a CM type
and `η w i` signs at the numbered complex roots of
`P` under the embeddings `Φ_w`, of product `1`. Then there
are polynomials `δ` and `c` over `E` and `g` over the finite adeles `𝔸_f` of `E` such that
`η w i * δ^{Φ_w}(r_{w,i}) > 0` at the `i`-th root `r_{w,i}`, `X * c ≡ ν'` modulo `P` for every
`ν'` with `conj r * r = ν'` at all complex roots `r` of `P`, and `(conj g)(c) * g ≡ δ` modulo `P`
over `𝔸_f`. -/
theorem exists_sign_mul_eval_pos_and_dvd (hP : Irreducible P)
    (hdeg : P.natDegree = Fintype.card n)
    (hν : ∀ φ : E →+* ℂ, ∀ r ∈ (P.map φ).roots, star r * r = ν)
    (Φ : TauCeti.CMType E) {η : InfinitePlace E → n → SignType} (hη : ∏ w, ∏ i, η w i = 1) :
    ∃ (δ c : E[X]) (g : 𝔸ᶠ[E][X]),
      (∀ w i, 0 < (η w i : ℂ) * (δ.map (Φ.embedding w)).eval
        ((P.map (Φ.embedding w)).rootEnumeration ℂ n i)) ∧
      (∀ ν' : ℚ, (∀ φ : E →+* ℂ, ∀ r ∈ (P.map φ).roots, star r * r = ν') →
        P ∣ X * c - C (ν' : E)) ∧
      P.map (algebraMap E 𝔸ᶠ[E]) ∣
        (g.map (starRingEnd 𝔸ᶠ[E])).comp (c.map (algebraMap E 𝔸ᶠ[E])) * g -
          δ.map (algebraMap E 𝔸ᶠ[E]) := by
  classical
  have : Fact (Irreducible P) := ⟨hP⟩
  have : IsCMField (AdjoinRoot P) := AdjoinRoot.isCMField hν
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
  have hinj : Function.Injective fun p : InfinitePlace E × n ↦
      InfinitePlace.mk (ψ p.1 p.2) :=
    Φ.infinitePlace_mk_lift_injective hr fun w ↦
      ((henum w).injective_iff_separable (by
        rw [natDegree_map_eq_of_injective (Φ.embedding w).injective, hdeg])
        (Polynomial.map_ne_zero hP.ne_zero)).2
        (hP.separable.map)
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
    exact sign_mul_pos him ((_root_.map_ne_zero (ψ w i)).2 a.ne_zero)
  · -- `X * conj X = ν'` in `L`.
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, AdjoinRoot.mk_X, hc, AdjoinRoot.mk_C,
      map_ratCast, mul_comm, AdjoinRoot.star_root_mul_root hν', sub_self]
  · -- In the finite adeles of `L` the difference is `star z⁻¹ * z⁻¹ - a = 0`.
    rw [← AdjoinRoot.aeval_finiteAdele_eq_zero_iff, map_sub, map_mul,
      AdjoinRoot.aeval_finiteAdele_map_star_comp hc, AdjoinRoot.aeval_finiteAdele_map, hg, hδ,
      sub_eq_zero]
    have ha_inv : algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] a =
        star (↑z⁻¹ : 𝔸ᶠ[AdjoinRoot P]) * (↑z⁻¹ : 𝔸ᶠ[AdjoinRoot P]) := by
      rw [mul_assoc, ← Units.coe_star, ← Units.val_mul] at hz
      rw [Units.eq_inv_of_mul_eq_one_right hz, _root_.mul_inv_rev,
        Units.val_mul, Units.coe_star_inv]
    exact ha_inv.symm

end Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {E : Type*} [Field E] [NumberField E] [IsCMField E] (y : Matrix n n E)

/-- **Change of signs by a finite adelic frame.** Let `y` be any matrix over the CM
field `E` and `η w i` signs at the numbered complex roots of its characteristic polynomial under
the embeddings `Φ_w` of a CM type `Φ`, of product `1`. Then there is `U ∈ GL_n(𝔸_f)` such that
for all `ν'`, `ε`, `F` and `x`, the pair `(y, x)` has type `(ε * η, ν', F)` if and only if
`(y, U x)` has type `(ε, ν', F)`, and `U` commutes with every finite adelic matrix
commuting with the diagonal image of `y`.
If `y` has no elliptic-similitude witness, take `U = 1`. -/
theorem exists_hasSignType_mul_iff_hasSignType_mul_and_commute
    (Φ : TauCeti.CMType E) {η : InfinitePlace E → n → SignType} (hη : ∏ w, ∏ i, η w i = 1) :
    ∃ U : GL n 𝔸ᶠ[E],
      (∀ (ν' : ℚ) (ε : InfinitePlace E → n → SignType) (F : Set (Matrix n n 𝔸ᶠ[E]))
        (x : GL n 𝔸ᶠ[E]), y.HasSignType x Φ (ε * η) ν' F ↔ y.HasSignType (U * x) Φ ε ν' F) ∧
      ∀ z : Matrix n n 𝔸ᶠ[E], Commute (y.map (algebraMap E 𝔸ᶠ[E])) z →
        Commute z (U : Matrix n n 𝔸ᶠ[E]) := by
  classical
  by_cases hex : ∃ (β : Matrix n n E) (ν : ℚ), y.IsEllipticSimilitude β ν
  swap
  · refine ⟨1, fun ν' ε F x ↦ ?_, fun z _ ↦ Commute.one_right z⟩
    have hno {x' : GL n 𝔸ᶠ[E]} {ε' : InfinitePlace E → n → SignType} :
        ¬y.HasSignType x' Φ ε' ν' F := fun hs ↦ by
      obtain ⟨β, hβ, -⟩ := hasSignType_iff.1 hs
      exact hex ⟨β, ν', hβ⟩
    exact iff_of_false hno hno
  obtain ⟨β, ν, h⟩ := hex
  obtain ⟨δ, c, g, hδ, hc, hg⟩ := Polynomial.exists_sign_mul_eval_pos_and_dvd
    h.irreducible_charpoly (charpoly_natDegree_eq_dim y) h.star_mul_self_of_mem_roots Φ hη
  let w : InfinitePlace E := .mk (Classical.choice inferInstance)
  have hδu : IsUnit (aeval y δ) := isUnit_aeval_of_sign_mul_eval_pos (hδ w)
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
  · rw [Commute, SemiconjBy, hU]
    exact (aeval_mul_eq_mul_aeval hz.eq g).symm

end Matrix
