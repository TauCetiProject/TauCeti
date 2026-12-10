/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Gonality.Basic
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
-- Proof-only: rational places in a finite extension, of `k(x)`, and their finiteness; places,
-- tensor products and transport of Riemann–Roch spaces in a constant field extension; Frobenius.
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Place
import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv

/-!
# The point-count bound by the gonality over a finite field

Let `F / k` be an algebraic function field over a finite field `k` with `q` elements. A curve with
a map of degree `d` to the projective line has at most `d (q + 1)` rational points: this file proves

`#{P : deg P = 1} ≤ [F : k(x)] · (q + 1)`

for every transcendental `x ∈ F`, and hence `#X(𝔽_q) ≤ gonality k F · (q + 1)`.

The rational function field `k(x)` has exactly `q + 1` rational places, one for each point of
`ℙ¹(k)` (`TauCeti.Place.encard_setOf_degree_eq_one_adjoin`). A rational place of `F` lies over a
rational place of `k(x)`, and each place of `k(x)` has at most `[F : k(x)]` places of `F` above it
(`TauCeti.Place.encard_setOf_degree_eq_one_le_finrank_mul`).

Neither bound needs exactness of the constant field. A point count is a lower bound for the
gonality: a curve over `𝔽_q` with more than `d (q + 1)` rational points has gonality greater
than `d`.

The bound also holds with the geometric gonality in place of the gonality over `k`: if `K` is an
algebraic closure of `k`, then `#X(𝔽_q) ≤ gonality K (F · K) · (q + 1)`, where
`gonality K (F · K) ≤ gonality k F`. This does not follow from the bound over `k`, since a map of
least degree to `ℙ¹` over `K` need not be defined over `k`.

Let `F' = F · k'` for an algebraic extension `k'` of `k`, and let `w ∈ F'` be transcendental over
`k'` and regular at the places of `F'` over the rational places of `F`. The Frobenius `q`-power
map of `k'` extends to an automorphism `τ` of `F'` fixing `F`, because `F'` is the tensor product
`F ⊗[k] k'`. A rational place `P` of `F` lies under exactly one place `P'` of `F'`, which is
rational over `k'` and fixed by `τ`; if `w` reduces to the constant `c` at `P'`, then `τ w`
reduces to `c ^ q`, so `τ w - w ^ q` vanishes at `P'`. This function is nonzero, as `τ w` and
`w ^ q` have pole divisors of degrees `[F' : k'(w)]` and `q [F' : k'(w)]`, so it has at most
`(q + 1) [F' : k'(w)]` zeros. No exactness hypothesis is needed: a rational place forces `k` to be
exact in `F`, and then `F'` is the tensor product. When `k'` is infinite, a function `z` of least
degree `gonality k' F'` is made regular at the finitely many places `P'` by replacing it with
`(z - a)⁻¹` for a constant `a ∈ k'` that it avoids at all of them.

## Main results

* `TauCeti.card_degree_eq_one_le`: `#X(𝔽_q) ≤ [F : k(x)] · (q + 1)`.
* `TauCeti.card_degree_eq_one_le_gonality`: `#X(𝔽_q) ≤ gonality k F · (q + 1)`.
* `TauCeti.card_degree_eq_one_le_of_constantCompositum_eq_top`: `#X(𝔽_q) ≤ [F' : k'(w)] · (q + 1)`
  for `w` in a constant field extension `F' = F · k'`, regular at the places over the rational
  places of `F`.
* `TauCeti.card_degree_eq_one_le_geometric_gonality`: `#X(𝔽_q) ≤ gonality k' F' · (q + 1)` for
  `F' = F · k'` and every infinite algebraic extension `k'` of `k`, such as an algebraic closure.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Corollary 1.2.3 and Corollary 3.1.12.
* B. Poonen, *Gonality of modular curves in characteristic `p`*, Math. Res. Lett. 14 (2007),
  Appendix A.
-/

public section

open scoped IntermediateField TensorProduct

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **A curve of degree `d` over the line has at most `d (q + 1)` rational points**: over a finite
field `k`, the rational places of an algebraic function field `F` number at most
`[F : k(x)] · (#k + 1)` for every transcendental `x ∈ F`. -/
theorem card_degree_eq_one_le [Finite k] (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) :
    Nat.card {P : Place k F // P.degree = 1} ≤ Module.finrank k⟮x⟯ F * (Nat.card k + 1) := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have h := Place.encard_setOf_degree_eq_one_le_finrank_mul (F' := F) k k⟮x⟯
  rw [Place.encard_setOf_degree_eq_one_adjoin hx, ENat.card_eq_coe_natCard k,
    ← (Place.finite_setOf_degree_eq hF 1).cast_ncard_eq] at h
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq]
  exact_mod_cast h

/-- **The point-count bound by the gonality**: over a finite field `k`, an algebraic function
field has at most `gonality k F · (#k + 1)` rational places. -/
theorem card_degree_eq_one_le_gonality [Finite k] (hF : IsFunctionField k F) :
    Nat.card {P : Place k F // P.degree = 1} ≤ gonality k F * (Nat.card k + 1) := by
  obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
  exact hrank ▸ card_degree_eq_one_le hF hx

section ConstantExtension

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- An automorphism `τ` of the compositum that fixes `F` and maps the constants onto themselves
fixes every place lying over a rational place of `F`: it preserves the valuation there. -/
private theorem valuation_apply_eq_of_integers_comap_eq
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) {σ : k' ≃+* k'} {τ : F' ≃+* F'}
    (hτ : ∀ c, τ (algebraMap k' F' c) = algebraMap k' F' (σ c))
    (hτF : ∀ a : F, τ (algebraMap F F' a) = algebraMap F F' a)
    {P : Place k F} (hP : P.degree = 1) {Q : Place k' F'}
    (hQ : Q.integers.comap (algebraMap F F') = P.integers) (x : F') :
    Q.valuation (τ x) = Q.valuation x := by
  have hQ' : ((Place.equivOfRingEquiv σ τ hτ).symm Q).integers.comap (algebraMap F F') =
      P.integers := by
    rw [← hQ]
    ext a
    simp only [ValuationSubring.mem_comap, Place.mem_integers_iff,
      Place.valuation_equivOfRingEquiv_symm, hτF]
  rw [← Place.valuation_equivOfRingEquiv_symm σ τ hτ,
    Place.eq_of_degree_eq_one_of_integers_comap_eq H h hP hQ' hQ]

omit [Algebra k k'] [IsScalarTower k k' F'] in
/-- At a rational place `Q` of `F'` fixed by `τ`, where `τ` raises the constants to the power
`q = #k`, the function `τ w - w ^ q` vanishes for every `w` regular at `Q`: modulo `Q`, the
function `w` is a constant `c`, and both terms reduce to `c ^ q`. -/
private theorem valuation_apply_sub_pow_lt_one [Fintype k] {Q : Place k' F'} (hQ : Q.degree = 1)
    {τ : F' ≃+* F'} (hτQ : ∀ x, Q.valuation (τ x) = Q.valuation x)
    (hτ : ∀ c, τ (algebraMap k' F' c) = algebraMap k' F' c ^ Fintype.card k) {w : F'}
    (hw : Q.valuation w ≤ 1) : Q.valuation (τ w - w ^ Fintype.card k) < 1 := by
  obtain ⟨c, hc⟩ := Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQ w
    (Q.mem_integers_iff.mpr hw)
  -- `x ↦ x ^ q` is additive on `F'`, which has characteristic dividing `q`.
  have hfrob : (w - algebraMap k' F' c) ^ Fintype.card k =
      w ^ Fintype.card k - algebraMap k' F' c ^ Fintype.card k :=
    map_sub (FiniteField.frobeniusAlgHom k F') w (algebraMap k' F' c)
  have hsplit : τ w - w ^ Fintype.card k =
      τ (w - algebraMap k' F' c) - (w - algebraMap k' F' c) ^ Fintype.card k := by
    rw [hfrob, map_sub, hτ]
    ring
  rw [hsplit]
  refine Valuation.map_sub_lt _ (by rwa [hτQ]) ?_
  rw [map_pow]
  exact pow_lt_one' hc Fintype.card_ne_zero

/-- A semilinear automorphism `τ` of a function field does not send a transcendental `w` to a
power `w ^ q` with `q ≥ 2`: the pole divisor of `τ w` has degree `[F' : k'(w)]`, while that of
`w ^ q` has degree `q · [F' : k'(w)]`. -/
private theorem apply_ne_pow (hF' : IsFunctionField k' F') {σ : k' ≃+* k'} {τ : F' ≃+* F'}
    (hτ : ∀ c, τ (algebraMap k' F' c) = algebraMap k' F' (σ c)) {w : F'}
    (hw : Transcendental k' w) {q : ℕ} (hq : 2 ≤ q) : τ w ≠ w ^ q := by
  intro heq
  let u := Units.mk0 w hw.ne_zero
  have hmem : w ^ q ∈ riemannRochSpace
      (Finsupp.domCongr (Place.equivOfRingEquiv σ τ hτ) (Divisor.poles hF' u)) :=
    heq ▸ (mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff σ τ hτ _ w).mpr
      (mem_riemannRochSpace_poles hF' u)
  have hle := Divisor.finrank_adjoin_le_degree_of_mem_riemannRochSpace hF'
    (by simpa only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain] using
      Finsupp.mapDomain_nonneg (Divisor.poles_nonneg hF' u)) hmem
  have hwq : Transcendental k' ((u ^ q : F'ˣ) : F') := by
    simpa [u] using hw.pow (n := q) (by omega)
  have hpow := Divisor.degree_poles hF' (u ^ q) hwq
  rw [Divisor.degree_domCongr_equivOfRingEquiv, Divisor.degree_poles hF' u hw] at hle
  rw [Divisor.poles_pow, map_nsmul, Divisor.degree_poles hF' u hw] at hpow
  have : FiniteDimensional k'⟮w⟯ F' := hF'.finiteDimensional_adjoin hw
  have hpos : 0 < Module.finrank k'⟮w⟯ F' := Module.finrank_pos
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, u, nsmul_eq_mul] at hpow hle
  have hqle : q * Module.finrank k'⟮w⟯ F' ≤ Module.finrank k'⟮w⟯ F' := by
    exact_mod_cast hpow.trans_le hle
  nlinarith

/-- For a semilinear automorphism `τ` and a transcendental `w`, the poles of `τ w - w ^ q` are
bounded by those of `τ w` and of `w ^ q`, so its degree over `k'` is at most
`(q + 1) [F' : k'(w)]`. -/
private theorem finrank_adjoin_apply_sub_pow_le (hF' : IsFunctionField k' F') {σ : k' ≃+* k'}
    {τ : F' ≃+* F'} (hτ : ∀ c, τ (algebraMap k' F' c) = algebraMap k' F' (σ c)) {w : F'}
    (hw : Transcendental k' w) (q : ℕ) :
    (Module.finrank k'⟮τ w - w ^ q⟯ F' : ℤ) ≤ Module.finrank k'⟮w⟯ F' * (q + 1) := by
  obtain ⟨u, rfl⟩ : ∃ u : F'ˣ, (u : F') = w := ⟨Units.mk0 w hw.ne_zero, rfl⟩
  have hD := Divisor.poles_nonneg hF' u
  have hDτ : 0 ≤ Finsupp.domCongr (Place.equivOfRingEquiv σ τ hτ) (Divisor.poles hF' u) := by
    simpa only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain] using
      Finsupp.mapDomain_nonneg hD
  have hqD : 0 ≤ (q : ℤ) • Divisor.poles hF' u := zsmul_nonneg hD (by positivity)
  have hmem : τ u - (u : F') ^ q ∈ riemannRochSpace
      (Finsupp.domCongr (Place.equivOfRingEquiv σ τ hτ) (Divisor.poles hF' u) +
        (q : ℤ) • Divisor.poles hF' u) :=
    sub_mem (riemannRochSpace_mono (le_add_of_nonneg_right hqD)
        ((mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff σ τ hτ _ u).mpr
          (mem_riemannRochSpace_poles hF' u)))
      (riemannRochSpace_mono (le_add_of_nonneg_left hDτ)
        (pow_mem_riemannRochSpace_zsmul_poles hF' u q))
  refine (Divisor.finrank_adjoin_le_degree_of_mem_riemannRochSpace hF' (add_nonneg hDτ hqD)
    hmem).trans_eq ?_
  simp only [map_add, map_zsmul, Divisor.degree_domCongr_equivOfRingEquiv,
    Divisor.degree_poles hF' u hw, smul_eq_mul]
  ring

/-- **The point-count bound by a function regular at the rational points.** Let `F / k` be a
function field over a finite field `k`, and `F' = F · k'` the compositum with an algebraic
extension `k'` of the constants. If `w ∈ F'` is transcendental over `k'` and regular at every
place of `F'` lying over a rational place of `F`, then the rational places of `F` number at most
`[F' : k'(w)] · (#k + 1)`. -/
theorem card_degree_eq_one_le_of_constantCompositum_eq_top [Finite k] [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) (h : constantCompositum F k' F' = ⊤) {w : F'}
    (hw : Transcendental k' w)
    (hreg : ∀ (P : Place k F) (Q : Place k' F'), P.degree = 1 →
      Q.integers.comap (algebraMap F F') = P.integers → Q.valuation w ≤ 1) :
    Nat.card {P : Place k F // P.degree = 1} ≤
      Module.finrank k'⟮w⟯ F' * (Nat.card k + 1) := by
  classical
  rcases isEmpty_or_nonempty {P : Place k F // P.degree = 1} with hS | ⟨⟨P₀⟩⟩
  · simp
  -- A rational place forces `k` to be exact in `F`.
  have hex := P₀.val.isIntegrallyClosedIn_of_degree_eq_one P₀.property
  let _ : Fintype k := Fintype.ofFinite k
  have hF' := IsFunctionField.of_constantCompositum_eq_top hF h
  have : IsDomain (F ⊗[k] k') := isDomain_tensorProduct_of_isIntegrallyClosedIn hex k'
  have H := productMap_injective_iff_linearDisjoint.mp
    (productMap_bijective_of_constantCompositum_eq_top (k := k) h).injective
  -- The Frobenius automorphism `τ` of `F' / F`, raising the constants to the power `q = #k`.
  let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic k k').toRingEquiv
  obtain ⟨τ, hτF, hτ⟩ := exists_ringEquiv_of_constantCompositum_eq_top h h
    (FiniteField.frobeniusAlgEquivOfAlgebraic k k')
  have hτσ : ∀ c, τ (algebraMap k' F' c) = algebraMap k' F' (σ c) := hτ
  have hτq : ∀ c, τ (algebraMap k' F' c) = algebraMap k' F' c ^ Fintype.card k := fun c ↦ by
    rw [hτ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, map_pow]
  -- Each rational place `P` of `F` lies under a place `ℓ P` of `F'`, and `ℓ` is injective.
  have : Finite {P : Place k F // P.degree = 1} := (Place.finite_setOf_degree_eq hF 1).to_subtype
  let _ : Fintype {P : Place k F // P.degree = 1} := Fintype.ofFinite _
  choose ℓ hℓ using fun P : {P : Place k F // P.degree = 1} ↦
    Place.exists_integers_comap_eq hF H h P.val
  have hinj : Function.Injective ℓ := fun P₁ P₂ h₁₂ ↦
    Subtype.ext (Place.integers_injective ((hℓ P₁).symm.trans (h₁₂ ▸ hℓ P₂)))
  -- The function `y = τ w - w ^ q` is nonzero and vanishes at every place `ℓ P`.
  have hy0 : τ w - w ^ Fintype.card k ≠ 0 :=
    sub_ne_zero.mpr (apply_ne_pow hF' hτσ hw Fintype.one_lt_card)
  have hzero : ∀ P, 0 < (ℓ P).ord (τ w - w ^ Fintype.card k) := fun P ↦ by
    have hlt := valuation_apply_sub_pow_lt_one
      (Place.degree_eq_one_of_degree_eq_one_of_integers_comap_eq H h P.property (hℓ P))
      (valuation_apply_eq_of_integers_comap_eq H h hτσ hτF P.property (hℓ P)) hτq
      (hreg P (ℓ P) P.property (hℓ P))
    rwa [(ℓ P).valuation_eq_exp_neg_ord hy0, WithZero.exp_lt_one_iff, neg_lt_zero] at hlt
  -- Count the zeros of `y`.
  have hyt : Transcendental k' (τ w - w ^ Fintype.card k) := fun halg ↦
    (hzero P₀).ne' ((ℓ P₀).ord_eq_zero_of_isAlgebraic halg)
  have : FiniteDimensional k'⟮τ w - w ^ Fintype.card k⟯ F' := hF'.finiteDimensional_adjoin hyt
  have hcard := Place.card_le_finrank_of_forall_ord_pos (S := Finset.univ.image ℓ)
    fun Q hQ ↦ by
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hQ
      exact hzero P
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hcard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle := finrank_adjoin_apply_sub_pow_le hF' hτσ hw (Fintype.card k)
  exact_mod_cast (Nat.cast_le.mpr hcard).trans hle

/-- **The point-count bound by the geometric gonality.** Over a finite field `k`, an algebraic
function field has at most `gonality k' F' · (#k + 1)` rational places,
where `F' = F · k'` for an infinite algebraic extension `k'` of `k`. For `k'` an algebraic closure
of `k` this is the bound by the geometric gonality, which can be sharper than
`TauCeti.card_degree_eq_one_le_gonality`, since `gonality k' F' ≤ gonality k F`. -/
theorem card_degree_eq_one_le_geometric_gonality [Finite k] [Infinite k']
    [Algebra.IsAlgebraic k k'] (hF : IsFunctionField k F) (h : constantCompositum F k' F' = ⊤) :
    Nat.card {P : Place k F // P.degree = 1} ≤ gonality k' F' * (Nat.card k + 1) := by
  have hF' := IsFunctionField.of_constantCompositum_eq_top hF h
  obtain ⟨z, hz, hrank⟩ := exists_finrank_adjoin_eq_gonality hF'
  -- The constants `a` such that `z - a` vanishes at a place over a rational place of `F` are
  -- finitely many: each such place admits at most one.
  have hbad : {a : k' | ∃ P : Place k F, P.degree = 1 ∧ ∃ Q : Place k' F',
      Q.integers.comap (algebraMap F F') = P.integers ∧
        Q.valuation (z - algebraMap k' F' a) < 1}.Finite := by
    refine ((Place.finite_setOf_degree_eq hF 1).biUnion (t := fun P ↦ {a : k' | ∃ Q : Place k' F',
      Q.integers.comap (algebraMap F F') = P.integers ∧
        Q.valuation (z - algebraMap k' F' a) < 1}) fun P hP ↦ ?_).subset
      fun a ⟨P, hP, ha⟩ ↦ Set.mem_biUnion hP ha
    refine Set.Subsingleton.finite fun a ⟨Q₁, hQ₁, ha⟩ b ⟨Q₂, hQ₂, hb⟩ ↦ by_contra fun hab ↦ ?_
    have : IsDomain (F ⊗[k] k') :=
      isDomain_tensorProduct_of_isIntegrallyClosedIn (P.isIntegrallyClosedIn_of_degree_eq_one hP) k'
    have H := productMap_injective_iff_linearDisjoint.mp
      (productMap_bijective_of_constantCompositum_eq_top (k := k) h).injective
    rw [Place.eq_of_degree_eq_one_of_integers_comap_eq H h hP hQ₁ hQ₂] at ha
    have hsub := Valuation.map_sub_lt _ hb ha
    rw [sub_sub_sub_cancel_left, ← map_sub,
      Q₂.isTrivialOn.eq_one _ (sub_ne_zero.mpr hab)] at hsub
    exact hsub.false
  obtain ⟨a, ha⟩ := hbad.infinite_compl.nonempty
  have hw : Transcendental k' (z - algebraMap k' F' a)⁻¹ := fun halg ↦ hz <| by
    simpa using (halg.inv).add (isAlgebraic_algebraMap a)
  have hrank' : Module.finrank k'⟮(z - algebraMap k' F' a)⁻¹⟯ F' = gonality k' F' := by
    rw [IntermediateField.adjoin_simple_inv, sub_eq_add_neg, ← map_neg,
      IntermediateField.adjoin_simple_add_algebraMap, hrank]
  refine hrank' ▸ card_degree_eq_one_le_of_constantCompositum_eq_top hF h hw
    fun P Q hP hQ ↦ ?_
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ (not_lt.mp fun hlt ↦ ha ⟨P, hP, Q, hQ, hlt⟩)

end ConstantExtension

end TauCeti
