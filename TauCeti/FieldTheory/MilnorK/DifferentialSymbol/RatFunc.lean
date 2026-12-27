/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
public import TauCeti.RingTheory.MilnorK.RatFunc
import TauCeti.FieldTheory.MilnorK.DifferentialSymbol.Bijective
import TauCeti.FieldTheory.MilnorK.DifferentialSymbol.Residue
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.MilnorK.BassTate
import TauCeti.RingTheory.Smooth.Field

/-!
# The differential symbol modulo `p` of a rational function field

Let `k` be a field of characteristic `p`. The theorem of Bloch, Kato and Gabber says that the
differential symbol `K_nᴹ(k)/p → ν(n)`, `{u₁, …, uₙ} ↦ u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ`
(`TauCeti.MilnorK.dlogModP`), is an isomorphism onto the logarithmic `n`-forms. This file proves
the step of its injectivity from `k` to the rational function field `k(t)`: if the differential
symbol modulo `p` is injective for `k` in degree `n + 1` and for the finite extensions of `k` in
degree `n`, then it is injective for `k(t)` in degree `n + 1`.

The proof uses the Bass–Tate sequence `0 → K_{n+1}ᴹ(k) → K_{n+1}ᴹ(k(t)) → ⨁_π K_nᴹ(k[t]/(π)) → 0`.
Let `x ∈ K_{n+1}ᴹ(k(t))` have `dlog x = 0`. Since `dlog` is compatible with residues
(`Valuation.map_eq_dlog_milnorResidue`), every residue has `dlog (∂_π x) = 0`, so it is divisible by
`p` in the Milnor K-theory of the finite extension `k[t]/(π)` of `k`. Hence `x = p y + c` with `c`
the image of a class of `k`. The residue at `t` of `c {t}` shows that `dlog c = 0` already over `k`,
so that `c` is divisible by `p` as well.

In degree one the differential symbol modulo `p` is injective for every field, so in degree two the
condition on finite extensions always holds. Adjoining the variables one at a time, injectivity in
degree two passes from `k` to `k(t₁, …, t_m)`. If `[k : k ^ p] ≤ p`, for instance if `k` is perfect
or a one-variable function field over a perfect field, then `[L : L ^ p] = [k : k ^ p] ≤ p` for
every finite extension `L` of `k`, so the differential symbol modulo `p` is injective for `k` and
for all such `L` in every degree, and hence for `k(t)`.

## Main results

* `TauCeti.MilnorK.dlog_ratFuncResidue_eq_zero`: if `dlog x = 0` over `k(t)`, then
  `dlog (∂_π x) = 0` over `k[t]/(π)` for every irreducible polynomial `π`.
* `TauCeti.MilnorK.injective_dlogModP_ratFunc`: injectivity of `K_{n+1}ᴹ(k(t))/p → ν(n + 1)` from
  injectivity for `k` in degree `n + 1` and for the finite extensions of `k` in degree `n`.
* `TauCeti.MilnorK.injective_dlogModP_two_ratFunc_iff`: in degree two, injectivity for `k(t)` is
  equivalent to injectivity for `k`.
* `TauCeti.MilnorK.injective_dlogModP_two_of_isFractionRing_mvPolynomial`: injectivity in degree two
  passes from `k` to `k(t₁, …, t_m)`.
* `TauCeti.MilnorK.injective_dlogModP_ratFunc_of_rank_le`: injectivity for `k(t)` in every degree
  when `[k : k ^ p] ≤ p`.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2, for the
  theorem.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Section III.7, Theorem 7.4 for the Bass–Tate sequence and Theorem 7.7.2
  for the theorem of Bloch, Kato and Gabber.
-/

public section

open KaehlerDifferential Polynomial TauCeti.Place

universe u

namespace TauCeti.MilnorK

variable {p : ℕ} [Fact p.Prime] {A : Type*} {k : Type u} [CommRing A] [Field k] [CharP k p]
  [Algebra A k]

/-- An element of `k` which is a `p`-th power is a `p`-th power in every `k`-algebra. -/
private theorem algebraMap_mem_fieldRange_frobenius
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange) (L : Type*) [Field L] [CharP L p]
    [Algebra k L] [Algebra A L] [IsScalarTower A k L] (r : A) :
    algebraMap A L r ∈ (frobenius L p).fieldRange := by
  obtain ⟨y, hy⟩ := hA r
  exact ⟨algebraMap k L y, by
    rw [IsScalarTower.algebraMap_apply A k L, ← hy, RingHom.map_frobenius]⟩

/-- The case of `TauCeti.MilnorK.dlog_ratFuncResidue_eq_zero` where `A` is a perfect field. -/
private theorem dlog_perfectField_ratFuncResidue_eq_zero {K : Type*} [Field K] [PerfectField K]
    [Algebra K k] {π : k[X]} (hi : Irreducible π) {x : MilnorK (RatFunc k)} (hx : dlog K x = 0) :
    dlog K (ratFuncResidue k hi x) = 0 := by
  let v := (adicOfIrreducible hi).valuation
  let _ : Algebra k[X] v.valuationSubring :=
    ((algebraMap k[X] (RatFunc k)).codRestrict v.valuationSubring fun a ↦ by
      simp only [Valuation.mem_valuationSubring_iff, v, valuation_adicOfIrreducible]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a).toAlgebra
  have : IsScalarTower k[X] v.valuationSubring (RatFunc k) := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K v.valuationSubring :=
    ((algebraMap k[X] v.valuationSubring).comp (algebraMap K k[X])).toAlgebra
  have : IsScalarTower K k[X] v.valuationSubring := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K v.valuationSubring (RatFunc k) :=
    .of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply K k[X] (RatFunc k) r
  -- The valuation ring is a localization of `k[t]`, so it is formally smooth over `K`.
  have := IsDedekindDomain.HeightOneSpectrum.isLocalization_of_eq_valuationSubring (K := RatFunc k)
    (.ofIrreducible hi) (O := v.valuationSubring) (by simp only [v, valuation_adicOfIrreducible])
  have := Algebra.FormallySmooth.of_isLocalization (Rₘ := v.valuationSubring)
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hi).asIdeal.primeCompl
  have := Algebra.FormallySmooth.comp K k k[X]
  have := Algebra.FormallySmooth.comp K k[X] v.valuationSubring
  have ht : v.ord (RatFunc.polyUnit π hi.ne_zero : RatFunc k) = 1 := by
    rw [Place.ord_valuation, RatFunc.coe_polyUnit,
      ord_adicOfIrreducible_algebraMap_irreducible hi hi]
    simp
  rw [ratFuncResidue_eq_map_milnorResidue hi ht]
  let e : IsLocalRing.ResidueField v.valuationSubring →ₐ[K] k[X] ⧸ Ideal.span {π} :=
    { ((adicOfIrreducible hi).residueFieldEquivValuationSubring.symm.trans
        (adicOfIrreducibleResidueFieldEquiv hi).symm.toRingEquiv).toRingHom with
      commutes' r := by
        have h : algebraMap K (IsLocalRing.ResidueField v.valuationSubring) r =
            (adicOfIrreducible hi).residueFieldEquivValuationSubring
              (algebraMap k (adicOfIrreducible hi).ResidueField (algebraMap K k r)) := by
          rw [algebraMap_residueField, residueFieldEquivValuationSubring_residue]
          refine congrArg (IsLocalRing.residue _) (Subtype.ext ?_)
          exact (IsScalarTower.algebraMap_apply K v.valuationSubring (RatFunc k) r).symm.trans
            (IsScalarTower.algebraMap_apply K k (RatFunc k) r)
        simp [h, ← IsScalarTower.algebraMap_apply] }
  exact (map_dlog e _).symm.trans (by rw [v.dlog_milnorResidue_eq_zero _ ht hx, map_zero])

/-- The case of `TauCeti.MilnorK.dlog_ratFuncResidue_eq_zero` where `k` contains a perfect
field `K`. -/
private theorem dlog_ratFuncResidue_eq_zero_of_perfectField (K : Type*) [Field K] [PerfectField K]
    [Algebra K k] (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
    {π : k[X]} (hi : Irreducible π) {x : MilnorK (RatFunc k)} (hx : dlog A x = 0) :
    dlog A (ratFuncResidue k hi x) = 0 := by
  have : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hi
  let _ : Field (k[X] ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  have : CharP (k[X] ⧸ Ideal.span {π}) p := charP_of_injective_algebraMap' k p
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap' k p
  have : CharP K p := (algebraMap K k).charP (algebraMap K k).injective p
  have hK := algebraMap_mem_fieldRange_frobenius_of_perfectRing p (R := K) (k := k)
  rw [dlog_eq_zero_iff_dlog_eq_zero (p := p) (B := K)
    (algebraMap_mem_fieldRange_frobenius hA _) (algebraMap_mem_fieldRange_frobenius hK _)] at hx ⊢
  exact dlog_perfectField_ratFuncResidue_eq_zero hi hx

/-- **The differential symbol and the residues of `k(t)`**: if the differential symbol of a class
`x` of `K_*ᴹ(k(t))` vanishes, so does that of its residue `∂_π x ∈ K_*ᴹ(k[t]/(π))` at every
irreducible polynomial `π`. The base ring `A` may be any ring whose image lies in `k ^ p`. -/
theorem dlog_ratFuncResidue_eq_zero (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
    {π : k[X]} (hi : Irreducible π) {x : MilnorK (RatFunc k)} (hx : dlog A x = 0) :
    dlog A (ratFuncResidue k hi x) = 0 :=
  let _ := ZMod.algebra k p
  dlog_ratFuncResidue_eq_zero_of_perfectField (ZMod p) hA hi hx

/-- A class of `K_*ᴹ(k)` whose differential symbol vanishes over `k(t)` has vanishing differential
symbol: take the residue at `t` of its product with `{t}`. -/
private theorem dlog_eq_zero_of_dlog_map_C_eq_zero
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange) {c : MilnorK k}
    (h : dlog A (map (RatFunc.C : k →+* RatFunc k) c) = 0) : dlog A c = 0 := by
  have hX := dlog_ratFuncResidue_eq_zero hA (irreducible_X (R := k))
    (x := map RatFunc.C c * ofUnit (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) (by simp [h])
  rw [ratFuncResidue_map_C_mul, ratFuncResidue_ofUnit, Units.val_mk0, ← RatFunc.algebraMap_X,
    ord_adicOfIrreducible_algebraMap_irreducible irreducible_X irreducible_X,
    ite_eq_left (.refl _), Int.cast_one, mul_one] at hX
  let e : k[X] ⧸ Ideal.span {(X : k[X])} →ₐ[k] k :=
    Ideal.Quotient.liftₐ _ (aeval (0 : k)) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp
  have hc : map (e.restrictScalars A : k[X] ⧸ Ideal.span {(X : k[X])} →+* k)
      (map (algebraMap k _) c) = c := by
    rw [map_map]
    exact (congrArg (map · c) e.comp_algebraMap).trans (RingHom.congr_fun map_id c)
  rw [← hc, ← map_dlog (e.restrictScalars A), hX, map_zero]

/-- **Injectivity of the differential symbol modulo `p` for `k(t)`**: if `K_{n+1}ᴹ(k)/p → ν(n + 1)`
is injective, and `K_nᴹ(L)/p → ν(n)` is injective for every finite extension `L` of `k`, then
`K_{n+1}ᴹ(k(t))/p → ν(n + 1)` is injective. -/
theorem injective_dlogModP_ratFunc [CharP (RatFunc k) p]
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange) {n : ℕ}
    (hk : Function.Injective (dlogModP p A (R := k) (n + 1)))
    (hL : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L] [CharP L p],
      Function.Injective (dlogModP p ℤ (R := L) n)) :
    Function.Injective (dlogModP p A (R := RatFunc k) (n + 1)) := by
  refine (injective_dlogModP_iff p A).2 fun x hx h ↦ ?_
  -- The residues of `x` are divisible by `p`, so `x - p y` is a class of `k` for some `y`.
  have hres (π : {π : k[X] // π.Monic ∧ Irreducible π}) :
      ∃ z : degree (k[X] ⧸ Ideal.span {(π : k[X])}) n, p • (z : MilnorK _) =
        ratFuncResidue k π.property.2 x := by
    have : (Ideal.span {(π : k[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible π.property.2
    let _ : Field (k[X] ⧸ Ideal.span {(π : k[X])}) := Ideal.Quotient.field _
    have : CharP (k[X] ⧸ Ideal.span {(π : k[X])}) p := charP_of_injective_algebraMap' k p
    have : FiniteDimensional k (k[X] ⧸ Ideal.span {(π : k[X])}) := π.property.1.finite_quotient
    obtain ⟨z, hz, h⟩ := (injective_dlogModP_iff p A).1
      ((injective_dlogModP_iff_injective_dlogModP p
        (algebraMap_mem_fieldRange_frobenius hA _) (by simp)).2 (hL _)) _
      (ratFuncResidue_mem_degree π.property.2 hx) (dlog_ratFuncResidue_eq_zero hA π.property.2 h)
    exact ⟨⟨z, hz⟩, h⟩
  choose z hz using hres
  classical
  obtain ⟨y, hy⟩ := ratFuncTotalResidue_surjective n
    (∑ π ∈ (ratFuncTotalResidue k n ⟨x, hx⟩).support, DirectSum.of _ π (z π))
  have hy' : ratFuncTotalResidue k n (⟨x, hx⟩ - p • y) = 0 := by
    rw [map_sub, map_nsmul, hy, Finset.smul_sum, sub_eq_zero]
    conv_lhs => rw [← DirectSum.sum_support_of (ratFuncTotalResidue k n ⟨x, hx⟩)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← map_nsmul]
    exact congrArg _ (Subtype.ext (by simp [hz]))
  obtain ⟨c, hc⟩ := (exact_degreeMap_ratFunc_C_ratFuncTotalResidue n _).1 hy'
  have hc' : map RatFunc.C (c : MilnorK k) = x - p • (y : MilnorK (RatFunc k)) := by
    simpa using congrArg Subtype.val hc
  obtain ⟨d, hd, hcd⟩ := (injective_dlogModP_iff p A).1 hk c c.property
    (dlog_eq_zero_of_dlog_map_C_eq_zero hA (by
      rw [hc', map_sub, h, dlog_nsmul_eq_zero (CharP.cast_eq_zero _ p), sub_zero]))
  refine ⟨y + map RatFunc.C d, add_mem y.property (map_mem_degree _ hd), ?_⟩
  rw [smul_add, ← map_nsmul, hcd, hc', add_sub_cancel]

/-- If `K_nᴹ(k(t))/p → ν(n)` is injective, so is `K_nᴹ(k)/p → ν(n)`, since the specialization `λ`
retracts `K_nᴹ(k) → K_nᴹ(k(t))`. -/
theorem injective_dlogModP_of_injective_dlogModP_ratFunc [CharP (RatFunc k) p] {n : ℕ}
    (h : Function.Injective (dlogModP p A (R := RatFunc k) n)) :
    Function.Injective (dlogModP p A (R := k) n) := by
  refine (injective_dlogModP_iff p A).2 fun x hx h0 ↦ ?_
  obtain ⟨y, hy, hxy⟩ := (injective_dlogModP_iff p A).1 h (map RatFunc.C x) (map_mem_degree _ hx)
    ((map_dlog (IsScalarTower.toAlgHom A k (RatFunc k)) x).symm.trans (by rw [h0, map_zero]))
  exact ⟨_, leadingCoeffSpecialization_mem_degree hy, by
    rw [← map_nsmul, hxy, leadingCoeffSpecialization_map_C]⟩

/-- **Degree two**: `K_2ᴹ(k(t))/p → ν(2)` is injective exactly when `K_2ᴹ(k)/p → ν(2)` is. -/
theorem injective_dlogModP_two_ratFunc_iff [CharP (RatFunc k) p]
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange) :
    Function.Injective (dlogModP p A (R := RatFunc k) 2) ↔
      Function.Injective (dlogModP p A (R := k) 2) :=
  ⟨injective_dlogModP_of_injective_dlogModP_ratFunc, fun hk ↦
    injective_dlogModP_ratFunc hA hk fun _ _ _ _ _ ↦ (bijective_dlogModP_one p (by simp)).1⟩

/-- **Injectivity over `k(t)` in every degree when `[k : k ^ p] ≤ p`**: for such a field `k`, for
instance a perfect field, `K_nᴹ(k(t))/p → ν(n)` is injective for every `n`. Note that
`[k(t) : k(t) ^ p] = p [k : k ^ p]` may be `p ^ 2`. -/
theorem injective_dlogModP_ratFunc_of_rank_le [CharP (RatFunc k) p]
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
    (hrank : Module.rank (frobenius k p).fieldRange k ≤ p) (n : ℕ) :
    Function.Injective (dlogModP p A (R := RatFunc k) n) := by
  match n with
  | 0 => exact (bijective_dlogModP_zero p A).1
  | n + 1 =>
    refine injective_dlogModP_ratFunc hA (bijective_dlogModP_of_rank_le p hA hrank _).1
      fun L _ _ _ _ ↦ (bijective_dlogModP_of_rank_le p (by simp) ?_ n).1
    -- `[L : L ^ p] = [k : k ^ p]` for a finite extension `L` of `k`.
    have : FiniteDimensional (frobenius k p).fieldRange k :=
      Module.rank_lt_aleph0_iff.1 (hrank.trans_lt Cardinal.natCast_lt_aleph0)
    have hL := finrank_fieldRange_frobenius_of_finiteDimensional p k L
    have : FiniteDimensional (frobenius L p).fieldRange L :=
      Module.finite_of_finrank_pos (hL ▸ Module.finrank_pos)
    rwa [← Module.finrank_eq_rank, hL, Module.finrank_eq_rank]

/-- Injectivity of the differential symbol modulo `p` is invariant under isomorphisms of fields. -/
private theorem injective_dlogModP_of_ringEquiv {B F L : Type*} [CommRing B] [Field F] [Field L]
    [CharP F p] [CharP L p] [Algebra A F] [Algebra B L] (e : F ≃+* L)
    (hA : ∀ r : A, algebraMap A F r ∈ (frobenius F p).fieldRange)
    (hB : ∀ r : B, algebraMap B L r ∈ (frobenius L p).fieldRange) {n : ℕ}
    (h : Function.Injective (dlogModP p A (R := F) n)) :
    Function.Injective (dlogModP p B (R := L) n) := by
  refine (injective_dlogModP_iff p B).2 fun x hx h0 ↦ ?_
  have he : map (e : F →+* L) (map (e.symm : L →+* F) x) = x := by
    rw [map_map, RingEquiv.comp_symm, map_id, RingHom.id_apply]
  rw [dlog_eq_zero_iff_dlog_eq_zero (B := ℤ) hB (by simp)] at h0
  obtain ⟨y, hy, hxy⟩ := (injective_dlogModP_iff p A).1 h (map (e.symm : L →+* F) x)
    (map_mem_degree _ hx) <| by
      rw [dlog_eq_zero_iff_dlog_eq_zero (B := ℤ) hA (by simp)]
      exact (map_dlog (e.symm : L →+* F).toIntAlgHom x).symm.trans (by rw [h0, map_zero])
  exact ⟨map (e : F →+* L) y, map_mem_degree _ hy, by rw [← map_nsmul, hxy, he]⟩

attribute [local instance] Polynomial.algebra in
/-- If `K` is the fraction field of `R`, the field `K(t)` is the fraction field of `R[t]`. -/
private noncomputable def fractionRingPolynomialEquiv (R K : Type*) [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] : FractionRing R[X] ≃+* RatFunc K :=
  haveI : IsDomain R := IsDomain.of_faithfulSMul R K
  haveI := Polynomial.isLocalization (nonZeroDivisors R) K
  haveI : IsFractionRing R[X] (RatFunc K) :=
    IsFractionRing.of_isLocalization_of_isFractionRing
      ((nonZeroDivisors R).map (C : R →+* R[X])) K[X] (RatFunc K) (by
        rw [Submonoid.map_le_iff_le_comap]
        exact fun r hr ↦ by simpa using hr)
  (FractionRing.algEquiv R[X] (RatFunc K)).toRingEquiv

/-- The case of `TauCeti.MilnorK.injective_dlogModP_two_of_isFractionRing_mvPolynomial` for
`FractionRing (MvPolynomial σ k)` and the base ring `ℤ`. -/
private theorem injective_dlogModP_two_fractionRing_mvPolynomial (σ : Type*) [Finite σ]
    [CharP (FractionRing (MvPolynomial σ k)) p]
    (hk : Function.Injective (dlogModP p ℤ (R := k) 2)) :
    Function.Injective (dlogModP p ℤ (R := FractionRing (MvPolynomial σ k)) 2) := by
  have key : ∀ [CharP (FractionRing (MvPolynomial σ k)) p],
      Function.Injective (dlogModP p ℤ (R := FractionRing (MvPolynomial σ k)) 2) := by
    induction σ using Finite.induction_empty_option with
    | @of_equiv α β e ih =>
      intro _
      have : CharP (FractionRing (MvPolynomial α k)) p := charP_of_injective_algebraMap' k p
      exact injective_dlogModP_of_ringEquiv
        (IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv k e).toRingEquiv)
        (by simp) (by simp) ih
    | h_empty =>
      intro _
      exact injective_dlogModP_of_ringEquiv (IsFractionRing.ringEquivOfRingEquiv (K := k)
        (MvPolynomial.isEmptyRingEquiv k PEmpty).symm) (by simp) (by simp) hk
    | @h_option α _ ih =>
      intro _
      have : CharP (FractionRing (MvPolynomial α k)) p := charP_of_injective_algebraMap' k p
      have : CharP (RatFunc (FractionRing (MvPolynomial α k))) p :=
        charP_of_injective_algebraMap' (FractionRing (MvPolynomial α k)) p
      exact injective_dlogModP_of_ringEquiv ((fractionRingPolynomialEquiv
        (MvPolynomial α k) (FractionRing (MvPolynomial α k))).symm.trans
        (IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.optionEquivLeft k α).symm.toRingEquiv))
        (by simp) (by simp)
        ((injective_dlogModP_two_ratFunc_iff (by simp)).2 ih)
  exact key

/-- **Degree two for `k(t₁, …, t_m)`**: if `K_2ᴹ(k)/p → ν(2)` is injective, so is
`K_2ᴹ(L)/p → ν(2)` for the field of fractions `L` of the polynomial ring over `k` in finitely many
variables. The base rings `A` and `B` may be any rings whose images lie in `k ^ p` and `L ^ p`. -/
theorem injective_dlogModP_two_of_isFractionRing_mvPolynomial (σ : Type*) [Finite σ] {B L : Type*}
    [CommRing B] [Field L] [CharP L p] [Algebra B L] [Algebra (MvPolynomial σ k) L]
    [IsFractionRing (MvPolynomial σ k) L]
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
    (hB : ∀ r : B, algebraMap B L r ∈ (frobenius L p).fieldRange)
    (hk : Function.Injective (dlogModP p A (R := k) 2)) :
    Function.Injective (dlogModP p B (R := L) 2) := by
  have : CharP (FractionRing (MvPolynomial σ k)) p := charP_of_injective_algebraMap' k p
  have h := injective_dlogModP_two_fractionRing_mvPolynomial σ
    ((injective_dlogModP_iff_injective_dlogModP p hA (by simp)).1 hk)
  exact injective_dlogModP_of_ringEquiv
    (FractionRing.algEquiv (MvPolynomial σ k) L).toRingEquiv (by simp) hB h

end TauCeti.MilnorK
