/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Etale.Basic
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Smooth
import TauCeti.FieldTheory.MilnorK.DifferentialSymbol.FinitelyGenerated
import TauCeti.FieldTheory.MilnorK.DifferentialSymbol.Lifting
import TauCeti.FieldTheory.MilnorK.DifferentialSymbol.RatFunc
import TauCeti.FieldTheory.MilnorK.DifferentialSymbol.Surjective
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basis
import TauCeti.RingTheory.Derivation.Valuation.Integers
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.Kaehler.LocalRing
import TauCeti.RingTheory.MilnorK.BassTate
import TauCeti.RingTheory.MilnorK.Divisible
import TauCeti.RingTheory.MilnorK.PrincipalUnits
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The theorem of Bloch, Kato and Gabber

Let `k` be a field of characteristic `p` over a base ring `A` whose image lies in `k ^ p`, for
instance `A = ℤ`. The theorem of Bloch, Kato and Gabber says that the differential symbol

`dlog : K_nᴹ(k)/p → ν(n)`, `{u₁, …, uₙ} ↦ u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ`

(`TauCeti.MilnorK.dlogModP`) is an isomorphism onto the logarithmic `n`-forms for every `n`. This
file proves it. Surjectivity is `TauCeti.MilnorK.surjective_dlogModP`, and injectivity is proved
here.

## Strategy

We show injectivity in degree `n` for all fields of characteristic `p`, by induction on `n`. Degree
zero is `TauCeti.MilnorK.bijective_dlogModP_zero`. For the step from `n` to `n + 1`:

* The prime field is perfect, so its Milnor K-groups are `p`-divisible in positive degrees.
* If injectivity in degree `n + 1` holds for `k`, it holds for `k(t)`. Let `dlog x = 0` over `k(t)`.
  Every residue has `dlog (∂_π x) = 0` (`TauCeti.MilnorK.dlog_ratFuncResidue_eq_zero`), so it is
  divisible by `p` by the case of degree `n` for the finite extension `k[t]/(π)` of `k`. By the
  Bass–Tate sequence `x = p y + c` with `c` the image of a class of `k`. The residue at `t` of
  `c {t}` shows that `dlog c = 0` already over `k`, so that `c` is divisible by `p` as well.
* If `k` is finitely generated over the prime field, injectivity passes from `k(t)` to its residue
  fields `k[t]/(π)`. The valuation ring at `π` is a localization of a smooth algebra, so a basis of
  the differentials of the residue field lifts to a basis of its differentials together with `dπ`.
  Lift a class of the residue field with vanishing differential symbol to a class `z` of the
  valuation ring. The logarithmic coefficients of `dlog z` lie in the maximal ideal, so
  `dlog z = dlog y` for a class `y` in the ideal of principal units
  (`TauCeti.MilnorK.exists_dlog_eq_and_mem_span_principalUnitGroup`). Hence `z - y` is divisible by
  `p`, and so is its specialization, which is the given class.
* So injectivity passes from `k` to every simple extension of `k`, algebraic or transcendental,
  separable or not, and hence it holds for all finitely generated fields.
* A class with vanishing differential symbol comes from such a class of a finitely generated
  subfield (`TauCeti.MilnorK.exists_fg_dlog_eq_zero`).

## Main results

* `TauCeti.MilnorK.injective_dlogModP`: `K_nᴹ(k)/p → ν(n)` is injective.
* `TauCeti.MilnorK.bijective_dlogModP`: `K_nᴹ(k)/p → ν(n)` is an isomorphism.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101 (2006), Chapter 9.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Section III.7, Theorem 7.7.2.
-/

open IntermediateField IsLocalRing KaehlerDifferential Module Polynomial
open scoped WithZero

universe u

namespace TauCeti.MilnorK

section ResidueField

variable {A : Type*} {F : Type u} [CommRing A] [Field F] (v : Valuation F ℤᵐ⁰)
  [Algebra A v.valuationSubring] [Algebra A F] [IsScalarTower A v.valuationSubring F]

/-- Let `db j` be a basis of the differentials of a discrete valuation ring, one of the `b j` being
a uniformizer. Then the derivations `b j ∂_j` of the fraction field do not increase the
valuation. -/
private theorem valuation_mul_dualDerivation_le {κ : Type*} {b : κ → v.valuationSubring}
    {B : Basis κ v.valuationSubring Ω[v.valuationSubring⁄A]}
    (hB : ∀ j, B j = D A v.valuationSubring (b j)) {B' : Basis κ F Ω[F⁄A]}
    (hB' : ∀ (ω : Ω[v.valuationSubring⁄A]) j,
      B'.repr (KaehlerDifferential.map A A v.valuationSubring F ω) j = (B.repr ω j : F))
    {j₀ : κ} (hj₀ : v.ord (b j₀ : F) = 1) (j : κ) (x : F) :
    v (b j * B'.dualDerivation j x) ≤ v x := by
  classical
  have hO (y : v.valuationSubring) : v (y : F) ≤ 1 := y.property
  have hD (y : v.valuationSubring) : B'.dualDerivation j (y : F) = (B.repr (D A _ y) j : F) := by
    rw [Module.Basis.dualDerivation_apply, ← hB', map_D]
    rfl
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have ht0 : (b j₀ : F) ≠ 0 := by
    intro h
    simp [h] at hj₀
  refine ((b j : F) • B'.dualDerivation j).valuation_apply_le_of_eq_zpow (t := b j₀)
    (n := v.ord x) (fun y hy ↦ ?_) ?_ ?_
  · lift y to v.valuationSubring using hy
    rw [_root_.smul_apply, hD, smul_eq_mul, map_mul]
    exact mul_le_one (hO _) (hO _)
  · rw [_root_.smul_apply, hD, smul_eq_mul, ← hB, B.repr_self, Finsupp.single_apply]
    split_ifs with h
    · simp [h]
    · simp
  · rw [v.valuation_eq_exp_neg_ord (v.ne_zero_iff.2 hx0),
      v.valuation_eq_exp_neg_ord (v.ne_zero_iff.2 ht0), hj₀, ← WithZero.exp_zsmul]
    simp

variable (n : ℕ) in
/-- Every class of the residue field lifts to a class of the valuation ring of the same degree. -/
private theorem map_residue_surjOn_degree :
    Set.SurjOn (MilnorK.map (residue v.valuationSubring)) (degree v.valuationSubring n)
      (degree (ResidueField v.valuationSubring) n) := by
  refine surjOn_degree_of_symbol_mem_image
    (MilnorK.map (residue v.valuationSubring) : _ →+* _).toAddMonoidHom fun l hl ↦ ?_
  obtain ⟨l', rfl⟩ := List.map_surjective_iff.2
    (surjective_units_map_of_local_ringHom _ residue_surjective inferInstance) l
  exact ⟨symbol l', by simpa [← hl] using symbol_mem_degree l', by simp⟩

omit [Algebra A F] [IsScalarTower A v.valuationSubring F] in
/-- Let `z` be a class of a discrete valuation ring whose reduction to the residue field has
vanishing differential symbol. In a basis of differentials `dt, db i`, with `t` a uniformizer and
the residues of the `b i` giving a basis over the residue field, the logarithmic coefficients of
`dlog z` lie in the maximal ideal. -/
private theorem prod_mul_repr_dlog_mem_maximalIdeal {ι : Type*} [LinearOrder ι]
    {b : WithBot ι → v.valuationSubring} (hb : b ⊥ ∈ maximalIdeal v.valuationSubring)
    {B : Basis (WithBot ι) v.valuationSubring Ω[v.valuationSubring⁄A]}
    (hB : ∀ j, B j = D A _ (b j))
    {Bκ : Basis ι (ResidueField v.valuationSubring) Ω[ResidueField v.valuationSubring⁄A]}
    (hBκ : ∀ i : ι, D A _ (residue _ (b i)) = Bκ i) {z : MilnorK v.valuationSubring}
    (hz : dlog A (MilnorK.map (residue v.valuationSubring) z) = 0) (s : Finset (WithBot ι)) :
    (∏ j ∈ s, b j) * B.ExteriorAlgebra.repr (dlog A z) s ∈ maximalIdeal v.valuationSubring := by
  by_cases hs : ⊥ ∈ s
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem b hs) hb)
  refine Ideal.mul_mem_left _ _ ((residue_eq_zero_iff _).1 ?_)
  obtain ⟨s, rfl⟩ : ∃ s' : Finset ι, s'.map WithBot.coeOrderHom.toEmbedding = s := by
    refine ⟨s.preimage _ WithBot.coe_injective.injOn, Finset.coe_injective ?_⟩
    rw [Finset.coe_map, Finset.coe_preimage]
    refine Set.image_preimage_eq_of_subset fun j hj ↦ ?_
    induction j with
    | bot => exact absurd hj hs
    | coe i => exact ⟨i, rfl⟩
  have h := _root_.ExteriorAlgebra.repr_semilinearMap_apply_of_orderEmbedding
    (mapSemilinear (IsScalarTower.toAlgHom A v.valuationSubring (ResidueField _))) B Bκ
    WithBot.coeOrderHom
    (fun i ↦ by rw [WithBot.coeOrderHom_apply, hB, mapSemilinear_D, ← hBκ]; rfl)
    (fun j hj ↦ by
      induction j with
      | bot =>
        rw [hB, mapSemilinear_D, IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq,
          (residue_eq_zero_iff _).2 hb, map_zero]
      | coe i => exact absurd ⟨i, rfl⟩ hj) (dlog A z) s
  rw [← KaehlerDeRham.map_eq_semilinearMap, map_dlog, IsScalarTower.coe_toAlgHom,
    ResidueField.algebraMap_eq, hz, map_zero] at h
  exact h.symm

/-- **Injectivity of the differential symbol modulo `p` passes to residue fields.** -/
private theorem injective_dlogModP_residueField (hv : Function.Surjective v) (p : ℕ) [Fact p.Prime]
    [CharP F p] [CharP (ResidueField v.valuationSubring) p]
    [Algebra.FormallySmooth A (ResidueField v.valuationSubring)]
    [Module.Projective v.valuationSubring Ω[v.valuationSubring⁄A]]
    [Module.Finite v.valuationSubring Ω[v.valuationSubring⁄A]] {n : ℕ}
    (h : Function.Injective (dlogModP p A (R := F) n)) :
    Function.Injective (dlogModP p A (R := ResidueField v.valuationSubring) n) := by
  obtain ⟨t, ht⟩ := v.surjective_iff_exists_ord_eq_one.1 hv
  let t₀ : v.valuationSubring := ⟨t, v.mem_valuationSubring_iff_ord_nonneg.2 (by simp [ht])⟩
  have := v.valuationSubring_isDiscreteValuationRing_of_surjective hv
  have hirr : Irreducible t₀ := (v.irreducible_iff_ord_eq_one hv t₀).2 ht
  obtain ⟨ι, Bκ, b, hb⟩ := KaehlerDifferential.exists_basis_D A (ResidueField v.valuationSubring)
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  choose b hb' using fun i ↦ residue_surjective (b i)
  simp only [← hb'] at hb
  obtain ⟨B, hB⟩ := TauCeti.KaehlerDifferential.exists_basis_withBot A
    hirr.maximalIdeal_eq.symm hirr.notMem_maximalIdeal_sq hb
  set c : WithBot ι → v.valuationSubring := WithBot.recBotCoe t₀ b
  have : Algebra.FormallyEtale v.valuationSubring F := .of_isLocalization (nonZeroDivisors _)
  let B' := kaehlerBasisOfFormallyEtale A v.valuationSubring F B
  have hB' (j) : D A F (c j : F) = B' j := by
    rw [kaehlerBasisOfFormallyEtale_apply, hB, map_D]
    rfl
  refine (injective_dlogModP_iff p A).2 fun x hx hx0 ↦ ?_
  obtain ⟨z, hz, rfl⟩ := map_residue_surjOn_degree v n hx
  have hzF := map_mem_degree (algebraMap v.valuationSubring F) hz
  -- The differential symbol of `z` lifts to a class `y` generated by principal units.
  obtain ⟨y, hy, hyz, hyV⟩ := exists_dlog_eq_and_mem_span_principalUnitGroup hB' p
    (valuation_mul_dualDerivation_le v hB (kaehlerBasisOfFormallyEtale_repr_map _ _ _ B)
      (j₀ := ⊥) ht)
    (dlog_mem_logarithmicForms p A hzF) fun s ↦ by
      have h := prod_mul_repr_dlog_mem_maximalIdeal v
        ((mem_maximalIdeal _).2 hirr.not_isUnit) hB hb hx0 s
      rw [← IsScalarTower.coe_toAlgHom A, ← map_dlog, KaehlerDeRham.map_eq_semilinearMap,
        _root_.ExteriorAlgebra.repr_semilinearMap_apply _ B _ fun j ↦ by
          rw [hB, mapSemilinear_D, ← hB']; rfl]
      rw [AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom,
        v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
      simpa using (v.valuationSubring.valuation_lt_one_iff _).1 h
  obtain ⟨w, hw, hwz⟩ := (injective_dlogModP_iff p A).1 h _ (sub_mem hzF hy)
    (by rw [_root_.map_sub, hyz, sub_self])
  have hy0 : v.milnorSpecialization t ht y = 0 := by
    rw [← v.ker_serreMap _ ht, TwoSidedIdeal.mem_ker] at hyV
    rw [v.milnorSpecialization_apply, hyV]
    simp
  refine ⟨_, v.milnorSpecialization_mem_degree _ ht hw, ?_⟩
  rw [← map_nsmul, hwz, _root_.map_sub, hy0, sub_zero,
    v.milnorSpecialization_map_algebraMap_valuationSubring]

end ResidueField

section RatFunc

open TauCeti.Place

variable {p : ℕ} [Fact p.Prime] {A : Type*} {k : Type u} [CommRing A] [Field k] [CharP k p]
  [Algebra A k]

/-- A class of `K_*ᴹ(k)` whose differential symbol vanishes over `k(t)` has vanishing differential
symbol: take the residue at `t` of its product with `{t}`. -/
private theorem dlog_eq_zero_of_dlog_map_C_eq_zero
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange) {c : MilnorK k}
    (h : dlog A (map (RatFunc.C : k →+* RatFunc k) c) = 0) : dlog A c = 0 := by
  have hX := dlog_ratFuncResidue_eq_zero hA (irreducible_X (R := k))
    (x := map RatFunc.C c * ofUnit (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) (by simp [h])
  rw [ratFuncResidue_map_C_mul, ratFuncResidue_ofUnit, Units.val_mk0,
    ord_adicOfIrreducible_X_self, Int.cast_one, mul_one] at hX
  let e : k[X] ⧸ Ideal.span {(X : k[X])} →ₐ[k] k :=
    Ideal.Quotient.liftₐ _ (aeval (0 : k)) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp
  have hc : map (e.restrictScalars A : k[X] ⧸ Ideal.span {(X : k[X])} →+* k)
      (map (algebraMap k _) c) = c := by
    rw [map_map, AlgHom.coe_restrictScalars, AlgHom.comp_algebraMap, Algebra.algebraMap_self,
      map_id, RingHom.id_apply]
  rw [← hc, ← map_dlog (e.restrictScalars A), hX, map_zero]

/-- **Injectivity of the differential symbol modulo `p` for `k(t)`**: if `K_{n+1}ᴹ(k)/p → ν(n + 1)`
is injective, and `K_nᴹ(L)/p → ν(n)` is injective for every finite extension `L` of `k`, then
`K_{n+1}ᴹ(k(t))/p → ν(n + 1)` is injective. The forms on `k` and `k(t)` are taken over any base ring
`A` whose image lies in `k ^ p`, and those on `L` over `ℤ`. -/
private theorem injective_dlogModP_ratFunc [CharP (RatFunc k) p]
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
        (fun r ↦ RingHom.mem_range.2 <| RingHom.mem_fieldRange.1 <|
          algebraMap_mem_fieldRange_frobenius_of_algebraMap_mem p _ (hA r))
        (by simp)).2 (hL _)) _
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

/-- **Injectivity of the differential symbol modulo `p` passes from `k(t)` to `k[t]/(π)`** for every
irreducible polynomial `π`, when `k` is finitely generated as a field over a perfect field `K`. -/
private theorem injective_dlogModP_quotient (K : Type*) [Field K] [PerfectField K] [Algebra K k]
    [Algebra.EssFiniteType K k] [CharP (RatFunc k) p] {π : k[X]} (hi : Irreducible π)
    [CharP (k[X] ⧸ Ideal.span {π}) p] {n : ℕ}
    (h : Function.Injective (dlogModP p ℤ (R := RatFunc k) n)) :
    Function.Injective (dlogModP p ℤ (R := k[X] ⧸ Ideal.span {π}) n) := by
  obtain ⟨_, _, _, hfin, -⟩ := exists_algebra_valuationSubring_adicOfIrreducible K hi
  have := hfin inferInstance
  have : CharP K p := (algebraMap K k).charP (algebraMap K k).injective p
  let e := adicOfIrreducibleResidueFieldEquivQuotient hi
  have : CharP (IsLocalRing.ResidueField (adicOfIrreducible hi).valuation.valuationSubring) p :=
    (e : _ →+* k[X] ⧸ Ideal.span {π}).charP e.injective p
  exact injective_dlogModP_of_ringEquiv p e (by simp)
    (injective_dlogModP_residueField (adicOfIrreducible hi).valuation (A := K)
      (Valuation.surjective_iff_exists_ord_eq_one _ |>.2
        ⟨_, ord_valuation_adicOfIrreducible_polyUnit_self hi⟩) p
      ((injective_dlogModP_iff_injective_dlogModP p
        (algebraMap_mem_fieldRange_frobenius_of_perfectRing p) (by simp)).2 h))

end RatFunc

variable (p : ℕ) [Fact p.Prime]

/-- The Milnor K-groups of a perfect field are `p`-divisible in positive degrees, so the
differential symbol modulo `p` is injective there. -/
private theorem injective_dlogModP_of_perfectField (K : Type*) [Field K] [PerfectField K]
    [CharP K p] (n : ℕ) : Function.Injective (dlogModP p ℤ (R := K) (n + 1)) := by
  refine (injective_dlogModP_iff p ℤ).2 fun x hx _ ↦ ?_
  obtain ⟨y, hy⟩ := surjective_nsmul_degree_of_forall_symbol (m := p) (k := 1) (fun l hl ↦ by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    obtain ⟨b, hb⟩ := surjective_frobenius K p a
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by rw [← hb, map_zero])
    refine ⟨ofUnit (Units.mk0 b hb0), ofUnit_mem_degree_one _, ?_⟩
    rw [← ofUnit_pow, symbol_singleton]
    exact congrArg ofUnit (Units.ext hb)) (Nat.le_add_left 1 n) ⟨x, hx⟩
  exact ⟨y, y.property, congr(Subtype.val $hy)⟩

/-- Injectivity in degree `n + 1` passes from a finitely generated extension of a perfect field to
its simple extensions, given injectivity in degree `n` for all fields. -/
private theorem injective_dlogModP_adjoin_simple {n : ℕ}
    (hn : ∀ (L : Type u) [Field L] [CharP L p], Function.Injective (dlogModP p ℤ (R := L) n))
    (K : Type*) [Field K] [PerfectField K] {k L : Type u} [Field k] [Field L] [Algebra K k]
    [Algebra.EssFiniteType K k] [Algebra k L] [CharP k p] [CharP L p]
    (hk : Function.Injective (dlogModP p ℤ (R := k) (n + 1))) (a : L) :
    Function.Injective (dlogModP p ℤ (R := k⟮a⟯) (n + 1)) := by
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap' k p
  have h : Function.Injective (dlogModP p ℤ (R := RatFunc k) (n + 1)) :=
    injective_dlogModP_ratFunc (by simp) hk fun L _ _ _ _ ↦ hn L
  by_cases ha : Transcendental k a
  · exact injective_dlogModP_of_ringEquiv p (RatFunc.algEquivOfTranscendental a ha).toRingEquiv
      (by simp) h
  have hint : IsIntegral k a := (not_not.1 ha).isIntegral
  have hi := minpoly.irreducible hint
  let e : k[X] ⧸ Ideal.span {minpoly k a} ≃+* k⟮a⟯ := (adjoinRootEquivAdjoin k hint).toRingEquiv
  have : CharP (k[X] ⧸ Ideal.span {minpoly k a}) p := (e : _ →+* k⟮a⟯).charP e.injective p
  exact injective_dlogModP_of_ringEquiv p e (by simp) (injective_dlogModP_quotient K hi h)

/-- Injectivity in degree `n + 1` for the finitely generated extensions of a perfect field, given
injectivity in degree `n` for all fields. -/
private theorem injective_dlogModP_of_fg {n : ℕ}
    (hn : ∀ (L : Type u) [Field L] [CharP L p], Function.Injective (dlogModP p ℤ (R := L) n))
    {K : Type*} {L : Type u} [Field K] [PerfectField K] [Field L] [Algebra K L] [CharP L p]
    {E : IntermediateField K L} (hE : E.FG) :
    Function.Injective (dlogModP p ℤ (R := E) (n + 1)) := by
  have : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  suffices h : E.FG ∧ Function.Injective (dlogModP p ℤ (R := E) (n + 1)) from h.2
  refine induction_on_adjoin_fg (motive := fun E ↦ E.FG ∧ Function.Injective
    (dlogModP p ℤ (R := E) (n + 1))) ⟨fg_bot, ?_⟩ (fun E a ⟨hE, ih⟩ ↦ ?_) E hE
  · exact injective_dlogModP_of_ringEquiv p (botEquiv K L).symm.toRingEquiv (by simp)
      (injective_dlogModP_of_perfectField p K n)
  · have := essFiniteType_iff.2 hE
    have : Algebra.EssFiniteType K (E⟮a⟯.restrictScalars K) := .comp K E E⟮a⟯
    exact ⟨essFiniteType_iff.1 this, injective_dlogModP_adjoin_simple p hn K ih a⟩

/-- The case `A = ℤ` of `TauCeti.MilnorK.injective_dlogModP`. -/
private theorem injective_dlogModP_int (n : ℕ) (k : Type u) [Field k] [CharP k p] :
    Function.Injective (dlogModP p ℤ (R := k) n) := by
  induction n generalizing k with
  | zero => exact (bijective_dlogModP_zero p ℤ).1
  | succ n ih =>
    refine (injective_dlogModP_iff p ℤ).2 fun x hx h ↦ ?_
    let _ := ZMod.algebra k p
    have hK := algebraMap_mem_fieldRange_frobenius_of_perfectRing p (R := ZMod p) (k := k)
    rw [dlog_eq_zero_iff_dlog_eq_zero (p := p) (B := ZMod p) (by simp) hK] at h
    -- The class comes from a finitely generated subfield, where its symbol vanishes as well.
    obtain ⟨E, hE, y, hy, rfl, hy0⟩ := exists_fg_dlog_eq_zero (ZMod p) hx h
    obtain ⟨z, hz, rfl⟩ := (injective_dlogModP_iff p ℤ).1
      (injective_dlogModP_of_fg p (fun L _ _ ↦ ih L) hE) y hy
      ((dlog_eq_zero_iff_dlog_eq_zero (p := p) (by simp)
        (algebraMap_mem_fieldRange_frobenius_of_perfectRing p) y).2 hy0)
    exact ⟨map (algebraMap E k) z, map_mem_degree _ hz, (map_nsmul _ _ _).symm⟩

public section

variable {A k : Type*} [CommRing A] [Field k] [CharP k p] [Algebra A k]
  (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange) (n : ℕ)
include hA

/-- **The injective half of the Bloch–Kato–Gabber theorem**: for a field `k` of characteristic `p`,
the differential symbol `K_nᴹ(k)/p → ν(n)` is injective for every `n`, over any base ring `A` whose
image lies in `k ^ p`. -/
theorem injective_dlogModP : Function.Injective (dlogModP p A (R := k) n) :=
  (injective_dlogModP_iff_injective_dlogModP (B := ℤ) p
    (fun r ↦ RingHom.mem_range.2 (RingHom.mem_fieldRange.1 (hA r))) (by simp)).2
    (injective_dlogModP_int p n k)

/-- **The Bloch–Kato–Gabber theorem**: for a field `k` of characteristic `p`, the differential
symbol `K_nᴹ(k)/p → ν(n)`, `{u₁, …, uₙ} ↦ u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ`, is an isomorphism onto the
logarithmic `n`-forms for every `n`, over any base ring `A` whose image lies in `k ^ p`. -/
theorem bijective_dlogModP : Function.Bijective (dlogModP p A (R := k) n) :=
  ⟨injective_dlogModP p hA n, surjective_dlogModP p A n⟩

end

end TauCeti.MilnorK
