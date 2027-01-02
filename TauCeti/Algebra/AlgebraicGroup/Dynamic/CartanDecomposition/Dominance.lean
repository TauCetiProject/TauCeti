/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Density
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Positive elements and dominant cocharacters

Let `R` be a henselian local domain with fraction field `K`, separated for the powers of a nonzero
nonunit `ϖ`, for instance a henselian discrete valuation ring with uniformizer `ϖ`. Let `λ` be a
cocharacter of a smooth affine group `G` over `R` whose centralizer `Z(λ)` is commutative. In the
Cartan decomposition `G(K) = G(R) Z(λ)⁺ G(R)` the middle factor is a positive element: conjugation
by it contracts `U(λ)(R)` and expands `U(-λ)(R)`. This file shows that, for the value `ν(ϖ)` of a
cocharacter `ν` of `Z(λ)`, positivity says that `ν` is dominant: `P(λ)` is contained in `P(ν)`, and
`P(-λ)` in `P(-ν)`. If `P(λ)` is a Borel subgroup, these are the cocharacters in the closed Weyl
chamber attached to `P(λ)`.

If `ν(ϖ)` is positive, all the conjugates `ν(ϖ)ʲ g ν(ϖ)⁻ʲ` of a point `g` of `U(λ)(R)` are
integral. So the coefficients of `ν(T) g ν(T)⁻¹` at the negative powers of `T` are divisible by all
the powers of `ϖ`, and `g` lies in `P(ν)`. Since the points of `U(λ)(R)` are Zariski dense in the
generic fibre of `U(λ)`, it follows that `U(λ) ≤ P(ν)`.

## Main results

* `TauCeti.Cocharacter.mem_parabolic_of_forall_pow`: if all the conjugates `l(ϖ)ʲ g l(ϖ)⁻ʲ` are
  integral, then `g` lies in `P(l)`.
* `TauCeti.Cocharacter.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range`:
  the criterion for `U(l) ≤ P(m)`.
* `TauCeti.Cocharacter.leviDefiningHopfIdeal_le_ker_of_pointsHom_mem_levi`: if `m(ϖ)` lies in
  `Z(l)`, then `m` factors through `Z(l)`.
* `TauCeti.Cocharacter.parabolicDefiningHopfIdeal_le_of_mem_positiveSubmonoid`: if `m(ϖ)` is
  positive for `l`, then `P(l) ≤ P(m)` and `P(-l) ≤ P(-m)`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3.
-/

public section

open IsLocalRing TauCeti.Cocharacter WithConv
open scoped TensorProduct

universe u

namespace TauCeti.Cocharacter

/-- Let `l` be a cocharacter of `G` over a ring `R` which is separated for the powers of `ϖ`, and
let `ϖ` be invertible in an extension `K` of `R`, for instance the fraction field. If all the
conjugates `l(ϖ)ʲ g l(ϖ)⁻ʲ` of a point `g` of `G(K)`, for `j ≥ 0`, lie in `G(R)`, then `g` lies in
`P(l)(K)`. -/
theorem mem_parabolic_of_forall_pow {R K H : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [FaithfulSMul R K] [CommRing H] [HopfAlgebra R H]
    {l : H →ₐc[R] LaurentPolynomial R} {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {u : Kˣ}
    (hu : algebraMap R K ϖ = u) {g : WithConv (H →ₐ[R] K)}
    (hg : ∀ j : ℕ, pointsHom K l (u ^ j) * g * (pointsHom K l (u ^ j))⁻¹ ∈
      (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range) : g ∈ parabolic K l := by
  have hK := FaithfulSMul.algebraMap_injective R K
  have key := fun j ↦ (l.pointsHom_mul_mul_inv_mem_range_mapValue_iff hK (u ^ j) g).mp (hg j)
  refine mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mpr fun h n hn ↦ ?_
  rw [coeff_conjugate]
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
  obtain ⟨r, hr⟩ : ∃ r, algebraMap R K r = g.ofConv ((conjugationAlgHom l h).coeff (-m)) := by
    obtain ⟨r, hr⟩ := key 0 h (-m)
    exact ⟨r, hr.trans (by simp)⟩
  have hr0 : r = 0 := IsHausdorff.eq_zero_of_forall_pow_dvd ϖ fun j ↦ by
    obtain ⟨s, hs⟩ : ∃ s, algebraMap R K s =
      g.ofConv ((conjugationAlgHom l h).coeff (-m)) * ↑((u ^ j) ^ (-m : ℤ)) := key j h (-m)
    have hs' : r = ϖ ^ (j * m) * s := hK <| by
      rw [hr, map_mul, hs, map_pow, hu, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        zpow_neg, zpow_natCast, ← pow_mul, mul_inv_cancel, Units.val_one, mul_one]
    exact (pow_dvd_pow ϖ (Nat.le_mul_of_pos_right j (by omega))).trans ⟨s, hs'⟩
  rw [← hr, hr0, map_zero]

/-- If a nontrivial ring is separated for the powers of `ϖ`, then `ϖ` is not a unit. -/
private theorem not_isUnit_of_isHausdorff {R : Type*} [CommRing R] [Nontrivial R] (ϖ : R)
    [IsHausdorff (Ideal.span {ϖ}) R] : ¬ IsUnit ϖ := fun h ↦
  one_ne_zero <| IsHausdorff.eq_zero_of_forall_pow_dvd ϖ fun n ↦ (h.pow n).dvd

variable {R K H : Type u} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing H]
  [HopfAlgebra R H] {l m : H →ₐc[R] LaurentPolynomial R}

/-- **Dominance on the unipotent subgroup.** Let `R` be a henselian local domain with fraction field
`K`, separated for a nonzero nonunit `ϖ`, and let `l` and `m` be cocharacters of a smooth affine
group `G` over `R` such that `m(ϖ)` lies in `P(l)(K)`. If conjugation by `m(ϖ)` maps `U(l)(R)` into
`G(R)`, then `U(l)` is contained in `P(m)`. -/
theorem parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range
    [HenselianLocalRing R] [Algebra.Smooth R H]
    {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {u : Kˣ} (hu : algebraMap R K ϖ = u)
    (hm : pointsHom K m u ∈ parabolic K l)
    (h : ∀ g ∈ (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range ⊓ unipotent K l,
      pointsHom K m u * g * (pointsHom K m u)⁻¹ ∈
        (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range) :
    parabolicDefiningHopfIdeal m ≤ l.unipotentDefiningHopfIdeal := by
  have := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  have hR : ¬ IsField R := fun hR ↦ by
    have hϖ0 : ϖ ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hu, h0, map_zero])
    obtain ⟨y, hy⟩ := hR.mul_inv_cancel hϖ0
    exact not_isUnit_of_isHausdorff ϖ (.of_mul_eq_one y hy)
  have hmk (y : H ⧸ l.unipotentDefiningHopfIdeal.toIdeal →ₐ[R] R) (j : ℕ) :
      pointsHom K m (u ^ j) * AlgHom.mapValue (Algebra.ofId R K)
          (toConv (y.comp (Ideal.Quotient.mkₐ R _))) * (pointsHom K m (u ^ j))⁻¹ ∈
        (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range ⊓ unipotent K l := by
    induction j with
    | zero =>
      rw [pow_zero, map_one, one_mul, inv_one, mul_one]
      refine ⟨⟨_, rfl⟩, (l.mem_unipotent_iff_toIdeal_le_ker _).mpr fun x hx ↦ ?_⟩
      have : Ideal.Quotient.mk l.unipotentDefiningHopfIdeal.toIdeal x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hx
      simp [RingHom.mem_ker, this]
    | succ j ih =>
      have := Subgroup.mem_inf.mpr ⟨h _ ih, conj_mem_unipotent hm ih.2⟩
      simpa [pow_succ', mul_assoc] using this
  have := connectedSpace_baseChange_quotient_unipotentDefiningHopfIdeal (K := K) l
  have hdens := HopfIdeal.vanishingIdeal_eq_bot_iff.mp
    (IntegralModel.vanishingIdeal_integralPoints_eq_bot (K := K) hR
      (H := H ⧸ l.unipotentDefiningHopfIdeal.toIdeal))
  intro x hx
  refine HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  refine Algebra.TensorProduct.includeRight_injective (R := R) (A := K)
    (IsFractionRing.injective R K) ((hdens _ fun g hg ↦ ?_).trans (map_zero _).symm)
  obtain ⟨y, rfl⟩ := IntegralModel.mem_integralPoints_iff_exists.mp hg
  have hP := mem_parabolic_of_forall_pow (l := m) hu fun j ↦ (hmk y.ofConv j).1
  have h0 := (m.mem_parabolic_iff_toIdeal_le_ker _).mp hP (HopfIdeal.mem_toIdeal.mpr hx)
  simpa [RingHom.mem_ker] using h0

/-- **A cocharacter is contained in `Z(l)` if one value is.** If `m(ϖ)` lies in `Z(l)(K)`, then `m`
factors through `Z(l)`. -/
theorem leviDefiningHopfIdeal_le_ker_of_pointsHom_mem_levi {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R]
    {u : Kˣ} (hu : algebraMap R K ϖ = u) (hm : pointsHom K m u ∈ levi K l) :
    (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom := fun h hh ↦ by
  have hinj := IsFractionRing.injective R K
  have := hinj.isDomain (algebraMap R K)
  have hu' : ¬ IsOfFinOrder u := fun hfin ↦ by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    refine not_isUnit_of_isHausdorff ϖ (.of_pow_eq_one (n := n) (hinj ?_) hn.ne')
    rw [map_pow, hu, map_one, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
  refine RingHom.laurent_eval₂_family_injective (algebraMap R K) hinj (fun n : ℕ ↦ u ^ n)
    (Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hu'))
    (funext fun n ↦ ?_)
  have hn : pointsHom K m (u ^ n) ∈ levi K l := by
    rw [map_pow]
    exact pow_mem hm n
  simpa [pointsHom_apply, BialgHom.mapDomain_apply, laurentEval_eq_eval₂, RingHom.mem_ker] using
    (l.mem_levi_iff_toIdeal_le_ker _).mp hn hh

/-- **Positive values of a cocharacter are values of a dominant cocharacter.** Let `l` be a
cocharacter of a smooth affine group `G` over `R` whose centralizer `Z(l)` is commutative, and let
`m` be a cocharacter of `G`. If `m(ϖ)` is a positive element of `Z(l)(K)`, that is, if conjugation
by `m(ϖ)` maps `U(l)(R)` into itself and conjugation by `m(ϖ)⁻¹` maps `U(-l)(R)` into itself, then
`P(l) ≤ P(m)` and `P(-l) ≤ P(-m)`. -/
theorem parabolicDefiningHopfIdeal_le_of_mem_positiveSubmonoid
    [HenselianLocalRing R] [Algebra.Smooth R H]
    [Coalgebra.IsCocomm R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)]
    {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {u : Kˣ} (hu : algebraMap R K ϖ = u)
    {z : levi K l} (hz : z = pointsHom K m u)
    (hpos : z ∈ (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range.positiveSubmonoid
      (unipotent K l) (unipotent K l.oppositeCocharacter) (levi K l).subtype) :
    parabolicDefiningHopfIdeal m ≤ parabolicDefiningHopfIdeal l ∧
      parabolicDefiningHopfIdeal m.oppositeCocharacter ≤
        parabolicDefiningHopfIdeal l.oppositeCocharacter := by
  rw [Subgroup.mem_positiveSubmonoid_iff, Subgroup.subtype_apply, hz] at hpos
  have hzl : pointsHom K m u ∈ levi K l := hz ▸ z.property
  have hm := leviDefiningHopfIdeal_le_ker_of_pointsHom_mem_levi hu hzl
  have hle : leviDefiningHopfIdeal m ≤ leviDefiningHopfIdeal l := by
    have hker := Bialgebra.Quotient.ker_mkBialgHom (R := R) (leviDefiningHopfIdeal l).toIdeal
    exact (BialgHom.leviDefiningHopfIdeal_le_ker_of_isCocomm hm hker.ge).trans hker.le
  constructor
  · refine BialgHom.le_parabolicDefiningHopfIdeal_iff.mpr
      ⟨(parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal m).trans hle, ?_⟩
    exact parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range hu
      (levi_le_parabolic hzl) fun g hg ↦ (hpos.1 g hg).1
  · refine BialgHom.le_parabolicDefiningHopfIdeal_iff.mpr
      ⟨(parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans (by simpa using hle), ?_⟩
    refine parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range hu
      ?_ fun g hg ↦ ?_
    · rw [pointsHom_oppositeCocharacter, map_inv]
      exact levi_le_parabolic (by simpa using inv_mem hzl)
    · rw [pointsHom_oppositeCocharacter, map_inv, inv_inv]
      exact (hpos.2 g hg).1

end TauCeti.Cocharacter
