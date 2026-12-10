/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Ramification

import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Eisenstein
import TauCeti.RingTheory.DiscreteValuationRing.MinimalPrime
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Test: the Artin–Schreier cover of the punctured line is wildly ramified

Let `k` be a field of characteristic `p` and `t` the coordinate of the affine line `𝔸¹_k`. The
Artin–Schreier equation `y ^ p - y = 1 / t` defines a finite étale cover of `D(t) = 𝔸¹_k ∖ {0}`:
the polynomial `Y ^ p - Y - 1 / t` is monic with derivative `-1`. This file checks that the cover
is not tamely ramified over `𝔸¹_k` in codimension one, in the sense of Stacks, Section 58.31
(`AlgebraicGeometry.Scheme.Hom.IsTamelyRamifiedInCodimOne`). It is the standard example of a
wildly ramified cover, the kind of cover that Abhyankar's lemma excludes by assuming tameness.

The cover is presented by an integral model over `k[t]`. The element `y` is not integral over
`k[t]`, as `y ^ p` has a pole along `t = 0`, but its inverse `u = 1 / y` is: multiplying
`y ^ p - y - 1 / t = 0` by `-t u ^ p` gives `u ^ p + t u ^ (p - 1) - t = 0`. So the cover is the
restriction to `D(t)` of `Spec S → Spec k[t]` with `S = k[t][u] / (u ^ p + t u ^ (p - 1) - t)`, and
after inverting `t` the two presentations agree:
`S[1 / t] ≅ k[t, 1 / t][y] / (y ^ p - y - 1 / t)`, with `u y = 1`.

At the codimension-one point `t = 0`, the local ring `k[t]_(t)` is a discrete valuation ring with
uniformizer `t`, and `u ^ p + t u ^ (p - 1) - t` is Eisenstein over it. So the residue field of the
generic point of the cover is generated over `k(t)` by a root of an Eisenstein polynomial of
degree `p`. The integral closure of `k[t]_(t)` in it is a discrete valuation ring with ramification
index `p` (`Polynomial.IsEisensteinAt.ramificationIdx_eq_natDegree`), and `p` vanishes in the
residue field `k` of `k[t]_(t)`: the cover is wildly ramified along `t = 0`.

The algebraic steps hold over any Noetherian ring `A` of characteristic `p` and any nonunit
nonzerodivisor `t ∈ A` with `A ⧸ (t)` reduced; the test specializes them to `A = 𝔽_p[t]`.

## Main results

* `TauCeti.Examples.CodimensionOne.test_artin_schreier_wild`: over `𝔽_p[t]`, the cover of `D(t)`
  given by `u ^ p + t u ^ (p - 1) - t = 0`, that is `y ^ p - y = 1 / t`, is finite étale and not
  tamely ramified over `𝔸¹_{𝔽_p}` in codimension one.

## References

* [Stacks Project, Section 58.31](https://stacks.math.columbia.edu/tag/0BSE).
-/

public section

open AlgebraicGeometry CategoryTheory IntermediateField IsLocalRing Polynomial

namespace TauCeti.Examples.CodimensionOne

universe u

section Polynomial

variable {T : Type*} [CommRing T] (a : T) {p : ℕ}

/-- The lower terms `a X ^ (p - 1) - a` of the model polynomial have degree less than `p`. -/
private theorem degree_lt (hp : 1 ≤ p) : (C a * X ^ (p - 1) - C a : T[X]).degree < p :=
  (degree_sub_le _ _).trans_lt (max_lt
    ((degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : p - 1 < p)))
    (degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < p))))

/-- The polynomial `X ^ p + a X ^ (p - 1) - a` is monic, for `p ≥ 1`. -/
private theorem monic_model (hp : 1 ≤ p) : (X ^ p + C a * X ^ (p - 1) - C a : T[X]).Monic := by
  rw [add_sub_assoc]
  exact monic_X_pow_add (degree_lt a hp)

/-- The polynomial `X ^ p + a X ^ (p - 1) - a` has degree `p`, for `p ≥ 1`. -/
private theorem natDegree_model [Nontrivial T] (hp : 1 ≤ p) :
    (X ^ p + C a * X ^ (p - 1) - C a : T[X]).natDegree = p := by
  rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt
    (by rw [degree_X_pow]; exact degree_lt a hp), natDegree_X_pow]

/-- Over a discrete valuation ring with uniformizer `π`, the polynomial `X ^ p + π X ^ (p - 1) - π`
is Eisenstein, for `p ≥ 2`. -/
private theorem isEisensteinAt_of_irreducible [IsDomain T] [IsDiscreteValuationRing T] {π : T}
    (hπ : Irreducible π) (hp : 2 ≤ p) :
    (X ^ p + C π * X ^ (p - 1) - C π).IsEisensteinAt (maximalIdeal T) := by
  have hmo := monic_model π (by omega : 1 ≤ p)
  have hdeg := natDegree_model π (by omega : 1 ≤ p)
  have hmem : π ∈ maximalIdeal T := hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π
  refine hmo.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal T).ne_top
    (fun {n} hn ↦ ?_) ?_
  · rw [hdeg] at hn
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
    split_ifs <;> first | omega | simp [hmem]
  · have h0 : (X ^ p + C π * X ^ (p - 1) - C π : T[X]).coeff 0 = -π := by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_zero]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    rw [h0, Ideal.neg_mem_iff, IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
      IsDiscreteValuationRing.addVal_uniformizer hπ]
    simp

/-- Let `L` be generated over the fraction field `K` of a discrete valuation ring `T` by a root
`α` of `X ^ p + ϖ X ^ (p - 1) - ϖ`, for a uniformizer `ϖ` and `p ≥ 2` vanishing in `T`. Then `T[α]`
is the integral closure of `T` in `L`, a discrete valuation ring whose maximal ideal has
ramification index `p` over `T`, so `L` is not tamely ramified with respect to `T`. -/
private theorem not_isTamelyRamifiedWRT_of_aeval_eq_zero {K L : Type*} [IsDomain T]
    [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] [Field L]
    [Algebra K L] [Algebra T L] [IsScalarTower T K L] {ϖ : T} (hϖ : Irreducible ϖ) (hp : 2 ≤ p)
    (hchar : (p : T) = 0) {α : L} (hroot : aeval α (X ^ p + C ϖ * X ^ (p - 1) - C ϖ) = 0)
    (hgen : K⟮α⟯ = ⊤) : ¬ TauCeti.Algebra.IsTamelyRamifiedWRT T L := by
  have hE := isEisensteinAt_of_irreducible hϖ hp
  set B := Algebra.adjoin T {α}
  set β : B := ⟨α, Algebra.self_mem_adjoin_singleton T α⟩
  have hx : aeval β (X ^ p + C ϖ * X ^ (p - 1) - C ϖ) = 0 :=
    Subtype.ext ((Subalgebra.aeval_coe B β _).symm.trans hroot)
  have hadj : Algebra.adjoin T {β} = ⊤ := by
    apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  -- `T[α]` is a discrete valuation ring, integral over `T` with fraction field `L`.
  have := FaithfulSMul.trans T K L
  have := hE.isDiscreteValuationRing_of_adjoin_eq_top hx hadj
  have : Algebra.IsIntegral T B :=
    have := Algebra.finite_adjoin_simple_of_isIntegral (R := T) (x := α)
      ⟨_, monic_model ϖ (by omega), hroot⟩
    inferInstance
  have : IsFractionRing B L :=
    TauCeti.IntermediateField.isFractionRing_algebra_adjoin_of_adjoin_eq_top (K := K) hgen
  -- Its ramification index `p` vanishes in the residue field of `T`.
  intro h
  have hunit := ((Algebra.isTamelyRamifiedWRT_iff_of_isIntegralClosure B).mp h (maximalIdeal B)).2
  rw [hE.ramificationIdx_eq_natDegree hx hadj, natDegree_model ϖ (by omega),
    ← map_natCast (Ideal.Quotient.mk _), hchar, map_zero] at hunit
  exact not_isUnit_zero hunit

end Polynomial

section Localization

/-! Throughout, `A` is a commutative ring, `t ∈ A`, `S = A[u] / (u ^ p + t u ^ (p - 1) - t)` and
`h = Y ^ p - Y - 1 / t` over `A[1 / t]`. -/

variable {A : Type u} [CommRing A] (t : A) (p : ℕ)

/-- The integral model `A[u] / (u ^ p + t u ^ (p - 1) - t)` of the Artin–Schreier cover. -/
private abbrev Model : Type _ := AdjoinRoot (X ^ p + C t * X ^ (p - 1) - C t : A[X])

/-- The Artin–Schreier polynomial `Y ^ p - Y - 1 / t` over `A[1 / t]`. -/
private noncomputable abbrev awayPoly : (Localization.Away t)[X] :=
  X ^ p - X - C (IsLocalization.Away.invSelf t)

variable {t p}

/-- In `S[1 / t]`, the image `u` of the root of the model has the inverse
`y = u ^ (p - 2) (u + t) / t`, and `y ^ p - y = 1 / t`. -/
private theorem mul_eq_one_and_eval₂_eq_zero (hp : 2 ≤ p) :
    let i := Localization.awayMap (algebraMap A (Model t p)) t
    let u := algebraMap (Model t p) (Localization.Away (algebraMap A (Model t p) t))
      (AdjoinRoot.root _)
    let y := u ^ (p - 2) * (u + i (algebraMap A _ t)) * i (IsLocalization.Away.invSelf t)
    u * y = 1 ∧ eval₂ i y (awayPoly t p) = 0 := by
  intro i u y
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  set T := i (algebraMap A _ t)
  set c := i (IsLocalization.Away.invSelf t)
  have hc : c * T = 1 := by
    rw [← map_mul, mul_comm (IsLocalization.Away.invSelf t), IsLocalization.Away.mul_invSelf,
      map_one]
  have hg : u ^ (q + 2) + T * u ^ (q + 1) - T = 0 := by
    have hS := AdjoinRoot.eval₂_root (X ^ (q + 2) + C t * X ^ (q + 2 - 1) - C t)
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C] at hS
    have hT : T = algebraMap (Model t (q + 2)) _ (AdjoinRoot.of _ t) :=
      IsLocalization.map_eq (S := Localization.Away t) _ _
    have := congrArg (algebraMap (Model t (q + 2)) (Localization.Away
      (algebraMap A (Model t (q + 2)) t))) hS
    rw [hT]
    simp only [map_add, map_sub, map_mul, map_pow, map_zero] at this
    -- `u` is the image of the root, and `q + 2 - 1` reduces to `q + 1`.
    exact this
  have hy : y = u ^ q * (u + T) * c := by simp only [y, Nat.add_sub_cancel]; rfl
  have hyu : u * y = 1 := by
    rw [hy]
    linear_combination c * hg + hc
  refine ⟨hyu, ?_⟩
  have h1 : u ^ (q + 2) * y ^ (q + 2) = 1 := by rw [← mul_pow, hyu, one_pow]
  have h2 : u ^ (q + 2) * (y ^ (q + 2) - y - c) = 0 := by
    linear_combination h1 - u ^ (q + 1) * hyu - c * hg + (u ^ (q + 1) - 1) * hc
  have hu : IsUnit (u ^ (q + 2)) := (IsUnit.of_mul_eq_one y hyu).pow _
  simp only [awayPoly, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  exact hu.mul_right_eq_zero.mp h2

/-- In `A[1 / t][Y] / (Y ^ p - Y - 1 / t)`, the root `y` has the inverse `u = t (y ^ (p - 1) - 1)`,
and `u ^ p + t u ^ (p - 1) - t = 0`. -/
private theorem mul_eq_one_and_eval₂_eq_zero_awayPoly (hp : 2 ≤ p) :
    let y := AdjoinRoot.root (awayPoly t p)
    let u := algebraMap A (AdjoinRoot (awayPoly t p)) t * (y ^ (p - 1) - 1)
    y * u = 1 ∧ eval₂ (algebraMap A (AdjoinRoot (awayPoly t p))) u
      (X ^ p + C t * X ^ (p - 1) - C t) = 0 := by
  intro y u
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  set T := algebraMap A (AdjoinRoot (awayPoly t (q + 2))) t
  set c := AdjoinRoot.of (awayPoly t (q + 2)) (IsLocalization.Away.invSelf t)
  have hc : c * T = 1 := by
    simp only [c, T]
    rw [IsScalarTower.algebraMap_apply A (Localization.Away t), ← AdjoinRoot.algebraMap_eq,
      ← map_mul, mul_comm (IsLocalization.Away.invSelf t), IsLocalization.Away.mul_invSelf,
      map_one]
  have hh : y ^ (q + 2) - y - c = 0 := by
    simpa [awayPoly, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] using
      AdjoinRoot.eval₂_root (awayPoly t (q + 2))
  have hu : u = T * (y ^ (q + 1) - 1) := rfl
  have hyu : y * u = 1 := by
    rw [hu]
    linear_combination T * hh + hc
  refine ⟨hyu, ?_⟩
  have h1 : y ^ (q + 2) * u ^ (q + 2) = 1 := by rw [← mul_pow, hyu, one_pow]
  have h1' : y ^ (q + 1) * u ^ (q + 1) = 1 := by rw [← mul_pow, hyu, one_pow]
  have h2 : y ^ (q + 2) * (u ^ (q + 2) + T * u ^ (q + 1) - T) = 0 := by
    linear_combination h1 + T * y * h1' - T * hh - hc
  have hy : IsUnit (y ^ (q + 2)) := (IsUnit.of_mul_eq_one u hyu).pow _
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C]
  exact hy.mul_right_eq_zero.mp h2

/-- The map `A[1 / t] → A[1 / t][y] / (y ^ p - y - 1 / t)` extends to `S[1 / t]`, sending `u` to
`t (y ^ (p - 1) - 1) = 1 / y`. -/
private theorem exists_ringHom_away (hp : 2 ≤ p) :
    ∃ φ : Localization.Away (algebraMap A (Model t p) t) →+* AdjoinRoot (awayPoly t p),
      φ.comp (Localization.awayMap (algebraMap A (Model t p)) t) = AdjoinRoot.of _ ∧
      φ (algebraMap (Model t p) _ (AdjoinRoot.root _)) =
        algebraMap A _ t * (AdjoinRoot.root (awayPoly t p) ^ (p - 1) - 1) := by
  obtain ⟨hyu', hu'⟩ := mul_eq_one_and_eval₂_eq_zero_awayPoly (t := t) hp
  set S := Model t p
  set B := AdjoinRoot (awayPoly t p)
  set y' := AdjoinRoot.root (awayPoly t p)
  set u' := algebraMap A B t * (y' ^ (p - 1) - 1)
  -- `u ↦ u'` defines `S → B`, under which `t` becomes a unit, with inverse `(y' ^ (p - 1) - 1) y'`.
  let φ₀ : S →+* B := AdjoinRoot.lift (algebraMap A B) u' hu'
  have hφ₀ (a : A) : φ₀ (algebraMap A S a) = algebraMap A B a := AdjoinRoot.lift_of hu'
  have hunit : IsUnit (φ₀ (algebraMap A S t)) := by
    rw [hφ₀]
    refine IsUnit.of_mul_eq_one ((y' ^ (p - 1) - 1) * y') ?_
    linear_combination hyu'
  let φ := IsLocalization.Away.lift (S := Localization.Away (algebraMap A S t)) _ hunit
  have hφ (z : S) : φ (algebraMap S _ z) = φ₀ z := IsLocalization.lift_eq _ _
  refine ⟨φ, IsLocalization.ringHom_ext (Submonoid.powers t) <| RingHom.ext fun a ↦ ?_, ?_⟩
  · simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map,
      IsLocalization.map_eq]
    refine (hφ _).trans ((hφ₀ a).trans ?_)
    rw [IsScalarTower.algebraMap_apply A (Localization.Away t), AdjoinRoot.algebraMap_eq]
  · rw [hφ, AdjoinRoot.lift_root]

/-- **The Artin–Schreier presentation away from `t`.** After inverting `t`, the model
`A[u] / (u ^ p + t u ^ (p - 1) - t)` is `A[1 / t][y] / (y ^ p - y - 1 / t)`, by a ring isomorphism
over `A[1 / t]` under which `u y = 1`. -/
private theorem exists_ringEquiv_awayPoly (hp : 2 ≤ p) :
    ∃ e : AdjoinRoot (awayPoly t p) ≃+* Localization.Away (algebraMap A (Model t p) t),
      e.toRingHom.comp (AdjoinRoot.of _) = Localization.awayMap (algebraMap A (Model t p)) t ∧
      algebraMap (Model t p) _ (AdjoinRoot.root _) * e (AdjoinRoot.root _) = 1 := by
  obtain ⟨hyu, hy⟩ := mul_eq_one_and_eval₂_eq_zero (t := t) hp
  obtain ⟨hyu', hu'⟩ := mul_eq_one_and_eval₂_eq_zero_awayPoly (t := t) hp
  obtain ⟨φ, hφi, hφu⟩ := exists_ringHom_away (t := t) hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  set S := Model t (q + 2)
  set i := Localization.awayMap (algebraMap A S) t
  set u := algebraMap S (Localization.Away (algebraMap A S t)) (AdjoinRoot.root _)
  set y := u ^ (q + 2 - 2) * (u + i (algebraMap A _ t)) * i (IsLocalization.Away.invSelf t)
  set y' := AdjoinRoot.root (awayPoly t (q + 2))
  set T := i (algebraMap A (Localization.Away t) t)
  set c := i (IsLocalization.Away.invSelf t)
  set T' := algebraMap A (AdjoinRoot (awayPoly t (q + 2))) t
  set c' := AdjoinRoot.of (awayPoly t (q + 2)) (IsLocalization.Away.invSelf t)
  let ψ := AdjoinRoot.lift i y hy
  have hφi' (x : Localization.Away t) : φ (i x) = AdjoinRoot.of _ x := congr($hφi x)
  have hT' : T' = AdjoinRoot.of _ (algebraMap A (Localization.Away t) t) :=
    IsScalarTower.algebraMap_apply A (Localization.Away t) _ t
  have hc : c * T = 1 := by
    rw [← map_mul, mul_comm (IsLocalization.Away.invSelf t), IsLocalization.Away.mul_invSelf,
      map_one]
  have hc' : c' * T' = 1 := by
    rw [hT', ← map_mul, mul_comm (IsLocalization.Away.invSelf t), IsLocalization.Away.mul_invSelf,
      map_one]
  -- `ψ` and `φ` are inverse: they agree with the identity on `A[1 / t]` and on the roots.
  have h₁ : ψ.comp φ = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A S t)) ?_
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun a ↦ ?_) ?_
    · have hia : i (algebraMap A _ a) = algebraMap S _ (AdjoinRoot.of _ a) :=
        IsLocalization.map_eq (S := Localization.Away t) _ _
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← hia, hφi', AdjoinRoot.lift_of hy]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hφu, map_mul, map_sub, map_pow, map_one, AdjoinRoot.lift_root, hT', AdjoinRoot.lift_of hy,
        show y ^ (q + 2 - 1) = y ^ (q + 1) from rfl]
      simp only [awayPoly, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at hy
      linear_combination (-(T * (y ^ (q + 1) - 1))) * hyu + u * (T * hy + hc)
  have h₂ : φ.comp ψ = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · rw [RingHom.comp_assoc, AdjoinRoot.lift_comp_of, hφi, RingHom.id_comp]
    · have hg' : (T' * (y' ^ (q + 1) - 1)) ^ (q + 2) +
          T' * (T' * (y' ^ (q + 1) - 1)) ^ (q + 1) - T' = 0 := by
        simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C] at hu'
        exact hu'
      rw [RingHom.comp_apply, AdjoinRoot.lift_root, RingHom.id_apply]
      simp only [y, map_mul, map_pow, map_add, hφu, hφi', ← hT']
      rw [show q + 2 - 2 = q from rfl, show q + 2 - 1 = q + 1 from rfl]
      rw [show y' ^ (q + 2 - 1) = y' ^ (q + 1) from rfl] at hyu'
      linear_combination (-((T' * (y' ^ (q + 1) - 1)) ^ q * (T' * (y' ^ (q + 1) - 1) + T') * c')) *
        hyu' + y' * (c' * hg' + hc')
  refine ⟨RingEquiv.ofRingHom ψ φ h₁ h₂, AdjoinRoot.lift_comp_of hy, ?_⟩
  exact (congrArg (u * ·) (AdjoinRoot.lift_root hy)).trans hyu

/-- In characteristic `p ≥ 2`, the Artin–Schreier algebra `A[1 / t][y] / (y ^ p - y - 1 / t)` is
étale over `A[1 / t]`: the polynomial is monic with derivative `-1`. -/
private theorem etale_awayPoly (hp : 2 ≤ p) (hchar : (p : A) = 0) :
    Algebra.Etale (Localization.Away t) (AdjoinRoot (awayPoly t p)) := by
  have hlt : (X + C (IsLocalization.Away.invSelf t) : (Localization.Away t)[X]).degree < p :=
    (degree_add_le _ _).trans_lt (max_lt
      (degree_X_le.trans_lt (by exact_mod_cast (by omega : 1 < p)))
      (degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < p))))
  have hmonic : (awayPoly t p).Monic := by
    rw [awayPoly, sub_sub]
    exact monic_X_pow_sub hlt
  have hchar' : (p : Localization.Away t) = 0 := by
    rw [← map_natCast (algebraMap A (Localization.Away t)), hchar, map_zero]
  have hsep : (awayPoly t p).Separable := by
    rw [separable_def', show derivative (awayPoly t p) = -1 by
      simp [awayPoly, derivative_X_pow, hchar']]
    exact ⟨0, -1, by ring⟩
  have := Polynomial.Monic.isStandardEtale_adjoinRoot hmonic hsep
  infer_instance

/-- In characteristic `p ≥ 2`, the restriction to `D(t)` of `Spec S → Spec A` is finite étale. -/
private theorem isFinite_and_etale (hp : 2 ≤ p) (hchar : (p : A) = 0) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (Model t p))) ∣_
        PrimeSpectrum.basicOpen t) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap A (Model t p))) ∣_
        PrimeSpectrum.basicOpen t) := by
  have := (monic_model t (by omega : 1 ≤ p)).finite_adjoinRoot
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (Model t p)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨e, he, -⟩ := exists_ringEquiv_awayPoly (t := t) hp
  have := etale_awayPoly (t := t) hp hchar
  have key : Etale (Spec.map (CommRingCat.ofHom
      (Localization.awayMap (CommRingCat.ofHom (algebraMap A (Model t p))).hom t))) := by
    refine HasRingHomProperty.Spec_iff.mpr ?_
    rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, ← he]
    exact RingHom.Etale.respectsIso.1 _ e (RingHom.etale_algebraMap.mpr inferInstance)
  refine ⟨?_, ?_⟩
  · -- Finiteness is local on the target, so it passes to the restriction over `D(t)`.
    have h {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) : IsFinite (f ∣_ U) :=
      inferInstance
    exact h _ _
  · -- The restriction is `Spec` of the localized map, up to isomorphisms of source and target.
    let e' := SpecMapRestrictBasicOpenIso (CommRingCat.ofHom (algebraMap A (Model t p))) t
    have := Arrow.iso_w' e'.symm
    simp only [Iso.symm_hom, Iso.symm_inv] at this
    rw [this]
    infer_instance

end Localization

section Ramification

open TauCeti.AlgebraicGeometry

variable {A : Type u} [CommRing A] {t : A} {p : ℕ}

/-- At a codimension-one point `ξ ∉ D(t)` and a point `y` of the restricted model whose image
generizes `ξ`, the residue field `κ(y)` is generated over the fraction field of the discrete
valuation ring `𝒪_{Spec A, ξ}` by a root of the Eisenstein polynomial `u ^ p + t u ^ (p - 1) - t`
of degree `p`. So if `p = 0` in `A`, then `κ(y)` is not tamely ramified with respect to
`𝒪_{Spec A, ξ}`. -/
private theorem not_isTamelyRamifiedWRT [IsNoetherianRing A] (ht : t ∈ nonZeroDivisors A)
    [IsReduced (A ⧸ Ideal.span {t})] (hp : 2 ≤ p) (hchar : (p : A) = 0)
    {ρ : Spec (.of (Model t p)) ⟶ Spec (.of A)}
    (hρ : ρ = Spec.map (CommRingCat.ofHom (algebraMap A (Model t p))))
    {U : (Spec (.of A)).Opens} (hU : U = PrimeSpectrum.basicOpen t)
    (ξ : CodimensionOnePoint (Spec (.of A))) (hξ : (ξ : Spec (.of A)) ∉ U) (y : (ρ ⁻¹ᵁ U).toScheme)
    (sp : (ρ ∣_ U ≫ U.ι) y ⤳ ξ) :
    letI := ((Spec (.of A)).presheaf.stalkSpecializes sp ≫ (Spec (.of A)).residue _ ≫
      (ρ ∣_ U ≫ U.ι).residueFieldMap y).hom.toAlgebra
    ¬ TauCeti.Algebra.IsTamelyRamifiedWRT ((Spec (.of A)).presheaf.stalk ξ)
        ((ρ ⁻¹ᵁ U).toScheme.residueField y) := by
  subst hρ hU
  let S := Spec (.of A)
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap A (Model t p)))
  let U : S.Opens := PrimeSpectrum.basicOpen t
  let q := (ρ ∣_ U) ≫ U.ι
  let g := (ρ ⁻¹ᵁ U).ι
  have hq : g ≫ ρ = q := (morphismRestrict_ι ρ U).symm
  -- The reduced divisor makes its codimension-one local ring a DVR, with uniformizer `t`.
  let R := S.presheaf.stalk ξ
  let : Algebra A R := StructureSheaf.stalkAlgebra A ξ.val
  have : (ξ : Spec (.of A)).asIdeal.IsPrime := ξ.val.isPrime
  have : IsLocalization.AtPrime R ξ.val.asIdeal := StructureSheaf.IsLocalization.to_stalk A ξ.val
  have hmin := ξ.mem_minimalPrimes_of_notMem_basicOpen ht hξ
  have : IsRegularLocalRing R := isRegularLocalRing_of_mem_minimalPrimes R ht hmin
  have : IsDiscreteValuationRing R := CodimensionOnePoint.isDiscreteValuationRing_stalk ξ
  have hϖ := irreducible_algebraMap_of_mem_minimalPrimes R ht hmin
  -- Specialization gives the fraction field `K` of `R` and its extension to `L`.
  let K := S.residueField (q y)
  let L := (ρ ⁻¹ᵁ U : Scheme).residueField y
  let : Algebra R K := (S.presheaf.stalkSpecializes sp ≫ S.residue _).hom.toAlgebra
  let : Algebra K L := (q.residueFieldMap y).hom.toAlgebra
  let : Algebra R L :=
    (S.presheaf.stalkSpecializes sp ≫ S.residue _ ≫ q.residueFieldMap y).hom.toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ ↦ by
    simp only [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply]
  have hne : q y ≠ ξ := fun eq ↦ hξ (eq ▸ ((ρ ∣_ U) y).property)
  have : IsFractionRing R K := Scheme.isFractionRing_residueField_of_specializes sp hne
  let φ := ((Scheme.ΓSpecIso _).inv ≫ (Spec _).Γevaluation (g y) ≫ g.residueFieldMap y).hom
  set α := φ (AdjoinRoot.root (X ^ p + C t * X ^ (p - 1) - C t))
  -- The image of `t` in `L` is the image of the uniformizer.
  have ht' : φ (algebraMap A _ t) = algebraMap R L (algebraMap A R t) := by
    have hnat : φ (algebraMap A _ t) = q.residueFieldMap y
        (((Scheme.ΓSpecIso (.of A)).inv ≫ S.Γevaluation (q y)) t) :=
      congr($(g.Γevaluation_naturality_of_Spec _ hq y).hom t)
    rw [Scheme.Spec.Γevaluation_eq_toStalk_stalkSpecializes (.of A) sp] at hnat
    have hstalk : algebraMap A R t = StructureSheaf.toStalk A ξ.val t :=
      StructureSheaf.stalkAlgebra_map A ξ.val t
    -- The stalk maps use both scheme and structure-sheaf carriers, matched by using!.
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.comp_apply, hstalk] using! hnat
  -- So `α` is a root of the Eisenstein polynomial, and it generates `L` over `K`.
  set ϖ := algebraMap A R t
  have hroot : aeval α (X ^ p + C ϖ * X ^ (p - 1) - C ϖ) = 0 := by
    have hS := AdjoinRoot.eval₂_root (X ^ p + C t * X ^ (p - 1) - C t)
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C] at hS
    have := congrArg φ hS
    rw [map_sub, map_add, map_mul, map_pow, map_pow, map_zero, ← AdjoinRoot.algebraMap_eq,
      ht'] at this
    simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C] using this
  have hgen : K⟮α⟯ = ⊤ := by
    simpa only [Set.image_singleton] using
      g.adjoin_residueField_eq_top_of_isIso_residueFieldMap hq y
        (AdjoinRoot.adjoinRoot_eq_top (f := X ^ p + C t * X ^ (p - 1) - C t))
  exact not_isTamelyRamifiedWRT_of_aeval_eq_zero hϖ hp
    (by rw [← map_natCast (algebraMap A R), hchar, map_zero]) hroot hgen

/-- If `t` is a nonunit nonzerodivisor of a Noetherian ring `A` with `A ⧸ (t)` reduced, and
`p ≥ 2` vanishes in `A`, then the restriction to `D(t)` of `Spec S → Spec A` is not tamely ramified
over `Spec A` in codimension one. -/
private theorem not_isTamelyRamifiedInCodimOne [IsNoetherianRing A] (ht : t ∈ nonZeroDivisors A)
    (htu : ¬IsUnit t) [IsReduced (A ⧸ Ideal.span {t})] (hp : 2 ≤ p) (hchar : (p : A) = 0) :
    ¬ (Spec.map (CommRingCat.ofHom (algebraMap A (Model t p))) ∣_
      PrimeSpectrum.basicOpen t).IsTamelyRamifiedInCodimOne := by
  intro h
  replace h := (Scheme.Hom.isTamelyRamifiedInCodimOne_def _).mp h
  -- A minimal prime `𝔪` of `(t)` is a codimension-one point outside `D(t)`.
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp fun _ ↦ htu (isUnit_of_subsingleton t)
  obtain ⟨𝔪, h𝔪⟩ := (Ideal.span {t}).nonempty_minimalPrimes
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have : 𝔪.IsPrime := h𝔪.1.1
  let ξ := CodimensionOnePoint.ofMemMinimalPrimes ht h𝔪
  have hξ := CodimensionOnePoint.ofMemMinimalPrimes_notMem_basicOpen ht h𝔪
  -- A minimal prime `𝔭 ⊆ 𝔪` of `A` avoids the nonzerodivisor `t`, so lies in `D(t)`.
  obtain ⟨𝔭, h𝔭, h𝔭𝔪⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ 𝔪)
  have h𝔭p : 𝔭.IsPrime := h𝔭.1.1
  have ht𝔭 : t ∉ 𝔭 := fun ht𝔭 ↦
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔭) ht𝔭 ht
  -- The model is integral and injective, so some point of it lies over `𝔭`.
  have hmonic := monic_model t (by omega : 1 ≤ p)
  have := AdjoinRoot.isIntegral_of_monic hmonic
  have := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos hmonic
    (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_model t (by omega : 1 ≤ p)]; omega))
  obtain ⟨y, hy⟩ := Algebra.IsIntegral.comap_surjective A (Model t p) ⟨𝔭, h𝔭p⟩
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap A (Model t p)))
  let U : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen t
  -- `Spec.map_apply` is applied as a term: `rw` cannot find it, as `y` is typed as a prime.
  have hρy : ρ y = ⟨𝔭, h𝔭p⟩ := (Spec.map_apply
    (CommRingCat.ofHom (algebraMap A (Model t p))) y).trans hy
  have hyU : ρ y ∈ U := by
    rw [hρy]
    exact ht𝔭
  have hgy : ((ρ ⁻¹ᵁ U).ι ≫ ρ) ⟨y, hyU⟩ = ⟨𝔭, h𝔭p⟩ := (Scheme.Hom.comp_apply _ _ _).trans hρy
  have sp : (ρ ∣_ U ≫ U.ι) ⟨y, hyU⟩ ⤳ (ξ : Spec (.of A)) := by
    rw [morphismRestrict_ι, hgy]
    exact (PrimeSpectrum.le_iff_specializes _ _).mp <| (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp <|
      (CodimensionOnePoint.asIdeal_ofMemMinimalPrimes ht h𝔪).symm ▸ h𝔭𝔪
  exact not_isTamelyRamifiedWRT ht hp hchar rfl rfl ξ hξ ⟨y, hyU⟩ sp (h ξ hξ _ sp)

end Ramification

/-- Over a field `k` of characteristic `p`, the cover of `D(t) ⊆ 𝔸¹_k` given by
`u ^ p + t u ^ (p - 1) - t = 0` is finite étale, it is `y ^ p - y = 1 / t` with `u y = 1`, and it is
not tamely ramified over `𝔸¹_k` in codimension one. -/
private theorem artinSchreier_wild (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    (IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k[X] (Model (X : k[X]) p))) ∣_
        PrimeSpectrum.basicOpen X) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap k[X] (Model (X : k[X]) p))) ∣_
        PrimeSpectrum.basicOpen X)) ∧
    (∃ e : AdjoinRoot (awayPoly (X : k[X]) p) ≃+*
        Localization.Away (algebraMap k[X] (Model (X : k[X]) p) X),
      e.toRingHom.comp (AdjoinRoot.of _) =
          Localization.awayMap (algebraMap k[X] (Model (X : k[X]) p)) X ∧
        algebraMap (Model (X : k[X]) p) _ (AdjoinRoot.root _) * e (AdjoinRoot.root _) = 1) ∧
    ¬ (Spec.map (CommRingCat.ofHom (algebraMap k[X] (Model (X : k[X]) p))) ∣_
        PrimeSpectrum.basicOpen X).IsTamelyRamifiedInCodimOne := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hchar : (p : k[X]) = 0 := by
    rw [← map_natCast (algebraMap k k[X]), CharP.cast_eq_zero, map_zero]
  -- `(t)` is the kernel of `constantCoeff : k[t] → k`, so `k[t] ⧸ (t) ≅ k` is reduced.
  have : IsReduced (k[X] ⧸ Ideal.span {(X : k[X])}) := by
    rw [← Ideal.isRadical_iff_quotient_reduced, ← ker_constantCoeff]
    exact (RingHom.ker_isRadical_iff_reduced_of_surjective
      (constantCoeff_surjective (R := k))).mpr inferInstance
  exact ⟨isFinite_and_etale hp hchar, exists_ringEquiv_awayPoly hp,
    not_isTamelyRamifiedInCodimOne X_mem_nonZeroDivisors not_isUnit_X hp hchar⟩

/-- *test_artin_schreier_wild*: over `𝔽_p[t]`, the Artin–Schreier equation `y ^ p - y = 1 / t`
defines a finite étale cover of `D(t)` that is not tamely ramified over `𝔸¹_{𝔽_p}` in codimension
one, at `t = 0`. The cover is the restriction to `D(t)` of `Spec S → Spec 𝔽_p[t]` for the integral
model `S = 𝔽_p[t][u] / (u ^ p + t u ^ (p - 1) - t)`, where `u = 1 / y`: after inverting `t`, the
ring `S[1 / t]` is `𝔽_p[t, 1 / t][y] / (y ^ p - y - 1 / t)`, by an isomorphism over `𝔽_p[t, 1 / t]`
under which `u y = 1`. -/
theorem test_artin_schreier_wild (p : ℕ) [Fact p.Prime] :
    (IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X]
        (AdjoinRoot (X ^ p + C X * X ^ (p - 1) - C X : (ZMod p)[X][X])))) ∣_
        PrimeSpectrum.basicOpen X) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X]
        (AdjoinRoot (X ^ p + C X * X ^ (p - 1) - C X : (ZMod p)[X][X])))) ∣_
        PrimeSpectrum.basicOpen X)) ∧
    (∃ e : AdjoinRoot (X ^ p - X - C (IsLocalization.Away.invSelf (X : (ZMod p)[X])) :
          (Localization.Away (X : (ZMod p)[X]))[X]) ≃+*
        Localization.Away (algebraMap (ZMod p)[X]
          (AdjoinRoot (X ^ p + C X * X ^ (p - 1) - C X : (ZMod p)[X][X])) X),
      e.toRingHom.comp (AdjoinRoot.of _) = Localization.awayMap (algebraMap (ZMod p)[X]
          (AdjoinRoot (X ^ p + C X * X ^ (p - 1) - C X : (ZMod p)[X][X]))) X ∧
        algebraMap (AdjoinRoot (X ^ p + C X * X ^ (p - 1) - C X : (ZMod p)[X][X])) _
          (AdjoinRoot.root _) * e (AdjoinRoot.root _) = 1) ∧
    ¬ (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X]
        (AdjoinRoot (X ^ p + C X * X ^ (p - 1) - C X : (ZMod p)[X][X])))) ∣_
        PrimeSpectrum.basicOpen X).IsTamelyRamifiedInCodimOne :=
  artinSchreier_wild (ZMod p) p

end TauCeti.Examples.CodimensionOne
