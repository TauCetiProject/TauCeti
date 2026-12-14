/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Ramification

import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.AdjoinRoot
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Eisenstein
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.Localization.Away.Basic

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
degree `p` (`TauCeti.AlgebraicGeometry.residueField_adjoinRoot_induction`). The integral closure
of `k[t]_(t)` in it is a discrete valuation ring with ramification index `p`, and `p` vanishes in
the residue field `k` of `k[t]_(t)`: the cover is wildly ramified along `t = 0`
(`Polynomial.IsEisensteinAt.isTamelyRamifiedWRT_iff`). This residue-field computation follows the
one for standard tame covers in
`TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.StandardTameCover`, with the Eisenstein
polynomial `u ^ p + t u ^ (p - 1) - t` in place of `X ^ e - f`.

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
  have hq : q + 2 - 2 = q := by omega
  set T := i (algebraMap A _ t)
  set c := i (IsLocalization.Away.invSelf t)
  have hc : T * c = 1 := TauCeti.Localization.map_algebraMap_mul_map_invSelf t i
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
  have hy : y = u ^ q * (u + T) * c := by simp only [y, T, c, hq]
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
  have hq : q + 2 - 1 = q + 1 := by omega
  set T := algebraMap A (AdjoinRoot (awayPoly t (q + 2))) t
  set c := AdjoinRoot.of (awayPoly t (q + 2)) (IsLocalization.Away.invSelf t)
  have hc : T * c = 1 := by
    rw [show T = AdjoinRoot.of _ (algebraMap A (Localization.Away t) t) from
      IsScalarTower.algebraMap_apply A (Localization.Away t) _ t]
    exact TauCeti.Localization.map_algebraMap_mul_map_invSelf t _
  have hh : y ^ (q + 2) - y - c = 0 := by
    simpa [awayPoly, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] using
      AdjoinRoot.eval₂_root (awayPoly t (q + 2))
  have hu : u = T * (y ^ (q + 1) - 1) := by simp only [u, T, hq]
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
  have hq₁ : q + 2 - 1 = q + 1 := by omega
  have hq₂ : q + 2 - 2 = q := by omega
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
  have hc : T * c = 1 := TauCeti.Localization.map_algebraMap_mul_map_invSelf t i
  have hc' : T' * c' = 1 := hT' ▸ TauCeti.Localization.map_algebraMap_mul_map_invSelf t _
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
        show y ^ (q + 2 - 1) = y ^ (q + 1) from congrArg (y ^ ·) hq₁]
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
      rw [hq₂, hq₁]
      rw [hq₁] at hyu'
      linear_combination (-((T' * (y' ^ (q + 1) - 1)) ^ q * (T' * (y' ^ (q + 1) - 1) + T') * c')) *
        hyu' + y' * (c' * hg' + hc')
  refine ⟨RingEquiv.ofRingHom ψ φ h₁ h₂, AdjoinRoot.lift_comp_of hy, ?_⟩
  exact (congrArg (u * ·) (AdjoinRoot.lift_root hy)).trans hyu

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
  -- `A[1 / t][y] / (y ^ p - y - 1 / t)` is étale over `A[1 / t]`, as `p = 0` there.
  have := isStandardEtale_adjoinRoot_X_pow_sub_X_sub_C (by omega : 1 < p)
    (by rw [← map_natCast (algebraMap A (Localization.Away t)), hchar, map_zero])
    (IsLocalization.Away.invSelf t)
  have key : Etale (Spec.map (CommRingCat.ofHom
      (Localization.awayMap (CommRingCat.ofHom (algebraMap A (Model t p))).hom t))) := by
    refine HasRingHomProperty.Spec_iff.mpr ?_
    rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, ← he]
    exact RingHom.Etale.respectsIso.1 _ e (RingHom.etale_algebraMap.mpr inferInstance)
  refine ⟨?_, ?_⟩
  · -- Finiteness is local on the target, so it passes to the restriction over `D(t)`. Instance
    -- search alone fails here: `PrimeSpectrum.basicOpen t` is typed as an open of
    -- `PrimeSpectrum A`, not of `Spec A`, and these agree only up to unfolding. So the instance
    -- is stated for an arbitrary open `U` first, and `exact` matches `U` by unification.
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

/-- If `t` is a nonunit nonzerodivisor of a Noetherian ring `A` with `A ⧸ (t)` reduced, and
`p ≥ 2` vanishes in `A`, then the restriction to `D(t)` of `Spec S → Spec A` is not tamely ramified
over `Spec A` in codimension one. -/
private theorem not_isTamelyRamifiedInCodimOne [IsNoetherianRing A] (ht : t ∈ nonZeroDivisors A)
    (htu : ¬IsUnit t) [IsReduced (A ⧸ Ideal.span {t})] (hp : 2 ≤ p) (hchar : (p : A) = 0) :
    ¬ (Spec.map (CommRingCat.ofHom (algebraMap A (Model t p))) ∣_
      PrimeSpectrum.basicOpen t).IsTamelyRamifiedInCodimOne := by
  intro h
  replace h := (Scheme.Hom.isTamelyRamifiedInCodimOne_def _).mp h
  -- The model is integral and injective, so some point `y` of it over `D(t)` specializes to a
  -- codimension-one point `ξ ∉ D(t)`.
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp fun _ ↦ htu (isUnit_of_subsingleton t)
  have hmonic := monic_model t (by omega : 1 ≤ p)
  have := AdjoinRoot.isIntegral_of_monic hmonic
  have := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos hmonic
    (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_model t (by omega : 1 ≤ p)]; omega))
  obtain ⟨ξ, hξ, y, sp⟩ := exists_specializes_of_notMem_basicOpen (B := Model t p) ht htu rfl rfl
  -- There `κ(y)` is generated over the fraction field of `𝒪_{Spec A, ξ}` by a root of the
  -- Eisenstein polynomial `u ^ p + t u ^ (p - 1) - t`, whose degree `p` vanishes in `A`.
  refine absurd (h ξ hξ y sp) (residueField_adjoinRoot_induction ht
    (fun R L _ _ _ _ ↦ ¬ TauCeti.Algebra.IsTamelyRamifiedWRT R L)
    (fun R K L _ _ _ _ _ _ _ _ _ _ _ α hϖ hroot hgen ↦ ?_) rfl rfl ξ hξ y sp)
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C] at hroot
  rw [(isEisensteinAt_of_irreducible hϖ hp).isTamelyRamifiedWRT_iff hroot hgen,
    natDegree_model _ (by omega), ← map_natCast (Ideal.Quotient.mk _),
    ← map_natCast (algebraMap A R), hchar, map_zero, map_zero]
  exact not_isUnit_zero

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
