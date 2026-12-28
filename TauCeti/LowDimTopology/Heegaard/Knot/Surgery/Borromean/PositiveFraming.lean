/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Borromean.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# The homology of the surgery cone of the Borromean knots, for positive framings

Let `B_g ⊆ #²ᵍ (S¹ × S²)` be the Borromean knot of genus `g`, whose `n`-surgery is the circle bundle
of Euler number `n` over a surface of genus `g`. This file computes the homology of its completed
surgery mapping cone (`TauCeti.borromeanSurgeryConeMap`) for every `n > 0` and every genus,
including the `U`-torsion. For negative framings, `𝔻` is injective and the homology of the cone is
the cokernel of `𝔻`. For positive framings both the kernel and the cokernel contribute:

* the kernel of `𝔻` is free of rank `n * 4 ^ g`: an element of the kernel is determined by its
  coordinates `a_{t, S}` with `-n < 2 t ≤ n`, and these are arbitrary
  (`TauCeti.borromeanSurgeryConeMapKerEquivOfPos`);
* the image of `𝔻` consists of the families `b` for which `U ^ e(t, S)` divides `b_{t, S}`, where
  `e(t, S) = max(A(S) - max(t, n - t), 0)`
  (`TauCeti.mem_range_borromeanSurgeryConeMap_iff_of_pos`), so the cokernel is the product of the
  modules `R⟦U⟧ ⧸ (U ^ e(t, S))`
  (`TauCeti.borromeanSurgeryConeMapQuotientRangeEquivOfPos`).

The homology of the cone is the product of the two
(`TauCeti.borromeanSurgeryConeMapHomologyEquivOfPos`). It has rank `n * 4 ^ g`
(`TauCeti.finrank_homology_mappingCone_borromeanSurgeryConeMap_of_pos`), and the torsion vanishes
exactly when `2 g ≤ n + 1` (`TauCeti.borromeanSurgeryConeMap_surjective_iff_of_pos`).

These statements hold over any commutative ring `R`, but `𝔻` is the surgery cone of the circle
bundle only for `R = 𝔽₂` (see `TauCeti.borromeanSurgeryConeMap`), and only then do they concern its
Heegaard Floer homology. The integer surgery formula itself is not formalized here.

**The argument.** The coordinate of `𝔻 a` at `(t, S)` is

`U ^ max(A(S) - t, 0) a_{t, S} + U ^ max(t - n + A(S), 0) a_{t - n, S*}`,

and `U ^ e(t, S)` is the smaller of the two powers of `U`. It is the first one if `2 t > n`, and the
second one if `2 t ≤ n`. So after division by `U ^ e(t, S)`, one of the two coordinates of `a` has
coefficient `1`: it is `a_{t, S}` in the first case, and `a_{t - n, S*}`, where `2 (t - n) ≤ -n`, in
the second. In this way the equations correspond to the coordinates of `a` outside the range
`-n < 2 t ≤ n`: each of these is given by one equation in terms of a coordinate which is in the
range or closer to it. Hence the equations `(𝔻 a)_{t, S} = U ^ e(t, S) y_{t, S}` have, for every
`y`, exactly one solution with prescribed coordinates in the range.

## Main definitions

* `TauCeti.borromeanSurgeryConeMapKerEquivOfPos`: the kernel of `𝔻` is free on the pairs `(t, S)`
  with `-n < 2 t ≤ n`.
* `TauCeti.borromeanSurgeryConeMapQuotientRangeEquivOfPos`: the cokernel of `𝔻`.
* `TauCeti.borromeanSurgeryConeMapHomologyEquivOfPos`: the homology of the cone.

## Main results

* `TauCeti.mem_range_borromeanSurgeryConeMap_iff_of_pos`: the image of `𝔻` is given by divisibility
  by powers of `U`.
* `TauCeti.borromeanSurgeryConeMap_surjective_iff_of_pos`: `𝔻` is onto exactly when `2 g ≤ n + 1`.
* `TauCeti.finrank_homology_mappingCone_borromeanSurgeryConeMap_of_pos`: the homology has rank
  `n * 4 ^ g`.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 5.2 (the
  Heegaard Floer homology of circle bundles over surfaces).
-/

public section

open LinearMap PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℤ}

/-! ### Solving the equations -/

/-- For `2 t > n`, the coordinate of `𝔻 a` at `(t, S)` is `U ^ e(t, S)` times a combination in which
`a_{t, S}` has coefficient `1`. -/
private theorem borromeanSurgeryConeMap_apply_of_lt (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) {t : ℤ}
    (ht : n < 2 * t) (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMap R ι n a t S =
      X ^ (borromeanAlexander S - max t (n - t)).toNat *
        (a t S + X ^ ((t - n + borromeanAlexander S).toNat - (borromeanAlexander S - t).toNat) *
          a (t - n) (borromeanFlip S)) := by
  rw [borromeanSurgeryConeMap_apply, max_eq_left (by omega), mul_add, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (by omega)]

/-- For `2 t ≤ n`, the coordinate of `𝔻 a` at `(t, S)` is `U ^ e(t, S)` times a combination in which
`a_{t - n, S*}` has coefficient `1`. -/
private theorem borromeanSurgeryConeMap_apply_of_le (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) {t : ℤ}
    (ht : 2 * t ≤ n) (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMap R ι n a t S =
      X ^ (borromeanAlexander S - max t (n - t)).toNat *
        (a (t - n) (borromeanFlip S) +
          X ^ ((borromeanAlexander S - t).toNat - (t - n + borromeanAlexander S).toNat) *
            a t S) := by
  rw [borromeanSurgeryConeMap_apply, max_eq_right (by omega), mul_add, ← mul_assoc, ← pow_add,
    show borromeanAlexander S - (n - t) = t - n + borromeanAlexander S by ring,
    Nat.add_sub_cancel' (by omega), add_comm]

/-- The solution `a` of the equations `(𝔻 a)_{t, S} = U ^ e(t, S) y_{t, S}` with the coordinates
`z_{t, S}` for `-n < 2 t ≤ n`, by recursion on the distance of `t` to this range. -/
private noncomputable def coneSolution (hn : 0 < n) (z y : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : ℤ)
    (S : Finset (ι ⊕ ι)) : R⟦X⟧ :=
  if n < 2 * t then
    y t S - X ^ ((t - n + borromeanAlexander S).toNat - (borromeanAlexander S - t).toNat) *
      coneSolution hn z y (t - n) (borromeanFlip S)
  else if 2 * t ≤ -n then
    y (t + n) (borromeanFlip S) -
      X ^ ((borromeanAlexander (borromeanFlip S) - (t + n)).toNat -
          (t + borromeanAlexander (borromeanFlip S)).toNat) *
        coneSolution hn z y (t + n) (borromeanFlip S)
  else z t S
termination_by (4 * t - 1).natAbs
decreasing_by all_goals omega

/-- For every `y`, the equations `(𝔻 a)_{t, S} = U ^ e(t, S) y_{t, S}` have a solution with
prescribed coordinates for `-n < 2 t ≤ n`. -/
private theorem exists_borromeanSurgeryConeMap_eq (hn : 0 < n)
    (z y : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) :
    ∃ a, (∀ t S, -n < 2 * t → 2 * t ≤ n → a t S = z t S) ∧
      ∀ t S, borromeanSurgeryConeMap R ι n a t S =
        X ^ (borromeanAlexander S - max t (n - t)).toNat * y t S := by
  refine ⟨coneSolution hn z y, fun t S h₁ h₂ => ?_, fun t S => ?_⟩
  · rw [coneSolution, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rcases lt_or_ge n (2 * t) with ht | ht
    · rw [borromeanSurgeryConeMap_apply_of_lt _ ht, coneSolution, ite_eq_left ht, sub_add_cancel]
    · rw [borromeanSurgeryConeMap_apply_of_le _ ht, coneSolution, ite_eq_right (by omega),
        ite_eq_left (by omega), sub_add_cancel, borromeanFlip_borromeanFlip, sub_add_cancel]

/-- An element of the kernel of `𝔻` whose coordinates vanish for `-n < 2 t ≤ n` is zero. -/
private theorem eq_zero_of_borromeanSurgeryConeMap_eq_zero (hn : 0 < n)
    {a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧} (ha : borromeanSurgeryConeMap R ι n a = 0)
    (h0 : ∀ t S, -n < 2 * t → 2 * t ≤ n → a t S = 0) : a = 0 := by
  have h (t : ℤ) (S : Finset (ι ⊕ ι)) : borromeanSurgeryConeMap R ι n a t S = 0 :=
    congrFun (congrFun ha t) S
  suffices ∀ (N : ℕ) (t : ℤ) (S : Finset (ι ⊕ ι)), (4 * t - 1).natAbs = N → a t S = 0 from
    funext fun t => funext fun S => this _ t S rfl
  intro N
  induction N using Nat.strong_induction_on with | _ N ih
  intro t S hN
  by_cases h₁ : n < 2 * t
  · have h' := h t S
    rw [borromeanSurgeryConeMap_apply_of_lt a h₁, ih _ (by omega) (t - n) _ rfl, mul_zero,
      add_zero] at h'
    exact X_pow_mul_cancel (h'.trans (mul_zero _).symm)
  by_cases h₂ : 2 * t ≤ -n
  · have h' := h (t + n) (borromeanFlip S)
    rw [borromeanSurgeryConeMap_apply_of_le a (by omega), ih _ (by omega) (t + n) _ rfl, mul_zero,
      add_zero, add_sub_cancel_right, borromeanFlip_borromeanFlip] at h'
    exact X_pow_mul_cancel (h'.trans (mul_zero _).symm)
  · exact h0 t S (by omega) (by omega)

/-! ### The image and the cokernel -/

/-- **The image of the map `𝔻` of the completed `n`-surgery cone of the Borromean knot**, for
`n > 0`, consists of the families whose coordinate at `(t, S)` is divisible by
`U ^ max(A(S) - max(t, n - t), 0)`. -/
theorem mem_range_borromeanSurgeryConeMap_iff_of_pos (hn : 0 < n) {b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧} :
    b ∈ range (borromeanSurgeryConeMap R ι n) ↔
      ∀ t S, (X : R⟦X⟧) ^ (borromeanAlexander S - max t (n - t)).toNat ∣ b t S := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, rfl⟩ t S
    rcases lt_or_ge n (2 * t) with ht | ht
    · exact ⟨_, borromeanSurgeryConeMap_apply_of_lt a ht S⟩
    · exact ⟨_, borromeanSurgeryConeMap_apply_of_le a ht S⟩
  · choose y hy using h
    obtain ⟨a, -, ha⟩ := exists_borromeanSurgeryConeMap_eq hn 0 y
    exact ⟨a, funext fun t => funext fun S => (ha t S).trans (hy t S).symm⟩

/-- **The map `𝔻` of the completed `n`-surgery cone of the Borromean knot of genus `g` is onto**,
for `n > 0`, exactly when `2 g ≤ n + 1`. So this is when the homology of the cone has no
`U`-torsion. -/
theorem borromeanSurgeryConeMap_surjective_iff_of_pos [Nontrivial R] (hn : 0 < n) :
    Function.Surjective (borromeanSurgeryConeMap R ι n) ↔ 2 * (Fintype.card ι : ℤ) ≤ n + 1 := by
  rw [← range_eq_top, Submodule.eq_top_iff']
  simp only [mem_range_borromeanSurgeryConeMap_iff_of_pos hn]
  refine ⟨fun h => ?_, fun h b t S => ?_⟩
  · -- Otherwise `e(t, S)` is positive for the top monomial and `t = ⌊(n + 1) / 2⌋`.
    by_contra! hg
    have hA : borromeanAlexander (Finset.univ : Finset (ι ⊕ ι)) = Fintype.card ι := by
      rw [borromeanAlexander_def, Finset.card_univ, Fintype.card_sum]
      push_cast
      ring
    have hX := (dvd_pow_self (X : R⟦X⟧) (by rw [hA]; omega)).trans
      (h (fun _ _ => 1) ((n + 1) / 2) Finset.univ)
    simpa using X_dvd_iff.1 hX
  · have := borromeanAlexander_le_card S
    rw [show (borromeanAlexander S - max t (n - t)).toNat = 0 by omega, pow_zero]
    exact one_dvd _

/-- The map sending a family to the classes of its coordinates `b_{t, S}` modulo
`U ^ e(t, S)`. -/
private noncomputable def coordinateClasses (R ι : Type*) [CommRing R] [Fintype ι] (n : ℤ) :
    (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] (t : ℤ) → (S : Finset (ι ⊕ ι)) →
      R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - max t (n - t)).toNat} :=
  LinearMap.pi fun t => LinearMap.pi fun S =>
    Submodule.mkQ (Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - max t (n - t)).toNat}) ∘ₗ
      LinearMap.proj S ∘ₗ LinearMap.proj t

omit [DecidableEq ι] in
private theorem coordinateClasses_apply (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : ℤ)
    (S : Finset (ι ⊕ ι)) :
    coordinateClasses R ι n b t S = Ideal.Quotient.mk _ (b t S) :=
  (rfl)

omit [DecidableEq ι] in
private theorem coordinateClasses_surjective :
    Function.Surjective (coordinateClasses R ι n) := fun c => by
  choose b hb using fun t S => Ideal.Quotient.mk_surjective (c t S)
  exact ⟨b, funext fun t => funext fun S => (coordinateClasses_apply b t S).trans (hb t S)⟩

private theorem range_borromeanSurgeryConeMap_eq_ker (hn : 0 < n) :
    range (borromeanSurgeryConeMap R ι n) = ker (coordinateClasses R ι n) := by
  ext b
  simp only [mem_range_borromeanSurgeryConeMap_iff_of_pos hn, mem_ker, funext_iff,
    coordinateClasses_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

variable (R ι) in
/-- **The cokernel of the map `𝔻` of the completed `n`-surgery cone of the Borromean knot**, for
`n > 0`, is the product over all `(t, S)` of the modules
`R⟦U⟧ ⧸ (U ^ max(A(S) - max(t, n - t), 0))`, the class of a family going to the classes of its
coordinates. The factors with `A(S) ≤ max(t, n - t)` vanish, so only finitely many do not. -/
noncomputable def borromeanSurgeryConeMapQuotientRangeEquivOfPos (hn : 0 < n) :
    ((ℤ → Finset (ι ⊕ ι) → R⟦X⟧) ⧸ range (borromeanSurgeryConeMap R ι n)) ≃ₗ[R⟦X⟧]
      ((t : ℤ) → (S : Finset (ι ⊕ ι)) →
        R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - max t (n - t)).toNat}) :=
  Submodule.quotEquivOfEq _ _ (range_borromeanSurgeryConeMap_eq_ker hn) ≪≫ₗ
    (coordinateClasses R ι n).quotKerEquivOfSurjective coordinateClasses_surjective

@[simp]
theorem borromeanSurgeryConeMapQuotientRangeEquivOfPos_mk (hn : 0 < n)
    (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) (t : ℤ) (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMapQuotientRangeEquivOfPos R ι hn (Submodule.Quotient.mk b) t S =
      Ideal.Quotient.mk _ (b t S) := by
  rw [borromeanSurgeryConeMapQuotientRangeEquivOfPos, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, quotKerEquivOfSurjective_apply_mk, coordinateClasses_apply]

/-- The family of the classes of `b_{t, S}` corresponds to the class of `b` in the cokernel. -/
@[simp]
theorem borromeanSurgeryConeMapQuotientRangeEquivOfPos_symm_mk (hn : 0 < n)
    (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) :
    (borromeanSurgeryConeMapQuotientRangeEquivOfPos R ι hn).symm
        (fun t S => Ideal.Quotient.mk _ (b t S)) = Submodule.Quotient.mk b := by
  rw [LinearEquiv.symm_apply_eq]
  exact funext fun t => funext fun S =>
    (borromeanSurgeryConeMapQuotientRangeEquivOfPos_mk hn b t S).symm

/-! ### The kernel -/

/-- The map reading the coordinates `a_{t, S}` with `-n < 2 t ≤ n` of an element of the kernel
of `𝔻`. -/
private noncomputable def centralCoordinates (R ι : Type*) [CommRing R] [Fintype ι]
    [DecidableEq ι] (n : ℤ) :
    ker (borromeanSurgeryConeMap R ι n) →ₗ[R⟦X⟧]
      Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι) → R⟦X⟧ :=
  LinearMap.pi fun i => LinearMap.proj i.2 ∘ₗ LinearMap.proj (i.1 : ℤ) ∘ₗ Submodule.subtype _

private theorem centralCoordinates_apply (a : ker (borromeanSurgeryConeMap R ι n))
    (i : Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι)) :
    centralCoordinates R ι n a i = (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) i.1 i.2 :=
  (rfl)

private theorem centralCoordinates_bijective (hn : 0 < n) :
    Function.Bijective (centralCoordinates R ι n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun c => ?_⟩
  · refine Subtype.ext
      (eq_zero_of_borromeanSurgeryConeMap_eq_zero hn a.property fun t S h₁ h₂ => ?_)
    exact congrFun ha (⟨t, Finset.mem_Ioc.2 (by omega)⟩, S)
  · obtain ⟨a, haz, ha⟩ := exists_borromeanSurgeryConeMap_eq hn
      (fun t S => if h : t ∈ Finset.Ioc (-n / 2) (n / 2) then c (⟨t, h⟩, S) else 0) 0
    have hker : a ∈ ker (borromeanSurgeryConeMap R ι n) :=
      mem_ker.2 (funext fun t => funext fun S => (ha t S).trans (mul_zero _))
    refine ⟨⟨a, hker⟩, funext fun i => ?_⟩
    obtain ⟨⟨t, ht⟩, S⟩ := i
    have ht' := Finset.mem_Ioc.1 ht
    rw [centralCoordinates_apply]
    exact (haz t S (by omega) (by omega)).trans (dite_eq_left ht)

variable (R ι) in
/-- **The kernel of the map `𝔻` of the completed `n`-surgery cone of the Borromean knot**, for
`n > 0`, is free on the pairs `(t, S)` with `-n < 2 t ≤ n`: an element `a` of the kernel is
determined by its coordinates `a_{t, S}` with `t` in this range, and these are arbitrary. The
integers `t` in this range represent the residues modulo `n`. -/
noncomputable def borromeanSurgeryConeMapKerEquivOfPos (hn : 0 < n) :
    ker (borromeanSurgeryConeMap R ι n) ≃ₗ[R⟦X⟧]
      (Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι) → R⟦X⟧) :=
  LinearEquiv.ofBijective _ (centralCoordinates_bijective hn)

@[simp]
theorem borromeanSurgeryConeMapKerEquivOfPos_apply (hn : 0 < n)
    (a : ker (borromeanSurgeryConeMap R ι n))
    (i : Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι)) :
    borromeanSurgeryConeMapKerEquivOfPos R ι hn a i = (a : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) i.1 i.2 :=
  (rfl)

/-- The element of the kernel of `𝔻` corresponding to `c` has the coordinates `c` in the range
`-n < 2 t ≤ n`. -/
@[simp]
theorem borromeanSurgeryConeMapKerEquivOfPos_symm_apply_coe (hn : 0 < n)
    (c : Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι) → R⟦X⟧)
    (i : Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι)) :
    ((borromeanSurgeryConeMapKerEquivOfPos R ι hn).symm c : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) i.1 i.2 =
      c i := by
  rw [← borromeanSurgeryConeMapKerEquivOfPos_apply hn, LinearEquiv.apply_symm_apply]

/-! ### The homology of the cone -/

variable (R ι) in
/-- **The homology of the completed `n`-surgery cone of the Borromean knot of genus `g`**, for
`n > 0`, is the product of a free `R⟦U⟧`-module, with one generator for each `(t, S)` with
`-n < 2 t ≤ n`, and of the torsion modules `R⟦U⟧ ⧸ (U ^ max(A(S) - max(t, n - t), 0))` over all
`(t, S)`. The first factor is the kernel of `𝔻` and the second one its cokernel. -/
noncomputable def borromeanSurgeryConeMapHomologyEquivOfPos (hn : 0 < n) :
    (mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
        (mappingCone_zero_zero_comp_self _) ≃ₗ[R⟦X⟧]
      (Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι) → R⟦X⟧) ×
        ((t : ℤ) → (S : Finset (ι ⊕ ι)) →
          R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (borromeanAlexander S - max t (n - t)).toNat}) :=
  mappingConeZeroZeroHomologyEquiv _ ≪≫ₗ
    (borromeanSurgeryConeMapKerEquivOfPos R ι hn).prodCongr
      (borromeanSurgeryConeMapQuotientRangeEquivOfPos R ι hn)

/-- The class of a cycle `(a, b)` of the cone goes to the coordinates of `a` in the range
`-n < 2 t ≤ n` and to the classes of the coordinates of `b`. -/
@[simp]
theorem borromeanSurgeryConeMapHomologyEquivOfPos_mk (hn : 0 < n)
    (z : ker (mappingCone 0 0 (borromeanSurgeryConeMap R ι n))) :
    borromeanSurgeryConeMapHomologyEquivOfPos R ι hn (Submodule.Quotient.mk z) =
      (fun i => (z : (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) × (ℤ → Finset (ι ⊕ ι) → R⟦X⟧)).1 i.1 i.2,
        fun t S => Ideal.Quotient.mk _
          ((z : (ℤ → Finset (ι ⊕ ι) → R⟦X⟧) × (ℤ → Finset (ι ⊕ ι) → R⟦X⟧)).2 t S)) := by
  rw [borromeanSurgeryConeMapHomologyEquivOfPos, LinearEquiv.trans_apply,
    mappingConeZeroZeroHomologyEquiv_mk, LinearEquiv.prodCongr_apply]
  ext <;> simp

/-- The coordinates `c` in the range `-n < 2 t ≤ n` and the classes of the coordinates of `b`
correspond to the class of the cycle `(a, b)`, where `a` is the element of the kernel of `𝔻` with
the coordinates `c` in this range. -/
@[simp]
theorem borromeanSurgeryConeMapHomologyEquivOfPos_symm_mk (hn : 0 < n)
    (c : Finset.Ioc (-n / 2) (n / 2) × Finset (ι ⊕ ι) → R⟦X⟧) (b : ℤ → Finset (ι ⊕ ι) → R⟦X⟧) :
    (borromeanSurgeryConeMapHomologyEquivOfPos R ι hn).symm
        (c, fun t S => Ideal.Quotient.mk _ (b t S)) =
      Submodule.Quotient.mk ⟨((borromeanSurgeryConeMapKerEquivOfPos R ι hn).symm c, b),
        mem_ker_mappingCone_zero_zero_iff.2 (Subtype.property _)⟩ := by
  rw [LinearEquiv.symm_apply_eq, borromeanSurgeryConeMapHomologyEquivOfPos_mk]
  ext <;> simp

/-- The kernel of `𝔻` has rank `n * 4 ^ g`, for `n > 0`. -/
theorem finrank_ker_borromeanSurgeryConeMap_of_pos [Nontrivial R] (hn : 0 < n) :
    Module.finrank R⟦X⟧ (ker (borromeanSurgeryConeMap R ι n)) =
      n.toNat * 4 ^ Fintype.card ι := by
  rw [(borromeanSurgeryConeMapKerEquivOfPos R ι hn).finrank_eq, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_coe, Int.card_Ioc, Fintype.card_finset, Fintype.card_sum,
    ← two_mul, pow_mul, show n / 2 - -n / 2 = n by omega]
  norm_num

/-- **The homology of the completed `n`-surgery cone of the Borromean knot of genus `g` has rank
`n * 4 ^ g`**, for every `n > 0` and every genus. For `R = 𝔽₂`, where the cone computes the
Heegaard Floer homology of the circle bundle of Euler number `n`, this is rank `4 ^ g` for each of
its `n` torsion spinᶜ structures. -/
theorem finrank_homology_mappingCone_borromeanSurgeryConeMap_of_pos [Nontrivial R] (hn : 0 < n) :
    Module.finrank R⟦X⟧ ((mappingCone 0 0 (borromeanSurgeryConeMap R ι n)).homology
      (mappingCone_zero_zero_comp_self _)) = n.toNat * 4 ^ Fintype.card ι := by
  rw [(mappingConeZeroZeroHomologyEquiv _).finrank_eq,
    ← finrank_ker_borromeanSurgeryConeMap_of_pos (R := R) hn]
  -- The cokernel is killed by `U ^ g`, so it does not contribute to the rank.
  let p := LinearMap.fst R⟦X⟧ (ker (borromeanSurgeryConeMap R ι n))
    ((ℤ → Finset (ι ⊕ ι) → R⟦X⟧) ⧸ range (borromeanSurgeryConeMap R ι n))
  have hp : ker p ≤ Submodule.torsion R⟦X⟧ _ := by
    rintro ⟨a, b⟩ (rfl : a = 0)
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine (Submodule.mem_torsion_iff _).2
      ⟨⟨X ^ Fintype.card ι, pow_mem MvPowerSeries.X_mem_nonZeroDivisors _⟩, ?_⟩
    refine Prod.ext (smul_zero _) ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    refine (mem_range_borromeanSurgeryConeMap_iff_of_pos hn).2 fun t S => ?_
    have := borromeanAlexander_le_card S
    exact (pow_dvd_pow X (by omega)).mul_right _
  rw [← finrank_quotient_eq_of_le_torsion hp,
    (p.quotKerEquivOfSurjective Prod.fst_surjective).finrank_eq]

end TauCeti
