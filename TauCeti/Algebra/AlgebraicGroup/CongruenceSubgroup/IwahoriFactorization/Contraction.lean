/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Stability
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.RingTheory.Localization.Away.Polynomial

/-!
# Contraction of congruence subgroups by a cocharacter

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`, let
`A` be an `R`-algebra, and let `K_I = ker (G(A) → G(A ⧸ I))` for an ideal `I` of `A`. Let `a` be an
element of `A` that becomes a unit `t` in an extension `B` of `A`, for instance a nonzero element of
a valuation ring in its fraction field. Conjugation by `λ(t) ∈ G(B)` acts on the images of the
congruence subgroups in `G(B)` as follows.

* It carries `K_I ∩ U(λ)` into `K_{aI} ∩ U(λ)`, and its inverse carries `K_I ∩ U(-λ)` into
  `K_{aI} ∩ U(-λ)` (`TauCeti.Cocharacter.conj_mem_map_congruenceSubgroup_inf_unipotent`,
  `TauCeti.Cocharacter.inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter`).
  So `K_I ∩ U(λ)` and `K_I ∩ U(-λ)` are carried into themselves, and likewise the intersections of
  `TauCeti.Cocharacter.parabolicCongruenceSubgroup l I` with `U(λ)` and `U(-λ)` are carried into
  themselves. Conjugation by `λ(t)` fixes the elements of `Z(λ)(B)` by
  `BialgHom.commute_pointsHom_of_mem_levi`. So `λ(t)` is a positive element for the Iwahori
  factorizations of `K_I` and of `TauCeti.Cocharacter.parabolicCongruenceSubgroup l I`.
* If `G` is of finite type, `B = A[1/a]` and `A → B` is injective, then for every point `n` of
  `U(λ)(B)` and every `I` containing a power of `a`, the conjugates `λ(t)ᵏ n λ(t)⁻ᵏ` lie in `K_I`
  for all large `k`
  (`TauCeti.Cocharacter.eventually_pow_conj_mem_map_congruenceSubgroup_inf_unipotent`). This fails
  for groups that are not of finite type: for the product of countably many copies of the additive
  group on which `λ` acts by scaling, no `λ(t)ᵏ` carries `(a⁻ⁱ)ᵢ` to a point over `A` when `a` is
  not a unit.

The proofs evaluate the extension over the origin of the family `λ(T) g λ(T)⁻¹`, a point over
`A[T]`, at `T = a`. For `g ∈ U(λ)(A)` this point is the identity at `T = 0`, and for `g ∈ K_I` its
coefficients in positive degree lie in `I`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Coalgebra Filter Polynomial WithConv TauCeti.HopfAlgebra

namespace TauCeti.Cocharacter

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  {l : H →ₐc[R] LaurentPolynomial R}

/-- Let `g ∈ P(λ)(A)` reduce to the identity modulo `I`. Then the coefficients in positive degree of
the extension over the origin of `λ(T) g λ(T)⁻¹` lie in `I`. -/
theorem coeff_extend_mem_of_mem_congruenceSubgroup {I : Ideal A}
    {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) (hgI : g ∈ congruenceSubgroup R H I)
    (h : H) {n : ℕ} (hn : n ≠ 0) : ((extend A l ⟨g, hg⟩).ofConv h).coeff n ∈ I := by
  rw [coeff_extend, conjugationCoeff_apply]
  have := mem_congruenceSubgroup_iff.mp hgI ((conjugationAlgHom l h).coeff n)
  rwa [BialgHom.counit_coeff_conjugationAlgHom, ite_eq_right (by exact_mod_cast hn), map_zero,
    sub_zero] at this

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- **Conjugation by `λ(a)` deepens the level on `U(λ)`.** Let `a ∈ A` become the unit `t` in `B`.
For `g ∈ K_I ∩ U(λ)(A)`, the conjugate `λ(t) g λ(t)⁻¹` in `G(B)` is the image of a point of
`K_{aI} ∩ U(λ)(A)`. -/
theorem exists_mapValue_eq_pointsHom_mul_mul_inv {I : Ideal A} {a : A} {t : Bˣ}
    (hat : algebraMap A B a = t) {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ congruenceSubgroup R H I ⊓ unipotent A l) :
    ∃ g' ∈ congruenceSubgroup R H (Ideal.span {a} * I) ⊓ unipotent A l,
      AlgHom.mapValue (IsScalarTower.toAlgHom R A B) g' =
        pointsHom B l t * AlgHom.mapValue (IsScalarTower.toAlgHom R A B) g *
          (pointsHom B l t)⁻¹ := by
  obtain ⟨hgI, hgU⟩ := hg
  have hgP := unipotent_le_parabolic hgU
  -- The conjugate is the value at `a` of the extension over the origin.
  let e : A[X] →ₐ[R] A := (aeval a).restrictScalars R
  have heU : extend A l ⟨g, hgP⟩ ∈ unipotent A[X] l := by
    rw [← l.quotientPointsSubgroup_unipotentDefiningHopfIdeal] at hgU ⊢
    exact extend_mem_quotientPointsSubgroup
      HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal ⟨g, hgP⟩ hgU
  refine ⟨AlgHom.mapValue e (extend A l ⟨g, hgP⟩), ⟨mem_congruenceSubgroup_iff.mpr fun h ↦ ?_,
    unipotent_le_comap e heU⟩, mapValue_mapValue_aeval_extend hat hgP⟩
  -- The value at `a` differs from the constant coefficient by `a` times a value of `divX`.
  set p := (extend A l ⟨g, hgP⟩).ofConv h with hp
  have hpI : p.divX.eval a ∈ I := by
    rw [eval_eq_sum]
    refine I.sum_mem fun n _ ↦ I.mul_mem_right _ ?_
    rw [coeff_divX]
    exact coeff_extend_mem_of_mem_congruenceSubgroup hgP hgI h n.succ_ne_zero
  have hpa : a * p.divX.eval a = p.eval a - algebraMap R A (counit h) := by
    simpa [hp, coeff_zero_extend_of_mem_unipotent hgU, -coeff_extend] using
      mul_eval₂_divX (.id A) p a
  simpa [e, coe_aeval_eq_eval, hpa] using
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hpI

/-- **Powers of `λ(a)` carry `U(λ)(A[1/a])` into any congruence subgroup.** Let `G` be of finite
type, `B = A[1/a]` with `A → B` injective, and `t` the image of `a` in `B`. For `g ∈ U(λ)(B)` and
all large `k`, the conjugate `λ(t)ᵏ g λ(t)⁻ᵏ` is the image of a point of `U(λ)(A)` that reduces to
the identity modulo `aᵐ`. -/
theorem eventually_exists_mapValue_eq_pow_mul_mul_inv [Algebra.FiniteType R H] {a : A} {t : Bˣ}
    [IsLocalization.Away a B] (hAB : Function.Injective (algebraMap A B))
    (hat : algebraMap A B a = t) (m : ℕ) {g : WithConv (H →ₐ[R] B)} (hg : g ∈ unipotent B l) :
    ∀ᶠ k : ℕ in atTop, ∃ g' ∈ congruenceSubgroup R H (Ideal.span {a} ^ m) ⊓ unipotent A l,
      AlgHom.mapValue (IsScalarTower.toAlgHom R A B) g' =
        pointsHom B l t ^ k * g * (pointsHom B l t ^ k)⁻¹ := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  have hgP := unipotent_le_parabolic hg
  have hev : ∀ᶠ k : ℕ in atTop, ∀ h ∈ s, ∃ c ∈ Ideal.span {a} ^ m, algebraMap A B c =
      ((extend B l ⟨g, hgP⟩).ofConv h - C (algebraMap R B (counit h))).eval
        (algebraMap A B a ^ k) :=
    (Filter.eventually_all_finset s).mpr fun h _ ↦
      IsLocalization.Away.eventually_exists_algebraMap_eq_eval_pow
        (by simp [coeff_zero_extend_of_mem_unipotent hg, -coeff_extend]) m
  filter_upwards [hev] with k hk
  -- The values of the conjugate at the generators.
  have hval (h : H) : (pointsHom B l t ^ k * g * (pointsHom B l t ^ k)⁻¹).ofConv h =
      ((extend B l ⟨g, hgP⟩).ofConv h).eval (algebraMap A B a ^ k) := by
    rw [← map_pow, ← toConv_aeval_unit_comp_extend ⟨g, hgP⟩, hat]
    simp [coe_aeval_eq_eval]
  obtain ⟨x, hx⟩ : (pointsHom B l t ^ k * g * (pointsHom B l t ^ k)⁻¹).ofConv ∈
      Set.range fun x : H →ₐ[R] A ↦ (IsScalarTower.toAlgHom R A B).comp x := by
    rw [AlgHom.range_comp_left_eq_of_adjoin_eq_top _ hAB (a := ((↑) : s → H))
      (by simpa using hs)]
    rintro ⟨h, hh⟩
    obtain ⟨c, -, hc⟩ := hk h hh
    refine ⟨c + algebraMap R A (counit h), ?_⟩
    simp [hval, hc, ← IsScalarTower.algebraMap_apply R A B]
  have hx' : AlgHom.mapValue (IsScalarTower.toAlgHom R A B) (toConv x) =
      pointsHom B l t ^ k * g * (pointsHom B l t ^ k)⁻¹ := by
    rw [AlgHom.mapValue_apply]
    exact WithConv.ext hx
  refine ⟨toConv x, ⟨(mem_congruenceSubgroup_iff_of_adjoin_eq_top hs).mpr fun h hh ↦ ?_, ?_⟩, hx'⟩
  · obtain ⟨c, hcm, hc⟩ := hk h hh
    have hxh : algebraMap A B (x h) = _ := (DFunLike.congr_fun hx h).trans (hval h)
    have hxc : x h - algebraMap R A (counit h) = c := hAB (by
      rw [map_sub, ← IsScalarTower.algebraMap_apply R A B, hc, eval_sub, eval_C, hxh])
    rwa [ofConv_toConv, hxc]
  · refine (mapValue_mem_unipotent_iff (φ := IsScalarTower.toAlgHom R A B) hAB).mp ?_
    rw [hx', ← map_pow]
    exact conj_mem_unipotent (levi_le_parabolic (pointsHom_mem_levi _)) hg

/-! ### Conjugation on the images of the congruence subgroups -/

section Map

variable {I : Ideal A} {a : A} {t : Bˣ}

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`. Conjugation by `λ(t)` carries the
intersection of `U(λ)(B)` with the image of `K_I` into the image of `K_{aI}`. -/
theorem conj_mem_map_congruenceSubgroup_inf_unipotent (hAB : Function.Injective (algebraMap A B))
    (hat : algebraMap A B a = t) {n : WithConv (H →ₐ[R] B)}
    (hn : n ∈ (congruenceSubgroup R H I).map (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓
      unipotent B l) :
    pointsHom B l t * n * (pointsHom B l t)⁻¹ ∈
      (congruenceSubgroup R H (Ideal.span {a} * I)).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓ unipotent B l := by
  obtain ⟨⟨g, hgI, rfl⟩, hg⟩ := hn
  obtain ⟨g', hg', h⟩ := exists_mapValue_eq_pointsHom_mul_mul_inv hat
    ⟨hgI, (mapValue_mem_unipotent_iff (φ := IsScalarTower.toAlgHom R A B) hAB).mp hg⟩
  rw [← h]
  exact ⟨Subgroup.mem_map_of_mem _ hg'.1, unipotent_le_comap _ hg'.2⟩

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`. Conjugation by `λ(t)⁻¹` carries the
intersection of `U(-λ)(B)` with the image of `K_I` into the image of `K_{aI}`. -/
theorem inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter
    (hAB : Function.Injective (algebraMap A B)) (hat : algebraMap A B a = t)
    {n : WithConv (H →ₐ[R] B)}
    (hn : n ∈ (congruenceSubgroup R H I).map (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓
      unipotent B l.oppositeCocharacter) :
    (pointsHom B l t)⁻¹ * n * pointsHom B l t ∈
      (congruenceSubgroup R H (Ideal.span {a} * I)).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓ unipotent B l.oppositeCocharacter := by
  simpa using conj_mem_map_congruenceSubgroup_inf_unipotent hAB hat hn

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`. Conjugation by `λ(t)` maps the
intersection of `U(λ)(B)` with the image of `K_I` into itself. -/
theorem conj_mem_map_congruenceSubgroup_inf_unipotent_self
    (hAB : Function.Injective (algebraMap A B)) (hat : algebraMap A B a = t)
    {n : WithConv (H →ₐ[R] B)}
    (hn : n ∈ (congruenceSubgroup R H I).map (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓
      unipotent B l) :
    pointsHom B l t * n * (pointsHom B l t)⁻¹ ∈
      (congruenceSubgroup R H I).map (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓
        unipotent B l :=
  inf_le_inf_right _ (Subgroup.map_mono (congruenceSubgroup_mono _ _ _ Ideal.mul_le_right))
    (conj_mem_map_congruenceSubgroup_inf_unipotent hAB hat hn)

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`. Conjugation by `λ(t)⁻¹` maps the
intersection of `U(-λ)(B)` with the image of `K_I` into itself. -/
theorem inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter_self
    (hAB : Function.Injective (algebraMap A B)) (hat : algebraMap A B a = t)
    {n : WithConv (H →ₐ[R] B)}
    (hn : n ∈ (congruenceSubgroup R H I).map (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓
      unipotent B l.oppositeCocharacter) :
    (pointsHom B l t)⁻¹ * n * pointsHom B l t ∈
      (congruenceSubgroup R H I).map (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓
        unipotent B l.oppositeCocharacter :=
  inf_le_inf_right _ (Subgroup.map_mono (congruenceSubgroup_mono _ _ _ Ideal.mul_le_right))
    (inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter hAB hat hn)

/-- Let `G` be of finite type, `B = A[1/a]` with `A → B` injective, `t` the image of `a` in `B`, and
`I` an ideal of `A` containing a power of `a`. For `n ∈ U(λ)(B)`, the conjugates `λ(t)ᵏ n λ(t)⁻ᵏ`
lie in the image of `K_I` for all large `k`. -/
theorem eventually_pow_conj_mem_map_congruenceSubgroup_inf_unipotent [Algebra.FiniteType R H]
    [IsLocalization.Away a B] (hAB : Function.Injective (algebraMap A B))
    (hat : algebraMap A B a = t) {m : ℕ} (hI : a ^ m ∈ I) {n : WithConv (H →ₐ[R] B)}
    (hn : n ∈ unipotent B l) :
    ∀ᶠ k : ℕ in atTop, pointsHom B l t ^ k * n * (pointsHom B l t ^ k)⁻¹ ∈
      (congruenceSubgroup R H I).map (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓
        unipotent B l := by
  filter_upwards [eventually_exists_mapValue_eq_pow_mul_mul_inv hAB hat m hn] with
    k ⟨g, ⟨hgI, hg⟩, h⟩
  rw [← h]
  have hle : Ideal.span {a} ^ m ≤ I := by
    rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
  exact ⟨Subgroup.mem_map_of_mem _ (congruenceSubgroup_mono R H A hle hgI),
    unipotent_le_comap _ hg⟩

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`, and let `Q` be the image in `G(B)`
of the points of `G(A)` that reduce into `P(λ)(A ⧸ I)`. Conjugation by `λ(t)` maps `Q ∩ U(λ)(B)`
into itself. -/
theorem conj_mem_map_parabolicCongruenceSubgroup_inf_unipotent
    (hAB : Function.Injective (algebraMap A B)) (hat : algebraMap A B a = t)
    {n : WithConv (H →ₐ[R] B)}
    (hn : n ∈ (parabolicCongruenceSubgroup l I).map
      (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓ unipotent B l) :
    pointsHom B l t * n * (pointsHom B l t)⁻¹ ∈
      (parabolicCongruenceSubgroup l I).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓ unipotent B l := by
  have hle : (⊤ : Subgroup (WithConv (H →ₐ[R] A))) = congruenceSubgroup R H ⊤ :=
    (congruenceSubgroup_top _ _ _).symm
  obtain ⟨⟨g, -, hg⟩, h⟩ := conj_mem_map_congruenceSubgroup_inf_unipotent (I := ⊤) hAB hat
    ⟨Subgroup.map_mono (le_top.trans_eq hle) hn.1, hn.2⟩
  refine ⟨⟨g, parabolic_le_parabolicCongruenceSubgroup (unipotent_le_parabolic
    ((mapValue_mem_unipotent_iff (φ := IsScalarTower.toAlgHom R A B) hAB).mp (hg ▸ h))), hg⟩, h⟩

/-- Let `a ∈ A` become the unit `t` in the extension `B` of `A`, and let `Q` be the image in `G(B)`
of the points of `G(A)` that reduce into `P(λ)(A ⧸ I)`. Conjugation by `λ(t)⁻¹` carries
`Q ∩ U(-λ)(B)` into the image of `K_{aI}`, hence into `Q`. -/
theorem inv_conj_mem_map_congruenceSubgroup_of_mem_map_parabolicCongruenceSubgroup
    (hAB : Function.Injective (algebraMap A B)) (hat : algebraMap A B a = t)
    {n : WithConv (H →ₐ[R] B)}
    (hn : n ∈ (parabolicCongruenceSubgroup l I).map
      (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓ unipotent B l.oppositeCocharacter) :
    (pointsHom B l t)⁻¹ * n * pointsHom B l t ∈
      (congruenceSubgroup R H (Ideal.span {a} * I)).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom R A B)) ⊓ unipotent B l.oppositeCocharacter := by
  obtain ⟨⟨g, hgQ, rfl⟩, hg⟩ := hn
  have hgI := parabolicCongruenceSubgroup_inf_unipotent_oppositeCocharacter.le
    ⟨hgQ, (mapValue_mem_unipotent_iff (φ := IsScalarTower.toAlgHom R A B) hAB).mp hg⟩
  exact inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter hAB hat
    ⟨Subgroup.mem_map_of_mem _ hgI.1, hg⟩

end Map

end TauCeti.Cocharacter
