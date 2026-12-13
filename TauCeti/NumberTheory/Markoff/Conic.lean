/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Markoff.Rotation
public import Mathlib.Data.Set.Card
import TauCeti.Algebra.Field.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Parametrizing Markoff–Hurwitz conics

Fix coordinate `i` at `a` on the surface of coefficient `c` and level `k`. If the rotation
has distinct eigenvalues `μ` and `μ⁻¹`, the two moving coordinates have the form
`(t + u, μ t + μ⁻¹ u)`. The conic equation fixes the product `t u` at
`markoffHurwitzConicKappa c k a`. Rotation multiplies `t` by `μ`.

When this product is nonzero, the parameter `t` runs through the nonzero scalars in the
split case. In the nonsplit case over a finite field, Frobenius interchanges `t` and `u`,
so the parameters form a norm fibre. The resulting slice sizes enter the count of
rotation orbits on the nonzero surface. On level zero we also parametrize the exceptional
slices by lines and characterize exactly which slices are empty.

See Bourgain, Gamburd and Sarnak, *Markoff Surfaces and Strong Approximation: 1*,
§2, equations (6)–(15), and Chen, *Nonabelian level structures, Nielsen equivalence,
and Markoff triples*, §5.3. The descent uses the fixed-field and quadratic root results
in `TauCeti.FieldTheory.Finite.FrobeniusFixed`.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {i : Fin 3}

/-- The conic equation in cyclic order, with the fixed coordinate substituted. -/
theorem mem_markoffHurwitzConic_iff_of_apply_eq
    {c k a : R} {x : Fin 3 → R} (hx : x i = a) :
    x ∈ markoffHurwitzConic c k i a ↔
      a ^ 2 + x (i + 1) ^ 2 + x (i + 2) ^ 2 =
        c * a * x (i + 1) * x (i + 2) + k ∧ x ≠ 0 := by
  rw [mem_markoffHurwitzConic_iff, mem_markoffHurwitzSet, and_iff_left hx,
    ← Equiv.sum_comp (Equiv.addLeft i), ← Equiv.prod_comp (Equiv.addLeft i)]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, hx, mul_assoc]

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {c k a : K} {μ : L} {x : Fin 3 → K}

/-- The product of the two eigenline parameters, for a rotation of trace `c * a` with
distinct eigenvalues. -/
def markoffHurwitzConicKappa (c k a : K) : K :=
  (a ^ 2 - k) / ((c * a) ^ 2 - 4)

/-- The eigenline product as a quotient by the discriminant. -/
theorem markoffHurwitzConicKappa_def (c k a : K) :
    markoffHurwitzConicKappa c k a = (a ^ 2 - k) / ((c * a) ^ 2 - 4) := (rfl)

/-- Vanishing of the eigenline product, including the totalized value at a repeated root. -/
@[simp] theorem markoffHurwitzConicKappa_eq_zero_iff :
    markoffHurwitzConicKappa c k a = 0 ↔ a ^ 2 = k ∨ (c * a) ^ 2 = 4 := by
  rw [markoffHurwitzConicKappa_def, div_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- For distinct eigenvalues, the coefficient of `(1, μ)` in the eigenbasis
`(1, μ), (1, μ⁻¹)` of the moving plane. The projection is zero if `μ = μ⁻¹`. -/
def markoffHurwitzConicParam (i : Fin 3) (μ : L) (x : Fin 3 → K) : L :=
  (algebraMap K L (x (i + 2)) - μ⁻¹ * algebraMap K L (x (i + 1))) / (μ - μ⁻¹)

/-- The eigenline parameter in the original coordinates. -/
theorem markoffHurwitzConicParam_def (i : Fin 3) (μ : L) (x : Fin 3 → K) :
    markoffHurwitzConicParam i μ x =
      (algebraMap K L (x (i + 2)) - μ⁻¹ * algebraMap K L (x (i + 1))) / (μ - μ⁻¹) := (rfl)

private theorem conic_param_denominator
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4) :
    μ - μ⁻¹ ≠ 0 ∧ algebraMap K L (markoffHurwitzConicKappa c k a) =
      (algebraMap K L a ^ 2 - algebraMap K L k) / (μ - μ⁻¹) ^ 2 := by
  have he : algebraMap K L ((c * a) ^ 2 - 4) = (μ - μ⁻¹) ^ 2 := by
    rw [map_sub, map_pow, map_ofNat, sq_sub_four_eq_sub_inv_sq hμ]
  constructor
  · rw [← pow_ne_zero_iff (by decide : 2 ≠ 0), ← he,
      map_ne_zero_iff _ (algebraMap K L).injective]
    exact sub_ne_zero.mpr hd
  · rw [markoffHurwitzConicKappa_def, map_div₀, he, map_sub, map_pow]

/-- Rotation acts on the eigenline parameter by multiplication by its eigenvalue. -/
theorem markoffHurwitzConicParam_rotation
    (hμ : μ ^ 2 - algebraMap K L (c * x i) * μ + 1 = 0) :
    markoffHurwitzConicParam i μ (markoffHurwitzRotation c i x) =
      μ * markoffHurwitzConicParam i μ x := by
  obtain ⟨hμ₀, ht⟩ := sq_sub_mul_add_one_eq_zero_iff.mp hμ
  have hm := mul_inv_cancel₀ hμ₀
  simp only [markoffHurwitzConicParam_def, markoffHurwitzRotation_apply_add_one,
    markoffHurwitzRotation_apply_add_two, map_sub, map_mul, ← mul_div_assoc]
  rw [← map_mul, ht]
  congr 1
  linear_combination algebraMap K L (x (i + 1)) * hm

/-- The two eigenline coordinates on the conic have constant product. -/
theorem markoffHurwitzConicParam_mul_sub (hx : x ∈ markoffHurwitzConic c k i a)
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4) :
    markoffHurwitzConicParam i μ x *
      (algebraMap K L (x (i + 1)) - markoffHurwitzConicParam i μ x) =
        algebraMap K L (markoffHurwitzConicKappa c k a) := by
  have he := ((mem_markoffHurwitzConic_iff_of_apply_eq
    (mem_markoffHurwitzConic_iff.mp hx).2.2).mp hx).1
  have h := congrArg (algebraMap K L) he
  obtain ⟨hμ₀, ht⟩ := sq_sub_mul_add_one_eq_zero_iff.mp hμ
  have hm := mul_inv_cancel₀ hμ₀
  rw [map_mul] at ht
  simp only [map_add, map_pow, map_mul, ht] at h
  obtain ⟨hg, hκ⟩ := conic_param_denominator (k := k) hμ hd
  rw [markoffHurwitzConicParam_def, hκ]
  rw [eq_div_iff (pow_ne_zero 2 hg), sq (μ - μ⁻¹), mul_mul_mul_comm, div_mul_cancel₀ _ hg,
    sub_mul _ _ (μ - μ⁻¹), div_mul_cancel₀ _ hg]
  linear_combination -h - algebraMap K L (x (i + 1)) ^ 2 * hm

/-- Inverse parametrization of a nondegenerate slice. Its second moving coordinate is
obtained from its first by replacing `t` by `μ t`. -/
theorem markoffHurwitzConicParam_spec (hx : x ∈ markoffHurwitzConic c k i a)
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4)
    (hk : a ^ 2 ≠ k) :
    let t := markoffHurwitzConicParam i μ x
    let κ := algebraMap K L (markoffHurwitzConicKappa c k a)
    t ≠ 0 ∧ algebraMap K L (x (i + 1)) = t + κ / t ∧
      algebraMap K L (x (i + 2)) = μ * t + κ / (μ * t) := by
  have hp := markoffHurwitzConicParam_mul_sub hx hμ hd
  have hn := left_ne_zero_of_mul (hp.trans_ne (by simp [hk, hd]))
  refine ⟨hn, ?_, ?_⟩
  · rw [← hp, mul_div_cancel_left₀ _ hn]
    ring
  · rw [mul_comm μ, ← div_div, ← hp, mul_div_cancel_left₀ _ hn, div_eq_mul_inv]
    have ht := (eq_div_iff (conic_param_denominator (k := k) hμ hd).1).mp
      (markoffHurwitzConicParam_def i μ x)
    linear_combination -ht

/-- The eigenline parameter determines the point on any nondegenerate slice. -/
theorem injOn_markoffHurwitzConicParam
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4)
    (hk : a ^ 2 ≠ k) (i : Fin 3) :
    Set.InjOn (markoffHurwitzConicParam i μ) (markoffHurwitzConic c k i a) := by
  intro x hx y hy he
  obtain ⟨-, hx₁, hx₂⟩ := markoffHurwitzConicParam_spec hx hμ hd hk
  obtain ⟨-, hy₁, hy₂⟩ := markoffHurwitzConicParam_spec hy hμ hd hk
  rw [he] at hx₁ hx₂
  exact funext_fin_three i
    ((mem_markoffHurwitzConic_iff.mp hx).2.2.trans (mem_markoffHurwitzConic_iff.mp hy).2.2.symm)
    ((algebraMap K L).injective (hx₁.trans hy₁.symm))
    ((algebraMap K L).injective (hx₂.trans hy₂.symm))

private theorem conic_of_eigenlines
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4)
    {t u : L} (ht : t ≠ 0) (hp : t * u = algebraMap K L (markoffHurwitzConicKappa c k a))
    (ha : x i = a) (hy : algebraMap K L (x (i + 1)) = t + u)
    (hz : algebraMap K L (x (i + 2)) = μ * t + μ⁻¹ * u) :
    x ∈ markoffHurwitzConic c k i a ∧ markoffHurwitzConicParam i μ x = t := by
  obtain ⟨hg, hκ⟩ := conic_param_denominator (k := k) hμ hd
  have he : markoffHurwitzConicParam i μ x = t := by
    rw [markoffHurwitzConicParam_def, hy, hz, div_eq_iff hg]
    ring
  refine ⟨(mem_markoffHurwitzConic_iff_of_apply_eq ha).mpr ⟨?_, ?_⟩, he⟩
  · obtain ⟨hμ₀, htr⟩ := sq_sub_mul_add_one_eq_zero_iff.mp hμ
    have hm := mul_inv_cancel₀ hμ₀
    rw [hκ, eq_div_iff (pow_ne_zero 2 hg)] at hp
    apply (algebraMap K L).injective
    rw [map_mul] at htr
    simp only [map_add, map_pow, map_mul, htr, hy, hz]
    linear_combination -hp - (t + u) ^ 2 * hm
  · rintro rfl
    exact ht (by simpa [markoffHurwitzConicParam_def] using he.symm)

/-- A pair of eigenline coordinates with the prescribed product gives a point over the
base field as soon as both reconstructed coordinates descend. -/
theorem mem_image_markoffHurwitzConicParam_of_mul_eq
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4)
    {t u : L} (ht : t ≠ 0) (hp : t * u = algebraMap K L (markoffHurwitzConicKappa c k a))
    (hy : t + u ∈ Set.range (algebraMap K L))
    (hz : μ * t + μ⁻¹ * u ∈ Set.range (algebraMap K L)) (i : Fin 3) :
    t ∈ markoffHurwitzConicParam i μ '' markoffHurwitzConic c k i a := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, hz⟩ := hz
  let x := ![a, y, z] ∘ (Equiv.addLeft i).symm
  have hx (j : Fin 3) : x (i + j) = ![a, y, z] j := by simp [x]
  exact ⟨x, conic_of_eigenlines hμ hd ht hp (by simpa using hx 0)
    (by rw [hx]; exact hy) (by rw [hx]; exact hz)⟩

/-- In the split case the eigenline parameter ranges bijectively over the nonzero scalars. -/
theorem bijOn_markoffHurwitzConicParam_of_root {μ : K}
    (hμ : μ ^ 2 - c * a * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4)
    (hk : a ^ 2 ≠ k) (i : Fin 3) :
    Set.BijOn (markoffHurwitzConicParam i μ) (markoffHurwitzConic c k i a) {0}ᶜ := by
  have hr : μ ^ 2 - algebraMap K K (c * a) * μ + 1 = 0 := by simpa using hμ
  refine ⟨fun x hx ↦ (markoffHurwitzConicParam_spec hx hr hd hk).1,
    injOn_markoffHurwitzConicParam hr hd hk i, ?_⟩
  intro t ht
  exact mem_image_markoffHurwitzConicParam_of_mul_eq hr hd (t := t) ht
    (mul_div_cancel₀ _ ht) (by simp) (by simp) i

/-- A split nondegenerate conic over a finite field has one point per nonzero scalar. -/
theorem ncard_markoffHurwitzConic_of_root {μ : K}
    (hμ : μ ^ 2 - c * a * μ + 1 = 0) (hd : (c * a) ^ 2 ≠ 4)
    (hk : a ^ 2 ≠ k) (i : Fin 3) :
    (markoffHurwitzConic c k i a).ncard = Nat.card K - 1 := by
  rw [(bijOn_markoffHurwitzConicParam_of_root hμ hd hk i).ncard_eq,
    Set.ncard_compl _ (Set.finite_singleton _), Set.ncard_singleton]

section Nonsplit

variable [Fintype K]

private theorem conic_nonsplit (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0)
    (hns : μ ∉ Set.range (algebraMap K L)) :
    _root_.FiniteField.frobeniusAlgHom K L μ = μ⁻¹ ∧ (c * a) ^ 2 ≠ 4 := by
  have hf : _root_.FiniteField.frobeniusAlgHom K L μ = μ⁻¹ := by
    rw [_root_.FiniteField.frobeniusAlgHom_apply,
      FiniteField.pow_card_eq_neg_sub_of_notMem_range_algebraMap
        (b := -(c * a)) (c := 1) hns (by simpa [sub_eq_add_neg] using hμ),
      map_neg, neg_neg, (sq_sub_mul_add_one_eq_zero_iff.mp hμ).2, add_sub_cancel_left]
  refine ⟨hf, fun h ↦ ?_⟩
  have he := sq_sub_four_eq_sub_inv_sq hμ
  rw [← map_pow, h, map_ofNat, sub_self, eq_comm, sq_eq_zero_iff, sub_eq_zero] at he
  exact hns ((FiniteField.pow_card_eq_self_iff_mem_range_algebraMap μ).mp (hf.trans he.symm))

/-- In the nonsplit case the second eigenline parameter is the Frobenius conjugate of
the first. -/
theorem markoffHurwitzConicParam_pow_card
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0)
    (hns : μ ∉ Set.range (algebraMap K L)) (i : Fin 3) (x : Fin 3 → K) :
    markoffHurwitzConicParam i μ x ^ Fintype.card K =
      algebraMap K L (x (i + 1)) - markoffHurwitzConicParam i μ x := by
  obtain ⟨hf, hd⟩ := conic_nonsplit hμ hns
  have hg := (conic_param_denominator (k := 0) hμ hd).1
  rw [← _root_.FiniteField.frobeniusAlgHom_apply, markoffHurwitzConicParam_def]
  simp only [map_div₀, map_sub, map_mul, map_inv₀, AlgHom.commutes, hf, inv_inv]
  rw [← neg_sub μ μ⁻¹, div_neg, ← neg_div, eq_sub_iff_add_eq, ← add_div, div_eq_iff hg]
  ring

/-- For a nonsplit trace the eigenline parameter identifies the slice with the norm
fibre `t ^ (q + 1) = κ` in any extension containing an eigenvalue. -/
theorem bijOn_markoffHurwitzConicParam_of_notMem_range
    (hμ : μ ^ 2 - algebraMap K L (c * a) * μ + 1 = 0)
    (hns : μ ∉ Set.range (algebraMap K L)) (hk : a ^ 2 ≠ k) (i : Fin 3) :
    Set.BijOn (markoffHurwitzConicParam i μ) (markoffHurwitzConic c k i a)
      {t | t ^ (Fintype.card K + 1) = algebraMap K L (markoffHurwitzConicKappa c k a)} := by
  obtain ⟨hf, hd⟩ := conic_nonsplit hμ hns
  refine ⟨?_, injOn_markoffHurwitzConicParam hμ hd hk i, ?_⟩
  · intro x hx
    rw [Set.mem_ofPred_eq, pow_succ', markoffHurwitzConicParam_pow_card hμ hns]
    exact markoffHurwitzConicParam_mul_sub hx hμ hd
  intro t ht
  let F := _root_.FiniteField.frobeniusAlgHom K L
  have hp : t * F t = algebraMap K L (markoffHurwitzConicKappa c k a) := by
    simpa only [Set.mem_ofPred_eq, pow_succ', F, _root_.FiniteField.frobeniusAlgHom_apply] using ht
  have hn := left_ne_zero_of_mul (hp.trans_ne (by simp [hk, hd]))
  have hff : F (F t) = t := by
    apply mul_left_cancel₀ ((map_ne_zero_iff F F.injective).mpr hn)
    rw [← map_mul, hp, AlgHom.commutes, mul_comm, hp]
  refine mem_image_markoffHurwitzConicParam_of_mul_eq hμ hd hn hp ?_ ?_ i
  · rw [← FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
      ← _root_.FiniteField.frobeniusAlgHom_apply, map_add, hff, add_comm]
  · rw [← FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
      ← _root_.FiniteField.frobeniusAlgHom_apply, map_add, map_mul, map_mul, map_inv₀,
      hf, inv_inv, hff, add_comm]

end Nonsplit

open Polynomial in
/-- A nonsplit nondegenerate conic over a field with `q` elements has `q + 1` points. -/
theorem ncard_markoffHurwitzConic_of_not_exists_root [Finite K]
    (hno : ¬ ∃ μ : K, μ ^ 2 - c * a * μ + 1 = 0) (hk : a ^ 2 ≠ k) (i : Fin 3) :
    (markoffHurwitzConic c k i a).ncard = Nat.card K + 1 := by
  let := Fintype.ofFinite K
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K)
    (C 1 * X ^ 2 + C (-(c * a)) * X + C 1) (by rw [degree_quadratic one_ne_zero]; decide)
  have hr : μ ^ 2 - algebraMap K (AlgebraicClosure K) (c * a) * μ + 1 = 0 := by
    simpa [sub_eq_add_neg] using hμ
  have hns : μ ∉ Set.range (algebraMap K (AlgebraicClosure K)) := by
    rintro ⟨t, rfl⟩
    refine hno ⟨t, (algebraMap K (AlgebraicClosure K)).injective ?_⟩
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero] using hr
  have hd := (conic_nonsplit hr hns).2
  rw [(bijOn_markoffHurwitzConicParam_of_notMem_range hr hns hk i).ncard_eq,
    Nat.card_eq_fintype_card]
  -- Count the norm fibre in the algebraic closure. Its defining polynomial is separable
  -- since the characteristic divides q and hence does not divide q + 1.
  let P := X ^ (Fintype.card K + 1) - C (markoffHurwitzConicKappa c k a)
  have he : {t : AlgebraicClosure K | t ^ (Fintype.card K + 1) =
      algebraMap K (AlgebraicClosure K) (markoffHurwitzConicKappa c k a)} =
      P.rootSet (AlgebraicClosure K) := by
    ext t
    simp [P, mem_rootSet_of_ne (X_pow_sub_C_ne_zero (Nat.succ_pos _) _), sub_eq_zero]
  have hs : P.Separable := separable_X_pow_sub_C _ (by simp [Nat.cast_card_eq_zero])
    (by simp [hk, hd])
  rw [he, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    card_rootSet_eq_natDegree hs (IsAlgClosed.splits _), natDegree_X_pow_sub_C]

open scoped Classical in
/-- In odd characteristic the discriminant selects the two nondegenerate slice sizes. -/
theorem ncard_markoffHurwitzConic_of_sq_ne [Finite K] [NeZero (2 : K)]
    (hd : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) (i : Fin 3) :
    (markoffHurwitzConic c k i a).ncard =
      if IsSquare ((c * a) ^ 2 - 4) then Nat.card K - 1 else Nat.card K + 1 := by
  split
  next hs =>
    have h : IsSquare (discrim 1 (-(c * a)) 1) := by simpa [discrim] using hs
    obtain ⟨μ, hμ⟩ := exists_quadratic_eq_zero one_ne_zero h
    exact ncard_markoffHurwitzConic_of_root (μ := μ)
      (by simpa [sq, sub_eq_add_neg] using hμ) hd hk i
  next hs =>
    refine ncard_markoffHurwitzConic_of_not_exists_root ?_ hk i
    rintro ⟨μ, hμ⟩
    apply hs
    exact ⟨μ - μ⁻¹, by simpa [sq] using sq_sub_four_eq_sub_inv_sq hμ⟩

/-! ### Exceptional level-zero slices -/

/-- At fixed coordinate zero the conic consists of punctured lines. Their slopes are
the square roots of `-1`, and the last moving coordinate is nonzero. -/
theorem bijOn_markoffHurwitzConic_zero (c : K) (i : Fin 3) :
    Set.BijOn (fun p : K × K ↦ ![0, p.1 * p.2, p.2] ∘ (Equiv.addLeft i).symm)
      ({s | s ^ 2 = -1} ×ˢ {0}ᶜ) (markoffHurwitzConic c 0 i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, z⟩ ⟨hs, hz⟩
    rw [mem_markoffHurwitzConic_iff_of_apply_eq (by simp)]
    refine ⟨?_, fun h ↦ hz ?_⟩
    · simp [mul_pow, Set.mem_ofPred_eq.mp hs]
    · simpa using congrFun h (i + 2)
  · rintro ⟨s, z⟩ ⟨_, hz⟩ ⟨t, w⟩ _ h
    have hw : z = w := by simpa using congrFun h (i + 2)
    subst w
    exact Prod.ext (mul_right_cancel₀ hz (by simpa using congrFun h (i + 1))) rfl
  intro x hx
  have ha := (mem_markoffHurwitzConic_iff.mp hx).2.2
  obtain ⟨hs, hn⟩ := (mem_markoffHurwitzConic_iff_of_apply_eq ha).mp hx
  simp only [zero_pow two_ne_zero, zero_add, mul_zero, zero_mul, add_zero] at hs
  have hz : x (i + 2) ≠ 0 := by
    intro h
    exact hn (funext_fin_three i ha (by simpa [h] using hs) h)
  refine ⟨(x (i + 1) / x (i + 2), x (i + 2)), ⟨?_, hz⟩, ?_⟩
  · rw [Set.mem_ofPred_eq, div_pow, div_eq_iff (pow_ne_zero 2 hz)]
    linear_combination hs
  · exact funext_fin_three i (by simp [ha]) (by simp [hz]) (by simp)

/-- When the trace is `2 ε` with `ε² = 1` and the fixed coordinate is nonzero,
the conic consists of parallel lines `y = ε z + s a` indexed by square roots of `-1`. -/
theorem bijOn_markoffHurwitzConic_of_mul_eq_two_mul {ε : K}
    (ha : a ≠ 0) (ht : c * a = 2 * ε) (hε : ε ^ 2 = 1) (i : Fin 3) :
    Set.BijOn (fun p : K × K ↦ ![a, ε * p.2 + p.1 * a, p.2] ∘ (Equiv.addLeft i).symm)
      ({s | s ^ 2 = -1} ×ˢ Set.univ) (markoffHurwitzConic c 0 i a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, z⟩ ⟨hs, _⟩
    have h₀ : (![a, ε * z + s * a, z] ∘ (Equiv.addLeft i).symm) i = a := by simp
    rw [mem_markoffHurwitzConic_iff_of_apply_eq h₀, ht]
    refine ⟨?_, fun h ↦ ha (by rw [h] at h₀; exact h₀.symm)⟩
    simp
    linear_combination a ^ 2 * (Set.mem_ofPred_eq.mp hs) - z ^ 2 * hε
  · rintro ⟨s, z⟩ _ ⟨t, w⟩ _ h
    have hw : z = w := by simpa using congrFun h (i + 2)
    subst w
    exact Prod.ext (mul_right_cancel₀ ha (by simpa using congrFun h (i + 1))) rfl
  intro x hx
  have h₀ := (mem_markoffHurwitzConic_iff.mp hx).2.2
  have hs := ((mem_markoffHurwitzConic_iff_of_apply_eq h₀).mp hx).1
  rw [ht] at hs
  let s := (x (i + 1) - ε * x (i + 2)) / a
  refine ⟨(s, x (i + 2)), ⟨?_, Set.mem_univ _⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq, s, div_pow, div_eq_iff (pow_ne_zero 2 ha)]
    linear_combination hs + x (i + 2) ^ 2 * hε
  · exact funext_fin_three i (by simp [h₀]) (by simp [s, ha]) (by simp)

open scoped Classical in
private theorem ncard_exceptional_conic
    (h : a = 0 ∨ (c * a) ^ 2 = 4) (i : Fin 3) :
    (markoffHurwitzConic c 0 i a).ncard =
      {s : K | s ^ 2 = -1}.ncard * (if a = 0 then Nat.card K - 1 else Nat.card K) := by
  by_cases ha : a = 0
  · subst a
    rw [← (bijOn_markoffHurwitzConic_zero c i).ncard_eq, Set.ncard_prod,
      Set.ncard_compl _ (Set.finite_singleton _), Set.ncard_singleton, ite_eq_left rfl]
  have ht : (c * a) ^ 2 = 2 ^ 2 := by rw [h.resolve_left ha]; norm_num
  obtain ⟨ε, he, hs⟩ : ∃ ε : K, c * a = 2 * ε ∧ ε ^ 2 = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with ht | ht
    · exact ⟨1, by simp [ht]⟩
    · exact ⟨-1, by simp [ht]⟩
  rw [← (bijOn_markoffHurwitzConic_of_mul_eq_two_mul ha he hs i).ncard_eq,
    Set.ncard_prod, Set.ncard_univ, ite_eq_right ha]

open scoped Classical in
/-- Over a finite field of odd characteristic, the zero and parabolic slices have
two punctured or two full lines respectively if `-1` is a square, and no points otherwise. -/
theorem ncard_markoffHurwitzConic_of_zero_or_sq_eq_four [Finite K] (hK : ringChar K ≠ 2)
    (h : a = 0 ∨ (c * a) ^ 2 = 4) (i : Fin 3) :
    (markoffHurwitzConic c 0 i a).ncard =
      if Nat.card K % 4 = 3 then 0 else 2 * (if a = 0 then Nat.card K - 1 else Nat.card K) := by
  classical
  let := Fintype.ofFinite K
  rw [ncard_exceptional_conic h, Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
  have hs := quadraticChar_card_sqrts hK (-1)
  by_cases hq : Fintype.card K % 4 = 3
  · rw [ite_eq_left hq]
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr (by
      rw [_root_.FiniteField.isSquare_neg_one_iff]; exact not_not.mpr hq)] at hs
    have hz : {s : K | s ^ 2 = -1}.toFinset.card = 0 := by omega
    rw [hz, zero_mul]
  · rw [ite_eq_right hq]
    rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero (α := K)))).mpr
      (_root_.FiniteField.isSquare_neg_one_iff.mpr hq)] at hs
    congr 1
    omega

/-- The only empty level-zero slices over finite fields are those with fixed coordinate
zero or parabolic trace over fields of size `3` modulo `4`. For coefficient one these
are precisely the three values `0, 2, -2`. -/
@[simp] theorem markoffHurwitzConic_eq_empty_iff [Finite K] (c : K) (i : Fin 3) (a : K) :
    markoffHurwitzConic c 0 i a = ∅ ↔
      Nat.card K % 4 = 3 ∧ (a = 0 ∨ (c * a) ^ 2 = 4) := by
  let := Fintype.ofFinite K
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [← Set.ncard_eq_zero]
  by_cases h : a = 0 ∨ (c * a) ^ 2 = 4
  · rw [ncard_exceptional_conic h, mul_eq_zero, or_iff_left (by split <;> omega),
      Set.ncard_eq_zero, and_iff_left h, Nat.card_eq_fintype_card]
    rw [← not_iff_not, ← ne_eq, Set.ne_empty_iff_nonempty, ← ne_eq,
      ← _root_.FiniteField.isSquare_neg_one_iff]
    simp [Set.Nonempty, isSquare_iff_exists_sq, eq_comm]
  obtain ⟨ha, hd⟩ := not_or.mp h
  have hk := pow_ne_zero 2 ha
  simp only [h, and_false, iff_false]
  by_cases hr : ∃ μ : K, μ ^ 2 - c * a * μ + 1 = 0
  · obtain ⟨μ, hμ⟩ := hr
    rw [ncard_markoffHurwitzConic_of_root hμ hd hk]
    omega
  · rw [ncard_markoffHurwitzConic_of_not_exists_root hr hk]
    omega

end TauCeti
