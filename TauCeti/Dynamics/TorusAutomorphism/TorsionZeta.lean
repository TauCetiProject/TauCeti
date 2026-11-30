/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TorusAutomorphism
public import TauCeti.Dynamics.TorusAutomorphism.TorsionLabel
public import TauCeti.RingTheory.NovikovSeries.ExpLog
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.FixedPoint
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The orbit zeta function of a linear torus automorphism, refined by torsion labels

Let `A ∈ GL(ι, ℤ)` act on the torus `ι → AddCircle p`, `p ≠ 0`, by `x ↦ A • x`, with
`det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, and let `T = ℤⁱ / (1 - A) ℤⁱ`, a finite group with
`|det (1 - A)|` elements. A point `y` of period `n` carries the torsion label `τₙ y ∈ T`
(`Matrix.torsionLabel`). For the mapping torus `Y_A` of `A`, `T` is the torsion subgroup of
`H₁(Y_A; ℤ)`, and up to sign `τₙ y` is the torsion part of the class of the closed orbit through
`y` relative to the orbit through `0`; that identification of homology classes is not proved
here, and the labels are used as they are defined. This file computes the orbit zeta function of
`A` with each
periodic orbit labelled by its torsion label and its period, in the Novikov ring
`Nov(K, T × ℤ, N)` with `N (c, n) = n`, over a commutative `ℚ`-algebra `K`. With the Lefschetz
signs `sgn det (1 - Aⁿ)` of the iterates, the result is

`ζ = 1 + P (ζ_A (e^(0, 1)) - 1)`,    `P = |T|⁻¹ ∑_{c ∈ T} e^(c, 0)`,

where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` is the univariate zeta function of `A`
(`AddCircle.orbitZeta_torsionLabel_eq`). Equivalently, for `n ≥ 1` every torsion class
`c ∈ T` receives the same share `[tⁿ] ζ_A / |det (1 - A)|` of the coefficient of `tⁿ`
(`AddCircle.coeff_orbitZeta_torsionLabel`), while the constant term `1` stays at the class `0`.
So the refined zeta function is not the univariate one placed at the class `0`, and passing
to the torsion labels divides each nonconstant coefficient of `ζ_A` evenly among the classes.

The proof runs through the logarithm.

* **Fixed-point form.** The labels multiply along covers (`Matrix.torsionLabel_mul`) and are
  constant along orbits (`Matrix.torsionLabel_smulVecHom`), so the orbit logarithm is the sum of
  `sgn det (1 - Aⁿ) / n · e^(τₙ y, n)` over the points `y` of period `n`
  (`TauCeti.NovikovSeries.hasSum_single_div_orbitLog`).
* **Equidistribution.** Every class of `T` is the label of exactly `|det (1 + A + ⋯ + Aⁿ⁻¹)|`
  points of period `n` (`Matrix.finsum_comp_torsionLabel`), and
  `det (1 - Aⁿ) = det (1 + A + ⋯ + Aⁿ⁻¹) det (1 - A)` (`Matrix.det_one_sub_pow`). So the coefficient
  of the logarithm at `(c, n)` is `det (1 - Aⁿ) / (n |det (1 - A)|)` for every `c`, and the
  logarithm is `P` times the univariate logarithm `∑ det (1 - Aⁿ) tⁿ / n` at `t = e^(0, 1)`.
* **Idempotence.** `P` is idempotent, so `exp (P a) = 1 + P (exp a - 1)`
  (`IsTopologicallyNilpotent.exp_mul_of_isIdempotentElem`).

For Arnold's cat map `T` is trivial and `P = 1`. For `A = !![3, 1; 2, 1]`, with `det A = 1` and
`det (1 - A) = -2`, the group `T` has two elements, and each receives half of every nonconstant
coefficient of `ζ_A = det (1 - t A) / (1 - t)²`.

## Main results

* `AddCircle.orbitZeta_torsionLabel_eq`: the torsion-labelled orbit zeta function is
  `1 + P (ζ_A (e^(0, 1)) - 1)`.
* `AddCircle.coeff_orbitZeta_torsionLabel`: its coefficient at `(c, n)`, `n ≥ 1`, is
  `[tⁿ] ζ_A / |det (1 - A)|`.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Filter Function TauCeti NovikovSeries
open scoped PowerSeries

namespace AddCircle

variable {p : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Torsion labels are constant along the orbits of `x ↦ A • x`. -/
private theorem torsionLabel_iterate (hp : p ≠ 0) (A : GL ι ℤ) {n : ℕ}
    (hn : (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0) (j : ℕ) {y : ι → AddCircle p}
    (hy : y ∈ ((1 - (A : Matrix ι ι ℤ) ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker)
    (hy' : (fun x ↦ A • x)^[j] y ∈ ((1 - (A : Matrix ι ι ℤ) ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
    Matrix.torsionLabel p (A : Matrix ι ι ℤ) n hn hp ⟨_, hy'⟩ =
      Matrix.torsionLabel p (A : Matrix ι ι ℤ) n hn hp ⟨y, hy⟩ := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    have hAy : A • y ∈ ((1 - (A : Matrix ι ι ℤ) ^ n).smulVecHom (AddCircle p) :
        (ι → AddCircle p) →+ (ι → AddCircle p)).ker := by
      rw [generalLinearGroup_smul_eq_smulVecHom]
      exact Matrix.smulVecHom_mem_ker_one_sub_pow _ n hy
    rw [← Matrix.torsionLabel_smulVecHom _ n hn hp ⟨y, hy⟩]
    exact (ih hAy hy').trans
      (congrArg _ (Subtype.ext (generalLinearGroup_smul_eq_smulVecHom p A y)))

/-- The torsion label and the period of a point `y` of period `n > 0` of `x ↦ A • x`. -/
private def periodicLabel (hp : p ≠ 0) {A : GL ι ℤ}
    (hA : ∀ n, 0 < n → (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0)
    (q : {q : ℕ × (ι → AddCircle p) // 0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2}) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ :=
  (Matrix.torsionLabel p (A : Matrix ι ι ℤ) q.val.1 (hA _ q.property.1) hp
    ⟨q.val.2, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 q.property.2⟩, q.val.1)

section Coefficients

variable {G : Type*} [AddCommGroup G] {K : Type*} [CommRing K]

/-- Multiplying by `∑_{c ∈ G} k e^(c, 0)` replaces the coefficient at `(c, n)` by `k` times the
sum of the coefficients at `(c', n)`, `c' ∈ G`. -/
private theorem coeff_finsum_single_mul [Finite G] (k : K)
    (a : NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) (c : G)
    (n : ℤ) :
    ((∑ᶠ c' : G, single (c', (0 : ℤ)) k) * a).coeff (c, n) = k * ∑ᶠ c' : G, a.coeff (c', n) := by
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul, coeff_sum,
    Finset.mul_sum, ← (Equiv.subLeft c).sum_comp]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [coeff_single_mul, Equiv.subLeft_apply, Prod.neg_mk, Prod.mk_add_mk, neg_zero, zero_add,
    neg_add_eq_sub, sub_sub_cancel]

/-- The coefficients of the image of a power series at `t = e^(0, 1)`, summed over the classes
`c' ∈ G`, are its coefficients. -/
private theorem finsum_coeff_ofPowerSeries (f : K⟦X⟧) (n : ℕ) :
    ∑ᶠ c' : G, (ofPowerSeries (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))
      ((0 : G), (1 : ℤ)) (by simp) f).coeff (c', (n : ℤ)) = PowerSeries.coeff n f := by
  refine (finsum_eq_single _ 0 fun c' hc' ↦ coeff_ofPowerSeries_of_forall_nsmul_ne _
    (fun m (hm : m • ((0 : G), (1 : ℤ)) = (c', (n : ℤ))) ↦ hc' ?_) f).trans ?_
  · have := congrArg Prod.fst hm
    simp only [Prod.smul_fst, smul_zero] at this
    exact this.symm
  convert coeff_ofPowerSeries_nsmul (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))
    (γ := ((0 : G), (1 : ℤ))) (by simp) f n using 2
  simp

/-- The image of a power series at `t = e^(0, 1)` has no coefficients in negative periods. -/
private theorem coeff_ofPowerSeries_of_neg (f : K⟦X⟧) (c : G) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))
      ((0 : G), (1 : ℤ)) (by simp) f).coeff (c, n) = 0 :=
  coeff_ofPowerSeries_of_forall_nsmul_ne _ (fun m (hm : m • ((0 : G), (1 : ℤ)) = (c, n)) ↦ by
    have := congrArg Prod.snd hm
    simp only [Prod.smul_snd, nsmul_eq_mul, mul_one] at this
    omega) f

/-- The square of `∑_{c ∈ G} k e^(c, 0)` is `∑_{c ∈ G} |G| k² e^(c, 0)`. -/
private theorem finsum_single_mul_self [Finite G] (k : K) :
    (∑ᶠ c : G, single (c, (0 : ℤ)) k :
        NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) *
      ∑ᶠ c : G, single (c, (0 : ℤ)) k = ∑ᶠ c : G, single (c, (0 : ℤ)) (Nat.card G • (k * k)) := by
  have := Fintype.ofFinite G
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, single_mul_single, Prod.mk_add_mk,
    add_zero, Nat.card_eq_fintype_card]
  -- Each translate `∑_c e^(c + c', 0)` of the averaging element is the averaging element.
  have h (c' : G) : ∑ c : G, (single (c + c', (0 : ℤ)) (k * k) :
      NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) =
      ∑ c : G, single (c, 0) (k * k) :=
    Fintype.sum_equiv (Equiv.addRight c') _ _ fun _ ↦ rfl
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Finset.smul_sum, smul_single]

/-- **The exponential of an averaged power series.** For `P = ∑_{c ∈ G} |G|⁻¹ e^(c, 0)` and a power
series `f` without constant term, `exp (P f(e^(0, 1))) = 1 + P (exp f (e^(0, 1)) - 1)`: `P` is an
idempotent of the nonnegative subring and `f(e^(0, 1))` lies in its positive ideal. -/
private theorem exp_finsum_single_mul_ofPowerSeries [Finite G] [Algebra ℚ K] {f : K⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    NormedSpace.exp ((∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹)) *
      ofPowerSeries (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))
        ((0 : G), (1 : ℤ)) (by simp) f) =
      1 + (∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹)) *
        (ofPowerSeries ((0 : G), (1 : ℤ)) (by simp) ((PowerSeries.exp K).subst f) - 1) := by
  have := Fintype.ofFinite G
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  -- The averaging element is an idempotent of the nonnegative subring.
  have hP : (∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) :
      NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) *
      ∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) =
      ∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) := by
    rw [finsum_single_mul_self]
    refine finsum_congr fun c ↦ congrArg _ ?_
    rw [nsmul_eq_mul, ← map_natCast (algebraMap ℚ K), ← _root_.map_mul, ← _root_.map_mul]
    congr 1
    field_simp
  have hPmem : (∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) :
      NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) ∈
      nonnegSubring K _ := by
    rw [finsum_eq_sum_of_fintype]
    exact Subring.sum_mem _ fun c _ ↦ single_mem_nonnegSubring (by simp) _
  -- The image of `f` lies in the positive ideal, since `f` has no constant term.
  have hLmem := ofPowerSeries_mem_nonnegSubring
    (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ)) (γ := ((0 : G), (1 : ℤ))) (by simp) f
  have hLpos : (⟨_, hLmem⟩ : nonnegSubring K _) ∈ posIdeal K _ := mem_posIdeal.2 fun h hh ↦
    mem_periodFiltration.1 (ofPowerSeries_mem_periodFiltration
      (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ)) (γ := ((0 : G), (1 : ℤ))) (by simp)
      (n := 1) (by simpa using PowerSeries.X_dvd_iff.2 hf)) h (hh.trans_lt (by simp))
  have h := congrArg Subtype.val ((isTopologicallyNilpotent_of_mem_posIdeal' hLpos)
    |>.exp_mul_of_isIdempotentElem (e := ⟨_, hPmem⟩) (Subtype.ext hP))
  rw [ofPowerSeries_subst_exp _ hf]
  simpa only [Subring.coe_mul, coe_exp_nonnegSubring, Subring.coe_add, AddSubgroupClass.coe_sub,
    Subring.coe_one] using h

end Coefficients

section TorsionZeta

variable (hp : p ≠ 0) {A : GL ι ℤ} (hA : ∀ n, 0 < n → (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0)
  (K : Type*) [CommRing K] [Algebra ℚ K]

/-- `|S| sgn (S D) / n = S D / (n |D|)` for `D ≠ 0` and `n ≠ 0`. -/
private theorem natAbs_nsmul_sign_mul_div {S D : ℤ} (hD : D ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    S.natAbs • (((SignType.sign (S * D) : ℤ) : ℚ) / n) = ((S * D : ℤ) : ℚ) / (n * D.natAbs) := by
  have key := Int.sign_mul_natAbs (S * D)
  rw [Int.sign_eq_sign, Int.natAbs_mul] at key
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hD' : (D.natAbs : ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 hD
  rw [nsmul_eq_mul, eq_div_iff (mul_ne_zero hn' hD')]
  conv_rhs => rw [← key]
  push_cast
  field_simp
  push_cast [Nat.cast_natAbs]
  ring

/-- **Equidistribution in the fixed-point sum.** The points of period `n > 0`, each contributing
`sgn det (1 - Aⁿ) / n` at its torsion label and period, contribute
`det (1 - Aⁿ) / (n |det (1 - A)|)` at `(c, n)`, for every torsion class `c`. -/
private theorem finsum_coeff_single_periodicLabel {n : ℕ} (hn : 0 < n)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    ∑ᶠ q : {q : ℕ × (ι → AddCircle p) // 0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2},
      (single (periodicLabel hp hA q) (algebraMap ℚ K
        ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ q.val.1).det : ℤ) / q.val.1)) :
        NovikovSeries K _ ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))).coeff
        (c, (n : ℤ)) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ) ^ n).det /
        (n * (1 - (A : Matrix ι ι ℤ)).det.natAbs)) := by
  classical
  -- Only the pairs `(n, y)` contribute at `(c, n)`; they are the points of the kernel of `1 - Aⁿ`.
  let e : ((1 - (A : Matrix ι ι ℤ) ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker →
      {q : ℕ × (ι → AddCircle p) // 0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2} :=
    fun y ↦ ⟨(n, y), hn, (isPeriodicPt_generalLinearGroup_smul_iff p A n).2 y.property⟩
  have he : Injective e := fun y y' h ↦ Subtype.ext (congrArg (fun q ↦ q.val.2) h)
  have hsupp : (support fun q : {q : ℕ × (ι → AddCircle p) //
      0 < q.1 ∧ IsPeriodicPt (fun x ↦ A • x) q.1 q.2} ↦
      (single (periodicLabel hp hA q) (algebraMap ℚ K
        ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ q.val.1).det : ℤ) / q.val.1)) :
        NovikovSeries K _ ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))).coeff
        (c, (n : ℤ))) ⊆ Set.range e := by
    rintro ⟨⟨m, y⟩, hm, hy⟩ hq
    obtain rfl : m = n := by
      by_contra hmn
      refine hq (coeff_single_of_ne (fun h ↦ hmn ?_) _)
      have := congrArg Prod.snd h
      simp only [periodicLabel] at this
      omega
    exact ⟨⟨y, (isPeriodicPt_generalLinearGroup_smul_iff p A m).1 hy⟩, rfl⟩
  rw [← Set.indicator_eq_self.2 hsupp, ← finsum_mem_def, finsum_mem_range he]
  -- Each point `y` of period `n` contributes at its torsion label `τₙ y`.
  have hterm (y : ((1 - (A : Matrix ι ι ℤ) ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
      (single (periodicLabel hp hA (e y)) (algebraMap ℚ K
        ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (e y).val.1).det : ℤ) / (e y).val.1)) :
        NovikovSeries K _ ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))).coeff
        (c, (n : ℤ)) =
      if Matrix.torsionLabel p (A : Matrix ι ι ℤ) n (hA n hn) hp y = c then
        algebraMap ℚ K ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ n).det : ℤ) / n) else 0 := by
    rw [coeff_single, Pi.single_apply]
    simp only [periodicLabel, e, Prod.mk.injEq, and_true, eq_comm (a := c)]
  simp only [hterm]
  rw [Matrix.finsum_comp_torsionLabel (A : Matrix ι ι ℤ) n (hA n hn) hp
    (fun c' ↦ if c' = c then
      algebraMap ℚ K ((SignType.sign (1 - (A : Matrix ι ι ℤ) ^ n).det : ℤ) / n) else 0),
    finsum_eq_single _ c fun _ h ↦ ite_eq_right h, ite_eq_left rfl, ← map_nsmul]
  congr 1
  -- `|det (1 + ⋯ + Aⁿ⁻¹)| sgn det (1 - Aⁿ) = det (1 - Aⁿ) / |det (1 - A)|`, since
  -- `det (1 - Aⁿ) = det (1 + ⋯ + Aⁿ⁻¹) det (1 - A)`.
  rw [Matrix.det_one_sub_pow]
  exact natAbs_nsmul_sign_mul_div (Matrix.det_one_sub_ne_zero_of_pow (hA n hn)) hn.ne'

variable {κ : Type*} {x : κ → ι → AddCircle p} {d : κ → ℕ}
  (hxd : ∀ i, IsPeriodicPt (fun y ↦ A • y) (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod (fun y ↦ A • y) (x i) = d i)
  (hrep : ∀ y ∈ periodicPts (fun y : ι → AddCircle p ↦ A • y),
    ∃! i, ∃ j, (fun y ↦ A • y)^[j] (x i) = y)

include hmin hrep in
/-- **The torsion-labelled orbit logarithm.** Under the hypotheses of
`AddCircle.orbitZeta_torsionLabel_eq`, the orbit logarithm is
`(∑_{c ∈ T} |det (1 - A)|⁻¹ e^(c, 0)) (∑_{n ≥ 1} det (1 - Aⁿ) e^(0, n) / n)`. -/
private theorem orbitLog_torsionLabel_eq :
    orbitLog K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
      (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
        ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
      (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det) =
      (∑ᶠ c, single (c, 0) (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        ofPowerSeries (0, 1) (by simp)
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K)) := by
  -- The group of torsion labels is the cokernel of `1 - A`, a finite group.
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
      (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))
  have hx : Injective x :=
    injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  have hfin : Tendsto (fun i ↦ (d i : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_cofinite_atTop_of_finite_ptsOfPeriod
      (fun n hn ↦ (finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn)) hx hxd hd)
  -- The fixed-point form of the orbit logarithm, with the labels of `periodicLabel`.
  have hs := hasSum_single_div_orbitLog K hmin hd hrep
    (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
    (γ := fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
      ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
    (fun i ↦ by simp [hd i]) (by simpa using hfin) (periodicLabel hp hA)
    (fun q ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ q.val.1).det)
    (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det) (fun i k j h ↦ ?_)
    fun _ _ _ _ ↦ rfl
  swap
  · -- The `(k + 1)`-fold iterate of the orbit of `x i`, read at `A^j x i`, has label
    -- `(k + 1) • (τ_(d i) (x i), d i)`.
    have hx0 := (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)
    refine Prod.ext ((torsionLabel_iterate hp A (hA _ h.1) j
      (Matrix.ker_smulVecHom_one_sub_pow_le_mul _ (d i) (k + 1) hx0) _).trans
        (Matrix.torsionLabel_mul _ (d i) (k + 1) _ hp ⟨x i, hx0⟩)) ?_
    simp [periodicLabel, mul_comm]
  ext ⟨c, n⟩
  rw [coeff_eq_finsum_of_hasSum hs, coeff_finsum_single_mul]
  rcases lt_or_ge 0 n with hn | hn
  · -- By equidistribution, every class `c` receives `det (1 - Aⁿ) / (n |det (1 - A)|)`.
    lift n to ℕ using hn.le
    rw [finsum_coeff_single_periodicLabel hp hA K (by exact_mod_cast hn),
      finsum_coeff_ofPowerSeries, PowerSeries.coeff_mk, Algebra.smul_def, ← mul_assoc,
      ← _root_.map_mul, ← map_intCast (algebraMap ℚ K), ← _root_.map_mul]
    congr 1
    field_simp
  · -- No point has a nonpositive period.
    rw [finsum_eq_zero_of_forall_eq_zero fun q ↦ coeff_single_of_ne
      (fun h ↦ by have := congrArg Prod.snd h; simp [periodicLabel] at this; omega) _]
    rcases hn.lt_or_eq with hn | rfl
    · simp [coeff_ofPowerSeries_of_neg _ _ hn]
    · rw [show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, finsum_coeff_ofPowerSeries,
        PowerSeries.coeff_mk, Nat.cast_zero, inv_zero, zero_smul, mul_zero]

include hmin hrep in
/-- **The orbit zeta function of a linear torus automorphism, refined by torsion labels.** Let
`A ∈ GL(ι, ℤ)` act on the torus `ι → AddCircle p`, `p ≠ 0`, with `det (1 - Aⁿ) ≠ 0` for every
`n ≥ 1`, let `x i` be points of least periods `d i`, one on each periodic orbit of `x ↦ A • x`,
and let `T = ℤⁱ / (1 - A) ℤⁱ`. Label the orbit of `x i` by its torsion label and its period
`(τ_(d i) (x i), d i) ∈ T × ℤ`, and its iterates by the Lefschetz signs `sgn det (1 - Aⁿ)`. Over a
commutative `ℚ`-algebra `K`, the orbit zeta function in `Nov(K, T × ℤ, N)`, `N (c, n) = n`, is

`1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(c, 0)) (ζ_A (e^(0, 1)) - 1)`,

where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` is the univariate zeta function of `A`. -/
theorem orbitZeta_torsionLabel_eq :
    orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
        (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
          ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
        (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det) =
      1 + (∑ᶠ c, single (c, 0) (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        (ofPowerSeries (0, 1) (by simp) ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) - 1) := by
  -- The group of torsion labels is the cokernel of `1 - A`, a finite group.
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
      (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))
  have hcard :
      Nat.card ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) =
        (1 - (A : Matrix ι ι ℤ)).det.natAbs :=
    Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det (1 - (A : Matrix ι ι ℤ))
  rw [orbitZeta_def, orbitLog_torsionLabel_eq hp hA K hxd hd hmin hrep, ← hcard]
  exact exp_finsum_single_mul_ofPowerSeries (by simp)

include hmin hrep in
/-- **Each torsion class receives an equal share.** Under the hypotheses of
`AddCircle.orbitZeta_torsionLabel_eq`, for `n ≥ 1` and every torsion class `c ∈ ℤⁱ / (1 - A) ℤⁱ`,
the coefficient of the torsion-labelled orbit zeta function at `(c, n)` is
`[tⁿ] ζ_A / |det (1 - A)|`, where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`. -/
theorem coeff_orbitZeta_torsionLabel
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) {n : ℕ}
    (hn : 0 < n) :
    (orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
        (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i)) hp
          ⟨x i, (isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hxd i)⟩, (d i : ℤ)))
        (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det)).coeff (c, (n : ℤ)) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff n ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  classical
  -- The group of torsion labels is the cokernel of `1 - A`, a finite group.
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
      (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))
  rw [orbitZeta_torsionLabel_eq hp hA K hxd hd hmin hrep, coeff_add, coeff_one,
    ite_eq_right (by simp [hn.ne']), zero_add, ← _root_.map_one (ofPowerSeries _ _),
    ← _root_.map_sub, coeff_finsum_single_mul, finsum_coeff_ofPowerSeries, _root_.map_sub,
    PowerSeries.coeff_one, ite_eq_right hn.ne', sub_zero]
  -- The remaining goal is the positivity of the period of `e^(0, 1)`.
  simp

end TorsionZeta

end AddCircle
