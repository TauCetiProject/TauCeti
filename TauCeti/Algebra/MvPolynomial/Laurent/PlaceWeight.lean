/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.BKKNondegenerate
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.Algebra.MvPolynomial.Laurent.Branch
import TauCeti.Algebra.MvPolynomial.Laurent.TorusMultiplicity
import TauCeti.Data.Finsupp.Weight
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic

/-!
# Weights of places along a curve in the torus

Let `F` be a field over `k`, for instance the function field of a curve, and let
`φ : LaurentRing k K →ₐ[k] F` be an algebra map, that is, a point of the torus `(Fˣ)^K`. If `F` is
the function field of a curve in the torus, `φ` restricts Laurent polynomials to the curve. The
**weight** `TauCeti.LaurentRing.placeWeight φ P` of a place `P` of `F ∣ k` is the vector of orders
at `P` of the coordinates `φ xᵢ`. It is `0` when `P` lies over a point of the torus, and otherwise
`P` is a point at infinity of the curve, whose weight says in which direction the curve leaves the
torus.

At a rational place the Laurent expansion turns `φ` into a branch, so initial forms control orders:
if the initial form of `f` for the weight of `P` does not vanish at the leading coefficients of the
coordinates, the order of `φ f` at `P` is the least weight of the exponents of `f`. This is so at
all places of nonzero weight if `f` is a member of a system satisfying Bernstein's non-degeneracy
condition and `φ` kills its other members.

For a primitive integer vector `ν`, `TauCeti.LaurentRing.endDegree φ ν` counts the places whose
weight is a positive multiple `d ν` of `ν`, with multiplicity `d` and the degree of the place; for a
curve it is the multiplicity of the ray of `ν` in the tropicalization of the curve. If the orders of
`φ f` at the places of nonzero weight are the least weights, the vanishing of the degree of the
divisor of `φ f` becomes a formula for the number of its zeros in the torus:

`∑_{P of weight 0} deg P · ord_P (φ f) = -∑_{ν primitive} minWeight ν (supp f) · endDegree φ ν`.

For `F = k(x)` and `φ` the inclusion of the Laurent polynomials in one variable `x`, it says that
the number of nonzero roots of `f`, with multiplicity, is the largest exponent of `f` minus the
smallest one.

## Main definitions

* `TauCeti.LaurentRing.placeWeight φ P`: the orders at `P` of the images of the variables.
* `TauCeti.LaurentRing.endDegree φ ν`: the number of places with weight in the direction `ν`,
  counted with multiplicity.

## Main results

* `TauCeti.LaurentRing.placeWeight_eq_zero_iff`: a place has weight `0` if and only if every Laurent
  polynomial is regular there.
* `TauCeti.LaurentRing.IsBKKNondegenerate.ord_apply_eq_minWeight`: orders at the places of nonzero
  weight are least weights, under Bernstein's non-degeneracy condition.
* `TauCeti.LaurentRing.existsUnique_forall_valuation_apply_sub_lt_one`: a rational place of weight
  `0` is centred at a unique point of the torus.
* `TauCeti.LaurentRing.natCast_endDegree_eq_finsum_ord`: the multiplicity `d` of a place is the
  order of a monomial.
* `TauCeti.LaurentRing.finsum_degree_mul_ord_eq_neg_finsum_endDegree`: the displayed formula.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Proposition 3.20 and Corollary 3.21.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd edition, Theorem 1.4.11, for the degree
  of a principal divisor.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {k F K : Type*} [Field k] [Field F] [Algebra k F]

/-- The **weight of a place** `P` along an algebra map `φ` from the Laurent ring to `F`: the vector
of the orders at `P` of the images `φ xᵢ` of the variables. -/
noncomputable def placeWeight (φ : LaurentRing k K →ₐ[k] F) (P : Place k F) : K → ℤ :=
  fun i ↦ P.ord (φ (X i))

@[simp]
theorem placeWeight_apply (φ : LaurentRing k K →ₐ[k] F) (P : Place k F) (i : K) :
    placeWeight φ P i = P.ord (φ (X i)) :=
  (rfl)

/-- The image under `φ` of the monomial `x^α` has order `⟨ν, α⟩` at a place of weight `ν`. -/
@[simp]
theorem ord_apply_single_one (φ : LaurentRing k K →ₐ[k] F) (P : Place k F) (α : K →₀ ℤ) :
    P.ord (φ (single α 1)) = Finsupp.weight (placeWeight φ P) α := by
  have hne (i : K) : φ (X i) ≠ 0 := ((isUnit_X i).map φ).ne_zero
  rw [apply_single_one_eq_prod, Finsupp.prod, P.ord_prod _ fun i _ ↦ zpow_ne_zero _ (hne i),
    Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- A place has weight `0` if and only if the image of every Laurent polynomial is regular there. -/
theorem placeWeight_eq_zero_iff (φ : LaurentRing k K →ₐ[k] F) (P : Place k F) :
    placeWeight φ P = 0 ↔ ∀ f, φ f ∈ P.integers := by
  refine ⟨fun h f ↦ ?_, fun h ↦ funext fun i ↦ le_antisymm ?_
    (P.mem_integers_iff_ord_nonneg.1 (h (X i)))⟩
  · induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single α c =>
      rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul, Algebra.smul_def]
      refine mul_mem (P.algebraMap_mem_integers c) (P.mem_integers_iff_ord_nonneg.2 ?_)
      simp [h, Finsupp.weight_apply]
  · have := P.mem_integers_iff_ord_nonneg.1 (h (single (Finsupp.single i (-1)) 1))
    simpa [Finsupp.weight_single] using this

/-- **Orders and initial forms.** At a rational place `P` of weight `ν` there is a point `x` of the
torus, given by the leading coefficients of the images of the variables, such that `φ f` has order
the least `ν`-weight of the exponents of `f` for every Laurent polynomial `f` whose initial form for
`ν` does not vanish at `x`. -/
theorem exists_forall_ord_apply_eq_minWeight (φ : LaurentRing k K →ₐ[k] F) {P : Place k F}
    (hP : P.degree = 1) :
    ∃ x : K → kˣ, ∀ f, aeval x (initialForm (placeWeight φ P) f) ≠ 0 →
      φ f ≠ 0 ∧ P.ord (φ f) = minWeight (placeWeight φ P) f.coeff.support := by
  obtain ⟨t, ht⟩ := P.ord_surjective 1
  have hord (z : F) : (P.laurentSeriesExpansion hP ht z).order = P.ord z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have h := P.valuation_laurentSeriesExpansion hP ht z
    rw [LaurentSeries.valuation_eq_exp_neg_order ((map_ne_zero _).mpr hz),
      P.valuation_eq_exp_neg_ord hz, WithZero.exp_inj, neg_inj] at h
    exact h
  set ψ := (P.laurentSeriesExpansion hP ht).comp φ with hψ
  have hw : branchWeight ψ = placeWeight φ P := funext fun i ↦ by simp [hψ, hord]
  refine ⟨branchLeadingCoeff ψ, fun f hf ↦ ?_⟩
  rw [← hw] at hf ⊢
  refine ⟨fun h ↦ hf (aeval_initialForm_eq_zero_of_apply_eq_zero ψ (by simp [hψ, h])), ?_⟩
  rw [← order_apply_eq_minWeight ψ hf, hψ, AlgHom.comp_apply, hord]

/-- If `f` satisfies Bernstein's non-degeneracy condition and `φ` kills all its members other than
`f i`, the order of `φ (f i)` at a rational place of nonzero weight `ν` is the least `ν`-weight of
the exponents of `f i`. -/
theorem IsBKKNondegenerate.ord_apply_eq_minWeight {ι : Type*} {f : ι → LaurentRing k K}
    (hf : IsBKKNondegenerate f) {i : ι} {φ : LaurentRing k K →ₐ[k] F}
    (hφ : ∀ j, j ≠ i → φ (f j) = 0) {P : Place k F} (hP : P.degree = 1)
    (hw : placeWeight φ P ≠ 0) :
    P.ord (φ (f i)) = minWeight (placeWeight φ P) (f i).coeff.support := by
  obtain ⟨x, hx⟩ := exists_forall_ord_apply_eq_minWeight φ hP
  obtain ⟨j, hj⟩ := isBKKNondegenerate_iff.1 hf _ hw x
  obtain rfl : j = i := by_contra fun h ↦ (hx _ hj).1 (hφ j h)
  exact (hx _ hj).2

/-- A rational place of weight `0` is centred at a unique point `x` of the torus: the value of `φ f`
at the place is `f(x)`, for every Laurent polynomial `f`. -/
theorem existsUnique_forall_valuation_apply_sub_lt_one (φ : LaurentRing k K →ₐ[k] F) {P : Place k F}
    (hP : P.degree = 1) (hw : placeWeight φ P = 0) :
    ∃! x : K → kˣ, ∀ f, P.valuation (φ f - algebraMap k F (aeval x f)) < 1 := by
  obtain ⟨x, hx⟩ := exists_forall_ord_apply_eq_minWeight φ hP
  simp only [hw, initialForm_zero_left, minWeight_zero_left] at hx
  have hx' (f : LaurentRing k K) : P.valuation (φ f - algebraMap k F (aeval x f)) < 1 := by
    -- `φ f` has a value `c` at `P`, and `f - c` has a zero at `P`, so it vanishes at `x`
    obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.1 hP _
      ((placeWeight_eq_zero_iff φ P).1 hw f)
    suffices h : aeval x f = c by rwa [h]
    by_contra hne
    have h := hx (f - algebraMap k _ c) (by simpa [sub_eq_zero] using hne)
    rw [map_sub, AlgHom.commutes] at h
    exact ((P.valuation_lt_one_iff_ord_pos h.1).1 hc).ne' h.2
  refine ⟨x, hx', fun y hy ↦ torusIdeal_injective (Ideal.ext fun f ↦ ?_)⟩
  rw [mem_torusIdeal, mem_torusIdeal, P.eq_of_valuation_sub_lt_one (hy f) (hx' f)]

/-- The **degree of the ends** of `φ` in the direction of an integer vector `ν`: the number of
places of `F ∣ k` whose weight is a positive multiple `d ν` of `ν`, counted with multiplicity `d`
and with their degrees. For a primitive vector `ν` and the function field of a curve in the torus,
this is the multiplicity of the ray of `ν` in the tropicalization of the curve. -/
noncomputable def endDegree (φ : LaurentRing k K →ₐ[k] F) (ν : K → ℤ) : ℕ :=
  ∑ᶠ (P : Place k F) (d : ℕ) (_ : placeWeight φ P = d • ν), d * P.degree

theorem endDegree_def (φ : LaurentRing k K →ₐ[k] F) (ν : K → ℤ) :
    endDegree φ ν = ∑ᶠ (P : Place k F) (d : ℕ) (_ : placeWeight φ P = d • ν), d * P.degree :=
  (rfl)

/-- If `⟨ν, β⟩ = 1`, the multiplicity of an end in the direction `ν` is the order of the monomial
`x^β`. -/
theorem natCast_endDegree_eq_finsum_ord (φ : LaurentRing k K →ₐ[k] F) {ν : K → ℤ} {β : K →₀ ℤ}
    (hβ : Finsupp.weight ν β = 1) :
    (endDegree φ ν : ℤ) = ∑ᶠ (P : Place k F) (_ : ∃ d : ℕ, placeWeight φ P = d • ν),
      (P.degree : ℤ) * P.ord (φ (single β 1)) := by
  classical
  have hd {P : Place k F} {d : ℕ} (h : placeWeight φ P = d • ν) : P.ord (φ (single β 1)) = d := by
    rw [ord_apply_single_one, h, Finsupp.weight_smul_left, hβ, nsmul_one]
  rw [endDegree_def, ← Nat.coe_castAddMonoidHom,
    AddMonoidHom.map_finsum_of_injective _ Nat.cast_injective]
  refine finsum_congr fun P ↦ ?_
  simp only [finsum_eq_if]
  split_ifs with h
  · obtain ⟨d, h⟩ := h
    rw [finsum_eq_single _ d fun e he ↦ ite_eq_right fun h' ↦
      he (by exact_mod_cast (hd h').symm.trans (hd h)), ite_eq_left h, hd h]
    simp [mul_comm]
  · rw [finsum_eq_zero_of_forall_eq_zero fun d ↦ ite_eq_right fun h' ↦ h ⟨d, h'⟩, map_zero]

/-- Only finitely many places of a function field have nonzero weight. -/
theorem finite_setOf_placeWeight_ne_zero [Finite K] (hF : IsFunctionField k F)
    (φ : LaurentRing k K →ₐ[k] F) : {P : Place k F | placeWeight φ P ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun i ↦ Place.finite_setOf_ord_ne_zero hF (φ (X i))).subset
    fun P hP ↦ ?_
  simpa [funext_iff] using hP

/-- A positive multiple `d₀ ν₀` of a primitive vector `ν₀` is a multiple `d ν` of a primitive vector
`ν` only for `ν = ν₀` and `d = d₀`. -/
private theorem finsum_eq_nsmul_mul {w ν₀ ν : K → ℤ} {d₀ : ℕ} (hd₀ : 0 < d₀) (hν₀ : IsPrimitive ν₀)
    (hw : w = d₀ • ν₀) (hν : IsPrimitive ν) (m : ℕ) [Decidable (ν = ν₀)] :
    ∑ᶠ (d : ℕ) (_ : w = d • ν), d * m = if ν = ν₀ then d₀ * m else 0 := by
  classical
  have key {d : ℕ} (hd : w = d • ν) : ν = ν₀ ∧ d = d₀ := by
    rw [hw, ← natCast_zsmul, ← natCast_zsmul] at hd
    have hd0 : 0 < (d : ℤ) := by
      rcases d.eq_zero_or_pos with rfl | h
      · rw [Nat.cast_zero, zero_smul] at hd
        exact absurd ((smul_eq_zero.1 hd).resolve_left (by exact_mod_cast hd₀.ne')) hν₀.ne_zero
      · exact_mod_cast h
    obtain rfl := hν₀.eq_of_pos_zsmul_eq hν (by exact_mod_cast hd₀) hd0 hd
    exact ⟨rfl, by exact_mod_cast (hν.zsmul_left_injective hd).symm⟩
  simp only [finsum_eq_if]
  rw [finsum_eq_single _ d₀ fun d hd ↦ ite_eq_right fun h ↦ hd (key h).2]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (key h₁).1 h₂
  · exact absurd (h₂ ▸ hw) h₁
  · rfl

/-- The degree of the ends in a primitive direction as a sum over any finite set that contains the
places of nonzero weight. -/
private theorem endDegree_eq_sum {φ : LaurentRing k K →ₐ[k] F} {ν : K → ℤ} (hν : IsPrimitive ν)
    {s : Finset (Place k F)} (hs : ∀ P, placeWeight φ P ≠ 0 → P ∈ s) :
    endDegree φ ν = ∑ P ∈ s, ∑ᶠ (d : ℕ) (_ : placeWeight φ P = d • ν), d * P.degree := by
  classical
  refine finsum_eq_sum_of_support_subset _ fun P hP ↦ hs P fun h0 ↦ hP ?_
  simp only [finsum_eq_if]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ite_eq_right_iff.2 fun hd ↦ ?_
  rw [h0, ← natCast_zsmul, eq_comm, ← zero_zsmul ν] at hd
  rw [Nat.cast_eq_zero.1 (hν.zsmul_left_injective hd), zero_mul]

/-- A function field has ends in only finitely many primitive directions. -/
theorem finite_setOf_isPrimitive_and_endDegree_ne_zero [Finite K] (hF : IsFunctionField k F)
    (φ : LaurentRing k K →ₐ[k] F) : {ν | IsPrimitive ν ∧ endDegree φ ν ≠ 0}.Finite := by
  classical
  have hs := finite_setOf_placeWeight_ne_zero hF φ
  choose! d ν₀ hd hν₀ hw using fun (P : Place k F) (hP : placeWeight φ P ≠ 0) ↦
    exists_eq_nsmul_isPrimitive hP
  refine (hs.image ν₀).subset fun ν ⟨hν, h⟩ ↦ ?_
  rw [endDegree_eq_sum hν (s := hs.toFinset) fun P hP ↦ hs.mem_toFinset.2 hP] at h
  obtain ⟨P, hP, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hs.mem_toFinset] at hP
  rw [finsum_eq_nsmul_mul (hd P hP) (hν₀ P hP) (hw P hP) hν, ite_ne_right_iff] at hne
  exact ⟨P, hP, hne.1.symm⟩

/-- **Zeros in the torus and ends at infinity.** Let `F` be a function field over `k`, and let `f`
be a Laurent polynomial such that the order of `φ f` at every place of nonzero weight is the least
weight of the exponents of `f`. Then the zeros and poles of `φ f` at the places of weight `0`, with
their orders and degrees, number `-∑_ν minWeight ν (supp f) · endDegree φ ν`, where `ν` runs over
the primitive integer vectors. -/
theorem finsum_degree_mul_ord_eq_neg_finsum_endDegree [Finite K] (hF : IsFunctionField k F)
    (φ : LaurentRing k K →ₐ[k] F) {f : LaurentRing k K}
    (hf : ∀ P : Place k F, placeWeight φ P ≠ 0 →
      P.ord (φ f) = minWeight (placeWeight φ P) f.coeff.support) :
    ∑ᶠ (P : Place k F) (_ : placeWeight φ P = 0), (P.degree : ℤ) * P.ord (φ f) =
      -∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), minWeight ν f.coeff.support * (endDegree φ ν : ℤ) := by
  classical
  have hs := finite_setOf_placeWeight_ne_zero hF φ
  have hord := Place.finite_setOf_ord_ne_zero hF (φ f)
  have hprod : ∑ᶠ P : Place k F, (P.degree : ℤ) * P.ord (φ f) = 0 := by
    rcases eq_or_ne (φ f) 0 with h | h
    · simp [h]
    · simpa only [mul_comm, Units.val_mk0] using Divisor.finsum_ord_mul_degree hF (Units.mk0 _ h)
  -- the places of nonzero weight, grouped by the primitive vectors on the rays of their weights
  have hinf : ∑ P ∈ hs.toFinset, (P.degree : ℤ) * P.ord (φ f) =
      ∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), minWeight ν f.coeff.support * (endDegree φ ν : ℤ) := by
    choose! d ν₀ hd hν₀ hw using fun (P : Place k F) (hP : placeWeight φ P ≠ 0) ↦
      exists_eq_nsmul_isPrimitive hP
    have hterm (ν : K → ℤ) :
        ∑ᶠ (_ : IsPrimitive ν), minWeight ν f.coeff.support * (endDegree φ ν : ℤ) =
          ∑ P ∈ hs.toFinset, if ν = ν₀ P then (P.degree : ℤ) * P.ord (φ f) else 0 := by
      rw [finsum_eq_if]
      split_ifs with hν
      · rw [endDegree_eq_sum hν (s := hs.toFinset) fun P hP ↦ hs.mem_toFinset.2 hP, Nat.cast_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        rw [hs.mem_toFinset] at hP
        rw [finsum_eq_nsmul_mul (hd P hP) (hν₀ P hP) (hw P hP) hν]
        split_ifs with h
        · rw [hf P hP, hw P hP, ← h, minWeight_nsmul_left]
          push_cast
          ring
        · simp
      · refine (Finset.sum_eq_zero fun P hP ↦ ite_eq_right ?_).symm
        rintro rfl
        exact hν (hν₀ P (hs.mem_toFinset.1 hP))
    rw [finsum_congr hterm, finsum_sum_comm]
    swap
    · exact fun P _ ↦ (Set.finite_singleton (ν₀ P)).subset fun ν h ↦
        by_contra fun hne ↦ h (ite_eq_right hne)
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [finsum_eq_single _ (ν₀ P) fun ν h ↦ ite_eq_right h, ite_eq_left rfl]
  rw [← hinf, eq_neg_iff_add_eq_zero, ← hprod]
  have hinf' : ∑ P ∈ hs.toFinset, (P.degree : ℤ) * P.ord (φ f) =
      ∑ᶠ (P : Place k F) (_ : placeWeight φ P ≠ 0), (P.degree : ℤ) * P.ord (φ f) :=
    (finsum_cond_eq_sum_of_cond_iff _ fun _ ↦ hs.mem_toFinset.symm).symm
  rw [hinf', ← finsum_add_distrib]
  · refine finsum_congr fun P ↦ ?_
    by_cases h : placeWeight φ P = 0 <;> simp [h]
  all_goals
    refine hord.subset fun P hP h0 ↦ hP ?_
    simp [h0]

end TauCeti.LaurentRing
