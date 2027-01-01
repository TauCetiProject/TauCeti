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
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.MvPolynomial.Laurent.Branch
import TauCeti.Algebra.MvPolynomial.Laurent.TorusMultiplicity
import TauCeti.Data.Finsupp.Weight
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic

/-!
# Weights of places along a curve in the torus

Let `F` be a field over `k` and let `φ : LaurentRing k K →ₐ[k] F` be an algebra map, that is, a
point of the torus `(Fˣ)^K`. The case to have in mind is that `F` is the function field of an
integral curve `C` in the torus over `k` and `φ` is the restriction of Laurent polynomials to `C`.
The **weight** `AlgHom.placeWeight φ P` of a place `P` of `F ∣ k` is the vector of orders at `P` of
the coordinates `φ xᵢ`. For the restriction to `C`, it is `0` when `P` lies over a point of `C`, and
otherwise `P` is a point at infinity of `C`, whose weight says in which direction `C` leaves the
torus.

At a rational place the Laurent expansion turns `φ` into a branch, so initial forms control orders:
if the initial form of `f` for the weight of `P` does not vanish at the leading coefficients of the
coordinates, the order of `φ f` at `P` is the least weight of the exponents of `f`. This is so at
all rational places of nonzero weight if `f` is a member of a system satisfying Bernstein's
non-degeneracy condition and `φ` kills its other members.

For a primitive integer vector `ν`, `AlgHom.endDegree φ ν` counts the places whose weight is a
positive multiple `d ν` of `ν`, with multiplicity `d` and the degree of the place. For the
restriction to a curve `C` over an algebraically closed field, it is the multiplicity of the ray of
`ν` in the tropicalization of `C`.

Let `F` be a function field of one variable over `k` and let the variables be finite in number. If
the orders of `φ f` at the places of nonzero weight are the least weights, then

`∑_{P of weight 0} deg P · ord_P (φ f) = -∑_{ν primitive} minWeight ν (supp f) · endDegree φ ν`.

For `φ f ≠ 0` this is the vanishing of the degree of the principal divisor of `φ f`, and as `φ f` is
regular at the places of weight `0`, the left side is the number of its zeros there, with their
orders and degrees. If `φ f = 0`, all orders are `0` by convention and the formula reads `0 = 0`.

For `F = k(x)` and `φ` the inclusion of the Laurent polynomials in one variable `x`, it says that
the number of nonzero roots of `f ≠ 0` in an algebraic closure of `k`, with multiplicity, is the
largest exponent of `f` minus the smallest one.

## Main definitions

* `AlgHom.placeWeight φ P`: the orders at `P` of the images of the variables.
* `AlgHom.endDegree φ ν`: the number of places with weight in the direction `ν`,
  counted with multiplicity.

## Main results

* `AlgHom.placeWeight_eq_zero_iff`: a place has weight `0` if and only if every Laurent
  polynomial is regular there.
* `TauCeti.LaurentRing.IsBKKNondegenerate.ord_apply_eq_minWeight`: orders at the rational
  places of nonzero weight are least weights, under Bernstein's non-degeneracy condition.
* `AlgHom.existsUnique_forall_valuation_apply_sub_lt_one`: a rational place of weight `0` is centred
  at a unique point of the torus.
* `AlgHom.endDegree_eq_sum`: `endDegree φ ν` as a sum over any finite set that contains the
  places of nonzero weight.
* `AlgHom.natCast_endDegree_eq_finsum_ord`: if `⟨ν, β⟩ = 1`, then `endDegree φ ν` is the sum of
  `deg P · ord_P (φ x^β)` over the places `P` whose weight is a natural multiple of `ν`.
* `AlgHom.finsum_degree_mul_ord_eq_neg_finsum_endDegree`: the displayed formula.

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
noncomputable def _root_.AlgHom.placeWeight (φ : LaurentRing k K →ₐ[k] F) (P : Place k F) : K → ℤ :=
  fun i ↦ P.ord (φ (X i))

@[simp]
theorem _root_.AlgHom.placeWeight_apply (φ : LaurentRing k K →ₐ[k] F) (P : Place k F) (i : K) :
    φ.placeWeight P i = P.ord (φ (X i)) :=
  (rfl)

/-- The image under `φ` of the monomial `x^α` has order `⟨ν, α⟩` at a place of weight `ν`. -/
@[simp]
theorem _root_.AlgHom.ord_apply_single_one (φ : LaurentRing k K →ₐ[k] F) (P : Place k F)
    (α : K →₀ ℤ) :
    P.ord (φ (single α 1)) = Finsupp.weight (φ.placeWeight P) α := by
  have hne (i : K) : φ (X i) ≠ 0 := ((isUnit_X i).map φ).ne_zero
  rw [apply_single_one_eq_prod, Finsupp.prod, P.ord_prod _ fun i _ ↦ zpow_ne_zero _ (hne i),
    Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- A place has weight `0` if and only if the image of every Laurent polynomial is regular there. -/
theorem _root_.AlgHom.placeWeight_eq_zero_iff (φ : LaurentRing k K →ₐ[k] F) (P : Place k F) :
    φ.placeWeight P = 0 ↔ ∀ f, φ f ∈ P.integers := by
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
torus such that, for every Laurent polynomial `f` whose initial form for `ν` does not vanish at `x`,
`φ f` is nonzero and its order at `P` is the least `ν`-weight of the exponents of `f`. -/
theorem _root_.AlgHom.exists_forall_ord_apply_eq_minWeight (φ : LaurentRing k K →ₐ[k] F)
    {P : Place k F} (hP : P.degree = 1) :
    ∃ x : K → kˣ, ∀ f, aeval x (initialForm (φ.placeWeight P) f) ≠ 0 →
      φ f ≠ 0 ∧ P.ord (φ f) = minWeight (φ.placeWeight P) f.coeff.support := by
  obtain ⟨t, ht⟩ := P.ord_surjective 1
  set ψ := (P.laurentSeriesExpansion hP ht).comp φ with hψ
  have hw : branchWeight ψ = φ.placeWeight P := funext fun i ↦ by simp [hψ]
  refine ⟨branchLeadingCoeff ψ, fun f hf ↦ ?_⟩
  rw [← hw] at hf ⊢
  refine ⟨fun h ↦ hf (aeval_initialForm_eq_zero_of_apply_eq_zero ψ (by simp [hψ, h])), ?_⟩
  rw [← ψ.order_apply_eq_minWeight hf, hψ, AlgHom.comp_apply, P.order_laurentSeriesExpansion]

/-- If `f` satisfies Bernstein's non-degeneracy condition and `φ` kills all its members other than
`f i`, the order of `φ (f i)` at a rational place of nonzero weight `ν` is the least `ν`-weight of
the exponents of `f i`. -/
theorem IsBKKNondegenerate.ord_apply_eq_minWeight {ι : Type*} {f : ι → LaurentRing k K}
    (hf : IsBKKNondegenerate f) {i : ι} {φ : LaurentRing k K →ₐ[k] F}
    (hφ : ∀ j, j ≠ i → φ (f j) = 0) {P : Place k F} (hP : P.degree = 1)
    (hw : φ.placeWeight P ≠ 0) :
    P.ord (φ (f i)) = minWeight (φ.placeWeight P) (f i).coeff.support := by
  obtain ⟨x, hx⟩ := φ.exists_forall_ord_apply_eq_minWeight hP
  obtain ⟨j, hj⟩ := isBKKNondegenerate_iff.1 hf _ hw x
  obtain rfl : j = i := by_contra fun h ↦ (hx _ hj).1 (hφ j h)
  exact (hx _ hj).2

/-- A rational place of weight `0` is centred at a unique point `x` of the torus: the value of `φ f`
at the place is `f(x)`, for every Laurent polynomial `f`. -/
theorem _root_.AlgHom.existsUnique_forall_valuation_apply_sub_lt_one
    (φ : LaurentRing k K →ₐ[k] F) {P : Place k F} (hP : P.degree = 1) (hw : φ.placeWeight P = 0) :
    ∃! x : K → kˣ, ∀ f, P.valuation (φ f - algebraMap k F (aeval x f)) < 1 := by
  obtain ⟨x, hx⟩ := φ.exists_forall_ord_apply_eq_minWeight hP
  simp only [hw, initialForm_zero_left, minWeight_zero_left] at hx
  have hx' (f : LaurentRing k K) : P.valuation (φ f - algebraMap k F (aeval x f)) < 1 := by
    -- `φ f` has a value `c` at `P`, and `f - c` has a zero at `P`, so it vanishes at `x`
    obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.1 hP _
      ((φ.placeWeight_eq_zero_iff P).1 hw f)
    suffices h : aeval x f = c by rwa [h]
    by_contra hne
    have h := hx (f - algebraMap k _ c) (by simpa [sub_eq_zero] using hne)
    rw [map_sub, AlgHom.commutes] at h
    exact ((P.valuation_lt_one_iff_ord_pos h.1).1 hc).ne' h.2
  refine ⟨x, hx', fun y hy ↦ torusIdeal_injective (Ideal.ext fun f ↦ ?_)⟩
  rw [mem_torusIdeal, mem_torusIdeal, P.eq_of_valuation_sub_lt_one (hy f) (hx' f)]

/-- The **degree of the ends** of `φ` in the direction of an integer vector `ν`: the number of
places of `F ∣ k` whose weight is a positive multiple `d ν` of `ν`, counted with multiplicity `d`
and with their degrees. If `k` is algebraically closed, `F` is the function field of an integral
curve in the torus, `φ` is the restriction of Laurent polynomials to the curve and `ν` is primitive,
this is the multiplicity of the ray of `ν` in the tropicalization of the curve. -/
noncomputable def _root_.AlgHom.endDegree (φ : LaurentRing k K →ₐ[k] F) (ν : K → ℤ) : ℕ :=
  ∑ᶠ (P : Place k F) (d : ℕ) (_ : φ.placeWeight P = d • ν), d * P.degree

theorem _root_.AlgHom.endDegree_def (φ : LaurentRing k K →ₐ[k] F) (ν : K → ℤ) :
    φ.endDegree ν = ∑ᶠ (P : Place k F) (d : ℕ) (_ : φ.placeWeight P = d • ν), d * P.degree :=
  (rfl)

/-- If `⟨ν, β⟩ = 1`, the degree `endDegree φ ν` of the ends in the direction `ν` is the sum of
`deg P · ord_P (φ x^β)` over the places `P` whose weight is a natural multiple `d ν` of `ν`. Indeed
the order of `φ x^β` at such a place is the multiplicity `d`. -/
theorem _root_.AlgHom.natCast_endDegree_eq_finsum_ord (φ : LaurentRing k K →ₐ[k] F) {ν : K → ℤ}
    {β : K →₀ ℤ} (hβ : Finsupp.weight ν β = 1) :
    (φ.endDegree ν : ℤ) = ∑ᶠ (P : Place k F) (_ : ∃ d : ℕ, φ.placeWeight P = d • ν),
      (P.degree : ℤ) * P.ord (φ (single β 1)) := by
  classical
  have hd {P : Place k F} {d : ℕ} (h : φ.placeWeight P = d • ν) : P.ord (φ (single β 1)) = d := by
    rw [φ.ord_apply_single_one, h, Finsupp.weight_smul_left, hβ, nsmul_one]
  rw [φ.endDegree_def, ← Nat.coe_castAddMonoidHom,
    AddMonoidHom.map_finsum_of_injective _ Nat.cast_injective]
  refine finsum_congr fun P ↦ ?_
  simp only [finsum_eq_if]
  split_ifs with h
  · obtain ⟨d, h⟩ := h
    rw [finsum_eq_single _ d fun e he ↦ ite_eq_right fun h' ↦
      he (by exact_mod_cast (hd h').symm.trans (hd h)), ite_eq_left h, hd h]
    simp [mul_comm]
  · rw [finsum_eq_zero_of_forall_eq_zero fun d ↦ ite_eq_right fun h' ↦ h ⟨d, h'⟩, map_zero]

/-- In finitely many variables, only finitely many places of a function field have nonzero
weight. -/
theorem _root_.AlgHom.finite_setOf_placeWeight_ne_zero [Finite K]
    (φ : LaurentRing k K →ₐ[k] F) (hF : IsFunctionField k F) :
    {P : Place k F | φ.placeWeight P ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun i ↦ Place.finite_setOf_ord_ne_zero hF (φ (X i))).subset
    fun P hP ↦ ?_
  simpa [funext_iff] using hP

/-- A positive multiple `d₀ ν₀` of a primitive vector `ν₀` is a multiple `d ν` of a primitive vector
`ν` only for `ν = ν₀` and `d = d₀`. -/
private theorem finsum_eq_nsmul_mul {w ν₀ ν : K → ℤ} {d₀ : ℕ} (hd₀ : 0 < d₀) (hν₀ : IsPrimitive ν₀)
    (hw : w = d₀ • ν₀) (hν : IsPrimitive ν) (m : ℕ) [Decidable (ν₀ = ν)] :
    ∑ᶠ (d : ℕ) (_ : w = d • ν), d * m = if ν₀ = ν then d₀ * m else 0 := by
  classical
  have key {d : ℕ} (hd : w = d • ν) : ν₀ = ν ∧ d = d₀ := by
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

/-- The degree of the ends in the direction `ν` as a sum over any finite set that contains the
places of nonzero weight. -/
theorem _root_.AlgHom.endDegree_eq_sum (φ : LaurentRing k K →ₐ[k] F) (ν : K → ℤ)
    {s : Finset (Place k F)} (hs : ∀ P, φ.placeWeight P ≠ 0 → P ∈ s) :
    φ.endDegree ν = ∑ P ∈ s, ∑ᶠ (d : ℕ) (_ : φ.placeWeight P = d • ν), d * P.degree := by
  classical
  refine finsum_eq_sum_of_support_subset _ fun P hP ↦ hs P fun h0 ↦ hP ?_
  rcases eq_or_ne ν 0 with rfl | hν
  · -- every `d` satisfies `0 = d • 0`, and a sum with infinitely many nonzero terms is `0`
    rcases P.degree.eq_zero_or_pos with hdeg | hdeg
    · simp [hdeg]
    · simp only [h0, smul_zero, finsum_true]
      refine finsum_of_infinite_support ((Set.Ioi_infinite 0).mono fun d hd ↦ ?_)
      exact (Nat.mul_pos hd hdeg).ne'
  · simp only [finsum_eq_if]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ite_eq_right_iff.2 fun hd ↦ ?_
    rw [h0, eq_comm, smul_eq_zero, or_iff_left hν] at hd
    rw [hd, zero_mul]

/-- In finitely many variables, a function field has ends in only finitely many primitive
directions. -/
theorem _root_.AlgHom.finite_setOf_isPrimitive_and_endDegree_ne_zero [Finite K]
    (φ : LaurentRing k K →ₐ[k] F) (hF : IsFunctionField k F) :
    {ν | IsPrimitive ν ∧ φ.endDegree ν ≠ 0}.Finite := by
  classical
  have hs := φ.finite_setOf_placeWeight_ne_zero hF
  choose! d ν₀ hd hν₀ hw using fun (P : Place k F) (hP : φ.placeWeight P ≠ 0) ↦
    exists_eq_nsmul_isPrimitive hP
  refine (hs.image ν₀).subset fun ν ⟨hν, h⟩ ↦ ?_
  rw [φ.endDegree_eq_sum ν (s := hs.toFinset) fun P hP ↦ hs.mem_toFinset.2 hP] at h
  obtain ⟨P, hP, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hs.mem_toFinset] at hP
  rw [finsum_eq_nsmul_mul (hd P hP) (hν₀ P hP) (hw P hP) hν, ite_ne_right_iff] at hne
  exact ⟨P, hP, hne.1⟩

/-- **Zeros in the torus and ends at infinity.** Let `F` be a function field over `k`, and let `f`
be a Laurent polynomial in finitely many variables such that the order of `φ f` at every place of
nonzero weight is the least weight of the exponents of `f`. Then the sum of `deg P · ord_P (φ f)`
over the places `P` of weight `0` is `-∑_ν minWeight ν (supp f) · endDegree φ ν`, where `ν` runs
over the primitive integer vectors. If `φ f ≠ 0`, the left side is the number of zeros of `φ f` at
the places of weight `0`, with their orders and degrees; if `φ f = 0`, both sides are `0`. -/
theorem _root_.AlgHom.finsum_degree_mul_ord_eq_neg_finsum_endDegree [Finite K]
    (φ : LaurentRing k K →ₐ[k] F) (hF : IsFunctionField k F) {f : LaurentRing k K}
    (hf : ∀ P : Place k F, φ.placeWeight P ≠ 0 →
      P.ord (φ f) = minWeight (φ.placeWeight P) f.coeff.support) :
    ∑ᶠ (P : Place k F) (_ : φ.placeWeight P = 0), (P.degree : ℤ) * P.ord (φ f) =
      -∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), minWeight ν f.coeff.support * (φ.endDegree ν : ℤ) := by
  classical
  have hs := φ.finite_setOf_placeWeight_ne_zero hF
  have hprod : ∑ᶠ P : Place k F, (P.degree : ℤ) * P.ord (φ f) = 0 := by
    rcases eq_or_ne (φ f) 0 with h | h
    · simp [h]
    · simpa only [mul_comm, Units.val_mk0] using Divisor.finsum_ord_mul_degree hF (Units.mk0 _ h)
  -- the places of nonzero weight, grouped by the primitive vectors on the rays of their weights
  have hinf : ∑ P ∈ hs.toFinset, (P.degree : ℤ) * P.ord (φ f) =
      ∑ᶠ (ν : K → ℤ) (_ : IsPrimitive ν), minWeight ν f.coeff.support * (φ.endDegree ν : ℤ) := by
    choose! d ν₀ hd hν₀ hw using fun (P : Place k F) (hP : φ.placeWeight P ≠ 0) ↦
      exists_eq_nsmul_isPrimitive hP
    have hterm (ν : K → ℤ) :
        ∑ᶠ (_ : IsPrimitive ν), minWeight ν f.coeff.support * (φ.endDegree ν : ℤ) =
          ∑ P ∈ hs.toFinset with ν₀ P = ν, (P.degree : ℤ) * P.ord (φ f) := by
      rw [finsum_eq_if, Finset.sum_filter]
      split_ifs with hν
      · rw [φ.endDegree_eq_sum ν (s := hs.toFinset) fun P hP ↦ hs.mem_toFinset.2 hP, Nat.cast_sum,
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
    rw [finsum_congr hterm]
    exact (finsum_sum_filter ν₀ _ _).symm
  have hsupp : (fun P : Place k F ↦ (P.degree : ℤ) * P.ord (φ f)).HasFiniteSupport :=
    .mul_right _ (Place.finite_setOf_ord_ne_zero hF (φ f))
  rw [← hinf, eq_neg_iff_add_eq_zero, ← hprod,
    ← finsum_mem_add_finsum_mem_compl hsupp {P | φ.placeWeight P = 0}]
  exact congrArg _ (finsum_cond_eq_sum_of_cond_iff _ fun _ ↦ hs.mem_toFinset.symm).symm

end TauCeti.LaurentRing
