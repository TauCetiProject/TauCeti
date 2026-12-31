/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.PurelyTranscendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Springer's theorem: anisotropic quadratic forms over extensions of odd degree

An anisotropic quadratic form over a field `K` stays anisotropic over every finite field extension
`L / K` of odd degree (Springer; Elman--Karpenko--Merkurjev, Corollary 18.5). Scalar extension is
the coordinate extension `QuadraticForm.extendScalars`, which keeps the mixed terms of the form in
characteristic two, so the theorem holds in every characteristic. The form may be degenerate, and
the extension may be inseparable.

The degree has to be odd: over `𝔽₂` the norm form `x² + x y + y²` of `𝔽₄` is anisotropic, and it
stays anisotropic over `𝔽₈`, but it is isotropic over the quadratic extension `𝔽₄`.

## Main results

* `QuadraticForm.anisotropic_extendScalars_of_odd_finrank`: **Springer's theorem**.
* `QuadraticForm.anisotropic_extendScalars_iff_of_odd_finrank`: over an extension of odd degree,
  `Q` is anisotropic exactly when it is anisotropic over the base field.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_iff_of_odd_finrank`: the same for a
  homogeneous polynomial of degree two, in any number of variables.

## Implementation notes

The proof is Springer's descent on the degree. Let `L = K(x)` have odd degree `n`, with minimal
polynomial `p`, and suppose `Q` has a nonzero zero over `L`. Write its coordinates as polynomials
in `x` of degree less than `n`, and divide them by their greatest common divisor. The value of `Q`
at this vector of polynomials is a multiple `p g` of `p`. Because `Q` is anisotropic over `K`, that
value has even degree, less than `2 n` (`QuadraticForm.natDegree_extendScalars_polynomial`). So
`g` has odd degree less than `n`, and it has an irreducible factor `p'` of odd degree. The vector
is not divisible by `p'`, so it gives a nonzero zero of `Q` over `K[X] / (p')`, an extension of
smaller odd degree. A general extension of odd degree is a tower of simple extensions of odd
degree.

## References

* T. A. Springer, *Sur les formes quadratiques d'indice zéro*, C. R. Acad. Sci. Paris 234 (1952),
  1517--1519.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Corollary 18.5.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter VII, §2, for the descent
  used here.
-/

public section

open QuadraticMap Polynomial

open scoped IntermediateField

namespace QuadraticForm

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Q : QuadraticForm K (ι → K)}

/-- If an irreducible `p` divides the value of `Q` at a vector `f` of polynomials but not every
coordinate of `f`, then it divides the value of `Q` at a vector `r` whose coordinates have degree
less than that of `p` and have no common divisor: reduce `f` modulo `p`, and divide by the greatest
common divisor of the coordinates. -/
private theorem exists_natDegree_lt_and_dvd_extendScalars_polynomial {p : K[X]}
    (hp : Irreducible p) {f : ι → K[X]} (hpf : p ∣ extendScalars K[X] Q f) {i₀ : ι}
    (hi₀ : ¬p ∣ f i₀) :
    ∃ r : ι → K[X], (∀ i, (r i).natDegree < p.natDegree) ∧ (∀ q, (∀ i, q ∣ r i) → IsUnit q) ∧
      p ∣ extendScalars K[X] Q r := by
  classical
  -- reduce `f` modulo `p`
  let r : ι → K[X] := fun i ↦ f i % p
  have hpr : p ∣ extendScalars K[X] Q r := by
    have h : f = r + p • fun i ↦ f i / p := by
      ext i
      simp [r, EuclideanDomain.mod_add_div]
    rw [h, QuadraticMap.map_add (extendScalars K[X] Q), QuadraticMap.map_smul, polar_smul_right,
      smul_eq_mul, smul_eq_mul, mul_assoc] at hpf
    exact (dvd_add_left (dvd_mul_right _ _)).mp ((dvd_add_left (dvd_mul_right _ _)).mp hpf)
  have hr₀ : r i₀ ≠ 0 := fun h ↦ hi₀ (EuclideanDomain.mod_eq_zero.mp h)
  have hrdeg (i : ι) : (r i).natDegree < p.natDegree := natDegree_mod_lt _ hp.natDegree_pos.ne'
  -- divide by the greatest common divisor `g` of the coordinates
  obtain ⟨s, hs, hgcd⟩ := Finset.extract_gcd r ⟨i₀, Finset.mem_univ i₀⟩
  set g := Finset.univ.gcd r
  have hg (i : ι) : r i = g * s i := hs i (Finset.mem_univ i)
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hg i₀ ▸ hr₀)
  refine ⟨s, fun i ↦ ?_, fun q hq ↦ isUnit_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun i _ ↦ hq i), ?_⟩
  · refine (natDegree_le_natDegree (degree_le_mul_left _ hg0)).trans_lt ?_
    rw [mul_comm, ← hg i]
    exact hrdeg i
  · have h : r = g • s := funext hg
    rw [h, QuadraticMap.map_smul, smul_eq_mul] at hpr
    -- `p` does not divide `g`, because `g` divides `r i₀`, which is nonzero of smaller degree
    refine (hp.prime.dvd_or_dvd hpr).resolve_left fun hpg ↦ ?_
    have hpg' : p ∣ g := (hp.prime.dvd_or_dvd hpg).elim id id
    exact (natDegree_le_of_dvd (hpg'.trans ⟨s i₀, hg i₀⟩) hr₀).not_gt (hrdeg i₀)

/-- One step of Springer's descent: if `Q` is anisotropic and an irreducible `p` of odd degree
divides the value of `Q` at a vector of polynomials but not every coordinate of that vector, then
the same holds for an irreducible polynomial of smaller odd degree. -/
private theorem exists_irreducible_natDegree_lt_and_dvd_extendScalars_polynomial
    (hQ : Q.Anisotropic) {p : K[X]} (hp : Irreducible p) (hodd : Odd p.natDegree)
    {f : ι → K[X]} (hpf : p ∣ extendScalars K[X] Q f) {i₀ : ι} (hi₀ : ¬p ∣ f i₀) :
    ∃ (p' : K[X]) (r : ι → K[X]), Irreducible p' ∧ Odd p'.natDegree ∧
      p'.natDegree < p.natDegree ∧ p' ∣ extendScalars K[X] Q r ∧ ∃ i, ¬p' ∣ r i := by
  obtain ⟨r, hrdeg, hprim, q, hq⟩ :=
    exists_natDegree_lt_and_dvd_extendScalars_polynomial hp hpf hi₀
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero (hprim 0 fun _ ↦ dvd_zero _)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hr0 (anisotropic_extendScalars_polynomial_iff.mpr hQ r (by rw [hq, mul_zero]))
  -- the value `p * q` has even degree less than twice the degree of `p`, so `q` has odd degree
  have hdeg := natDegree_extendScalars_polynomial hQ r
  rw [hq, natDegree_mul hp.ne_zero hq0] at hdeg
  have hlt : (Finset.univ.sup fun i ↦ (r i).natDegree) < p.natDegree :=
    (Finset.sup_lt_iff hodd.pos).mpr fun i _ ↦ hrdeg i
  have hqodd : Odd q.natDegree := by
    rw [Nat.odd_iff] at hodd ⊢
    omega
  obtain ⟨p', hp'odd, -, hp', hp'q⟩ := exists_odd_natDegree_monic_irreducible_factor q hqodd
  refine ⟨p', r, hp', hp'odd, (natDegree_le_of_dvd hp'q hq0).trans_lt (by omega),
    hq ▸ hp'q.mul_left p, ?_⟩
  by_contra! h
  exact hp'.not_isUnit (hprim p' h)

/-- If `Q` is anisotropic and an irreducible polynomial `p` of odd degree divides the value of `Q`
at a vector of polynomials, then `p` divides every coordinate of that vector. This says that `Q`
is anisotropic over `K[X] / (p)`. -/
private theorem dvd_of_dvd_extendScalars_polynomial (hQ : Q.Anisotropic) {p : K[X]}
    (hp : Irreducible p) (hodd : Odd p.natDegree) {f : ι → K[X]}
    (hpf : p ∣ extendScalars K[X] Q f) (i : ι) : p ∣ f i := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p f i with
  | _ n ih =>
    by_contra hi
    obtain ⟨p', r, hp', hp'odd, hlt, hp'r, j, hj⟩ :=
      exists_irreducible_natDegree_lt_and_dvd_extendScalars_polynomial hQ hp hodd hpf hi
    exact hj (ih _ (hn ▸ hlt) hp' hp'odd hp'r j rfl)

/-- Springer's theorem for a simple extension, stated inside a larger field `L`: if `Q` is
anisotropic over `K` and `x` has odd degree over `K`, then `Q` has no nonzero zero over `L` with
coordinates in `K(x)`. -/
private theorem eq_zero_of_extendScalars_eq_zero_of_mem_adjoin_simple (hQ : Q.Anisotropic)
    {L : Type*} [Field L] [Algebra K L] {x : L} (hx : IsIntegral K x)
    (hodd : Odd (minpoly K x).natDegree) {v : ι → L} (hv : ∀ i, v i ∈ K⟮x⟯)
    (h0 : extendScalars L Q v = 0) : v = 0 := by
  -- write the coordinates of `v` as polynomials in `x`
  have hmem (i : ι) : ∃ f : K[X], aeval x f = v i := by
    have := hv i
    rwa [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
  choose f hf using hmem
  have hfv : aeval x ∘ f = v := funext hf
  have hdvd : minpoly K x ∣ extendScalars K[X] Q f :=
    minpoly.dvd K x (by rw [map_extendScalars, hfv, h0])
  ext i
  rw [← hf i, Pi.zero_apply]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero
    (dvd_of_dvd_extendScalars_polynomial hQ (minpoly.irreducible hx) hodd hdvd i)
    (minpoly.aeval K x)

/-- **Springer's theorem** (Elman--Karpenko--Merkurjev, Corollary 18.5), in every characteristic:
an anisotropic quadratic form `Q` over a field `K` stays anisotropic over every field extension
`L` of `K` of odd degree. The form may be degenerate and the extension may be inseparable. An
extension of odd degree is finite, because `Module.finrank` is zero for an infinite one. -/
theorem anisotropic_extendScalars_of_odd_finrank (hQ : Q.Anisotropic) (L : Type*) [Field L]
    [Algebra K L] (hodd : Odd (Module.finrank K L)) : (extendScalars L Q).Anisotropic := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos hodd.pos
  -- it is enough to show that `Q` has no nonzero zero with coordinates in an intermediate field
  -- `M`, which we do by induction on a set of generators of `M`
  suffices h : ∀ M : IntermediateField K L, ∀ v : ι → L, (∀ i, v i ∈ M) →
      extendScalars L Q v = 0 → v = 0 from
    fun v hv ↦ h ⊤ v (fun _ ↦ IntermediateField.mem_top) hv
  intro M
  induction M using IntermediateField.induction_on_adjoin with
  | bot =>
    intro v hv h0
    choose c hc using fun i ↦ IntermediateField.mem_bot.mp (hv i)
    obtain rfl : algebraMap K L ∘ c = v := funext hc
    rw [extendScalars_apply_algebraMap_comp, map_eq_zero] at h0
    rw [hQ c h0]
    ext i
    simp
  | adjoin_simple M x ih =>
    intro v hv h0
    -- by induction, `Q` is anisotropic over `M`, and `x` has odd degree over `M`
    have hM : (extendScalars M Q).Anisotropic := fun w hw ↦ by
      have h := ih (M.val ∘ w) (fun i ↦ (w i).property)
        (by rw [← map_extendScalars, hw, map_zero])
      ext i
      simpa using congr_fun h i
    have hx : IsIntegral M x := .of_finite M x
    have hdeg : Odd (minpoly M x).natDegree :=
      (hodd.of_dvd_nat (Dvd.intro_left _ (Module.finrank_mul_finrank K M L))).of_dvd_nat
        (minpoly.degree_dvd hx)
    refine eq_zero_of_extendScalars_eq_zero_of_mem_adjoin_simple hM hx hdeg (fun i ↦ ?_) ?_
    · simpa using hv i
    · rw [extendScalars_extendScalars]
      exact h0

/-- Over a field extension `L` of `K` of odd degree, a quadratic form over `K` is anisotropic
exactly when it is anisotropic over `K`: the reverse direction is Springer's theorem
`QuadraticForm.anisotropic_extendScalars_of_odd_finrank`. -/
theorem anisotropic_extendScalars_iff_of_odd_finrank (L : Type*) [Field L] [Algebra K L]
    (hodd : Odd (Module.finrank K L)) : (extendScalars L Q).Anisotropic ↔ Q.Anisotropic :=
  ⟨fun h ↦ not_not.mp fun hQ ↦ not_anisotropic_extendScalars L hQ h,
    fun hQ ↦ anisotropic_extendScalars_of_odd_finrank hQ L hodd⟩

end QuadraticForm

/-- **Springer's theorem** for homogeneous polynomials of degree two: over a field extension `L` of
`K` of odd degree, such a polynomial has a nontrivial zero exactly when it has one over `K`. -/
theorem MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_iff_of_odd_finrank
    {K σ : Type*} [Field K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous 2) (L : Type*) [Field L]
    [Algebra K L] (hodd : Odd (Module.finrank K L)) :
    (map (algebraMap K L) f).Anisotropic ↔ f.Anisotropic := by
  classical
  refine ⟨.of_map (algebraMap K L).injective, fun h ↦ ?_⟩
  have := h.finite_of_constantCoeff_eq_zero (hf.constantCoeff_eq_zero two_ne_zero)
  have := Fintype.ofFinite σ
  obtain ⟨Q, rfl⟩ := hf.exists_toMvPolynomial_eq
  rw [← QuadraticForm.anisotropic_extendScalars_iff_map_toMvPolynomial]
  exact QuadraticForm.anisotropic_extendScalars_of_odd_finrank
    ((anisotropic_toMvPolynomial_iff Q).mp h) L hodd
