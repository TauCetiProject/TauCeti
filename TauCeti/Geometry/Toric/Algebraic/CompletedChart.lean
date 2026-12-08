/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Geometry.Toric.Algebraic.Boundary
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.Algebra.Group.Submonoid.Membership
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Completions of regular toric charts along the boundary

Let `A_R = R[(ι →₀ ℕ) × Q]` be the coordinate ring of a regular toric chart, so that for
`Q = κ →₀ ℤ` it is `R[x_1, …, x_r, y_1^{±1}, …, y_s^{±1}]`, and let `t = x_1 ⋯ x_r` be the boundary
monomial, which cuts out the union of the boundary divisors. This file describes the `t`-adic
completion `Â_R = lim_h A_R ⧸ (t)^h` by its coefficients, over an arbitrary commutative ring `R`
(possibly zero or nonreduced), when there is at least one ray (`r > 0`).

For each `h`, the quotient `A_R ⧸ (t)^h` has the monomial basis of the exponents `(a, b)` with some
`a_i < h` (`TauCeti.Toric.boundaryPowQuotientBasis`). Every exponent `(a, b)` has `a_i < h` once
`h > a_i` for one `i`, and the transition maps keep these coordinates, so every element `x` of the
completion has a well-defined coefficient family `c_{a,b}(x)`
(`TauCeti.Toric.completedChartCoeff`). The coefficients of `x` at the exponents with some `a_i < h`
are those of any representative of the image of `x` in `A_R ⧸ (t)^h`
(`TauCeti.Toric.completedChartCoeff_eq_coeff`), so for each `h` only finitely many of them are
nonzero.

* `TauCeti.Toric.completedChartCoeffEquiv`: the completion is `R`-linearly isomorphic to the
  families `c : (ι →₀ ℕ) × Q → R` such that, for each `h`, only finitely many nonzero `c_{a,b}`
  have some `a_i < h`, that is, have `a` outside the diagonal tail `(h, …, h) + ℕ^r`
  (`TauCeti.Toric.completedChartFamilies`).
* `TauCeti.Toric.completedChartCoeff_mul`: multiplication in the completion is the convolution of
  coefficient families: the coefficient of a product at `(a, b)` is the `finsum`, over the
  decompositions `(a, b) = p₁ + p₂`, of the products of the coefficients.
* `TauCeti.Toric.completedChartCoeff_of` and `TauCeti.Toric.completedChartCoeff_one`: an element
  of `A_R`, in particular `1`, keeps its coefficients in the completion.

Sections with finite poles along the boundary live in the localization `Â_R[1/t]` of the
completion at the image `t̂` of the boundary monomial (`TauCeti.Toric.completedBoundaryMonomial`):
complete first, then invert `t`.

* `TauCeti.Toric.completedChartCoeff_completedBoundaryMonomial_pow_mul`: multiplication by `t^k`
  shifts the coefficients by `(k, …, k)` in the ray directions, and the coefficients of `t^k * x`
  vanish at the exponents with some `a_i < k`. Hence `t̂` is a nonzerodivisor
  (`TauCeti.Toric.isRegular_completedBoundaryMonomial`), and `Â_R` embeds into `Â_R[1/t]`.
* `TauCeti.Toric.completedChartLaurentCoeffEquiv`: every element of `Â_R[1/t]` is `x / t^m` for a
  single `m`, and its coefficient family on the Laurent exponents `(ι →₀ ℤ) × Q` is that of `x`
  moved by `(-m, …, -m)` (`TauCeti.Toric.completedChartLaurentCoeff_mk'`). This identifies
  `Â_R[1/t]` `R`-linearly with the families `c : (ι →₀ ℤ) × Q → R` such that, for each `h : ℤ`,
  only finitely many nonzero `c_{a,b}` have some `a_i < h`
  (`TauCeti.Toric.completedChartLaurentFamilies`). Taking `h = 0`, such a family has only finitely
  many nonzero coefficients with a negative ray coordinate, which is why one denominator suffices.
* `TauCeti.Toric.completedChartLaurentCoeff_mul`: multiplication in `Â_R[1/t]` is again the
  convolution of coefficient families.
* `TauCeti.Toric.completedChartLaurentCoeff_algebraMap` and
  `TauCeti.Toric.completedChartLaurentCoeff_one`: an element of `Â_R`, in particular `1`, keeps its
  coefficients in `Â_R[1/t]`.

The admissibility condition is finiteness outside every diagonal tail; it is not the condition
defining the full power series ring. For `r = 1` and no torus directions every family is admitted,
as for `R⟦x⟧`; for `r = 2` the family of `∑ x_1^n x_2^n` is admitted while
the family of `∑ x_1^n` is not, since it is infinite modulo `x_1 x_2`. For `r = 0` the boundary
monomial is `1`, the completion is zero, and no coefficient description holds; this is why a ray
is required. For `r = 1` and no torus directions the families of `Â_R[1/t]` are those of the
Laurent series ring `R((x))`. The order matters: inverting `x` before completing would give the
completion of `R[x, x⁻¹]` along the unit ideal `(x)`, which is zero.

These completed regular charts are the formal neighbourhoods of the boundary of toroidal
compactifications on which Fourier–Jacobi and `q`-expansions live.

## References

* M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
  Hilbert pour Γ₁(c, n)*, in *Geometric Aspects of Dwork Theory*, de Gruyter, 2004, §2.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London Mathematical
  Society Monographs 36, Princeton University Press, 2013, §6.2.
-/

public section

namespace TauCeti.Toric

open AddMonoidAlgebra AdicCompletion

section Semiring

variable (R : Type*) [Semiring R] (ι : Type*) (Q : Type*)

/-- The coefficient families of the completion of a regular chart along its boundary: the
families `c : (ι →₀ ℕ) × Q → R` such that, for every `h`, only finitely many exponents `(a, b)`
with some `a_i < h` carry a nonzero coefficient. -/
def completedChartFamilies : Submodule R ((ι →₀ ℕ) × Q → R) where
  carrier := {c | ∀ h : ℕ, {p : (ι →₀ ℕ) × Q | (∃ i, p.1 i < h) ∧ c p ≠ 0}.Finite}
  zero_mem' h := by simp
  add_mem' {c d} hc hd h := ((hc h).union (hd h)).subset fun p ⟨hp, hcd⟩ ↦ by
    by_cases hcp : c p = 0
    · exact Or.inr ⟨hp, by simpa [hcp] using hcd⟩
    · exact Or.inl ⟨hp, hcp⟩
  smul_mem' r c hc h := (hc h).subset fun p ⟨hp, hrc⟩ ↦ ⟨hp, fun h0 ↦ hrc (by simp [h0])⟩

variable {R ι Q}

/-- A family lies in `TauCeti.Toric.completedChartFamilies` exactly when, for every `h`, only
finitely many exponents with some `a_i < h` carry a nonzero coefficient. -/
@[simp]
theorem mem_completedChartFamilies_iff {c : (ι →₀ ℕ) × Q → R} :
    c ∈ completedChartFamilies R ι Q ↔
      ∀ h : ℕ, {p : (ι →₀ ℕ) × Q | (∃ i, p.1 i < h) ∧ c p ≠ 0}.Finite := by
  rw [completedChartFamilies]
  rfl

variable (R ι Q) in
/-- The coefficient families of the completion of a regular chart along its boundary with the
boundary monomial inverted: the families `c : (ι →₀ ℤ) × Q → R` such that, for every `h`, only
finitely many exponents `(a, b)` with some `a_i < h` carry a nonzero coefficient. -/
def completedChartLaurentFamilies : Submodule R ((ι →₀ ℤ) × Q → R) where
  carrier := {c | ∀ h : ℤ, {p : (ι →₀ ℤ) × Q | (∃ i, p.1 i < h) ∧ c p ≠ 0}.Finite}
  zero_mem' h := by simp
  add_mem' {c d} hc hd h := ((hc h).union (hd h)).subset fun p ⟨hp, hcd⟩ ↦ by
    by_cases hcp : c p = 0
    · exact Or.inr ⟨hp, by simpa [hcp] using hcd⟩
    · exact Or.inl ⟨hp, hcp⟩
  smul_mem' r c hc h := (hc h).subset fun p ⟨hp, hrc⟩ ↦ ⟨hp, fun h0 ↦ hrc (by simp [h0])⟩

/-- A family lies in `TauCeti.Toric.completedChartLaurentFamilies` exactly when, for every `h`,
only finitely many exponents with some `a_i < h` carry a nonzero coefficient. -/
@[simp]
theorem mem_completedChartLaurentFamilies_iff {c : (ι →₀ ℤ) × Q → R} :
    c ∈ completedChartLaurentFamilies R ι Q ↔
      ∀ h : ℤ, {p : (ι →₀ ℤ) × Q | (∃ i, p.1 i < h) ∧ c p ≠ 0}.Finite := by
  rw [completedChartLaurentFamilies]
  rfl

open Classical in
/-- The finitely supported truncation of an admissible family to the exponents with some
`a_i < h`. -/
private noncomputable def truncation (c : completedChartFamilies R ι Q) (h : ℕ) :
    AddMonoidAlgebra R ((ι →₀ ℕ) × Q) :=
  ofCoeff <| Finsupp.ofSupportFinite (fun p ↦ if ∃ i, p.1 i < h then c.val p else 0) <|
    (mem_completedChartFamilies_iff.mp c.property h).subset fun p hp ↦ by
      by_cases hph : ∃ i, p.1 i < h
      · exact ⟨hph, by simpa [hph] using hp⟩
      · simp [hph] at hp

open Classical in
private theorem coeff_truncation (c : completedChartFamilies R ι Q) (h : ℕ)
    (p : (ι →₀ ℕ) × Q) :
    (truncation c h).coeff p = if ∃ i, p.1 i < h then c.val p else 0 := by
  simp [truncation, Finsupp.ofSupportFinite_coe]

end Semiring

variable {R ι Q : Type*} [CommRing R] [Fintype ι] [AddCommMonoid Q]

/-- The truncations of an admissible family form an adic Cauchy sequence. -/
private theorem isAdicCauchy_truncation (c : completedChartFamilies R ι Q) :
    IsAdicCauchy (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))
      (truncation c) := by
  intro m n hmn
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_boundaryMonomial_pow_iff]
  intro p i hp
  have hm : ∃ i, p.1 i < m := ⟨i, hp⟩
  have hn : ∃ i, p.1 i < n := ⟨i, hp.trans_le hmn⟩
  simp [coeff_truncation, hm, hn]

variable (R ι Q) in
/-- The boundary monomial `t = x_1 ⋯ x_r` as an element of the completion of the regular chart
along the boundary. -/
noncomputable def completedBoundaryMonomial :
    AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)) :=
  of _ _ (boundaryMonomial R ι Q)

theorem completedBoundaryMonomial_def :
    completedBoundaryMonomial R ι Q = AdicCompletion.of _ _ (boundaryMonomial R ι Q) := (rfl)

/-- The image of the completed boundary monomial in `R[(ι →₀ ℕ) × Q] ⧸ (t)^h` is the class of
the boundary monomial. -/
@[simp]
theorem evalₐ_completedBoundaryMonomial (h : ℕ) :
    evalₐ _ h (completedBoundaryMonomial R ι Q) = Ideal.Quotient.mk _ (boundaryMonomial R ι Q) :=
  evalₐ_of _ h _

variable [Nonempty ι]

/-- The coefficient family of an element `x` of the completion of the regular chart
`R[(ι →₀ ℕ) × Q]` along the boundary monomial: the coefficient at `(a, b)` is the coordinate at
`(a, b)` of the image of `x` in `R[(ι →₀ ℕ) × Q] ⧸ (t)^h`, for any `h` exceeding some `a_i`
(`TauCeti.Toric.completedChartCoeff_apply`). -/
noncomputable def completedChartCoeff :
    AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)) →ₗ[R]
      ((ι →₀ ℕ) × Q → R) :=
  LinearMap.pi fun p ↦
    Finsupp.lapply ⟨p, Classical.arbitrary ι, Nat.lt_succ_self _⟩ ∘ₗ
      (boundaryPowQuotientBasis (p.1 (Classical.arbitrary ι) + 1)).repr.toLinearMap ∘ₗ
        (evalₐ _ _).toLinearMap.restrictScalars R

/-- The coefficient of `x` at an exponent `p` with some `a_i < h` is the coordinate at `p` of the
image of `x` in `R[(ι →₀ ℕ) × Q] ⧸ (t)^h`. -/
theorem completedChartCoeff_apply (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) {h : ℕ} (p : {p : (ι →₀ ℕ) × Q // ∃ i, p.1 i < h}) :
    completedChartCoeff x p =
      (boundaryPowQuotientBasis h).repr (evalₐ (Ideal.span {boundaryMonomial R ι Q}) h x) p := by
  -- By definition, the coefficient is read off at the level `h₀ = a_{i₀} + 1`; compare both
  -- levels with their maximum through the transition maps.
  have h₀ : completedChartCoeff x p =
      (boundaryPowQuotientBasis (p.val.1 (Classical.arbitrary ι) + 1)).repr
        (evalₐ (Ideal.span {boundaryMonomial R ι Q}) (p.val.1 (Classical.arbitrary ι) + 1) x)
        ⟨p, Classical.arbitrary ι, Nat.lt_succ_self _⟩ := by
    simp [completedChartCoeff]
  have hle₀ := le_max_left (p.val.1 (Classical.arbitrary ι) + 1) h
  have hle := le_max_right (p.val.1 (Classical.arbitrary ι) + 1) h
  rw [h₀, ← factor_evalₐ hle₀, ← factor_evalₐ hle, boundaryPowQuotientBasis_repr_factor hle₀,
    boundaryPowQuotientBasis_repr_factor hle]

/-- The coefficient of `x` at an exponent `p` with `a_i < h` for some `i` is the coefficient at `p`
of any representative of the image of `x` in `R[(ι →₀ ℕ) × Q] ⧸ (t)^h`. -/
theorem completedChartCoeff_eq_coeff {x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))} {h : ℕ} {f : AddMonoidAlgebra R ((ι →₀ ℕ) × Q)}
    (hf : evalₐ (Ideal.span {boundaryMonomial R ι Q}) h x = Ideal.Quotient.mk _ f)
    {p : (ι →₀ ℕ) × Q} {i : ι} (hp : p.1 i < h) :
    completedChartCoeff x p = f.coeff p := by
  rw [completedChartCoeff_apply x ⟨p, i, hp⟩, hf, boundaryPowQuotientBasis_repr_mk]

/-- An element of the regular chart keeps its coefficients in the completion. -/
@[simp]
theorem completedChartCoeff_of (f : AddMonoidAlgebra R ((ι →₀ ℕ) × Q)) :
    completedChartCoeff (of _ _ f) = f.coeff := by
  ext p
  exact completedChartCoeff_eq_coeff (evalₐ_of _ _ f)
    (Nat.lt_succ_self (p.1 (Classical.arbitrary ι)))

/-- The unit of the completion has the coefficients of the unit of the regular chart. -/
@[simp]
theorem completedChartCoeff_one :
    completedChartCoeff (1 : AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) = (1 : AddMonoidAlgebra R ((ι →₀ ℕ) × Q)).coeff := by
  ext p
  exact completedChartCoeff_eq_coeff (by rw [map_one, map_one])
    (Nat.lt_succ_self (p.1 (Classical.arbitrary ι)))

/-- For each `h`, only finitely many coefficients of an element of the completion at exponents
with some `a_i < h` are nonzero. -/
theorem completedChartCoeff_mem_completedChartFamilies
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) :
    completedChartCoeff x ∈ completedChartFamilies R ι Q := by
  refine mem_completedChartFamilies_iff.mpr fun h ↦ ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (evalₐ _ h x)
  refine f.coeff.support.finite_toSet.subset fun p ⟨⟨i, hp⟩, hx⟩ ↦ ?_
  rwa [completedChartCoeff_eq_coeff hf.symm hp, ← Finsupp.mem_support_iff] at hx

/-- An element of the completion is determined by its coefficients. -/
theorem completedChartCoeff_injective :
    Function.Injective (completedChartCoeff (R := R) (ι := ι) (Q := Q)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ext_evalₐ fun h ↦ ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (evalₐ _ h x)
  rw [← hf, map_zero, Ideal.Quotient.eq_zero_iff_mem, mem_span_boundaryMonomial_pow_iff]
  intro p i hp
  rw [← completedChartCoeff_eq_coeff hf.symm hp, hx, Pi.zero_apply]

/-- Every admissible family is the coefficient family of an element of the completion. -/
theorem exists_completedChartCoeff_eq {c : (ι →₀ ℕ) × Q → R}
    (hc : c ∈ completedChartFamilies R ι Q) :
    ∃ x, completedChartCoeff (R := R) (ι := ι) (Q := Q) x = c := by
  refine ⟨mk _ _ ⟨truncation ⟨c, hc⟩, isAdicCauchy_truncation ⟨c, hc⟩⟩, funext fun p ↦ ?_⟩
  have hp : p.1 (Classical.arbitrary ι) < p.1 (Classical.arbitrary ι) + 1 := Nat.lt_succ_self _
  rw [completedChartCoeff_eq_coeff
    (f := truncation ⟨c, hc⟩ (p.1 (Classical.arbitrary ι) + 1)) (evalₐ_mk _ _ _) hp,
    coeff_truncation, ite_eq_left ⟨_, hp⟩]

variable (R ι Q) in
/-- **Coefficients of a completed regular chart.** For at least one ray, the completion of the
regular chart `R[(ι →₀ ℕ) × Q]` along the boundary monomial `t = x_1 ⋯ x_r` is `R`-linearly
isomorphic, by taking coefficients, to the families `c : (ι →₀ ℕ) × Q → R` such that for every
`h` only finitely many exponents with some `a_i < h` carry a nonzero coefficient. Multiplication
corresponds to convolution (`TauCeti.Toric.completedChartCoeff_mul`). -/
noncomputable def completedChartCoeffEquiv :
    AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)) ≃ₗ[R]
      completedChartFamilies R ι Q :=
  .ofBijective (completedChartCoeff.codRestrict _ completedChartCoeff_mem_completedChartFamilies)
    ⟨fun _ _ hxy ↦ completedChartCoeff_injective (congrArg Subtype.val hxy),
      fun c ↦ (exists_completedChartCoeff_eq c.property).imp fun _ hx ↦ Subtype.ext hx⟩

@[simp]
theorem coe_completedChartCoeffEquiv_apply (x : AdicCompletion
      (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) :
    (completedChartCoeffEquiv R ι Q x : (ι →₀ ℕ) × Q → R) = completedChartCoeff x := by
  exact congrArg Subtype.val (LinearEquiv.ofBijective_apply _ x) |>.trans
    (LinearMap.codRestrict_apply _ _ x)

/-- The element of the completion with a given admissible coefficient family has that family as
its coefficients. -/
@[simp]
theorem completedChartCoeff_completedChartCoeffEquiv_symm (c : completedChartFamilies R ι Q) :
    completedChartCoeff ((completedChartCoeffEquiv R ι Q).symm c) = c := by
  rw [← coe_completedChartCoeffEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **Multiplication in a completed regular chart is convolution.** The coefficient of a product
at `p` is the `finsum`, over the decompositions `p = p₁ + p₂`, of the products of the
coefficients. -/
theorem completedChartCoeff_mul (x y : AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (p : (ι →₀ ℕ) × Q) :
    completedChartCoeff (x * y) p =
      ∑ᶠ (q : ((ι →₀ ℕ) × Q) × ((ι →₀ ℕ) × Q)) (_ : q.1 + q.2 = p),
        completedChartCoeff x q.1 * completedChartCoeff y q.2 := by
  classical
  -- Work at a level `h` exceeding the first ray coordinate of `p`; every summand of a
  -- decomposition of `p` then has its coefficients computed by representatives at level `h`.
  set i₀ := Classical.arbitrary ι
  set h := p.1 i₀ + 1
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (evalₐ _ h x)
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (evalₐ _ h y)
  have hlt {q : ((ι →₀ ℕ) × Q) × ((ι →₀ ℕ) × Q)} (hq : q.1 + q.2 = p) :
      q.1.1 i₀ < h ∧ q.2.1 i₀ < h := by
    have := congrArg (fun r : (ι →₀ ℕ) × Q ↦ r.1 i₀) hq
    simp only [Prod.fst_add, Finsupp.add_apply] at this
    omega
  have hxy : evalₐ _ h (x * y) = Ideal.Quotient.mk _ (f * g) := by rw [map_mul, ← hf, ← hg, map_mul]
  have hfg : (f * g).coeff p = ∑ q ∈ f.coeff.support ×ˢ g.coeff.support with q.1 + q.2 = p,
      f.coeff q.1 * g.coeff q.2 := by
    rw [coeff_mul, Finset.sum_filter, Finset.sum_product]
    simp only [Finsupp.sum]
  rw [completedChartCoeff_eq_coeff hxy (Nat.lt_succ_self (p.1 i₀)), hfg,
    finsum_cond_eq_sum_of_cond_iff (fun q ↦ completedChartCoeff x q.1 * completedChartCoeff y q.2)
      (p := fun q ↦ q.1 + q.2 = p) (t := {q ∈ f.coeff.support ×ˢ g.coeff.support | q.1 + q.2 = p})]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp := (Finset.mem_filter.mp hq).2
    rw [completedChartCoeff_eq_coeff hf.symm (hlt hqp).1,
      completedChartCoeff_eq_coeff hg.symm (hlt hqp).2]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff]
    refine ⟨fun hqp ↦ ⟨⟨?_, ?_⟩, hqp⟩, fun hq' ↦ hq'.2⟩
    · rw [← completedChartCoeff_eq_coeff hf.symm (hlt hqp).1]
      exact left_ne_zero_of_mul hq
    · rw [← completedChartCoeff_eq_coeff hg.symm (hlt hqp).2]
      exact right_ne_zero_of_mul hq

/-! ### Multiplication by the boundary monomial -/

/-- Multiplication by `t^k` in the completion shifts the coefficients by `k` in every ray
direction: the coefficient of `t^k * x` at `(a + (k, …, k), b)` is that of `x` at `(a, b)`. -/
theorem completedChartCoeff_completedBoundaryMonomial_pow_mul (k : ℕ)
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    (p : (ι →₀ ℕ) × Q) :
    completedChartCoeff (completedBoundaryMonomial R ι Q ^ k * x)
      ((∑ i, Finsupp.single i k, 0) + p) = completedChartCoeff x p := by
  set i₀ := Classical.arbitrary ι
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (evalₐ _ (p.1 i₀ + k + 1) x)
  have hx : evalₐ _ (p.1 i₀ + k + 1) (completedBoundaryMonomial R ι Q ^ k * x) =
      Ideal.Quotient.mk _ (boundaryMonomial R ι Q ^ k * f) := by
    rw [map_mul, map_pow, evalₐ_completedBoundaryMonomial, ← hf, map_mul, map_pow]
  rw [completedChartCoeff_eq_coeff hx (i := i₀) (by simp; omega),
    completedChartCoeff_eq_coeff hf.symm (i := i₀) (by omega), boundaryMonomial_pow,
    coeff_single_mul_eq_mul_coeff (R := R) p, one_mul]
  intro q _
  simp [Prod.ext_iff]

/-- The coefficients of `t^k * x` vanish at every exponent with some `a_i < k`. -/
theorem completedChartCoeff_completedBoundaryMonomial_pow_mul_eq_zero_of_lt {k : ℕ}
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    {p : (ι →₀ ℕ) × Q} {i : ι} (hp : p.1 i < k) :
    completedChartCoeff (completedBoundaryMonomial R ι Q ^ k * x) p = 0 := by
  have hx : evalₐ _ k (completedBoundaryMonomial R ι Q ^ k * x) = Ideal.Quotient.mk _ 0 := by
    rw [map_mul, map_pow, evalₐ_completedBoundaryMonomial, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k),
      zero_mul, map_zero]
  rw [completedChartCoeff_eq_coeff hx hp, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

omit [Nonempty ι] in
/-- The boundary monomial stays a nonzerodivisor in the completion of the regular chart. -/
theorem isRegular_completedBoundaryMonomial : IsRegular (completedBoundaryMonomial R ι Q) := by
  suffices IsLeftRegular (completedBoundaryMonomial R ι Q) from
    ⟨this, this.right_of_commute <| Commute.all _⟩
  intro x y hxy
  cases isEmpty_or_nonempty ι
  · -- With no rays, `t = 1` generates the unit ideal and the completion is zero.
    refine ext_evalₐ fun h ↦ ?_
    have : Subsingleton (AddMonoidAlgebra R ((ι →₀ ℕ) × Q) ⧸
        Ideal.span {boundaryMonomial R ι Q} ^ h) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp [boundaryMonomial_def])
    exact Subsingleton.elim _ _
  have hxy' : completedBoundaryMonomial R ι Q ^ 1 * x =
      completedBoundaryMonomial R ι Q ^ 1 * y := by
    simpa using hxy
  refine completedChartCoeff_injective (funext fun p ↦ ?_)
  rw [← completedChartCoeff_completedBoundaryMonomial_pow_mul 1 x p, hxy',
    completedChartCoeff_completedBoundaryMonomial_pow_mul]

/-! ### Inverting the boundary monomial -/

/-- Dividing by `t^m` moves the monomial with exponent `(a, b)` to the exponent
`(a - (m, …, m), b)`. -/
private noncomputable def laurentShift (m : ℕ) (p : (ι →₀ ℕ) × Q) : (ι →₀ ℤ) × Q :=
  (p.1.mapRange (↑) Nat.cast_zero - ∑ i, Finsupp.single i (m : ℤ), p.2)

omit [Nonempty ι] [AddCommMonoid Q] in
@[simp]
private theorem laurentShift_fst_apply (m : ℕ) (p : (ι →₀ ℕ) × Q) (i : ι) :
    (laurentShift m p).1 i = p.1 i - m := by
  simp [laurentShift]

omit [Nonempty ι] [AddCommMonoid Q] in
@[simp]
private theorem laurentShift_snd (m : ℕ) (p : (ι →₀ ℕ) × Q) : (laurentShift m p).2 = p.2 :=
  rfl

omit [Nonempty ι] [AddCommMonoid Q] in
private theorem neg_le_laurentShift_fst (m : ℕ) (p : (ι →₀ ℕ) × Q) (i : ι) :
    -(m : ℤ) ≤ (laurentShift m p).1 i := by
  rw [laurentShift_fst_apply]
  omega

omit [Nonempty ι] [AddCommMonoid Q] in
private theorem laurentShift_injective (m : ℕ) :
    Function.Injective (laurentShift (ι := ι) (Q := Q) m) := fun p q h ↦
  Prod.ext (Finsupp.ext fun i ↦ by simpa using congrArg (fun r ↦ r.1 i) h)
    (by simpa using congrArg Prod.snd h)

omit [Nonempty ι] in
private theorem laurentShift_add (m n : ℕ) (p q : (ι →₀ ℕ) × Q) :
    laurentShift m p + laurentShift n q = laurentShift (m + n) (p + q) :=
  Prod.ext (Finsupp.ext fun i ↦ by simp; ring) rfl

omit [Nonempty ι] in
private theorem laurentShift_add_pow (m k : ℕ) (p : (ι →₀ ℕ) × Q) :
    laurentShift (m + k) ((∑ i, Finsupp.single i k, 0) + p) = laurentShift m p :=
  Prod.ext (Finsupp.ext fun i ↦ by simp; ring) (by simp)

omit [Nonempty ι] [AddCommMonoid Q] in
private theorem exists_laurentShift_eq {m : ℕ} {p : (ι →₀ ℤ) × Q} (hp : ∀ i, -(m : ℤ) ≤ p.1 i) :
    ∃ q, laurentShift m q = p :=
  ⟨(Finsupp.equivFunOnFinite.symm fun i ↦ (p.1 i + m).toNat, p.2),
    Prod.ext (Finsupp.ext fun i ↦ by simp; have := hp i; omega) rfl⟩

/-- The coefficients of `x / t^m`, for `x` in the completion. -/
private noncomputable def laurentCoeff (m : ℕ) :
    AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)) →ₗ[R]
      ((ι →₀ ℤ) × Q → R) :=
  Function.ExtendByZero.linearMap R R (laurentShift m) ∘ₗ completedChartCoeff

private theorem laurentCoeff_laurentShift (m : ℕ)
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    (q : (ι →₀ ℕ) × Q) :
    laurentCoeff m x (laurentShift m q) = completedChartCoeff x q := by
  simp [laurentCoeff, (laurentShift_injective m).extend_apply]

private theorem laurentCoeff_of_not_exists {m : ℕ}
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    {p : (ι →₀ ℤ) × Q} (hp : ¬∃ q, laurentShift m q = p) :
    laurentCoeff m x p = 0 := by
  simp [laurentCoeff, Function.extend_apply' _ _ _ hp]

/-- The coefficients of `x / t^m` vanish at every exponent with some `a_i < -m`. -/
private theorem laurentCoeff_eq_zero_of_lt {m : ℕ}
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    {p : (ι →₀ ℤ) × Q} {i : ι} (hp : p.1 i < -m) :
    laurentCoeff m x p = 0 :=
  laurentCoeff_of_not_exists x fun ⟨q, hq⟩ ↦
    (neg_le_laurentShift_fst m q i).not_gt (hq ▸ hp)

/-- The coefficients of `x / t^m` are the family that agrees with those of `x` along the shift
`laurentShift m` and vanishes off its range. -/
private theorem laurentCoeff_eq_iff {m : ℕ}
    {x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))}
    {c : (ι →₀ ℤ) × Q → R} :
    laurentCoeff m x = c ↔ (∀ q, completedChartCoeff x q = c (laurentShift m q)) ∧
      ∀ p, (¬∃ q, laurentShift m q = p) → c p = 0 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ funext fun p ↦ ?_⟩
  · rintro rfl
    exact ⟨fun q ↦ (laurentCoeff_laurentShift m x q).symm,
      fun p hp ↦ laurentCoeff_of_not_exists x hp⟩
  by_cases hp : ∃ q, laurentShift m q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [laurentCoeff_laurentShift, h₁]
  · rw [laurentCoeff_of_not_exists x hp, h₂ p hp]

/-- A nonzero coefficient of `x / t^m` sits at a shifted exponent. -/
private theorem exists_laurentShift_eq_of_laurentCoeff_ne_zero {m : ℕ}
    {x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))}
    {p : (ι →₀ ℤ) × Q} (h : laurentCoeff m x p ≠ 0) :
    ∃ q, laurentShift m q = p :=
  not_not.mp fun hp ↦ h (laurentCoeff_of_not_exists x hp)

private theorem laurentCoeff_pow_mul (m k : ℕ)
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) :
    laurentCoeff (m + k) (completedBoundaryMonomial R ι Q ^ k * x) = laurentCoeff m x := by
  refine laurentCoeff_eq_iff.mpr ⟨fun q ↦ ?_, fun p hp ↦ laurentCoeff_of_not_exists x
    fun ⟨q, hq⟩ ↦ hp ⟨_, (laurentShift_add_pow m k q).trans hq⟩⟩
  by_cases hq : ∀ i, k ≤ q.1 i
  · have hq' : (∑ i, Finsupp.single i k, 0) + (q.1 - ∑ i, Finsupp.single i k, q.2) = q :=
      Prod.ext (Finsupp.ext fun i ↦ by simp; have := hq i; omega) (zero_add _)
    rw [← hq', laurentShift_add_pow, laurentCoeff_laurentShift,
      completedChartCoeff_completedBoundaryMonomial_pow_mul]
  · simp only [not_forall, not_le] at hq
    obtain ⟨i, hi⟩ := hq
    rw [completedChartCoeff_completedBoundaryMonomial_pow_mul_eq_zero_of_lt x hi,
      laurentCoeff_eq_zero_of_lt x (i := i) (by rw [laurentShift_fst_apply]; omega)]

private theorem laurentCoeff_eq_of_pow_mul_eq {m n : ℕ}
    {x y : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))}
    (h : completedBoundaryMonomial R ι Q ^ n * x = completedBoundaryMonomial R ι Q ^ m * y) :
    laurentCoeff m x = laurentCoeff n y := by
  rw [← laurentCoeff_pow_mul m n x, h, add_comm, laurentCoeff_pow_mul]

private theorem laurentCoeff_mul_pow (m k : ℕ)
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) :
    laurentCoeff (m + k) (x * completedBoundaryMonomial R ι Q ^ k) = laurentCoeff m x := by
  rw [mul_comm, laurentCoeff_pow_mul]

omit [Nonempty ι] in
/-- The completion embeds into its localization at the boundary monomial: completing along the
boundary and then inverting `t` loses nothing. -/
theorem algebraMap_localizationAway_completedBoundaryMonomial_injective :
    Function.Injective (algebraMap (AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (Localization.Away (completedBoundaryMonomial R ι Q))) :=
  IsLocalization.injective _ <| Submonoid.powers_le.mpr
    isRegular_completedBoundaryMonomial.mem_nonZeroDivisors

/-- The coefficients of an element of the localization, read off from any presentation
`x / t^m` (`laurentCoeffAway_mk'`). -/
private noncomputable def laurentCoeffAway
    (z : Localization.Away (completedBoundaryMonomial R ι Q)) : (ι →₀ ℤ) × Q → R :=
  laurentCoeff
    (IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) z).choose_spec.choose
    (IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) z).choose

private theorem laurentCoeffAway_mk' (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (m : ℕ) :
    laurentCoeffAway (IsLocalization.mk' (Localization.Away (completedBoundaryMonomial R ι Q)) x
      (Submonoid.pow (completedBoundaryMonomial R ι Q) m)) = laurentCoeff m x := by
  set z := IsLocalization.mk' (Localization.Away (completedBoundaryMonomial R ι Q)) x
      (Submonoid.pow (completedBoundaryMonomial R ι Q) m)
  have hz := (IsLocalization.Away.exists_mk'_pow_eq
    (completedBoundaryMonomial R ι Q) z).choose_spec.choose_spec
  rw [IsLocalization.mk'_eq_iff_eq] at hz
  exact laurentCoeff_eq_of_pow_mul_eq
    (algebraMap_localizationAway_completedBoundaryMonomial_injective hz)

/-- The coefficient family of an element of the localization `Â_R[1/t]` of the completion of the
regular chart `R[(ι →₀ ℕ) × Q]` along its boundary at the boundary monomial `t`, indexed by the
Laurent exponents `(ι →₀ ℤ) × Q`: the coefficient of `x / t^m` at `(a - (m, …, m), b)` is that of
`x` at `(a, b)` (`TauCeti.Toric.completedChartLaurentCoeff_mk'`), and it vanishes at the exponents
with some `a_i < -m` (`TauCeti.Toric.completedChartLaurentCoeff_mk'_eq_zero_of_lt`). -/
noncomputable def completedChartLaurentCoeff :
    Localization.Away (completedBoundaryMonomial R ι Q) →ₗ[R] ((ι →₀ ℤ) × Q → R) where
  toFun := laurentCoeffAway
  map_add' z w := by
    obtain ⟨x, m, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) z
    obtain ⟨y, n, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) w
    rw [← IsLocalization.mk'_add, ← Submonoid.pow_add]
    simp only [laurentCoeffAway_mk', map_add, Submonoid.pow_coe, laurentCoeff_mul_pow]
    rw [add_comm m n, laurentCoeff_mul_pow]
  map_smul' r z := by
    obtain ⟨x, m, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) z
    rw [← algebraMap_smul (AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) r, IsLocalization.smul_mk', ← Algebra.smul_def]
    simp only [laurentCoeffAway_mk', map_smul, RingHom.id_apply]

private theorem completedChartLaurentCoeff_mk'_eq_laurentCoeff
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    (m : ℕ) :
    completedChartLaurentCoeff (IsLocalization.mk'
      (Localization.Away (completedBoundaryMonomial R ι Q)) x
        (Submonoid.pow (completedBoundaryMonomial R ι Q) m)) = laurentCoeff m x :=
  laurentCoeffAway_mk' x m

/-- The coefficient of `x / t^m` at `(a - (m, …, m), b)` is the coefficient of `x` at `(a, b)`. -/
@[simp]
theorem completedChartLaurentCoeff_mk'
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    (m : ℕ) (a : ι →₀ ℕ) (b : Q) :
    completedChartLaurentCoeff (IsLocalization.mk'
      (Localization.Away (completedBoundaryMonomial R ι Q)) x
        (Submonoid.pow (completedBoundaryMonomial R ι Q) m))
        (a.mapRange (↑) Nat.cast_zero - ∑ i, Finsupp.single i (m : ℤ), b) =
      completedChartCoeff x (a, b) := by
  rw [completedChartLaurentCoeff_mk'_eq_laurentCoeff]
  -- The exponent on the left is `laurentShift m (a, b)` by definition.
  exact laurentCoeff_laurentShift m x (a, b)

/-- The coefficients of `x / t^m` vanish at every exponent with some `a_i < -m`. -/
theorem completedChartLaurentCoeff_mk'_eq_zero_of_lt
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    {m : ℕ} {p : (ι →₀ ℤ) × Q} {i : ι} (hp : p.1 i < -m) :
    completedChartLaurentCoeff (IsLocalization.mk'
      (Localization.Away (completedBoundaryMonomial R ι Q)) x
        (Submonoid.pow (completedBoundaryMonomial R ι Q) m)) p = 0 := by
  rw [completedChartLaurentCoeff_mk'_eq_laurentCoeff]
  exact laurentCoeff_eq_zero_of_lt x hp

private theorem completedChartLaurentCoeff_algebraMap_eq_laurentCoeff
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) :
    completedChartLaurentCoeff (algebraMap (AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (Localization.Away (completedBoundaryMonomial R ι Q))
        x) = laurentCoeff 0 x := by
  rw [← IsLocalization.mk'_one (M := Submonoid.powers (completedBoundaryMonomial R ι Q))
      (Localization.Away (completedBoundaryMonomial R ι Q)) x, ← Submonoid.pow_zero,
    completedChartLaurentCoeff_mk'_eq_laurentCoeff]

/-- An element of the completion keeps its coefficients in the localization. -/
@[simp]
theorem completedChartLaurentCoeff_algebraMap
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    (a : ι →₀ ℕ) (b : Q) :
    completedChartLaurentCoeff (algebraMap (AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (Localization.Away (completedBoundaryMonomial R ι Q)) x)
        (a.mapRange (↑) Nat.cast_zero, b) =
      completedChartCoeff x (a, b) := by
  rw [completedChartLaurentCoeff_algebraMap_eq_laurentCoeff, ← laurentCoeff_laurentShift 0 x (a, b)]
  exact congrArg _ (Prod.ext (Finsupp.ext fun i ↦ by simp) rfl)

/-- The coefficients of an element of the completion vanish in the localization at every
exponent with a negative ray coordinate. -/
theorem completedChartLaurentCoeff_algebraMap_eq_zero_of_neg
    (x : AdicCompletion (Ideal.span {boundaryMonomial R ι Q}) (AddMonoidAlgebra R ((ι →₀ ℕ) × Q)))
    {p : (ι →₀ ℤ) × Q} {i : ι} (hp : p.1 i < 0) :
    completedChartLaurentCoeff (algebraMap (AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (Localization.Away (completedBoundaryMonomial R ι Q)) x)
        p = 0 := by
  rw [completedChartLaurentCoeff_algebraMap_eq_laurentCoeff]
  exact laurentCoeff_eq_zero_of_lt x (m := 0) (by simpa using hp)

/-- The unit of the localization has the coefficients of the unit of the Laurent monoid algebra. -/
@[simp]
theorem completedChartLaurentCoeff_one :
    completedChartLaurentCoeff (1 : Localization.Away (completedBoundaryMonomial R ι Q)) =
      (1 : AddMonoidAlgebra R ((ι →₀ ℤ) × Q)).coeff := by
  rw [← map_one (algebraMap (AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (Localization.Away (completedBoundaryMonomial R ι Q))),
    completedChartLaurentCoeff_algebraMap_eq_laurentCoeff]
  have hzero : laurentShift 0 (0 : (ι →₀ ℕ) × Q) = 0 := Prod.ext (Finsupp.ext fun i ↦ by simp) rfl
  simp only [laurentCoeff_eq_iff, completedChartCoeff_one, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single]
  exact ⟨fun q ↦ by rw [← hzero, Finsupp.single_apply_left (laurentShift_injective 0)],
    fun p hp ↦ Finsupp.single_eq_of_ne fun h ↦ hp ⟨0, hzero.trans h.symm⟩⟩

/-- For each `h`, only finitely many coefficients of an element of the localization at exponents
with some `a_i < h` are nonzero. -/
theorem completedChartLaurentCoeff_mem_completedChartLaurentFamilies
    (z : Localization.Away (completedBoundaryMonomial R ι Q)) :
    completedChartLaurentCoeff z ∈ completedChartLaurentFamilies R ι Q := by
  obtain ⟨x, m, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) z
  rw [completedChartLaurentCoeff_mk'_eq_laurentCoeff]
  refine mem_completedChartLaurentFamilies_iff.mpr fun h ↦ ?_
  refine ((mem_completedChartFamilies_iff.mp (completedChartCoeff_mem_completedChartFamilies x)
    (h + m).toNat).image (laurentShift m)).subset ?_
  rintro p ⟨⟨i, hi⟩, hp⟩
  obtain ⟨q, rfl⟩ := exists_laurentShift_eq_of_laurentCoeff_ne_zero hp
  rw [laurentCoeff_laurentShift] at hp
  rw [laurentShift_fst_apply] at hi
  exact ⟨q, ⟨⟨i, by omega⟩, hp⟩, rfl⟩

/-- An element of the localization is determined by its coefficients. -/
theorem completedChartLaurentCoeff_injective :
    Function.Injective (completedChartLaurentCoeff (R := R) (ι := ι) (Q := Q)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨x, m, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) z
  have hx : x = 0 := completedChartCoeff_injective <| funext fun q ↦ by
    rw [← completedChartLaurentCoeff_mk' x m q.1 q.2, hz, map_zero, Pi.zero_apply, Pi.zero_apply]
  rw [hx, IsLocalization.mk'_zero]

/-- Every admissible Laurent family is the coefficient family of an element of the localization:
its finitely many exponents with a negative ray coordinate admit a single denominator `t^m`. -/
theorem exists_completedChartLaurentCoeff_eq {c : (ι →₀ ℤ) × Q → R}
    (hc : c ∈ completedChartLaurentFamilies R ι Q) :
    ∃ z, completedChartLaurentCoeff (R := R) (ι := ι) (Q := Q) z = c := by
  -- The ray coordinates of the exponents carrying a nonzero coefficient are bounded below.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ p, c p ≠ 0 → ∀ i, -(m : ℤ) ≤ p.1 i := by
    obtain ⟨b, hb⟩ := (((mem_completedChartLaurentFamilies_iff.mp hc 0).prod
      (Set.finite_univ (α := ι))).image fun q ↦ q.1.1 q.2).bddBelow
    refine ⟨(-b).toNat, fun p hp i ↦ ?_⟩
    have hb' := Int.self_le_toNat (-b)
    by_cases hneg : ∃ j, p.1 j < 0
    · have : b ≤ p.1 i := hb ⟨(p, i), ⟨⟨hneg, hp⟩, Set.mem_univ i⟩, rfl⟩
      omega
    · have := not_lt.mp (not_exists.mp hneg i)
      omega
  have hd : c ∘ laurentShift m ∈ completedChartFamilies R ι Q := by
    refine mem_completedChartFamilies_iff.mpr fun h ↦
      ((mem_completedChartLaurentFamilies_iff.mp hc h).preimage
        (laurentShift_injective m).injOn).subset ?_
    rintro q ⟨⟨i, hi⟩, hq⟩
    exact ⟨⟨i, by rw [laurentShift_fst_apply]; omega⟩, hq⟩
  obtain ⟨x, hx⟩ := exists_completedChartCoeff_eq hd
  refine ⟨IsLocalization.mk' _ x (Submonoid.pow (completedBoundaryMonomial R ι Q) m), ?_⟩
  rw [completedChartLaurentCoeff_mk'_eq_laurentCoeff, laurentCoeff_eq_iff]
  exact ⟨fun q ↦ by rw [hx, Function.comp_apply],
    fun p hp ↦ by_contra fun hcp ↦ hp (exists_laurentShift_eq (hm p hcp))⟩

variable (R ι Q) in
/-- **Coefficients of a completed regular chart with the boundary inverted.** For at least one
ray, the localization `Â_R[1/t]` of the completion `Â_R` of the regular chart `R[(ι →₀ ℕ) × Q]`
along the boundary, at the boundary monomial `t = x_1 ⋯ x_r`, is `R`-linearly isomorphic, by
taking coefficients, to the families `c : (ι →₀ ℤ) × Q → R` such that for every `h` only finitely
many exponents with some `a_i < h` carry a nonzero coefficient. Multiplication corresponds to
convolution (`TauCeti.Toric.completedChartLaurentCoeff_mul`). -/
noncomputable def completedChartLaurentCoeffEquiv :
    Localization.Away (completedBoundaryMonomial R ι Q) ≃ₗ[R] completedChartLaurentFamilies R ι Q :=
  .ofBijective (completedChartLaurentCoeff.codRestrict _
      completedChartLaurentCoeff_mem_completedChartLaurentFamilies)
    ⟨fun _ _ hzw ↦ completedChartLaurentCoeff_injective (congrArg Subtype.val hzw),
      fun c ↦ (exists_completedChartLaurentCoeff_eq c.property).imp fun _ hz ↦ Subtype.ext hz⟩

@[simp]
theorem coe_completedChartLaurentCoeffEquiv_apply
    (z : Localization.Away (completedBoundaryMonomial R ι Q)) :
    (completedChartLaurentCoeffEquiv R ι Q z : (ι →₀ ℤ) × Q → R) = completedChartLaurentCoeff z :=
  congrArg Subtype.val (LinearEquiv.ofBijective_apply _ z) |>.trans
    (LinearMap.codRestrict_apply _ _ z)

/-- The element of the localization with a given admissible Laurent family has that family as its
coefficients. -/
@[simp]
theorem completedChartLaurentCoeff_completedChartLaurentCoeffEquiv_symm
    (c : completedChartLaurentFamilies R ι Q) :
    completedChartLaurentCoeff ((completedChartLaurentCoeffEquiv R ι Q).symm c) = c := by
  rw [← coe_completedChartLaurentCoeffEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Only pairs of shifted exponents contribute to the convolution of the coefficients of `x / t^m`
and `y / t^n`. -/
private theorem finsum_laurentCoeff_mul_eq (m n : ℕ)
    (x y : AdicCompletion (Ideal.span {boundaryMonomial R ι Q})
      (AddMonoidAlgebra R ((ι →₀ ℕ) × Q))) (p : (ι →₀ ℤ) × Q) :
    ∑ᶠ (q : ((ι →₀ ℕ) × Q) × ((ι →₀ ℕ) × Q)) (_ : laurentShift (m + n) (q.1 + q.2) = p),
        completedChartCoeff x q.1 * completedChartCoeff y q.2 =
      ∑ᶠ (q : ((ι →₀ ℤ) × Q) × ((ι →₀ ℤ) × Q)) (_ : q.1 + q.2 = p),
        laurentCoeff m x q.1 * laurentCoeff n y q.2 := by
  set f := fun q : ((ι →₀ ℕ) × Q) × ((ι →₀ ℕ) × Q) ↦
    completedChartCoeff x q.1 * completedChartCoeff y q.2
  set g := fun q : ((ι →₀ ℤ) × Q) × ((ι →₀ ℤ) × Q) ↦ laurentCoeff m x q.1 * laurentCoeff n y q.2
  have hfg (q) : g (Prod.map (laurentShift m) (laurentShift n) q) = f q := by
    simp [f, g, laurentCoeff_laurentShift]
  -- Restricted to the supports, the shifts are a bijection between the two index sets.
  have key : ∑ᶠ q ∈ {q | laurentShift (m + n) (q.1 + q.2) = p} ∩ Function.support f, f q =
      ∑ᶠ q ∈ {q | q.1 + q.2 = p} ∩ Function.support g, g q := by
    refine finsum_mem_eq_of_bijOn (Prod.map (laurentShift m) (laurentShift n)) ⟨?_, ?_, ?_⟩ ?_
    · rintro q ⟨hq, hfq⟩
      refine ⟨?_, by rwa [Function.mem_support, hfg]⟩
      rw [Set.mem_ofPred_eq, ← hq, Prod.map_fst, Prod.map_snd, laurentShift_add]
    · exact ((laurentShift_injective m).prodMap (laurentShift_injective n)).injOn
    · rintro ⟨q₁, q₂⟩ ⟨hq, hgq⟩
      -- A pair carrying a nonzero product has both exponents in the range of the shifts.
      obtain ⟨r₁, rfl⟩ := exists_laurentShift_eq_of_laurentCoeff_ne_zero (left_ne_zero_of_mul hgq)
      obtain ⟨r₂, rfl⟩ := exists_laurentShift_eq_of_laurentCoeff_ne_zero (right_ne_zero_of_mul hgq)
      refine ⟨(r₁, r₂), ⟨?_, ?_⟩, rfl⟩
      · rw [Set.mem_ofPred_eq, ← laurentShift_add]
        exact hq
      · rwa [Function.mem_support, ← hfg]
    · exact fun q _ ↦ (hfg q).symm
  rw [finsum_mem_inter_support, finsum_mem_inter_support] at key
  exact key

/-- **Multiplication in a completed regular chart with the boundary inverted is convolution.** The
coefficient of a product at `p` is the `finsum`, over the decompositions `p = p₁ + p₂`, of the
products of the coefficients. -/
theorem completedChartLaurentCoeff_mul (z w : Localization.Away (completedBoundaryMonomial R ι Q))
    (p : (ι →₀ ℤ) × Q) :
    completedChartLaurentCoeff (z * w) p =
      ∑ᶠ (q : ((ι →₀ ℤ) × Q) × ((ι →₀ ℤ) × Q)) (_ : q.1 + q.2 = p),
        completedChartLaurentCoeff z q.1 * completedChartLaurentCoeff w q.2 := by
  obtain ⟨x, m, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) z
  obtain ⟨y, n, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (completedBoundaryMonomial R ι Q) w
  rw [← IsLocalization.mk'_mul, ← Submonoid.pow_add, completedChartLaurentCoeff_mk'_eq_laurentCoeff,
    completedChartLaurentCoeff_mk'_eq_laurentCoeff, completedChartLaurentCoeff_mk'_eq_laurentCoeff,
    ← finsum_laurentCoeff_mul_eq]
  revert p
  refine funext_iff.mp (laurentCoeff_eq_iff.mpr ⟨fun q ↦ ?_, fun p hp ↦ ?_⟩)
  · simp_rw [(laurentShift_injective (m + n)).eq_iff]
    exact completedChartCoeff_mul x y q
  · refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
    have hq : ¬laurentShift (m + n) (q.1 + q.2) = p := fun hq ↦ hp ⟨_, hq⟩
    simp [hq]

end TauCeti.Toric
