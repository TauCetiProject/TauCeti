/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Overlattice
public import TauCeti.NumberTheory.HermitianLocalDensity.ChoYamauchiWeight
import TauCeti.RingTheory.Length

/-!
# The normalized Siegel polynomial of an integral Hermitian lattice

Let `R` be a local ring, star-stable in a field `K` with involution, and `L` an integral Hermitian
lattice over `R` (`TauCeti.IntegralHermitianLattice`). For a parameter `q` in a commutative ring
`S`, the **normalized Siegel polynomial** of `L` is

`D_L(X) = ∑_{L ⊆ L' ⊆ L'^∨} X ^ (2 length(L' / L)) m_q(t(L'); X)`,

the sum over the integral overlattices `L'` of `L`
(`TauCeti.IntegralHermitianLattice.overlattices`), where `length(L' / L)` is the length of the
`R`-module `L' / L`, `t(L')` is the type of `L'`, the number of its nonzero fundamental invariants,
and `m_q(a; X) = ∏_{i < a} (1 - (-q) ^ i X)` is the Cho–Yamauchi weight
(`TauCeti.choYamauchiWeight`). The length is taken through `ENat.toNat`, so a quotient `L' / L` of
infinite length would contribute the exponent `0`; this does not occur when `K` is the fraction
field of a discrete valuation ring `R`, where `L' / L` has finite length. The sum is a `finsum`:
when `R` is a noetherian local domain of dimension at most one with finite residue field and
fraction field `K`, for instance a discrete valuation ring, and the form is nondegenerate, there
are finitely many integral overlattices (`TauCeti.IntegralHermitianLattice.finite_overlattices`),
and whenever there are finitely many it is the finite sum of the formula
(`TauCeti.IntegralHermitianLattice.normalizedSiegelPolynomial_eq_sum`).

For an unramified quadratic extension `F / F₀` of nonarchimedean local fields of characteristic
different from `2` (the residue characteristic may be `2`), with `R = O_F` and `q = #k_{F₀}`,
Li–Zhang show that `D_L` interpolates the normalized local densities of a lattice `L` for a
nondegenerate hermitian form, the hermitian analogue of Cho–Yamauchi's reformulation of the Siegel
series of quadratic forms:
`D_L((-q) ^ (-k)) = Den(⟨1⟩_{n + k}, L) / Den(⟨1⟩_{n + k}, ⟨1⟩_n)` for `k ≥ 0`, where `n` is the
rank of `L`. For a full-rank lattice in the nonsplit hermitian space the central derivative
`∂Den(L) = -D_L'(1)` is the analytic side of the Kudla–Rapoport identity. That interpolation is
not proved in this file, which develops `D_L` from its overlattice formula.

## Main definitions

* `TauCeti.IntegralHermitianLattice.normalizedSiegelPolynomial`: the polynomial `D_L(X)`.

## Main statements

* `TauCeti.IntegralHermitianLattice.normalizedSiegelPolynomial_eq_sum`: the formula as a finite
  sum, when `L` has finitely many integral overlattices.
* `TauCeti.IntegralHermitianLattice.eval_one_normalizedSiegelPolynomial`: `D_L(1)` counts the
  integral overlattices of type `0`.
* `TauCeti.IntegralHermitianLattice.eval_one_normalizedSiegelPolynomial_of_odd`: `D_L(1) = 0` when
  `L` has odd valuation, for a nondegenerate form over a discrete valuation ring with fraction
  field `K`.
* `TauCeti.IntegralHermitianLattice.IsSelfDual.normalizedSiegelPolynomial_eq_one`: a self-dual
  lattice has `D_L = 1`.
* `TauCeti.IntegralHermitianLattice.normalizedSiegelPolynomial_map`: `D_L` is invariant under
  isometries.
* `TauCeti.IntegralHermitianLattice.map_normalizedSiegelPolynomial`: compatibility with a change of
  coefficient ring.
* `TauCeti.IntegralHermitianLattice.normalizedSiegelPolynomial_eq_sum_range_neg_X_pow`: a lattice
  `R e` of rank one with `H e e = u ϖ ^ a` has `D_L(X) = ∑_{i = 0}^{a} (-X) ^ i`.

## References

* Sungmun Cho and Takuya Yamauchi, *A reformulation of the Siegel series and intersection
  numbers*, Math. Ann. 377 (2020), §3.
* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer.
  Math. Soc. 35 (2022), §3.2 and Theorem 3.5.1.
-/

public section

open Finset IsLocalRing Module Polynomial

namespace TauCeti

namespace IntegralHermitianLattice

variable {K V W S S' : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {R : Subring K} {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K}
  {G : W →ₛₗ[starRingEnd K] W →ₗ[K] K} [CommRing S] [CommRing S']

section LocalRing

variable [IsLocalRing R]

/-- The **normalized Siegel polynomial** `D_L(X) = ∑_{L'} X ^ (2 length(L' / L)) m_q(t(L'); X)`
of an integral Hermitian lattice `L` with parameter `q`, summed over the integral overlattices `L'`
of `L`, where `t(L')` is the type of `L'` and `m_q` is the Cho–Yamauchi weight. The length of
`L' / L` is taken through `ENat.toNat`, so an infinite length gives the exponent `0`. The sum is a
`finsum`, a finite sum whenever `L` has finitely many integral overlattices
(`TauCeti.IntegralHermitianLattice.normalizedSiegelPolynomial_eq_sum`). -/
noncomputable def normalizedSiegelPolynomial (L : IntegralHermitianLattice R H) (q : S) : S[X] :=
  ∑ᶠ L' ∈ L.overlattices,
    X ^ (2 * (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat) *
      choYamauchiWeight q L'.type

/-- The defining formula of the normalized Siegel polynomial. -/
theorem normalizedSiegelPolynomial_def (L : IntegralHermitianLattice R H) (q : S) :
    L.normalizedSiegelPolynomial q = ∑ᶠ L' ∈ L.overlattices,
      X ^ (2 * (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat) *
        choYamauchiWeight q L'.type :=
  (rfl)

/-- **Self-dual lattices.** A self-dual lattice has normalized Siegel polynomial `1`. -/
theorem IsSelfDual.normalizedSiegelPolynomial_eq_one {L : IntegralHermitianLattice R H}
    (hL : L.IsSelfDual) (q : S) : L.normalizedSiegelPolynomial q = 1 := by
  rw [normalizedSiegelPolynomial_def, hL.overlattices_eq, finsum_mem_singleton,
    Submodule.comap_subtype_self, hL.type_eq_zero, choYamauchiWeight_zero,
    length_eq_zero (M := ↥L.carrier ⧸ (⊤ : Submodule R L.carrier))]
  simp

/-- **Isometry invariance.** Transport along an isometry preserves the normalized Siegel
polynomial. -/
@[simp]
theorem normalizedSiegelPolynomial_map (L : IntegralHermitianLattice R H) (e : V ≃ₗ[K] W)
    (he : ∀ x y, G (e x) (e y) = H x y) (q : S) :
    (L.map e he).normalizedSiegelPolynomial q = L.normalizedSiegelPolynomial q := by
  rw [normalizedSiegelPolynomial_def, normalizedSiegelPolynomial_def, overlattices_map,
    finsum_mem_image (map_injective he).injOn]
  refine finsum_mem_congr rfl fun L' _ ↦ ?_
  rw [type_map, carrier_map, carrier_map,
    length_quotient_comap_subtype_map (f := (e : V →ₗ[K] W).restrictScalars R) e.injective]

/-- **Change of coefficients.** A ring homomorphism `f` maps the normalized Siegel polynomial with
parameter `q` to the one with parameter `f q`. -/
@[simp]
theorem map_normalizedSiegelPolynomial (L : IntegralHermitianLattice R H) (f : S →+* S')
    (q : S) : (L.normalizedSiegelPolynomial q).map f = L.normalizedSiegelPolynomial (f q) := by
  rcases subsingleton_or_nontrivial S' with hS' | hS'
  · exact Subsingleton.elim _ _
  have := f.domain_nontrivial
  rw [normalizedSiegelPolynomial_def, normalizedSiegelPolynomial_def]
  by_cases hfin : L.overlattices.Finite
  · have h := AddMonoidHom.map_finsum_mem (fun L' : IntegralHermitianLattice R H ↦
      X ^ (2 * (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat) *
        choYamauchiWeight q L'.type) (mapRingHom f).toAddMonoidHom hfin
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, coe_mapRingHom] at h
    rw [h]
    exact finsum_mem_congr rfl fun _ _ ↦ by simp
  -- With infinitely many integral overlattices both sums are `0`, since no summand vanishes.
  rw [finsum_mem_eq_zero_of_infinite, finsum_mem_eq_zero_of_infinite, Polynomial.map_zero] <;>
  · rwa [Set.inter_eq_left.2 fun L' _ ↦ X_pow_mul_choYamauchiWeight_ne_zero _ _ _]

/-- **The overlattice formula as a finite sum.** If `L` has finitely many integral overlattices,
as it does for a nondegenerate form over a discrete valuation ring with finite residue field and
fraction field `K` (`TauCeti.IntegralHermitianLattice.finite_overlattices`), then `D_L(X)` is the
finite sum over them of `X ^ (2 length(L' / L)) m_q(t(L'); X)`. -/
theorem normalizedSiegelPolynomial_eq_sum (L : IntegralHermitianLattice R H)
    (hfin : L.overlattices.Finite) (q : S) :
    L.normalizedSiegelPolynomial q = ∑ L' ∈ hfin.toFinset,
      X ^ (2 * (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat) *
        choYamauchiWeight q L'.type :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- **The value at `X = 1`.** If `L` has finitely many integral overlattices, `D_L(1)` is the
number of those of type `0`, that is, for a nondegenerate form over a discrete valuation ring with
fraction field `K`, of the self-dual ones
(`TauCeti.IntegralHermitianLattice.isSelfDual_iff_type_eq_zero`). -/
theorem eval_one_normalizedSiegelPolynomial (L : IntegralHermitianLattice R H)
    (hfin : L.overlattices.Finite) (q : S) :
    (L.normalizedSiegelPolynomial q).eval 1 = #{L' ∈ hfin.toFinset | L'.type = 0} := by
  rw [normalizedSiegelPolynomial_eq_sum L hfin, eval_finsetSum, natCast_card_filter]
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, choYamauchiWeight_eval_one_eq_ite]

/-- If no integral overlattice of `L` has type `0`, then `D_L(1) = 0`. -/
theorem eval_one_normalizedSiegelPolynomial_of_forall_type_ne_zero
    (L : IntegralHermitianLattice R H) (h : ∀ L' ∈ L.overlattices, L'.type ≠ 0) (q : S) :
    (L.normalizedSiegelPolynomial q).eval 1 = 0 := by
  by_cases hfin : L.overlattices.Finite
  · rw [eval_one_normalizedSiegelPolynomial L hfin, filter_false_of_mem fun L' hL' ↦
      h L' (hfin.mem_toFinset.1 hL'), card_empty, Nat.cast_zero]
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  -- With infinitely many integral overlattices the `finsum` defining `D_L` is `0`, since no
  -- summand vanishes.
  rw [normalizedSiegelPolynomial_def, finsum_mem_eq_zero_of_infinite, eval_zero]
  rwa [Set.inter_eq_left.2 fun L' _ ↦ X_pow_mul_choYamauchiWeight_ne_zero _ _ _]

end LocalRing

section DiscreteValuationRing

variable [IsDiscreteValuationRing R]

/-- **The value at `X = 1` in odd valuation.** If `L` has odd valuation for a nondegenerate form,
then `D_L(1) = 0`: no integral overlattice of `L` is self-dual. -/
theorem eval_one_normalizedSiegelPolynomial_of_odd [IsFractionRing R K]
    {L : IntegralHermitianLattice R H} (hH : H.SeparatingLeft) (hL : Odd L.valuation) (q : S) :
    (L.normalizedSiegelPolynomial q).eval 1 = 0 :=
  L.eval_one_normalizedSiegelPolynomial_of_forall_type_ne_zero (fun _ h ↦
    (isSelfDual_iff_type_eq_zero hH).not.1 (not_isSelfDual_of_odd_of_mem_overlattices hH hL h)) q

/-- The overlattice sum of a lattice of rank one, indexed by the index `j` of the overlattice:
`∑_{2 j ≤ a} X ^ (2 j) m_q(t_j; X) = ∑_{i ≤ a} (-X) ^ i`, where `t_j` is `1` if `2 j < a` and `0`
if `2 j = a`. -/
private theorem sum_range_X_pow_mul_choYamauchiWeight (q : S) (a : ℕ) :
    ∑ j ∈ range (a / 2 + 1), X ^ (2 * j) * choYamauchiWeight q (if 0 < a - 2 * j then 1 else 0) =
      ∑ i ∈ range (a + 1), (-X : S[X]) ^ i := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simp [sum_range_succ, sub_eq_add_neg]
  | more a ih _ =>
    -- Both sides are `1 - X` plus `X ^ 2` times the corresponding side for `a`.
    have hterm (j : ℕ) : X ^ (2 * (j + 1)) *
        choYamauchiWeight q (if 0 < a + 2 - 2 * (j + 1) then 1 else 0) =
        X ^ 2 * (X ^ (2 * j) * choYamauchiWeight q (if 0 < a - 2 * j then 1 else 0)) := by
      rw [show a + 2 - 2 * (j + 1) = a - 2 * j by omega]
      ring
    rw [show a + 2 + 1 = a + 1 + 1 + 1 from rfl, geom_sum_succ, geom_sum_succ, ← ih,
      show (a + 2) / 2 + 1 = a / 2 + 1 + 1 by omega, sum_range_succ',
      sum_congr rfl fun j _ ↦ hterm j, ← mul_sum]
    simp only [mul_zero, pow_zero, one_mul, tsub_zero, show 0 < a + 2 by omega, ite_true,
      choYamauchiWeight_one]
    ring

/-- **Lattices of rank one.** If `L = R e` and `H e e = u ϖ ^ a` for a uniformizer `ϖ` and a unit
`u`, then `D_L(X) = ∑_{i = 0}^{a} (-X) ^ i = 1 - X + X ^ 2 - ⋯ + (-X) ^ a`, independently of `q`. -/
theorem normalizedSiegelPolynomial_eq_sum_range_neg_X_pow {L : IntegralHermitianLattice R H}
    {e : V} (hL : L.carrier = R ∙ e) {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ)
    {a : ℕ} (hee : H e e = ((u * ϖ ^ a : R) : K)) (q : S) :
    L.normalizedSiegelPolynomial q = ∑ i ∈ range (a + 1), (-X) ^ i := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp only [map_zero, eq_comm, ZeroMemClass.coe_eq_zero] at hee
    exact mul_ne_zero u.ne_zero (pow_ne_zero a hϖ.ne_zero) hee
  have hmem (L' : IntegralHermitianLattice R H) :=
    mem_overlattices_iff_of_carrier_eq_span_singleton hL hϖ u hee (L' := L')
  -- The index `length(L' / L)` identifies the integral overlattices with `{j | 2 j ≤ a}`.
  set ℓ : IntegralHermitianLattice R H → ℕ :=
    fun L' ↦ (length R (L'.carrier ⧸ L.carrier.comap L'.carrier.subtype)).toNat
  have hℓ {L' : IntegralHermitianLattice R H} {j : ℕ}
      (h : L'.carrier = R ∙ ((ϖ : K) ^ j)⁻¹ • e) : ℓ L' = j :=
    length_quotient_of_carrier_eq_span_singleton hL he0 hϖ h
  have hbij : Set.BijOn ℓ L.overlattices {j | 2 * j ≤ a} := by
    refine ⟨fun L' hL' ↦ ?_, fun L₁ h₁ L₂ h₂ h ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨j, hj, hL'j⟩ := (hmem L').1 hL'
      rwa [Set.mem_ofPred_eq, hℓ hL'j]
    · obtain ⟨j₁, -, hj₁⟩ := (hmem L₁).1 h₁
      obtain ⟨j₂, -, hj₂⟩ := (hmem L₂).1 h₂
      have hj : j₁ = j₂ := by rw [← hℓ hj₁, ← hℓ hj₂, h]
      exact IntegralHermitianLattice.ext (hj₁.trans (hj ▸ hj₂.symm))
    · obtain ⟨L', hL'⟩ := (exists_carrier_eq_span_singleton_inv_pow_smul_iff hL hϖ u hee j).2 hj
      exact ⟨L', (hmem L').2 ⟨j, hj, hL'⟩, hℓ hL'⟩
  rw [normalizedSiegelPolynomial_def, finsum_mem_eq_of_bijOn ℓ hbij
    (g := fun j ↦ X ^ (2 * j) * choYamauchiWeight q (if 0 < a - 2 * j then 1 else 0)),
    show {j | 2 * j ≤ a} = ↑(range (a / 2 + 1)) by ext; simp; omega, finsum_mem_coe_finset,
    sum_range_X_pow_mul_choYamauchiWeight]
  intro L' hL'
  obtain ⟨j, -, hL'j⟩ := (hmem L').1 hL'
  rw [hℓ hL'j, length_quotient_of_carrier_eq_span_singleton hL he0 hϖ hL'j, type_def,
    fundamentalInvariants_of_carrier_eq_span_singleton hϖ u hee hL'j, ← Multiset.cons_zero,
    Multiset.countP_cons, Multiset.countP_zero, zero_add]

/-- A lattice of rank one with Gram value `ϖ ^ 3` has `D_L(X) = 1 - X + X ^ 2 - X ^ 3`, with
`D_L(1) = 0` and negative derivative `-D_L'(1) = 2` at `X = 1`. -/
example {L : IntegralHermitianLattice R H} {e : V} (hL : L.carrier = R ∙ e)
    {ϖ : R} (hϖ : Irreducible ϖ) (hee : H e e = ((ϖ ^ 3 : R) : K)) (q : ℤ) :
    L.normalizedSiegelPolynomial q = 1 - X + X ^ 2 - X ^ 3 ∧
      (L.normalizedSiegelPolynomial q).eval 1 = 0 ∧
      -(derivative (L.normalizedSiegelPolynomial q)).eval 1 = 2 := by
  have h : L.normalizedSiegelPolynomial q = 1 - X + X ^ 2 - X ^ 3 := by
    rw [normalizedSiegelPolynomial_eq_sum_range_neg_X_pow hL hϖ 1 (by rw [hee, Units.val_one,
      one_mul])]
    simp only [sum_range_succ, sum_range_zero]
    ring
  rw [h]
  refine ⟨rfl, ?_, ?_⟩ <;> simp

end DiscreteValuationRing

end IntegralHermitianLattice

end TauCeti
