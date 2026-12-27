/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SatoTate.Coefficients
public import TauCeti.NumberTheory.SatoTate.ComponentMeasure
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RepresentationTheory.Compact.Invariants
import TauCeti.Topology.Algebra.Group.ContinuousAut.ClosedSubgroup
import TauCeti.Topology.Instances.Matrix.Compound
import TauCeti.Topology.Instances.Matrix.KroneckerPi

/-!
# The rationality condition for closed subgroups of `U(d)`

A closed subgroup `G` of `U(d)` is **rational** when every mixed moment
`∫ ∏ᵢ a_i(g)^(nᵢ) dμ_C` of the coefficients `a_i` of `det (1 - T g)` is an integer for the
component measure `μ_C` of **every** component `C` of `G`. This is the moment form of the third
Sato–Tate axiom (ST3) of Fité, Kedlaya, Rotger and Sutherland, and it is the condition recorded by
the LMFDB's `rational` flag. FKRS phrase (ST3) with the irreducible characters of `GL_d(ℂ)`; the
moment form only tests the polynomial characters, and the two agree for `G` inside `USp(d)` or
`O(d)`, where `det = ±1`. For a general closed `G ≤ U(d)` the moment form is weaker. It fails,
for example, for the group `μ(3) ≤ U(1)` of cube roots of unity, whose component `{ζ₃}` has
first moment `a_1(ζ₃) = -ζ₃` (`TauCeti.SatoTate.isRational_iff_of_finite`).

Whole-group moments are always integers, for every closed subgroup, and more generally for every
continuous homomorphism `φ : K → U(d)` from a compact group. Since `a_i = (-1)^i tr (⋀^i g)`, the
monomial `∏ᵢ a_i^(nᵢ)` is `± tr ρ`, where `ρ = ⊗ᵢ (⋀^i)^(⊗ nᵢ)` is the tensor product of exterior
powers of the standard representation, realized as a Kronecker product of compound matrices. The
Haar integral of the trace of a continuous matrix representation of a compact group is a natural
number (`MonoidHom.exists_nat_integral_trace`), because the Haar integral of a character is the
dimension of the invariants (`ContRepresentation.integral_character_eq_finrank_invariants`). So the
content of rationality is integrality on the components other than the identity component: on `G⁰`
the component measure is Haar measure of the compact group `G⁰`, and its moments are integers
again. In particular, connected groups are rational, and a finite group is rational exactly when
the characteristic polynomials of its elements have integer coefficients.

## Main definitions

* `TauCeti.SatoTate.IsRational G`: every mixed moment of the coefficients on every component of
  `G` is an integer.

## Main results

* `TauCeti.SatoTate.exists_int_integral_prod_coeff_of_continuous`: for a continuous homomorphism
  `φ` from a compact group `K` to `U(d)`, the Haar average over `K` of every monomial in the
  coefficients of `φ k` is an integer.
* `TauCeti.SatoTate.exists_int_integral_prod_coeff`: every mixed moment of a closed subgroup of
  `U(d)` over the whole group is an integer.
* `TauCeti.SatoTate.exists_int_integral_prod_coeff_componentMeasure_one`: every mixed moment on
  the identity component is an integer.
* `TauCeti.SatoTate.isRational_of_preconnectedSpace`: connected closed subgroups are rational;
  `TauCeti.SatoTate.isRational_uSpClosed_two`: so is `USp(2) = SU(2)`.
* `TauCeti.SatoTate.isRational_iff_of_finite`: a finite subgroup is rational exactly when every
  coefficient of every element is an integer.
* `TauCeti.SatoTate.isRational_conj_iff`: rationality is invariant under conjugation in `U(d)`,
  and more generally under isomorphisms preserving characteristic polynomials
  (`ContinuousMulEquiv.isRational_congr`).

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), the Sato–Tate axioms, (ST3).
* F. Fité, K. S. Kedlaya, A. V. Sutherland, *Sato–Tate groups of abelian threefolds: a
  preview of the classification*, Contemp. Math. 770 (2021), the rationality condition.
-/

public section

noncomputable section

open MeasureTheory Matrix

namespace TauCeti.SatoTate

variable {d : ℕ}

/-- **The rationality condition**, the moment form of the Sato–Tate axiom (ST3), for a closed
subgroup `G` of `U(d)`: for every component `C` of `G` and every exponent vector `n`, the mixed
moment `∫ ∏ᵢ a_i(g)^(nᵢ) dμ_C` of the coefficients of `det (1 - T g)` against the component
measure `μ_C` is an integer. FKRS state (ST3) with the irreducible characters of `GL_d(ℂ)`; this
moment form only tests polynomial characters, and agrees with it for `G` inside `USp(d)` or
`O(d)`, where `det = ±1`. -/
def IsRational (G : ClosedSubgroup (U d)) : Prop :=
  ∀ (C : componentGroup G) (n : Fin (d + 1) → ℕ),
    ∃ z : ℤ, ∫ g, ∏ i : Fin (d + 1), coeff (g : U d) i ^ n i ∂componentMeasure G C = z

theorem isRational_def (G : ClosedSubgroup (U d)) :
    IsRational G ↔ ∀ (C : componentGroup G) (n : Fin (d + 1) → ℕ),
      ∃ z : ℤ, ∫ g, ∏ i : Fin (d + 1), coeff (g : U d) i ^ n i ∂componentMeasure G C = z :=
  Iff.rfl

/-! ### Monomials in the coefficients as characters -/

/-- The index type of the tensor product `⊗ᵢ (⋀^i ℂ^d)^(⊗ nᵢ)`: a family choosing an `i`-element
subset of `Fin d` for each of the `nᵢ` factors `⋀^i`. -/
private abbrev MonomialIndex (n : Fin (d + 1) → ℕ) : Type :=
  ∀ s : Σ i : Fin (d + 1), Fin (n i), Set.powersetCard (Fin d) (s.1 : ℕ)

/-- The matrix representation `g ↦ ⊗ᵢ (⋀^i g)^(⊗ nᵢ)` of `U(d)`, the Kronecker product of
`nᵢ` copies of the `i`-th compound matrix for each `i`. -/
private def monomialRep (n : Fin (d + 1) → ℕ) :
    U d →* Matrix (MonomialIndex n) (MonomialIndex n) ℂ :=
  kroneckerPiHom fun s ↦ (compoundMonoidHom ℂ (Fin d) s.1).comp (unitaryGroup (Fin d) ℂ).subtype

private theorem monomialRep_apply (n : Fin (d + 1) → ℕ) (g : U d) :
    monomialRep n g = kroneckerPi fun s : Σ i : Fin (d + 1), Fin (n i) ↦
      (g : Matrix (Fin d) (Fin d) ℂ).compound s.1 := by
  simp [monomialRep]

private theorem continuous_monomialRep (n : Fin (d + 1) → ℕ) : Continuous (monomialRep n) := by
  simp only [funext (monomialRep_apply n)]
  exact .matrix_kroneckerPi fun s ↦ continuous_subtypeVal.matrix_compound _

/-- A monomial in the coefficients is, up to sign, the trace of `monomialRep`, because
`a_i = (-1)^i tr (⋀^i g)` and traces multiply under Kronecker products. -/
private theorem prod_coeff_pow_eq (n : Fin (d + 1) → ℕ) (g : U d) :
    ∏ i : Fin (d + 1), coeff g i ^ n i =
      (-1) ^ (∑ i : Fin (d + 1), (i : ℕ) * n i) * (monomialRep n g).trace := by
  simp only [monomialRep_apply, trace_kroneckerPi, Fintype.prod_sigma, coeff_def,
    coeff_charpolyRev, ← trace_compound, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  -- The `Fintype` instance of each factor still mentions the pair `⟨i, k⟩`, which blocks
  -- `Finset.prod_const`; it reduces to the instance of the `i`-th factor, so the goal closes by
  -- `rfl` once the power is written as a product.
  congr 1
  refine Fintype.prod_congr _ _ fun i ↦ ?_
  rw [← Fin.prod_const]

/-! ### Integrality of moments -/

/-- **Moments over a compact group are integers.** For a continuous homomorphism `φ : K →* U(d)`
from a compact group, the Haar average over `K` of every monomial `∏ᵢ a_i(φ k)^(nᵢ)` in the
coefficients of `det (1 - T φ(k))` is an integer. -/
theorem exists_int_integral_prod_coeff_of_continuous {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (φ : K →* U d)
    (hφ : Continuous φ) (n : Fin (d + 1) → ℕ) :
    ∃ z : ℤ, ∫ k, ∏ i : Fin (d + 1), coeff (φ k) i ^ n i ∂haarProb K = z := by
  obtain ⟨m, hm⟩ := ((monomialRep n).comp φ).exists_nat_integral_trace
    ((continuous_monomialRep n).comp hφ)
  refine ⟨(-1) ^ (∑ i : Fin (d + 1), (i : ℕ) * n i) * m, ?_⟩
  simp only [MonoidHom.comp_apply] at hm
  simp only [prod_coeff_pow_eq, integral_const_mul, hm]
  norm_cast

/-- **Whole-group moments are integers.** For every closed subgroup `G` of `U(d)` and every
exponent vector `n`, the mixed moment `∫ ∏ᵢ a_i(g)^(nᵢ) dμ_G` over the whole group is an integer.
Rationality asks for the same on every component. -/
theorem exists_int_integral_prod_coeff (G : ClosedSubgroup (U d)) (n : Fin (d + 1) → ℕ) :
    ∃ z : ℤ, ∫ g, ∏ i : Fin (d + 1), coeff (g : U d) i ^ n i ∂haarProb G.toSubgroup = z :=
  exists_int_integral_prod_coeff_of_continuous G.toSubgroup.subtype continuous_subtypeVal n

/-- **Moments on the identity component are integers.** The component measure of `G⁰` is the
Haar measure of the compact group `G⁰`, so its mixed moments are integers: the rationality
condition is only a condition on the components other than `G⁰`. -/
theorem exists_int_integral_prod_coeff_componentMeasure_one (G : ClosedSubgroup (U d))
    (n : Fin (d + 1) → ℕ) :
    ∃ z : ℤ, ∫ g, ∏ i : Fin (d + 1), coeff (g : U d) i ^ n i ∂componentMeasure G 1 = z := by
  rw [← QuotientGroup.mk_one, integral_componentMeasure_mk]
  simp only [one_mul]
  exact exists_int_integral_prod_coeff_of_continuous
    (G.toSubgroup.subtype.comp (identityComponent G).subtype)
    (continuous_subtypeVal.comp continuous_subtypeVal) n

/-! ### Rational groups -/

/-- **Connected groups are rational.** A connected closed subgroup of `U(d)` has a single component
measure, its Haar measure, whose moments are integers. -/
theorem isRational_of_preconnectedSpace (G : ClosedSubgroup (U d))
    [PreconnectedSpace G.toSubgroup] : IsRational G := fun C n ↦ by
  rw [componentMeasure_eq_haarProb]
  exact exists_int_integral_prod_coeff G n

/-- The connected group `USp(2) = SU(2)` is rational. -/
theorem isRational_uSpClosed_two : IsRational (uSpClosed 2) :=
  have := (numComponents_eq_one_iff (uSpClosed 2)).mp (numComponents_uSpClosed_two)
  isRational_of_preconnectedSpace _

/-- **Finite rational groups.** A finite subgroup of `U(d)` is rational exactly when the
characteristic polynomials of its elements have integer coefficients: its component measures are
the Dirac masses at its elements. -/
theorem isRational_iff_of_finite (G : ClosedSubgroup (U d)) [Finite G.toSubgroup] :
    IsRational G ↔ ∀ (g : G.toSubgroup) (i : ℕ), ∃ z : ℤ, coeff (g : U d) i = z := by
  refine ⟨fun h g i ↦ ?_, fun h C n ↦ ?_⟩
  · rcases le_or_gt i d with hi | hi
    · obtain ⟨z, hz⟩ := h g (Pi.single ⟨i, Nat.lt_succ_of_le hi⟩ 1)
      refine ⟨z, ?_⟩
      rw [componentMeasure_mk_eq_dirac, integral_dirac,
        Fintype.prod_eq_single _ fun j hj ↦ by rw [Pi.single_eq_of_ne hj, pow_zero],
        Pi.single_eq_same, pow_one] at hz
      exact hz
    · exact ⟨0, by rw [coeff_eq_zero_of_dim_lt _ hi, Int.cast_zero]⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective C
    choose z hz using h g
    refine ⟨∏ i : Fin (d + 1), z i ^ n i, ?_⟩
    rw [componentMeasure_mk_eq_dirac, integral_dirac]
    push_cast
    simp only [hz]

/-! ### Invariance under isomorphisms and conjugation -/

/-- Rationality is carried along isomorphisms of topological groups preserving characteristic
polynomials: such an isomorphism carries component measures to component measures and does not
change the coefficients. -/
theorem IsRational.map {G K : ClosedSubgroup (U d)} (e : G.toSubgroup ≃ₜ* K.toSubgroup)
    (he : ∀ x, ((e x : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
      ((x : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly)
    (h : IsRational G) : IsRational K := fun C n ↦ by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective C
  obtain ⟨z, hz⟩ := h (e.symm k) n
  refine ⟨z, ?_⟩
  rw [← e.apply_symm_apply k, e.integral_componentMeasure_mk]
  simpa only [coeff_def, ← reverse_charpoly, he] using hz

/-- Rationality is invariant under isomorphisms of topological groups preserving characteristic
polynomials. -/
theorem _root_.ContinuousMulEquiv.isRational_congr {G K : ClosedSubgroup (U d)}
    (e : G.toSubgroup ≃ₜ* K.toSubgroup)
    (he : ∀ x, ((e x : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
      ((x : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly) :
    IsRational G ↔ IsRational K :=
  ⟨IsRational.map e he,
    IsRational.map e.symm fun y ↦ by rw [← he, ContinuousMulEquiv.apply_symm_apply]⟩

/-- **Rationality is invariant under conjugation in `U(d)`**: if the members of `K` are the
conjugates `g x g⁻¹` of the members `x` of `G`, then `K` is rational exactly when `G` is. -/
theorem isRational_conj_iff {G K : ClosedSubgroup (U d)} (g : U d)
    (hK : ∀ x, x ∈ K ↔ g⁻¹ * x * g ∈ G) : IsRational K ↔ IsRational G :=
  ((ContinuousAut.conjOfSubgroups g hK).isRational_congr fun x ↦ by
    rw [ContinuousAut.coe_conjOfSubgroups_apply, UnitaryGroup.charpoly_mul_mul_inv]).symm

end TauCeti.SatoTate

end
