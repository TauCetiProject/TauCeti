/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.FieldEvaluation
public import TauCeti.Geometry.Variational.PolynomialJet.NoetherFirst
import Mathlib.LinearAlgebra.BilinearMap
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# First-order Lagrangians and the canonical stress tensor

For a polynomial Lagrangian `L(x, u, uᵢ)`, write `pⁱₐ = ∂L/∂uᵃᵢ`. The first variation has
the explicit boundary term `Θⁱ = ∑ₐ pⁱₐ Qᵃ`. In particular the canonical stress tensor

`Tⁱⱼ = ∑ₐ pⁱₐ uᵃⱼ - δⁱⱼ L`

has divergence `∑ᵢ Dᵢ Tⁱⱼ = -∑ₐ uᵃⱼ Eₐ(L) - ∂L/∂xʲ`, including explicit base dependence.
The sign of `T` is the opposite of the Noether current for the characteristic `Qᵃ = -uᵃⱼ`
in `PolynomialJet.exists_totalDivergence_add_single_eq_finsum_mul_euler`.

## Main results

* `PolynomialJet.euler_of_mem_stage_one` computes `Eₐ(L) = ∂L/∂uᵃ - ∑ᵢ Dᵢ pⁱₐ`.
* `PolynomialJet.evolutionaryDeriv_of_mem_stage_one` gives the first variation with
  `PolynomialJet.firstOrderBoundaryTerm`.
* `PolynomialJet.totalDivergence_canonicalStress` gives the local balance law even away
  from solutions of the field equations.
* `PolynomialJet.sum_apply_fieldEval_canonicalStress` evaluates this law along a field.

## References

* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed. (1993),
  Chapters 4 and 5, for first variation and translation symmetries.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι α : Type*} [Fintype ι]

/-- In a first-order density the only contributing multi-indices are zero and the singletons. -/
private theorem finsum_pderiv_of_mem_stage_one [CommSemiring R] (a : α)
    {L : PolynomialJet R ι α} (hL : L ∈ stage R ι α 1)
    (F : (ι →₀ ℕ) → PolynomialJet R ι α → PolynomialJet R ι α) (hF : ∀ I, F I 0 = 0) :
    ∑ᶠ I, F I (pderiv (Sum.inr (a, I)) L) =
      F 0 (pderiv (Sum.inr (a, 0)) L) +
        ∑ i, F (Finsupp.single i 1) (pderiv (Sum.inr (a, Finsupp.single i 1)) L) := by
  classical
  let S := Finset.univ.image fun i : ι ↦ Finsupp.single i (1 : ℕ)
  have hz : (0 : ι →₀ ℕ) ∉ S := by simp [S]
  rw [finsum_eq_sum_of_support_subset _ (s := insert 0 S) ?_, Finset.sum_insert hz]
  · rw [Finset.sum_image (Finsupp.single_left_injective one_ne_zero).injOn]
  intro I hI
  have hmem : Sum.inr (a, I) ∈ L.vars := by
    by_contra h
    exact hI (by simp [pderiv_eq_zero_of_notMem_vars h, hF])
  have hdeg := (mem_stage_iff L 1).mp hL a I hmem
  rcases Nat.eq_zero_or_pos I.degree with h | h
  · exact Finset.mem_insert.mpr (.inl ((Finsupp.degree_eq_zero_iff I).mp h))
  · have hr : I ∈ Set.range (fun i : ι ↦ Finsupp.single i (1 : ℕ)) := by
      rw [Finsupp.range_single_one]
      exact le_antisymm hdeg h
    obtain ⟨i, rfl⟩ := hr
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- The Euler operator on first-order densities is the field partial derivative minus
the total divergence of the momenta. -/
theorem euler_of_mem_stage_one [CommRing R] (a : α) {L : PolynomialJet R ι α}
    (hL : L ∈ stage R ι α 1) :
    euler a L = pderiv (Sum.inr (a, 0)) L -
      ∑ i, totalDeriv i (pderiv (Sum.inr (a, Finsupp.single i 1)) L) := by
  rw [euler_apply, finsum_pderiv_of_mem_stage_one a hL
    (fun I y ↦ (-1 : R) ^ I.degree • iteratedTotalDeriv I y) (by simp)]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]

omit [Fintype ι] in
/-- The boundary pairing has finite support in the field index at any fixed jet index. -/
theorem hasFiniteSupport_mul_pderiv_field [CommSemiring R] (Q : α → PolynomialJet R ι α)
    (L : PolynomialJet R ι α) (I : ι →₀ ℕ) :
    Function.HasFiniteSupport fun a ↦ Q a * pderiv (Sum.inr (a, I)) L :=
  hasFiniteSupport_pderiv (e := fun a ↦ Sum.inr (a, I))
    (by intro a b h; simpa using h) L (fun a x ↦ Q a * x) (by simp)

/-- The first-order boundary term `Θⁱ = ∑ₐ Qᵃ ∂L/∂uᵃᵢ` as a bilinear map of the density
and the characteristic. The sum has finite support even for an infinite family of fields. -/
def firstOrderBoundaryTerm [CommSemiring R] :
    PolynomialJet R ι α →ₗ[R] (α → PolynomialJet R ι α) →ₗ[R] ι →₀ PolynomialJet R ι α :=
  LinearMap.mk₂ R (fun L Q ↦ Finsupp.equivFunOnFinite.symm fun i ↦
    ∑ᶠ a, Q a * pderiv (Sum.inr (a, Finsupp.single i 1)) L)
    (fun L K Q ↦ by
      ext1 i
      simp only [Finsupp.coe_equivFunOnFinite_symm, add_apply, map_add, mul_add]
      exact finsum_add_distrib (hasFiniteSupport_mul_pderiv_field Q L _)
        (hasFiniteSupport_mul_pderiv_field Q K _))
    (fun c L Q ↦ by
      ext1 i
      simp only [Finsupp.coe_equivFunOnFinite_symm, smul_apply, Derivation.map_smul,
        mul_smul_comm]
      exact (smul_finsum' c (hasFiniteSupport_mul_pderiv_field Q L _)).symm)
    (fun L Q P ↦ by
      ext1 i
      simp only [Finsupp.coe_equivFunOnFinite_symm, add_apply, Pi.add_apply, add_mul]
      exact finsum_add_distrib (hasFiniteSupport_mul_pderiv_field Q L _)
        (hasFiniteSupport_mul_pderiv_field P L _))
    (fun c L Q ↦ by
      ext1 i
      simp only [Finsupp.coe_equivFunOnFinite_symm, smul_apply, Pi.smul_apply,
        smul_mul_assoc]
      exact (smul_finsum' c (hasFiniteSupport_mul_pderiv_field Q L _)).symm)

@[simp]
theorem firstOrderBoundaryTerm_apply [CommSemiring R] (L : PolynomialJet R ι α)
    (Q : α → PolynomialJet R ι α) (i : ι) :
    firstOrderBoundaryTerm L Q i =
      ∑ᶠ a, Q a * pderiv (Sum.inr (a, Finsupp.single i 1)) L :=
  (rfl)

variable [CommRing R]

/-- **First variation with an explicit boundary term.** The evolutionary derivative
of a first-order Lagrangian is the Euler pairing plus the divergence of `Θ`. -/
theorem evolutionaryDeriv_of_mem_stage_one (Q : α → PolynomialJet R ι α)
    {L : PolynomialJet R ι α} (hL : L ∈ stage R ι α 1) :
    evolutionaryDeriv Q L =
      ∑ᶠ a, Q a * euler a L + totalDivergence R ι α (firstOrderBoundaryTerm L Q) := by
  have hfin := hasFiniteSupport_pderiv Sum.inr_injective L
    (fun aI x ↦ x * iteratedTotalDeriv aI.2 (Q aI.1)) (by simp)
  have hQ (i : ι) := hasFiniteSupport_mul_pderiv_field Q L (Finsupp.single i 1)
  have hD (i : ι) := (hQ i).fun_comp (map_zero (totalDeriv i))
  have hdiv : totalDivergence R ι α (firstOrderBoundaryTerm L Q) =
      ∑ᶠ a, ∑ i, totalDeriv i (Q a * pderiv (Sum.inr (a, Finsupp.single i 1)) L) := by
    rw [totalDivergence_eq_sum, finsum_sum_comm _ _ fun i _ ↦ hD i]
    exact Finset.sum_congr rfl fun i _ ↦ map_finsum _ (hQ i)
  rw [evolutionaryDeriv_apply, finsum_curry _ hfin, hdiv,
    ← finsum_add_distrib (hasFiniteSupport_mul_euler Q L) (Function.HasFiniteSupport.sum hD _)]
  refine finsum_congr fun a ↦ ?_
  rw [finsum_pderiv_of_mem_stage_one a hL (fun I y ↦ y * iteratedTotalDeriv I (Q a))
    (by simp), euler_of_mem_stage_one a hL]
  simp only [iteratedTotalDeriv_zero, one_apply_eq_self, iteratedTotalDeriv_single, pow_one,
    Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, mul_sub,
    Finset.mul_sum]
  ring

/-- The canonical stress tensor as a linear map of the density. The `j`-th column has
entries `Tⁱⱼ = ∑ₐ (∂L/∂uᵃᵢ) uᵃⱼ - δⁱⱼ L`. -/
def canonicalStress : PolynomialJet R ι α →ₗ[R] ι → ι →₀ PolynomialJet R ι α :=
  LinearMap.pi fun j ↦
    firstOrderBoundaryTerm.flip (fun a ↦ X (Sum.inr (a, Finsupp.single j 1))) -
      Finsupp.lsingle j

/-- The canonical stress column is the boundary term for the characteristic `uᵃⱼ`
minus the density in direction `j`. -/
theorem canonicalStress_eq_sub (L : PolynomialJet R ι α) (j : ι) :
    canonicalStress L j =
      firstOrderBoundaryTerm L (fun a ↦ X (Sum.inr (a, Finsupp.single j 1))) -
        Finsupp.single j L :=
  (rfl)

theorem canonicalStress_apply [DecidableEq ι] (L : PolynomialJet R ι α) (j i : ι) :
    canonicalStress L j i =
      (∑ᶠ a, X (Sum.inr (a, Finsupp.single j 1)) *
        pderiv (Sum.inr (a, Finsupp.single i 1)) L) - if i = j then L else 0 := by
  rw [canonicalStress_eq_sub, sub_apply, firstOrderBoundaryTerm_apply, Finsupp.single_apply]

/-- **Local energy–momentum balance.** For a first-order density the divergence of
column `j` equals `-∑ₐ uᵃⱼ Eₐ(L) - ∂L/∂xʲ`. The last partial derivative is explicit base
dependence, so it vanishes for translation-invariant densities. -/
theorem totalDivergence_canonicalStress (j : ι) {L : PolynomialJet R ι α}
    (hL : L ∈ stage R ι α 1) :
    totalDivergence R ι α (canonicalStress L j) =
      -(∑ᶠ a, X (Sum.inr (a, Finsupp.single j 1)) * euler a L) - pderiv (Sum.inl j) L := by
  classical
  have h := prolongation_apply (Finsupp.single j 1) (0 : α → PolynomialJet R ι α) L
  have hΘ : firstOrderBoundaryTerm L (characteristic (Finsupp.single j 1) 0) =
      -firstOrderBoundaryTerm L (fun a ↦ X (Sum.inr (a, Finsupp.single j 1))) := by
    rw [← map_neg]
    exact congrArg (firstOrderBoundaryTerm L) (funext (characteristic_single_one_zero j))
  rw [prolongation_single_one_zero, evolutionaryDeriv_of_mem_stage_one _ hL, hΘ] at h
  simp only [characteristic_single_one_zero, neg_mul, finsum_neg_distrib, map_neg,
    Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rw [canonicalStress_eq_sub, map_sub, totalDivergence_single, h]
  abel

/-- The divergence of the canonical stress along a field, in coordinates dual to a
commuting family of derivations. For a solution of the Euler equations, only the explicit
coordinate dependence contributes. -/
theorem sum_apply_fieldEval_canonicalStress [DecidableEq ι] {B : Type*} [CommRing B]
    [Algebra R B]
    (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
    (x : ι → B) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) (f : α → B)
    (j : ι) {L : PolynomialJet R ι α} (hL : L ∈ stage R ι α 1) :
    ∑ i, δ i (fieldEval δ hδ x f (canonicalStress L j i)) =
      -(∑ᶠ a, δ j (f a) * fieldEval δ hδ x f (euler a L)) -
        fieldEval δ hδ x f (pderiv (Sum.inl j) L) := by
  have h (i : ι) := apply_fieldEval δ hδ x f i (fun k ↦ by
    by_cases hik : i = k <;> simp [hx, hik])
  simp only [h]
  rw [← map_sum, ← totalDivergence_eq_sum, totalDivergence_canonicalStress j hL, map_sub,
    map_neg, map_finsum _ (hasFiniteSupport_mul_euler _ _)]
  simp [Finsupp.coe_single]

end

end TauCeti.PolynomialJet
