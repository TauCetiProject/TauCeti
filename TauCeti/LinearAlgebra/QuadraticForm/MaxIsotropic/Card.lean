/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.IsotropicReduction
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.LinearAlgebra.Submodule.Basic
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Counting maximal isotropic subspaces over a finite field, by intersection dimension

Let `(V, Q)` be a weakly metabolic quadratic space of dimension `2n` over a finite field with `q`
elements, and fix a maximal isotropic subspace `W`. This file proves that
`∑_Z z ^ dim (Z ∩ W) = ∏_{j < n} (z + q ^ j)`, the sum running over all maximal isotropic
subspaces `Z`, for `z` in any commutative semiring. At `z = 1` this counts the maximal isotropic
subspaces: there are `∏_{j < n} (q ^ j + 1)` of them. This is the size of the parameter space of
Poonen and Rains' random model for Selmer groups, in which a maximal isotropic subspace is drawn
uniformly at random. Dividing by it, the dimension of `Z ∩ W` for a uniformly random `Z` is
distributed as a sum of independent Bernoulli variables with parameters `1 / (q ^ j + 1)`,
`j < n`.

Comparing coefficients with the reversed form of Cauchy's `q`-binomial theorem
(`TauCeti.prod_add_pow_eq_sum_gaussianBinomial`) counts the maximal isotropic subspaces `Z` with
`dim (Z ∩ W) = d`: there are `q ^ ((n - d)(n - d - 1) / 2) [n d]_q` of them. Dividing by the
total count gives Poonen and Rains' closed form of the law of `dim (Z ∩ W)`:
`a_{d,n} = ∏_{j < n} (1 + q^{-j})⁻¹ · ∏_{j=1}^{d} q / (q ^ j - 1) · ∏_{j < d} (1 - q^{j-n})`. This
is the form in which the law is compared with the Poonen–Rains distribution: the middle factor is
the finite product in the Poonen–Rains weight `TauCeti.Probability.poonenRainsWeight`, the first
is a partial product of its constant, and the last tends to `1` as `n → ∞`.

The proof inducts on `n` through isotropic reduction by an isotropic line `X ≤ W`. Each
fibre of the reduction map `Z ↦ ((Z ∩ Xᗮ) + X) / X` onto the maximal isotropic subspaces of
`Xᗮ / X` has exactly `q ^ (n - 1) + 1` elements. In the fibre over `U`, let `L ⊇ X` be the
canonical lift of `U`. Every other member `Z` of the fibre meets `L` in a complement of `X` in
`L`, and every such complement `H` arises from exactly one `Z`. Indeed `H` has codimension one in
`L`, so `Hᗮ / H` is a weakly metabolic plane, and it has exactly two maximal isotropic lines: the
image of `L` and that of `Z`. There are `q ^ (n - 1)` complements of a line in the
`n`-dimensional space `L` (`Submodule.natCard_isCompl`). The fibre count holds in every
characteristic. Reduction lowers `dim (Z ∩ W)` by `dim (Z ∩ X)`
(`QuadraticMap.finrank_isotropicReduction_inf_add_finrank_inf`), which is `1` for the canonical
lift in each fibre and `0` for the other `q ^ (n - 1)` members.

## Main results

* `QuadraticMap.IsWeaklyMetabolic.natCard_le_maxIsotropic_eq_two`: in a weakly metabolic space,
  a totally isotropic subspace `H` with `2 dim H + 2 = dim V` lies in exactly two maximal isotropic
  subspaces.
* `QuadraticMap.IsWeaklyMetabolic.natCard_isotropicReduction_fiber_of_finrank_eq_one`: over a
  finite field with `q` elements, every fibre of isotropic reduction by an isotropic line in a
  weakly metabolic space of dimension `2n` has `q ^ (n - 1) + 1` elements.
* `QuadraticMap.IsWeaklyMetabolic.finsum_pow_finrank_inf_eq_prod`: the generating function
  `∑_Z z ^ dim (Z ∩ W) = ∏_{j < n} (z + q ^ j)`.
* `QuadraticMap.IsWeaklyMetabolic.ncard_maxIsotropicSubspaces`: a weakly metabolic space of
  dimension `2n` over a finite field with `q` elements has `∏_{j < n} (q ^ j + 1)` maximal
  isotropic subspaces.
* `QuadraticMap.IsWeaklyMetabolic.finsum_pow_finrank_inf_div_ncard_eq_prod`: the normalized
  generating function, the probability generating function `∏_{j < n} (z + q ^ j) / (q ^ j + 1)`
  of `dim (Z ∩ W)` for a uniformly random `Z`.
* `QuadraticMap.IsWeaklyMetabolic.natCard_finrank_inf_eq_pow_mul_gaussianBinomial`: there are
  `q ^ ((n - d)(n - d - 1) / 2) [n d]_q` maximal isotropic subspaces `Z` with `dim (Z ∩ W) = d`.
* `QuadraticMap.IsWeaklyMetabolic.natCard_finrank_inf_div_ncard_eq_prod`: the closed form of the
  probability that `dim (Z ∩ W) = d` for a uniformly random `Z`.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), §2.1, Proposition 2.6(a)–(e) and Remark 2.7.
-/

public section

open Module

namespace QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V}

/-- In a weakly metabolic space, a totally isotropic subspace `H` with `2 dim H + 2 = dim V` lies
in exactly two maximal isotropic subspaces: they correspond to the two maximal isotropic lines of
the weakly metabolic plane `Hᗮ / H`. -/
theorem IsWeaklyMetabolic.natCard_le_maxIsotropic_eq_two (hQ : Q.IsWeaklyMetabolic)
    {H : Submodule K V} (hH : Q.IsTotallyIsotropic H) (hdim : 2 * finrank K H + 2 = finrank K V) :
    Nat.card {Z : Q.maxIsotropicSubspaces // H ≤ (Z : Submodule K V)} = 2 := by
  have h2 : finrank K (Q.polarBilin.SymplecticNormal H) = 2 := by
    have := hQ.finrank_symplecticNormal_add_two_mul_finrank hH
    omega
  rw [Nat.card_congr (Q.isotropicReductionEquiv hH), Nat.card_coe_set_eq,
    (hQ.orthogonalQuotientForm hH).ncard_maxIsotropicSubspaces_of_finrank_eq_two h2]

/-- Through a totally isotropic `H` with `2 dim H + 2 = dim V` lying in a maximal isotropic `W`
passes exactly one other maximal isotropic subspace. -/
private theorem IsWeaklyMetabolic.existsUnique_ne (hQ : Q.IsWeaklyMetabolic) {H : Submodule K V}
    (hH : Q.IsTotallyIsotropic H) (hdim : 2 * finrank K H + 2 = finrank K V)
    (W : Q.maxIsotropicSubspaces) (hHW : H ≤ (W : Submodule K V)) :
    ∃! Z : Q.maxIsotropicSubspaces, H ≤ (Z : Submodule K V) ∧ Z ≠ W := by
  obtain ⟨Z, hZ, hZu⟩ :=
    (Nat.card_eq_two_iff' ⟨W, hHW⟩).mp (hQ.natCard_le_maxIsotropic_eq_two hH hdim)
  refine ⟨Z, ⟨Z.property, fun h ↦ hZ (Subtype.ext h)⟩, fun Y hY ↦ ?_⟩
  exact congrArg Subtype.val (hZu ⟨Y, hY.1⟩ fun h ↦ hY.2 (congrArg Subtype.val h))

section Fiber

variable {X : Submodule K V} (hX : Q.IsTotallyIsotropic X)
  (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces)

omit [FiniteDimensional K V] in
/-- When `X` is a line, so is its preimage in the canonical lift of `U`. -/
private theorem finrank_comap_isotropicReductionLift_subtype (hX1 : finrank K X = 1) :
    finrank K (X.comap (Q.isotropicReductionLift hX U : Submodule K V).subtype) = 1 := by
  rw [(Submodule.comapSubtypeEquivOfLe (le_isotropicReductionLift hX U)).finrank_eq, hX1]

/-- A complement `H` of the line `X` in the canonical lift `W` of `U` is cut out on `W` by a
maximal isotropic `Z ≠ W` in the fibre over `U`. -/
private theorem exists_isotropicReduction_eq_inf_eq (hQ : Q.IsWeaklyMetabolic) {H : Submodule K V}
    (hdim : 2 * finrank K H + 2 = finrank K V) (hX1 : finrank K X = 1)
    (hHW : H ⊔ X = Q.isotropicReductionLift hX U) :
    ∃ Z : Q.maxIsotropicSubspaces, Q.isotropicReduction hX Z = U ∧
      Z ≠ Q.isotropicReductionLift hX U ∧
        (Q.isotropicReductionLift hX U : Submodule K V) ⊓ Z = H := by
  set W₀ := Q.isotropicReductionLift hX U
  have hW : Q.IsMaxIsotropic W₀ := mem_maxIsotropicSubspaces.mp W₀.property
  have hHW' : H ≤ W₀ := hHW ▸ le_sup_left
  obtain ⟨Z, ⟨hHZ, hZW⟩, -⟩ := hQ.existsUnique_ne (hW.isTotallyIsotropic.mono hHW') hdim W₀ hHW'
  have hZ : Q.IsMaxIsotropic Z := mem_maxIsotropicSubspaces.mp Z.property
  have hXZ : Disjoint X Z := (Submodule.isAtom_iff_finrank_eq_one.mpr hX1).not_le_iff_disjoint.mp
    fun hXZ ↦ hZW (Subtype.ext
      (hW.eq_of_le hZ.orthogonal_polarBilin_eq (hHW ▸ sup_le hHZ hXZ)).symm)
  refine ⟨Z, ?_, hZW, ?_⟩
  · -- the lift of the reduction of `Z` is maximal isotropic and contains `W₀ = H ⊔ X`
    set L := Q.isotropicReductionLift hX (Q.isotropicReduction hX Z)
    have hL : (Z : Submodule K V) ⊓ X.orthogonalBilin Q.polarBilin ⊔ X = L :=
      (isotropicReduction_eq_iff hX Z _).mp rfl
    have hle : (W₀ : Submodule K V) ≤ L := hHW ▸ hL ▸
      sup_le_sup_right (le_inf hHZ (hHW'.trans (isotropicReductionLift_le_orthogonalBilin hX U))) X
    rw [isotropicReduction_eq_iff, hL]
    exact (hW.eq_of_le (mem_maxIsotropicSubspaces.mp L.property).orthogonal_polarBilin_eq hle).symm
  · rw [← hHW, sup_inf_assoc_of_le X hHZ, hXZ.eq_bot, sup_bot_eq]

/-- The members of the fibre over `U` other than the canonical lift `W` of `U` correspond to the
complements of the line `X` in `W`, through `Z ↦ Z ∩ W`. -/
private theorem natCard_isotropicReduction_fiber_ne (hQ : Q.IsWeaklyMetabolic) {n : ℕ}
    (hV : finrank K V = 2 * n) (hX1 : finrank K X = 1) :
    Nat.card {Z : {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hX Z = U} //
        Z.val ≠ Q.isotropicReductionLift hX U} =
      Nat.card {H : Submodule K (Q.isotropicReductionLift hX U : Submodule K V) //
        IsCompl (X.comap (Q.isotropicReductionLift hX U : Submodule K V).subtype) H} := by
  set W₀ := Q.isotropicReductionLift hX U
  set W : Submodule K V := (W₀ : Submodule K V)
  have hW : Q.IsMaxIsotropic W := mem_maxIsotropicSubspaces.mp W₀.property
  have hXW : X ≤ W := le_isotropicReductionLift hX U
  have hWn : finrank K W = n := hQ.finrank_eq hV hW
  have hXW' : finrank K (X.comap W.subtype) = 1 :=
    finrank_comap_isotropicReductionLift_subtype hX U hX1
  -- a complement of `X` in `W` has codimension one in a maximal isotropic subspace
  have hdim {H : Submodule K W} (hH : IsCompl (X.comap W.subtype) H) :
      2 * finrank K (H.map W.subtype) + 2 = finrank K V := by
    have := Submodule.finrank_add_eq_of_isCompl hH
    rw [Submodule.finrank_map_subtype_eq]
    omega
  let φ : {Z : {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hX Z = U} // Z.val ≠ W₀} →
      {H : Submodule K W // IsCompl (X.comap W.subtype) H} := fun Z ↦
    ⟨_, isCompl_comap_of_isotropicReduction_eq hX hX1 Z.val.property Z.property⟩
  have hφ (Z) : ((φ Z).val : Submodule K W) = (Z.val.val : Submodule K V).comap W.subtype := rfl
  refine Nat.card_eq_of_bijective φ ⟨fun Z₁ Z₂ h ↦ ?_, fun H ↦ ?_⟩
  · -- `Z₁` and `Z₂` both pass through `W ∩ Z₁ = W ∩ Z₂`, and both differ from `W`
    have h' : W ⊓ Z₁.val.val = W ⊓ Z₂.val.val := by
      rw [← Submodule.map_comap_subtype, ← Submodule.map_comap_subtype, ← hφ, ← hφ, h]
    have hdim₁ := hdim (φ Z₁).property
    rw [hφ, Submodule.map_comap_subtype] at hdim₁
    obtain ⟨Z, -, hZu⟩ := hQ.existsUnique_ne (hW.isTotallyIsotropic.mono inf_le_left) hdim₁ W₀
      inf_le_left
    exact Subtype.ext (Subtype.ext ((hZu _ ⟨inf_le_right, Z₁.property⟩).trans
      (hZu _ ⟨h' ▸ inf_le_right, Z₂.property⟩).symm))
  · have hHW : H.val.map W.subtype ≤ W := Submodule.map_subtype_le _ _
    have hH := H.property
    rw [← Submodule.comap_map_eq_of_injective W.injective_subtype H.val,
      Submodule.isCompl_comap_subtype_iff, inf_eq_right.mpr hXW, inf_eq_right.mpr hHW] at hH
    obtain ⟨Z, hZ, hZW, hWZ⟩ := exists_isotropicReduction_eq_inf_eq hX U hQ (hdim H.property) hX1
      (le_antisymm (sup_le hHW hXW) (sup_comm X _ ▸ hH.2))
    refine ⟨⟨⟨Z, hZ⟩, hZW⟩,
      Subtype.ext (Submodule.map_injective_of_injective W.injective_subtype ?_)⟩
    rw [hφ, ← hWZ, ← Submodule.map_comap_subtype]

/-- **Fibres of isotropic reduction by a line.** In a weakly metabolic space of dimension `2n`
over a finite field with `q` elements, reduction by an isotropic line `X` maps exactly
`q ^ (n - 1) + 1` maximal isotropic subspaces to each maximal isotropic subspace of `Xᗮ / X`. -/
theorem IsWeaklyMetabolic.natCard_isotropicReduction_fiber_of_finrank_eq_one [Finite K]
    (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n) (hX1 : finrank K X = 1) :
    Nat.card {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hX Z = U} =
      Nat.card K ^ (n - 1) + 1 := by
  set W := Q.isotropicReductionLift hX U
  -- the fibre is the canonical lift `W` together with the other members
  have hopt : Nat.card {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hX Z = U} =
      Nat.card {Z : {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hX Z = U} //
        Z.val ≠ W} + 1 := by
    rw [← Nat.card_congr
        (Equiv.optionSubtypeNe ⟨W, isotropicReduction_isotropicReductionLift hX U⟩),
      Finite.card_option,
      Nat.card_congr (Equiv.subtypeEquivRight fun Z ↦ not_congr Subtype.ext_iff)]
  -- the other members correspond to the `q ^ (n - 1)` complements of the line `X` in `W`
  have hXW := finrank_comap_isotropicReductionLift_subtype hX U hX1
  have hWn : finrank K (W : Submodule K V) = n :=
    hQ.finrank_eq hV (mem_maxIsotropicSubspaces.mp W.property)
  have hcompl := natCard_isotropicReduction_fiber_ne hX U hQ hV hX1
  rw [Submodule.natCard_isCompl, hXW, hWn, one_mul] at hcompl
  rw [hopt, hcompl]

end Fiber

/-- In the fibre of reduction by an isotropic line `X` over `U`, only the canonical lift of `U`
contains `X`, so `∑_Z z ^ dim (Z ∩ X) = z + q ^ (n - 1)` over the fibre. -/
private theorem IsWeaklyMetabolic.sum_fiber_pow_finrank_inf [Finite K] {R : Type*}
    [CommSemiring R] [Fintype Q.maxIsotropicSubspaces] (hQ : Q.IsWeaklyMetabolic) {n : ℕ}
    (hV : finrank K V = 2 * n) {X : Submodule K V} (hX : Q.IsTotallyIsotropic X)
    (hX1 : finrank K X = 1) (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces)
    (z : R) :
    ∑ Z with Q.isotropicReduction hX Z = U, z ^ finrank K ↥((Z : Submodule K V) ⊓ X) =
      z + (Nat.card K : R) ^ (n - 1) := by
  classical
  set s := Finset.univ.filter fun Z ↦ Q.isotropicReduction hX Z = U
  set L := Q.isotropicReductionLift hX U
  have hL : L ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isotropicReduction_isotropicReductionLift hX U⟩
  have hcard : s.card = Nat.card K ^ (n - 1) + 1 := by
    rw [← hQ.natCard_isotropicReduction_fiber_of_finrank_eq_one hX U hV hX1,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the lift meets `X` in `X`, every other member of the fibre meets it in `0`
  have hLX : finrank K ↥((L : Submodule K V) ⊓ X) = 1 := by
    rw [inf_eq_right.mpr (le_isotropicReductionLift hX U), hX1]
  have hZX : ∀ Z ∈ s.erase L, finrank K ↥((Z : Submodule K V) ⊓ X) = 0 := by
    intro Z hZ
    obtain ⟨hZL, hZ⟩ := Finset.mem_erase.mp hZ
    have hXZ : ¬ X ≤ Z := fun hXZ ↦ hZL <|
      (isotropicReductionLift_isotropicReduction_of_le hX Z hXZ).symm.trans
        (congrArg (Q.isotropicReductionLift hX) (Finset.mem_filter.mp hZ).2)
    rw [inf_comm, ((Submodule.isAtom_iff_finrank_eq_one.mpr hX1).not_le_iff_disjoint.mp
      hXZ).eq_bot, finrank_bot]
  -- the other `q ^ (n - 1)` members each contribute `1`
  have hrest : ∑ Z ∈ s.erase L, z ^ finrank K ↥((Z : Submodule K V) ⊓ X) =
      (Nat.card K : R) ^ (n - 1) := by
    rw [Finset.sum_congr rfl fun Z hZ ↦ by rw [hZX Z hZ, pow_zero], Finset.sum_const,
      Finset.card_erase_of_mem hL, hcard]
    simp
  rw [← Finset.add_sum_erase s _ hL, hLX, pow_one, hrest]

/-- **The intersection-dimension generating function.** Let `(V, Q)` be weakly metabolic of
dimension `2n` over a finite field with `q` elements and `W` a maximal isotropic subspace. Then
`∑_Z z ^ dim (Z ∩ W) = ∏_{i < n} (z + q ^ i)`, the sum running over all maximal isotropic
subspaces `Z`, for every `z` in a commutative semiring. -/
theorem IsWeaklyMetabolic.finsum_pow_finrank_inf_eq_prod [Finite K] {R : Type*} [CommSemiring R]
    (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n) {W : Submodule K V}
    (hW : Q.IsMaxIsotropic W) (z : R) :
    ∑ᶠ Z : Q.maxIsotropicSubspaces, z ^ finrank K ↥((Z : Submodule K V) ⊓ W) =
      ∏ i ∈ Finset.range n, (z + (Nat.card K : R) ^ i) := by
  classical
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hV
    -- every summand is `1`, and `⊥` is the only maximal isotropic subspace
    have := Fintype.ofFinite Q.maxIsotropicSubspaces
    simp only [Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _), pow_zero,
      finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, maxIsotropicSubspaces_eq_singleton_bot,
      Set.ncard_singleton, Finset.prod_range_zero, Nat.cast_one]
  | succ n ih =>
    -- reduce by an isotropic line `X = K ∙ v` inside `W`
    obtain ⟨v, hvW, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show W ≠ ⊥ by
      rintro rfl
      simpa using hQ.finrank_eq hV hW)
    have hXW : K ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr hvW
    have hX : Q.IsTotallyIsotropic (K ∙ v) := hW.isTotallyIsotropic.mono hXW
    have hX1 : finrank K (K ∙ v) = 1 := finrank_span_singleton hv
    have hdim : finrank K (Q.polarBilin.SymplecticNormal (K ∙ v)) = 2 * n := by
      have := hQ.finrank_symplecticNormal_add_two_mul_finrank hX
      omega
    let W' : Q.maxIsotropicSubspaces := ⟨W, mem_maxIsotropicSubspaces.mpr hW⟩
    have hW' := mem_maxIsotropicSubspaces.mp (Q.isotropicReduction hX W').property
    have := Fintype.ofFinite Q.maxIsotropicSubspaces
    have := Fintype.ofFinite (Q.orthogonalQuotientForm _ hX).maxIsotropicSubspaces
    -- sum over the fibres of the reduction, each contributing the factor `z + q ^ n`
    rw [Finset.prod_range_succ, ← ih (hQ.orthogonalQuotientForm hX) hdim hW',
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Finset.sum_fiberwise Finset.univ (Q.isotropicReduction hX), Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hfib := hQ.sum_fiber_pow_finrank_inf hV hX hX1 U z
    rw [Nat.add_sub_cancel] at hfib
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ ↦ ?_
    rw [← pow_add, ← finrank_isotropicReduction_inf_add_finrank_inf hX (W := W') hXW Z,
      (Finset.mem_filter.mp hZ).2]

/-- **The number of maximal isotropic subspaces.** A weakly metabolic quadratic space of
dimension `2n` over a finite field with `q` elements has exactly `∏_{j < n} (q ^ j + 1)` maximal
isotropic subspaces. This is the generating function
`IsWeaklyMetabolic.finsum_pow_finrank_inf_eq_prod` at `z = 1`. -/
theorem IsWeaklyMetabolic.ncard_maxIsotropicSubspaces [Finite K] (hQ : Q.IsWeaklyMetabolic)
    {n : ℕ} (hV : finrank K V = 2 * n) :
    Q.maxIsotropicSubspaces.ncard = ∏ j ∈ Finset.range n, (Nat.card K ^ j + 1) := by
  obtain ⟨W, hW⟩ := hQ.exists_isMaxIsotropic
  have := Fintype.ofFinite Q.maxIsotropicSubspaces
  have h := hQ.finsum_pow_finrank_inf_eq_prod hV hW (1 : ℕ)
  simp only [one_pow, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Nat.cast_id] at h
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, h]
  exact Finset.prod_congr rfl fun _ _ ↦ add_comm _ _

/-- **The law of the intersection dimension.** Let `(V, Q)` be weakly metabolic of dimension `2n`
over a finite field with `q` elements and `W` a maximal isotropic subspace. For a uniformly random
maximal isotropic subspace `Z`, the probability generating function of `dim (Z ∩ W)` is
`∏_{i < n} (z + q ^ i) / (q ^ i + 1)`: the law of a sum of independent Bernoulli variables with
parameters `1 / (q ^ i + 1)`, `i < n`. -/
theorem IsWeaklyMetabolic.finsum_pow_finrank_inf_div_ncard_eq_prod [Finite K] {R : Type*}
    [Semifield R] (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n)
    {W : Submodule K V} (hW : Q.IsMaxIsotropic W) (z : R) :
    (∑ᶠ Z : Q.maxIsotropicSubspaces, z ^ finrank K ↥((Z : Submodule K V) ⊓ W)) /
        Q.maxIsotropicSubspaces.ncard =
      ∏ i ∈ Finset.range n, (z + (Nat.card K : R) ^ i) / ((Nat.card K : R) ^ i + 1) := by
  rw [hQ.finsum_pow_finrank_inf_eq_prod hV hW, hQ.ncard_maxIsotropicSubspaces hV, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]

/-- **The number of maximal isotropic subspaces with given intersection dimension.** Let `(V, Q)`
be weakly metabolic of dimension `2n` over a finite field with `q` elements and `W` a maximal
isotropic subspace. Then exactly `q ^ ((n - d)(n - d - 1) / 2) [n d]_q` maximal isotropic
subspaces `Z` satisfy `dim (Z ∩ W) = d`, where `[n d]_q` is the Gaussian binomial coefficient. For
`d > n` both sides vanish. -/
theorem IsWeaklyMetabolic.natCard_finrank_inf_eq_pow_mul_gaussianBinomial [Finite K]
    (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n) {W : Submodule K V}
    (hW : Q.IsMaxIsotropic W) (d : ℕ) :
    Nat.card {Z : Q.maxIsotropicSubspaces // finrank K ↥((Z : Submodule K V) ⊓ W) = d} =
      Nat.card K ^ (n - d).choose 2 * TauCeti.gaussianBinomial (Nat.card K) n d := by
  classical
  open Polynomial in
  have := Fintype.ofFinite Q.maxIsotropicSubspaces
  -- compare the coefficients of `X ^ d` in the generating function over `ℕ[X]`
  have h := congrArg (fun p : ℕ[X] ↦ p.coeff d)
    (hQ.finsum_pow_finrank_inf_eq_prod hV hW (X : ℕ[X]))
  -- each summand of the reversed `q`-binomial theorem is a constant times `X ^ k`
  have hC (k : ℕ) : (Nat.card K : ℕ[X]) ^ (n - k).choose 2 *
        TauCeti.gaussianBinomial (Nat.card K : ℕ[X]) n k * X ^ k =
      C (Nat.card K ^ (n - k).choose 2 * TauCeti.gaussianBinomial (Nat.card K) n k) * X ^ k := by
    rw [map_mul, map_pow, TauCeti.map_gaussianBinomial, eq_natCast C]
  rw [TauCeti.prod_add_pow_eq_sum_gaussianBinomial, Finset.sum_congr rfl fun k _ ↦ hC k] at h
  simp only [finsum_eq_sum_of_fintype, finsetSum_coeff, coeff_X_pow, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.sum_boole, Finset.mem_range] at h
  -- orient the counted condition as `finrank K ↥(Z ⊓ W) = d`
  simp only [Nat.cast_id, eq_comm (a := d)] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h]
  split_ifs with hd
  · rfl
  · rw [TauCeti.gaussianBinomial_eq_zero_of_lt _ (by omega), mul_zero]

/-- The exponent identity `(n - e)(n - e - 1) / 2 + ∑_{j < e} (n - j) = n(n - 1) / 2 + e` for
`e ≤ n`. -/
private theorem choose_two_sub_add_sum_range_sub {n e : ℕ} (h : e ≤ n) :
    (n - e).choose 2 + ∑ j ∈ Finset.range e, (n - j) = n.choose 2 + e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : (n - e).choose 2 = (n - (e + 1)).choose 2 + (n - (e + 1)) := by
      rw [show n - e = n - (e + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        add_comm]
    have := ih (by omega)
    rw [Finset.sum_range_succ]
    omega

/-- The algebra behind `IsWeaklyMetabolic.natCard_finrank_inf_div_ncard_eq_prod`: in a field in
which `q` and every `q ^ j - 1` with `j ≠ 0` are nonzero,
`q ^ ((n - d)(n - d - 1) / 2) [n d]_q / ∏_{j < n} (q ^ j + 1)` is the product of
`∏_{j < n} (1 + q^{-j})⁻¹`, `∏_{j < d} q / (q ^ (j + 1) - 1)` and `∏_{j < d} (1 - q^{j-n})`. -/
private theorem pow_mul_gaussianBinomial_div_prod_eq {R : Type*} [Field R] {q : R}
    (hq0 : q ≠ 0) (hsub : ∀ j ≠ 0, q ^ j - 1 ≠ 0) (n d : ℕ) :
    q ^ (n - d).choose 2 * TauCeti.gaussianBinomial q n d / ∏ j ∈ Finset.range n, (q ^ j + 1) =
      (∏ j ∈ Finset.range n, (1 + q⁻¹ ^ j)⁻¹) *
        (∏ j ∈ Finset.range d, q / (q ^ (j + 1) - 1)) *
          ∏ j ∈ Finset.range d, (1 - q⁻¹ ^ (n - j)) := by
  open Finset in
  rcases lt_or_ge n d with hnd | hdn
  · -- both sides vanish: `[n d]_q = 0`, and the factor `1 - q^{n-n}` is `0`
    rw [TauCeti.gaussianBinomial_eq_zero_of_lt _ hnd, mul_zero, zero_div,
      prod_eq_zero (f := fun j ↦ 1 - q⁻¹ ^ (n - j)) (mem_range.mpr hnd) (by simp), mul_zero]
  by_cases h2 : (2 : R) = 0 ∧ n ≠ 0
  · -- in characteristic two both sides vanish: the `j = 0` factors are `1 + 1 = 0`
    have h0 : 0 ∈ range n := mem_range.mpr (Nat.pos_of_ne_zero h2.2)
    rw [prod_eq_zero h0 (by rw [pow_zero, one_add_one_eq_two, h2.1]), div_zero,
      prod_eq_zero (f := fun j ↦ (1 + q⁻¹ ^ j)⁻¹) h0 (by simp [one_add_one_eq_two, h2.1]),
      zero_mul, zero_mul]
  -- otherwise `q ^ j + 1 ≠ 0` for `j < n`: `q ^ j = -1` with `j ≠ 0` would give `q ^ (2 * j) = 1`
  have hadd (j : ℕ) (hj : j ∈ range n) : q ^ j + 1 ≠ 0 := by
    intro h
    rcases eq_or_ne j 0 with rfl | hj0
    · exact h2 ⟨by rwa [pow_zero, one_add_one_eq_two] at h, (mem_range.mp hj).ne_bot⟩
    · exact hsub (2 * j) (by omega) (by rw [pow_mul', eq_neg_of_add_eq_zero_left h]; norm_num)
  -- the three products as quotients by powers of `q` and by `∏_{j < d} (q ^ (j + 1) - 1)`
  have hA : ∏ j ∈ range n, (1 + q⁻¹ ^ j)⁻¹ = q ^ n.choose 2 / ∏ j ∈ range n, (q ^ j + 1) := by
    rw [eq_div_iff (prod_ne_zero_iff.mpr hadd), ← prod_mul_distrib,
      prod_congr rfl fun j hj ↦ ?_, prod_pow_eq_pow_sum, sum_range_id, Nat.choose_two_right]
    rw [inv_pow]
    field_simp [pow_ne_zero j hq0, hadd j hj]
  have hC : ∏ j ∈ range d, q / (q ^ (j + 1) - 1) = q ^ d / ∏ j ∈ range d, (q ^ (j + 1) - 1) := by
    rw [prod_div_distrib, prod_const, card_range]
  have hB : ∏ j ∈ range d, (1 - q⁻¹ ^ (n - j)) =
      (∏ j ∈ range d, (q ^ (n - j) - 1)) / q ^ ∑ j ∈ range d, (n - j) := by
    rw [← prod_pow_eq_pow_sum, ← prod_div_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [inv_pow]
    field_simp [pow_ne_zero (n - j) hq0]
  -- `[n d]_q ∏_{j < d} (q ^ (j + 1) - 1) = ∏_{j < d} (q ^ (n - j) - 1)`
  have hg : TauCeti.gaussianBinomial q n d * ∏ j ∈ range d, (q ^ (j + 1) - 1) =
      ∏ j ∈ range d, (q ^ (n - j) - 1) := by
    have h := TauCeti.gaussianBinomial_mul_qPochhammer q n d
    rw [TauCeti.qPochhammer_self] at h
    simp only [← neg_sub (1 : R), prod_neg, card_range]
    rw [← h]
    ring
  have hD : ∏ j ∈ range d, (q ^ (j + 1) - 1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ hsub (j + 1) j.succ_ne_zero
  have hP : ∏ j ∈ range n, (q ^ j + 1) ≠ 0 := prod_ne_zero_iff.mpr hadd
  rw [hA, hC, hB, ← hg]
  field_simp
  -- the exponents of `q` agree: `(n - d)(n - d - 1) / 2 + ∑_{j < d} (n - j) = n(n - 1) / 2 + d`
  rw [mul_right_comm, ← pow_add, choose_two_sub_add_sum_range_sub hdn, pow_add]
  ring

/-- **The closed form of the intersection-dimension law.** Let `(V, Q)` be weakly metabolic of
dimension `2n` over a finite field with `q` elements and `W` a maximal isotropic subspace. For a
uniformly random maximal isotropic subspace `Z`, the probability that `dim (Z ∩ W) = d` is
`∏_{j < n} (1 + q^{-j})⁻¹ · ∏_{j=1}^{d} q / (q ^ j - 1) · ∏_{j < d} (1 - q^{j-n})`, computed in
any field of characteristic zero. For `d > n` both sides vanish: the last product then contains
the factor `1 - q^{n-n} = 0`. -/
theorem IsWeaklyMetabolic.natCard_finrank_inf_div_ncard_eq_prod [Finite K] {R : Type*}
    [Field R] [CharZero R] (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n)
    {W : Submodule K V} (hW : Q.IsMaxIsotropic W) (d : ℕ) :
    (Nat.card {Z : Q.maxIsotropicSubspaces // finrank K ↥((Z : Submodule K V) ⊓ W) = d} : R) /
        Q.maxIsotropicSubspaces.ncard =
      (∏ j ∈ Finset.range n, (1 + (Nat.card K : R)⁻¹ ^ j)⁻¹) *
        (∏ j ∈ Finset.range d, (Nat.card K : R) / ((Nat.card K : R) ^ (j + 1) - 1)) *
          ∏ j ∈ Finset.range d, (1 - (Nat.card K : R)⁻¹ ^ (n - j)) := by
  have hq1 : 1 < Nat.card K := Finite.one_lt_card
  have hg : ((TauCeti.gaussianBinomial (Nat.card K) n d : ℕ) : R) =
      TauCeti.gaussianBinomial (Nat.card K : R) n d :=
    TauCeti.map_gaussianBinomial (Nat.castRingHom R) (Nat.card K) n d
  rw [hQ.natCard_finrank_inf_eq_pow_mul_gaussianBinomial hV hW,
    hQ.ncard_maxIsotropicSubspaces hV]
  push_cast
  rw [hg]
  refine pow_mul_gaussianBinomial_div_prod_eq (by exact_mod_cast (by omega : Nat.card K ≠ 0))
    (fun j hj ↦ ?_) n d
  rw [sub_ne_zero]
  exact_mod_cast (Nat.one_lt_pow hj hq1).ne'

end QuadraticMap
