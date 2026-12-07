/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.IsotropicReduction
import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Counting maximal isotropic subspaces over a finite field

Let `(V, Q)` be a weakly metabolic quadratic space of dimension `2n` over a finite field with `q`
elements. This file counts its maximal isotropic subspaces: there are `∏_{j < n} (q ^ j + 1)` of
them. This is the size of the parameter space of Poonen and Rains' random model for Selmer
groups, in which a maximal isotropic subspace is drawn uniformly at random.

The count runs by induction on `n` through isotropic reduction by an isotropic line `X`. Each
fibre of the reduction map `Z ↦ ((Z ∩ Xᗮ) + X) / X` onto the maximal isotropic subspaces of
`Xᗮ / X` has exactly `q ^ (n - 1) + 1` elements. In the fibre over `U`, let `W ⊇ X` be the
canonical lift of `U`. Every other member `Z` of the fibre meets `W` in a complement of `X` in
`W`, and every such complement `H` arises from exactly one `Z`. Indeed `H` has codimension one in
`W`, so `Hᗮ / H` is a weakly metabolic plane, and it has exactly two maximal isotropic lines: the
image of `W` and that of `Z`. There are `q ^ (n - 1)` complements of a line in the
`n`-dimensional space `W` (`Submodule.natCard_isCompl`). The fibre count holds in every
characteristic.

## Main results

* `QuadraticMap.IsWeaklyMetabolic.natCard_le_maxIsotropic_eq_two`: in a weakly metabolic space,
  a totally isotropic subspace `H` with `2 dim H + 2 = dim V` lies in exactly two maximal isotropic
  subspaces.
* `QuadraticMap.IsWeaklyMetabolic.natCard_isotropicReduction_fiber_of_finrank_eq_one`: over a
  finite field with `q` elements, every fibre of isotropic reduction by an isotropic line in a
  weakly metabolic space of dimension `2n` has `q ^ (n - 1) + 1` elements.
* `QuadraticMap.IsWeaklyMetabolic.ncard_maxIsotropicSubspaces`: a weakly metabolic space of
  dimension `2n` over a finite field with `q` elements has `∏_{j < n} (q ^ j + 1)` maximal
  isotropic subspaces.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), §2.1, Proposition 2.6(a),(b) and Remark 2.7.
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
  have hker : Q.polarBilin.ker = ⊥ :=
    LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.nondegenerate_polarBilin.1
  have h2 : finrank K (Q.polarBilin.SymplecticNormal H) = 2 := by
    rw [LinearMap.finrank_symplecticNormal (by rw [hker, inf_bot_eq]) hH.le_orthogonal_polarBilin]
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
/-- The canonical lift of a quotient maximal isotropic `U` lies in `Xᗮ`. -/
private theorem isotropicReductionLift_le_orthogonalBilin :
    (Q.isotropicReductionLift hX U : Submodule K V) ≤ X.orthogonalBilin Q.polarBilin :=
  (mem_maxIsotropicSubspaces.mp (Q.isotropicReductionLift hX U).property).isTotallyIsotropic
    |>.le_orthogonal_polarBilin.trans
      (Submodule.orthogonalBilin_le (le_isotropicReductionLift hX U))

/-- A maximal isotropic `Z` in the fibre over `U` meets the canonical lift of `U` in
`Z ∩ Xᗮ`. -/
private theorem inf_eq_of_isotropicReduction_eq {Z : Q.maxIsotropicSubspaces}
    (hZ : Q.isotropicReduction hX Z = U) :
    (Q.isotropicReductionLift hX U : Submodule K V) ⊓ Z =
      (Z : Submodule K V) ⊓ X.orthogonalBilin Q.polarBilin := by
  have h := (isotropicReduction_eq_iff hX Z U).mp hZ
  exact le_antisymm
    (le_inf inf_le_right (inf_le_left.trans (isotropicReductionLift_le_orthogonalBilin hX U)))
    (le_inf (le_sup_left.trans h.le) inf_le_left)

/-- A member `Z` of the fibre over `U` other than the canonical lift `W` of `U` meets `W` in a
complement of the line `X` in `W`. -/
private theorem isCompl_comap_of_isotropicReduction_eq (hX1 : finrank K X = 1)
    {Z : Q.maxIsotropicSubspaces} (hZ : Q.isotropicReduction hX Z = U)
    (hZW : Z ≠ Q.isotropicReductionLift hX U) :
    IsCompl (X.comap (Q.isotropicReductionLift hX U : Submodule K V).subtype)
      ((Z : Submodule K V).comap (Q.isotropicReductionLift hX U : Submodule K V).subtype) := by
  have hXZ : ¬ X ≤ Z := fun hXZ ↦ hZW <|
    (isotropicReductionLift_isotropicReduction_of_le hX Z hXZ).symm.trans
      (congrArg (Q.isotropicReductionLift hX) hZ)
  rw [Submodule.isCompl_comap_subtype_iff, inf_eq_right.mpr (le_isotropicReductionLift hX U),
    inf_eq_of_isotropicReduction_eq hX U hZ]
  refine ⟨((Submodule.isAtom_iff_finrank_eq_one.mpr hX1).not_le_iff_disjoint.mp hXZ).mono_right
    inf_le_left, ?_⟩
  rw [sup_comm, (isotropicReduction_eq_iff hX Z U).mp hZ]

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
  have hXZ : ¬ X ≤ Z := fun hXZ ↦ hZW (Subtype.ext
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
  · rw [← hHW, sup_inf_assoc_of_le X hHZ,
      ((Submodule.isAtom_iff_finrank_eq_one.mpr hX1).not_le_iff_disjoint.mp hXZ).eq_bot, sup_bot_eq]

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
  have hXW' : finrank K (X.comap W.subtype) = 1 := by
    rw [(Submodule.comapSubtypeEquivOfLe hXW).finrank_eq, hX1]
  -- a complement of `X` in `W` has codimension one in a maximal isotropic subspace
  have hdim {H : Submodule K W} (hH : IsCompl (X.comap W.subtype) H) :
      2 * finrank K (H.map W.subtype) + 2 = finrank K V := by
    have := Submodule.finrank_add_eq_of_isCompl hH
    rw [Submodule.finrank_map_subtype_eq]
    omega
  let φ : {Z : {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hX Z = U} // Z.val ≠ W₀} →
      {H : Submodule K W // IsCompl (X.comap W.subtype) H} := fun Z ↦
    ⟨_, isCompl_comap_of_isotropicReduction_eq hX U hX1 Z.val.property Z.property⟩
  refine Nat.card_eq_of_bijective φ ⟨fun Z₁ Z₂ h ↦ ?_, fun H ↦ ?_⟩
  · -- `Z₁` and `Z₂` both pass through `W ∩ Z₁ = W ∩ Z₂`, and both differ from `W`
    have h' : W ⊓ Z₁.val.val = W ⊓ Z₂.val.val := by
      rw [← Submodule.map_comap_subtype, ← Submodule.map_comap_subtype]
      exact congrArg (Submodule.map W.subtype) (congrArg Subtype.val h)
    have hdim₁ := hdim (φ Z₁).property
    rw [Submodule.map_comap_subtype] at hdim₁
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
    rw [← hWZ, ← Submodule.map_comap_subtype]

/-- **Fibres of isotropic reduction by a line.** In a weakly metabolic space of dimension `2n`
over a finite field with `q` elements, reduction by an isotropic line `X` maps exactly
`q ^ (n - 1) + 1` maximal isotropic subspaces to each maximal isotropic subspace of `Xᗮ / X`. -/
theorem IsWeaklyMetabolic.natCard_isotropicReduction_fiber_of_finrank_eq_one [Finite K]
    (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n) (hX1 : finrank K X = 1) :
    Nat.card {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hX Z = U} =
      Nat.card K ^ (n - 1) + 1 := by
  have : Finite (Submodule K V) :=
    have : Finite V := Module.finite_of_finite K
    Finite.of_injective _ SetLike.coe_injective
  set W := Q.isotropicReductionLift hX U
  have hXW : X ≤ (W : Submodule K V) := le_isotropicReductionLift hX U
  -- the fibre is the canonical lift `W` together with the other members
  rw [← Nat.card_congr (Equiv.optionSubtypeNe ⟨W, isotropicReduction_isotropicReductionLift hX U⟩),
    Finite.card_option, Nat.card_congr (Equiv.subtypeEquivRight fun Z ↦ not_congr Subtype.ext_iff),
    natCard_isotropicReduction_fiber_ne hX U hQ hV hX1, Submodule.natCard_isCompl,
    (Submodule.comapSubtypeEquivOfLe hXW).finrank_eq, hX1, one_mul,
    hQ.finrank_eq hV (mem_maxIsotropicSubspaces.mp W.property)]

end Fiber

/-- **The number of maximal isotropic subspaces.** A weakly metabolic quadratic space of
dimension `2n` over a finite field with `q` elements has exactly `∏_{j < n} (q ^ j + 1)` maximal
isotropic subspaces. -/
theorem IsWeaklyMetabolic.ncard_maxIsotropicSubspaces [Finite K] (hQ : Q.IsWeaklyMetabolic)
    {n : ℕ} (hV : finrank K V = 2 * n) :
    Q.maxIsotropicSubspaces.ncard = ∏ j ∈ Finset.range n, (Nat.card K ^ j + 1) := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hV
    rw [maxIsotropicSubspaces_eq_singleton_bot, Set.ncard_singleton, Finset.prod_range_zero]
  | succ n ih =>
    -- reduce by an isotropic line `X = K ∙ v` inside a maximal isotropic subspace `W`
    obtain ⟨W, hW⟩ := hQ.exists_isMaxIsotropic
    obtain ⟨v, hvW, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show W ≠ ⊥ by
      rintro rfl
      simpa using hQ.finrank_eq hV hW)
    have hX : Q.IsTotallyIsotropic (K ∙ v) :=
      hW.isTotallyIsotropic.mono ((Submodule.span_singleton_le_iff_mem v W).mpr hvW)
    have hker : Q.polarBilin.ker = ⊥ :=
      LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.nondegenerate_polarBilin.1
    have hdim : finrank K (Q.polarBilin.SymplecticNormal (K ∙ v)) = 2 * n := by
      rw [LinearMap.finrank_symplecticNormal (by rw [hker, inf_bot_eq])
        hX.le_orthogonal_polarBilin, finrank_span_singleton hv]
      omega
    have : Finite (Submodule K V) :=
      have : Finite V := Module.finite_of_finite K
      Finite.of_injective _ SetLike.coe_injective
    have : Finite (Submodule K (Q.polarBilin.SymplecticNormal (K ∙ v))) :=
      have : Finite (Q.polarBilin.SymplecticNormal (K ∙ v)) := Module.finite_of_finite K
      Finite.of_injective _ SetLike.coe_injective
    have := Fintype.ofFinite (Q.orthogonalQuotientForm _ hX).maxIsotropicSubspaces
    -- sum the fibre sizes of the reduction map over the maximal isotropics of `Xᗮ / X`
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv (Q.isotropicReduction hX)),
      Nat.card_sigma]
    simp_rw [hQ.natCard_isotropicReduction_fiber_of_finrank_eq_one hX _ hV
      (finrank_span_singleton hv)]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ih (hQ.orthogonalQuotientForm hX) hdim, smul_eq_mul, Finset.prod_range_succ,
      Nat.add_sub_cancel]

end QuadraticMap
