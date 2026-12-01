/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Norm.Trace
public import TauCeti.NumberTheory.ModularForms.Norm.Valence
public import TauCeti.NumberTheory.ModularForms.Order.Cusp.TranslationOrbits
import TauCeti.GroupTheory.GroupAction.Period

/-!
# The cusp term of the general-level valence formula

For `𝒢 ≤ GL(2, ℝ)` of finite relative index in `𝒮ℒ`, the norm
`ModularForm.norm 𝒮ℒ f = ∏_{q ∈ 𝒮ℒ ⧸ 𝒢 ⊓ 𝒮ℒ} f ∣[k] q⁻¹` of a weight-`k` form on `𝒢` is a
level-one form, whose order at `∞` forms the cusp term of the norm-intermediate general-level
valence formula (`TauCeti/NumberTheory/ModularForms/Norm/Valence.lean`). This file distributes
that cusp term over the cusp translation orbits of `𝒢`, each read in its own width parameter,
and closes the general-level valence formula (`valence_formula_finiteIndex`).

## Indexing the cusp translation orbits

The coset of `x` contributes the factor `f ∣[k] x⁻¹`, which is `f` read at the cusp `x⁻¹ ∞`, and
two cosets contribute at the same cusp orbit of `𝒢 ⊓ 𝒮ℒ` when they differ by left multiplication
by an element of the stabiliser `⟨T, -I⟩` of `∞` in `SL(2, ℤ)`. Here the cusp term is indexed by
the orbits of `⟨T⟩` alone (`CuspTranslationOrbit`), so a projective cusp orbit of `𝒢 ⊓ 𝒮ℒ`
corresponds to one cusp translation orbit or two, according as its `⟨T⟩`-orbit is stable under
`-I` or not. That is the **full**-coset convention that `Norm/Valence.lean` already makes on the
interior term — the weight there is read on the matrix stabiliser, and the norm's weight is
`k · [𝒮ℒ : 𝒢 ⊓ 𝒮ℒ]` for the full relative index
(equal to `k · [SL(2, ℤ) : Γ]` when `𝒢` is the image of `Γ ≤ SL(2, ℤ)`) — so both halves of the
identity are read for the full coset space, which is what makes them match.

The **width** of an orbit (`cuspTranslationOrbitWidth`) and its finiteness and index-sum
properties live in `TauCeti/NumberTheory/ModularForms/Cusps/TranslationOrbit/Basic.lean`; the
cusp translation-orbit order `orderAtCuspTranslationOrbit` and its representative lemmas live in
`TauCeti/NumberTheory/ModularForms/Order/Cusp/TranslationOrbits.lean`.

## The mechanism

Over one orbit the coset factors are the integer translates of a single factor, so they multiply
to the Galois product `galoisProd` of it; and the width-`1` expansion of a Galois product has the
same order as the width-`m` expansion of the function it is built from
(`qExpansion_one_galoisProd_order_eq`). The norm is the product of these Galois products over the
orbits, so its order at `∞` is the sum of the orders of `f` at the cusp translation orbits.
Nothing here divides by an order that could be `⊤`: each factor of a nonzero form is nonzero
(`SlashInvariantForm.quotientFunc_eq_zero_iff`), which is what the additivity of
`qExpansionOrderAtCusp` over products asks for.

## Main results

* `TauCeti.ModularForm.prod_cuspTranslationOrbit_quotientFunc`: product of norm factors over one
  orbit equals the Galois product.
* `TauCeti.ModularForm.slashInvariantForm_norm_apply_eq_prod_galoisProd`: decomposition of the norm
  over cusp translation orbits.
* `TauCeti.ModularForm.qExpansionOrderAtCusp_one_norm_eq_sum_orderAtCuspTranslationOrbit`: the cusp
  distribution — `ord_∞(Nm f) = Σ_c ord_c f`.
* `TauCeti.ModularForm.sum_div_cuspTranslationOrbitWidth`: reindexing sums over
  `CuspTranslationOrbit` to sums over cosets weighted by reciprocal widths.
* `TauCeti.ModularForm.valence_formula_finiteIndex`: **the valence formula at general level**,
  closing the full general-level identity.
* `TauCeti.ModularForm.twelve_mul_orderAtCuspTranslationOrbit_le_weight_mul_index`: single-cusp
  vanishing bound.

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §3.
-/

public section

open UpperHalfPlane Complex Function SlashInvariantForm MulAction Filter

open scoped ModularForm Topology Filter Manifold MatrixGroups Pointwise

namespace TauCeti

namespace ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

section Product

variable [SlashInvariantFormClass F 𝒢 k]

/-- The product of the norm factors over one cusp translation orbit is the Galois product of that
orbit's factor at its own width. -/
lemma prod_cuspTranslationOrbit_quotientFunc [𝒢.IsFiniteRelIndex 𝒮ℒ] (f : F)
    (c : CuspTranslationOrbit 𝒢) (τ : ℍ) :
    ∏ x : ZMod (cuspTranslationOrbitWidth c),
        quotientFunc f (TSL ^ (ZMod.cast x : ℤ) • c.out) τ =
      galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out) τ := by
  rw [galoisProd_apply]
  refine Finset.prod_nbij' ZMod.val (fun j ↦ (j : ZMod (cuspTranslationOrbitWidth c)))
    (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x)) (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ (ZMod.natCast_zmod_val x)) (fun j hj ↦ ZMod.val_cast_of_lt (Finset.mem_range.mp hj))
    fun x _ ↦ ?_
  rw [quotientFunc_TSL_zpow_smul]
  congr 1
  have him : 0 < ((τ : ℂ) - ((x.val : ℕ) : ℂ)).im := by
    rw [Complex.sub_im, Complex.natCast_im, sub_zero]; exact τ.im_pos
  refine UpperHalfPlane.ext ?_
  rw [coe_vadd, ofComplex_apply_of_im_pos him, ← ZMod.natCast_val (R := ℤ)]
  push_cast
  ring

end Product

section Decomposition

variable [𝒢.IsFiniteRelIndex 𝒮ℒ]

variable [SlashInvariantFormClass F 𝒢 k]

-- Distinct `NeZero` proofs on equal periods give non-defeq `Fintype (ZMod _)` instances;
-- `subst` turns the equality of periods into definitional equality so `Fintype.prod_equiv`
-- closes it.
private lemma prod_zmod_cast_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m)
    {α : Type*} [CommMonoid α] (f : ℤ → α) :
    (∏ x : ZMod n, f (ZMod.cast x)) = ∏ x : ZMod m, f (ZMod.cast x) := by
  subst h
  exact Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl

/-- **The norm, decomposed over the cusp translation orbits**: the coset factors of one orbit
multiply to the Galois product of that orbit's factor, taken over a full period. -/
lemma slashInvariantForm_norm_apply_eq_prod_galoisProd (f : F) (τ : ℍ) :
    _root_.SlashInvariantForm.norm 𝒮ℒ f τ =
      ∏ c : CuspTranslationOrbit 𝒢,
        galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out) τ := by
  classical
  let _ : Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
  rw [_root_.SlashInvariantForm.coe_norm, Finset.prod_apply,
    ← Equiv.prod_comp (Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm
      (fun q ↦ quotientFunc f q τ), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← prod_cuspTranslationOrbit_quotientFunc f c τ]
  simp_rw [Subgroup.quotientEquivSigmaZMod_symm_apply]
  exact prod_zmod_cast_congr (cuspTranslationOrbitWidth_def c).symm
    fun j ↦ quotientFunc f (TSL ^ j • c.out) τ

end Decomposition

section Order

variable [𝒢.IsFiniteRelIndex 𝒮ℒ] [ModularFormClass F 𝒢 k]

private lemma analyticAt_cuspFunction_one_galoisProd (f : F) (c : CuspTranslationOrbit 𝒢) :
    AnalyticAt ℂ
      (cuspFunction 1 (galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out))) 0 :=
  analyticAt_cuspFunction_zero one_pos (galoisProd_periodic_one (periodic_quotientFunc_out f c))
    (mdifferentiable_galoisProd (SlashInvariantForm.mdifferentiable_quotientFunc f _))
    (isBoundedAtImInfty_galoisProd (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _))

/-- The width-`1` order of the Galois product over a cusp translation orbit is the order of that
orbit's factor at its own width. -/
private lemma qExpansion_one_galoisProd_cuspTranslationOrbit_order_eq (f : F)
    (c : CuspTranslationOrbit 𝒢) :
    (qExpansion 1 (galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out))).order =
      (qExpansion (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out)).order :=
  qExpansion_one_galoisProd_order_eq (cuspTranslationOrbitWidth_pos c)
    (periodic_quotientFunc_out f c)
    (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)
    (SlashInvariantForm.mdifferentiable_quotientFunc f _)

private lemma qExpansion_cuspTranslationOrbit_ne_zero {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (c : CuspTranslationOrbit 𝒢) :
    qExpansion (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out) ≠ 0 :=
  mt (qExpansion_eq_zero_iff (mod_cast cuspTranslationOrbitWidth_pos c)
    (periodic_quotientFunc_out f c)
    (SlashInvariantForm.mdifferentiable_quotientFunc f _)
    (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)).mp
    ((SlashInvariantForm.quotientFunc_eq_zero_iff _).not.2 hf)

/-- **The order of the norm at `∞` is the sum of the orders of `f` at the cusp translation
orbits.** -/
theorem qExpansionOrderAtCusp_one_norm_eq_sum_orderAtCuspTranslationOrbit (f : F) :
    qExpansionOrderAtCusp 1 ⇑(_root_.ModularForm.norm 𝒮ℒ f) =
      ∑ c : CuspTranslationOrbit 𝒢, orderAtCuspTranslationOrbit f c := by
  rcases eq_or_ne (⇑f : ℍ → ℂ) 0 with hf | hf
  · -- the zero form: its norm and every coset factor are zero, with junk order `0`
    have hq (c : CuspTranslationOrbit 𝒢) : quotientFunc f c.out = 0 :=
      (SlashInvariantForm.quotientFunc_eq_zero_iff _).2 hf
    simp [orderAtCuspTranslationOrbit_def, hq, (_root_.ModularForm.norm_eq_zero_iff 𝒮ℒ f).mpr hf]
  have hne : ∀ c : CuspTranslationOrbit 𝒢,
      analyticOrderAt (cuspFunction 1
        (galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out))) 0 ≠ ⊤ := fun c ↦ by
    rw [← qExpansion_order_eq_analyticOrderAt_cuspFunction
      (analyticAt_cuspFunction_one_galoisProd f c),
      qExpansion_one_galoisProd_cuspTranslationOrbit_order_eq, Ne, PowerSeries.order_eq_top]
    exact qExpansion_cuspTranslationOrbit_ne_zero hf c
  have hfun : (⇑(_root_.ModularForm.norm 𝒮ℒ f) : ℍ → ℂ) =
      ∏ c : CuspTranslationOrbit 𝒢,
        galoisProd (cuspTranslationOrbitWidth c) (quotientFunc f c.out) := by
    ext τ
    rw [_root_.ModularForm.coe_norm, ← _root_.SlashInvariantForm.coe_norm, Finset.prod_apply]
    exact slashInvariantForm_norm_apply_eq_prod_galoisProd f τ
  rw [hfun, qExpansionOrderAtCusp_prod _ (fun c _ ↦ analyticAt_cuspFunction_one_galoisProd f c)
    fun c _ ↦ hne c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [orderAtCuspTranslationOrbit_def, qExpansionOrderAtCusp_def, qExpansionOrderAtCusp_def,
    qExpansion_one_galoisProd_cuspTranslationOrbit_order_eq]

end Order

section Valence

/-- **A cusp translation orbit of width `m` contains `m` cosets**, in the form of a sum: weighting
each coset by the reciprocal width of its orbit, a sum over the cosets is the sum over the
orbits. -/
lemma sum_div_cuspTranslationOrbitWidth [𝒢.IsFiniteRelIndex 𝒮ℒ]
    [Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)] (G : CuspTranslationOrbit 𝒢 → ℚ) :
    ∑ q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ,
        G ⟦q⟧ / cuspTranslationOrbitWidth (⟦q⟧ : CuspTranslationOrbit 𝒢) =
      ∑ c, G c := by
  rw [← (Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm.sum_comp,
    Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun c ↦ ?_
  have hc (x : ZMod (minimalPeriod (TSL • ·) c.out)) :
      (⟦(Subgroup.quotientEquivSigmaZMod (𝒢.subgroupOf 𝒮ℒ) TSL).symm ⟨c, x⟩⟧ :
        CuspTranslationOrbit 𝒢) = c := by
    rw [Subgroup.quotientEquivSigmaZMod_symm_apply]
    exact (Quotient.sound (orbitRel_apply.mpr (mem_orbit _
      (⟨TSL ^ (ZMod.cast x : ℤ), Subgroup.zpow_mem_zpowers _ _⟩ : Subgroup.zpowers TSL)))).trans
      (Quotient.out_eq c)
  have hw : (cuspTranslationOrbitWidth c : ℚ) ≠ 0 := by
    exact_mod_cast (cuspTranslationOrbitWidth_pos c).ne'
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← cuspTranslationOrbitWidth_def, mul_div_cancel₀ _ hw]

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
  [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- **The valence formula at general level**: for a nonzero weight-`k` form on a finite-index
`Γ ≤ SL(2, ℤ)`, the interior orders — weighted by `2 / |Stab_Γ P|` — together with the orders
indexed by the cusp translation orbits add up to `k · [SL(2, ℤ) : Γ] / 12`.

This is `valence_formula_finiteIndex_norm` with its cusp term, an order at `∞` on the norm,
distributed over the cusps of `Γ`. -/
theorem valence_formula_finiteIndex (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
          weightedOrderOfVanishingOnSubgroupOrbit f o) +
        ∑ c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
          (orderAtCuspTranslationOrbit f c : ℚ) =
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) / 12 := by
  rw [← valence_formula_finiteIndex_norm f hf,
    qExpansionOrderAtCusp_one_norm_eq_sum_orderAtCuspTranslationOrbit f]
  push_cast
  ring

/-- **The mass at one cusp is bounded by the total mass.** Every other term of the general-level
valence formula is nonnegative, so `12 · ord_c f ≤ k · [SL(2, ℤ) : Γ]` for a nonzero form — the
cusp counterpart of the interior bound
`twentyFour_mul_orderOfVanishingOnSubgroupOrbit_le_weight_mul_index_mul_cardStabilizer`,
with `12` in place of `24` because a cusp carries no stabiliser weight. -/
theorem twelve_mul_orderAtCuspTranslationOrbit_le_weight_mul_index (f : F)
    (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) :
    12 * orderAtCuspTranslationOrbit f c ≤
      k * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
  have hinterior : (0 : ℚ) ≤ ∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
      weightedOrderOfVanishingOnSubgroupOrbit f o :=
    finsum_nonneg (weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  have hsingle : (orderAtCuspTranslationOrbit f c : ℚ) ≤
      ∑ c' : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
        (orderAtCuspTranslationOrbit f c' : ℚ) :=
    Finset.single_le_sum (f := fun c' ↦ (orderAtCuspTranslationOrbit f c' : ℚ))
      (fun c' _ ↦ by exact_mod_cast orderAtCuspTranslationOrbit_nonneg f c')
      (Finset.mem_univ c)
  have htotal := valence_formula_finiteIndex f hf
  have hq : (12 : ℚ) * (orderAtCuspTranslationOrbit f c : ℚ) ≤
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by linarith
  exact_mod_cast hq

end Valence

end ModularForm

end TauCeti

end
