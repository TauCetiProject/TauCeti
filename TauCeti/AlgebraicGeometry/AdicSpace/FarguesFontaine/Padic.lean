/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Padic
public import TauCeti.RingTheory.WittVector.IntervalRing.Padic

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
import TauCeti.RingTheory.WittVector.IntervalRing.StronglyNoetherian

/-!
# `𝒴` and `𝒳` lie over `Spa(ℚ_p, ℤ_p)`

Let `O` be the ring of integers of a valuation `v : Valuation K ℝ≥0` on a field `K`, perfect of
characteristic `p`, let `ϖ ∈ O` be a pseudouniformiser, `0 < v(ϖ) < 1`, and give `𝕎 O` the
`(p, [ϖ])`-adic topology; for `O = 𝒪_F` this is `A_inf`. This file constructs the structure
morphisms of the period domain `𝒴 = D(p) ∩ D([ϖ]) ⊆ Spa(𝕎 O, 𝕎 O)` and of the Fargues–Fontaine
curve `𝒳 = 𝒴 / φ^ℤ` to `Spa(ℚ_p, ℤ_p)`, and shows that they are unique and compatible with
Frobenius and with the projection `q : 𝒴 → 𝒳`.

* On a window `W = {q ≤ κ ≤ q'}` of `𝒴` the chart `W ≅ Spa(B^I, B^{I,+})` of
  `TauCeti.FarguesFontaine.windowPreAdicSpaceIso` is followed by the morphism
  `Spa(B^I, B^{I,+}) → Spa(ℚ_p, ℤ_p)` induced by the structure map `ℚ_p → B^I`, which is continuous
  and carries `ℤ_p` into `B^{I,+}` (`TauCeti.WittVector.continuous_algebraMap_padic_intervalRing`,
  `TauCeti.WittVector.algebraMap_padic_coe_mem_powerBoundedSubring_intervalRing`). So every open
  of `𝒴` inside a window lies over `Spa(ℚ_p, ℤ_p)`.
* The windows `W_n = {p ^ (-n) ≤ κ ≤ p ^ n}` cover `𝒴`, and a sheafy pre-adic space has at most one
  morphism to `Spa(ℚ_p, ℤ_p)` (`TauCeti.PreAdicSpace.subsingleton_hom_spaPadic`), so the morphisms
  on the windows agree on the overlaps and glue (`TauCeti.PreAdicSpace.nonempty_hom_of_iSup_eq_top`)
  to the structure morphism `𝒴 → Spa(ℚ_p, ℤ_p)`.
* By uniqueness, Frobenius on `𝒴` is a morphism over `Spa(ℚ_p, ℤ_p)`, so the structure morphism
  descends along `q` to `𝒳 → Spa(ℚ_p, ℤ_p)`.

Consequently every morphism from `𝒴` or `𝒳` to `Spa(ℤ_p, ℤ_p)` factors uniquely through
`Spa(ℚ_p, ℤ_p)`, and `p` is a unit in the rings of global sections of `𝒴` and of `𝒳`.

## Main definitions

* `TauCeti.FarguesFontaine.intervalRingToSpaPadic`: the morphism
  `Spa(B^I, B^{I,+}) → Spa(ℚ_p, ℤ_p)` of an interval chart.
* `TauCeti.FarguesFontaine.spaYToSpaPadic`: the structure morphism `𝒴 → Spa(ℚ_p, ℤ_p)`.
* `TauCeti.FarguesFontaine.spaXToSpaPadic`: the structure morphism `𝒳 → Spa(ℚ_p, ℤ_p)`.

## Main results

* `TauCeti.FarguesFontaine.nonempty_hom_spaYPreAdicSpace_restrict_spaPadic`: an open of `𝒴` inside
  a window lies over `Spa(ℚ_p, ℤ_p)`.
* `TauCeti.FarguesFontaine.eq_spaYToSpaPadic`, `TauCeti.FarguesFontaine.eq_spaXToSpaPadic`: the
  structure morphisms are the only morphisms to `Spa(ℚ_p, ℤ_p)`.
* `TauCeti.FarguesFontaine.spaYFrobenius_comp_spaYToSpaPadic`: Frobenius is a morphism over
  `Spa(ℚ_p, ℤ_p)`.
* `TauCeti.FarguesFontaine.quotientPreAdicHom_comp_spaXToSpaPadic`: the projection `q : 𝒴 → 𝒳` is a
  morphism over `Spa(ℚ_p, ℤ_p)`.
* `TauCeti.FarguesFontaine.existsUnique_spaY_comp_spaPadicToSpaPadicInt_eq` and its `𝒳` analogue:
  every morphism to `Spa(ℤ_p, ℤ_p)` factors uniquely through `Spa(ℚ_p, ℤ_p)`.
* `TauCeti.FarguesFontaine.isUnit_natCast_spaY` and its `𝒳` analogue: `p` is a unit in the ring of
  global sections.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  §§II.1.1, II.1.15–II.1.16.
* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes, §3.1.
-/

public section

open scoped NNReal

namespace TauCeti.FarguesFontaine

open _root_.WittVector TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.WittVector
open _root_.CategoryTheory _root_.TopologicalSpace Topology

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {ϖ : O} {K : Type*} [Field K]
  [Algebra O K] {v : Valuation K ℝ≥0} [CharP O p] [PerfectRing O p]
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1)
  [TopologicalSpace (WittVector p O)] [IsTopologicalRing (WittVector p O)]
  {P : PairOfDefinition (WittVector p O)}
  {hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})}

/-! ### The interval charts over `Spa(ℚ_p, ℤ_p)` -/

section IntervalRing

variable {ρ₁ ρ₂ : ℝ≥0} (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1)

/-- **The interval chart `Spa(B^I, B^{I,+})` lies over `Spa(ℚ_p, ℤ_p)`**: the morphism induced by
the structure map `ℚ_p → B^I`, which is continuous and carries `ℤ_p` into `B^{I,+}`, for
`I = [ρ₁, ρ₂]` with `ρ₁ ≤ ρ₂` and any pair of definition `P'` of `B^I`. The structure presheaf of
`Spa(B^I, B^{I,+})` is a sheaf because `B^I` is a strongly noetherian Tate ring. -/
noncomputable def intervalRingToSpaPadic (hρ : ρ₁ ≤ ρ₂)
    (P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) :
    presentationLimitPreAdicSpace P' (powerBoundedSubring (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂))
        (fun _ ha ↦ mem_powerBoundedSubring.mp ha) P'.le_powerBoundedSubring ⟶
      PreAdicSpace.spaPadic p :=
  have := isStronglyNoetherian_intervalRing p hv hϖ hϖ' hρ₁ hρ₂ hρ
  presentationLimitPreAdicSpaceComap (P := Padic.pairOfDefinition)
    (Aplus := powerBoundedSubring ℚ_[p]) (P' := P')
    (Bplus := powerBoundedSubring (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂))
    (algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) continuous_algebraMap_padic_intervalRing
    (fun a ha ↦ algebraMap_padic_coe_mem_powerBoundedSubring_intervalRing
      ⟨a, isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp ha)⟩)
    (fun _ ha ↦ mem_powerBoundedSubring.mp ha) (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
    Padic.pairOfDefinition.le_powerBoundedSubring P'.le_powerBoundedSubring
    (isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian P' P'.le_powerBoundedSubring
      fun _ ha ↦ mem_powerBoundedSubring.mp ha)

end IntervalRing

/-! ### Windows of `𝒴` over `Spa(ℚ_p, ℤ_p)` -/

include hv hϖ hϖ' in
/-- **Opens of `𝒴` inside a window lie over `Spa(ℚ_p, ℤ_p)`**: for `0 < q ≤ q'`, the restriction
of `𝒴` along an open embedding whose image lies in the window `{q ≤ κ ≤ q'}` has a morphism to
`Spa(ℚ_p, ℤ_p)`. It factors through the window chart `Spa(B^I, B^{I,+})`, for the interval
`I = [v(ϖ) ^ (1 / q), v(ϖ) ^ (1 / q')]`, and the morphism `Spa(B^I, B^{I,+}) → Spa(ℚ_p, ℤ_p)` of
the `ℚ_p`-algebra `B^I`. -/
theorem nonempty_hom_spaYPreAdicSpace_restrict_spaPadic {q q' : ℚ≥0} (hq : q ≠ 0) (hqq' : q ≤ q')
    {U : TopCat.{0}} {f : U ⟶ (spaYPreAdicSpace P hI).toTopCat} (hf : IsOpenEmbedding f)
    (hfW : ∀ x, IsRadiusLowerBound p ϖ q (f x).val ∧ IsRadiusUpperBound p ϖ q' (f x).val) :
    Nonempty ((spaYPreAdicSpace P hI).restrict hf ⟶ PreAdicSpace.spaPadic p) := by
  have hϖ₀ : 0 < v (algebraMap O K ϖ) :=
    pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ((map_ne_zero_iff _ hv.hom_inj).mpr hϖ))
  have hq' : q' ≠ 0 := ((pos_iff_ne_zero.mpr hq).trans_le hqq').ne'
  -- the radius `v(ϖ) ^ (1 / r)` of the interval matching the radius bound `r`
  have hρ {r : ℚ≥0} (hr : r ≠ 0) : v (algebraMap O K ϖ) ^ ((r : ℝ)⁻¹) ∈ Set.Ioo 0 1 :=
    ⟨NNReal.rpow_pos hϖ₀, NNReal.rpow_lt_one hϖ' (inv_pos.mpr (by positivity))⟩
  have h₁₂ : v (algebraMap O K ϖ) ^ ((q : ℝ)⁻¹) ≤ v (algebraMap O K ϖ) ^ ((q' : ℝ)⁻¹) :=
    NNReal.rpow_le_rpow_of_exponent_ge hϖ₀ hϖ'.le
      (inv_anti₀ (by positivity) (by exact_mod_cast hqq'))
  have := isLocalization_away_windowDenominator (p := p) (ϖ := ϖ) (q' := q')
    (IntervalLocalization p hv hϖ hϖ' (hρ hq) (hρ hq')) hq
  have hden := hasDenominatorPower_windowNumerators (q := q) (q' := q')
    (B := IntervalLocalization p hv hϖ hϖ' (hρ hq) (hρ hq')) hI P
  let _ := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') _ hden
  have _ := P.isUniformAddGroup_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  have _ := P.isTopologicalRing_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  have hj := isOpenEmbedding_spaComapLocHom P ⊤ le_top (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  let P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' (hρ hq) (hρ hq')) :=
    IsHuberRing.nonempty_pairOfDefinition.some
  -- the open of `𝒴` maps into the window chart of `Spa(𝕎 O, 𝕎 O)`
  have H : Set.range ((spaYPreAdicSpace P hI).ofRestrict hf ≫
      (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ)).base ⊆
        Set.range ((spaPreAdicSpace P hI).ofRestrict hj).base := by
    rintro _ ⟨x, rfl⟩
    have hx : spaYInclusion p ϖ (f x) ∈ Set.range (spaComapLocHom P ⊤
        (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') _ hden) := by
      rw [coe_spaComapLocHom, range_spaComapLoc_windowNumerators P _ hden hq]
      -- `f x` is a point of `𝒴` only after unfolding `spaYPreAdicSpace`, which `simp` and `rw`
      -- do not see through, so the inclusion is removed by an explicit congruence
      exact (congrArg (· ∈ {v | v ∈ spaY p ϖ ∧ IsRadiusLowerBound p ϖ q v ∧
        IsRadiusUpperBound p ϖ q' v}) (spaYInclusion_apply_val ϖ (f x))).mpr
          ⟨(f x).property, hfW x⟩
    -- on points the two restrictions are `spaYInclusion ∘ f` and `j`, by `ofRestrict_base`, up to
    -- the unfolding of the carrier of `Spa(𝕎 O, 𝕎 O)` to `spa ⊤` that `rw` does not perform
    exact hx
  -- `j` is typed into `spa ⊤` rather than into the underlying space of `Spa(𝕎 O, 𝕎 O)`, so the
  -- open-immersion instance of the restriction along it is supplied by hand
  have := PreAdicSpace.IsOpenImmersion.ofRestrict (spaPreAdicSpace P hI) hj
  exact ⟨PreAdicSpace.IsOpenImmersion.lift _ _ H ≫
    (windowPreAdicSpaceIso hv hϖ hϖ' (hρ hq) (hρ hq') hI P hden
      (NNReal.rpow_inv_nnratCast_pow_num _ hq) (NNReal.rpow_inv_nnratCast_pow_num _ hq') h₁₂
      P').hom ≫ intervalRingToSpaPadic hv hϖ hϖ' (hρ hq) (hρ hq') h₁₂ P'⟩

/-! ### The structure morphisms of `𝒴` and `𝒳` -/

include hv hϖ hϖ' in
/-- `𝒴` is sheafy, as `𝒪_𝒴` is a sheaf (`isSheaf_spaYPresheaf`). -/
private theorem isSheafy_spaYPreAdicSpace : PreAdicSpace.isSheafy (spaYPreAdicSpace P hI) :=
  ((isAdic_spaYPreAdicSpace_iff P hI).mpr (isSheaf_spaYPresheaf hI hv hϖ hϖ')).isSheafy

include hv hϖ hϖ' in
/-- **`𝒴` lies over `Spa(ℚ_p, ℤ_p)`**: the period domain `𝒴` has a morphism to `Spa(ℚ_p, ℤ_p)`.
The windows `W_n = {p ^ (-n) ≤ κ ≤ p ^ n}` cover `𝒴` and lie over `Spa(ℚ_p, ℤ_p)`
(`nonempty_hom_spaYPreAdicSpace_restrict_spaPadic`), and morphisms from sheafy pre-adic spaces to
`Spa(ℚ_p, ℤ_p)` are unique, so the morphisms on the windows glue. -/
theorem nonempty_hom_spaYPreAdicSpace_spaPadic :
    Nonempty (spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p) := by
  have hp : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : (1 : ℚ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine PreAdicSpace.nonempty_hom_of_iSup_eq_top (isSheafy_spaYPreAdicSpace hv hϖ hϖ')
    (fun n ↦ (spaYWindow ϖ hI n : Opens (spaYPreAdicSpace P hI))) (iSup_spaYWindow hI)
    (fun _ ↦ PreAdicSpace.subsingleton_hom_spaPadic) fun n ↦ ?_
  exact nonempty_hom_spaYPreAdicSpace_restrict_spaPadic hv hϖ hϖ' (zpow_ne_zero _ hp)
    (zpow_le_zpow_right₀ h1 (by omega)) _ fun x ↦ (mem_spaYWindow_iff hI).mp x.property

variable (P hI)

/-- **The structure morphism `𝒴 → Spa(ℚ_p, ℤ_p)`** of the period domain, the unique morphism of
pre-adic spaces from `𝒴` to `Spa(ℚ_p, ℤ_p)` (`eq_spaYToSpaPadic`). On a window chart
`Spa(B^I, B^{I,+})` it is induced by the structure map `ℚ_p → B^I`. -/
noncomputable def spaYToSpaPadic : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p :=
  (nonempty_hom_spaYPreAdicSpace_spaPadic hv hϖ hϖ').some

/-- **The structure morphism `𝒳 → Spa(ℚ_p, ℤ_p)`** of the Fargues–Fontaine curve, the unique
morphism of pre-adic spaces from `𝒳` to `Spa(ℚ_p, ℤ_p)` (`eq_spaXToSpaPadic`). It is the descent of
`spaYToSpaPadic` along the projection `q : 𝒴 → 𝒳`
(`quotientPreAdicHom_comp_spaXToSpaPadic`). -/
noncomputable def spaXToSpaPadic (h : (spaYPresheaf P ϖ).IsSheaf) :
    spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadic p :=
  quotientPreAdicDesc (spaYToSpaPadic hv hϖ hϖ' P hI) h
    ((PreAdicSpace.subsingleton_hom_spaPadic (isSheafy_spaYPreAdicSpace hv hϖ hϖ')).elim _ _)

variable {P hI}

/-- **Uniqueness of the structure morphism of `𝒴`**: every morphism of pre-adic spaces from `𝒴` to
`Spa(ℚ_p, ℤ_p)` is `spaYToSpaPadic`. -/
theorem eq_spaYToSpaPadic (f : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p) :
    f = spaYToSpaPadic hv hϖ hϖ' P hI :=
  (PreAdicSpace.subsingleton_hom_spaPadic (isSheafy_spaYPreAdicSpace hv hϖ hϖ')).elim _ _

/-- **Uniqueness of the structure morphism of `𝒳`**: every morphism of pre-adic spaces from `𝒳` to
`Spa(ℚ_p, ℤ_p)` is `spaXToSpaPadic`. -/
theorem eq_spaXToSpaPadic (h : (spaYPresheaf P ϖ).IsSheaf)
    (f : spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadic p) :
    f = spaXToSpaPadic hv hϖ hϖ' P hI h :=
  (PreAdicSpace.subsingleton_hom_spaPadic (isSheafy_spaXPreAdicSpace h)).elim _ _

/-- **Frobenius is a morphism over `Spa(ℚ_p, ℤ_p)`**: the Witt-vector Frobenius `φ` of `𝒴` commutes
with the structure morphism. -/
@[reassoc (attr := simp)]
theorem spaYFrobenius_comp_spaYToSpaPadic :
    spaYFrobenius P hI ≫ spaYToSpaPadic hv hϖ hϖ' P hI = spaYToSpaPadic hv hϖ hϖ' P hI :=
  eq_spaYToSpaPadic hv hϖ hϖ' _

/-- **The projection `q : 𝒴 → 𝒳` is a morphism over `Spa(ℚ_p, ℤ_p)`**: the structure morphism of `𝒴`
is that of `𝒳` composed with `q`. -/
@[reassoc (attr := simp)]
theorem quotientPreAdicHom_comp_spaXToSpaPadic (h : (spaYPresheaf P ϖ).IsSheaf) :
    quotientPreAdicHom P hI h ≫ spaXToSpaPadic hv hϖ hϖ' P hI h =
      spaYToSpaPadic hv hϖ hϖ' P hI :=
  quotientPreAdicHom_comp_quotientPreAdicDesc h _

include hv hϖ hϖ' in
/-- **The structure morphism of `𝒴` to `Spa(ℤ_p, ℤ_p)` factors uniquely through `Spa(ℚ_p, ℤ_p)`**:
every morphism of pre-adic spaces `𝒴 → Spa(ℤ_p, ℤ_p)` is the composite of a unique morphism
`𝒴 → Spa(ℚ_p, ℤ_p)`, namely `spaYToSpaPadic`, with `Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)`. -/
theorem existsUnique_spaY_comp_spaPadicToSpaPadicInt_eq
    (f : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadicInt p) :
    ∃! g : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p,
      g ≫ PreAdicSpace.spaPadicToSpaPadicInt p = f :=
  PreAdicSpace.existsUnique_comp_spaPadicToSpaPadicInt_eq (isSheafy_spaYPreAdicSpace hv hϖ hϖ')
    (spaYToSpaPadic hv hϖ hϖ' P hI) f

include hv hϖ hϖ' in
/-- **The structure morphism of `𝒳` to `Spa(ℤ_p, ℤ_p)` factors uniquely through `Spa(ℚ_p, ℤ_p)`**:
every morphism of pre-adic spaces `𝒳 → Spa(ℤ_p, ℤ_p)` is the composite of a unique morphism
`𝒳 → Spa(ℚ_p, ℤ_p)`, namely `spaXToSpaPadic`, with `Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)`. -/
theorem existsUnique_spaX_comp_spaPadicToSpaPadicInt_eq (h : (spaYPresheaf P ϖ).IsSheaf)
    (f : spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadicInt p) :
    ∃! g : spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadic p,
      g ≫ PreAdicSpace.spaPadicToSpaPadicInt p = f :=
  PreAdicSpace.existsUnique_comp_spaPadicToSpaPadicInt_eq (isSheafy_spaXPreAdicSpace h)
    (spaXToSpaPadic hv hϖ hϖ' P hI h) f

include hv hϖ hϖ' in
/-- **`p` is invertible on `𝒴`**: `p` is a unit in the ring `𝒪_𝒴(𝒴)` of global sections of the
period domain. -/
theorem isUnit_natCast_spaY :
    IsUnit (p : ((spaYPreAdicSpace P hI).toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj) :=
  PreAdicSpace.isUnit_natCast_of_hom_spaPadic (spaYToSpaPadic hv hϖ hϖ' P hI)

include hv hϖ hϖ' in
/-- **`p` is invertible on `𝒳`**: `p` is a unit in the ring `𝒪_𝒳(𝒳)` of global sections of the
Fargues–Fontaine curve. -/
theorem isUnit_natCast_spaX (h : (spaYPresheaf P ϖ).IsSheaf) :
    IsUnit (p : ((spaXPreAdicSpace P hI h).toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj) :=
  PreAdicSpace.isUnit_natCast_of_hom_spaPadic (spaXToSpaPadic hv hϖ hϖ' P hI h)

end TauCeti.FarguesFontaine
