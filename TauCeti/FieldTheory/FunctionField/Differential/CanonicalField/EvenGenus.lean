/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalField.Basic
-- Proof-only: Noether's theorem, rationality, separating elements, constant extensions, and index.
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Consequences.SeparatingElement
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalField.Noether
import TauCeti.FieldTheory.FunctionField.Divisor.Index
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Hyperellipticity from even genus and degree two over the canonical field

This file proves `TauCeti.isHyperellipticFunctionField_of_even_genus`: over a perfect field with
exact constants and even genus `g ≥ 2`, if `[F : canonicalField k F] = 2`, then
`canonicalField k F` has genus zero and index one (by constructing an effective divisor of degree
`g - 1` on `canonicalField k F` whose pullback lies below a canonical divisor of `F`), so it is
rational and `F / k` is hyperelliptic.

## Main results

* `TauCeti.isHyperellipticFunctionField_of_even_genus`: over a perfect field with exact constants
  and even genus `g ≥ 2`, `[F : canonicalField k F] = 2` implies `F` is hyperelliptic.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter IV, Theorem 5.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Chapter 1 and Section VI.2.
-/

public section

open scoped IntermediateField

namespace TauCeti

open AlgebraicGeometry

universe u v

section EvenGenus

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private lemma isIntegrallyClosedIn_of_le {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hex : IsIntegrallyClosedIn k F) (K : IntermediateField k F) :
    IsIntegrallyClosedIn k K :=
  isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun y hy ↦ by
    obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hex (y : F)
      (hy.algHom K.val)
    exact ⟨c, Subtype.ext hc⟩

private lemma genus_canonicalField_eq_zero_of_isAlgClosed [IsAlgClosed k]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F)
    (hdeg : Module.finrank (canonicalField k F) F = 2) :
    genus k (canonicalField k F) = 0 := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hK'ne : canonicalField k F ≠ ⊤ := fun htop ↦ by
    rw [htop, IntermediateField.finrank_eq_one_iff_eq_top.mpr rfl] at hdeg
    omega
  obtain ⟨W', hW'⟩ := exists_isRiemannRochDivisor hF hex
  obtain ⟨_, h2, h3⟩ := noether hF hg hW'
  have hhyp' : IsHyperellipticFunctionField k F :=
    not_not.mp fun hn ↦ hK'ne (h3.mp (h2.mp hn))
  obtain ⟨x', hx', hdegx', -⟩ := hhyp'.exists_separable_finrank_adjoin_eq_two
  have hK'eq : canonicalField k F = k⟮x'⟯ :=
    canonicalField_eq_adjoin_of_finrank_adjoin_eq_two hF hex hg hx' hdegx'
  have he := IntermediateField.equivOfEq hK'eq
  rw [← genus_eq_of_ringEquiv (RingEquiv.refl k) he.toRingEquiv (fun c ↦ he.commutes c)]
  exact genus_adjoin_simple_eq_zero

private lemma constantCompositum_eq_top_of_eq_adjoin_range {k kbar F F' : Type*} [Field k]
    [Field kbar] [Field F] [Field F'] [Algebra k F]
    [Algebra kbar F'] [Algebra F F']
    (K : IntermediateField k F) (K' : IntermediateField kbar F') [Algebra K K']
    (hι : ∀ u : K, (algebraMap K K' u : F') = algebraMap K F' u)
    (halg : ∀ c : kbar, (algebraMap kbar K' c : F') = algebraMap kbar F' c)
    (hK'gen : K' = IntermediateField.adjoin kbar (Set.range (algebraMap K F'))) :
    constantCompositum K kbar K' = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hmem : ∀ w ∈ IntermediateField.adjoin kbar (Set.range (algebraMap K F')),
      ∀ hw : w ∈ K', (⟨w, hw⟩ : K') ∈ constantCompositum K kbar K' := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem y hy =>
      intro hw'
      obtain ⟨u, hu⟩ := hy
      have hwu : (⟨y, hw'⟩ : K') = algebraMap K K' u := Subtype.ext (hu.symm.trans (hι u).symm)
      rw [hwu]
      exact (constantCompositum K kbar K').algebraMap_mem u
    | algebraMap c =>
      intro hw'
      have hwc : (⟨algebraMap kbar F' c, hw'⟩ : K') = algebraMap kbar K' c :=
        Subtype.ext (halg c).symm
      rw [hwc, constantCompositum_def]
      exact IntermediateField.subset_adjoin K _ ⟨c, rfl⟩
    | add x y hx hy ha hb =>
      intro _
      exact add_mem (ha (hK'gen ▸ hx)) (hb (hK'gen ▸ hy))
    | mul x y hx hy ha hb =>
      intro _
      exact mul_mem (ha (hK'gen ▸ hx)) (hb (hK'gen ▸ hy))
    | inv x hx ha =>
      intro _
      exact inv_mem (ha (hK'gen ▸ hx))
  exact hmem z (hK'gen ▸ z.property) z.property

private lemma genus_eq_zero_of_adjoin_range_eq {k kbar F F' : Type*} [Field k] [Field kbar]
    [Field F] [Field F'] [Algebra k kbar] [Algebra k F] [Algebra k F'] [Algebra kbar F']
    [Algebra F F'] [IsScalarTower k kbar F'] [IsScalarTower k F F'] [Algebra.IsSeparable k kbar]
    (K : IntermediateField k F) (hK : IsFunctionField k K) (hexK : IsIntegrallyClosedIn k K)
    (K' : IntermediateField kbar F') (hgK'0 : genus kbar K' = 0)
    (hK'gen : K' = IntermediateField.adjoin kbar (Set.range (algebraMap K F'))) :
    genus k K = 0 := by
  have hmemK (z : K) : algebraMap K F' z ∈ K' := by
    rw [hK'gen]
    exact IntermediateField.subset_adjoin kbar _ ⟨z, rfl⟩
  let ιK : K →+* K' :=
    { toFun := fun z ↦ ⟨algebraMap K F' z, hmemK z⟩
      map_one' := Subtype.ext (map_one (algebraMap K F'))
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul (algebraMap K F') _ _)
      map_zero' := Subtype.ext (map_zero (algebraMap K F'))
      map_add' := fun _ _ ↦ Subtype.ext (map_add (algebraMap K F') _ _) }
  let : Algebra K K' := ιK.toAlgebra
  let : Algebra k K' := ((algebraMap kbar K').comp (algebraMap k kbar)).toAlgebra
  have : IsScalarTower k kbar K' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K K' := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    rw [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply,
      RingHom.algebraMap_toAlgebra]
    exact ((IsScalarTower.algebraMap_apply k kbar F' c).symm.trans
      (IsScalarTower.algebraMap_apply k F F' c))
  have hcompK : constantCompositum K kbar K' = ⊤ :=
    constantCompositum_eq_top_of_eq_adjoin_range K K' (fun _ ↦ rfl) (fun _ ↦ rfl) hK'gen
  rw [← genus_eq_genus_of_constantCompositum_eq_top hK hexK hcompK, hgK'0]

private lemma genus_canonicalField_eq_zero_of_finrank_eq_two [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (hdeg : Module.finrank (canonicalField k F) F = 2) :
    genus k (canonicalField k F) = 0 := by
  let Ω := AlgebraicClosure F
  let kbar := algebraicClosure k Ω
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  let F' := constantCompositum F kbar Ω
  let : Algebra kbar F' := constantCompositumAlgebra F kbar Ω
  have : IsScalarTower kbar F' Ω := isScalarTower_constantCompositum F kbar Ω
  have : IsScalarTower k kbar F' := isScalarTower_base_constantCompositum k F kbar Ω
  have hcomp : constantCompositum F kbar F' = ⊤ :=
    (constantCompositum_eq_top_iff F kbar Ω F').mpr rfl
  have hF' : IsFunctionField kbar F' := hF.of_constantCompositum_eq_top hcomp
  have : Algebra.IsAlgebraic k kbar := IsFunctionField.isAlgebraic_baseExtension hF hF'
  have : Algebra.IsSeparable k kbar := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hg' : 2 ≤ genus kbar F' := by
    rw [genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp]; exact hg
  have hdeg' : Module.finrank (canonicalField kbar F') F' = 2 := by
    rw [finrank_canonicalField_of_constantCompositum_eq_top hF hex hcomp, hdeg]
  have hgK'0 : genus kbar (canonicalField kbar F') = 0 :=
    genus_canonicalField_eq_zero_of_isAlgClosed hF' hg' hdeg'
  have hK'gen := canonicalField_constantCompositum hF hex hcomp
  exact genus_eq_zero_of_adjoin_range_eq (canonicalField k F)
    (isFunctionField_canonicalField hF hex hg) (isIntegrallyClosedIn_of_le hex (canonicalField k F))
    (canonicalField kbar F') hgK'0 hK'gen

private lemma conorm_sup'_poles_le {k F : Type*} [Field k] [Field F] [Algebra k F]
    {K : IntermediateField k F} (hK : IsFunctionField k K) [Algebra.IsIntegral K F]
    [∀ P : Place k K, Finite {P' : Place k F // P'.restrict k K = P}]
    {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    {W : Divisor k F} (hW0 : 0 ≤ W) (u : ι → Kˣ)
    (hu : ∀ i, (u i : F) ∈ riemannRochSpace W) :
    Divisor.conorm k F (Finset.univ.sup' hne fun i ↦ Divisor.poles hK (u i)) ≤ W :=
  WeilDivisor.le_iff.mpr fun P ↦ by
    rw [Divisor.coeff_conorm]
    refine Finset.sup'_induction (p := fun D : Divisor k K ↦
      (Place.ramificationIdx K P : ℤ) * WeilDivisor.coeff D (P.restrict k K) ≤
        WeilDivisor.coeff W P) hne _ ?_ ?_
    · intro A hA B hB
      rw [WeilDivisor.coeff_sup, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
      exact max_le hA hB
    · intro i _
      rw [Divisor.coeff_poles, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
      refine max_le ?_ (by simpa using WeilDivisor.le_iff.mp hW0 P)
      have hord : P.ord ((u i : K) : F) =
          (Place.ramificationIdx K P : ℤ) * (P.restrict k K).ord (u i) :=
        Place.ord_algebraMap_restrict k K P (u i : K)
      have hmem : -WeilDivisor.coeff W P ≤ P.ord ((u i : K) : F) :=
        (mem_riemannRochSpace_iff_neg_le_ord (K.val.injective.ne (u i).ne_zero)).mp (hu i) P
      linarith

private lemma exists_effective_divisor_canonicalField (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (hdeg : Module.finrank (canonicalField k F) F = 2) :
    ∃ D₀ : Divisor k (canonicalField k F),
      0 ≤ D₀ ∧ Divisor.degree D₀ ≤ (genus k F : ℤ) - 1 ∧ genus k F ≤ D₀.dim := by
  let K := canonicalField k F
  have _ : FiniteDimensional K F := finiteDimensional_canonicalField hF hex hg
  have : Algebra.IsIntegral K F := Algebra.IsAlgebraic.isIntegral
  have (P : Place k K) : Finite {P' : Place k F // P'.restrict k K = P} :=
    (Place.finite_setOf_restrict_eq k K P).to_subtype
  have hK : IsFunctionField k K := isFunctionField_canonicalField hF hex hg
  obtain ⟨W, hW0, hW⟩ := exists_nonneg_isRiemannRochDivisor hF hex (by omega)
  have _ := finiteDimensional_riemannRochSpace hF W
  have hdimW : Module.finrank k (riemannRochSpace W) = genus k F := by
    rw [← Divisor.dim_def, hW.dim_eq hF hex]
  let b := Module.finBasis k (riemannRochSpace W)
  have hbne : ∀ i, (b i : F) ≠ 0 := fun i h ↦ b.ne_zero i (Subtype.ext h)
  have hKeq := canonicalField_eq_adjoin_riemannRochSpace hF hex hW0 hW
  have hbK : ∀ i, (b i : F) ∈ K := fun i ↦ by
    dsimp only [K]
    rw [hKeq]
    exact IntermediateField.subset_adjoin k _ (b i).property
  let u : Fin (Module.finrank k (riemannRochSpace W)) → Kˣ :=
    fun i ↦ Units.mk0 ⟨b i, hbK i⟩ (fun h ↦ hbne i (congrArg Subtype.val h))
  have hne_fin : (Finset.univ : Finset (Fin (Module.finrank k (riemannRochSpace W)))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let D₀ : Divisor k K := Finset.univ.sup' hne_fin fun i ↦ Divisor.poles hK (u i)
  refine ⟨D₀, (Divisor.poles_nonneg hK (u ⟨0, by omega⟩)).trans
    (Finset.le_sup' (fun i ↦ Divisor.poles hK (u i)) (Finset.mem_univ _)), ?_, ?_⟩
  · have hmul := Divisor.finrank_mul_degree_conorm (k' := k) F hK D₀
    rw [Module.finrank_self, hdeg, Nat.cast_one, one_mul] at hmul
    have hsub := Divisor.degree_nonneg (sub_nonneg.mpr
      (conorm_sup'_poles_le hK hne_fin hW0 u fun i ↦ (b i).property))
    rw [Divisor.degree_sub, hmul, hW.degree_eq hF hex] at hsub
    omega
  · let v : Fin (Module.finrank k (riemannRochSpace W)) → riemannRochSpace D₀ := fun i ↦
      ⟨u i, riemannRochSpace_mono (Finset.le_sup' (fun j ↦ Divisor.poles hK (u j))
        (Finset.mem_univ i)) (mem_riemannRochSpace_poles hK (u i))⟩
    have hv0 : LinearIndependent k (fun i ↦ (b i : F)) :=
      b.linearIndependent.map' (riemannRochSpace W).subtype (Submodule.ker_subtype _)
    have hv : LinearIndependent k v := .of_comp (riemannRochSpace D₀).subtype
      (.of_comp K.val.toLinearMap hv0)
    have _ := finiteDimensional_riemannRochSpace hK D₀
    rw [Divisor.dim_def]
    simpa [hdimW] using hv.fintype_card_le_finrank

private lemma index_canonicalField_eq_one_of_even_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (heven : Even (genus k F)) (hdeg : Module.finrank (canonicalField k F) F = 2)
    (hgK0 : genus k (canonicalField k F) = 0) :
    index k (canonicalField k F) = 1 := by
  let K := canonicalField k F
  have hK : IsFunctionField k K := isFunctionField_canonicalField hF hex hg
  have hexK : IsIntegrallyClosedIn k K := isIntegrallyClosedIn_of_le hex K
  obtain ⟨D₀, hD₀0, hdeg_le, hdim_ge⟩ :=
    exists_effective_divisor_canonicalField hF hex hg hdeg
  have hD₀dim : (Divisor.dim D₀ : ℤ) = Divisor.degree D₀ + 1 := by
    have hdeg0 : 0 ≤ Divisor.degree D₀ := Divisor.degree_nonneg hD₀0
    have heq := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hexK
      (D := D₀) (by rw [hgK0]; omega)
    rw [hgK0, Nat.cast_zero, sub_zero] at heq
    exact heq
  have hD₀deg : Divisor.degree D₀ = (genus k F : ℤ) - 1 := by omega
  have hdvd2 : index k K ∣ 2 := index_dvd_two_of_genus_eq_zero hK hexK hgK0
  have hdvdD : (index k K : ℤ) ∣ Divisor.degree D₀ := index_dvd_degree hK D₀
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
  · exact h1
  · exfalso
    rw [h2, hD₀deg] at hdvdD
    obtain ⟨m, hm⟩ := heven
    omega

/-- **Even genus and `[F : canonicalField k F] = 2` force hyperellipticity**: over a perfect
field with exact constants and even genus `g ≥ 2`, if `[F : canonicalField k F] = 2`, then
`canonicalField k F` has genus zero and index one (by constructing an effective divisor of degree
`g - 1` on `canonicalField k F` whose pullback lies below a canonical divisor of `F`), so it is
rational and `F / k` is hyperelliptic. -/
theorem isHyperellipticFunctionField_of_even_genus [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (heven : Even (genus k F))
    (hdeg : Module.finrank (canonicalField k F) F = 2) :
    IsHyperellipticFunctionField k F := by
  let K := canonicalField k F
  have _ : FiniteDimensional K F := finiteDimensional_canonicalField hF hex hg
  have hK : IsFunctionField k K := isFunctionField_canonicalField hF hex hg
  have hgK0 : genus k K = 0 :=
    genus_canonicalField_eq_zero_of_finrank_eq_two hF hex hg hdeg
  have hidx1 : index k K = 1 :=
    index_canonicalField_eq_one_of_even_genus hF hex hg heven hdeg hgK0
  obtain ⟨e⟩ := nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one hK hgK0
    (index_eq_one_iff.mp hidx1)
  let x : F := (e.symm RatFunc.X : K)
  have hxK_top : k⟮e.symm RatFunc.X⟯ = ⊤ := by
    have hmap : (k⟮(RatFunc.X : RatFunc k)⟯).map e.symm.toAlgHom = k⟮e.symm RatFunc.X⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← hmap, RatFunc.adjoin_X, IntermediateField.map_top, AlgEquiv.fieldRange_eq_top]
  have hx : Transcendental k x := fun halg ↦ RatFunc.transcendental_X
    ((isAlgebraic_algHom_iff (K.val.comp e.symm.toAlgHom)
      (K.val.injective.comp e.symm.injective)).mp halg)
  have hKx : k⟮x⟯ = K := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr (e.symm RatFunc.X).property)
      fun z hz ↦ ?_
    have hsub : ∀ w ∈ k⟮e.symm RatFunc.X⟯, (w : F) ∈ k⟮x⟯ := fun w hw ↦ by
      induction hw using IntermediateField.adjoin_induction with
      | mem _ hmem => obtain rfl := hmem; exact IntermediateField.mem_adjoin_simple_self k x
      | algebraMap c => exact IntermediateField.algebraMap_mem _ c
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | mul _ _ _ _ ha hb => exact mul_mem ha hb
      | inv _ _ ha => exact inv_mem ha
    exact hsub ⟨z, hz⟩ (hxK_top ▸ IntermediateField.mem_top)
  have hdegx : Module.finrank k⟮x⟯ F = 2 := by
    have hfin_eq : ∀ {K₁ K₂ : IntermediateField k F}, K₁ = K₂ →
        Module.finrank K₁ F = Module.finrank K₂ F := by
      rintro K₁ K₂ rfl; rfl
    rw [hfin_eq hKx, hdeg]
  have hsep : Algebra.IsSeparable k⟮x⟯ F :=
    isSeparable_adjoin_of_finrank_prime (by omega : genus k F ≠ 0) (hdegx ▸ Nat.prime_two)
  exact ⟨hg, x, hx, hdegx, hsep⟩

end EvenGenus

end TauCeti
