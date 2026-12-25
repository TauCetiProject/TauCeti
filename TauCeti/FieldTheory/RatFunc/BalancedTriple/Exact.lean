/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Basic
public import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.FieldTheory.RatFunc.LatticeApproximation
import TauCeti.LinearAlgebra.Exact

/-!
# Balanced triples in short exact sequences

If a short exact sequence of rational-function vector spaces is short exact on the Laurent forms
and on the lattices at zero and infinity, then balance of any two triples implies balance of the
third. The three cases are stated as `isBalancedTriple_of_source_of_middle`,
`isBalancedTriple_of_source_of_target`, and `isBalancedTriple_of_middle_of_target`.
In each case the spanning conditions for the third triple follow from the comap and map
equalities. The proof uses the addition map in the decomposition criterion. Laurent approximation
in the first vector space gives surjectivity on the intersections.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  Lemma 2.2.2.
-/

public section

open Function
open scoped LaurentPolynomial
namespace TauCeti

open RationalSpecialization

variable {K V₁ V₂ V₃ : Type*} [Field K]
  [AddCommGroup V₁] [Module (RatFunc K) V₁]
  [AddCommGroup V₂] [Module (RatFunc K) V₂]
  [AddCommGroup V₃] [Module (RatFunc K) V₃]
  {f : V₁ →ₗ[RatFunc K] V₂} {g : V₂ →ₗ[RatFunc K] V₃}

/-- A preimage spans after clearing denominators in the image of each vector. -/
private theorem span_eq_top_of_comap {R : Type*} [CommRing R] [Algebra R (RatFunc K)]
    [IsFractionRing R (RatFunc K)] [Module R V₁] [Module R V₂]
    [IsScalarTower R (RatFunc K) V₂]
    {P₁ : Submodule R V₁} {P₂ : Submodule R V₂}
    (hc : f ⁻¹' (P₂ : Set V₂) = (P₁ : Set V₁))
    (h₂ : Submodule.span (RatFunc K) (P₂ : Set V₂) = ⊤) :
    Submodule.span (RatFunc K) (P₁ : Set V₁) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : f x ∈ Submodule.span (RatFunc K) (P₂ : Set V₂) := h₂.symm ▸ Submodule.mem_top
  obtain ⟨y, hy, d, hd⟩ :=
    (IsLocalization.mem_span_iff (M := nonZeroDivisors R) (S := RatFunc K)).mp hx
  rw [Submodule.span_eq] at hy
  have hdx : f (algebraMap R (RatFunc K) d • x) = y := by
    rw [map_smul, hd, smul_smul, mul_comm, IsLocalization.mk'_spec, map_one, one_smul]
  have hd₀ := (IsLocalization.map_units (RatFunc K) d).ne_zero
  have hmem : algebraMap R (RatFunc K) d • x ∈ P₁ := by
    change algebraMap R (RatFunc K) d • x ∈ (P₁ : Set V₁)
    rw [← hc, Set.mem_preimage, hdx]
    exact hy
  simpa only [inv_smul_smul₀ hd₀] using
    (Submodule.span (RatFunc K) (P₁ : Set V₁)).smul_mem (algebraMap R (RatFunc K) d)⁻¹
      (Submodule.subset_span hmem)

private theorem span_eq_top_of_exact {P₁ : Set V₁} {P₂ : Set V₂} {P₃ : Set V₃} (hex : Exact f g)
    (hc : f ⁻¹' P₂ = P₁) (hm : g '' P₂ = P₃)
    (h₁ : Submodule.span (RatFunc K) P₁ = ⊤)
    (h₃ : Submodule.span (RatFunc K) P₃ = ⊤) :
    Submodule.span (RatFunc K) P₂ = ⊤ := by
  let S := Submodule.span (RatFunc K) P₂
  have hfS : f.range ≤ S := by
    rw [← Submodule.map_top, ← h₁, Submodule.map_le_iff_le_comap, Submodule.span_le, ← hc]
    exact fun _ hx ↦ Submodule.subset_span hx
  have hgS : S.map g = ⊤ := by rw [Submodule.map_span, hm, h₃]
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (show g x ∈ S.map g from hgS.symm ▸ Submodule.mem_top)
  have hxy : x - y ∈ f.range := by
    rw [← hex.linearMap_ker_eq, LinearMap.mem_ker, map_sub, hyx, sub_self]
  simpa only [sub_add_cancel] using S.add_mem (hfS hxy) hy

private theorem span_eq_top_of_map {P₂ : Set V₂} {P₃ : Set V₃} (hg : Surjective g)
    (hm : g '' P₂ = P₃)
    (h₂ : Submodule.span (RatFunc K) P₂ = ⊤) :
    Submodule.span (RatFunc K) P₃ = ⊤ := by
  rw [← hm, ← Submodule.map_span, h₂, Submodule.map_top, LinearMap.range_eq_top.mpr hg]


variable [Module K V₁] [IsScalarTower K (RatFunc K) V₁]
  [Module K V₂] [IsScalarTower K (RatFunc K) V₂]
  [Module K V₃] [IsScalarTower K (RatFunc K) V₃]

section LatticeSum

variable (Q : Submodule (laurentToRatFunc K).range V₁)
  (L : Submodule (regularSubring (0 : K)) V₁) (M : Submodule (Place.infty K).integers V₁)

/-- The addition map for the cohomological criterion, using multiplication by `X⁻¹` to
transport the second summand. -/
private noncomputable def latticeSum :
    ((Q.restrictScalars K ⊓ L.restrictScalars K : Submodule K V₁) ×
      (Q.restrictScalars K ⊓ M.restrictScalars K : Submodule K V₁)) →ₗ[K] ↥(Q.restrictScalars K) :=
  ((Q.restrictScalars K ⊓ L.restrictScalars K).subtype.coprod
    ((Algebra.lsmul K K V₁ (RatFunc.X : RatFunc K)⁻¹).comp
      (Q.restrictScalars K ⊓ M.restrictScalars K).subtype)).codRestrict (Q.restrictScalars K)
    fun p ↦ Q.add_mem p.1.property.1 (by simpa using
      Q.ratFunc_X_zpow_smul_mem_of_range_laurentToRatFunc (-1) p.2.property.1)

private theorem coe_latticeSum (p) :
    (latticeSum Q L M p : V₁) = p.1 + (RatFunc.X : RatFunc K)⁻¹ • (p.2 : V₁) := rfl

private theorem bijective_latticeSum_iff
    (hQ : Submodule.span (RatFunc K) (Q : Set V₁) = ⊤)
    (hL : Submodule.span (RatFunc K) (L : Set V₁) = ⊤)
    (hM : Submodule.span (RatFunc K) (M : Set V₁) = ⊤) :
    Bijective (latticeSum Q L M) ↔ IsBalancedTriple Q L M := by
  rw [isBalancedTriple_iff_forall_exists_add hQ hL hM, Function.Bijective,
    ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  have hx := RatFunc.X_ne_zero (K := K)
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro x hxQ hxL hxM
      let a : ↥(Q.restrictScalars K ⊓ L.restrictScalars K) := ⟨x, hxQ, hxL⟩
      let b : ↥(Q.restrictScalars K ⊓ M.restrictScalars K) :=
        ⟨-(RatFunc.X : RatFunc K) • x,
          by simpa [neg_smul] using
            Q.neg_mem (Q.ratFunc_X_zpow_smul_mem_of_range_laurentToRatFunc 1 hxQ),
          by simpa [neg_smul] using M.neg_mem hxM⟩
      have hz : (a, b) ∈ LinearMap.ker (latticeSum Q L M) := by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        simp [coe_latticeSum, a, b, smul_neg, inv_smul_smul₀ hx]
      exact congrArg (fun p ↦ (p.1 : V₁)) (hinj _ hz)
    · intro x hxQ
      obtain ⟨⟨a, b⟩, hab⟩ := hsurj ⟨x, hxQ⟩
      refine ⟨a, a.property.1, (RatFunc.X : RatFunc K)⁻¹ • (b : V₁), ?_,
        a.property.2, ?_, ?_⟩
      · simpa using Q.ratFunc_X_zpow_smul_mem_of_range_laurentToRatFunc (-1) b.property.1
      · rw [smul_inv_smul₀ hx]
        exact b.property.2
      · exact (congrArg Subtype.val hab).symm
  · rintro ⟨hinj, hsurj⟩
    constructor
    · rintro ⟨a, b⟩ hab
      have hab' : (a : V₁) + (RatFunc.X : RatFunc K)⁻¹ • (b : V₁) = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hab)
      have h : (RatFunc.X : RatFunc K) • (a : V₁) = -(b : V₁) := by
        rw [eq_neg_iff_add_eq_zero, ← smul_inv_smul₀ hx (b : V₁), ← smul_add, hab', smul_zero]
      have ha := hinj a a.property.1 a.property.2 (h ▸ M.neg_mem b.property.2)
      exact Prod.ext (Subtype.ext ha) (Subtype.ext (by simpa [ha] using h.symm))
    · intro x
      obtain ⟨a, ha, b, hb, haL, hbM, hab⟩ := hsurj x x.property
      refine ⟨(⟨a, ha, haL⟩, ⟨(RatFunc.X : RatFunc K) • b, ?_, hbM⟩), Subtype.ext ?_⟩
      · simpa using Q.ratFunc_X_zpow_smul_mem_of_range_laurentToRatFunc 1 hb
      · rw [coe_latticeSum]
        simpa [inv_smul_smul₀ hx] using hab.symm

end LatticeSum

variable {Q₁ : Submodule (laurentToRatFunc K).range V₁}
  {Q₂ : Submodule (laurentToRatFunc K).range V₂} {Q₃ : Submodule (laurentToRatFunc K).range V₃}
  {L₁ : Submodule (regularSubring (0 : K)) V₁} {L₂ : Submodule (regularSubring (0 : K)) V₂}
  {L₃ : Submodule (regularSubring (0 : K)) V₃}
  {M₁ : Submodule (Place.infty K).integers V₁} {M₂ : Submodule (Place.infty K).integers V₂}
  {M₃ : Submodule (Place.infty K).integers V₃}

private theorem latticeSum_two_out_of_three
    (hf : Injective f) (hex : Exact f g)
    (hcQ : (Q₂.restrictScalars K).comap (f.restrictScalars K) = Q₁.restrictScalars K)
    (hmQ : (Q₂.restrictScalars K).map (g.restrictScalars K) = Q₃.restrictScalars K)
    (hcL : (L₂.restrictScalars K).comap (f.restrictScalars K) = L₁.restrictScalars K)
    (hmL : ((Q₂.restrictScalars K) ⊓ L₂.restrictScalars K).map (g.restrictScalars K) =
      Q₃.restrictScalars K ⊓ L₃.restrictScalars K)
    (hcM : (M₂.restrictScalars K).comap (f.restrictScalars K) = M₁.restrictScalars K)
    (hmM : ((Q₂.restrictScalars K) ⊓ M₂.restrictScalars K).map (g.restrictScalars K) =
      Q₃.restrictScalars K ⊓ M₃.restrictScalars K) :
    let B₁ := Bijective (latticeSum Q₁ L₁ M₁)
    let B₂ := Bijective (latticeSum Q₂ L₂ M₂)
    let B₃ := Bijective (latticeSum Q₃ L₃ M₃)
    (B₁ → B₂ → B₃) ∧ (B₁ → B₃ → B₂) ∧ (B₂ → B₃ → B₁) := by
  let fK := f.restrictScalars K
  let gK := g.restrictScalars K
  have hexK : Exact fK gK := by simpa only [fK, gK, LinearMap.coe_restrictScalars] using hex
  have row {P₁ : Submodule K V₁} {P₂ : Submodule K V₂} {P₃ : Submodule K V₃}
      (hc : P₂.comap fK = P₁) (hm : P₂.map gK = P₃) :
      ∃ a : P₁ →ₗ[K] P₂, ∃ b : P₂ →ₗ[K] P₃,
        (∀ x, (a x : V₂) = f x) ∧ (∀ x, (b x : V₃) = g x) ∧
        Injective a ∧ Exact a b ∧ Surjective b := by
    have ha : ∀ x ∈ P₁, fK x ∈ P₂ := fun x hx ↦ Submodule.mem_comap.mp (hc.symm ▸ hx)
    have hb : ∀ x ∈ P₂, gK x ∈ P₃ := fun x hx ↦ hm ▸ Submodule.mem_map_of_mem hx
    exact ⟨fK.restrict ha, gK.restrict hb, fun _ ↦ rfl, fun _ ↦ rfl,
      hexK.shortExact_restrict_of_comap_eq hf hc hm ha hb⟩
  obtain ⟨a, b, ha, hb, hai, hab, hbs⟩ := row hcQ hmQ
  obtain ⟨a₀, b₀, ha₀, hb₀, ha₀i, hab₀, hb₀s⟩ :=
    row (by rw [Submodule.comap_inf, hcQ, hcL]) hmL
  obtain ⟨aInf, bInf, haInf, hbInf, haInfi, habInf, hbInfs⟩ :=
    row (by rw [Submodule.comap_inf, hcQ, hcM]) hmM
  let A := a₀.prodMap aInf
  let B := b₀.prodMap bInf
  let S₁ := latticeSum Q₁ L₁ M₁
  let S₂ := latticeSum Q₂ L₂ M₂
  let S₃ := latticeSum Q₃ L₃ M₃
  -- Pass to underlying vectors to apply linearity over the rational-function field.
  have comm₁ : a.comp S₁ = S₂.comp A := LinearMap.ext fun p ↦ Subtype.ext (by
    simp only [LinearMap.comp_apply, S₁, S₂, A, ha, coe_latticeSum, map_add, map_smul,
      LinearMap.prodMap_apply, ha₀, haInf])
  have comm₂ : b.comp S₂ = S₃.comp B := LinearMap.ext fun p ↦ Subtype.ext (by
    simp only [LinearMap.comp_apply, S₂, S₃, B, hb, coe_latticeSum, map_add, map_smul,
      LinearMap.prodMap_apply, hb₀, hbInf])
  have hA : Injective A := ha₀i.prodMap haInfi
  have hB : Surjective B := hb₀s.prodMap hbInfs
  have hAB : Exact A B := hab₀.prodMap habInf
  exact ⟨fun h₁ h₂ ↦ LinearMap.bijective_of_surjective_of_bijective_of_right_exact
      A B a b S₁ S₂ S₃ comm₁ comm₂ hAB hab h₁.2 h₂ hB hbs,
    fun h₁ h₃ ↦ LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      0 A B (0 : _ →ₗ[K] Unit) 0 a b (0 : _ →ₗ[K] Unit) (0 : Unit →ₗ[K] Unit) S₁ S₂ S₃
      0 (LinearMap.comp_zero _).symm comm₁ comm₂ (LinearMap.zero_comp _)
      ((LinearMap.exact_zero_iff_injective Unit A).2 hA)
      hAB ((LinearMap.exact_zero_iff_surjective Unit B).2 hB)
      ((LinearMap.exact_zero_iff_injective Unit a).2 hai) hab
      ((LinearMap.exact_zero_iff_surjective Unit b).2 hbs)
      (fun | .unit => ⟨(), rfl⟩) h₁ h₃ (fun _ _ _ ↦ Subsingleton.elim _ _),
    fun h₂ h₃ ↦ LinearMap.bijective_of_bijective_of_injective_of_left_exact
      A B a b S₁ S₂ S₃ comm₁ comm₂ hAB hab h₂ h₃.1 hA hai⟩

private theorem balancedTriple_two_out_of_three_of_spans
    (hf : Injective f) (hex : Exact f g)
    (hcQ : (Q₂.restrictScalars K).comap (f.restrictScalars K) = Q₁.restrictScalars K)
    (hmQ : (Q₂.restrictScalars K).map (g.restrictScalars K) = Q₃.restrictScalars K)
    (hcL : (L₂.restrictScalars K).comap (f.restrictScalars K) = L₁.restrictScalars K)
    (hmL : (L₂.restrictScalars K).map (g.restrictScalars K) = L₃.restrictScalars K)
    (hcM : (M₂.restrictScalars K).comap (f.restrictScalars K) = M₁.restrictScalars K)
    (hmM : (M₂.restrictScalars K).map (g.restrictScalars K) = M₃.restrictScalars K)
    (hQ₁ : Submodule.span (RatFunc K) (Q₁ : Set V₁) = ⊤)
    (hL₁ : Submodule.span (RatFunc K) (L₁ : Set V₁) = ⊤)
    (hM₁ : Submodule.span (RatFunc K) (M₁ : Set V₁) = ⊤)
    (hQ₂ : Submodule.span (RatFunc K) (Q₂ : Set V₂) = ⊤)
    (hL₂ : Submodule.span (RatFunc K) (L₂ : Set V₂) = ⊤)
    (hM₂ : Submodule.span (RatFunc K) (M₂ : Set V₂) = ⊤)
    (hQ₃ : Submodule.span (RatFunc K) (Q₃ : Set V₃) = ⊤)
    (hL₃ : Submodule.span (RatFunc K) (L₃ : Set V₃) = ⊤)
    (hM₃ : Submodule.span (RatFunc K) (M₃ : Set V₃) = ⊤) :
    let B₁ := IsBalancedTriple Q₁ L₁ M₁
    let B₂ := IsBalancedTriple Q₂ L₂ M₂
    let B₃ := IsBalancedTriple Q₃ L₃ M₃
    (B₁ → B₂ → B₃) ∧ (B₁ → B₃ → B₂) ∧ (B₂ → B₃ → B₁) := by
  have hsL : Q₁.restrictScalars K ⊔ L₁.restrictScalars K = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr ?_
    obtain ⟨a, ha, w, hw, h⟩ := Q₁.exists_sub_eq_ratFunc_X_zpow_smul L₁ hQ₁ hL₁ x 0
    rw [zpow_zero, one_smul] at h
    exact ⟨a, ha, w, hw, (add_comm _ _).trans (eq_add_of_sub_eq h).symm⟩
  have hsM : Q₁.restrictScalars K ⊔ M₁.restrictScalars K = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr ?_
    obtain ⟨a, ha, w, hw, h⟩ := Q₁.exists_sub_eq_ratFunc_X_zpow_smul_infty M₁ hQ₁ hM₁ x 0
    rw [zpow_zero, one_smul] at h
    exact ⟨a, ha, w, hw, (add_comm _ _).trans (eq_add_of_sub_eq h).symm⟩
  have hexK : Exact (f.restrictScalars K) (g.restrictScalars K) := by
    simpa only [LinearMap.coe_restrictScalars] using hex
  have hL := hexK.map_inf_eq_of_comap_sup_eq_top (p := Q₂.restrictScalars K)
    (q := L₂.restrictScalars K) (hcQ.symm ▸ hcL.symm ▸ hsL)
  have hM := hexK.map_inf_eq_of_comap_sup_eq_top (p := Q₂.restrictScalars K)
    (q := M₂.restrictScalars K) (hcQ.symm ▸ hcM.symm ▸ hsM)
  rw [hmQ, hmL] at hL
  rw [hmQ, hmM] at hM
  simpa only [bijective_latticeSum_iff _ _ _ hQ₁ hL₁ hM₁,
    bijective_latticeSum_iff _ _ _ hQ₂ hL₂ hM₂, bijective_latticeSum_iff _ _ _ hQ₃ hL₃ hM₃] using
    latticeSum_two_out_of_three hf hex hcQ hmQ hcL hL hcM hM

section

variable (hf : Injective f) (hex : Exact f g)
  (hcQ : (Q₂.restrictScalars K).comap (f.restrictScalars K) = Q₁.restrictScalars K)
  (hmQ : (Q₂.restrictScalars K).map (g.restrictScalars K) = Q₃.restrictScalars K)
  (hcL : (L₂.restrictScalars K).comap (f.restrictScalars K) = L₁.restrictScalars K)
  (hmL : (L₂.restrictScalars K).map (g.restrictScalars K) = L₃.restrictScalars K)
  (hcM : (M₂.restrictScalars K).comap (f.restrictScalars K) = M₁.restrictScalars K)
  (hmM : (M₂.restrictScalars K).map (g.restrictScalars K) = M₃.restrictScalars K)

include hf hex hcQ hmQ hcL hmL hcM hmM

/-- In a short exact sequence preserving the Laurent forms and the two lattices,
balance of the source and middle triples implies balance of the quotient triple.
The comap and map equalities express short exactness on the forms and both lattices. -/
theorem isBalancedTriple_of_source_of_middle (hg : Surjective g)
    (h₁ : IsBalancedTriple Q₁ L₁ M₁) (h₂ : IsBalancedTriple Q₂ L₂ M₂) :
    IsBalancedTriple Q₃ L₃ M₃ :=
  (balancedTriple_two_out_of_three_of_spans hf hex hcQ hmQ hcL hmL hcM hmM
    h₁.span_form_eq_top h₁.span_zeroLattice_eq_top h₁.span_inftyLattice_eq_top
    h₂.span_form_eq_top h₂.span_zeroLattice_eq_top h₂.span_inftyLattice_eq_top
    (span_eq_top_of_map hg (congrArg SetLike.coe hmQ) h₂.span_form_eq_top)
    (span_eq_top_of_map hg (congrArg SetLike.coe hmL) h₂.span_zeroLattice_eq_top)
    (span_eq_top_of_map hg (congrArg SetLike.coe hmM) h₂.span_inftyLattice_eq_top)).1 h₁ h₂

/-- In an injective exact pair that is short exact on the Laurent forms and both lattices,
balance of the source and target triples implies balance of the middle triple. -/
theorem isBalancedTriple_of_source_of_target
    (h₁ : IsBalancedTriple Q₁ L₁ M₁) (h₃ : IsBalancedTriple Q₃ L₃ M₃) :
    IsBalancedTriple Q₂ L₂ M₂ :=
  (balancedTriple_two_out_of_three_of_spans hf hex hcQ hmQ hcL hmL hcM hmM
    h₁.span_form_eq_top h₁.span_zeroLattice_eq_top h₁.span_inftyLattice_eq_top
    (span_eq_top_of_exact hex (congrArg SetLike.coe hcQ) (congrArg SetLike.coe hmQ)
      h₁.span_form_eq_top h₃.span_form_eq_top)
    (span_eq_top_of_exact hex (congrArg SetLike.coe hcL) (congrArg SetLike.coe hmL)
      h₁.span_zeroLattice_eq_top h₃.span_zeroLattice_eq_top)
    (span_eq_top_of_exact hex (congrArg SetLike.coe hcM) (congrArg SetLike.coe hmM)
      h₁.span_inftyLattice_eq_top h₃.span_inftyLattice_eq_top)
    h₃.span_form_eq_top h₃.span_zeroLattice_eq_top h₃.span_inftyLattice_eq_top).2.1 h₁ h₃

/-- In an injective exact pair that is short exact on the Laurent forms and both lattices,
balance of the middle and target triples implies balance of the source triple. -/
theorem isBalancedTriple_of_middle_of_target
    (h₂ : IsBalancedTriple Q₂ L₂ M₂) (h₃ : IsBalancedTriple Q₃ L₃ M₃) :
    IsBalancedTriple Q₁ L₁ M₁ := by
  let : Algebra K[T;T⁻¹] (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  let : IsFractionRing K[T;T⁻¹] (RatFunc K) := isFractionRing_ratFunc_of_laurent K
  let e := AlgEquiv.ofInjective (laurentToRatFunc K) (laurentToRatFunc_injective K)
  let : IsFractionRing (laurentToRatFunc K).range (RatFunc K) :=
    IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv fun x ↦ by
      change (x : RatFunc K) = laurentToRatFunc K (e.symm x)
      exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
  exact (balancedTriple_two_out_of_three_of_spans hf hex hcQ hmQ hcL hmL hcM hmM
    (span_eq_top_of_comap (P₁ := Q₁) (P₂ := Q₂) (congrArg SetLike.coe hcQ)
      h₂.span_form_eq_top)
    (span_eq_top_of_comap (P₁ := L₁) (P₂ := L₂) (congrArg SetLike.coe hcL)
      h₂.span_zeroLattice_eq_top)
    (span_eq_top_of_comap (P₁ := M₁) (P₂ := M₂) (congrArg SetLike.coe hcM)
      h₂.span_inftyLattice_eq_top)
    h₂.span_form_eq_top h₂.span_zeroLattice_eq_top h₂.span_inftyLattice_eq_top
    h₃.span_form_eq_top h₃.span_zeroLattice_eq_top h₃.span_inftyLattice_eq_top).2.2 h₂ h₃

end

end TauCeti
