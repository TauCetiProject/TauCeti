/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Basic
public import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basic
import Mathlib.Algebra.FiveLemma
import TauCeti.FieldTheory.RatFunc.LatticeApproximation

/-!
# Balanced triples in short exact sequences

If a short exact sequence of rational-function vector spaces is short exact on the Laurent forms
and on the lattices at zero and infinity, then balance of any two triples implies balance of the
third. The proof uses the addition map from the two intersections in the decomposition criterion.
Surjectivity on those intersections comes from Laurent approximation in the first vector space.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  Lemma 2.2.2.
-/

public section

open Function
namespace TauCeti

open RationalSpecialization

variable {K V₁ V₂ V₃ : Type*} [Field K]
  [AddCommGroup V₁] [Module (RatFunc K) V₁] [Module K V₁] [IsScalarTower K (RatFunc K) V₁]
  [AddCommGroup V₂] [Module (RatFunc K) V₂] [Module K V₂] [IsScalarTower K (RatFunc K) V₂]
  [AddCommGroup V₃] [Module (RatFunc K) V₃] [Module K V₃] [IsScalarTower K (RatFunc K) V₃]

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
  {f : V₁ →ₗ[RatFunc K] V₂} {g : V₂ →ₗ[RatFunc K] V₃}

/-- Lifts to the Laurent form and to a lattice can be made equal if the first space is the sum
of its Laurent form and its lattice. -/
private theorem map_laurent_inf
    {P₁ : Submodule K V₁} {P₂ : Submodule K V₂} {P₃ : Submodule K V₃}
    (hex : Exact f g)
    (hQ : (Q₂.restrictScalars K).comap (f.restrictScalars K) = Q₁.restrictScalars K)
    (hP : P₂.comap (f.restrictScalars K) = P₁)
    (hgQ : (Q₂.restrictScalars K).map (g.restrictScalars K) = Q₃.restrictScalars K)
    (hgP : P₂.map (g.restrictScalars K) = P₃) (hspan : Q₁.restrictScalars K ⊔ P₁ = ⊤) :
    ((Q₂.restrictScalars K) ⊓ P₂).map (g.restrictScalars K) = Q₃.restrictScalars K ⊓ P₃ := by
  refine le_antisymm (by rw [← hgQ, ← hgP]; exact Submodule.map_inf_le _) ?_
  rintro x ⟨hxQ, hxP⟩
  rw [← hgQ] at hxQ
  rw [← hgP] at hxP
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hxQ
  obtain ⟨b, hb, hab⟩ := Submodule.mem_map.mp hxP
  have hzero : g (a - b) = 0 := by simpa [map_sub] using sub_eq_zero.mpr hab.symm
  obtain ⟨v, hv⟩ := (hex (a - b)).mp hzero
  obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (show v ∈ Q₁.restrictScalars K ⊔ P₁ from
    by rw [hspan]; exact Submodule.mem_top)
  have hc' : f c ∈ Q₂.restrictScalars K := (Submodule.mem_comap.mp (hQ.symm ▸ hc))
  have hd' : f d ∈ P₂ := (Submodule.mem_comap.mp (hP.symm ▸ hd))
  have heq : a - f c = b + f d := by rw [map_add] at hv; symm; exact eq_sub_of_add_eq (by
    calc
      b + f d + f c = b + (f c + f d) := by abel
      _ = a := by rw [hv]; abel)
  exact Submodule.mem_map.mpr ⟨a - f c, ⟨Q₂.sub_mem ha hc', heq.symm ▸ P₂.add_mem hb hd'⟩, by
    simp [hex.apply_apply_eq_zero]⟩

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
  have row {P₁ : Submodule K V₁} {P₂ : Submodule K V₂} {P₃ : Submodule K V₃}
      (hc : P₂.comap fK = P₁) (hm : P₂.map gK = P₃) :
      ∃ a : P₁ →ₗ[K] P₂, ∃ b : P₂ →ₗ[K] P₃,
        (∀ x, (a x : V₂) = f x) ∧ (∀ x, (b x : V₃) = g x) ∧
        Injective a ∧ Exact a b ∧ Surjective b := by
    have ha : ∀ x ∈ P₁, fK x ∈ P₂ := fun x hx ↦ Submodule.mem_comap.mp (hc.symm ▸ hx)
    have hb : ∀ x ∈ P₂, gK x ∈ P₃ := fun x hx ↦ hm ▸ Submodule.mem_map_of_mem hx
    refine ⟨fK.restrict ha, gK.restrict hb, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)), ?_,
      (LinearMap.surjective_restrict_iff hb).mpr hm⟩
    rw [LinearMap.exact_restrict_iff, ← hc, Submodule.map_comap_eq, inf_comm fK.range,
      ← LinearMap.exact_iff.mp (show Exact fK gK from hex)]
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
    change (a (S₁ p) : V₂) = (S₂ (A p) : V₂)
    simp only [S₁, S₂, A, ha, coe_latticeSum, map_add, map_smul, LinearMap.prodMap_apply,
      ha₀, haInf])
  have comm₂ : b.comp S₂ = S₃.comp B := LinearMap.ext fun p ↦ Subtype.ext (by
    change (b (S₂ p) : V₃) = (S₃ (B p) : V₃)
    simp only [S₂, S₃, B, hb, coe_latticeSum, map_add, map_smul, LinearMap.prodMap_apply,
      hb₀, hbInf])
  have hA : Injective A := ha₀i.prodMap haInfi
  have hB : Surjective B := hb₀s.prodMap hbInfs
  have hAB : Exact A B := by
    rw [LinearMap.exact_iff, LinearMap.ker_prodMap, LinearMap.range_prodMap,
      LinearMap.exact_iff.mp hab₀, LinearMap.exact_iff.mp habInf]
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

/-- **Two out of three for balanced triples.** Let `f, g` be a short exact sequence of
rational-function vector spaces, with triples of spanning submodules. The comap and map
equalities express short exactness on the Laurent forms and on each of the two lattices.
Surjectivity of `g` follows from its surjectivity on the spanning Laurent forms.
If any two triples are balanced, then so is the third. -/
theorem isBalancedTriple_two_out_of_three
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
  simpa only [bijective_latticeSum_iff _ _ _ hQ₁ hL₁ hM₁,
    bijective_latticeSum_iff _ _ _ hQ₂ hL₂ hM₂, bijective_latticeSum_iff _ _ _ hQ₃ hL₃ hM₃] using
    latticeSum_two_out_of_three hf hex hcQ hmQ hcL
      (map_laurent_inf hex hcQ hcL hmQ hmL hsL) hcM (map_laurent_inf hex hcQ hcM hmQ hmM hsM)

end TauCeti
