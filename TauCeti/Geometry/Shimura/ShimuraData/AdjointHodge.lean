/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product

/-!
# Shimura axiom SV1

Shimura axiom SV1 requires the adjoint Hodge components of a Deligne torus homomorphism
to vanish outside `{(-1, 1), (0, 0), (1, -1)}`. This condition is invariant under real
conjugation, gives a Hodge decomposition of weight zero and holds for commutative targets.
A homomorphism to a product satisfies it exactly when both components do.

See J. S. Milne, *Introduction to Shimura varieties*, Definition 5.5.
-/

public section

open CategoryTheory

namespace TauCeti.DeligneTorus

variable {H : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]

local notation "𝔤" => Module.Dual ℝ (Bialgebra.CotangentSpace ℝ H)

/-- Shimura axiom SV1 for a homomorphism from the Deligne torus. The only permitted adjoint
Hodge types are `(-1,1)`, `(0,0)` and `(1,-1)`. -/
def HasShimuraAdjointHodgeTypes (h : H ⟶ CommHopfAlgCat.of ℝ S) : Prop :=
  ∀ p q, p + q ≠ 0 ∨ p < -1 ∨ 1 < p → adjointHodgeComponent h p q = ⊥

/-- The adjoint Hodge condition is the vanishing of the components outside weight zero and
first index between `-1` and `1`. -/
theorem hasShimuraAdjointHodgeTypes_iff (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    HasShimuraAdjointHodgeTypes h ↔
      ∀ p q, p + q ≠ 0 ∨ p < -1 ∨ 1 < p → adjointHodgeComponent h p q = ⊥ :=
  (Iff.rfl)

/-- If the differentials of `f₁` and `f₂` are jointly injective and the composites of a Deligne
torus homomorphism with `f₁` and `f₂` satisfy SV1, then so does the homomorphism itself. -/
theorem HasShimuraAdjointHodgeTypes.of_injective_prod {K₁ K₂ : CommHopfAlgCat ℝ}
    [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K₁)]
    [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K₂)] {h : H ⟶ CommHopfAlgCat.of ℝ S}
    (f₁ : K₁ ⟶ H) (f₂ : K₂ ⟶ H)
    (hf : Function.Injective
      ((Derivation.dualCotangentMap f₁.hom).prod (Derivation.dualCotangentMap f₂.hom)))
    (h₁ : HasShimuraAdjointHodgeTypes (f₁ ≫ h)) (h₂ : HasShimuraAdjointHodgeTypes (f₂ ≫ h)) :
    HasShimuraAdjointHodgeTypes h := by
  rw [hasShimuraAdjointHodgeTypes_iff] at h₁ h₂ ⊢
  intro p q hpq
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨hv₁, hv₂⟩ := (mem_adjointHodgeComponent_iff_of_injective_prod f₁ f₂ hf h).mp hv
  rw [h₁ p q hpq, Submodule.mem_bot] at hv₁
  rw [h₂ p q hpq, Submodule.mem_bot] at hv₂
  -- Both images of `v` vanish, so `v` lies in every component, but distinct components are
  -- disjoint.
  have hv' : v ∈ adjointHodgeComponent h (p + 1) q :=
    (mem_adjointHodgeComponent_iff_of_injective_prod f₁ f₂ hf h).mpr
      ⟨hv₁ ▸ zero_mem _, hv₂ ▸ zero_mem _⟩
  have hne : (p, q) ≠ (p + 1, q) := by simp
  exact Submodule.disjoint_def.mp
    ((isInternal_adjointHodgeComponent h).submodule_iSupIndep.pairwiseDisjoint hne) v hv hv'

/-- Shimura axiom SV1 is invariant under isomorphisms of the target group. -/
@[simp]
theorem HasShimuraAdjointHodgeTypes.iso_hom_comp_iff {K : CommHopfAlgCat ℝ}
    [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)] (e : K ≅ H)
    {h : H ⟶ CommHopfAlgCat.of ℝ S} :
    HasShimuraAdjointHodgeTypes (e.hom ≫ h) ↔ HasShimuraAdjointHodgeTypes h := by
  have key {K L : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)]
      [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ L)] (e : K ≅ L)
      {h : L ⟶ CommHopfAlgCat.of ℝ S} (hh : HasShimuraAdjointHodgeTypes (e.hom ≫ h)) :
      HasShimuraAdjointHodgeTypes h := by
    refine .of_injective_prod e.hom e.hom (Function.Injective.of_comp (f := Prod.fst) ?_) hh hh
    have he : Derivation.dualCotangentMap e.inv.hom ∘ₗ Derivation.dualCotangentMap e.hom.hom =
        LinearMap.id := by
      rw [← Derivation.dualCotangentMap_comp, ← CommHopfAlgCat.hom_comp, e.inv_hom_id]
      exact Derivation.dualCotangentMap_id
    exact Function.LeftInverse.injective (LinearMap.congr_fun he)
  refine ⟨key e, fun hh ↦ key e.symm ?_⟩
  rwa [Iso.symm_hom, e.inv_hom_id_assoc]

/-- Shimura axiom SV1 is invariant under real conjugation of the Deligne torus homomorphism. -/
theorem HasShimuraAdjointHodgeTypes.innerConjugationIso_iff
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (g : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) :
    HasShimuraAdjointHodgeTypes ((H.innerConjugationIso g).hom ≫ h) ↔
      HasShimuraAdjointHodgeTypes h :=
  iso_hom_comp_iff _

/-- Under SV1 the adjoint Hodge components give a real Hodge decomposition of weight zero. -/
theorem HasShimuraAdjointHodgeTypes.isHodgeDecomposition
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (hh : HasShimuraAdjointHodgeTypes h) :
    Hodge.IsHodgeDecomposition (Hodge.complexificationConjugation 𝔤) 0
      (fun p ↦ adjointHodgeComponent h p (-p)) := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  simp only [hasShimuraAdjointHodgeTypes_iff, adjointHodgeComponent_def] at hh
  simp only [adjointHodgeComponent_def]
  simpa only [zero_sub] using
    isHodgeDecomposition_hodgeComponent (V := 𝔤) (n := 0) (fun p q hpq ↦ hh p q (Or.inl hpq))

/-- Every Deligne torus homomorphism into a commutative group satisfies SV1. -/
theorem hasShimuraAdjointHodgeTypes_of_isCocomm [_root_.Coalgebra.IsCocomm ℝ H]
    (h : H ⟶ CommHopfAlgCat.of ℝ S) : HasShimuraAdjointHodgeTypes h := by
  rw [hasShimuraAdjointHodgeTypes_iff]
  intro p q hpq
  have hne : (p, q) ≠ (0, 0) := by
    rintro he
    have hp : p = 0 := congrArg Prod.fst he
    have hq : q = 0 := congrArg Prod.snd he
    omega
  have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (isInternal_adjointHodgeComponent h)
  have hd := hi.1.pairwiseDisjoint hne
  simpa only [Function.onFun, adjointHodgeComponent_zero_zero_eq_top_of_isCocomm,
    disjoint_top] using hd

section TensorProduct

open TensorProduct

variable {K : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)]

/-- A Deligne torus homomorphism to a product of two real groups satisfies SV1 exactly when both
of its components do. -/
theorem hasShimuraAdjointHodgeTypes_tensorProduct_iff
    {h : CommHopfAlgCat.of ℝ (H ⊗[ℝ] K) ⟶ CommHopfAlgCat.of ℝ S} :
    HasShimuraAdjointHodgeTypes h ↔
      HasShimuraAdjointHodgeTypes (CommHopfAlgCat.includeLeft H K ≫ h) ∧
        HasShimuraAdjointHodgeTypes (CommHopfAlgCat.includeRight H K ≫ h) := by
  let e := Derivation.dualCotangentTensorProductEquiv (R := ℝ) (H₁ := H) (H₂ := K)
  have he (y) : e y = (Derivation.dualCotangentMap (CommHopfAlgCat.includeLeft H K).hom y,
      Derivation.dualCotangentMap (CommHopfAlgCat.includeRight H K).hom y) :=
    Derivation.dualCotangentTensorProductEquiv_apply y
  have hinj := (Derivation.bijective_dualCotangentMap_includeLeft_prod_includeRight
    (R := ℝ) (H₁ := H) (H₂ := K)).injective
  refine ⟨fun hh ↦ ?_, fun hh ↦ .of_injective_prod (CommHopfAlgCat.includeLeft H K)
    (CommHopfAlgCat.includeRight H K) hinj hh.1 hh.2⟩
  simp only [hasShimuraAdjointHodgeTypes_iff, Submodule.eq_bot_iff] at hh ⊢
  -- A pair of vectors of type `(p,q)` for the components comes from one for the product.
  have key (p q : ℤ) (hpq : p + q ≠ 0 ∨ p < -1 ∨ 1 < p)
      (x : ℂ ⊗[ℝ] (Module.Dual ℝ (Bialgebra.CotangentSpace ℝ H) ×
        Module.Dual ℝ (Bialgebra.CotangentSpace ℝ K)))
      (h₁ : (LinearMap.fst ℝ _ _).baseChange ℂ x ∈
        adjointHodgeComponent (CommHopfAlgCat.includeLeft H K ≫ h) p q)
      (h₂ : (LinearMap.snd ℝ _ _).baseChange ℂ x ∈
        adjointHodgeComponent (CommHopfAlgCat.includeRight H K ≫ h) p q) : x = 0 := by
    have hl : (Derivation.dualCotangentMap (CommHopfAlgCat.includeLeft H K).hom) ∘ₗ
        e.symm.toLinearMap = LinearMap.fst ℝ _ _ := LinearMap.ext fun y ↦
      congrArg Prod.fst ((he (e.symm y)).symm.trans (e.apply_symm_apply y))
    have hr : (Derivation.dualCotangentMap (CommHopfAlgCat.includeRight H K).hom) ∘ₗ
        e.symm.toLinearMap = LinearMap.snd ℝ _ _ := LinearMap.ext fun y ↦
      congrArg Prod.snd ((he (e.symm y)).symm.trans (e.apply_symm_apply y))
    rw [← hl, LinearMap.baseChange_comp, LinearMap.comp_apply] at h₁
    rw [← hr, LinearMap.baseChange_comp, LinearMap.comp_apply] at h₂
    have h0 := hh p q hpq _
      ((mem_adjointHodgeComponent_iff_of_injective_prod (CommHopfAlgCat.includeLeft H K)
        (CommHopfAlgCat.includeRight H K) hinj h).mpr ⟨h₁, h₂⟩)
    exact (e.symm.baseChange ℝ ℂ _ _).map_eq_zero_iff.mp h0
  constructor
  · intro p q hpq w hw
    have h0 := key p q hpq ((LinearMap.inl ℝ _ _).baseChange ℂ w)
      (by rwa [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.fst_comp_inl,
        LinearMap.baseChange_id])
      (by simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.snd_comp_inl])
    simpa [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.fst_comp_inl] using
      congrArg ((LinearMap.fst ℝ _ _).baseChange ℂ) h0
  · intro p q hpq w hw
    have h0 := key p q hpq ((LinearMap.inr ℝ _ _).baseChange ℂ w)
      (by simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.fst_comp_inr])
      (by rwa [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.snd_comp_inr,
        LinearMap.baseChange_id])
    simpa [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.snd_comp_inr] using
      congrArg ((LinearMap.snd ℝ _ _).baseChange ℂ) h0

end TensorProduct

end TauCeti.DeligneTorus
