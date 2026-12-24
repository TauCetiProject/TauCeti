/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Product
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Shimura axiom SV1

Shimura axiom SV1 requires the adjoint Hodge components of a Deligne torus homomorphism
to vanish outside `{(-1, 1), (0, 0), (1, -1)}`. This condition is invariant under real
conjugation, passes to quotient groups, gives a Hodge decomposition of weight zero and holds for
commutative targets. A homomorphism to a product satisfies it exactly when both components do.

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
  have hv₁ := baseChange_dualCotangentMap_mem_adjointHodgeComponent f₁ h hv
  have hv₂ := baseChange_dualCotangentMap_mem_adjointHodgeComponent f₂ h hv
  rw [h₁ p q hpq, Submodule.mem_bot] at hv₁
  rw [h₂ p q hpq, Submodule.mem_bot] at hv₂
  rw [LinearMap.baseChange_eq_lTensor] at hv₁ hv₂
  -- The complexified differentials are still jointly injective, and both images of `v` vanish.
  exact (map_eq_zero_iff _ ((TensorProduct.prod_lTensor_injective_iff _ _).mpr
    (Module.Flat.lTensor_preserves_injective_linearMap _ hf))).mp (Prod.ext hv₁ hv₂)

/-- Shimura axiom SV1 passes to the composite with a schematically dominant homomorphism, that
is, one with injective coordinate map `f`: its differential is surjective in characteristic zero.
In particular SV1 passes to quotient groups. -/
theorem HasShimuraAdjointHodgeTypes.comp_of_injective {K : CommHopfAlgCat ℝ}
    [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)] {h : H ⟶ CommHopfAlgCat.of ℝ S}
    (hh : HasShimuraAdjointHodgeTypes h) (f : K ⟶ H) (hf : Function.Injective f.hom) :
    HasShimuraAdjointHodgeTypes (f ≫ h) := by
  rw [hasShimuraAdjointHodgeTypes_iff] at hh ⊢
  intro p q hpq
  rw [← map_baseChange_dualCotangentMap_adjointHodgeComponent f
    (f.dualCotangentMap_surjective_of_injective hf) h, hh p q hpq,
    Submodule.map_bot]

/-- Shimura axiom SV1 is invariant under isomorphisms of the target group. -/
@[simp]
theorem HasShimuraAdjointHodgeTypes.iso_hom_comp_iff {K : CommHopfAlgCat ℝ}
    [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)] (e : K ≅ H)
    {h : H ⟶ CommHopfAlgCat.of ℝ S} :
    HasShimuraAdjointHodgeTypes (e.hom ≫ h) ↔ HasShimuraAdjointHodgeTypes h := by
  refine ⟨fun hh ↦ ?_, fun hh ↦
    hh.comp_of_injective e.hom (ConcreteCategory.bijective_of_isIso e.hom).injective⟩
  simpa only [Iso.inv_hom_id_assoc] using
    hh.comp_of_injective e.inv (ConcreteCategory.bijective_of_isIso e.inv).injective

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
  refine ⟨fun hh ↦ ⟨hh.comp_of_injective _ ?_, hh.comp_of_injective _ ?_⟩, fun hh ↦
    .of_injective_prod (CommHopfAlgCat.includeLeft H K) (CommHopfAlgCat.includeRight H K)
      Derivation.dualCotangentMap_includeLeft_prod_includeRight_bijective.injective hh.1 hh.2⟩
  · exact Function.LeftInverse.injective (g := Bialgebra.TensorProduct.projectLeft) fun x ↦ by simp
  · exact Function.LeftInverse.injective (g := Bialgebra.TensorProduct.projectRight) fun x ↦ by simp

/-- SV1 for a homomorphism to the real extension of a product of rational groups can be checked on
the two components. -/
theorem hasShimuraAdjointHodgeTypes_baseChange_tensorProduct_iff
    {A B : CommHopfAlgCat.{0} ℚ}
    [Module.Finite ℚ (Bialgebra.CotangentSpace ℚ A)]
    [Module.Finite ℚ (Bialgebra.CotangentSpace ℚ B)]
    {h : CommHopfAlgCat.baseChange (K := ℝ) (CommHopfAlgCat.of ℚ (A ⊗[ℚ] B)) ⟶
      CommHopfAlgCat.of ℝ S} :
    HasShimuraAdjointHodgeTypes h ↔
      HasShimuraAdjointHodgeTypes
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A B) ≫ h) ∧
        HasShimuraAdjointHodgeTypes
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A B) ≫ h) := by
  rw [← HasShimuraAdjointHodgeTypes.iso_hom_comp_iff
      (CommHopfAlgCat.baseChangeTensorProductIso ℝ A B).symm,
    hasShimuraAdjointHodgeTypes_tensorProduct_iff, Iso.symm_hom,
    CommHopfAlgCat.includeLeft_comp_baseChangeTensorProductIso_inv_assoc,
    CommHopfAlgCat.includeRight_comp_baseChangeTensorProductIso_inv_assoc]

end TensorProduct

end TauCeti.DeligneTorus
