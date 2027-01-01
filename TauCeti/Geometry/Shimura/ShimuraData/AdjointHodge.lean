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
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Product.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant
import TauCeti.Algebra.Lie.Basic
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Shimura axiom SV1

Shimura axiom SV1 requires the adjoint Hodge components of a Deligne torus homomorphism
to vanish outside `{(-1, 1), (0, 0), (1, -1)}`. This condition is invariant under real
conjugation, passes to quotient groups, can be checked after a closed immersion, gives a Hodge
decomposition of weight zero and holds for commutative targets. A homomorphism to a product
satisfies it exactly when both components do.

Under SV1 the only component `𝔤^{p,q}` with a given first index `p` is `𝔤^{p,-p}`, so the steps
`Fᵃ` of the resulting Hodge structure on the complexified Lie algebra are the sums of the components
`𝔤^{p,q}` with `a ≤ p`. The step `F⁰` is the sum of the components of types `(0, 0)` and `(1, -1)`,
and `F¹` is the component of type `(1, -1)`. The step `F⁰` is closed under the Lie bracket, its real
elements are those centralizing the homomorphism, and every element of the complexified Lie algebra
is congruent to a real one modulo it.

## Main declarations

* `TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes`: Shimura's axiom SV1.
* `TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes.hodgeStructure`: the real Hodge structure of
  weight zero on the Lie algebra.
* `TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes.lie_mem_F`: the bracket maps `F^p × F^q` into
  `F^(p + q)`.

See J. S. Milne, *Introduction to Shimura varieties*, Definition 5.5.
-/

public section

open CategoryTheory
open scoped TensorProduct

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

/-- If a Deligne torus homomorphism satisfies SV1 after a closed immersion, that is, after a
homomorphism with surjective coordinate map `f`, then it satisfies SV1 itself. -/
theorem HasShimuraAdjointHodgeTypes.of_surjective {K : CommHopfAlgCat ℝ}
    [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)] {h : H ⟶ CommHopfAlgCat.of ℝ S}
    (f : K ⟶ H) (hf : Function.Surjective f.hom) (hh : HasShimuraAdjointHodgeTypes (f ≫ h)) :
    HasShimuraAdjointHodgeTypes h :=
  .of_injective_prod f f (fun _ _ hxy ↦
    f.hom.dualCotangentMap_injective_of_surjective hf (Prod.ext_iff.1 hxy).1) hh hh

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

namespace HasShimuraAdjointHodgeTypes

variable {h : H ⟶ CommHopfAlgCat.of ℝ S}

/-- Under SV1 the components of types `(-1, 1)`, `(0, 0)` and `(1, -1)` span `𝔤_ℂ`. -/
theorem sup_eq_top (hh : HasShimuraAdjointHodgeTypes h) :
    adjointHodgeComponent h (-1) 1 ⊔ adjointHodgeComponent h 0 0 ⊔ adjointHodgeComponent h 1 (-1) =
      ⊤ := by
  rw [eq_top_iff, ← hh.isHodgeDecomposition.iSup_eq_top]
  refine iSup_le fun p ↦ ?_
  by_cases hp : p < -1 ∨ 1 < p
  · rw [(hasShimuraAdjointHodgeTypes_iff h).1 hh p (-p) (.inr hp)]
    exact bot_le
  · obtain rfl | rfl | rfl : p = -1 ∨ p = 0 ∨ p = 1 := by omega
    exacts [le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right]

/-- The real Hodge structure of weight zero on `𝔤` given by the adjoint Hodge components. -/
noncomputable def hodgeStructure (hh : HasShimuraAdjointHodgeTypes h) :
    Hodge.HodgeStructureOn (ℂ ⊗[ℝ] 𝔤) (Hodge.complexificationConjugation 𝔤) 0 :=
  .ofDecomposition hh.isHodgeDecomposition

/-- The pieces of the Hodge structure on `𝔤` are the adjoint Hodge components. -/
@[simp]
theorem hodgeStructure_piece (hh : HasShimuraAdjointHodgeTypes h) (p : ℤ) :
    hh.hodgeStructure.piece p = adjointHodgeComponent h p (-p) :=
  Hodge.HodgeStructureOn.ofDecomposition_piece _ p

/-- The step `F^p` of the Hodge structure on `𝔤` is the sum of the adjoint Hodge components of types
`(q, -q)` with `p ≤ q`. -/
@[simp]
theorem hodgeStructure_F (hh : HasShimuraAdjointHodgeTypes h) (p : ℤ) :
    hh.hodgeStructure.F p = ⨆ q, ⨆ (_ : p ≤ q), adjointHodgeComponent h q (-q) :=
  Hodge.HodgeStructureOn.ofDecomposition_F _ p

/-- Under SV1, `F⁰` is the sum of the components of types `(0, 0)` and `(1, -1)`. -/
theorem hodgeStructure_F_zero (hh : HasShimuraAdjointHodgeTypes h) :
    hh.hodgeStructure.F 0 = adjointHodgeComponent h 0 0 ⊔ adjointHodgeComponent h 1 (-1) := by
  rw [hodgeStructure_F]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_)
    (sup_le (le_iSup₂_of_le 0 le_rfl le_rfl) (le_iSup₂_of_le 1 zero_le_one le_rfl))
  by_cases hp1 : 1 < p
  · rw [(hasShimuraAdjointHodgeTypes_iff h).1 hh p (-p) (.inr (.inr hp1))]
    exact bot_le
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    exacts [le_sup_left, le_sup_right]

/-- Under SV1, `F¹` is the component of type `(1, -1)`. -/
theorem hodgeStructure_F_one (hh : HasShimuraAdjointHodgeTypes h) :
    hh.hodgeStructure.F 1 = adjointHodgeComponent h 1 (-1) := by
  rw [hodgeStructure_F]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (le_iSup₂_of_le 1 le_rfl le_rfl)
  obtain rfl | hp1 := hp.eq_or_lt
  · exact le_rfl
  · rw [(hasShimuraAdjointHodgeTypes_iff h).1 hh p (-p) (.inr (.inr hp1))]
    exact bot_le

/-- Under SV1 the only nonzero adjoint Hodge component with first index `p` is the one of type
`(p, -p)`. -/
theorem iSup_adjointHodgeComponent (hh : HasShimuraAdjointHodgeTypes h) (p : ℤ) :
    ⨆ q, adjointHodgeComponent h p q = adjointHodgeComponent h p (-p) := by
  refine le_antisymm (iSup_le fun q ↦ ?_) (le_iSup_of_le (-p) le_rfl)
  obtain rfl | hpq := eq_or_ne q (-p)
  · exact le_rfl
  · rw [(hasShimuraAdjointHodgeTypes_iff h).1 hh p q (.inl fun h ↦ hpq (by omega))]
    exact bot_le

/-- Under SV1 the sum of the adjoint Hodge components `𝔤^{p,q}` with `a ≤ p` is the step `Fᵃ` of the
Hodge structure on `𝔤`. -/
theorem biSup_iSup_adjointHodgeComponent (hh : HasShimuraAdjointHodgeTypes h) (a : ℤ) :
    ⨆ p ≥ a, ⨆ q, adjointHodgeComponent h p q = hh.hodgeStructure.F a := by
  simp only [hh.iSup_adjointHodgeComponent, hodgeStructure_F, ge_iff_le]

/-- Under SV1 the component of type `(-1, 1)` is a complement of `F⁰`. -/
theorem isCompl_adjointHodgeComponent_F_zero (hh : HasShimuraAdjointHodgeTypes h) :
    IsCompl (adjointHodgeComponent h (-1) 1) (hh.hodgeStructure.F 0) := by
  refine ⟨?_, codisjoint_iff.2 ?_⟩
  · simpa using hh.hodgeStructure.disjoint_piece_F_of_lt (show (-1 : ℤ) < 0 by decide)
  · rw [hodgeStructure_F_zero, ← sup_assoc, hh.sup_eq_top]

/-- The Hodge filtration on `𝔤_ℂ` is compatible with the Lie bracket: `[F^p, F^q] ⊆ F^(p + q)`. In
particular `F⁰` is a subalgebra. -/
theorem lie_mem_F (hh : HasShimuraAdjointHodgeTypes h) {p q : ℤ} {v w : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ hh.hodgeStructure.F p) (hw : w ∈ hh.hodgeStructure.F q) :
    ⁅v, w⁆ ∈ hh.hodgeStructure.F (p + q) := by
  rw [hodgeStructure_F, iSup_subtype'] at hv hw
  refine lie_mem_of_mem_iSup _ _ _ (fun r s x hx y hy ↦ ?_) hv hw
  have hxy := lie_mem_adjointHodgeComponent hx hy
  rw [← neg_add] at hxy
  rw [hodgeStructure_F]
  exact Submodule.mem_iSup_of_mem _
    (Submodule.mem_iSup_of_mem (add_le_add r.property s.property) hxy)

/-- Under SV1 the component of type `(-1, 1)` is an abelian subalgebra. -/
theorem lie_eq_zero_of_mem_adjointHodgeComponent_neg_one_one
    (hh : HasShimuraAdjointHodgeTypes h) {v w : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h (-1) 1) (hw : w ∈ adjointHodgeComponent h (-1) 1) :
    ⁅v, w⁆ = 0 := by
  simpa [(hasShimuraAdjointHodgeTypes_iff h).1 hh] using lie_mem_adjointHodgeComponent hv hw

/-- The real elements of `F⁰` are those of the centralizing subalgebra. -/
theorem one_tmul_mem_F_zero_iff (hh : HasShimuraAdjointHodgeTypes h) {X : 𝔤} :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ hh.hodgeStructure.F 0 ↔ X ∈ centralizerLieSubalgebra h := by
  have hX := hh.hodgeStructure.mem_piece_iff_of_conj_eq 0 (x := (1 : ℂ) ⊗ₜ[ℝ] X) (by simp)
  rw [hodgeStructure_piece, neg_zero, sub_zero, and_self] at hX
  rw [mem_centralizerLieSubalgebra_iff_one_tmul_mem, hX]

/-- Under SV1 every element of `𝔤_ℂ` is congruent to a real one modulo `F⁰`. -/
theorem exists_one_tmul_sub_mem_F_zero (hh : HasShimuraAdjointHodgeTypes h) (u : ℂ ⊗[ℝ] 𝔤) :
    ∃ X : 𝔤, (1 : ℂ) ⊗ₜ[ℝ] X - u ∈ hh.hodgeStructure.F 0 := by
  obtain ⟨x, hx, hxu⟩ := hh.hodgeStructure.exists_conj_eq_sub_mem_F (p := 0) (by decide) u
  obtain ⟨X, rfl⟩ := (tmulConj_eq_self_iff 𝔤 x).1
    (by rwa [Hodge.complexificationConjugation_toEquiv_apply] at hx)
  exact ⟨X, hxu⟩

end HasShimuraAdjointHodgeTypes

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
  · exact Bialgebra.TensorProduct.includeLeft_injective
  · exact Bialgebra.TensorProduct.includeRight_injective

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
