/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.HomologyImage
public import TauCeti.LowDimTopology.Bordered.Grading.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.BarResolution
public import TauCeti.LowDimTopology.Bordered.TypeA.BarTensor

/-!
# The graded comparison of the box and bar tensor products

Let `A` be a differential algebra graded by a group `G`, with a differential of central degree `l`
(`λ⁻¹` in the bordered algebras of Lipshitz, Ozsváth and Thurston). Let `M` be a strictly unital
type `A` module graded by a `G`-set `S`, and `N` a bounded type `D` structure graded by a `G`-set
`T`. The homology of the box tensor product `M ⊠ N` is that of the bar tensor product
`B M ⊗_A (A ⊠ N)`, by `TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor`. Both sides are
graded by the balanced product `S ×_G T`:

* a row vector of `M ⊠ N`, standing for `∑ x, φ x ⊗ x`, by `TauCeti.boxGradedPart`;
* `B M` by `S` (`TauCeti.UngradedAInfinityRightModule.normalizedBarGradedPart`), `A ⊠ N` by `T`
  (`TauCeti.TypeDStructure.inducedGradedPart`) and their tensor product by
  `TauCeti.BalancedTensorProduct.gradedPart`.

This file proves that the comparison respects these gradings. The comparison map
`M ⊠ N → B M ⊗_A (A ⊠ N)` preserves degrees, and the isomorphism of homologies carries the classes
of cycles of degree `u` onto the classes of cycles of degree `u`, for every `u ∈ S ×_G T`
(`TauCeti.TypeDStructure.map_homologyImage_typeABoxTensorHomologyEquivBarTensor`). The second
statement does not follow from the first alone: it uses that the homotopy inverse, induced by the
augmentation `B M → M`, preserves degrees too.

The same argument shows that a homotopy equivalence of type `A` modules given by morphisms
homogeneous of degrees `c` and `c⁻¹` shifts the degrees of the box tensor homologies by `c`
(`TauCeti.TypeDStructure.map_homologyImage_typeABoxTensorHomologyEquivOfHomOfIsBounded`).

The gradings are families of submodules, which are not assumed to be independent or to span.

## Main results

* `TauCeti.TypeDStructure.barTensorDifferential_mem_gradedPart`: the differential of the bar tensor
  product has degree `l`.
* `TauCeti.TypeDStructure.typeABoxTensorToBarTensor_mem_gradedPart`: the comparison map preserves
  degrees.
* `TauCeti.TypeDStructure.map_homologyImage_typeABoxTensorHomologyEquivOfHomOfIsBounded`: graded
  homotopy invariance of the box tensor homology in the type `A` module.
* `TauCeti.TypeDStructure.map_homologyImage_typeABoxTensorHomologyEquivBarTensor`: the comparison of
  homologies identifies the graded parts.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the box tensor product as a model of the derived tensor product, and §2.5 for the
  gradings by `G`-sets).
-/

public section

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] {d : A →ₗ[R] A} {K : Type*} {ι : K → A} {X : Type*} [Fintype X]
  {N : TypeDStructure d ι X} {Mm : UngradedAInfinityRightModule d M}
  {G : Type*} [Group G] {S T : Type*} [MulAction G S] [MulAction G T]
  {Ag : G → Submodule R A} {Mg : S → Submodule R M} {l : Subgroup.center G} {gr : X → T}

/-! ### The identification with the tensor product over `A` -/

section Differential

variable {P : Type*} [AddCommGroup P] [Module R P] [Module Aᵐᵒᵖ P] [SMulCommClass R Aᵐᵒᵖ P]
  [IsScalarTower R Aᵐᵒᵖ P] {dP : P →ₗ[R] P} (hP : IsUngradedDGRightModule d dP)

/-- **The identification `P ⊠ N ≃ P ⊗_A (A ⊠ N)` for a differential module matches the graded
parts.** Let the right action of `A` on `P` be graded and let the idempotents have degree `1`. Then
the image of a row vector `φ` has degree `u ∈ S ×_G T` exactly when `φ` does. -/
theorem typeABoxTensorEquivBalancedTensor_mem_gradedPart_iff
    (hidem : ∀ k, IsIdempotentElem (ι k)) (hι : ∀ k, ι k ∈ Ag 1) {Pg : S → Submodule R P}
    (hPg : ∀ {s : S} {g : G} {p : P} {a : A}, p ∈ Pg s → a ∈ Ag g →
      MulOpposite.op a • p ∈ Pg (g⁻¹ • s))
    {u : BalancedProduct G S T} {φ : N.typeABoxTensor hP.toUngradedAInfinityRightModule} :
    N.typeABoxTensorEquivBalancedTensor hP hidem φ ∈
        BalancedTensorProduct.gradedPart A Pg (N.inducedGradedPart Ag gr) u ↔
      (φ : X → P) ∈ boxGradedPart Pg gr u := by
  -- The inverse of the identification is `balancedTensorEquiv` on underlying row vectors.
  have h (z : BalancedTensorProduct R A P N.inducedModule) :
      ((N.typeABoxTensorEquivBalancedTensor hP hidem).symm z : X → P) =
        balancedTensorEquiv N P hidem z := by
    induction z using BalancedTensorProduct.induction_on with
    | ht p ψ => rw [coe_typeABoxTensorEquivBalancedTensor_symm_tmul, coe_balancedTensorEquiv_tmul]
    | ha z z' hz hz' => rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, hz, hz']
  rw [← balancedTensorEquiv_mem_boxGradedPart_iff hidem hι hPg, ← h, LinearEquiv.symm_apply_apply]

end Differential

/-! ### The bar tensor product -/

variable (hd : IsUngradedDGAlgebra d) (hidem : ∀ k, IsIdempotentElem (ι k))
  (hι : ∀ k, d (ι k) = 0)

/-- The differential of the bar tensor product is the tensor differential `D ⊗ 1 + 1 ⊗ ∂`. -/
private theorem barTensorDifferential_eq :
    N.barTensorDifferential Mm hd hι = BalancedTensorProduct.ungradedDifferential
      (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd).map_smul
      (inducedDifferential_smul hd hι) := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using BalancedTensorProduct.induction_on with
  | ht x ψ => rw [barTensorDifferential_tmul, BalancedTensorProduct.ungradedDifferential_tmul]
  | ha z z' hz hz' => rw [map_add, map_add, hz, hz']

/-- **The differential of the bar tensor product has degree `l`**: it maps the part of degree
`u ∈ S ×_G T` into that of degree `l • u`. -/
theorem barTensorDifferential_mem_gradedPart (hMg : Mm.IsGraded Ag Mg l)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hdl : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g))
    (hNg : N.coeff ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T}
    {z : BalancedTensorProduct R A (Mm.NormalizedBarCarrier ι) N.inducedModule}
    (hz : z ∈ BalancedTensorProduct.gradedPart A (Mm.normalizedBarGradedPart ι Ag Mg l)
      (N.inducedGradedPart Ag gr) u) :
    N.barTensorDifferential Mm hd hι z ∈ BalancedTensorProduct.gradedPart A
      (Mm.normalizedBarGradedPart ι Ag Mg l) (N.inducedGradedPart Ag gr) (l • u) := by
  rw [barTensorDifferential_eq]
  exact BalancedTensorProduct.ungradedDifferential_mem_gradedPart
    (Mg := Mm.normalizedBarGradedPart ι Ag Mg l) (Ng := N.inducedGradedPart Ag gr) _ _
    (hMg.normalizedBarDifferential_mem_normalizedBarGradedPart hd hA hdl)
    (inducedDifferential_mem_inducedGradedPart (Ag := Ag) hd hι hA hdl hNg) hz

variable [DecidableEq X] (hMm : Mm.IsStrictlyUnital ι) (hN : N.IsBounded)

/-- The comparison map is the map induced by the section `M → B M`, followed by the identification
of `B M ⊠ N` with `B M ⊗_A (A ⊠ N)`. -/
private theorem typeABoxTensorToBarTensor_eq_comp :
    N.typeABoxTensorToBarTensor hd hidem hι hMm =
      (N.typeABoxTensorEquivBalancedTensor
          (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd) hidem).toLinearMap ∘ₗ
        N.typeABoxTensorMapOfHom hMm (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι
          (Mm.isStrictlyUnital_normalizedBarSection hd) :=
  LinearMap.ext fun φ ↦ by
    rw [typeABoxTensorToBarTensor_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      typeABoxTensorEquivBalancedTensor_apply, coe_typeABoxTensorMapOfHom_apply]

/-- **The comparison map `M ⊠ N → B M ⊗_A (A ⊠ N)` preserves degrees** in `S ×_G T`, when `1` and
the idempotents of `A` have degree `1`. -/
theorem typeABoxTensorToBarTensor_mem_gradedPart
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (h₁ : (1 : A) ∈ Ag 1) (hιg : ∀ k, ι k ∈ Ag 1)
    (hNg : N.coeff ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T}
    {φ : N.typeABoxTensor Mm} (hφ : (φ : X → M) ∈ boxGradedPart Mg gr u) :
    N.typeABoxTensorToBarTensor hd hidem hι hMm φ ∈ BalancedTensorProduct.gradedPart A
      (Mm.normalizedBarGradedPart ι Ag Mg l) (N.inducedGradedPart Ag gr) u := by
  rw [typeABoxTensorToBarTensor_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    typeABoxTensorEquivBalancedTensor_mem_gradedPart_iff _ hidem hιg
      (UngradedAInfinityRightModule.op_smul_mem_normalizedBarGradedPart hA),
    coe_typeABoxTensorMapOfHom_apply]
  simpa only [one_smul] using typeABoxMapOfHom_mem_boxGradedPart (c := 1)
    (UngradedAInfinityRightModule.isHomogeneous_normalizedBarSection hd h₁) hNg hφ

/-! ### The comparison on homology -/

/-- The map of box tensor products over the idempotents induced by a homogeneous morphism of central
degree `c` carries the part of degree `u` into that of degree `c • u`. -/
private theorem submoduleOf_le_comap_typeABoxTensorMapOfHom {M' : Type*} [AddCommGroup M']
    [Module R M'] {Mg' : S → Submodule R M'} {Mm' : UngradedAInfinityRightModule d M'}
    (hMm' : Mm'.IsStrictlyUnital ι) {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) {c : Subgroup.center G} (hfg : f.IsHomogeneous Ag Mg Mg' l c)
    (hNg : N.coeff ∈ homogeneousMatrices Ag gr gr l) (u : BalancedProduct G S T) :
    (boxGradedPart Mg gr u).submoduleOf (N.typeABoxTensor Mm) ≤
      ((boxGradedPart Mg' gr (c • u)).submoduleOf (N.typeABoxTensor Mm')).comap
        (N.typeABoxTensorMapOfHom hMm hMm' hι hf) := fun φ hφ ↦ by
  rw [Submodule.mem_comap, Submodule.mem_submoduleOf, coe_typeABoxTensorMapOfHom_apply]
  exact typeABoxMapOfHom_mem_boxGradedPart hfg hNg (Submodule.mem_submoduleOf.1 hφ)

/-- **Graded homotopy invariance of the box tensor homology in the type `A` module.** Let `f` and
`g` be mutually inverse homotopy equivalences of type `A` modules graded by the same `G`-set,
homogeneous of central degrees `c` and `c⁻¹`, and let `N` be a bounded type `D` structure with
structure map of degree `l`. Then the isomorphism of box tensor homologies induced by `f` carries
the classes of the cycles of degree `u` onto the classes of the cycles of degree `c • u`. -/
theorem map_homologyImage_typeABoxTensorHomologyEquivOfHomOfIsBounded {M' : Type*}
    [AddCommGroup M'] [Module R M'] {Mg' : S → Submodule R M'}
    {Mm' : UngradedAInfinityRightModule d M'} (hMm' : Mm'.IsStrictlyUnital ι)
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (hf : f.IsStrictlyUnital ι) (hg : g.IsStrictlyUnital ι)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    {H' : UngradedAInfinityRightModuleHom.Homotopy (f.comp g)
      (UngradedAInfinityRightModuleHom.id Mm')} (hH' : H'.IsStrictlyUnital ι)
    {c : Subgroup.center G} (hfg : f.IsHomogeneous Ag Mg Mg' l c)
    (hgg : g.IsHomogeneous Ag Mg' Mg l (c⁻¹ : Subgroup.center G))
    (hNg : N.coeff ∈ homogeneousMatrices Ag gr gr l) (u : BalancedProduct G S T) :
    (LinearMap.homologyImage _
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN)
        ((boxGradedPart Mg gr u).submoduleOf (N.typeABoxTensor Mm))).map
      (N.typeABoxTensorHomologyEquivOfHomOfIsBounded hMm hMm' hι hN hf hg hH hH').toLinearMap =
      LinearMap.homologyImage _
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm' hι hN)
        ((boxGradedPart Mg' gr (c • u)).submoduleOf (N.typeABoxTensor Mm')) := by
  set E := N.typeABoxTensorHomologyEquivOfHomOfIsBounded hMm hMm' hι hN hf hg hH hH'
  have hE : E.toLinearMap = LinearMap.homologyMap (N.typeABoxTensorMapOfHom hMm hMm' hι hf) _ _
      (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm hMm' hι hN hf) :=
    DFunLike.coe_injective (coe_typeABoxTensorHomologyEquivOfHomOfIsBounded ..)
  rw [hE]
  refine LinearMap.map_homologyMap_homologyImage_eq
    (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm' hMm hι hN hg)
    (fun x ↦ ?_) (submoduleOf_le_comap_typeABoxTensorMapOfHom hι hMm hMm' hf hfg hNg u) ?_
  · rw [← coe_typeABoxTensorHomologyEquivOfHomOfIsBounded hMm hMm' hι hN hf hg hH hH',
      ← coe_typeABoxTensorHomologyEquivOfHomOfIsBounded_symm hMm hMm' hι hN hf hg hH hH']
    exact LinearEquiv.apply_symm_apply _ x
  · simpa only [inv_smul_smul] using
      submoduleOf_le_comap_typeABoxTensorMapOfHom hι hMm' hMm hg hgg hNg (c • u)

/-- **The box tensor product computes the bar tensor product as a graded module.** Let `A` be graded
by a group `G`, with a differential of central degree `l` and with `1` and the idempotents in
degree `1`, let `M` be a strictly unital type `A` module graded by the `G`-set `S`, and let `N` be a
bounded type `D` structure graded by the `G`-set `T`. Then the isomorphism
`H(M ⊠ N) ≅ H(B M ⊗_A (A ⊠ N))` of
`TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor` carries the classes of the cycles of
degree `u` onto the classes of the cycles of degree `u`, for every `u ∈ S ×_G T`. -/
theorem map_homologyImage_typeABoxTensorHomologyEquivBarTensor
    (hu : Mm.IsStrictlyUnital fun _ : Unit ↦ (1 : A)) (hone : ∀ m, Mm.act 1 (fun _ ↦ 1) m = m)
    (hMg : Mm.IsGraded Ag Mg l)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (h₁ : (1 : A) ∈ Ag 1) (hιg : ∀ k, ι k ∈ Ag 1)
    (hNg : N.coeff ∈ homogeneousMatrices Ag gr gr l) (u : BalancedProduct G S T) :
    (LinearMap.homologyImage _
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN)
        ((boxGradedPart Mg gr u).submoduleOf (N.typeABoxTensor Mm))).map
      (N.typeABoxTensorHomologyEquivBarTensor hd hidem hι hMm hN hu hone).toLinearMap =
      LinearMap.homologyImage _ (barTensorDifferential_comp_self hd hι)
        (BalancedTensorProduct.gradedPart A (Mm.normalizedBarGradedPart ι Ag Mg l)
          (N.inducedGradedPart Ag gr) u) := by
  have hB := Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd
  -- The comparison is the isomorphism induced by the homotopy equivalence `M → B M`, followed by
  -- the one induced by the identification `B M ⊠ N ≃ B M ⊗_A (A ⊠ N)`.
  let E₁ := N.typeABoxTensorHomologyEquivOfHomOfIsBounded hMm
    (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι hN
    (Mm.isStrictlyUnital_normalizedBarSection hd)
    (UngradedAInfinityRightModule.isStrictlyUnital_normalizedBarAugmentation hd hMm)
    (H := .ofEq (UngradedAInfinityRightModule.normalizedBarAugmentation_comp_normalizedBarSection
      hd hMm hu hone))
    (UngradedAInfinityRightModuleHom.Homotopy.isStrictlyUnital_iff.mpr fun _ _ _ _ _ ↦ by simp)
    (H' := UngradedAInfinityRightModule.normalizedBarHomotopy hd hMm)
    (UngradedAInfinityRightModule.isStrictlyUnital_normalizedBarHomotopy hd hMm)
  let e := N.typeABoxTensorEquivBalancedTensor hB hidem
  have he := typeABoxTensorEquivBalancedTensor_comp_typeABoxTensorDifferential (N := N) hB hd
    hidem hι
  rw [← barTensorDifferential_eq (Mm := Mm) hd hι] at he
  have hE : (N.typeABoxTensorHomologyEquivBarTensor hd hidem hι hMm hN hu hone).toLinearMap =
      LinearMap.homologyMap e.toLinearMap _ _ he ∘ₗ E₁.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [E₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_typeABoxTensorHomologyEquivBarTensor, coe_typeABoxTensorHomologyEquivOfHomOfIsBounded,
      LinearMap.homologyMap_mk, typeABoxTensorToBarTensor_eq_comp, e]
  rw [hE, Submodule.map_comp, map_homologyImage_typeABoxTensorHomologyEquivOfHomOfIsBounded hι hMm
    hN (c := 1) _ _ _ _ _ (UngradedAInfinityRightModule.isHomogeneous_normalizedBarSection hd h₁)
    (by simpa using hMg.isHomogeneous_normalizedBarAugmentation hd hMm) hNg u, one_smul]
  have hP {φ : N.typeABoxTensor (Mm.normalizedBarResolution ι hd)} :=
    typeABoxTensorEquivBalancedTensor_mem_gradedPart_iff (N := N) (gr := gr) (u := u) (φ := φ) hB
      hidem hιg (Pg := Mm.normalizedBarGradedPart ι Ag Mg l)
      (UngradedAInfinityRightModule.op_smul_mem_normalizedBarGradedPart hA)
  refine LinearMap.map_homologyMap_homologyImage_eq (e.symm_comp_eq_comp_symm_iff.2 he)
    (fun x ↦ ?_) (fun φ hφ ↦ hP.2 hφ) fun z hz ↦ hP.1 ?_
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp
  · rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact hz

end TypeDStructure

end TauCeti
