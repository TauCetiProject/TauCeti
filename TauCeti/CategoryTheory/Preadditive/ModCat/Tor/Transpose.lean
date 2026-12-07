/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Transpose
public import TauCeti.CategoryTheory.Preadditive.ModCat.Stable.Transpose
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Projective
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction

/-!
# `Tor` of the Auslander–Bridger transpose

For a morphism `f : P₁ ⟶ P₀` between finitely generated projective left modules over a
preadditive category `C` that is essentially small in its hom universe, this file proves the
Auslander–Bridger formula

  `stable Hom(coker f, N) ≃ Tor₁(Tr f, N)`,

naturally in the left module `N` (`TauCeti.ModCat.stableHomAddEquivTorTranspose` and
`TauCeti.ModCat.stableHomAddEquivTorTranspose_naturality`), where `Tr f` is the Auslander–Bridger
transpose `TauCeti.ModCat.transpose`. Here the stable Hom group is the group of morphisms in the
projective stable category of `ModCat C`, that is, morphisms modulo those factoring through a
projective module. Consequently, a finitely presented module `X = coker f` with
`Tor₁(Tr f, X) = 0` is projective (`TauCeti.ModCat.projective_of_isZero_tor_transpose`): its stable
endomorphism group vanishes, so `𝟙 X` factors through a projective.

The formula is also natural in the finitely presented module. A morphism of presentations
`a : g ⟶ f` induces maps `coker g ⟶ coker f` and `Tr f ⟶ Tr g` (`TauCeti.ModCat.transposeMap`),
and the two sides of the formula correspond along them
(`TauCeti.ModCat.stableHomAddEquivTorTranspose_naturality_presentation`). Every stable map
`u : coker g ⟶ coker f` lifts to a morphism of presentations, and the induced map
`Tor₁(Tr f, N) ⟶ Tor₁(Tr g, N)` (`TauCeti.ModCat.torTransposeMap`) does not depend on the lift:
two lifts differ by a morphism vanishing in the stable category of finitely presented modules,
whose transpose then factors through a finitely generated projective right module, on which
`Tor₁(-, N)` vanishes. So precomposition with `u` corresponds to `torTransposeMap u N`
(`TauCeti.ModCat.stableHomAddEquivTorTranspose_naturality_left`), and
`TauCeti.ModCat.exists_stableHomEquivTorTranspose` records the formula with both naturalities.

## Proof

Following Krause, choose a short exact sequence `0 ⟶ K ⟶ P ⟶ N ⟶ 0` with `P` projective, and write
`H(M) = coker(Hom(P₀, M) ⟶ Hom(P₁, M))`. The snake lemma for the three exact rows
`0 ⟶ Hom(coker f, M) ⟶ Hom(P₀, M) ⟶ Hom(P₁, M) ⟶ H(M) ⟶ 0` (for `M = K, P, N`) gives the
connecting map `Hom(coker f, N) ⟶ H(K)`, constructed here directly: a map `φ` lifts along
`P ⟶ N` after composing with `P₀ ⟶ coker f`, and the lift restricted along `f` factors through
`K`. Its kernel consists of the maps factoring through `P ⟶ N`, that is, through a projective,
and its image is the kernel of `H(K) ⟶ H(P)`. Since `H(M) ≅ Tr f ⊗_C M` and `Tor₁(Tr f, P) = 0`,
the long exact sequence of `Tor` in the left module identifies that kernel with `Tor₁(Tr f, N)`
(`CategoryTheory.ShortComplex.ShortExact.torOneIsoTensorObjKernel`), where the identification
`H(M) ≅ Tr f ⊗_C M` is `TauCeti.ModCat.transposeTensorObjAddEquiv`.

Naturality in the presentation follows from the naturality of the connecting map, of the
identification `H(M) ≅ Tr f ⊗_C M`
(`TauCeti.ModCat.transposeTensorObjAddEquiv_map_transposeMap_symm_mk`) and of the boundary of
`Tor` in the right module.

## References

* M. Auslander, *Functors and morphisms determined by objects*, in: Representation theory of
  algebras (Philadelphia, 1976), Lecture Notes in Pure Appl. Math. 37, Dekker, 1978, 1–244,
  Part I, Proposition 3.2, for modules over a ring, including the naturality in the finitely
  presented module.
* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. 365 (2003),
  267–270, proof of the Theorem, pp. 268–269, for the snake lemma argument.
* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §1.3, p. 1646, for the formula over functor categories and the projectivity test.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable {P₁ P₀ : (proj C).FullSubcategory} (f : P₁ ⟶ P₀)

section Connecting

variable {S S' : ShortComplex (ModCat.{v} C)}

/-- A lift of `P₀ ⟶ coker f ⟶ S.X₃` along the epimorphism `S.g`. -/
private def connectingLift (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃) : P₀.obj ⟶ S.X₂ :=
  have := hS.epi_g
  Projective.factorThru (cokernel.π f.hom ≫ φ) S.g

@[reassoc]
private theorem connectingLift_comp (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃) :
    connectingLift f hS φ ≫ S.g = cokernel.π f.hom ≫ φ :=
  have := hS.epi_g
  Projective.factorThru_comp _ _

/-- The restriction of `connectingLift` along `f`, factored through the kernel `S.f`. -/
private def connectingKer (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃) : P₁.obj ⟶ S.X₁ :=
  have := hS.mono_f
  hS.exact.lift (f.hom ≫ connectingLift f hS φ) (by simp [connectingLift_comp])

@[reassoc]
private theorem connectingKer_comp (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃) :
    connectingKer f hS φ ≫ S.f = f.hom ≫ connectingLift f hS φ :=
  have := hS.mono_f
  hS.exact.lift_f _ _

/-- The connecting map does not depend on the choices of lifts. -/
private theorem mk_connectingKer_eq (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃)
    (ψ : P₀.obj ⟶ S.X₂) (hψ : ψ ≫ S.g = cokernel.π f.hom ≫ φ) (κ : P₁.obj ⟶ S.X₁)
    (hκ : κ ≫ S.f = f.hom ≫ ψ) :
    (connectingKer f hS φ : (P₁.obj ⟶ S.X₁) ⧸ (Preadditive.leftComp S.X₁ f.hom).range) = κ := by
  have := hS.mono_f
  -- The two lifts differ by a map through `S.f`, so the two restrictions differ by `f ≫ λ`.
  let l := hS.exact.lift (connectingLift f hS φ - ψ) (by simp [connectingLift_comp, hψ])
  rw [QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨l, ?_⟩
  rw [← cancel_mono S.f]
  simp [Preadditive.leftComp, l, connectingKer_comp, hκ, Preadditive.comp_sub]

/-- The connecting homomorphism of the snake lemma from `Hom(coker f, S.X₃)` to the cokernel of
precomposition with `f` on `Hom(-, S.X₁)`. -/
private def connecting (hS : S.ShortExact) :
    (cokernel f.hom ⟶ S.X₃) →+ (P₁.obj ⟶ S.X₁) ⧸ (Preadditive.leftComp S.X₁ f.hom).range where
  toFun φ := connectingKer f hS φ
  map_zero' := by
    rw [mk_connectingKer_eq f hS 0 0 (by simp) 0 (by simp), QuotientAddGroup.mk_zero]
  map_add' φ φ' := by
    rw [mk_connectingKer_eq f hS (φ + φ') (connectingLift f hS φ + connectingLift f hS φ')
      (by simp [connectingLift_comp]) (connectingKer f hS φ + connectingKer f hS φ')
      (by simp [connectingKer_comp]), QuotientAddGroup.mk_add]

private theorem connecting_apply (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃)
    (ψ : P₀.obj ⟶ S.X₂) (hψ : ψ ≫ S.g = cokernel.π f.hom ≫ φ) (κ : P₁.obj ⟶ S.X₁)
    (hκ : κ ≫ S.f = f.hom ≫ ψ) :
    connecting f hS φ = κ :=
  mk_connectingKer_eq f hS φ ψ hψ κ hκ

/-- The kernel of the connecting map consists of the maps lifting along `S.g`. -/
private theorem connecting_eq_zero_iff (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃) :
    connecting f hS φ = 0 ↔ ∃ t : cokernel f.hom ⟶ S.X₂, t ≫ S.g = φ := by
  constructor
  · intro h
    have := hS.mono_f
    obtain ⟨l, hl⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    -- `connectingLift - l ≫ S.f` vanishes on `f`, hence factors through `coker f`.
    have hz : f.hom ≫ (connectingLift f hS φ - l ≫ S.f) = 0 := by
      simp only [Preadditive.leftComp, AddMonoidHom.mk'_apply] at hl
      simp [Preadditive.comp_sub, ← connectingKer_comp, ← hl]
    refine ⟨cokernel.desc f.hom _ hz, ?_⟩
    rw [← cancel_epi (cokernel.π f.hom), cokernel.π_desc_assoc]
    simp [connectingLift_comp]
  · rintro ⟨t, rfl⟩
    rw [connecting_apply f hS _ (cokernel.π f.hom ≫ t) (by simp) 0 (by simp),
      QuotientAddGroup.mk_zero]

/-- Every class whose image under `S.f` vanishes is in the image of the connecting map. -/
private theorem exists_connecting_eq (hS : S.ShortExact) (κ : P₁.obj ⟶ S.X₁)
    (hκ : ((κ ≫ S.f : P₁.obj ⟶ S.X₂) :
      (P₁.obj ⟶ S.X₂) ⧸ (Preadditive.leftComp S.X₂ f.hom).range) = 0) :
    ∃ φ, connecting f hS φ = κ := by
  obtain ⟨ψ, hψ⟩ := (QuotientAddGroup.eq_zero_iff _).1 hκ
  simp only [Preadditive.leftComp, AddMonoidHom.mk'_apply] at hψ
  have hz : f.hom ≫ ψ ≫ S.g = 0 := by rw [← Category.assoc, hψ, Category.assoc, S.zero, comp_zero]
  exact ⟨cokernel.desc f.hom (ψ ≫ S.g) hz,
    connecting_apply f hS _ ψ (cokernel.π_desc _ _ _).symm κ hψ.symm⟩

/-- The connecting map is natural in maps of short exact sequences. -/
private theorem connecting_comp (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S')
    (φ : cokernel f.hom ⟶ S.X₃) :
    connecting f hS' (φ ≫ α.τ₃) = (connectingKer f hS φ ≫ α.τ₁ :
      (P₁.obj ⟶ S'.X₁) ⧸ (Preadditive.leftComp S'.X₁ f.hom).range) :=
  connecting_apply f hS' _ (connectingLift f hS φ ≫ α.τ₂)
    (by rw [Category.assoc, α.comm₂₃, connectingLift_comp_assoc])
    _ (by rw [Category.assoc, α.comm₁₂, connectingKer_comp_assoc])

/-- The connecting map is natural in morphisms `a : g ⟶ f` of presentations: precomposing with
the induced map of cokernels corresponds to precomposing with the source component of `a`. -/
private theorem connecting_cokernel_map {f g : Arrow (proj C).FullSubcategory} (a : g ⟶ f)
    (hS : S.ShortExact) (φ : cokernel f.hom.hom ⟶ S.X₃) :
    connecting g.hom hS (cokernel.map g.hom.hom f.hom.hom a.left.hom a.right.hom
        (congrArg InducedCategory.Hom.hom (Arrow.w a)) ≫ φ) =
      (a.left.hom ≫ connectingKer f.hom hS φ :
        (g.left.obj ⟶ S.X₁) ⧸ (Preadditive.leftComp S.X₁ g.hom.hom).range) := by
  have w : a.left.hom ≫ f.hom.hom = g.hom.hom ≫ a.right.hom :=
    congrArg InducedCategory.Hom.hom (Arrow.w a)
  refine connecting_apply g.hom hS _ (a.right.hom ≫ connectingLift f.hom hS φ)
    (by simp [connectingLift_comp]) _ ?_
  rw [Category.assoc, connectingKer_comp, reassoc_of% w]

end Connecting

section Formula

variable [EssentiallySmall.{v} C] {S S' : ShortComplex (ModCat.{v} C)}

private theorem torConnectingToTensorObj_injective (hS : S.ShortExact) [Projective S.X₂] :
    Function.Injective (hS.torConnectingToTensorObj (transpose f)) :=
  (AddCommGrpCat.mono_iff_injective _).1
    (hS.mono_torConnectingToTensorObj _ (isZero_tor_succ_of_projective _ S.X₂ 0))

private theorem tensor_map_symm_connecting (hS : S.ShortExact) (φ : cokernel f.hom ⟶ S.X₃) :
    (tensor.obj (transpose f)).map S.f
      ((transposeTensorObjAddEquiv f S.X₁).symm (connecting f hS φ)) = 0 := by
  apply (transposeTensorObjAddEquiv f S.X₂).injective
  rw [map_zero,
    connecting_apply f hS φ _ (connectingLift_comp f hS φ) _ (connectingKer_comp f hS φ),
    transposeTensorObjAddEquiv_map_symm_mk, connectingKer_comp, QuotientAddGroup.eq_zero_iff]
  exact ⟨connectingLift f hS φ, by simp only [Preadditive.leftComp, AddMonoidHom.mk'_apply]⟩

/-- The map `Hom(coker f, S.X₃) ⟶ Tor₁(Tr f, S.X₃)` whose boundary is the connecting map. -/
private def toTorTranspose (hS : S.ShortExact) [Projective S.X₂] :
    (cokernel f.hom ⟶ S.X₃) →+ ((tor 1).obj (transpose f)).obj S.X₃ :=
  ((AddCommGrpCat.kernelIsoKer _).inv ≫
      (hS.torOneIsoTensorObjKernel (transpose f)
        (isZero_tor_succ_of_projective _ S.X₂ 0)).inv).hom.comp
    (((transposeTensorObjAddEquiv f S.X₁).symm.toAddMonoidHom.comp (connecting f hS)).codRestrict
      _ (tensor_map_symm_connecting f hS))

private theorem torConnectingToTensorObj_toTorTranspose (hS : S.ShortExact) [Projective S.X₂]
    (φ : cokernel f.hom ⟶ S.X₃) :
    hS.torConnectingToTensorObj (transpose f) (toTorTranspose f hS φ) =
      (transposeTensorObjAddEquiv f S.X₁).symm (connecting f hS φ) := by
  rw [← hS.torOneIsoTensorObjKernel_hom_comp_ι _ (isZero_tor_succ_of_projective _ S.X₂ 0)]
  simp only [toTorTranspose, AddMonoidHom.comp_apply, ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply]
  exact ConcreteCategory.congr_hom
    (AddCommGrpCat.kernelIsoKer_inv_comp_ι ((tensor.obj (transpose f)).map S.f))
    ((((transposeTensorObjAddEquiv f S.X₁).symm.toAddMonoidHom.comp
      (connecting f hS)).codRestrict _ (tensor_map_symm_connecting f hS)) φ)

private theorem toTorTranspose_eq_zero_iff (hS : S.ShortExact) [Projective S.X₂]
    (φ : cokernel f.hom ⟶ S.X₃) :
    toTorTranspose f hS φ = 0 ↔
      φ ∈ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableIdeal.hom _ _ := by
  have := hS.epi_g
  rw [ExactStructure.mem_projectiveStableIdeal_iff_of_isDeflation
      ((ExactStructure.abelian_isDeflation_iff S.g).2 inferInstance)
      ((ExactStructure.abelian_isProjective_iff S.X₂).2 inferInstance),
    ← connecting_eq_zero_iff, ← (torConnectingToTensorObj_injective f hS).eq_iff, map_zero,
    torConnectingToTensorObj_toTorTranspose, AddEquiv.map_eq_zero_iff]

private theorem toTorTranspose_surjective (hS : S.ShortExact) [Projective S.X₂] :
    Function.Surjective (toTorTranspose f hS) := by
  intro y
  obtain ⟨κ, hκ⟩ := QuotientAddGroup.mk_surjective (transposeTensorObjAddEquiv f S.X₁
    (hS.torConnectingToTensorObj (transpose f) y))
  rw [← AddEquiv.symm_apply_eq] at hκ
  -- The boundary lands in the kernel of `Tr f ⊗ S.f`, so `κ ≫ S.f` is a restriction along `f`.
  have hy :
      (tensor.obj (transpose f)).map S.f (hS.torConnectingToTensorObj (transpose f) y) = 0 := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.ShortExact.torConnectingToTensorObj_comp]
    simp
  have hκ' : ((κ ≫ S.f : P₁.obj ⟶ S.X₂) :
      (P₁.obj ⟶ S.X₂) ⧸ (Preadditive.leftComp S.X₂ f.hom).range) = 0 := by
    rw [← transposeTensorObjAddEquiv_map_symm_mk, hκ, hy, map_zero]
  obtain ⟨φ, hφ⟩ := exists_connecting_eq f hS κ hκ'
  refine ⟨φ, torConnectingToTensorObj_injective f hS ?_⟩
  rw [torConnectingToTensorObj_toTorTranspose, hφ, hκ]

/-- The Auslander–Bridger isomorphism computed with a short exact sequence whose middle term is
projective. -/
private def stableHomAddEquivTorTransposeOfShortExact (hS : S.ShortExact) [Projective S.X₂] :
    ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj S.X₃) ≃+
      ((tor 1).obj (transpose f)).obj S.X₃ :=
  ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableIdeal.homAddEquiv _ _).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (by
        ext φ
        rw [AddMonoidHom.mem_ker, toTorTranspose_eq_zero_iff])).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (toTorTranspose_surjective f hS)))

private theorem stableHomAddEquivTorTransposeOfShortExact_map (hS : S.ShortExact)
    [Projective S.X₂] (φ : cokernel f.hom ⟶ S.X₃) :
    stableHomAddEquivTorTransposeOfShortExact f hS
        ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map φ) =
      toTorTranspose f hS φ := by
  rw [stableHomAddEquivTorTransposeOfShortExact, AddEquiv.trans_apply,
    ← MorphismIdeal.homAddEquiv_mk, AddEquiv.symm_apply_apply, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  -- `quotientKerEquivOfSurjective` acts on classes by `kerLift`.
  exact QuotientAddGroup.kerLift_mk _ _

private theorem toTorTranspose_comp (hS : S.ShortExact) (hS' : S'.ShortExact) [Projective S.X₂]
    [Projective S'.X₂] (α : S ⟶ S') (φ : cokernel f.hom ⟶ S.X₃) :
    toTorTranspose f hS' (φ ≫ α.τ₃) =
      ((tor 1).obj (transpose f)).map α.τ₃ (toTorTranspose f hS φ) := by
  apply torConnectingToTensorObj_injective f hS'
  have h := ConcreteCategory.congr_hom
    (hS.torConnectingToTensorObj_naturality_shortComplex hS' α (transpose f))
    (toTorTranspose f hS φ)
  simp only [ConcreteCategory.comp_apply] at h
  rw [h, torConnectingToTensorObj_toTorTranspose, torConnectingToTensorObj_toTorTranspose,
    connecting_comp f hS hS' α φ]
  apply (transposeTensorObjAddEquiv f S'.X₁).injective
  rw [connecting_apply f hS φ _ (connectingLift_comp f hS φ) _ (connectingKer_comp f hS φ),
    transposeTensorObjAddEquiv_map_symm_mk, AddEquiv.apply_symm_apply]

/-- `toTorTranspose` is natural in morphisms of presentations. -/
private theorem toTorTranspose_cokernel_map {f g : Arrow (proj C).FullSubcategory} (a : g ⟶ f)
    (hS : S.ShortExact) [Projective S.X₂] (φ : cokernel f.hom.hom ⟶ S.X₃) :
    toTorTranspose g.hom hS (cokernel.map g.hom.hom f.hom.hom a.left.hom a.right.hom
        (congrArg InducedCategory.Hom.hom (Arrow.w a)) ≫ φ) =
      ((tor 1).map (transposeMap a)).app S.X₃ (toTorTranspose f.hom hS φ) := by
  apply torConnectingToTensorObj_injective g.hom hS
  have h := ConcreteCategory.congr_hom (hS.torConnectingToTensorObj_naturality (transposeMap a))
    (toTorTranspose f.hom hS φ)
  simp only [ConcreteCategory.comp_apply] at h
  rw [h, torConnectingToTensorObj_toTorTranspose, torConnectingToTensorObj_toTorTranspose,
    connecting_cokernel_map]
  apply (transposeTensorObjAddEquiv g.hom S.X₁).injective
  rw [AddEquiv.apply_symm_apply, connecting_apply f.hom hS φ _ (connectingLift_comp f.hom hS φ) _
    (connectingKer_comp f.hom hS φ), transposeTensorObjAddEquiv_map_transposeMap_symm_mk]

/-- **The Auslander–Bridger formula.** For a morphism `f : P₁ ⟶ P₀` of finitely generated
projective left modules and any left module `N`, the group of morphisms from `coker f` to `N` in
the projective stable category is isomorphic to `Tor₁(Tr f, N)`. -/
def stableHomAddEquivTorTranspose (N : ModCat.{v} C) :
    ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) ≃+
      ((tor 1).obj (transpose f)).obj N :=
  stableHomAddEquivTorTransposeOfShortExact f (Projective.kernelShortComplex_shortExact N)

/-- The Auslander–Bridger isomorphism can be computed with any short exact sequence whose middle
term is projective. -/
private theorem stableHomAddEquivTorTranspose_map (hS : S.ShortExact) [Projective S.X₂]
    (φ : cokernel f.hom ⟶ S.X₃) :
    stableHomAddEquivTorTranspose f S.X₃
        ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map φ) =
      toTorTranspose f hS φ := by
  -- Compare `S` with the chosen projective presentation of `S.X₃`.
  let τ₂ := Projective.factorThru S.g (Projective.π S.X₃)
  let α : S ⟶ Projective.kernelShortComplex S.X₃ :=
    { τ₁ := kernel.lift _ (S.f ≫ τ₂) (by rw [Category.assoc, Projective.factorThru_comp, S.zero])
      τ₂ := τ₂
      τ₃ := 𝟙 S.X₃
      comm₁₂ := kernel.lift_ι _ _ _
      comm₂₃ := by rw [Category.comp_id]; exact Projective.factorThru_comp _ _ }
  have h := toTorTranspose_comp f hS (Projective.kernelShortComplex_shortExact S.X₃) α φ
  rw [Category.comp_id, CategoryTheory.Functor.map_id, AddCommGrpCat.id_apply] at h
  rw [stableHomAddEquivTorTranspose, stableHomAddEquivTorTransposeOfShortExact_map, h]

/-- The Auslander–Bridger isomorphism, followed by the boundary `Tor₁(Tr f, S.X₃) ⟶ Tr f ⊗_C S.X₁`
of a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` with `S.X₂` projective and by
`Tr f ⊗_C S.X₁ ≃ coker(Hom(P₀, S.X₁) ⟶ Hom(P₁, S.X₁))`, sends the class of `φ : coker f ⟶ S.X₃`
to the class of `κ`, for any lift `ψ : P₀ ⟶ S.X₂` of `P₀ ⟶ coker f ⟶ S.X₃` and any
`κ : P₁ ⟶ S.X₁` with `κ ≫ S.f = f ≫ ψ`. -/
theorem transposeTensorObjAddEquiv_stableHomAddEquivTorTranspose (hS : S.ShortExact)
    [Projective S.X₂] (φ : cokernel f.hom ⟶ S.X₃) (ψ : P₀.obj ⟶ S.X₂)
    (hψ : ψ ≫ S.g = cokernel.π f.hom ≫ φ) (κ : P₁.obj ⟶ S.X₁) (hκ : κ ≫ S.f = f.hom ≫ ψ) :
    transposeTensorObjAddEquiv f S.X₁
        (hS.torConnectingToTensorObj (transpose f)
          (stableHomAddEquivTorTranspose f S.X₃
            ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map φ))) =
      (κ : (P₁.obj ⟶ S.X₁) ⧸ (Preadditive.leftComp S.X₁ f.hom).range) := by
  rw [stableHomAddEquivTorTranspose_map f hS, torConnectingToTensorObj_toTorTranspose,
    AddEquiv.apply_symm_apply]
  exact connecting_apply f hS φ ψ hψ κ hκ

/-- The Auslander–Bridger isomorphism is natural in the left module. -/
theorem stableHomAddEquivTorTranspose_naturality {N N' : ModCat.{v} C} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) :
    stableHomAddEquivTorTranspose f N'
        (φ ≫ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map g) =
      ((tor 1).obj (transpose f)).map g (stableHomAddEquivTorTranspose f N φ) := by
  obtain ⟨φ, rfl⟩ :=
    (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map_surjective φ
  -- Lift `g` to the chosen projective presentations of `N` and `N'`.
  let τ₂ := Projective.factorThru (Projective.π N ≫ g) (Projective.π N')
  let α : Projective.kernelShortComplex N ⟶ Projective.kernelShortComplex N' :=
    { τ₁ := kernel.map _ _ τ₂ g (Projective.factorThru_comp _ _).symm
      τ₂ := τ₂
      τ₃ := g
      comm₁₂ := kernel.lift_ι _ _ _
      comm₂₃ := Projective.factorThru_comp _ _ }
  rw [← Functor.map_comp, stableHomAddEquivTorTranspose, stableHomAddEquivTorTranspose,
    stableHomAddEquivTorTransposeOfShortExact_map, stableHomAddEquivTorTransposeOfShortExact_map]
  exact toTorTranspose_comp f _ _ α φ

/-- The Auslander–Bridger isomorphism is natural in the presentation: for a morphism `a : g ⟶ f`
of presentations, precomposing a stable map out of `coker f` with the induced map
`coker g ⟶ coker f` corresponds to the map `Tor₁(Tr f, N) ⟶ Tor₁(Tr g, N)` induced by the map of
transposes `Tr f ⟶ Tr g`. -/
theorem stableHomAddEquivTorTranspose_naturality_presentation
    {f g : Arrow (proj C).FullSubcategory} (a : g ⟶ f) (N : ModCat.{v} C)
    (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) :
    stableHomAddEquivTorTranspose g.hom N
        ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
          (cokernel.map g.hom.hom f.hom.hom a.left.hom a.right.hom
            (congrArg InducedCategory.Hom.hom (Arrow.w a))) ≫ φ) =
      ((tor 1).map (transposeMap a)).app N (stableHomAddEquivTorTranspose f.hom N φ) := by
  obtain ⟨φ, rfl⟩ :=
    (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map_surjective φ
  rw [← Functor.map_comp, stableHomAddEquivTorTranspose, stableHomAddEquivTorTranspose,
    stableHomAddEquivTorTransposeOfShortExact_map, stableHomAddEquivTorTransposeOfShortExact_map]
  have := toTorTranspose_cokernel_map a (Projective.kernelShortComplex_shortExact N) φ
  exact this

/-- **Projectivity test.** If `Tor₁(Tr f, coker f)` vanishes, then `coker f` is projective. -/
theorem projective_of_isZero_tor_transpose
    (h : IsZero (((tor 1).obj (transpose f)).obj (cokernel f.hom))) :
    Projective (cokernel f.hom) := by
  rw [← ExactStructure.abelian_isProjective_iff,
    ← ExactStructure.isZero_projectiveStableFunctor_obj_iff, IsZero.iff_id_eq_zero]
  apply (stableHomAddEquivTorTranspose f (cokernel f.hom)).injective
  exact (AddCommGrpCat.subsingleton_of_isZero h).elim _ _

end Formula

section Stable

variable [EssentiallySmall.{v} C] {f g : Arrow (proj C).FullSubcategory}

omit [EssentiallySmall.{v} C] in
/-- Every stable map between cokernels of presentations is induced by a morphism of
presentations. -/
private theorem exists_cokernel_map_eq
    (u : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom)) :
    ∃ a : g ⟶ f, (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
      (cokernel.map g.hom.hom f.hom.hom a.left.hom a.right.hom
        (congrArg InducedCategory.Hom.hom (Arrow.w a))) = u := by
  obtain ⟨m, rfl⟩ :=
    (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map_surjective u
  obtain ⟨a, ha⟩ := (presentationCokernel C).map_surjective
    (ObjectProperty.homMk m.hom : (presentationCokernel C).obj g ⟶ (presentationCokernel C).obj f)
  refine ⟨a, congrArg _ (ObjectProperty.hom_ext _ ?_)⟩
  rw [← presentationCokernel_map_hom]
  exact congrArg InducedCategory.Hom.hom ha

/-- Positive-degree `Tor` kills maps of finitely presented right modules factoring through
finitely generated projectives. -/
private theorem factorIdeal_le_kerIdeal_tor (N : ModCat.{v} C) (n : ℕ) :
    (projInMod Cᵒᵖ).factorIdeal ≤
      (ofFinitelyPresented Cᵒᵖ ⋙ (tor (n + 1)).flip.obj N).kerIdeal :=
  ObjectProperty.factorIdeal_le_iff.2 fun {_ _ Z} hZ i p ↦ by
    have : Projective ((ofFinitelyPresented Cᵒᵖ).obj Z) := (projInMod_iff _ _).1 hZ
    have hz : IsZero ((ofFinitelyPresented Cᵒᵖ ⋙ (tor (n + 1)).flip.obj N).obj Z) :=
      isZero_tor_succ_of_projective_right _ N n
    rw [Functor.mem_kerIdeal_hom, Functor.map_comp,
      hz.eq_zero_of_src ((ofFinitelyPresented Cᵒᵖ ⋙ (tor (n + 1)).flip.obj N).map p), comp_zero]

/-- Two morphisms of presentations inducing the same stable map of cokernels induce the same map
of `Tor₁` of the transposes: their difference vanishes in `underline{mod C}`, so its transpose
vanishes in `underline{mod Cᵒᵖ}` and factors through a finitely generated projective right module,
on which `Tor₁(-, N)` vanishes. -/
private theorem tor_map_transposeMap_eq {a a' : g ⟶ f}
    (h : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
        (cokernel.map g.hom.hom f.hom.hom a.left.hom a.right.hom
          (congrArg InducedCategory.Hom.hom (Arrow.w a))) =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
        (cokernel.map g.hom.hom f.hom.hom a'.left.hom a'.right.hom
          (congrArg InducedCategory.Hom.hom (Arrow.w a'))))
    (N : ModCat.{v} C) :
    ((tor 1).map (transposeMap a)).app N = ((tor 1).map (transposeMap a')).app N := by
  -- The difference of the presentation morphisms vanishes in `underline{mod C}`.
  have h₁ : (StableFP.ofPresentationFunctor C).map (a - a') = 0 := by
    rw [Functor.map_sub, sub_eq_zero, StableFP.ofPresentationFunctor_eq, Functor.comp_map,
      Functor.comp_map, MorphismIdeal.quotientFunctor_map_eq_iff, projInMod_factorIdeal_eq_comap,
      MorphismIdeal.mem_comap_hom, Functor.map_sub, ← MorphismIdeal.quotientFunctor_map_eq_iff]
    exact h
  -- Hence so does its transpose, in `underline{mod Cᵒᵖ}`.
  have h₂ := (ofPresentationFunctor_map_projDualArrow_map_eq_zero_iff (a - a').op).2 h₁
  rw [op_sub, Functor.map_sub, Functor.map_sub, sub_eq_zero, StableFP.ofPresentationFunctor_eq,
    Functor.comp_map, Functor.comp_map] at h₂
  have := MorphismIdeal.map_eq_of_rel _ (ofFinitelyPresented Cᵒᵖ ⋙ (tor 1).flip.obj N)
    (factorIdeal_le_kerIdeal_tor N 0)
    ((MorphismIdeal.rel_iff _).2 (MorphismIdeal.quotientFunctor_map_eq_iff _ |>.1 h₂))
  rw [Functor.comp_map, Functor.comp_map,
    ofFinitelyPresented_map_presentationCokernel_map_projDualArrow_map,
    ofFinitelyPresented_map_presentationCokernel_map_projDualArrow_map] at this
  -- The cokernel of the dual presentation of `f` is `Tr f` by definition of `transpose`, so `this`
  -- is the goal up to unfolding the source and target objects.
  exact this

/-- The map `Tor₁(Tr f, N) ⟶ Tor₁(Tr g, N)` induced by a stable map `u : coker g ⟶ coker f`
between cokernels of presentations: `Tor₁(-, N)` of the map of transposes induced by any morphism
of presentations lifting `u` (`torTransposeMap_eq`). It does not depend on the lift, because
`Tor₁(-, N)` vanishes on projective right modules. -/
def torTransposeMap
    (u : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom))
    (N : ModCat.{v} C) :
    ((tor 1).obj (transpose f.hom)).obj N ⟶ ((tor 1).obj (transpose g.hom)).obj N :=
  ((tor 1).map (transposeMap (exists_cokernel_map_eq u).choose)).app N

/-- `torTransposeMap u N` is `Tor₁(-, N)` of the map of transposes induced by any morphism of
presentations lifting `u`. -/
theorem torTransposeMap_eq (a : g ⟶ f)
    {u : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom)}
    (hu : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
      (cokernel.map g.hom.hom f.hom.hom a.left.hom a.right.hom
        (congrArg InducedCategory.Hom.hom (Arrow.w a))) = u)
    (N : ModCat.{v} C) :
    torTransposeMap u N = ((tor 1).map (transposeMap a)).app N :=
  tor_map_transposeMap_eq ((exists_cokernel_map_eq u).choose_spec.trans hu.symm) N

/-- `torTransposeMap` sends the identity to the identity. -/
@[simp]
theorem torTransposeMap_id (f : Arrow (proj C).FullSubcategory) (N : ModCat.{v} C) :
    torTransposeMap (𝟙 _) N = 𝟙 (((tor 1).obj (transpose f.hom)).obj N) := by
  rw [torTransposeMap_eq (𝟙 f) (by simp), transposeMap_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app]

/-- `torTransposeMap` reverses composition. -/
theorem torTransposeMap_comp {h : Arrow (proj C).FullSubcategory}
    (u : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom))
    (u' : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel h.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom))
    (N : ModCat.{v} C) :
    torTransposeMap (u' ≫ u) N = torTransposeMap u N ≫ torTransposeMap u' N := by
  obtain ⟨a, rfl⟩ := exists_cokernel_map_eq u
  obtain ⟨b, rfl⟩ := exists_cokernel_map_eq u'
  rw [torTransposeMap_eq a rfl, torTransposeMap_eq b rfl, torTransposeMap_eq (b ≫ a),
    transposeMap_comp, Functor.map_comp, NatTrans.comp_app]
  rw [← Functor.map_comp]
  exact congrArg _ (coequalizer.hom_ext (by simp))

/-- `torTransposeMap` is natural in the left module. -/
@[reassoc]
theorem torTransposeMap_naturality
    (u : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom))
    {N N' : ModCat.{v} C} (h : N ⟶ N') :
    torTransposeMap u N ≫ ((tor 1).obj (transpose g.hom)).map h =
      ((tor 1).obj (transpose f.hom)).map h ≫ torTransposeMap u N' := by
  obtain ⟨a, rfl⟩ := exists_cokernel_map_eq u
  rw [torTransposeMap_eq a rfl, torTransposeMap_eq a rfl]
  exact (((tor 1).map (transposeMap a)).naturality h).symm

/-- **The Auslander–Bridger formula is natural in the finitely presented module.** For a stable
map `u : coker g ⟶ coker f` between cokernels of presentations, precomposing a stable map
`φ : coker f ⟶ N` with `u` corresponds to the map `Tor₁(Tr f, N) ⟶ Tor₁(Tr g, N)` induced by the
transpose of `u` (`torTransposeMap`). -/
theorem stableHomAddEquivTorTranspose_naturality_left
    (u : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom))
    (N : ModCat.{v} C)
    (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) :
    stableHomAddEquivTorTranspose g.hom N (u ≫ φ) =
      torTransposeMap u N (stableHomAddEquivTorTranspose f.hom N φ) := by
  obtain ⟨a, rfl⟩ := exists_cokernel_map_eq u
  rw [torTransposeMap_eq a rfl]
  exact stableHomAddEquivTorTranspose_naturality_presentation a N φ

/-- **The Auslander–Bridger formula.** For presentations `f` by finitely generated projective left
modules and left modules `N`, there are isomorphisms `stable Hom(coker f, N) ≃ Tor₁(Tr f, N)`,
natural in `N` and, through the induced maps `torTransposeMap` of transposes, contravariantly
natural in stable maps `coker g ⟶ coker f`. -/
theorem exists_stableHomEquivTorTranspose :
    ∃ η : ∀ (f : Arrow (proj C).FullSubcategory) (N : ModCat.{v} C),
        ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom) ⟶
          (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) ≃+
          ((tor 1).obj (transpose f.hom)).obj N,
      (∀ (f : Arrow (proj C).FullSubcategory) {N N' : ModCat.{v} C} (h : N ⟶ N')
          (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj
              (cokernel f.hom.hom) ⟶
            (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N),
          η f N' (φ ≫ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map h) =
            ((tor 1).obj (transpose f.hom)).map h (η f N φ)) ∧
      ∀ {f g : Arrow (proj C).FullSubcategory}
        (u : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj
            (cokernel g.hom.hom) ⟶
          (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom))
        (N : ModCat.{v} C)
        (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj
            (cokernel f.hom.hom) ⟶
          (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N),
        η g N (u ≫ φ) = torTransposeMap u N (η f N φ) :=
  ⟨fun f N ↦ stableHomAddEquivTorTranspose f.hom N,
    fun f _ _ h φ ↦ stableHomAddEquivTorTranspose_naturality f.hom h φ,
    fun u N φ ↦ stableHomAddEquivTorTranspose_naturality_left u N φ⟩

end Stable

end TauCeti.ModCat
