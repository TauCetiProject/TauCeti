/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Transpose
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Projective
import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.CategoryTheory.Preadditive.ModCat.Stable.Transpose
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction

/-!
# `Tor` of the Auslander–Bridger transpose

For a morphism `f : P₁ ⟶ P₀` between finitely generated projective left modules over a
preadditive category `C` that is essentially small in its hom universe, this file proves the
Auslander–Bridger formula

  `stable Hom(coker f, N) ≃ Tor₁(Tr f, N)`,

naturally in the left module `N` (`TauCeti.ModCat.stableHomAddEquivTorTranspose` and
`TauCeti.ModCat.stableHomAddEquivTorTranspose_naturality`), where `Tr f` is the Auslander–Bridger
transpose `TauCeti.ModCat.transpose`. The isomorphism is also natural in the presented module
(`TauCeti.ModCat.stableHomAddEquivTorTranspose_naturality_left`): a morphism of presentations
`a : g ⟶ f` induces `u : coker g ⟶ coker f` and `Tr a : Tr f ⟶ Tr g`, and the isomorphisms
intertwine precomposition with `u` and `Tor₁(Tr a, N)`. Since `Tor_{n+1}(-, N)` vanishes on
projectives, it is defined on stable maps of right modules
(`TauCeti.ModCat.tor_map_eq_of_projectiveStableFunctor_map_eq`). The stable class of `Tr a`
determines and is determined by that of `u`
(`TauCeti.ModCat.projectiveStableFunctor_map_transposeMap_eq_iff`), so `Tor_{n+1}(Tr a, N)` only
depends on the class of `u` in the projective stable category
(`TauCeti.ModCat.tor_map_transposeMap_eq`). Here the stable Hom group is the group of
morphisms in the projective stable category of `ModCat C`, that is, morphisms modulo those
factoring through a projective module. Consequently, a finitely presented module `X = coker f` with
`Tor₁(Tr f, X) = 0` is projective (`TauCeti.ModCat.projective_of_isZero_tor_transpose`): its stable
endomorphism group vanishes, so `𝟙 X` factors through a projective.

When `C` is linear over a ring `R`, the isomorphism is `R`-linear, with `Tor₁(Tr f, N)`
computed by the `R`-linear `TauCeti.ModCat.linearTor`
(`TauCeti.ModCat.stableHomLinearEquivLinearTorTranspose`): both sides are functors of `N`, and on
each a scalar acts through the image of a scalar multiple of the identity of `N`, so naturality
gives linearity.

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
`H(M) ≅ Tr f ⊗_C M` is `TauCeti.ModCat.transposeTensorObjAddEquiv`. For naturality in the
presentation, a morphism of presentations `a : g ⟶ f` composes the lifts chosen for `f` with the
components of `a`, giving lifts for `g`, and `Tr a ⊗_C M` acts on `H(M)` by precomposition with
`a.left` (`TauCeti.ModCat.transposeTensorObjAddEquiv_transposeMap_symm_mk`).

## References

* M. Auslander, *Functors and morphisms determined by objects*, in: Representation theory of
  algebras (Philadelphia, 1976), Lecture Notes in Pure Appl. Math. 37, Dekker, 1978, 1–244,
  Part I, Proposition 3.2, for modules over a ring, including the functoriality in the
  presented module, and the observation after Proposition 3.3 that these isomorphisms are linear
  over every ring acting on `Tr X`.
* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. 365 (2003),
  267–270, proof of the Theorem, pp. 268–269, for the snake lemma argument.
* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §1.3, p. 1646, for the formula over functor categories and the projectivity test.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v u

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

end Connecting

/-- **The transpose of a stable map is well defined.** Let `a b : g ⟶ f` be morphisms of
presentations inducing `u u' : coker g ⟶ coker f`. Then `Tr a` and `Tr b` have the same class in
the projective stable category exactly when `u` and `u'` do. -/
theorem projectiveStableFunctor_map_transposeMap_eq_iff
    {f g : Arrow (proj C).FullSubcategory} {a b : g ⟶ f}
    {u u' : cokernel g.hom.hom ⟶ cokernel f.hom.hom}
    (hu : cokernel.π g.hom.hom ≫ u = a.right.hom ≫ cokernel.π f.hom.hom)
    (hu' : cokernel.π g.hom.hom ≫ u' = b.right.hom ≫ cokernel.π f.hom.hom) :
    (ExactStructure.abelian (ModCat.{v} Cᵒᵖ)).projectiveStableFunctor.map (transposeMap a) =
        (ExactStructure.abelian (ModCat.{v} Cᵒᵖ)).projectiveStableFunctor.map (transposeMap b) ↔
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map u =
        (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map u' := by
  obtain rfl : u = (ofFinitelyPresented C).map ((presentationCokernel C).map a) :=
    coequalizer.hom_ext (hu.trans (π_presentationCokernel_map a).symm)
  obtain rfl : u' = (ofFinitelyPresented C).map ((presentationCokernel C).map b) :=
    coequalizer.hom_ext (hu'.trans (π_presentationCokernel_map b).symm)
  have h := ofPresentationFunctor_map_projDualArrow_map_eq_zero_iff (a - b).op
  rw [op_sub, Functor.map_sub, Functor.map_sub, sub_eq_zero, unop_sub, Functor.map_sub,
    sub_eq_zero] at h
  rw [StableFP.ofPresentationFunctor_eq, StableFP.ofPresentationFunctor_eq, Functor.comp_map,
    Functor.comp_map, Functor.comp_map, Functor.comp_map, stableFPFunctor_map_eq_iff,
    stableFPFunctor_map_eq_iff] at h
  rwa [transposeMap_def, transposeMap_def]

section StableMaps

variable [EssentiallySmall.{w} C]

/-- **`Tor` in positive degrees is defined on stable maps of right modules.** Two morphisms of
right modules with the same class in the projective stable category induce the same map on
`Tor_{n+1}(-, N)`, since their difference factors through a projective module. -/
theorem tor_map_eq_of_projectiveStableFunctor_map_eq {G G' : ModCat.{w} Cᵒᵖ} {x y : G ⟶ G'}
    (h : (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.map x =
      (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.map y) (n : ℕ) :
    (tor (C := C) (n + 1)).map x = (tor (n + 1)).map y := by
  rw [MorphismIdeal.quotientFunctor_map_eq_iff, ExactStructure.mem_projectiveStableIdeal_iff,
    ObjectProperty.factorsThrough_iff] at h
  obtain ⟨Q, hQ, i, p, hip⟩ := h
  have := (ExactStructure.abelian_isProjective_iff Q).1 hQ
  rw [← sub_eq_zero, ← Functor.map_sub, hip, Functor.map_comp,
    (Functor.isZero _ fun N ↦ isZero_tor_succ_of_projective_right Q N n).eq_zero_of_tgt
      ((tor (n + 1)).map i), zero_comp]

end StableMaps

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

/-- **The Auslander–Bridger isomorphism is natural in the presented module.** Let `a : g ⟶ f` be
a morphism of presentations, inducing `u : coker g ⟶ coker f` on the cokernels and
`Tr a : Tr f ⟶ Tr g` on the transposes (`TauCeti.ModCat.transposeMap`). Then the isomorphisms for
`f` and for `g` intertwine precomposition with `u` and the map `Tor₁(Tr a, N)`. -/
theorem stableHomAddEquivTorTranspose_naturality_left {f g : Arrow (proj C).FullSubcategory}
    (a : g ⟶ f) {u : cokernel g.hom.hom ⟶ cokernel f.hom.hom}
    (hu : cokernel.π g.hom.hom ≫ u = a.right.hom ≫ cokernel.π f.hom.hom) (N : ModCat.{v} C)
    (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) :
    stableHomAddEquivTorTranspose g.hom N
        ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map u ≫ φ) =
      ((tor 1).map (transposeMap a)).app N (stableHomAddEquivTorTranspose f.hom N φ) := by
  obtain ⟨φ, rfl⟩ :=
    (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map_surjective φ
  have hS := Projective.kernelShortComplex_shortExact N
  have hw : a.left.hom ≫ f.hom.hom = g.hom.hom ≫ a.right.hom :=
    congrArg InducedCategory.Hom.hom (Arrow.w a)
  -- Both sides have the same image, the class of `a.left ≫ connectingKer f.hom hS φ`, under the
  -- injective boundary map.
  apply torConnectingToTensorObj_injective g.hom hS
  apply (transposeTensorObjAddEquiv g.hom _).injective
  have hf := (AddEquiv.eq_symm_apply _).2
    (transposeTensorObjAddEquiv_stableHomAddEquivTorTranspose f.hom hS φ _
      (connectingLift_comp f.hom hS φ) _ (connectingKer_comp f.hom hS φ))
  have hn := ConcreteCategory.congr_hom (hS.torConnectingToTensorObj_naturality (transposeMap a))
    (stableHomAddEquivTorTranspose f.hom N
      ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map φ))
  simp only [ConcreteCategory.comp_apply] at hn
  rw [← Functor.map_comp, transposeTensorObjAddEquiv_stableHomAddEquivTorTranspose g.hom hS
      (u ≫ φ) (a.right.hom ≫ connectingLift f.hom hS φ)
      (by rw [Category.assoc, connectingLift_comp, reassoc_of% hu])
      (a.left.hom ≫ connectingKer f.hom hS φ)
      (by rw [Category.assoc, connectingKer_comp, reassoc_of% hw]),
    hn, hf, transposeTensorObjAddEquiv_transposeMap_symm_mk]

/-- **`Tor` of the transpose is well defined on stable maps.** If two morphisms of presentations
`a b : g ⟶ f` induce maps `u u' : coker g ⟶ coker f` with the same class in the projective stable
category, then `Tr a` and `Tr b` induce the same map on `Tor_{n+1}(-, N)`. -/
theorem tor_map_transposeMap_eq {f g : Arrow (proj C).FullSubcategory} {a b : g ⟶ f}
    {u u' : cokernel g.hom.hom ⟶ cokernel f.hom.hom}
    (hu : cokernel.π g.hom.hom ≫ u = a.right.hom ≫ cokernel.π f.hom.hom)
    (hu' : cokernel.π g.hom.hom ≫ u' = b.right.hom ≫ cokernel.π f.hom.hom)
    (h : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map u =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map u') (n : ℕ) :
    (tor (n + 1)).map (transposeMap a) = (tor (n + 1)).map (transposeMap b) :=
  tor_map_eq_of_projectiveStableFunctor_map_eq
    ((projectiveStableFunctor_map_transposeMap_eq_iff hu hu').2 h) n

/-- **Projectivity test.** If `Tor₁(Tr f, coker f)` vanishes, then `coker f` is projective. -/
theorem projective_of_isZero_tor_transpose
    (h : IsZero (((tor 1).obj (transpose f)).obj (cokernel f.hom))) :
    Projective (cokernel f.hom) := by
  rw [← ExactStructure.abelian_isProjective_iff,
    ← ExactStructure.isZero_projectiveStableFunctor_obj_iff, IsZero.iff_id_eq_zero]
  apply (stableHomAddEquivTorTranspose f (cokernel f.hom)).injective
  exact (AddCommGrpCat.subsingleton_of_isZero h).elim _ _

end Formula

section Linear

variable [EssentiallySmall.{v} C] (R : Type*) [Ring R] [Linear R C]

open scoped TauCeti.ModCat

/-- The Auslander–Bridger isomorphism with values in the `R`-linear `Tor`, as an additive
isomorphism. -/
private def stableHomAddEquivLinearTorTranspose (N : ModCat.{v} C) :
    ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) ≃+
      ((linearTor R 1).obj (transpose f)).obj N :=
  (stableHomAddEquivTorTranspose f N).trans
    (((linearTorForgetIso R 1).app (transpose f)).app N).addCommGroupIsoToAddEquiv.symm

private theorem stableHomAddEquivLinearTorTranspose_naturality {N N' : ModCat.{v} C}
    (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) :
    stableHomAddEquivLinearTorTranspose f R N'
        (φ ≫ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map g) =
      ((linearTor R 1).obj (transpose f)).map g (stableHomAddEquivLinearTorTranspose f R N φ) := by
  rw [stableHomAddEquivLinearTorTranspose, AddEquiv.trans_apply,
    stableHomAddEquivTorTranspose_naturality]
  exact NatTrans.naturality_apply ((linearTorForgetIso R 1).app (transpose f)).inv g _

/-- **The Auslander–Bridger formula, `R`-linearly.** For an `R`-linear category `C`, a morphism
`f : P₁ ⟶ P₀` of finitely generated projective left modules and any left module `N`, the
`R`-module of morphisms from `coker f` to `N` in the projective stable category is isomorphic to
the `R`-module `Tor₁(Tr f, N)`. Forgetting the scalars recovers
`TauCeti.ModCat.stableHomAddEquivTorTranspose`
(`TauCeti.ModCat.linearTorForgetIso_stableHomLinearEquivLinearTorTranspose`). -/
def stableHomLinearEquivLinearTorTranspose (N : ModCat.{v} C) :
    ((ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) ≃ₗ[R]
      ((linearTor R 1).obj (transpose f)).obj N :=
  (stableHomAddEquivLinearTorTranspose f R N).toLinearEquiv fun r φ ↦
    Functor.map_smul_of_naturality (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor
      ((linearTor R 1).obj (transpose f))
      (fun N r z ↦ by
        rw [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd, Category.id_comp]
        exact linearTor_map_smulEnd_right R 1 _ N r z)
      (fun N ↦ (stableHomAddEquivLinearTorTranspose f R N).toAddMonoidHom)
      (stableHomAddEquivLinearTorTranspose_naturality f R) r φ

/-- The `R`-linear Auslander–Bridger isomorphism has the additive one as underlying function. -/
private theorem coe_stableHomLinearEquivLinearTorTranspose (N : ModCat.{v} C) :
    ⇑(stableHomLinearEquivLinearTorTranspose f R N) = stableHomAddEquivLinearTorTranspose f R N :=
  AddEquiv.coe_toLinearEquiv _ _

/-- Forgetting the `R`-module structure, the `R`-linear Auslander–Bridger isomorphism is
`TauCeti.ModCat.stableHomAddEquivTorTranspose`. -/
theorem linearTorForgetIso_stableHomLinearEquivLinearTorTranspose (N : ModCat.{v} C)
    (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) :
    (((linearTorForgetIso R 1).hom.app (transpose f)).app N)
        (stableHomLinearEquivLinearTorTranspose f R N φ) =
      stableHomAddEquivTorTranspose f N φ := by
  rw [coe_stableHomLinearEquivLinearTorTranspose, stableHomAddEquivLinearTorTranspose,
    AddEquiv.trans_apply,
    Iso.addCommGroupIsoToAddEquiv_symm_apply]
  exact (((linearTorForgetIso R 1).app (transpose f)).app N).inv_hom_id_apply _

/-- The `R`-linear Auslander–Bridger isomorphism is natural in the left module. -/
theorem stableHomLinearEquivLinearTorTranspose_naturality {N N' : ModCat.{v} C} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj N) :
    stableHomLinearEquivLinearTorTranspose f R N'
        (φ ≫ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map g) =
      ((linearTor R 1).obj (transpose f)).map g
        (stableHomLinearEquivLinearTorTranspose f R N φ) := by
  rw [coe_stableHomLinearEquivLinearTorTranspose, coe_stableHomLinearEquivLinearTorTranspose]
  exact stableHomAddEquivLinearTorTranspose_naturality f R g φ

end Linear

end TauCeti.ModCat
