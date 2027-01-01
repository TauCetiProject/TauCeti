/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.NoLeg
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal

/-!
# Global shtukas without legs

Let `X` be a scheme over a finite field `k`. If the modifications `E_j ⤳ E_{j + 1}` of a global
shtuka of rank `n` over `S` are defined on all of `S × X`, in particular if there are no legs, they
are isomorphisms, and the shtuka amounts to one bundle `E` with an isomorphism
`(Frob_S × id_X)^* E ≅ E`. This file transfers to global shtukas what is known about such pairs
(`TauCeti/AlgebraicGeometry/Shtuka/NoLeg.lean`): over a separably closed field `Ω` and for `X`
proper, they are the constant shtukas of the vector bundles of rank `n` on `X`.

The _trivial shtuka_ has all bundles equal to `𝒪^n`. If there are no legs, or more generally if
restriction of vector bundles to the opens on which the modifications are defined is faithful, its
automorphisms over a connected `Spec Ω` are the elements of `GL_n(Γ(X, 𝒪_X))`, and not all of
`GL_n(Γ(Spec Ω × X, 𝒪))`, because they commute with the Frobenius. For `X` finite over `k` this is
the finite group that acts on level structures, see
`TauCeti/AlgebraicGeometry/Shtuka/Global/Level.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.trivial`: the trivial shtuka, with
  `TauCeti.AlgebraicGeometry.GlobalShtuka.isoTrivialMk` for isomorphisms to it;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.pullbackTrivialIso`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.ofBundleFreeIso`: the pullback of the trivial shtuka, and
  the constant shtuka of `𝒪_X^n`, are trivial;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.faithful_ofBundle`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.full_ofBundle`: the constant shtuka functor is faithful
  over a nonempty base, and full over a connected affine base if the modifications are defined on
  large enough opens, in particular if there are no legs
  (`TauCeti.AlgebraicGeometry.GlobalShtuka.full_ofBundle_of_isEmpty`);
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_ofBundle`: it is an equivalence over a
  separably closed field if `X` is proper and there are no legs, and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.mem_essImage_ofBundle_of_modification_eq_map`: with legs,
  its essential image contains the shtukas whose modifications extend to isomorphisms of bundles on
  `Spec Ω × X`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.nonempty_iso_trivial`: over a separably closed field all
  shtukas without legs are trivial if `X` is finite over `k`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.generalLinearGroupMulEquivAutTrivial`: over a connected
  affine base the automorphism group of the trivial shtuka is `GL_n(Γ(X, 𝒪_X))`, if the
  modifications are defined on large enough opens.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
-/

public section

open CategoryTheory Limits Matrix

universe w w' u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank pullbackFreeIso)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {I : Type w} {I' : Type w'} [Fintype I] [Fintype I'] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f')}

section Trivial

variable (ha c n x) in
/-- The **trivial shtuka** of rank `n`, with any legs: every bundle is `𝒪^n`, every modification is
the identity, and the Frobenius isomorphism is the canonical isomorphism
`(Frob_S × id_X)^* 𝒪^n ≅ 𝒪^n`. -/
-- Exposed, since the type of the Frobenius isomorphism is computed from the bundles of the chain.
@[expose]
def trivial : GlobalShtuka ha c n x :=
  mk (ModificationChain.trivial n (legsCompl c x)) (pullbackFreeIso _ (ULift.{u} (Fin n)))

@[simp] theorem trivial_chain :
    (trivial ha c n x).chain = ModificationChain.trivial n (legsCompl c x) := (rfl)

@[simp] theorem trivial_frobeniusIso :
    (trivial ha c n x).frobeniusIso = pullbackFreeIso _ (ULift.{u} (Fin n)) :=
  mk_frobeniusIso _ _

/-- Trivializations of all the bundles of a global shtuka, carried to each other by the
modifications and by the Frobenius isomorphism, give an isomorphism with the trivial shtuka. -/
def isoTrivialMk {E : GlobalShtuka ha c n x}
    (e : ∀ j, (E.chain.bundle j).obj ≅ FiniteLocallyFreeSheaf.free _ (ULift.{u} (Fin n)))
    (h : ∀ j, (E.chain.modification j).hom ≫
        (FiniteLocallyFreeSheaf.pullback (legsCompl c x j).ι).map (e j.succ).hom =
      (FiniteLocallyFreeSheaf.pullback (legsCompl c x j).ι).map (e j.castSucc).hom)
    (hF : E.frobeniusIso.hom ≫ (e (Fin.last m)).hom =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map (e 0).hom ≫
        (pullbackFreeIso _ _).hom) :
    E ≅ trivial ha c n x :=
  -- The bundles of the trivial chain are `𝒪^n` and its modifications identities, by definition.
  isoMk (ModificationChain.isoMk e fun j ↦ (h j).trans (Category.comp_id _).symm) (by
    rw [trivial_frobeniusIso]
    exact hF)

@[simp] theorem isoTrivialMk_hom_hom_hom_app {E : GlobalShtuka ha c n x} (e) (h) (hF)
    (j : Fin (m + 1)) : (isoTrivialMk (E := E) e h hF).hom.hom.hom.app j = (e j).hom :=
  (congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)).trans
    (ModificationChain.isoMk_hom_app _ _ j)

@[simp] theorem isoTrivialMk_inv_hom_hom_app {E : GlobalShtuka ha c n x} (e) (h) (hF)
    (j : Fin (m + 1)) : (isoTrivialMk (E := E) e h hF).inv.hom.hom.app j = (e j).inv :=
  (congrArg (ModificationChain.Hom.app · j) (isoMk_inv_hom_hom _ _)).trans
    (ModificationChain.isoMk_inv_app _ _ j)

/-- The pullback of the trivial shtuka is the trivial shtuka. On bundles this is the identification
of the pullback of `𝒪^n` with `𝒪^n`. -/
def pullbackTrivialIso (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
    (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
      Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
    (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j) :
    (GlobalShtuka.pullback Φ hΦ h).obj (trivial ha c n x) ≅ trivial ha c' n x' :=
  isoMk (ModificationChain.trivialIsoPullback Φ h).symm (by
    rw [pullback_obj_frobeniusIso, trivial_frobeniusIso, trivial_frobeniusIso, Iso.symm_hom,
      ModificationChain.trivialIsoPullback_inv_app, ModificationChain.trivialIsoPullback_inv_app]
    -- The bundles of the trivial chain are `𝒪^n` by definition.
    exact (Category.assoc _ _ _).trans
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_free_comp_map_pullbackFreeIso_hom
        ⟨hΦ⟩ _))

section

variable (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
  (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
    Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
  (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j) (j : Fin (m + 1))

@[simp] theorem pullbackTrivialIso_hom_hom_hom_app :
    (pullbackTrivialIso (n := n) Φ hΦ h).hom.hom.hom.app j = (pullbackFreeIso Φ _).hom :=
  (congrArg (ModificationChain.Hom.app · j) (isoMk_hom_hom_hom _ _)).trans
    (ModificationChain.trivialIsoPullback_inv_app Φ h j)

@[simp] theorem pullbackTrivialIso_inv_hom_hom_app :
    (pullbackTrivialIso (n := n) Φ hΦ h).inv.hom.hom.app j = (pullbackFreeIso Φ _).inv :=
  (congrArg (ModificationChain.Hom.app · j) (isoMk_inv_hom_hom _ _)).trans
    (ModificationChain.trivialIsoPullback_hom_app Φ h j)

end

variable (ha c n x) in
/-- The constant shtuka of the bundle `𝒪_X^n` on `X` is the trivial shtuka. -/
def ofBundleFreeIso : (ofBundle ha c n x).obj (FixedRank.free X n) ≅ trivial ha c n x :=
  -- The modifications of a constant shtuka are identities, by definition.
  isoTrivialMk (fun _ ↦ pullbackFreeIso (pullback.snd S.hom f) _)
    (fun _ ↦ Category.id_comp _) (by
      rw [ofBundle_obj_frobeniusIso]
      exact FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom _ _)

@[simp] theorem ofBundleFreeIso_hom_hom_hom_app (j : Fin (m + 1)) :
    (ofBundleFreeIso ha c n x).hom.hom.hom.app j =
      (pullbackFreeIso (pullback.snd S.hom f) _).hom :=
  isoTrivialMk_hom_hom_hom_app _ _ _ j

@[simp] theorem ofBundleFreeIso_inv_hom_hom_app (j : Fin (m + 1)) :
    (ofBundleFreeIso ha c n x).inv.hom.hom.app j =
      (pullbackFreeIso (pullback.snd S.hom f) _).inv :=
  isoTrivialMk_inv_hom_hom_app _ _ _ j

end Trivial

/-- Over a nonempty base `S`, a morphism of vector bundles on `X` is determined by the morphism of
their constant shtukas. -/
instance faithful_ofBundle [Nonempty S.left] : (ofBundle ha c n x).Faithful where
  map_injective {V W} u v huv := by
    have : Surjective S.hom := ⟨Function.surjective_to_subsingleton _⟩
    -- The components of `(ofBundle ha c n x).map u` are the pullback of `u`, by definition.
    exact ObjectProperty.hom_ext _
      ((FiniteLocallyFreeSheaf.pullback _).map_injective congr(($huv).hom.hom.app 0))

section Spec

variable {Ω : Type u} [CommRing Ω] [Algebra k Ω]
  {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)}

/-- Let `Ω` be a `k`-algebra with connected spectrum. If restriction of vector bundles to the opens
on which the modifications are defined is faithful, for instance if there are no legs or if `X` is a
smooth separated curve, every morphism between the constant shtukas over `Spec Ω` of two bundles on
`X` comes from a morphism of the bundles. -/
theorem full_ofBundle [PreconnectedSpace (PrimeSpectrum Ω)]
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (legsCompl c y j).ι).Faithful) :
    (ofBundle ha c n y).Full where
  map_surjective {V W} β := by
    -- All the bundles of a constant shtuka are, by definition, the pullback of the bundle on `X`,
    -- so the common value of `β` on them is a morphism of the shtukas with no legs. The structure
    -- map of `NoLegShtuka.ofBundle` is the component of `pullbackCompIsoOfEq`, by definition
    -- (`NoLegShtuka.ofBundle_obj_obj_str`), as is the Frobenius isomorphism of `ofBundle`.
    let b : (NoLegShtuka.ofBundle ha f _).obj V.obj ⟶ (NoLegShtuka.ofBundle ha f _).obj W.obj :=
      ObjectProperty.homMk
        { f := β.hom.hom.app 0
          h := by
            have h := frobeniusIso_hom_app_last β
            rw [ofBundle_obj_frobeniusIso, ofBundle_obj_frobeniusIso] at h
            exact h.symm.trans (congrArg (_ ≫ ·)
              (ModificationChain.app_eq_app_of_const hU β.hom.hom _ 0)) }
    obtain ⟨u, hu⟩ := (NoLegShtuka.ofBundle ha f _).map_surjective b
    refine ⟨ObjectProperty.homMk u, (forget ha c n y).map_injective
      (ModificationChain.hom_ext_of_app hU 0 ?_)⟩
    exact congr(($hu).hom.f)

/-- If there are no legs, every morphism between constant shtukas over a connected `Spec Ω` comes
from a morphism of the bundles. -/
instance full_ofBundle_of_isEmpty [PreconnectedSpace (PrimeSpectrum Ω)] [IsEmpty I] :
    (ofBundle ha c n y).Full :=
  full_ofBundle fun _ ↦ inferInstance

/-- **Automorphisms of the trivial shtuka.** Let `Ω` be a `k`-algebra with connected spectrum. If
restriction of vector bundles to the opens on which the modifications are defined is faithful, for
instance if there are no legs, the automorphism group of the trivial shtuka of rank `n` over
`Spec Ω` is `GL_n(Γ(X, 𝒪_X))`. A matrix of functions on `Spec Ω × X` commutes with the Frobenius
isomorphism only if its entries are functions on `X`. -/
def generalLinearGroupMulEquivAutTrivial [ConnectedSpace (PrimeSpectrum Ω)]
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (legsCompl c y j).ι).Faithful) :
    GL (Fin n) Γ(X, ⊤) ≃* Aut (trivial ha c n y) :=
  have : Nonempty (Over.mk (Spec.algebraMap k Ω)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum Ω))
  have := full_ofBundle (ha := ha) (n := n) hU
  (FixedRank.generalLinearGroupMulEquivAutFree X n).trans <|
    ((Functor.FullyFaithful.ofFullyFaithful (ofBundle ha c n y)).autMulEquivOfFullyFaithful
      (FixedRank.free X n)).trans (Aut.autMulEquivOfIso (ofBundleFreeIso ha c n y))

/-- The automorphism of the trivial shtuka given by a matrix `A` of functions on `X` acts on every
bundle `𝒪^n` by the pullback of `A` to `Spec Ω × X`. -/
@[simp] theorem generalLinearGroupMulEquivAutTrivial_apply_asIso_hom_hom_hom_app
    [ConnectedSpace (PrimeSpectrum Ω)]
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (legsCompl c y j).ι).Faithful)
    (A : GL (Fin n) Γ(X, ⊤)) (j : Fin (m + 1)) :
    (generalLinearGroupMulEquivAutTrivial (ha := ha) hU A).asIso.hom.hom.hom.app j =
      FiniteLocallyFreeSheaf.freeMatrixHom
        ((A.val.map (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom f).appTop).submatrix
          ULift.down ULift.down) := by
  -- On the `j`-th bundle the automorphism is the pullback of the automorphism of `𝒪_X^n`,
  -- conjugated by the identification of the pullback of `𝒪_X^n` with `𝒪^n`. This unfolds the group
  -- isomorphism, `ofBundle` and `ofBundleFreeIso`.
  have h : (generalLinearGroupMulEquivAutTrivial (ha := ha) hU A).asIso.hom.hom.hom.app j =
      (pullbackFreeIso (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom f) _).inv ≫
        (FiniteLocallyFreeSheaf.pullback _).map
          (FixedRank.generalLinearGroupMulEquivAutFree X n A).asIso.hom.hom ≫
        (pullbackFreeIso (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom f) _).hom := by
    rw [← ofBundleFreeIso_hom_hom_hom_app (ha := ha) (c := c) (x := y) j,
      ← ofBundleFreeIso_inv_hom_hom_app (ha := ha) (c := c) (x := y) j]
    rfl
  rw [h, FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom]
  exact (Iso.inv_comp_eq _).mpr
    (FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom _ _)

/-- The inverse of the automorphism of the trivial shtuka given by `A` acts by the pullback of
`A⁻¹`. -/
@[simp] theorem generalLinearGroupMulEquivAutTrivial_apply_asIso_inv_hom_hom_app
    [ConnectedSpace (PrimeSpectrum Ω)]
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (legsCompl c y j).ι).Faithful)
    (A : GL (Fin n) Γ(X, ⊤)) (j : Fin (m + 1)) :
    (generalLinearGroupMulEquivAutTrivial (ha := ha) hU A).asIso.inv.hom.hom.app j =
      FiniteLocallyFreeSheaf.freeMatrixHom
        (((A⁻¹).val.map (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom f).appTop).submatrix
          ULift.down ULift.down) := by
  rw [← generalLinearGroupMulEquivAutTrivial_apply_asIso_hom_hom_hom_app (ha := ha) hU, map_inv,
    Aut.inv_asIso, Iso.symm_hom]

end Spec

/-- **Global shtukas whose modifications extend to isomorphisms of bundles on `Spec Ω × X` come from
the curve.** Let `X` be proper over the finite field `k` and let `Ω` be a separably closed extension
of `k`. If every modification of a global shtuka over `Spec Ω` is the restriction of an isomorphism
of bundles on `Spec Ω × X`, the shtuka is the constant shtuka of a vector bundle on `X`. -/
theorem mem_essImage_ofBundle_of_modification_eq_map {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    [Algebra k Ω] [IsProper f] {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)}
    (E : GlobalShtuka ha c n y)
    (g : ∀ j : Fin m, (E.chain.bundle j.castSucc).obj ≅ (E.chain.bundle j.succ).obj)
    (hg : ∀ j, (E.chain.modification j).hom =
      (FiniteLocallyFreeSheaf.pullback (legsCompl c y j).ι).map (g j).hom) :
    (ofBundle ha c n y).essImage E := by
  have : Nonempty (Over.mk (Spec.algebraMap k Ω)).left :=
    inferInstanceAs (Nonempty (Spec (.of Ω)))
  obtain ⟨e, he⟩ := E.chain.exists_const_iso_of_modification_eq_map g hg
  let σ := FiniteLocallyFreeSheaf.pullback (partialFrobenius
    (IsPullback.of_hasPullback (Over.mk (Spec.algebraMap k Ω)).hom f).flip ha)
  -- The last bundle of `E`, with its structure of shtuka with no legs.
  let M : NoLegShtuka ha f (Over.mk (Spec.algebraMap k Ω)) :=
    ⟨{ a := (E.chain.bundle (Fin.last m)).obj
       str := σ.map (e.hom.app 0) ≫ E.frobeniusIso.hom },
      (isNoLegShtuka_iff _).mpr
        (inferInstanceAs (IsIso (σ.map (e.hom.app 0) ≫ E.frobeniusIso.hom)))⟩
  let V := (NoLegShtuka.ofBundle ha f _).objPreimage M
  let φ : (NoLegShtuka.ofBundle ha f _).obj V ≅ M :=
    (NoLegShtuka.ofBundle ha f _).objObjPreimageIso M
  -- By definition the bundle of `ofBundle V` is the pullback of `V`, with the component of
  -- `pullbackCompIsoOfEq` as structure map (`NoLegShtuka.ofBundle_obj_obj_str`), and the bundle
  -- of `M` is the last bundle of `E`, with the structure map chosen above.
  let φ' : (FiniteLocallyFreeSheaf.pullback (pullback.snd _ f)).obj V ≅
      (E.chain.bundle (Fin.last m)).obj :=
    (ObjectProperty.ι _ ⋙ Endofunctor.Algebra.forget _).mapIso φ
  have hφ : (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (partialFrobenius_fst
      (IsPullback.of_hasPullback _ f).flip ha)).hom.app V ≫ φ'.hom =
        σ.map φ'.hom ≫ σ.map (e.hom.app 0) ≫ E.frobeniusIso.hom := φ.hom.hom.h.symm
  have hV : FiniteLocallyFreeSheaf.isConstantRank X n V :=
    (NoLegShtuka.isConstantRank_ofBundle_obj_iff (ha := ha) _ V n).mp
      ((FiniteLocallyFreeSheaf.isConstantRank _ n).prop_of_iso φ'.symm
        (E.chain.bundle _).property)
  let ψ : (FixedRank.pullback (pullback.snd _ f)).obj ⟨V, hV⟩ ≅ E.chain.bundle (Fin.last m) :=
    ObjectProperty.isoMk _ φ'
  let e' := (ModificationChain.const n (legsCompl c y)).mapIso ψ ≪≫ e
  have h₀ : e'.hom.app 0 = φ'.hom ≫ e.hom.app 0 := ModificationChain.comp_app _ _ 0
  have h₁ : e'.hom.app (Fin.last m) = φ'.hom :=
    (ModificationChain.comp_app _ _ _).trans
      ((congrArg (_ ≫ ·) he).trans (Category.comp_id _))
  refine ⟨⟨V, hV⟩, ⟨isoMk e' ?_⟩⟩
  rw [ofBundle_obj_frobeniusIso, h₀, h₁]
  exact hφ.trans ((σ.map_comp_assoc _ _ _).symm)

/-- **Global shtukas without legs come from the curve.** Let `X` be proper over the finite field `k`
and let `Ω` be a separably closed extension of `k`. If the modifications are defined everywhere, in
particular if there are no legs, every global shtuka over `Spec Ω` is the constant shtuka of a
vector bundle on `X`. For `X = Spec k` this is a form of Lang's theorem for `GL_n`. -/
theorem essSurj_ofBundle {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f]
    {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)} (hU : ∀ j, legsCompl c y j = ⊤) :
    (ofBundle ha c n y).EssSurj where
  mem_essImage E :=
    have (j : Fin m) := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (hU j)
    mem_essImage_ofBundle_of_modification_eq_map E (fun j ↦
      (FiniteLocallyFreeSheaf.pullback (legsCompl c y j).ι).preimageIso (E.chain.modification j))
      (by simp)

/-- Let `X` be finite over the finite field `k` and let `Ω` be a separably closed extension of `k`.
If the modifications are defined everywhere, in particular if there are no legs, every global shtuka
over `Spec Ω` is trivial. -/
theorem nonempty_iso_trivial {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsFinite f]
    {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)} (hU : ∀ j, legsCompl c y j = ⊤)
    (E : GlobalShtuka ha c n y) : Nonempty (E ≅ trivial ha c n y) := by
  have := essSurj_ofBundle (ha := ha) (n := n) hU
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsFinite (X ↘ Spec (.of k)) := ‹IsFinite f›
  obtain ⟨e⟩ := FixedRank.nonempty_iso_free_of_isFinite k ((ofBundle ha c n y).objPreimage E)
  exact ⟨((ofBundle ha c n y).objObjPreimageIso E).symm ≪≫ (ofBundle ha c n y).mapIso e ≪≫
    ofBundleFreeIso ha c n y⟩

/-- Let `X` be proper over the finite field `k` and let `Ω` be a separably closed extension of `k`.
If the modifications are defined everywhere, in particular if there are no legs, the constant shtuka
functor is an equivalence from the vector bundles of rank `n` on `X` to the global shtukas of rank
`n` over `Spec Ω`. -/
theorem isEquivalence_ofBundle {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f]
    {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)} (hU : ∀ j, legsCompl c y j = ⊤) :
    (ofBundle ha c n y).IsEquivalence where
  faithful :=
    have : Nonempty (Over.mk (Spec.algebraMap k Ω)).left :=
      inferInstanceAs (Nonempty (Spec (.of Ω)))
    inferInstance
  full := full_ofBundle fun j ↦
    have := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (hU j)
    inferInstance
  essSurj := essSurj_ofBundle hU

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
