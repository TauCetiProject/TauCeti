/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Descent
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# Descent of the multiplicative level problem

A multiplicative level structure of level `N` on an elliptic curve `E/S` is a closed immersion of
group schemes `μ_{N,S} ↪ E[N]`. This file proves that such structures satisfy fpqc descent, and
deduces that relative representability, properties of the representing schemes, and rigidity of the
multiplicative level problem over `Ell/B` may be checked over `Ell/B'` for a surjective, flat and
quasi-compact `B' ⟶ B`.

Let `f : X ⟶ Y` be an arrow of `Ell/B` which is surjective, flat and quasi-compact on bases, and let
`β : μ_N ↪ E_X[N]` be a level structure on `X` whose pull-backs along any two arrows `Z ⇉ X`
equalised by `f` agree. The projection from `μ_N` over the base of `X` to `μ_N` over the base of `Y`
is a base change of `f`, hence an effective epimorphism, and the hypothesis on `β` says that `β`,
followed by `E_X[N] ⟶ E_Y[N]`, is constant on its fibres. It therefore descends to a morphism
`α : μ_N ⟶ E_Y[N]`, whose base change is `β`. Being a homomorphism and being a closed immersion both
descend, so `α` is a level structure on `Y`.

The multiplicative level problem over `Ell/B` restricts to the one over `Ell/B'`
(`ModuliProblem.multiplicativeLevelRestrictIso`), so the general descent theorems for moduli
problems apply. They reduce the study of the problem where `N` is invertible to a base with a
primitive `N`-th root of unity.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelRestrictIso p`: the formation of the
  multiplicative level problem commutes with change of the base scheme.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isMonHom_of_muHomPullback`: a morphism
  `μ_N ⟶ E[N]` is a homomorphism if it is one after a surjective flat base change.
* `TauCeti.AlgebraicGeometry.ModuliProblem.satisfiesFpqcDescent_multiplicativeLevel`: multiplicative
  level structures satisfy fpqc descent.
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_relRepData_multiplicativeLevel_of_cover`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_multiplicativeLevel_iff_of_cover` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_multiplicativeLevel_iff_of_cover`: relative
  representability, properties of the representing schemes, and rigidity descend from `Ell/B'`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4: moduli problems over
  `Ell`.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII: flat descent.
* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, pp. 95–96: the multiplicative marking `μ_N ↪ E[N]`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S} (N : ℕ) [NeZero N]
  (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)

include hg h0 in
/-- **Homomorphisms `μ_N ⟶ E[N]` descend along flat covers.** A morphism `α : μ_{N,S} ⟶ E[N]` over
`S` is a homomorphism if its base change along a surjective and flat `S' ⟶ S` is. -/
theorem isMonHom_of_muHomPullback [Surjective f] [Flat f]
    (α : (GroupScheme.mu S N).X ⟶ (E.torsion N).X) [IsMonHom (muHomPullback N hg h0 α)] :
    IsMonHom α := by
  let β := muHomPullback N hg h0 α
  have hπ := GroupScheme.isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f
  have hη : η[(E'.torsion N).X].left ≫ torsionMap N hg h0 = f ≫ η[(E.torsion N).X].left :=
    Over.one_left_comp_of_mul_left_comp (torsionMap_hom N hg h0) (mul_left_torsionMap N hg h0)
  have : Epi f := Flat.epi_of_flat_of_surjective f
  constructor
  · ext1
    rw [← cancel_epi f, Over.comp_left, ← hη, ← Over.one_hom_left β,
      ← GroupScheme.one_left_diagonalizableBaseChangeMap_assoc, Category.assoc,
      muHomPullback_left_torsionMap]
  · -- `μ_{N,S'} ×_{S'} μ_{N,S'} ⟶ μ_{N,S} ×_S μ_{N,S}` is a base change of `f`, so it is epi
    have hπ₂ := IsPullback.pullback_map hπ.flip hπ.flip
    have h₁ : Surjective _ := MorphismProperty.of_isPullback hπ₂ ‹Surjective f›
    have h₂ : Flat _ := MorphismProperty.of_isPullback hπ₂ ‹Flat f›
    have := Flat.epi_of_flat_of_surjective (pullback.map _ _ _ _ _ _ f hπ.flip.w hπ.flip.w)
    ext1
    refine (cancel_epi (pullback.map _ _ _ _ _ _ f hπ.flip.w hπ.flip.w)).mp ?_
    rw [Over.comp_left, Over.comp_left, Over.tensorHom_left,
      ← GroupScheme.mul_left_diagonalizableBaseChangeMap_assoc,
      ← muHomPullback_left_torsionMap N hg h0, Over.mul_hom_left_assoc β, mul_left_torsionMap]
    have hβ : β.left ≫ torsionMap N hg h0 =
        GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f ≫ α.left :=
      muHomPullback_left_torsionMap N hg h0 α
    simp only [← Category.assoc, pullback.map_comp, hβ, Category.id_comp, Category.comp_id]

end EllipticCurveGeom

namespace ModuliProblem

open EllipticCurveGeom

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

variable {B N} in
/-- The sheaf condition on the level of points of `μ_N`. Let `f : X ⟶ Y` be an arrow of `Ell/B` and
let `β : μ_N ⟶ E_X[N]` be a morphism whose base changes along any two arrows `Z ⇉ X` equalised by
`f` agree. Then `β`, followed by `E_X[N] ⟶ E_Y[N]`, takes the same value on two points of `μ_N` over
the base of `X`, with values in the base of `Z`, which agree in `μ_N` over the base of `Y`. -/
private theorem comp_left_torsionMap_eq_of_comp_eq {X Y Z : EllObj B} (f : X ⟶ Y)
    (β : (GroupScheme.mu X.base N).X ⟶ (X.curve.torsion N).X) (q : Z ⟶ Y)
    {a₁ a₂ : Z.base ⟶ (GroupScheme.mu X.base N).X.left}
    (ha : a₁ ≫ GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f.base =
      a₂ ≫ GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f.base)
    (hq : a₁ ≫ (GroupScheme.mu X.base N).X.hom ≫ f.base = q.base)
    (hβ : ∀ g₁ g₂ : Z ⟶ X, g₁ ≫ f = g₂ ≫ f →
      muHomPullback N g₁.isPullback g₁.zero_total β =
        muHomPullback N g₂.isPullback g₂.zero_total β) :
    a₁ ≫ β.left ≫ torsionMap N f.isPullback f.zero_total =
      a₂ ≫ β.left ≫ torsionMap N f.isPullback f.zero_total := by
  have hπ := GroupScheme.isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f.base
  have hW := GroupScheme.isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) q.base
  have hq' : a₂ ≫ (GroupScheme.mu X.base N).X.hom ≫ f.base = q.base := by
    rw [← hq, ← hπ.w, reassoc_of% ha]
  -- the section `t` of `μ_N` over the base of `Z` which gives rise to both `a₁` and `a₂`
  let t := hW.lift (a₁ ≫ GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f.base)
    (𝟙 _) (by rw [Category.assoc, hπ.w, hq, Category.id_comp])
  have key (a : Z.base ⟶ (GroupScheme.mu X.base N).X.left)
      (haπ : a ≫ GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f.base =
        a₁ ≫ GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f.base)
      (g : Z ⟶ X) (hg : g.base = a ≫ (GroupScheme.mu X.base N).X.hom) (hgf : g ≫ f = q) :
      a ≫ β.left ≫ (X.curve.torsionι N).left ≫ f.total =
        t ≫ (muHomPullback N g.isPullback g.zero_total β).left ≫
          (Z.curve.torsionι N).left ≫ q.total := by
    have ht : t ≫ GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) g.base = a := by
      refine hπ.hom_ext ?_ ?_
      · rw [Category.assoc, ← GroupScheme.diagonalizableBaseChangeMap_comp, ← EllObj.comp_base,
          hgf, haπ]
        exact hW.lift_fst _ _ _
      · rw [Category.assoc, GroupScheme.diagonalizableBaseChangeMap_hom, hg]
        exact hW.lift_snd_assoc _ _ _ _
    rw [← hgf, EllObj.comp_total, muHomPullback_left_torsionι_assoc, reassoc_of% ht]
  have hg₁ := EllObj.Hom.lift_comp f q (a₁ ≫ (GroupScheme.mu X.base N).X.hom)
    ((Category.assoc _ _ _).trans hq)
  have hg₂ := EllObj.Hom.lift_comp f q (a₂ ≫ (GroupScheme.mu X.base N).X.hom)
    ((Category.assoc _ _ _).trans hq')
  rw [← cancel_mono (Y.curve.torsionι N).left]
  simp only [Category.assoc, torsionMap_torsionι]
  rw [key a₁ rfl _ (EllObj.Hom.lift_base _ _ _ _) hg₁, hβ _ _ (hg₁.trans hg₂.symm),
    key a₂ ha.symm _ (EllObj.Hom.lift_base _ _ _ _) hg₂]

/-- **Descent for multiplicative level structures.** For an arrow `X ⟶ Y` of `Ell/B` which is
surjective, flat and quasi-compact on bases, a closed immersion of group schemes `μ_N ↪ E_X[N]`
whose pull-backs agree on every `Z ⇉ X` equalised by `X ⟶ Y` comes from a unique closed immersion
of group schemes `μ_N ↪ E_Y[N]`. -/
theorem satisfiesFpqcDescent_multiplicativeLevel :
    (multiplicativeLevel B N).SatisfiesFpqcDescent := by
  refine ⟨fun X Y f _ _ _ ↦ ?_⟩
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  let π := GroupScheme.diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f.base
  let τ := torsionMap N f.isPullback f.zero_total
  have hπ : IsPullback π _ _ f.base := GroupScheme.isPullback_diagonalizableBaseChangeMap _ f.base
  have h₁ : Surjective π := MorphismProperty.of_isPullback hπ.flip ‹_›
  have h₂ : Flat π := MorphismProperty.of_isPullback hπ.flip ‹_›
  have h₃ : QuasiCompact π := MorphismProperty.of_isPullback hπ.flip ‹_›
  obtain ⟨⟨β, hβ, hβ'⟩, rfl⟩ := (multiplicativeLevelEquiv X).symm.surjective x
  -- `β` followed by `E'[N] ⟶ E[N]` descends along `μ_{N,S'} ⟶ μ_{N,S}`
  have hdesc {W : Scheme.{u}} (a₁ a₂ : W ⟶ (GroupScheme.mu X.base N).X.left)
      (ha : a₁ ≫ π = a₂ ≫ π) : a₁ ≫ β.left ≫ τ = a₂ ≫ β.left ≫ τ := by
    let k : W ⟶ Y.base := a₁ ≫ (GroupScheme.mu X.base N).X.hom ≫ f.base
    refine comp_left_torsionMap_eq_of_comp_eq f β (Y.baseChangeFunctorHom (Over.mk k)) ha
      (EllObj.baseChangeFunctorHom_base _).symm fun g₁ g₂ hg ↦ ?_
    simpa using congrArg (fun x ↦ (multiplicativeLevelEquiv _ x).val) (hx g₁ g₂ hg)
  let d : (GroupScheme.mu Y.base N).X.left ⟶ (Y.curve.torsion N).X.left :=
    EffectiveEpi.desc π (β.left ≫ τ) fun a₁ a₂ h ↦ hdesc a₁ a₂ h
  have hd : π ≫ d = β.left ≫ τ := EffectiveEpi.fac _ _ _
  let α : (GroupScheme.mu Y.base N).X ⟶ (Y.curve.torsion N).X := Over.homMk d <| by
    rw [← cancel_epi π, reassoc_of% hd, torsionMap_hom, Over.w_assoc,
      GroupScheme.diagonalizableBaseChangeMap_hom]
  have hα : π ≫ α.left = β.left ≫ τ := hd
  have hαβ : muHomPullback N f.isPullback f.zero_total α = β := by
    refine ((eq_muHomPullback_iff N f.isPullback f.zero_total α β).mpr ?_).symm
    rw [reassoc_of% hα, torsionMap_torsionι]
  have : IsMonHom (muHomPullback N f.isPullback f.zero_total α) := hαβ ▸ hβ
  -- closed immersions descend along the base change `E'[N] ⟶ E[N]` of `f.base`
  have hτ := isPullback_torsionMap N f.isPullback f.zero_total
  have hα' : IsClosedImmersion α.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_muHomPullback N f.isPullback f.zero_total α).flip
    ⟨⟨MorphismProperty.of_isPullback hτ.flip ‹_›, MorphismProperty.of_isPullback hτ.flip ‹_›⟩,
      MorphismProperty.of_isPullback hτ.flip ‹_›⟩ (hαβ ▸ hβ')
  refine ⟨(multiplicativeLevelEquiv Y).symm ⟨α, isMonHom_of_muHomPullback N f.isPullback
    f.zero_total α, hα'⟩,
    (multiplicativeLevelEquiv X).injective (Subtype.ext ?_), fun α' hα₀ ↦
      (multiplicativeLevelEquiv Y).injective (Subtype.ext (Over.OverMorphism.ext ?_))⟩
  · simpa using hαβ
  · have h := congrArg (fun x ↦ (multiplicativeLevelEquiv X x).val) hα₀
    simp only [multiplicativeLevelEquiv_map, Equiv.apply_symm_apply] at h
    rw [Equiv.apply_symm_apply, ← cancel_epi π, hα, ← h]
    exact (muHomPullback_left_torsionMap N f.isPullback f.zero_total _).symm

variable {B N}

/-- Regarding an arrow `φ` of `Ell/B'` as an arrow of `Ell/B` does not change the base change of
morphisms `μ_N ⟶ E[N]` along `φ`. -/
private theorem muHomPullback_map {B' : Scheme.{u}} (p : B' ⟶ B) {X Y : EllObj B'} (φ : X ⟶ Y)
    (α : (GroupScheme.mu Y.base N).X ⟶ (Y.curve.torsion N).X) :
    muHomPullback N ((EllObj.map p).map φ).isPullback ((EllObj.map p).map φ).zero_total α =
      muHomPullback N φ.isPullback φ.zero_total α :=
  rfl

/-- The restriction of the multiplicative level problem over `Ell/B` along `B' ⟶ B` is the
multiplicative level problem over `Ell/B'`. -/
noncomputable def multiplicativeLevelRestrictIso {B' : Scheme.{u}} (p : B' ⟶ B) :
    (multiplicativeLevel B N).restrict p ≅ multiplicativeLevel B' N :=
  NatIso.ofComponents
    (fun X ↦ ((multiplicativeLevelEquiv ((EllObj.map p).obj X.unop)).trans
      (multiplicativeLevelEquiv X.unop).symm).toIso)
    fun {X Y} φ ↦ by
      ext α
      refine (multiplicativeLevelEquiv Y.unop).injective (Subtype.ext ?_)
      -- both sides are the base change along `φ` of the closed immersion `a` underlying `α`. The
      -- type of `a` is written over `X`; it is the one over `(EllObj.map p).obj X` by definition of
      -- `EllObj.map`, which `simp` does not unfold when cancelling the equivalences
      let a : {a : (GroupScheme.mu X.unop.base N).X ⟶ (X.unop.curve.torsion N).X //
          IsMonHom a ∧ IsClosedImmersion a.left} :=
        multiplicativeLevelEquiv ((EllObj.map p).obj X.unop) α
      have h₁ : (multiplicativeLevelEquiv ((EllObj.map p).obj Y.unop)
          ((multiplicativeLevel B N).map ((EllObj.map p).map φ.unop).op α)).val =
            muHomPullback N φ.unop.isPullback φ.unop.zero_total a.val := by
        rw [multiplicativeLevelEquiv_map]
        exact muHomPullback_map p φ.unop a.val
      have h₂ : (multiplicativeLevelEquiv Y.unop ((multiplicativeLevel B' N).map φ.unop.op
          ((multiplicativeLevelEquiv X.unop).symm a))).val =
            muHomPullback N φ.unop.isPullback φ.unop.zero_total a.val := by
        rw [multiplicativeLevelEquiv_map, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans (h₁.trans h₂.symm)

/-- The comparison `multiplicativeLevelRestrictIso p` does not change the closed immersion
`μ_N ↪ E[N]`. -/
@[simp]
theorem multiplicativeLevelEquiv_multiplicativeLevelRestrictIso_hom_app {B' : Scheme.{u}}
    (p : B' ⟶ B) (X : EllObj B') (α : ((multiplicativeLevel B N).restrict p).obj (op X)) :
    multiplicativeLevelEquiv X ((multiplicativeLevelRestrictIso p).hom.app (op X) α) =
      multiplicativeLevelEquiv ((EllObj.map p).obj X) α :=
  Equiv.apply_symm_apply _ _

/-- The inverse of the comparison `multiplicativeLevelRestrictIso p` does not change the closed
immersion `μ_N ↪ E[N]`. -/
@[simp]
theorem multiplicativeLevelEquiv_multiplicativeLevelRestrictIso_inv_app {B' : Scheme.{u}}
    (p : B' ⟶ B) (X : EllObj B') (α : (multiplicativeLevel B' N).obj (op X)) :
    multiplicativeLevelEquiv ((EllObj.map p).obj X)
        ((multiplicativeLevelRestrictIso p).inv.app (op X) α) =
      multiplicativeLevelEquiv X α :=
  Equiv.apply_symm_apply _ _

section Cover

variable {B' : Scheme.{u}}

/-- **Relative representability of the multiplicative level problem is local on the base.** Let
`p : B' ⟶ B` be surjective, flat and quasi-compact. If the multiplicative level problem over
`Ell/B'` is relatively representable by schemes affine over the base, so is the one over `Ell/B`. -/
theorem exists_relRepData_multiplicativeLevel_of_cover (p : B' ⟶ B) [Surjective p] [Flat p]
    [QuasiCompact p] (D' : (multiplicativeLevel B' N).RelRepData)
    (hD' : D'.HasProperty @IsAffineHom) :
    ∃ D : (multiplicativeLevel B N).RelRepData, D.HasProperty @IsAffineHom :=
  (satisfiesFpqcDescent_multiplicativeLevel B N).exists_relRepData_of_restrict p
    (D'.ofIso (multiplicativeLevelRestrictIso p).symm)
    ((RelRepData.hasProperty_iff _).mpr fun X ↦ by
      rw [RelRepData.ofIso_rep]
      exact D'.hasProperty_iff.mp hD' X)

/-- **Properties of the multiplicative level problem are local on the base.** Let `p : B' ⟶ B` be
surjective, flat and quasi-compact, and let `W` be a property of morphisms which respects
isomorphisms and descends along such morphisms, for instance being finite or étale. The
multiplicative level problem has `W` over `Ell/B` exactly when it has `W` over `Ell/B'`. -/
theorem hasProperty_multiplicativeLevel_iff_of_cover (p : B' ⟶ B) [Surjective p] [Flat p]
    [QuasiCompact p]
    (D : (multiplicativeLevel B N).RelRepData) (D' : (multiplicativeLevel B' N).RelRepData)
    (W : MorphismProperty Scheme.{u}) [W.RespectsIso]
    [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    D'.HasProperty W ↔ D.HasProperty W :=
  (D'.hasProperty_iff_of_iso (D.restrict p) (multiplicativeLevelRestrictIso p).symm W).trans
    (D.hasProperty_restrict_iff p (D.restrict p) W)

/-- **Rigidity of the multiplicative level problem is local on the base**: for `p : B' ⟶ B`
surjective and flat, the multiplicative level problem is rigid over `Ell/B` exactly when it is rigid
over `Ell/B'`. -/
theorem isRigid_multiplicativeLevel_iff_of_cover (p : B' ⟶ B) [Surjective p] [Flat p] :
    (multiplicativeLevel B' N).IsRigid ↔ (multiplicativeLevel B N).IsRigid :=
  Iff.trans ⟨.of_hom (multiplicativeLevelRestrictIso p).hom,
    .of_hom (multiplicativeLevelRestrictIso p).inv⟩ (isRigid_restrict_iff p)

end Cover

end ModuliProblem

end TauCeti.AlgebraicGeometry
