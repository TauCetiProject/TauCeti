/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Fixed
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.RelativeSpec.Coequalizer
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Etale.PartialFrobenius.Descent

/-!
# Drinfeld's lemma for finite étale covers of `X × Spec Ω`

Let `K` be a finite field, `X` a scheme over `K`, `Ω` an algebraically closed extension of `K`, and
`S = X ×_K Spec Ω`. The partial Frobenius `id × Frob_Ω` of `S` lies over the identity of `X`, so the
base change to `S` of a finite étale cover of `X` is a finite étale cover of `S` equivariant for the
partial Frobenius. This file proves that base change is an equivalence from the finite étale covers
of `X` to the finite étale covers of `S` equivariant for the partial Frobenius
(`TauCeti.FiniteEtaleScheme.isEquivalence_pullbackEquivariant_partialFrobenius`). No hypothesis on
`X` is needed.

The quotient of an equivariant cover `T` is its quotient by the endomorphism among the schemes
affine over `X`, a relative coequalizer. Over an affine open of `X` its functions are the functions
on `T` fixed by the partial Frobenius, and Drinfeld's lemma for algebras
(`TauCeti.PartialFrobenius.isPushout_of_forall_mem_range_iff`) shows that `T` is the base change of
the quotient. Finiteness and étaleness of the quotient follow by faithfully flat descent. For full
faithfulness, `X` itself is the quotient of `S` by the partial Frobenius
(`AlgebraicGeometry.Scheme.isIso_relativeCoequalizerToBase_partialFrobenius`).

## Main results

* `TauCeti.FiniteEtaleScheme.isEquivalence_pullbackEquivariant_partialFrobenius`: Drinfeld's lemma
  for the product of a scheme with a geometric point.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemmas 8.5 and 8.11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {p : ℕ} [Fact p.Prime] {K Ω : Type u} [Field K] [CharP K p] [Field Ω]
  {S X : Scheme.{u}} {fst : S ⟶ X} {snd : S ⟶ Spec (.of Ω)} {f : X ⟶ Spec (.of K)}
  {g : Spec (.of Ω) ⟶ Spec (.of K)}

section Cover

variable [IsAffineHom fst] (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card K = p ^ a)
  (T : Equivariant (Scheme.partialFrobenius h ha))

omit [IsAffineHom fst] in
private theorem act_comp_hom_comp : T.act ≫ T.cover.obj.hom ≫ fst =
    𝟙 T.cover.obj.left ≫ T.cover.obj.hom ≫ fst := by
  rw [T.act_hom_assoc, Scheme.partialFrobenius_fst, Category.id_comp]

/-- The scheme descended from a finite étale cover with a partial Frobenius: the relative quotient
of the total space by the partial Frobenius, affine over `X`. -/
private noncomputable abbrev quotientToBase : Scheme.relativeCoequalizer T.act (𝟙 _)
    (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T) ⟶ X :=
  Scheme.relativeCoequalizerToBase T.act (𝟙 _) (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T)

/-- The quotient map by the partial Frobenius. -/
private noncomputable abbrev quotientπ : T.cover.obj.left ⟶ Scheme.relativeCoequalizer T.act (𝟙 _)
    (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T) :=
  Scheme.relativeCoequalizerπ T.act (𝟙 _) (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T)

omit [IsAffineHom fst] in
/-- On functions, the endomorphism of a cover is semilinear for the partial Frobenius. -/
private theorem app_comp_act_appLE (V : S.Opens) (e e') :
    T.cover.obj.hom.app V ≫ T.act.appLE (T.cover.obj.hom ⁻¹ᵁ V) (T.cover.obj.hom ⁻¹ᵁ V) e =
      (Scheme.partialFrobenius h ha).appLE V V e' ≫ T.cover.obj.hom.app V := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact Scheme.Hom.congr_appLE _ T.act_hom _ _ _ _

omit [IsAffineHom fst] in
/-- The endomorphism of a cover is injective on functions, since it is flat and surjective as a base
change of the Frobenius of `Spec Ω`. -/
private theorem act_appLE_injective (U : X.Opens)
    (e : T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U ≤ T.act ⁻¹ᵁ T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :
    Function.Injective (T.act.appLE _ _ e) := by
  have hF := Scheme.isPullback_partialFrobenius h ha
  obtain ⟨_, _⟩ := hF.flat_and_surjective_fst_of_subsingleton
  have : QuasiCompact (Scheme.partialFrobenius h ha) :=
    MorphismProperty.of_isPullback hF.flip (inferInstanceAs (QuasiCompact (_ : Spec _ ⟶ Spec _)))
  have : QuasiCompact T.act := MorphismProperty.of_isPullback T.isPullback.flip ‹_›
  have : Flat T.act := MorphismProperty.of_isPullback T.isPullback.flip ‹_›
  have : Surjective T.act := MorphismProperty.of_isPullback T.isPullback.flip ‹_›
  have hU : T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U = T.act ⁻¹ᵁ T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, act_comp_hom_comp,
      Category.id_comp]
  refine (Scheme.Hom.appLE_congr T.act e rfl hU fun φ ↦ Function.Injective φ).mpr ?_
  rw [Scheme.Hom.appLE_eq_app]
  exact T.act.app_injective _

/-- Over an affine open of `X`, the functions on a finite étale cover with a partial Frobenius are
the base change of the functions on its quotient. -/
private theorem isPushout_quotientπ_appLE [IsAlgClosed Ω] {U : X.Opens} (hU : IsAffineOpen U)
    (e : T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U ≤ quotientπ h ha T ⁻¹ᵁ quotientToBase h ha T ⁻¹ᵁ U) :
    IsPushout (fst.app U) ((quotientToBase h ha T).app U) (T.cover.obj.hom.app (fst ⁻¹ᵁ U))
      ((quotientπ h ha T).appLE _ _ e) := by
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : S.Over (Spec (.of Ω)) := ⟨snd⟩
  let : Algebra K Ω := (Spec.preimage g).hom.toAlgebra
  have h' : IsPullback fst (S ↘ Spec (.of Ω)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := by
    rwa [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hS : IsAffineOpen (fst ⁻¹ᵁ U) := hU.preimage fst
  have hF : fst ⁻¹ᵁ U ≤ Scheme.partialFrobenius h ha ⁻¹ᵁ fst ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, Scheme.partialFrobenius_fst]
  have hT : T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U ≤ T.act ⁻¹ᵁ T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, act_comp_hom_comp,
      Category.id_comp]
  let : Algebra K Γ(X, U) := X.algebraOfOver K U
  let : Algebra Ω Γ(S, fst ⁻¹ᵁ U) := S.algebraOfOver Ω (fst ⁻¹ᵁ U)
  algebraize [(fst.app U).hom, (T.cover.obj.hom.app (fst ⁻¹ᵁ U)).hom,
    ((quotientToBase h ha T).app U).hom, ((quotientπ h ha T).appLE _ _ e).hom,
    (fst.app U).hom.comp (algebraMap K _),
    (T.cover.obj.hom.app (fst ⁻¹ᵁ U)).hom.comp (algebraMap Ω _),
    (T.cover.obj.hom.app (fst ⁻¹ᵁ U)).hom.comp (fst.app U).hom]
  have : IsScalarTower K Ω Γ(S, fst ⁻¹ᵁ U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app fst U h'.toCommSq
  have : Algebra.IsPushout K Ω Γ(X, U) Γ(S, fst ⁻¹ᵁ U) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen h' hU
  have hψ := app_comp_act_appLE h ha T (fst ⁻¹ᵁ U) hT hF
  let φ : Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) →ₐ[Γ(X, U)]
      Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    { (T.act.appLE _ _ hT).hom with
      commutes' x := congr($hψ (fst.app U x)).trans
        congr(T.cover.obj.hom.app _ $(Scheme.app_comp_partialFrobenius_appLE_apply h ha U hF x)) }
  have : IsScalarTower Γ(X, U) Γ(Scheme.relativeCoequalizer _ _ _ (act_comp_hom_comp h ha T),
      quotientToBase h ha T ⁻¹ᵁ U) Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    .of_algebraMap_eq fun x ↦ congr($(Scheme.Hom.comp_app _ fst U) x).symm.trans
      (Scheme.relativeCoequalizerToBase_app_comp_relativeCoequalizerπ_appLE_apply
        T.act (𝟙 _) _ (act_comp_hom_comp h ha T) U e x).symm
  have : Module.Finite Γ(S, fst ⁻¹ᵁ U) Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    IsFinite.finite_app _ _ hS
  have : Algebra.Etale Γ(S, fst ⁻¹ᵁ U) Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    (Scheme.Hom.appLE_eq_app T.cover.obj.hom ▸
      T.cover.obj.hom.etale_appLE hS (hS.preimage _) le_rfl :
        (T.cover.obj.hom.app (fst ⁻¹ᵁ U)).hom.Etale)
  exact CommRingCat.isPushout_iff_isPushout.mpr
    (PartialFrobenius.isPushout_of_forall_mem_range_iff K Ω Γ(S, fst ⁻¹ᵁ U) (φ := φ)
      (fun c ↦ congr($hψ (algebraMap Ω Γ(S, fst ⁻¹ᵁ U) c)).trans congr(T.cover.obj.hom.app _
        $(Scheme.partialFrobenius_appLE_baseRingToStructurePresheaf h ha hF c)))
      (act_appLE_injective h ha T U hT)
      (Scheme.relativeCoequalizerπ_appLE_injective T.act (𝟙 _) (T.cover.obj.hom ≫ fst) _ U)
      fun _ ↦ Scheme.mem_range_relativeCoequalizerπ_id_appLE _ T.act _ U hT)

/-- A finite étale cover with a partial Frobenius is the base change of its quotient. -/
private theorem isPullback_quotientπ [IsAlgClosed Ω] :
    IsPullback T.cover.obj.hom (quotientπ h ha T) fst (quotientToBase h ha T) :=
  .of_forall_isPushout_app (Scheme.relativeCoequalizerπ_toBase _ _ _ _).symm fun U ↦
    isPushout_quotientπ_appLE h ha T U.property _

end Cover

variable (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card K = p ^ a)

/-- The endomorphism of the base change `Y ×_X S` is the partial Frobenius of
`Y ×_K Spec Ω`. -/
private theorem partialFrobenius_paste (Y : FiniteEtaleScheme X) :
    Scheme.partialFrobenius ((IsPullback.of_hasPullback Y.obj.hom fst).paste_vert h) ha =
      pullbackAct fst (Scheme.partialFrobenius_fst h ha) Y := by
  apply ((IsPullback.of_hasPullback Y.obj.hom fst).paste_vert h).hom_ext
  · rw [Scheme.partialFrobenius_fst, pullbackAct_fst]
  · rw [Scheme.partialFrobenius_snd, pullbackAct_snd_assoc, Scheme.partialFrobenius_snd,
      Category.assoc]

/-- A morphism over `S` between base changes to `S` of finite étale `X`-schemes which commutes with
the partial Frobenius descends to `X`, since `Y` is the quotient of `Y ×_X S` by its partial
Frobenius. -/
private theorem exists_comp_eq_of_pullbackAct_comp_eq {Y Y' : FiniteEtaleScheme X}
    (α : Limits.pullback Y.obj.hom fst ⟶ Limits.pullback Y'.obj.hom fst)
    (hα : α ≫ pullback.snd _ _ = pullback.snd _ _)
    (hact : pullbackAct fst (Scheme.partialFrobenius_fst h ha) Y ≫ α =
      α ≫ pullbackAct fst (Scheme.partialFrobenius_fst h ha) Y') :
    ∃ β : Y.obj.left ⟶ Y'.obj.left,
      β ≫ Y'.obj.hom = Y.obj.hom ∧ pullback.fst _ _ ≫ β = α ≫ pullback.fst _ _ := by
  have hY := (IsPullback.of_hasPullback Y.obj.hom fst).paste_vert h
  have : IsAffineHom (pullback.fst Y.obj.hom fst) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hY.flip inferInstance
  -- Over `Y`, the morphism `α` is a morphism from `Y ×_X S` to `Y' ×_X Y`.
  let u : Limits.pullback Y.obj.hom fst ⟶ Limits.pullback Y'.obj.hom Y.obj.hom :=
    pullback.lift (α ≫ pullback.fst _ _) (pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hα, pullback.condition])
  have hu : Scheme.partialFrobenius hY ha ≫ u = 𝟙 _ ≫ u := by
    rw [partialFrobenius_paste h]
    apply pullback.hom_ext
    · simp [u, reassoc_of% hact]
    · simp [u]
  have := Scheme.isIso_relativeCoequalizerToBase_partialFrobenius hY ha
  let r := Scheme.relativeCoequalizerToBase (Scheme.partialFrobenius hY ha) (𝟙 _)
    (pullback.fst Y.obj.hom fst) (by simp)
  let d := Scheme.relativeCoequalizerDesc (Scheme.partialFrobenius hY ha) (𝟙 _)
    (pullback.fst Y.obj.hom fst) (by simp) (pullback.snd Y'.obj.hom Y.obj.hom) u
    (pullback.lift_snd _ _ _) hu
  have hd : d ≫ pullback.snd _ _ = r := Scheme.relativeCoequalizerDesc_comp ..
  have hr : pullback.fst Y.obj.hom fst ≫ inv r = Scheme.relativeCoequalizerπ _ _ _ _ :=
    (IsIso.comp_inv_eq r).mpr (Scheme.relativeCoequalizerπ_toBase _ _ _ _).symm
  refine ⟨inv r ≫ d ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hd,
      IsIso.inv_hom_id_assoc]
  · rw [reassoc_of% hr, Scheme.relativeCoequalizerπ_desc_assoc, pullback.lift_fst]

/-- Morphisms between base changes commuting with the partial Frobenius descend to `X`. -/
private theorem full_pullbackEquivariant :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).Full where
  map_surjective {Y Y'} α := by
    have hα : α.hom.hom.left ≫ pullback.snd Y'.obj.hom fst = pullback.snd Y.obj.hom fst :=
      Over.w α.hom.hom
    obtain ⟨β, hβ, hβ'⟩ := exists_comp_eq_of_pullbackAct_comp_eq h ha α.hom.hom.left hα α.comm
    refine ⟨ObjectProperty.homMk (Over.homMk β hβ),
      Equivariant.hom_ext (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))⟩
    refine (Over.pullback_map_left ..).trans ?_
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hβ'
    · exact (pullback.lift_snd _ _ _).trans hα.symm

/-- A finite étale cover equivariant for the partial Frobenius is the base change of its quotient,
which is finite étale over `X`. -/
private theorem essSurj_pullbackEquivariant [IsAlgClosed Ω] :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).EssSurj where
  mem_essImage T := by
    have : IsAffineHom fst :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
    obtain ⟨_, _⟩ := h.flat_and_surjective_fst_of_subsingleton
    have hT := isPullback_quotientπ h ha T
    have : IsFinite (quotientToBase h ha T) :=
      MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact (P := @IsFinite) hT
        inferInstance
    have : Etale (quotientToBase h ha T) :=
      MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact (P := @Etale) hT
        inferInstance
    -- The comparison isomorphism from `T` to the base change of its quotient.
    let e := hT.flip.isoPullback
    have he : e.hom ≫ pullback.fst _ _ = quotientπ h ha T := hT.flip.isoPullback_hom_fst
    have he' : e.hom ≫ pullback.snd _ _ = T.cover.obj.hom := hT.flip.isoPullback_hom_snd
    -- It commutes with the endomorphisms, by the two projections of the base change.
    let ψ : Limits.pullback (quotientToBase h ha T) fst ⟶
        Limits.pullback (quotientToBase h ha T) fst :=
      pullbackAct fst (Scheme.partialFrobenius_fst h ha) (ofHom (quotientToBase h ha T))
    have hψ : ψ ≫ pullback.fst _ _ = pullback.fst _ _ := pullbackAct_fst ..
    have hψ' : ψ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Scheme.partialFrobenius h ha :=
      pullbackAct_snd ..
    have hact : T.act ≫ e.hom = e.hom ≫ ψ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, he, hψ, he]
        exact (Scheme.relativeCoequalizer_condition _ _ _ _).trans (Category.id_comp _)
      · rw [Category.assoc, Category.assoc, he', hψ', reassoc_of% he', T.act_hom]
    exact ⟨ofHom (quotientToBase h ha T), ⟨(Equivariant.isoMk
      (ObjectProperty.isoMk _ (Over.isoMk e he')) hact).symm⟩⟩

/-- **Drinfeld's lemma for finite étale covers of `X × Spec Ω`.** Let `X` be a scheme over a finite
field `K` and `Ω` an algebraically closed extension of `K`. Base change along the projection from
`S = X ×_K Spec Ω` is an equivalence from the finite étale `X`-schemes to the finite étale
`S`-schemes equivariant for the partial Frobenius `id × Frob_Ω`. -/
theorem isEquivalence_pullbackEquivariant_partialFrobenius [IsAlgClosed Ω] :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).IsEquivalence := by
  have := full_pullbackEquivariant h ha
  have := essSurj_pullbackEquivariant h ha
  obtain ⟨_, _⟩ := h.flat_and_surjective_fst_of_subsingleton
  exact {}

end TauCeti.FiniteEtaleScheme
