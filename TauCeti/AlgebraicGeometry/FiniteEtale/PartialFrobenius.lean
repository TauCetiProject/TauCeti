/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Fixed
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.FiniteEtale.ComplementaryFrobenius
import TauCeti.AlgebraicGeometry.FiniteEtale.ConnectedProduct
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback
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
the quotient. Finiteness and étaleness of the quotient follow by faithfully flat descent. Full
faithfulness holds with any connected scheme in place of `Spec Ω`
(`TauCeti.FiniteEtaleScheme.full_pullbackEquivariant_partialFrobenius`).

## Main results

* `TauCeti.FiniteEtaleScheme.isEquivalence_pullbackEquivariant_partialFrobenius`: Drinfeld's lemma
  for the product of a scheme with a geometric point.
* `TauCeti.FiniteEtaleScheme.Equivariant.exists_isPullback_snd_of_isAlgClosed` and
  `TauCeti.FiniteEtaleScheme.Equivariant.exists_isPullback_fst_of_isAlgClosed`: over a geometric
  point of one factor, an equivariant cover of a product `X ×_K Y` comes from the other factor.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemmas 8.5 and 8.11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {p : ℕ} [Fact p.Prime] {K Ω : Type u} [Field K] [CharP K p] [CommRing Ω]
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
private noncomputable abbrev quotientToBase : T.act.relativeCoequalizer (𝟙 _)
    (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T) ⟶ X :=
  T.act.relativeCoequalizerToBase (𝟙 _) (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T)

/-- The quotient map by the partial Frobenius. -/
private noncomputable abbrev quotientπ : T.cover.obj.left ⟶ T.act.relativeCoequalizer (𝟙 _)
    (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T) :=
  T.act.relativeCoequalizerπ (𝟙 _) (T.cover.obj.hom ≫ fst) (act_comp_hom_comp h ha T)

omit [IsAffineHom fst] in
/-- On functions, the endomorphism of a cover is semilinear for the partial Frobenius. -/
private theorem app_comp_act_appLE (V : S.Opens) (e e') :
    T.cover.obj.hom.app V ≫ T.act.appLE (T.cover.obj.hom ⁻¹ᵁ V) (T.cover.obj.hom ⁻¹ᵁ V) e =
      (Scheme.partialFrobenius h ha).appLE V V e' ≫ T.cover.obj.hom.app V := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact Scheme.Hom.congr_appLE _ T.act_hom _ _ _ _

omit [IsAffineHom fst] in
/-- The endomorphism of a cover is injective on functions if the partial Frobenius is
scheme-theoretically dominant. -/
private theorem act_appLE_injective [IsSchemeTheoreticallyDominant (Scheme.partialFrobenius h ha)]
    (U : X.Opens)
    (e : T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U ≤ T.act ⁻¹ᵁ T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :
    Function.Injective (T.act.appLE _ _ e) := by
  have : QuasiCompact (Scheme.partialFrobenius h ha) :=
    MorphismProperty.of_isPullback (Scheme.isPullback_partialFrobenius h ha).flip
      (inferInstanceAs (QuasiCompact (_ : Spec _ ⟶ Spec _)))
  have hU : T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U = T.act ⁻¹ᵁ T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, act_comp_hom_comp,
      Category.id_comp]
  refine (Scheme.Hom.appLE_congr T.act e rfl hU fun φ ↦ Function.Injective φ).mpr ?_
  rw [Scheme.Hom.appLE_eq_app]
  exact T.act.app_injective _

end Cover

section Field

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {snd : S ⟶ Spec (.of Ω)}
  {g : Spec (.of Ω) ⟶ Spec (.of K)} (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card K = p ^ a)
  (T : Equivariant (Scheme.partialFrobenius h ha))

/-- Over an affine open of `X`, the functions on a finite étale cover with a partial Frobenius are
the base change of the functions on its quotient. -/
private theorem isPushout_quotientπ_appLE [IsAffineHom fst] {U : X.Opens} (hU : IsAffineOpen U)
    (e : T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U ≤ quotientπ h ha T ⁻¹ᵁ quotientToBase h ha T ⁻¹ᵁ U) :
    IsPushout (fst.app U) ((quotientToBase h ha T).app U) (T.cover.obj.hom.app (fst ⁻¹ᵁ U))
      ((quotientπ h ha T).appLE _ _ e) := by
  obtain ⟨γ, rfl⟩ := Spec.map_surjective g
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : S.Over (Spec (.of Ω)) := ⟨snd⟩
  let : Algebra K Ω := γ.hom.toAlgebra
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
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app fst U h.toCommSq
  have : Algebra.IsPushout K Ω Γ(X, U) Γ(S, fst ⁻¹ᵁ U) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen h hU
  have hψ := app_comp_act_appLE h ha T (fst ⁻¹ᵁ U) hT hF
  let φ : Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) →ₐ[Γ(X, U)]
      Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    { (T.act.appLE _ _ hT).hom with
      commutes' x := congr($hψ (fst.app U x)).trans
        congr(T.cover.obj.hom.app _ $(Scheme.app_comp_partialFrobenius_appLE_apply h ha U hF x)) }
  have : IsScalarTower Γ(X, U) Γ(Scheme.Hom.relativeCoequalizer _ _ _ (act_comp_hom_comp h ha T),
      quotientToBase h ha T ⁻¹ᵁ U) Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    .of_algebraMap_eq fun x ↦ congr($(Scheme.Hom.comp_app _ fst U) x).symm.trans
      (Scheme.Hom.relativeCoequalizerToBase_app_comp_relativeCoequalizerπ_appLE_apply
        T.act (𝟙 _) _ (act_comp_hom_comp h ha T) U e x).symm
  have : Module.Finite Γ(S, fst ⁻¹ᵁ U) Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    RingHom.finite_algebraMap.mp (IsFinite.finite_app _ _ hS)
  have : Algebra.Etale Γ(S, fst ⁻¹ᵁ U) Γ(T.cover.obj.left, T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U) :=
    RingHom.etale_algebraMap.mp (by
      rw [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.appLE_eq_app]
      exact T.cover.obj.hom.etale_appLE hS (hS.preimage _) le_rfl)
  -- The partial Frobenius is flat, as a base change of the Frobenius of `Spec Ω`.
  have hP := Scheme.isPullback_partialFrobenius h ha
  have : Flat (Scheme.partialFrobenius h ha) := MorphismProperty.of_isPullback hP.flip inferInstance
  exact CommRingCat.isPushout_iff_isPushout.mpr
    (PartialFrobenius.isPushout_of_forall_mem_range_iff K Ω Γ(S, fst ⁻¹ᵁ U) (φ := φ)
      (fun c ↦ congr($hψ (algebraMap Ω Γ(S, fst ⁻¹ᵁ U) c)).trans congr(T.cover.obj.hom.app _
        $(Scheme.partialFrobenius_appLE_baseRingToStructurePresheaf h ha hF c)))
      (act_appLE_injective h ha T U hT)
      (Scheme.Hom.relativeCoequalizerπ_appLE_injective T.act (𝟙 _) (T.cover.obj.hom ≫ fst) _ U)
      fun _ ↦ Scheme.Hom.mem_range_relativeCoequalizerπ_id_appLE _ T.act _ U hT)

/-- A finite étale cover with a partial Frobenius is the base change of its quotient. -/
private theorem isPullback_quotientπ [IsAffineHom fst] :
    IsPullback T.cover.obj.hom (quotientπ h ha T) fst (quotientToBase h ha T) :=
  .of_forall_isPushout_app (Scheme.Hom.relativeCoequalizerπ_toBase _ _ _ _).symm fun U ↦
    isPushout_quotientπ_appLE h ha T U.property _

end Field

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {snd : S ⟶ Spec (.of Ω)}
  {g : Spec (.of Ω) ⟶ Spec (.of K)} (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card K = p ^ a)

/-- A finite étale cover equivariant for the partial Frobenius is the base change of its quotient,
which is finite étale over `X`. -/
private theorem essSurj_pullbackEquivariant :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).EssSurj where
  mem_essImage T := by
    have : IsAffineHom fst :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
    have : Flat fst := MorphismProperty.of_isPullback h.flip inferInstance
    have : Surjective fst := MorphismProperty.of_isPullback h.flip inferInstance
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
      pullback.mapSnd _ fst fst _ (Scheme.partialFrobenius_fst h ha)
    have hψ : ψ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.mapSnd_fst ..
    have hψ' : ψ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Scheme.partialFrobenius h ha :=
      pullback.mapSnd_snd ..
    have hact : T.act ≫ e.hom = e.hom ≫ ψ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, he, hψ, he]
        exact (Scheme.Hom.relativeCoequalizer_condition _ _ _ _).trans (Category.id_comp _)
      · rw [Category.assoc, Category.assoc, he', hψ', reassoc_of% he', T.act_hom]
    exact ⟨ofHom (quotientToBase h ha T), ⟨(Equivariant.isoMk
      (ObjectProperty.isoMk _ (Over.isoMk e he')) hact).symm⟩⟩

/-- **Drinfeld's lemma for finite étale covers of `X × Spec Ω`.** Let `X` be a scheme over a finite
field `K` and `Ω` an algebraically closed extension of `K`. Base change along the projection from
`S = X ×_K Spec Ω` is an equivalence from the finite étale `X`-schemes to the finite étale
`S`-schemes equivariant for the partial Frobenius `id × Frob_Ω`. -/
theorem isEquivalence_pullbackEquivariant_partialFrobenius :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).IsEquivalence := by
  have := full_pullbackEquivariant_partialFrobenius h ha
  have := faithful_pullbackEquivariant_partialFrobenius h ha
  have := essSurj_pullbackEquivariant h ha
  exact {}

namespace Equivariant

variable {P X Y : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of K)}
  {g : Y ⟶ Spec (.of K)} (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card K = p ^ a)
  (T : Equivariant (Scheme.partialFrobenius h ha))

/-- **An equivariant cover over a geometric point of the second factor.** Let `T` be a finite étale
cover of `X ×_K Y` equivariant for the partial Frobenius `id × Frob_Y`, and `c` a geometric point of
`Y`. There is a finite étale cover `U₀` of `X` with `T ×_Y c ≅ U₀ ×_K c` over `X`, compatibly with
the partial Frobenius. The isomorphism is given by the cartesian square of `δ`. -/
theorem exists_isPullback_snd_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (c : Spec (.of Ω) ⟶ Y) :
    ∃ U₀ : FiniteEtaleScheme X, ∀ {R : Scheme.{u}} {pr₁ : R ⟶ U₀.obj.left} {pr₂ : R ⟶ Spec (.of Ω)}
      (hR : IsPullback pr₁ pr₂ (U₀.obj.hom ≫ f) (c ≫ g)), ∃ δ : R ⟶ T.cover.obj.left,
        δ ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ U₀.obj.hom ∧
        IsPullback δ pr₂ (T.cover.obj.hom ≫ snd) c ∧
        Scheme.partialFrobenius hR ha ≫ δ = δ ≫ T.act := by
  -- the restriction of `T` to `X × Spec Ω`
  let hQ := IsPullback.of_hasPullback f (c ≫ g)
  let q : Limits.pullback f (c ≫ g) ⟶ P := h.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c) (by
    rw [Category.assoc, pullback.condition])
  have hq₁ : q ≫ fst = pullback.fst _ _ := h.lift_fst _ _ _
  have hq₂ : q ≫ snd = pullback.snd _ _ ≫ c := h.lift_snd _ _ _
  have hq := Scheme.partialFrobenius_naturality h ha hQ (hq₁.trans (Category.comp_id _).symm) hq₂
  have := isEquivalence_pullbackEquivariant_partialFrobenius hQ ha
  obtain ⟨U₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := pullbackEquivariant _ (Scheme.partialFrobenius_fst hQ ha)) ((baseChange q hq).obj T)
  refine ⟨U₀, fun {R pr₁ pr₂} hR ↦ ?_⟩
  -- The isomorphism `e` on underlying schemes. These are the pullbacks below, with structure
  -- morphism `pullback.snd` and the endomorphisms of `pullbackEquivariant_obj_act` and
  -- `baseChange_obj_act`, only by unfolding `pullbackEquivariant` and `baseChange`.
  let e' : Limits.pullback U₀.obj.hom (pullback.fst f (c ≫ g)) ⟶
      Limits.pullback T.cover.obj.hom q :=
    e.hom.hom.hom.left
  have : IsIso e' := isIso_hom_left e.hom
  have he' : e' ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w e.hom.hom.hom
  have hact : pullback.mapSnd U₀.obj.hom _ _ _ (Scheme.partialFrobenius_fst hQ ha) ≫ e' =
      e' ≫ pullback.map _ _ _ _ T.act _ _ T.act_hom.symm hq.symm := e.hom.comm
  have h' := (IsPullback.of_hasPullback U₀.obj.hom (pullback.fst f (c ≫ g))).paste_vert hQ
  let ρ := hR.isoIsPullback _ _ h'
  have hρ₁ : ρ.hom ≫ pullback.fst _ _ = pr₁ := hR.isoIsPullback_hom_fst _ _ h'
  have hρ₂ : ρ.hom ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pr₂ := hR.isoIsPullback_hom_snd _ _ h'
  refine ⟨ρ.hom ≫ e' ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [pullback.condition_assoc, reassoc_of% he', hq₁, ← pullback.condition, reassoc_of% hρ₁]
  · have hsq : IsPullback q (pullback.snd _ _) snd c := .of_right
      (by rw [hq₁]; exact hQ.flip.flip) hq₂ h
    have h₁ : IsPullback (ρ.hom ≫ e') pr₂ (pullback.snd _ _ ≫ pullback.snd _ _) (𝟙 _) :=
      .of_horiz_isIso ⟨by rw [Category.assoc, reassoc_of% he', hρ₂, Category.comp_id]⟩
    simpa using h₁.paste_horiz ((IsPullback.of_hasPullback T.cover.obj.hom q).paste_vert hsq)
  · have h₁ := Scheme.partialFrobenius_naturality h' ha hR (φ := ρ.hom) (u := 𝟙 _) (v := 𝟙 _)
      (by simp [hρ₁]) (by simp [hρ₂])
    rw [Scheme.partialFrobenius_paste_vert hQ] at h₁
    simp only [Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% hact, pullback.map, pullback.lift_fst]

/-- **An equivariant cover over a geometric point of the first factor.** Let `T` be a finite étale
cover of `X ×_K Y` equivariant for the partial Frobenius `id × Frob_Y`, and `c` a geometric point of
`X`. There is a finite étale cover `V` of `Y` with `T ×_X c ≅ c ×_K V` over `Y`, compatibly with the
partial Frobenius. The isomorphism is given by the cartesian square of `ε`. -/
theorem exists_isPullback_fst_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (c : Spec (.of Ω) ⟶ X) :
    ∃ V : FiniteEtaleScheme Y, ∀ {R : Scheme.{u}} {pr₁ : R ⟶ Spec (.of Ω)} {pr₂ : R ⟶ V.obj.left}
      (hR : IsPullback pr₁ pr₂ (c ≫ f) (V.obj.hom ≫ g)), ∃ ε : R ⟶ T.cover.obj.left,
        ε ≫ T.cover.obj.hom ≫ snd = pr₂ ≫ V.obj.hom ∧
        IsPullback ε pr₁ (T.cover.obj.hom ≫ fst) c ∧
        Scheme.partialFrobenius hR ha ≫ ε = ε ≫ T.act := by
  obtain ⟨V, hV⟩ := exists_isPullback_snd_of_isAlgClosed h.flip ha
    ((partialFrobeniusFlipEquivalence h ha).functor.obj T) c
  refine ⟨V, fun {R pr₁ pr₂} hR ↦ ?_⟩
  -- The flipped cover is `T` with the endomorphism `complementAct`, by
  -- `complementFunctor_obj_cover` and `complementFunctor_obj_act`. The type of `ε` and the use of
  -- `hε₃` below match only by unfolding `partialFrobeniusFlipEquivalence` and `complementFunctor`.
  obtain ⟨(ε : R ⟶ T.cover.obj.left), hε₁, hε₂, hε₃⟩ := hV hR.flip
  have hsq : ε ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ c := hε₂.w
  refine ⟨ε, hε₁, hε₂, T.comp_act_eq_of_comp_complementAct_eq _ ε ?_ hε₃
    ((Scheme.partialFrobenius_comp_partialFrobenius_flip hR ha).trans
      (Scheme.qPowerFrobenius_eq_iterated ..))⟩
  rw [← Category.assoc ε]
  exact Scheme.partialFrobenius_naturality h ha hR (u := c) (v := V.obj.hom)
    (by rw [Category.assoc, hsq]) (by rw [Category.assoc]; exact hε₁)

end Equivariant

end TauCeti.FiniteEtaleScheme
