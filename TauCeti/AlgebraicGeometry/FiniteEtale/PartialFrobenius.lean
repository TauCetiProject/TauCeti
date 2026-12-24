/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant
public import TauCeti.AlgebraicGeometry.Frobenius.Partial
import TauCeti.AlgebraicGeometry.Frobenius.Perfect
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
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
(`TauCeti.PartialFrobenius.isPushout_equalizer_base`) shows that `T` is the base change of the
quotient. Finiteness and étaleness of the quotient follow by faithfully flat descent. For full
faithfulness, `X` itself is the quotient of `S` by the partial Frobenius.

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

/-- The scalars on the functions of a scheme over `Spec R`, over an open `V`. -/
private noncomputable def scalars {R : CommRingCat.{u}} {W : Scheme.{u}} (r : W ⟶ Spec R)
    (V : W.Opens) : R ⟶ Γ(W, V) :=
  (Scheme.ΓSpecIso R).inv ≫ r.appLE ⊤ V (le_top.trans r.preimage_top.ge)

private theorem scalars_appLE {R : CommRingCat.{u}} {W W' : Scheme.{u}} (r : W ⟶ Spec R)
    (q : W' ⟶ W) (V : W.Opens) (V' : W'.Opens) (e : V' ≤ q ⁻¹ᵁ V) :
    scalars r V ≫ q.appLE V V' e = scalars (q ≫ r) V' := by
  rw [scalars, scalars, Category.assoc, Scheme.Hom.appLE_comp_appLE]

/-- An endomorphism lying over the `q`-power Frobenius raises scalars to the power `q`. -/
private theorem appLE_scalars {W : Scheme.{u}} {r : W ⟶ Spec (.of Ω)} {ψ : W ⟶ W} {a : ℕ}
    {ha : Nat.card K = p ^ a} (hψ : ψ ≫ r = r ≫ Scheme.qPowerFrobenius K g a ha) {V : W.Opens}
    (e : V ≤ ψ ⁻¹ᵁ V) (c : Ω) :
    ψ.appLE V V e (scalars r V c) = scalars r V (c ^ Nat.card K) := by
  have h₁ := scalars_appLE r ψ V V e
  simp only [hψ] at h₁
  rw [← CommRingCat.comp_apply, h₁, scalars, scalars, map_pow,
    ← Scheme.Hom.appLE_comp_appLE r (Scheme.qPowerFrobenius K g a ha) ⊤ ⊤ V (by simp) (by simp),
    CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply]
  have h₂ : (Scheme.qPowerFrobenius K g a ha).appLE ⊤ ⊤ (by simp)
      ((Scheme.ΓSpecIso (.of Ω)).inv c) = (Scheme.ΓSpecIso (.of Ω)).inv c ^ Nat.card K :=
    (congr($(Scheme.Hom.appLE_eq_app _) _)).trans
      (Scheme.qPowerFrobenius_appTop_apply K g a ha _)
  rw [h₂, map_pow]

/-- An algebraically closed field is perfect, so its spectrum is a perfect scheme. -/
private theorem isPerfect_spec [IsAlgClosed Ω] (g : Spec (.of Ω) ⟶ Spec (.of K)) :
    Scheme.IsPerfect (Spec (.of Ω)) p := by
  let : Algebra K Ω := (Spec.preimage g).hom.toAlgebra
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  infer_instance

/-- Over an affine open of `X`, the functions on `S = X ×_K Spec Ω` are the base change to `Ω` of
the functions on `X`. -/
private theorem isPushout_scalars (h : IsPullback fst snd f g) {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout (Spec.preimage g) (scalars f U) (scalars snd (fst ⁻¹ᵁ U)) (fst.app U) := by
  have hV : fst ⁻¹ᵁ U = fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ ⊤ := by simp
  have hP := (isIso_pushoutSection_iff h (by simp) (by simp) hV).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have hg := Scheme.ΓSpecIso_naturality (Spec.preimage g)
  rw [Spec.map_preimage] at hg
  refine (hP.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _)
    ?_ ?_ ?_ ?_).flip
  · simp [scalars]
  · exact congr($(Scheme.Hom.appLE_eq_app g) ≫ _).trans hg
  · simp [Scheme.Hom.app_eq_appLE]
  · simp [scalars]

/-- Over an affine open of `X`, the functions on `S = X ×_K Spec Ω` fixed by the partial Frobenius
are the functions on `X`. -/
private theorem partialFrobenius_appLE_eq_self_iff (h : IsPullback fst snd f g) {a : ℕ}
    (ha : Nat.card K = p ^ a) {U : X.Opens} (hU : IsAffineOpen U)
    (e : fst ⁻¹ᵁ U ≤ Scheme.partialFrobenius h ha ⁻¹ᵁ fst ⁻¹ᵁ U) (s : Γ(S, fst ⁻¹ᵁ U)) :
    (Scheme.partialFrobenius h ha).appLE _ _ e s = s ↔ s ∈ Set.range (fst.app U) := by
  have hP := isPushout_scalars h hU
  let : Algebra K Ω := (Spec.preimage g).hom.toAlgebra
  let : Algebra K Γ(X, U) := (scalars f U).hom.toAlgebra
  let : Algebra Ω Γ(S, fst ⁻¹ᵁ U) := (scalars snd (fst ⁻¹ᵁ U)).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(S, fst ⁻¹ᵁ U) := (fst.app U).hom.toAlgebra
  let : Algebra K Γ(S, fst ⁻¹ᵁ U) := ((fst.app U).hom.comp (scalars f U).hom).toAlgebra
  have : IsScalarTower K Γ(X, U) Γ(S, fst ⁻¹ᵁ U) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K Ω Γ(S, fst ⁻¹ᵁ U) := .of_algebraMap_eq fun c ↦ congr($(hP.w) c).symm
  have : Algebra.IsPushout K Ω Γ(X, U) Γ(S, fst ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp hP
  have hfst : fst.app U ≫ (Scheme.partialFrobenius h ha).appLE _ _ e = fst.app U := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.congr_appLE _ (Scheme.partialFrobenius_fst h ha) _ _ _ _
  let φ : Γ(S, fst ⁻¹ᵁ U) →ₐ[Γ(X, U)] Γ(S, fst ⁻¹ᵁ U) :=
    { ((Scheme.partialFrobenius h ha).appLE _ _ e).hom with
      commutes' x := congr($hfst x) }
  exact PartialFrobenius.apply_eq_self_iff_mem_range φ
    (appLE_scalars (Scheme.partialFrobenius_snd h ha) e) s

/-- Drinfeld's lemma for algebras, in the form in which it applies to functions on schemes: if `R`
is the base change to `Ω` of a `K`-algebra `A` and `B` is a finite étale `R`-algebra with a partial
Frobenius `φ`, whose fixed elements form the subring `i : E ⟶ B`, then `B` is the base change of
`E` along `A ⟶ R`. -/
private theorem isPushout_of_mem_range_iff [IsAlgClosed Ω] {A R B E : CommRingCat.{u}}
    {k : CommRingCat.of K ⟶ .of Ω} {kA : .of K ⟶ A} {kR : .of Ω ⟶ R} {r : A ⟶ R}
    (hP : IsPushout k kA kR r) {t : R ⟶ B} (ht : t.hom.Finite) (ht' : t.hom.Etale) {φ : B ⟶ B}
    (hφA : r ≫ t ≫ φ = r ≫ t) (hφ : ∀ c, φ (t (kR c)) = t (kR (c ^ Nat.card K)))
    (hinj : Function.Injective φ) {i : E ⟶ B} (hi : Function.Injective i)
    (hr : ∀ b, b ∈ Set.range i ↔ φ b = b) {j : A ⟶ E} (hj : j ≫ i = r ≫ t) :
    IsPushout r j t i := by
  algebraize [k.hom, kA.hom, kR.hom, r.hom, t.hom, j.hom, i.hom, r.hom.comp kA.hom,
    t.hom.comp kR.hom, t.hom.comp r.hom]
  have : IsScalarTower K Ω R := .of_algebraMap_eq fun c ↦ congr($(hP.w) c).symm
  have : Algebra.IsPushout K Ω A R := CommRingCat.isPushout_iff_isPushout.mp hP
  let φ' : B →ₐ[A] B := { φ.hom with commutes' x := congr($hφA x) }
  have hB := PartialFrobenius.isPushout_equalizer_base (φ := φ') K Ω R hφ hinj
  -- The fixed subring `E` is the equalizer of `φ` and the identity.
  let e : E ≃+* AlgHom.equalizer φ' (.id A B) :=
    .ofBijective (i.hom.codRestrict _ fun x ↦ (hr _).mp ⟨x, rfl⟩)
      ⟨fun x y hxy ↦ hi congr(($hxy).val), fun y ↦ by
        obtain ⟨x, hx⟩ := (hr y.val).mpr y.property
        exact ⟨x, Subtype.ext hx⟩⟩
  refine (CommRingCat.isPushout_of_isPushout A R (AlgHom.equalizer φ' (.id A B)) B).of_iso'
    (Iso.refl _) (Iso.refl _) e.toCommRingCatIso (Iso.refl _) ?_ ?_ ?_ ?_
  · rfl
  · ext x
    exact congr($hj x).symm
  · rfl
  · rfl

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

/-- A finite étale cover with a partial Frobenius is the base change of its quotient. -/
private theorem isPullback_quotientπ [IsAlgClosed Ω] :
    IsPullback T.cover.obj.hom (quotientπ h ha T) fst (quotientToBase h ha T) := by
  have := isPerfect_spec (p := p) g
  refine .of_forall_isPushout_app (Scheme.relativeCoequalizerπ_toBase _ _ _ _).symm fun U ↦ ?_
  let V := T.cover.obj.hom ⁻¹ᵁ fst ⁻¹ᵁ U.val
  have hV : V = T.act ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, Category.assoc,
      act_comp_hom_comp, Category.id_comp, Scheme.Hom.comp_preimage]
  have hS : IsAffineOpen (fst ⁻¹ᵁ U.val) := U.property.preimage fst
  refine isPushout_of_mem_range_iff (φ := T.act.appLE V V hV.le) (isPushout_scalars h U.property)
    (IsFinite.finite_app _ _ hS) ?_ ?_ ?_ ?_
    (Scheme.relativeCoequalizerπ_appLE_injective T.act (𝟙 _) (T.cover.obj.hom ≫ fst)
      (act_comp_hom_comp h ha T) U.val) ?_ ?_
  · rw [Scheme.Hom.app_eq_appLE]
    exact Scheme.Hom.etale_appLE _ hS (hS.preimage _) _
  · -- `T.act` lies over the identity of `X`
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.congr_appLE _ (by rw [act_comp_hom_comp, Category.id_comp]) _ _ _ _
  · -- `T.act` lies over the `q`-power Frobenius of `Spec Ω`
    have hr : T.act ≫ T.cover.obj.hom ≫ snd =
        (T.cover.obj.hom ≫ snd) ≫ Scheme.qPowerFrobenius K g a ha := by
      rw [T.act_hom_assoc, Scheme.partialFrobenius_snd, Category.assoc]
    have ht (c : Ω) : T.cover.obj.hom.app (fst ⁻¹ᵁ U.val) (scalars snd (fst ⁻¹ᵁ U.val) c) =
        scalars (T.cover.obj.hom ≫ snd) V c := by
      rw [Scheme.Hom.app_eq_appLE]
      exact congr($(scalars_appLE snd T.cover.obj.hom _ V le_rfl) c)
    intro c
    rw [ht, ht]
    exact appLE_scalars hr hV.le c
  · have : IsIso (T.act.appLE V V hV.le) :=
      (Scheme.Hom.appLE_congr T.act hV.le rfl hV fun φ ↦ IsIso φ).mpr
        (by rw [Scheme.Hom.appLE_eq_app]; infer_instance)
    exact (ConcreteCategory.bijective_of_isIso (T.act.appLE V V hV.le)).injective
  · intro s
    have hid : (𝟙 T.cover.obj.left : _ ⟶ _).appLE V V le_rfl s = s :=
      congr($(Scheme.Hom.appLE_eq_id_of_eq_id rfl V le_rfl) s)
    refine (Scheme.mem_range_relativeCoequalizerπ_appLE T.act (𝟙 _) (T.cover.obj.hom ≫ fst)
      (act_comp_hom_comp h ha T) U.val).trans ?_
    exact Eq.congr_right hid
  · rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ le_rfl _).trans
      (Scheme.Hom.congr_appLE _ (Scheme.relativeCoequalizerπ_toBase _ _ _ _) _ _ _ _)

end Cover

/-- The projection `X ×_K Spec Ω ⟶ X` is flat, surjective and scheme-theoretically dominant. -/
private theorem flat_surjective_dominant (h : IsPullback fst snd f g) :
    Flat fst ∧ Surjective fst ∧ IsSchemeTheoreticallyDominant fst := by
  have hs : Surjective g := ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : IsSchemeTheoreticallyDominant g := .of_isDominant g
  have : QuasiCompact fst :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip inferInstance
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) h.flip hs, .of_isPullback h.flip⟩

/-- A morphism `u` from `S = X ×_K Spec Ω` to a scheme `Z` affine over `X` which is invariant under
the partial Frobenius descends to a section of `Z ⟶ X`. -/
private theorem exists_section_comp_eq (h : IsPullback fst snd f g) {a : ℕ}
    (ha : Nat.card K = p ^ a) {Z : Scheme.{u}} (z : Z ⟶ X) [IsAffineHom z] (u : S ⟶ Z)
    (hu : u ≫ z = fst) (hσ : Scheme.partialFrobenius h ha ≫ u = u) :
    ∃ v : X ⟶ Z, v ≫ z = 𝟙 X ∧ fst ≫ v = u := by
  have : IsAffineHom fst :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  have H : Scheme.partialFrobenius h ha ≫ fst = 𝟙 S ≫ fst := by simp
  let r := Scheme.relativeCoequalizerToBase _ _ fst H
  let q := Scheme.relativeCoequalizerπ _ _ fst H
  obtain ⟨_, _, _⟩ := flat_surjective_dominant h
  -- The functions on the quotient of `S` by the partial Frobenius are the functions on `X`.
  have hr : IsIso r := by
    refine isIso_of_forall_isIso_app_preimage r (𝟙 X) fun U ↦ ?_
    rw [Scheme.Hom.id_preimage, ConcreteCategory.isIso_iff_bijective]
    have hq := Scheme.relativeCoequalizerπ_appLE_injective _ _ fst H U.val
    have hrq (x : Γ(X, U)) : q.appLE (r ⁻¹ᵁ U) (fst ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, Scheme.relativeCoequalizerπ_toBase]) (r.app U x) =
        fst.app U x := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply,
        Scheme.Hom.appLE_comp_appLE]
      exact congr($(Scheme.Hom.congr_appLE _ (Scheme.relativeCoequalizerπ_toBase _ _ _ H)
        _ _ _ _) x)
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · exact fst.app_injective _ (by rw [← hrq, ← hrq, hxy])
    · have hy := (Scheme.mem_range_relativeCoequalizerπ_appLE _ _ fst H U.val).mp ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := (partialFrobenius_appLE_eq_self_iff h ha U.property _ _).mp
        (hy.trans congr($(Scheme.Hom.appLE_eq_id_of_eq_id rfl (fst ⁻¹ᵁ U.val) le_rfl) _))
      exact ⟨x, hq ((hrq x).trans hx)⟩
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := Scheme.existsUnique_relativeCoequalizerπ_comp_eq _ _ fst H z u hu
    (hσ.trans (Category.id_comp u).symm)
  refine ⟨inv r ≫ v, by rw [Category.assoc, hv, IsIso.inv_hom_id], ?_⟩
  have hq : fst ≫ inv r = q := by
    rw [IsIso.comp_inv_eq]
    exact (Scheme.relativeCoequalizerπ_toBase _ _ fst H).symm
  rw [reassoc_of% hq, hv']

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

/-- Morphisms between base changes commuting with the partial Frobenius descend to `X`. -/
private theorem full_pullbackEquivariant :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).Full where
  map_surjective {Y Y'} α := by
    let α' : Limits.pullback Y.obj.hom fst ⟶ Limits.pullback Y'.obj.hom fst := α.hom.hom.left
    have hα : α' ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w α.hom.hom
    have hact : pullbackAct fst (Scheme.partialFrobenius_fst h ha) Y ≫ α' =
        α' ≫ pullbackAct fst (Scheme.partialFrobenius_fst h ha) Y' := α.comm
    -- Over `Y`, the morphism `α` is a morphism from `Y ×_X S` to `Y' ×_X Y`, which descends.
    let u : Limits.pullback Y.obj.hom fst ⟶ Limits.pullback Y'.obj.hom Y.obj.hom :=
      pullback.lift (α' ≫ pullback.fst _ _) (pullback.fst _ _)
        (by rw [Category.assoc, pullback.condition, reassoc_of% hα, pullback.condition])
    obtain ⟨v, hv, hv'⟩ := exists_section_comp_eq
      ((IsPullback.of_hasPullback Y.obj.hom fst).paste_vert h) ha (pullback.snd _ _) u
      (pullback.lift_snd _ _ _) (by
        rw [partialFrobenius_paste h]
        apply pullback.hom_ext
        · simp [u, reassoc_of% hact]
        · simp [u])
    let β : Y ⟶ Y' := ObjectProperty.homMk (Over.homMk (v ≫ pullback.fst Y'.obj.hom Y.obj.hom)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hv]))
    refine ⟨β, Equivariant.hom_ext (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))⟩
    refine (Over.pullback_map_left ..).trans ?_
    apply pullback.hom_ext
    · have hβ : pullback.fst Y.obj.hom fst ≫ v ≫ pullback.fst Y'.obj.hom Y.obj.hom =
          α' ≫ pullback.fst Y'.obj.hom fst := by
        rw [reassoc_of% hv', pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).trans hβ
    · exact (pullback.lift_snd _ _ _).trans hα.symm

/-- A finite étale cover equivariant for the partial Frobenius is the base change of its quotient,
which is finite étale over `X`. -/
private theorem essSurj_pullbackEquivariant [IsAffineHom fst] [IsAlgClosed Ω] :
    (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).EssSurj where
  mem_essImage T := by
    obtain ⟨_, _, _⟩ := flat_surjective_dominant h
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
  have : IsAffineHom fst :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  have := full_pullbackEquivariant h ha
  have := essSurj_pullbackEquivariant h ha
  have := (flat_surjective_dominant h).2.1
  have : (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha) ⋙
      Equivariant.forget _).Faithful :=
    inferInstanceAs (pullback fst).Faithful
  have := Functor.Faithful.of_comp (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha))
    (Equivariant.forget _)
  exact {}

end TauCeti.FiniteEtaleScheme
