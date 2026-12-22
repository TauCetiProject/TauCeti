/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Basic
import Mathlib.RingTheory.Etale.Field
import TauCeti.AlgebraicGeometry.FiniteEtale.IterateFrobenius
import TauCeti.AlgebraicGeometry.FiniteEtale.Limit

/-!
# Finite étale covers descend from algebraic to finite separable field extensions

Let `X` be a quasi-compact quasi-separated scheme over a field `k`, let `K` be an algebraic
extension of `k`, not necessarily separable, and let `X_K = X ×_k K`. Every finite étale cover `A`
of `X_K` is the base change of a finite étale cover of `E ×_k X` for a finite separable extension
`E` of `k` in `K`; moreover a morphism over `X` from `A` to an étale `X`-scheme descends with `A`
(`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isAlgebraic`).

The proof has two steps. Since `X_K` is the limit of the schemes `L ×_k X` over the finite
subextensions `L` of `K`, the cover descends to some `L ×_k X`
(`TauCeti.FiniteEtaleScheme.exists_isPullback_hom_of_isLimit`). Let `E` be the separable closure of
`k` in `L`. The extension `L/E` is finite purely inseparable, so the cover descends to `E ×_k X`
(`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isPurelyInseparable`).

The finite separable extension `E` enters the statement only through the finite étale `k`-scheme
`W = Spec E` and the point `Spec K ⟶ W`.

## References

* The Stacks Project, Lemma 58.14.1 (tag 0BTV) and Proposition 58.8.4 (tag 0BQN).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.IntermediateField

universe u

namespace TauCeti.FiniteEtaleScheme

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  {X T : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] {p : X ⟶ Spec (.of k)} {u : T ⟶ X}
  {v : T ⟶ Spec (.of K)}

/-- The spectrum of a finite subextension, as a member of the diagram of these spectra. -/
private noncomputable abbrev stageIso (L : FiniteSubextension k K) :
    ((finiteSubextensionDiagram k K).op ⋙ Scheme.Spec).obj (op L) ≅ Spec (.of L.val) :=
  eqToIso (congrArg Spec (finiteSubextensionDiagram_obj k K L))

omit [Algebra.IsAlgebraic k K] in
/-- The transition maps of the diagram of spectra of finite subextensions lie over `Spec k`. -/
private theorem map_comp_stageIso_hom_comp {L L' : FiniteSubextension k K} (g : op L ⟶ op L') :
    ((finiteSubextensionDiagram k K).op ⋙ Scheme.Spec).map g ≫
        (stageIso L').hom ≫ Spec.algebraMap k L'.val =
      (stageIso L).hom ≫ Spec.algebraMap k L.val := by
  have hSpec {R R' : CommRingCat.{u}} (h : R = R') :
      Spec.map (eqToHom h) = eqToHom (congrArg Spec h.symm) := by
    subst h
    simp
  have h := congrArg Spec.map (finiteSubextensionDiagram_map k K g.unop)
  rw [Spec.map_comp, Spec.map_comp, hSpec, hSpec, Category.assoc] at h
  have h' : ((finiteSubextensionDiagram k K).op ⋙ Scheme.Spec).map g ≫ (stageIso L').hom =
      (stageIso L).hom ≫ Spec.map (CommRingCat.ofHom
        (IntermediateField.inclusion (leOfHom g.unop)).toRingHom) := by
    rw [← h]
    simp
  rw [← Category.assoc, h', Category.assoc]
  exact congrArg _ (Spec.map_algHom_comp_map_algebraMap
    (IntermediateField.inclusion (leOfHom g.unop)))

omit [Algebra.IsAlgebraic k K] in
private theorem isIso_algebraMap_bot :
    IsIso (Spec.algebraMap k (⊥ : IntermediateField k K)) := by
  have : IsIso (CommRingCat.ofHom (algebraMap k (⊥ : IntermediateField k K))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (IntermediateField.botEquiv k K).symm.bijective
  infer_instance

/-- Descent of finite étale covers from an algebraic extension to a finite subextension. -/
private theorem exists_isPullback_finiteSubextension (sq : IsPullback v u (Spec.algebraMap k K) p)
    {A Y : Scheme.{u}} (α : A ⟶ T) [IsFinite α] [Etale α] (q : Y ⟶ X)
    [LocallyOfFinitePresentation q] (i : A ⟶ Y) (hi : i ≫ q = α ≫ u) :
    ∃ (L : FiniteSubextension k K) (B : Scheme.{u})
      (β : B ⟶ Limits.pullback (Spec.algebraMap k L.val) p) (_ : IsFinite β) (_ : Etale β)
      (a : A ⟶ B) (j : B ⟶ Y),
      IsPullback a α β (pullback.lift (v ≫ Spec.algebraMap L.val K) u
        (by rw [Category.assoc, Spec.algebraMap_comp_algebraMap, sq.w])) ∧
      a ≫ j = i ∧ j ≫ q = β ≫ pullback.snd _ _ := by
  -- The spectra of the finite subextensions, with limit `Spec K`, and the initial stage `Spec k`.
  let S := (finiteSubextensionDiagram k K).op ⋙ Scheme.Spec
  let c : Cone S := finiteSubextensionSpecCone k K
  have hc : IsLimit c := isLimitFiniteSubextensionSpecCone k K
  let κ : Spec (.of K) ≅ c.pt := eqToIso (finiteSubextensionSpecCone_pt k K).symm
  have hκ (L : FiniteSubextension k K) : κ.hom ≫ c.π.app (op L) ≫ (stageIso L).hom =
      Spec.algebraMap L.val K := finiteSubextensionSpecCone_π_app k K L
  let L₀ : FiniteSubextension k K := ⟨⊥, inferInstance⟩
  have : IsIso (Spec.algebraMap k L₀.val) := isIso_algebraMap_bot
  let m : S.obj (op L₀) ⟶ Spec (.of k) := (stageIso L₀).hom ≫ Spec.algebraMap k L₀.val
  -- The schemes `L ×_k X`, with limit `T = X_K`.
  let t : X ⟶ S.obj (op L₀) := p ≫ inv m
  have ht : t ≫ m = p := by simp [t]
  let D := S.pullbackOver t
  let c' : Cone D := c.pullbackOver t
  have hc' : IsLimit c' := hc.pullbackOver t
  have sq' : IsPullback (v ≫ κ.hom) u (c.π.app (op L₀)) t := by
    refine sq.of_iso (Iso.refl _) κ (Iso.refl _) (asIso m).symm (by simp) (by simp) ?_ (by simp [t])
    rw [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, Category.assoc, reassoc_of% hκ,
      Spec.algebraMap_comp_algebraMap]
  let e : T ≅ c'.pt := sq'.isoPullback
  have (j : (FiniteSubextension k K)ᵒᵖ) : IsAffine (S.obj j) := inferInstanceAs (IsAffine (Spec _))
  have {j l : (FiniteSubextension k K)ᵒᵖ} (f : j ⟶ l) : IsAffineHom (S.map f) :=
    isAffineHom_of_isAffine _
  have (j : Over (op L₀)) : CompactSpace (D.obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (S.map j.hom) t)
  have (j : Over (op L₀)) : QuasiSeparatedSpace (D.obj j) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (S.map j.hom) t)
  let τ : D ⟶ (Functor.const _).obj X :=
    { app j := pullback.snd _ _
      naturality j l f := by simp [D, S.pullbackOver_map_snd t f] }
  obtain ⟨j, B, β, _, _, a, b, sqB, hab, hb⟩ :=
    exists_isPullback_hom_of_isLimit hc' τ q (α ≫ e.hom) i (fun j ↦ by simp [hi, τ, c', e])
  let L := j.left.unop
  let E : D.obj j ≅ Limits.pullback (Spec.algebraMap k L.val) p :=
    asIso (pullback.map (S.map j.hom) t (Spec.algebraMap k L.val) p (stageIso L).hom (𝟙 X) m
      (map_comp_stageIso_hom_comp j.hom) (by simp [ht]))
  refine ⟨L, B, β ≫ E.hom, inferInstance, inferInstance, a, b, ?_, hab, by simp [hb, τ, E]⟩
  refine sqB.of_iso (Iso.refl _) (Iso.refl _) e.symm E (by simp) (by simp) (by simp) ?_
  refine (Iso.eq_inv_comp e).2 ?_
  apply pullback.hom_ext
  · simpa [E, c', e] using congrArg (v ≫ ·) (hκ L)
  · simp [E, c', e]

/-- **Finite étale covers descend from an algebraic extension to a finite separable one.** Let `X`
be a quasi-compact quasi-separated scheme over a field `k`, `K` an algebraic extension of `k` and
`T = K ×_k X`. For every finite étale cover `A` of `T` there are a finite étale `k`-scheme `W`, a
`K`-point `w` of `W` and a finite étale cover `B` of `W ×_k X` whose base change along
`T ⟶ W ×_k X` is `A`; here `W` is the spectrum of a finite separable extension of `k` in `K`.
Every morphism over `X` from `A` to an étale `X`-scheme `Y` factors through `B`. -/
theorem exists_isPullback_of_isAlgebraic (sq : IsPullback v u (Spec.algebraMap k K) p)
    {A Y : Scheme.{u}} (α : A ⟶ T) [IsFinite α] [Etale α] (q : Y ⟶ X) [Etale q] (i : A ⟶ Y)
    (hi : i ≫ q = α ≫ u) :
    ∃ (W : Scheme.{u}) (ω : W ⟶ Spec (.of k)) (_ : IsFinite ω) (_ : Etale ω)
      (w : Spec (.of K) ⟶ W) (hw : w ≫ ω = Spec.algebraMap k K) (B : Scheme.{u})
      (β : B ⟶ Limits.pullback ω p) (_ : IsFinite β) (_ : Etale β) (a : A ⟶ B)
      (j : B ⟶ Y), IsPullback a α β (pullback.lift (v ≫ w) u (by rw [Category.assoc, hw, sq.w])) ∧
        a ≫ j = i ∧ j ≫ q = β ≫ pullback.snd _ _ := by
  obtain ⟨⟨L, _⟩, B, β, _, _, a, j, sqB, haj, hj⟩ :=
    exists_isPullback_finiteSubextension sq α q i hi
  let E := separableClosure k L
  have : IsFinite (Spec.algebraMap k E) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have : Algebra.FinitePresentation k E := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Etale (Spec.algebraMap k E) := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.2
      { __ := Algebra.FormallyEtale.of_isSeparable k E, finitePresentation := this })
  let φ : Limits.pullback (Spec.algebraMap k L) p ⟶ Limits.pullback (Spec.algebraMap k E) p :=
    pullback.lift (pullback.fst _ _ ≫ Spec.algebraMap E L) (pullback.snd _ _)
      (by rw [Category.assoc, Spec.algebraMap_comp_algebraMap, pullback.condition])
  have hφ : IsPullback φ (pullback.fst _ _) (pullback.fst (Spec.algebraMap k E) p)
      (Spec.algebraMap E L) := by
    refine (IsPullback.of_right (h₁₂ := pullback.snd (Spec.algebraMap k E) p)
      (h₂₂ := Spec.algebraMap k E) (v₁₃ := p) ?_ (by simp [φ])
      (IsPullback.of_hasPullback _ p).flip)
    simpa [φ, Spec.algebraMap_comp_algebraMap] using (IsPullback.of_hasPullback _ p).flip
  -- Replace `Y` by its base change to `E ×_k X`, and descend along the purely inseparable `L/E`.
  let q' := pullback.snd q (pullback.snd (Spec.algebraMap k E) p)
  obtain ⟨C, γ, _, _, b, j', sqC, hbj, hj'⟩ := exists_isPullback_of_isPurelyInseparable hφ β q'
    (pullback.lift j (β ≫ φ) (by simp [hj, φ])) (by simp [q'])
  refine ⟨_, Spec.algebraMap k E, ‹_›, ‹_›, Spec.algebraMap L K ≫ Spec.algebraMap E L, ?_, C, γ,
    ‹_›, ‹_›, a ≫ b, j' ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [Category.assoc, Spec.algebraMap_comp_algebraMap,
      Spec.algebraMap_comp_algebraMap]
  · convert sqB.paste_horiz sqC using 1
    apply pullback.hom_ext <;> simp [φ]
  · rw [Category.assoc, reassoc_of% hbj, pullback.lift_fst, haj]
  · rw [Category.assoc, pullback.condition, reassoc_of% hj']

end TauCeti.FiniteEtaleScheme
