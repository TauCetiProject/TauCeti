/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Basic
import Mathlib.RingTheory.Etale.Field
import TauCeti.AlgebraicGeometry.FiniteEtale.IterateFrobenius
import TauCeti.AlgebraicGeometry.FiniteEtale.CofilteredLimit
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Finite étale covers descend from algebraic to finite separable field extensions

Let `X` be a quasi-compact quasi-separated scheme over a field `k`, let `K` be an algebraic
extension of `k`, not necessarily separable, and let `X_K = X ×_k K`. Every finite étale cover `A`
of `X_K` is the base change of a finite étale cover of `W ×_k X` for a finite étale `k`-scheme `W`
with a `K`-point; moreover a morphism over `X` from `A` to an étale `X`-scheme descends with `A`
(`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isAlgebraic`).

The proof has two steps. Since `X_K` is the limit of the schemes `L ×_k X` over the finite
subextensions `L` of `K`, the cover descends to some `L ×_k X`
(`TauCeti.FiniteEtaleScheme.exists_isPullback_hom_of_isLimit`). Let `E` be the separable closure of
`k` in `L`. The extension `L/E` is finite purely inseparable, so the cover descends to `E ×_k X`
(`TauCeti.FiniteEtaleScheme.exists_isPullback_of_hasExponent`).

The finite étale `k`-scheme of the statement is `W = Spec E`, with the `K`-point given by the
inclusion of `E` in `K`.

If `k` is separably closed, the `K`-point of `W` comes from a `k`-point, so every finite étale cover
of `X_K` is the base change of a finite étale cover of `X`
(`TauCeti.FiniteEtaleScheme.essSurj_pullback_of_isAlgebraic_of_isSepClosed`). In that case `K / k`
is purely inseparable.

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
  have hκ (L : FiniteSubextension k K) : κ.hom ≫ c.π.app (op L) ≫
      eqToHom (congrArg Spec (finiteSubextensionDiagram_obj k K L)) =
        Spec.algebraMap L.val K := finiteSubextensionSpecCone_π_app k K L
  let L₀ : FiniteSubextension k K := ⟨⊥, inferInstance⟩
  have : IsIso (Spec.algebraMap k L₀.val) :=
    inferInstanceAs (IsIso (Spec.algebraMap k (⊥ : IntermediateField k K)))
  let m : S.obj (op L₀) ⟶ Spec (.of k) :=
    eqToHom (congrArg Spec (finiteSubextensionDiagram_obj k K L₀)) ≫ Spec.algebraMap k L₀.val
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
    asIso (pullback.map (S.map j.hom) t (Spec.algebraMap k L.val) p
      (eqToHom (congrArg Spec (finiteSubextensionDiagram_obj k K L))) (𝟙 X) m
      (finiteSubextensionDiagram_op_comp_Spec_map_comp_algebraMap k K j.hom) (by simp [ht]))
  refine ⟨L, B, β ≫ E.hom, inferInstance, inferInstance, a, b, ?_, hab, by simp [hb, τ, E]⟩
  refine sqB.of_iso (Iso.refl _) (Iso.refl _) e.symm E (by simp) (by simp) (by simp) ?_
  refine (Iso.eq_inv_comp e).2 ?_
  apply pullback.hom_ext
  · simpa [E, c', e] using congrArg (v ≫ ·) (hκ L)
  · simp [E, c', e]

/-- **Finite étale covers descend from an algebraic extension to a finite étale scheme.** Let `X`
be a quasi-compact quasi-separated scheme over a field `k`, `K` an algebraic extension of `k` and
`T = K ×_k X`. For every finite étale cover `A` of `T` there are a finite étale `k`-scheme `W`, a
`K`-point `w` of `W` and a finite étale cover `B` of `W ×_k X` whose base change along
`T ⟶ W ×_k X` is `A`. Every morphism over `X` from `A` to an étale `X`-scheme `Y` factors through
`B`. -/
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
  obtain ⟨C, γ, _, _, b, j', sqC, hbj, hj'⟩ := exists_isPullback_of_hasExponent hφ β q'
    (pullback.lift j (β ≫ φ) (by simp [hj, φ])) (by simp [q'])
  refine ⟨_, Spec.algebraMap k E, ‹_›, ‹_›, Spec.algebraMap L K ≫ Spec.algebraMap E L, ?_, C, γ,
    ‹_›, ‹_›, a ≫ b, j' ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [Category.assoc, Spec.algebraMap_comp_algebraMap,
      Spec.algebraMap_comp_algebraMap]
  · convert sqB.paste_horiz sqC using 1
    apply pullback.hom_ext <;> simp [φ]
  · rw [Category.assoc, reassoc_of% hbj, pullback.lift_fst, haj]
  · rw [Category.assoc, pullback.condition, reassoc_of% hj']

/-- **Finite étale covers and algebraic extensions of a separably closed field.** Let `X` be a
quasi-compact quasi-separated scheme over a separably closed field `k`, and `T` its base change to
an algebraic extension `K` of `k`. Every finite étale `T`-scheme is the base change of a finite
étale `X`-scheme. -/
theorem essSurj_pullback_of_isAlgebraic_of_isSepClosed [IsSepClosed k]
    (sq : IsPullback v u (Spec.algebraMap k K) p) : (pullback u).EssSurj := by
  refine ⟨fun Y ↦ ?_⟩
  obtain ⟨W, ω, _, _, w, hw, B, β, _, _, a, -, sqB, -⟩ :=
    exists_isPullback_of_isAlgebraic sq Y.obj.hom (𝟙 X) (Y.obj.hom ≫ u) (by simp)
  -- The `K`-point `w` of the finite étale `k`-scheme `W` comes from a `k`-point `w₀`.
  have : FormallyUnramified (Over.mk ω).hom := inferInstanceAs (FormallyUnramified ω)
  have : LocallyOfFiniteType (Over.mk ω).hom := inferInstanceAs (LocallyOfFiniteType ω)
  obtain ⟨w₀, hw₀⟩ := (Over.specOverMap_comp_bijective_of_isSepClosed (Over.mk ω)
    (Algebra.ofId k K)).surjective (Over.homMk w hw)
  have hw₀' : Spec.algebraMap k K ≫ w₀.left = w := by
    simpa using congrArg CommaMorphism.left hw₀
  let t : X ⟶ Limits.pullback ω p := pullback.lift (p ≫ w₀.left) (𝟙 X) (by
    have h : w₀.left ≫ ω = Spec.algebraMap k k := Over.w w₀
    rw [Category.assoc, h, Spec.algebraMap_self, Category.comp_id, Category.id_comp])
  have ht : u ≫ t = pullback.lift (v ≫ w) u (by rw [Category.assoc, hw, sq.w]) := by
    apply pullback.hom_ext
    · simp only [t, Category.assoc, pullback.lift_fst, ← hw₀', sq.w_assoc]
    · simp [t]
  let e : (pullback (u ≫ t)).obj (ofHom β) ≅ Y := by
    rw [← ht] at sqB
    exact ObjectProperty.isoMk _ (Over.isoMk sqB.isoPullback.symm sqB.isoPullback_inv_snd)
  exact ⟨(pullback t).obj (ofHom β), ⟨(pullbackComp u t).symm.app _ ≪≫ e⟩⟩

end TauCeti.FiniteEtaleScheme
