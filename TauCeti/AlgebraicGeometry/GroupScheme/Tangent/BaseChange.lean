/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Line
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Tangent lines under base change

Let `G` be a commutative group scheme over `S` with an action `ρ` of `O`, and `f : S' ⟶ S`. A
tangent line of `G` over a point `s ≫ f`, for `s : Spec B ⟶ S'`
(`TauCeti.GroupScheme.IsTangentLine`), gives a tangent line of the base change of `G` along `f`
over `s`, with the base-changed action and the same character `χ` and element `b`. The points of
the base change over `Spec B[ε]` are the points of `G` over the same scheme viewed over `S`
(main's `TauCeti.GroupScheme.baseChangePointMulEquivOfIso`); this identification respects the
tangent vectors, the substitutions `ε ↦ c ε` and the actions, for any action on the base change
whose endomorphisms are the base changes of those of `ρ`, such as
`TauCeti.AlgebraicGeometry.AbelianScheme.endBaseChange` for abelian schemes.

For a theta family `X` over `S` and an object `y : T ⟶ S`, this moves the tangent line of 7.1 (c)
of AS, which the signature condition of `X` gives at the point `t ≫ y` of `S`, to the abelian
scheme of `y` at `t`.

## Main results

* `TauCeti.GroupScheme.IsTangentLine.baseChange`: tangent lines pull back along base change.
-/

public section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open TauCeti.AlgebraicGeometry (dualNumberScale dualNumberScale_left)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  {ρ : O →+* End (CommGrp.mk G)} {B : CommRingCat.{u}}

/-- **Tangent lines pull back.** A tangent line of `G` over `s ≫ f`, on which `O` acts through
`χ` and into which `ρ b` maps all tangent vectors, gives one of the base change of `G` along `f`
over `s`, for any action `ρ'` on the base change that is the base change of `ρ`. -/
theorem IsTangentLine.baseChange {S' : Scheme.{u}} (f : S' ⟶ S) {s : Spec B ⟶ S'} {χ : O → B}
    {b : O} {L} (hL : IsTangentLine ρ (s ≫ f) χ b L)
    (ρ' : O →+* End ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)))
    (hρ' : ∀ a, (ρ' a).asHom.hom.hom.hom = (Over.pullback f).map (ρ a).asHom.hom.hom.hom) :
    ∃ L', @IsTangentLine S' ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)).X _
      ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)).comm O _ ρ' B s χ b L' := by
  set e := baseChangePointMulEquivOfIso f (Grp.mk G)
    (Over.isoMk (Iso.refl _) (by simp) :
      Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s ≫ f) ≅
        (Over.map f).obj (Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)))
  have he (p) : (e p).left = p.left ≫ Limits.pullback.fst G.hom f :=
    (baseChangePointMulEquivOfIso_apply_left _ _ _ p).trans (by simp)
  -- `e` is compatible with endomorphisms of `G` and their base changes.
  have hnat (p) (φ : G ⟶ G) : e (p ≫ (Over.pullback f).map φ) = e p ≫ φ := by
    have hpb : ((Over.pullback f).map φ).left ≫ Limits.pullback.fst G.hom f =
        Limits.pullback.fst G.hom f ≫ φ.left :=
      Limits.pullback.lift_fst _ _ _
    ext : 1
    erw [he, Over.comp_left, Over.comp_left, he]
    exact (Category.assoc _ _ _).trans ((congrArg (p.left ≫ ·) hpb).trans
      (Category.assoc _ _ _).symm)
  -- `e` is compatible with the substitutions `ε ↦ c ε`.
  have hscale (c : B) (p) : e (dualNumberScale s c ≫ p) = dualNumberScale (s ≫ f) c ≫ e p := by
    ext : 1
    simp only [he, Over.comp_left, dualNumberScale_left]
    exact Category.assoc _ _ _
  -- `e` preserves and reflects tangent vectors.
  have hmem (p) : p ∈ infinitesimalPoints _ (Spec.map (CommRingCat.ofHom
        (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ↔
      e p ∈ infinitesimalPoints G (Spec.map (CommRingCat.ofHom
        (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s ≫ f) := by
    rw [mem_infinitesimalPoints_iff_left, mem_infinitesimalPoints_iff_left, ← map_one e, he, he]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg (· ≫ Limits.pullback.fst G.hom f) h
      exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))
    · refine Limits.pullback.hom_ext ((Category.assoc _ _ _).trans
        (h.trans (Category.assoc _ _ _).symm)) ?_
      have h1 := Over.w p
      have h2 := Over.w (1 : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶
        ((Over.pullback f).mapGrp.obj (Grp.mk G)).X)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
        ((congrArg (_ ≫ ·) h2).symm.trans (Category.assoc _ _ _).symm))
  -- The tangent line over `s` is `e⁻¹ ∘ L`.
  let L' : Multiplicative B →* infinitesimalPoints
      ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)).X
      (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
      (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) :=
    { toFun c := ⟨e.symm (L c).val, (hmem _).2 (by simp)⟩
      map_one' := Subtype.ext (by simp; rfl)
      map_mul' a c := Subtype.ext (by simp; rfl) }
  refine ⟨L', ⟨fun a c h ↦ ?_, fun a c ↦ ?_, fun c d ↦ ?_, fun v hv ↦ ?_⟩⟩
  · exact hL.injective (Subtype.ext (e.symm.injective (congrArg Subtype.val h)))
  · apply e.injective
    simp only [L', MonoidHom.coe_mk, OneHom.coe_mk]
    erw [hρ' a, hnat]
    simpa using hL.comp_asHom a c
  · apply e.injective
    simp only [L', MonoidHom.coe_mk, OneHom.coe_mk]
    erw [hscale]
    simpa using hL.dualNumberScale_comp c d
  · obtain ⟨c, hc⟩ := hL.exists_comp_asHom_eq _ ((hmem v).1 hv)
    refine ⟨c, e.injective ?_⟩
    simp only [L', MonoidHom.coe_mk, OneHom.coe_mk]
    erw [hρ' b, hnat]
    simpa using hc

end TauCeti.GroupScheme
