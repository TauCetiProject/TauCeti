/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GroupoidObject.Comp
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Translating families of arrows of a groupoid object

Let `G` be a groupoid object in presheaves of types, with presheaf of arrows `G.R`, and compose
families of arrows `A ⟶ G.R` by `TauCeti.CategoryTheory.GroupoidObject.comp`.

The main results compare fibre products over `G.R` and over `G.X`. Let `p : L ⟶ W` and `W ⟶ G.X`,
let `α : L ⟶ G.R` be a family of arrows starting at the points of `W` under `L`, and let
`Y ⟶ W ×_X G.R` be a second family of such arrows. The presheaf `N` of pairs of points of `L` and
`Y` over the same point of `W`, together with a lift to `R₁` of the arrow `α⁻¹ γ` between the end
points of the two arrows, is a base change of `Y ⟶ W ×_X G.R`
(`TauCeti.CategoryTheory.GroupoidObject.isPullback_comp`) and of `(p, α) : L ⟶ W ×_X G.R`
(`TauCeti.CategoryTheory.GroupoidObject.isPullback_comp_inv`).
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G : GroupoidObject.{w} C}

variable {L W Y R₁ M N P Q : Cᵒᵖ ⥤ Type w}

variable {p : L ⟶ W} {i : W ⟶ G.X} {α : L ⟶ G.R} {yW : Y ⟶ W} {yR : Y ⟶ G.R} {r : R₁ ⟶ G.R}
  {mL : M ⟶ L} {mY : M ⟶ Y} {nM : N ⟶ M} {nR : N ⟶ R₁} {pW : P ⟶ W} {pR : P ⟶ G.R} {y : Y ⟶ P}

/-- The points `n` of `N` are the triples of a point of `L`, a point of `Y` over the same point of
`W` and a lift to `R₁` of the arrow `γ` with `α γ = yR`. -/
private lemma exists_app_iff (hα : α ≫ G.s = p ≫ i) (hy : yR ≫ G.s = yW ≫ i)
    (hM : IsPullback mL mY p yW)
    (hN : IsPullback nR nM r (G.comp (mL ≫ α ≫ G.i) (mY ≫ yR) (by simp [hα, hy, hM.w_assoc])))
    {U : Cᵒᵖ} (l : L.obj U) (a : Y.obj U) (z : R₁.obj U) :
    (∃ n : N.obj U, mL.app U (nM.app U n) = l ∧ mY.app U (nM.app U n) = a ∧ nR.app U n = z) ↔
      p.app U l = yW.app U a ∧ ∃ h, G.c (α.app U l) (r.app U z) h = yR.app U a := by
  constructor
  · rintro ⟨n, rfl, rfl, rfl⟩
    have h : r.app U (nR.app U n) = G.c (G.i.app U (α.app U (mL.app U (nM.app U n))))
        (yR.app U (mY.app U (nM.app U n))) _ :=
      congr($(hN.w).app U n).trans (G.comp_app_apply _ _ _ _)
    refine ⟨congr($(hM.w).app U (nM.app U n)), ?_, ?_⟩
    · rw [h, G.s_c, G.s_i]
    · exact (G.c_congr rfl h _).trans (G.c_i_c _ _ _ _)
  · rintro ⟨hla, h, hγ⟩
    obtain ⟨m, rfl, rfl⟩ := Types.exists_of_isPullback (hM.app U) l a hla
    obtain ⟨n, rfl, rfl⟩ := Types.exists_of_isPullback (hN.app U) z m <| by
      refine .trans ?_ ((G.c_congr rfl hγ (by rw [G.s_c]; exact G.t_i _)).trans
        (G.comp_app_apply (mL ≫ α ≫ G.i) (mY ≫ yR) _ m).symm)
      exact (G.i_c_c _ _ _ _).symm
    exact ⟨n, rfl, rfl, rfl⟩

/-- Let `α` be a family of arrows parametrized by `L` and `y = (yW, yR) : Y ⟶ W ×_X G.R` a second
one, starting at the same points of `W` over `M = L ×_W Y`, and let `N` be the base change of
`r : R₁ ⟶ G.R` along `α⁻¹ yR : M ⟶ G.R`. Then `N` is the base change of `y` along the morphism
`L ×_X R₁ ⟶ W ×_X G.R` that composes `α` with `r`. -/
theorem isPullback_comp (hα : α ≫ G.s = p ≫ i) (hy : yR ≫ G.s = yW ≫ i)
    (hM : IsPullback mL mY p yW)
    (hN : IsPullback nR nM r (G.comp (mL ≫ α ≫ G.i) (mY ≫ yR) (by simp [hα, hy, hM.w_assoc])))
    (hP : IsPullback pW pR i G.s) (hyW : y ≫ pW = yW) (hyR : y ≫ pR = yR)
    {qL : Q ⟶ L} {qR : Q ⟶ R₁} (hQ : IsPullback qL qR (α ≫ G.t) (r ≫ G.s))
    {n : N ⟶ Q} (hnL : n ≫ qL = nM ≫ mL) (hnR : n ≫ qR = nR) {c : Q ⟶ P}
    (hcW : c ≫ pW = qL ≫ p)
    (hcR : c ≫ pR = G.comp (qL ≫ α) (qR ≫ r) (by simpa using hQ.w)) :
    IsPullback (nM ≫ mY) n y c := by
  subst hyW hyR
  have key {U : Cᵒᵖ} := exists_app_iff (U := U) hα hy hM hN
  have hc {U : Cᵒᵖ} (q : Q.obj U) (a : Y.obj U) : y.app U a = c.app U q ↔
      p.app U (qL.app U q) = pW.app U (y.app U a) ∧ ∃ h,
        G.c (α.app U (qL.app U q)) (r.app U (qR.app U q)) h = pR.app U (y.app U a) := by
    have h₁ : pW.app U (c.app U q) = p.app U (qL.app U q) := congr($(hcW).app U q)
    have h₂ : pR.app U (c.app U q) = G.c (α.app U (qL.app U q)) (r.app U (qR.app U q)) _ :=
      congr($(hcR).app U q).trans (G.comp_app_apply _ _ _ q)
    exact ⟨fun h ↦ ⟨by rw [h, h₁], _, by rw [h, h₂]⟩,
      fun ⟨h, _, h'⟩ ↦ Types.ext_of_isPullback (hP.app U)
        (h.symm.trans h₁.symm) (h'.symm.trans h₂.symm)⟩
  have hL {U : Cᵒᵖ} (a : N.obj U) : qL.app U (n.app U a) = mL.app U (nM.app U a) :=
    congr($(hnL).app U a)
  have hR {U : Cᵒᵖ} (a : N.obj U) : qR.app U (n.app U a) = nR.app U a := congr($(hnR).app U a)
  refine .of_forall_isPullback_app fun U ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext a
    refine (hc (n.app U a) (mY.app U (nM.app U a))).2 ?_
    rw [hL, hR]
    exact (key _ _ _).1 ⟨a, rfl, rfl, rfl⟩
  · rintro a b ⟨h₁, h₂⟩
    refine Types.ext_of_isPullback (hN.app U) ?_ (Types.ext_of_isPullback (hM.app U) ?_ h₁)
    · rw [← hR, ← hR]
      exact congrArg _ h₂
    · rw [← hL, ← hL]
      exact congrArg _ h₂
  · intro a q haq
    obtain ⟨b, hbL, hbY, hbR⟩ := (key _ _ _).2 ((hc q a).1 haq)
    exact ⟨b, hbY, Types.ext_of_isPullback (hQ.app U) ((hL b).trans hbL) ((hR b).trans hbR)⟩

/-- In the situation of `isPullback_comp`, `N` is also the base change of `(p, α) : L ⟶ W ×_X G.R`
along the morphism `Y ×_X R₁ ⟶ W ×_X G.R` that composes `yR` with the inverse of `r`, where the
fibre product is formed with the targets of the arrows. -/
theorem isPullback_comp_inv (hα : α ≫ G.s = p ≫ i) (hy : yR ≫ G.s = yW ≫ i)
    (hM : IsPullback mL mY p yW)
    (hN : IsPullback nR nM r (G.comp (mL ≫ α ≫ G.i) (mY ≫ yR) (by simp [hα, hy, hM.w_assoc])))
    (hP : IsPullback pW pR i G.s) {j : L ⟶ P} (hjW : j ≫ pW = p) (hjR : j ≫ pR = α)
    {qY : Q ⟶ Y} {qR : Q ⟶ R₁} (hQ : IsPullback qY qR (yR ≫ G.t) (r ≫ G.t))
    {n : N ⟶ Q} (hnY : n ≫ qY = nM ≫ mY) (hnR : n ≫ qR = nR) {c : Q ⟶ P}
    (hcW : c ≫ pW = qY ≫ yW)
    (hcR : c ≫ pR = G.comp (qY ≫ yR) (qR ≫ r ≫ G.i) (by simpa using hQ.w)) :
    IsPullback (nM ≫ mL) n j c := by
  subst hjW hjR
  have key {U : Cᵒᵖ} := exists_app_iff (U := U) hα hy hM hN
  have hc {U : Cᵒᵖ} (q : Q.obj U) (l : L.obj U) : j.app U l = c.app U q ↔
      pW.app U (j.app U l) = yW.app U (qY.app U q) ∧ ∃ h,
        G.c (pR.app U (j.app U l)) (r.app U (qR.app U q)) h = yR.app U (qY.app U q) := by
    have h₁ : pW.app U (c.app U q) = yW.app U (qY.app U q) := congr($(hcW).app U q)
    have h₂ : pR.app U (c.app U q) = G.c (yR.app U (qY.app U q))
        (G.i.app U (r.app U (qR.app U q))) _ :=
      congr($(hcR).app U q).trans (G.comp_app_apply _ _ _ q)
    refine ⟨fun h ↦ ⟨by rw [h, h₁], ?_, ?_⟩, fun ⟨h, h', h''⟩ ↦
      Types.ext_of_isPullback (hP.app U) (h.trans h₁.symm) ?_⟩
    · rw [h, h₂, G.t_c, G.t_i]
    · exact (G.c_congr (by rw [h, h₂]) rfl _).trans (G.c_i_c_right _ _ _ _)
    · refine Eq.trans ?_ h₂.symm
      exact (G.c_c_i_right _ _ h' (by rw [G.t_c, G.s_i])).symm.trans (G.c_congr h'' rfl _)
  have hY {U : Cᵒᵖ} (a : N.obj U) : qY.app U (n.app U a) = mY.app U (nM.app U a) :=
    congr($(hnY).app U a)
  have hR {U : Cᵒᵖ} (a : N.obj U) : qR.app U (n.app U a) = nR.app U a := congr($(hnR).app U a)
  refine .of_forall_isPullback_app fun U ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext a
    refine (hc (n.app U a) (mL.app U (nM.app U a))).2 ?_
    rw [hY, hR]
    exact (key _ _ _).1 ⟨a, rfl, rfl, rfl⟩
  · rintro a b ⟨h₁, h₂⟩
    refine Types.ext_of_isPullback (hN.app U) ?_ (Types.ext_of_isPullback (hM.app U) h₁ ?_)
    · rw [← hR, ← hR]
      exact congrArg _ h₂
    · rw [← hY, ← hY]
      exact congrArg _ h₂
  · intro l q hlq
    obtain ⟨b, hbL, hbY, hbR⟩ := (key _ _ _).2 ((hc q l).1 hlq)
    exact ⟨b, hbL, Types.ext_of_isPullback (hQ.app U) ((hY b).trans hbY) ((hR b).trans hbR)⟩

end TauCeti.CategoryTheory.GroupoidObject
