/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.Data.Fintype.Option

/-!
# Induction on finite simplicial sets

A property of finite simplicial sets holds for all finite shapes if it holds for empty
shapes and standard simplices and passes to pushouts along monomorphisms. At each
skeleton the attaching map is a finite coproduct of boundary inclusions.

The attaching pushouts come from Joël Riou's construction `SSet.relativeCellComplexOfMono`
in Mathlib's `AlgebraicTopology/SimplicialSet/Skeleton.lean`.
-/

public section

open CategoryTheory Limits Simplicial

universe u

instance (K : SSet.{u}) [K.Finite] : K.op.Finite :=
  ⟨Finite.of_equiv K.N SSet.N.opEquiv.symm.toEquiv⟩

namespace SSet.Finite

variable {P : SSet.{u} → Prop}
  (empty : ∀ X : SSet.{u}, ¬ X.Nonempty → P X)
  (glue : ∀ {A B D K : SSet.{u}} [A.Finite] [B.Finite] [D.Finite]
    {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ K} {b : D ⟶ K} [Mono l],
    IsPushout t l r b → P A → P B → P D → P K)

include glue in
private lemma of_iso {X Y : SSet.{u}} [X.Finite] (e : X ≅ Y) (h : P X) : P Y := by
  have sq : CommSq (𝟙 X) (𝟙 X) e.hom e.hom := ⟨rfl⟩
  exact glue (IsPushout.of_horiz_isIso sq) h h h

include empty glue in
private lemma sigma_const {X : SSet.{u}} [X.Finite] (h : P X) (ι : Type u) [_root_.Finite ι] :
    P (∐ fun _ : ι ↦ X) := by
  refine _root_.Finite.induction_empty_option
    (P := fun α ↦ _root_.Finite α → P (∐ fun _ : α ↦ X)) ?_ ?_ ?_ ι inferInstance
  · intro α β e ih hβ
    have := _root_.Finite.of_equiv β e.symm
    exact of_iso glue (Sigma.whiskerEquiv e (fun _ ↦ Iso.refl X)) (ih this)
  · intro _
    apply empty
    intro h₀
    exact Subcomplex.not_nonempty_bot (X := X)
      (nonempty_of_hom (Y := ∐ fun _ : PEmpty.{u + 1} ↦ X) (Sigma.desc fun i ↦ nomatch i))
  · intro α _ ih _
    let Y := fun _ : Option α ↦ X
    let i : (∐ fun _ : α ↦ X) ⟶ ∐ Y := Sigma.desc fun a ↦ Sigma.ι Y (some a)
    have hc : IsColimit (BinaryCofan.mk i (Sigma.ι Y none)) := by
      refine BinaryCofan.IsColimit.mk _ (fun f g ↦ Sigma.desc fun a ↦
        match a with
        | none => g
        | some a => Sigma.ι (fun _ : α ↦ X) a ≫ f) ?_ ?_ ?_
      · intro _ f g
        apply Sigma.hom_ext
        intro a
        simp [i]
      · intro _ f g
        simp
      · intro _ f g m hm hn
        apply Sigma.hom_ext (f := Y)
        rintro (_ | a)
        · simpa using hn
        · simpa [i] using congrArg (Sigma.ι (fun _ : α ↦ X) a ≫ ·) hm
    let h₀ : IsInitial ((⊥ : X.Subcomplex) : SSet) := Subcomplex.isInitialBot
    have : Mono (h₀.to (Y none)) := by
      rw [h₀.hom_ext (h₀.to (Y none)) (⊥ : X.Subcomplex).ι]
      infer_instance
    exact glue (IsPushout.of_is_coproduct' hc h₀)
      (empty _ Subcomplex.not_nonempty_bot) (ih inferInstance) h

open relativeCellComplexOfMono

include empty glue in
/-- Induction on finite simplicial sets using empty shapes, standard simplices and pushouts
along monomorphisms. This applies to properties such as preservation of colimits of a shape. -/
theorem induction_of_isPushout (simplex : ∀ d : ℕ, P Δ[d]) (X : SSet.{u}) [X.Finite] :
    P X := by
  obtain ⟨n, hn⟩ := X.hasDimensionLT_of_finite
  induction n generalizing X with
  | zero => exact empty X ((notNonempty_iff_hasDimensionLT_zero X).2 hn)
  | succ n ih =>
    let i := (⊥ : X.Subcomplex).ι
    have top : skeletonOfMono i (n + 1) = ⊤ := by
      refine (Subcomplex.eq_top_iff_contains_nonDegenerate _).2 fun d x hx ↦ ?_
      exact (mem_skeletonOfMono_obj_iff_of_nonDegenerate i ⟨x, hx⟩ _).2
        (.inr (X.dim_lt_of_nonDegenerate ⟨x, hx⟩ (n + 1)))
    refine of_iso glue (Subcomplex.eqToIso top ≪≫ Subcomplex.topIso X) ?_
    have sk : ∀ d : ℕ, d ≤ n + 1 → P (skeletonOfMono i d) := by
      intro d hd
      induction d with
      | zero =>
        rw [skeletonOfMono_zero]
        simpa [i] using empty _ (Subcomplex.not_nonempty_bot (X := X))
      | succ d prev =>
        have : _root_.Finite (Cell i d) :=
          _root_.Finite.of_injective (fun c : Cell i d ↦ c.simplex) (by
            intro a b h
            exact Cell.ext h)
        have hd' : d ≤ n := Nat.le_of_succ_le_succ hd
        have hb : (∂Δ[d] : SSet.{u}).HasDimensionLT n := by
          exact hasDimensionLT_of_le _ d n hd'
        have : Mono (l i d) := (isPullback i d).mono_snd_of_mono
        exact glue (isPushout i d) (sigma_const empty glue (ih _ hb) (Cell i d))
          (prev (by omega)) (sigma_const empty glue (simplex d) (Cell i d))
    exact sk _ le_rfl

end SSet.Finite
