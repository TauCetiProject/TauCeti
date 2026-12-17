/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Lifting tests for pullback-hom corners on a generated class

For a bifunctor with a right adjoint in each variable, the relative lifting test in one
variable can be transferred to the other. Thus it suffices to check a family of generators.
The two pullback corners suffice even when pushout products do not exist.
-/

public section

namespace CategoryTheory.ParametrizedAdjunction

variable {C₁ : Type*} {C₂ : Type*} {C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  {B : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}

/-- Transpose a relative lifting test directly between the two pullback corners. -/
lemma hasLiftingProperty_pullbackObjObjπ_of_hasLiftingProperty (adj : B ⊣₂ G) (adj' : B.flip ⊣₂ H)
    {K L : C₁} {j : K ⟶ L} {X Y : C₂} {i : X ⟶ Y} {E F : C₃} {p : E ⟶ F}
    (P : G.PullbackObjObj j p) (R : H.PullbackObjObj i p)
    (h : HasLiftingProperty i P.π) : HasLiftingProperty j R.π := by
  constructor
  intro a b sq
  let e {U : C₁} {V : C₂} {Z : C₃} :
      (U ⟶ (H.obj (.op V)).obj Z) ≃ (V ⟶ (G.obj (.op U)).obj Z) :=
    adj'.homEquiv.symm.trans adj.homEquiv
  have hj {V : C₂} {Z : C₃} (x : L ⟶ (H.obj (.op V)).obj Z) :
      e (j ≫ x) = e x ≫ (G.map j.op).app Z := by
    exact (congrArg adj.homEquiv (adj'.homEquiv_symm_naturality_two j x)).trans
      (adj.homEquiv_naturality_one j _)
  have hi {U : C₁} {Z : C₃} (x : U ⟶ (H.obj (.op Y)).obj Z) :
      e (x ≫ (H.map i.op).app Z) = i ≫ e x := by
    exact (congrArg adj.homEquiv (adj'.homEquiv_symm_naturality_one i x)).trans
      (adj.homEquiv_naturality_two i _)
  have hp {U : C₁} {V : C₂} (x : U ⟶ (H.obj (.op V)).obj E) :
      e (x ≫ (H.obj (.op V)).map p) = e x ≫ (G.obj (.op U)).map p := by
    exact (congrArg adj.homEquiv (adj'.homEquiv_symm_naturality_three p x)).trans
      (adj.homEquiv_naturality_three p _)
  have w := sq.w_assoc R.snd
  rw [R.π_snd] at w
  let y := P.isPullback.lift (e a) (e (b ≫ R.snd)) (by rw [← hp, ← hj, w])
  have s : CommSq (e (b ≫ R.fst)) i P.π y := by
    constructor
    apply P.isPullback.hom_ext
    · simp only [y, Category.assoc, P.π_fst, P.isPullback.lift_fst, ← hj, ← hi,
        ← sq.w_assoc, R.π_fst]
    · simp only [y, Category.assoc, P.π_snd, P.isPullback.lift_snd, ← hp, ← hi,
        R.isPullback.w]
  refine ⟨⟨⟨e.symm s.lift, ?_, ?_⟩⟩⟩
  · apply e.injective
    rw [hj, Equiv.apply_symm_apply, ← P.π_fst, ← Category.assoc, s.fac_right]
    exact P.isPullback.lift_fst _ _ _
  · apply R.isPullback.hom_ext
    · apply e.injective
      rw [Category.assoc, R.π_fst, hi, Equiv.apply_symm_apply, s.fac_left]
    · apply e.injective
      rw [Category.assoc, R.π_snd, hp, Equiv.apply_symm_apply, ← P.π_snd,
        ← Category.assoc, s.fac_right]
      exact P.isPullback.lift_snd _ _ _

/-- Suppose the pullback-hom against `p` of each generator in `T` lifts against all of `S`.
Then the same holds for every `f` lifting on the left against every map lifting on the right
against `T`. It suffices to test one corner for each generator. For each test map in `S` we
only require a pullback-hom against `p`. -/
lemma rlp_pullbackObjObjπ_of_llp_rlp (adj : B ⊣₂ G) (adj' : B.flip ⊣₂ H)
    {T : MorphismProperty C₂} {S : MorphismProperty C₁} {E F : C₃} {p : E ⟶ F}
    (hT : ∀ ⦃X Y⦄ (i : X ⟶ Y), T i → ∃ R : H.PullbackObjObj i p, S.rlp R.π)
    {A A' : C₂} {f : A ⟶ A'} (hf : T.rlp.llp f) (R : H.PullbackObjObj f p)
    (corners : ∀ ⦃K L⦄ (j : K ⟶ L), S j →
      Nonempty (G.PullbackObjObj j p)) : S.rlp R.π := by
  intro K L j hj
  obtain ⟨P⟩ := corners j hj
  refine adj.hasLiftingProperty_pullbackObjObjπ_of_hasLiftingProperty adj' P R (hf _ ?_)
  intro X Y i hi
  obtain ⟨R', hR'⟩ := hT i hi
  exact adj'.hasLiftingProperty_pullbackObjObjπ_of_hasLiftingProperty adj R' P (hR' j hj)

end CategoryTheory.ParametrizedAdjunction
