/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Lifting a curried action to module endofunctors

An action of `C` on `M` lifts to module endofunctors for another action of `D` when its
functors, action transformations, inverse unitor and inverse associator are `D`-linear.
`curriedModuleAction` and `curriedModuleActionCoreMonoidal` share the underlying functor
and the monoidal coherence of alpha-induction and the double-dual comparison.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable (R : Type*) [Semiring R] (C D : Type*) [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] (M : Type*) [Category* M] [Preadditive M] [Linear R M]
  [MonoidalLeftAction C M] [MonoidalLeftAction D M]
  [∀ c : C, (actionLeft M c).Additive] [∀ c : C, (actionLeft M c).Linear R]
  (L : ∀ c : C, (actionLeft M c).LeftLinear D)
  (hmap : ∀ {c c' : C} (f : c ⟶ c'),
    letI := L c
    letI := L c'
    NatTrans.IsLeftLinear ((curriedAction C M).map f) D)

/-- Lift the curried `C`-action to `D`-module endofunctors using the given lineators. -/
def curriedModuleAction : C ⥤ ModuleFunctor R D M M where
  obj c := ⟨actionLeft M c, inferInstance, inferInstance, L c⟩
  map f := ⟨(curriedAction C M).map f, hmap f⟩
  map_id c := ModuleFunctor.hom_ext ((curriedAction C M).map_id c)
  map_comp f g := ModuleFunctor.hom_ext ((curriedAction C M).map_comp f g)

attribute [local instance] endofunctorMonoidalCategory in
/-- The inverse action unitor and associator give the monoidal structure of the lifted
curried action. The two compatibility hypotheses are precisely their `D`-linearity;
all remaining coherence is inherited from Mathlib's curried action. -/
def curriedModuleActionCoreMonoidal
    (hunit : letI := L (𝟙_ C)
      ∀ (d : D) (m : M), (λₗ[C] (d ⊙ₗ m)).inv =
        d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m)
    (htensor : ∀ (c c' : C),
      letI := L c
      letI := L c'
      letI := L (c ⊗ c')
      ∀ (d : D) (m : M),
        (μₗ (actionLeft M c) d (c' ⊙ₗ m) ≫ c ⊴ₗ μₗ (actionLeft M c') d m) ≫
          (αₗ c c' (d ⊙ₗ m)).inv = d ⊴ₗ (αₗ c c' m).inv ≫
            μₗ (actionLeft M (c ⊗ c')) d m) :
    (curriedModuleAction R C D M L hmap).CoreMonoidal where
  -- These fields are typed through the bundled functors of `curriedModuleAction`. Rewriting and
  -- simplification do not unfold those wrappers at reducible transparency, so the following
  -- `change`s expose the underlying action functors before applying the compatibility laws.
  εIso := ModuleFunctor.isoMk (actionUnitNatIso C M).symm ⟨fun d m => by
    rw [ModuleFunctor.tensorUnit_μₗ]
    change 𝟙 (d ⊙ₗ m) ≫ (λₗ[C] (d ⊙ₗ m)).inv =
      d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m
    simpa only [Category.id_comp] using hunit d m⟩
  μIso c c' := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => (αₗ c c' m).symm) fun {m m'} f => by
      -- The bundled source and target hide the action maps from the naturality simp lemmas.
      change c ⊴ₗ c' ⊴ₗ f ≫ (αₗ c c' m').inv = (αₗ c c' m).inv ≫ (c ⊗ c') ⊴ₗ f
      simp) ⟨fun d m => by
    rw [ModuleFunctor.tensorObj_μₗ]
    -- Once the bundled tensor lineator is exposed, this is precisely the supplied compatibility.
    exact htensor c c' d m⟩
  -- The unit and tensorator have the same components as `curriedActionMopMonoidal`, and
  -- `F ⊗ G = G ⋙ F` gives the same tensor order in `(M ⥤ M)ᴹᵒᵖ`. Thus each remaining
  -- coherence law is the corresponding `curriedActionMop` law evaluated at `m`.
  μIso_hom_natural_left {c c'} f c'' := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_left (curriedActionMop C M) f c'')
  μIso_hom_natural_right {c c'} c'' f := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_right (curriedActionMop C M) c'' f)
  associativity c c' c'' := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.associativity (curriedActionMop C M) c c' c'')
  left_unitality c := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.left_unitality (curriedActionMop C M) c)
  right_unitality c := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.right_unitality (curriedActionMop C M) c)

end TauCeti
