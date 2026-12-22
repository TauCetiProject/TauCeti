/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic

/-!
# Vanishing of the right derived functors of a composite

Let `F : C ⥤ D` and `G : D ⥤ E` be left exact additive functors between abelian categories, where
`F` sends injective objects to `G`-acyclic objects. If the right derived functors of `F` vanish at
`X` in degrees above `a`, and those of `G` vanish in degrees above `c`, then those of `F ⋙ G`
vanish at `X` in degrees above `a + c`.

The hypothesis on injective objects holds if `F` preserves them, for instance if `F` is right
adjoint to an exact functor. It is weaker: induction followed by restriction to the same subgroup
does not preserve injective objects in general.

The proof is by dimension shifting along `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective, which lowers `a`
by one. For `a = 0` the object `X` is acyclic for `F`, and
`CategoryTheory.Functor.rightDerivedCompObjIsoOfRightAcyclic` applies. No spectral sequence is used.

## Main results

* `CategoryTheory.Functor.isZero_rightDerived_comp_obj`: the vanishing above `a + c`.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  {D : Type*} [Category* D] [Abelian D] [EnoughInjectives D]
  {E : Type*} [Category* E] [Abelian E]

/-- If `Rⁿ F` vanishes at `X` for `n > a` and `Rⁿ G` vanishes for `n > c`, then `Rⁿ (F ⋙ G)`
vanishes at `X` for `n > a + c`. Here `F` and `G` are left exact, and `F` sends injective objects to
`G`-acyclic objects. -/
theorem isZero_rightDerived_comp_obj (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {a c : ℕ} {X : C}
    (hF : ∀ n, a < n → IsZero ((F.rightDerived n).obj X))
    (hG : ∀ Y n, c < n → IsZero ((G.rightDerived n).obj Y)) {n : ℕ} (hn : a + c < n) :
    IsZero (((F ⋙ G).rightDerived n).obj X) := by
  induction a generalizing X n with
  | zero =>
    have hX : F.rightAcyclic X := (F.rightAcyclic_iff X).2 fun q ↦ hF (q + 1) q.succ_pos
    exact (hG _ n (by omega)).of_iso (F.rightDerivedCompObjIsoOfRightAcyclic G hFG hX n)
  | succ a ih =>
    -- `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective: `Q` satisfies the hypothesis for `a`.
    let S := ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under X))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine ((F ⋙ G).isZero_rightDerived_obj_X₃_iff hS m).1 (ih (fun j hj ↦ ?_) (by omega))
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (F.isZero_rightDerived_obj_X₃_iff hS j).2 (hF _ (by omega))

end CategoryTheory.Functor
