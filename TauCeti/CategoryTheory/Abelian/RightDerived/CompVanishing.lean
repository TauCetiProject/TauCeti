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
by one. For `a = 0` the object `X` is acyclic for `F`. Then `F` sends an injective resolution of `X`
to a `G`-acyclic resolution of `F X`, so `Rⁿ (F ⋙ G) X ≅ Rⁿ G (F X)`. No spectral sequence is used.

## Main results

* `CategoryTheory.Functor.rightAcyclic_comp`: if `X` is acyclic for `F` and `F X` is
  acyclic for `G`, then `X` is acyclic for `F ⋙ G`.
* `CategoryTheory.Functor.isZero_rightDerived_comp_obj`: the vanishing above `a + c`.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  {D : Type*} [Category* D] [Abelian D] [EnoughInjectives D]
  {E : Type*} [Category* E] [Abelian E]

/-- Let `F` and `G` be left exact, and suppose that `F` sends injective objects to `G`-acyclic
objects. If `A` is acyclic for `F`, then the right derived functors of `F ⋙ G` at `A` are those of
`G` at `F.obj A`. -/
private noncomputable def rightDerivedCompObjIsoOfRightAcyclic (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {A : C} (hA : F.rightAcyclic A)
    (n : ℕ) : ((F ⋙ G).rightDerived n).obj A ≅ (G.rightDerived n).obj (F.obj A) :=
  let I := injectiveResolution A
  haveI := F.quasiIso_mapResolutionι_of_rightAcyclic I hA
  I.isoRightDerivedObj (F ⋙ G) n ≪≫
    (HomologicalComplex.homologyMapIso ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (F ⋙ G)) (.up ℕ)).app I.cocomplex) n).symm ≪≫
    (G.rightDerivedObjIsoOfAcyclicResolution (F.mapResolutionι I)
      (fun m ↦ hFG _ (I.injective m)) n).symm

/-- Let `F` and `G` be left exact, and suppose that `F` sends injective objects to `G`-acyclic
objects. If `X` is acyclic for `F` and `F.obj X` is acyclic for `G`, then `X` is acyclic for
`F ⋙ G`. -/
theorem rightAcyclic_comp (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {X : C} (hF : F.rightAcyclic X)
    (hG : G.rightAcyclic (F.obj X)) : (F ⋙ G).rightAcyclic X :=
  ((F ⋙ G).rightAcyclic_iff X).2 fun q ↦ ((G.rightAcyclic_iff _).1 hG q).of_iso
    (F.rightDerivedCompObjIsoOfRightAcyclic G hFG hF (q + 1))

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
