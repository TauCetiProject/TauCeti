/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Homology.ShortComplex.Injective

/-!
# Vanishing of the right derived functors of a composite

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories, where `G` is left
exact and `F` sends injective objects to `G`-acyclic objects. If the right derived functors of `F`
vanish at `X` in degrees above `a`, and those of `G` vanish in degrees above `c`, then those of
`F ⋙ G` vanish at `X` in degrees above `a + c`.

The hypothesis on injective objects holds if `F` preserves them, for instance if `F` is right
adjoint to an exact functor. It is weaker: induction followed by restriction to the same subgroup
does not preserve injective objects in general.

The proof is by dimension shifting along `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective, which lowers `a`
by one. For `a = 0` the object `X` is acyclic for `F`. Then `F` sends an injective resolution of `X`
to a `G`-acyclic resolution `K` of the kernel `Z` of `K⁰ ⟶ K¹`, so `Rⁿ (F ⋙ G) X ≅ Rⁿ G Z`. Here
`Z ≅ F X` if `F` is left exact, but this is not needed. No spectral sequence is used.

## Main results

* `CategoryTheory.Functor.isZero_rightDerived_comp_obj`: the vanishing above `a + c`.
* `CategoryTheory.Functor.rightDerivedOneCompObjIso`: `R¹ (F ⋙ G) (X) ≅ R¹ G (F X)` if only
  `R¹ F (X) = 0`, for `F` and `G` left exact with `R¹ G` zero on `F I` for every injective `I`.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  {D : Type*} [Category* D] [Abelian D] [EnoughInjectives D]
  {E : Type*} [Category* E] [Abelian E]

/-- Let `F` be additive and `G` left exact, and suppose that `F` sends injective objects to
`G`-acyclic objects. If `X` is acyclic for `F`, then `Rⁿ (F ⋙ G)` vanishes at `X` in every
degree in which `Rⁿ G` vanishes. -/
private theorem isZero_rightDerived_comp_obj_of_rightAcyclic (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {X : C} (hX : F.rightAcyclic X)
    {n : ℕ} (hG : ∀ Y, IsZero ((G.rightDerived n).obj Y)) :
    IsZero (((F ⋙ G).rightDerived n).obj X) := by
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  -- `K` is a `G`-acyclic resolution of the kernel of `K⁰ ⟶ K¹`.
  let ι : (CochainComplex.single₀ D).obj (Limits.kernel (K.d 0 1)) ⟶ K :=
    (CochainComplex.fromSingle₀Equiv _ _).symm
      ⟨Limits.kernel.ι (K.d 0 1), Limits.kernel.condition _⟩
  have hι : ι.f 0 = Limits.kernel.ι (K.d 0 1) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have : QuasiIso ι := ⟨fun m ↦ by
    cases m with
    | zero =>
      refine (CochainComplex.quasiIsoAt_zero_iff_exact_and_mono_f_zero ι).2 ⟨?_, ?_⟩
      · simp only [hι]
        exact ShortComplex.exact_kernel _
      · rw [hι]
        infer_instance
    | succ m =>
      exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)).2
        (I.exactAt_map_of_rightAcyclic F hX m)⟩
  exact (hG (Limits.kernel (K.d 0 1))).of_iso (I.isoRightDerivedObj (F ⋙ G) n ≪≫
    (HomologicalComplex.homologyMapIso ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (F ⋙ G)) (.up ℕ)).app I.cocomplex) n).symm ≪≫
    (G.rightDerivedObjIsoOfAcyclicResolution ι (fun m ↦ hFG _ (I.injective m)) n).symm)

/-- If `Rⁿ F` vanishes at `X` for `n > a` and `Rⁿ G` vanishes for `n > c`, then `Rⁿ (F ⋙ G)`
vanishes at `X` for `n > a + c`. Here `F` is additive, `G` is left exact, and `F` sends injective
objects to `G`-acyclic objects. -/
theorem isZero_rightDerived_comp_obj (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) {a c : ℕ} {X : C}
    (hF : ∀ n, a < n → IsZero ((F.rightDerived n).obj X))
    (hG : ∀ Y n, c < n → IsZero ((G.rightDerived n).obj Y)) {n : ℕ} (hn : a + c < n) :
    IsZero (((F ⋙ G).rightDerived n).obj X) := by
  induction a generalizing X n with
  | zero =>
    have hX : F.rightAcyclic X := (F.rightAcyclic_iff X).2 fun q ↦ hF (q + 1) q.succ_pos
    exact F.isZero_rightDerived_comp_obj_of_rightAcyclic G hFG hX fun Y ↦ hG Y n (by omega)
  | succ a ih =>
    -- `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective: `Q` satisfies the hypothesis for `a`.
    have hS := InjectivePresentation.shortExact_shortComplex (EnoughInjectives.presentation X).some
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine ((F ⋙ G).isZero_rightDerived_obj_X₃_iff hS m).1 (ih (fun j hj ↦ ?_) (by omega))
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (F.isZero_rightDerived_obj_X₃_iff hS j).2 (hF _ (by omega))

variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (hFG : ∀ I : C, Injective I → IsZero ((G.rightDerived 1).obj (F.obj I)))

/-- **The first right derived functor of a composite.** Let `F` and `G` be left exact, with `R¹ G`
zero on `F I` for every injective `I`. If `R¹ F (X) = 0`, then `R¹ (F ⋙ G) (X) ≅ R¹ G (F X)`. -/
noncomputable def rightDerivedOneCompObjIso {X : C} (hX : IsZero ((F.rightDerived 1).obj X)) :
    ((F ⋙ G).rightDerived 1).obj X ≅ (G.rightDerived 1).obj (F.obj X) :=
  have hS := (EnoughInjectives.presentation X).some.shortExact_shortComplex
  (F ⋙ G).rightDerivedOneIsoCokernel hS ≪≫
    (G.rightDerivedOneIsoCokernelOfIsZero (F.shortExact_map_of_isZero_rightDerived_one hS hX)
      (hFG _ inferInstance)).symm

/-- Both sides are the cokernel of `G (F I) ⟶ G (F Q)`, for the chosen `0 ⟶ X ⟶ I ⟶ Q ⟶ 0`. -/
theorem rightDerivedOneCompObjIso_hom {X : C} (hX : IsZero ((F.rightDerived 1).obj X)) :
    (G.rightDerivedOneCompObjIso F hFG hX).hom = ((F ⋙ G).rightDerivedOneIsoCokernel
        (EnoughInjectives.presentation X).some.shortExact_shortComplex).hom ≫
      (G.rightDerivedOneIsoCokernelOfIsZero (F.shortExact_map_of_isZero_rightDerived_one
        (EnoughInjectives.presentation X).some.shortExact_shortComplex hX)
        (hFG _ inferInstance)).inv :=
  (rfl)

/-- The isomorphism `R¹ (F ⋙ G) (X) ≅ R¹ G (F X)` is natural in `X` with `R¹ F (X) = 0`. -/
@[reassoc]
theorem rightDerivedOneCompObjIso_hom_naturality {X Y : C} (φ : X ⟶ Y)
    (hX : IsZero ((F.rightDerived 1).obj X)) (hY : IsZero ((F.rightDerived 1).obj Y)) :
    ((F ⋙ G).rightDerived 1).map φ ≫ (G.rightDerivedOneCompObjIso F hFG hY).hom =
      (G.rightDerivedOneCompObjIso F hFG hX).hom ≫ (G.rightDerived 1).map (F.map φ) := by
  let P := (EnoughInjectives.presentation X).some
  let Q := (EnoughInjectives.presentation Y).some
  let ψ : P.shortComplex ⟶ Q.shortComplex := P.shortExact_shortComplex.homOfInjective φ
  have hψ : ψ.τ₁ = φ := P.shortExact_shortComplex.homOfInjective_τ₁ (T := Q.shortComplex) φ
  rw [rightDerivedOneCompObjIso_hom, rightDerivedOneCompObjIso_hom, ← hψ]
  exact (((CommSq.mk ((F ⋙ G).rightDerivedOneIsoCokernel_inv_naturality _ _ ψ)).vert_inv
    (g := Iso.symm _) (h := Iso.symm _)).vert_comp (CommSq.mk
      (G.rightDerivedOneIsoCokernelOfIsZero_inv_naturality _ _ _ _ (F.mapShortComplex.map ψ)))).w

end CategoryTheory.Functor
