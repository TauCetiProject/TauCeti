/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.Algebra.Category.ModuleCat.End
public import TauCeti.Algebra.Homology.Ext.Presentation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Dual.Opposite.Injective

/-!
# The regular dual of Ext over the opposite ring

For a right module `M` over a ring `A`, the group `Extⁿ(M, A)`, taken in right modules, is a
left `A`-module by postcomposition with left multiplication on the regular bimodule. As elsewhere in
Tau Ceti, the right regular module is lifted to the module universe as `ULift A`, and the action is
`TauCeti.Abelian.ExtWithAction` for `TauCeti.rightRegularEndRingEquiv`. Use
`open scoped ModuleCat.RightRegularExt` to enable this action. Yoneda precomposition
(`CategoryTheory.Abelian.Ext.rightRegularPrecomp`), the connecting map of a short exact sequence
(`CategoryTheory.ShortComplex.ShortExact.rightRegularExtBoundary`) and dimension shifting along
a projective presentation
(`CategoryTheory.ShortComplex.ShortExact.rightRegularExtSuccEquiv`) are left-linear. If `M` is
finitely generated and `A` is Noetherian on both sides, this Ext module is finitely generated
on the left in every degree (`ModuleCat.finite_rightRegularExt`).

Over a right Noetherian ring, if the left regular module embeds in a projective-injective left
module, the left regular dual of this Ext module vanishes for every finitely generated right
module in every positive degree (`ModuleCat.subsingleton_dual_rightRegularExt_succ`). In degree
one this follows by dualizing a projective presentation. Higher degrees follow by dimension
shifting. The vanishing supplies the grade-zero step in the left-right symmetry of dominant
dimension.

## References

* M. Hoshino, *On dominant dimension of Noetherian rings*, Osaka J. Math. 26 (1989), 275–280,
  Lemma 1.1 and the proof of the main theorem in Section 2, p. 277.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian TauCeti

universe u

namespace ModuleCat

variable {A : Type u} [Ring A]

namespace RightRegularExt

/-- The left action on Ext into the right regular module is the action
`TauCeti.Abelian.ExtWithAction` pulled back along left multiplication
`TauCeti.rightRegularEndRingEquiv`. -/
scoped instance rightRegularExtModule (M : ModuleCat.{u} Aᵐᵒᵖ) (n : ℕ) :
    Module A (Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n) :=
  inferInstanceAs (Module A
    (TauCeti.Abelian.ExtWithAction TauCeti.rightRegularEndRingEquiv.{u, u}.toRingHom M n))

end RightRegularExt

/-- A right-linear functional, as a morphism into the lifted right regular module. -/
private abbrev uliftHom {M : ModuleCat.{u} Aᵐᵒᵖ} (f : M →ₗ[Aᵐᵒᵖ] A) :
    M ⟶ ModuleCat.of Aᵐᵒᵖ (ULift.{u} A) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ f)

private theorem uliftHom_add {M : ModuleCat.{u} Aᵐᵒᵖ} (f g : M →ₗ[Aᵐᵒᵖ] A) :
    uliftHom (f + g) = uliftHom f + uliftHom g := by
  rw [uliftHom, LinearMap.comp_add, ModuleCat.ofHom_add]

/-- Left multiplication on the values of a functional is the action of
`rightRegularEndRingEquiv`. -/
private theorem uliftHom_smul {M : ModuleCat.{u} Aᵐᵒᵖ} (a : A) (f : M →ₗ[Aᵐᵒᵖ] A) :
    uliftHom (a • f) = TauCeti.rightRegularEndRingEquiv.{u, u} a • uliftHom f := by
  rw [End.smul_right, TauCeti.rightRegularEndRingEquiv_apply_asHom, uliftHom, uliftHom,
    ← ModuleCat.ofHom_comp]
  exact congrArg ModuleCat.ofHom (LinearMap.ext fun x ↦ rfl)

private theorem uliftHom_down {M : ModuleCat.{u} Aᵐᵒᵖ}
    (f : M ⟶ ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) :
    uliftHom (ULift.moduleEquiv.toLinearMap ∘ₗ f.hom) = f :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

end ModuleCat

open scoped ModuleCat.RightRegularExt

namespace CategoryTheory.Abelian.Ext

variable {A : Type u} [Ring A] {M N : ModuleCat.{u} Aᵐᵒᵖ} {n : ℕ}

/-- The left action on Ext is the action of the left multiplication endomorphisms. -/
private theorem rightRegular_smul_eq_end_smul
    (x : Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n) (a : A) :
    a • x = TauCeti.rightRegularEndRingEquiv.{u, u} a • x :=
  rfl

/-- Left multiplication on the right regular module induces the left action on Ext. -/
theorem rightRegular_smul_eq_comp_mk₀ (x : Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n) (a : A) :
    a • x = x.comp (mk₀ (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
      LinearMap.mulLeft Aᵐᵒᵖ a ∘ₗ ULift.moduleEquiv.toLinearMap))) (add_zero n) := by
  rw [rightRegular_smul_eq_end_smul, smul_end_def, TauCeti.rightRegularEndRingEquiv_apply_asHom]

/-- Yoneda composition commutes with the left action on the regular-coefficient factor. -/
@[simp]
theorem comp_rightRegular_smul {p q : ℕ} (α : Ext M N p)
    (x : Ext N (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n) (h : p + n = q) (a : A) :
    α.comp (a • x) h = a • α.comp x h :=
  α.comp_end_smul x h (TauCeti.rightRegularEndRingEquiv.{u, u} a)

/-- Yoneda precomposition with a fixed class, as a left-linear map between Ext groups with
regular coefficients. -/
def rightRegularPrecomp {p : ℕ} (α : Ext M N p) {q : ℕ} (h : p + n = q) :
    Ext N (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n →ₗ[A] Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) q :=
  TauCeti.Abelian.ExtWithAction.precompLinearMap
    TauCeti.rightRegularEndRingEquiv.{u, u}.toRingHom α h

/-- Left-linear precomposition is Yoneda composition. -/
@[simp]
theorem rightRegularPrecomp_apply {p : ℕ} (α : Ext M N p) {q : ℕ} (h : p + n = q)
    (x : Ext N (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n) : α.rightRegularPrecomp h x = α.comp x h := by
  have e := TauCeti.Abelian.ExtWithAction.toExt_precompLinearMap
    TauCeti.rightRegularEndRingEquiv.{u, u}.toRingHom α h x
  rw [TauCeti.Abelian.ExtWithAction.toExt_apply] at e
  exact e.trans (congrArg (α.comp · h) (TauCeti.Abelian.ExtWithAction.toExt_apply _ x))

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.ShortComplex.ShortExact

variable {A : Type u} [Ring A] {S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ)} (hS : S.ShortExact)

/-- Pushing out a short exact sequence by maps from its kernel to the right regular module is
linear for the left actions. -/
def rightRegularExtBoundary :
    (S.X₁ →ₗ[Aᵐᵒᵖ] A) →ₗ[A] Ext S.X₃ (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) 1 where
  toFun f := homBoundaryEnd hS _ (ModuleCat.uliftHom f)
  map_add' f g := by rw [ModuleCat.uliftHom_add, map_add]
  map_smul' a f := by
    rw [ModuleCat.uliftHom_smul, map_smul, RingHom.id_apply, Ext.rightRegular_smul_eq_end_smul]

/-- The regular-module boundary is the connecting map applied to the bundled morphism. -/
theorem rightRegularExtBoundary_eq_homBoundaryEnd (f : S.X₁ →ₗ[Aᵐᵒᵖ] A) :
    rightRegularExtBoundary hS f =
      homBoundaryEnd hS _ (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ f)) :=
  (rfl)

/-- The regular-module boundary pushes out along the given right-linear map. -/
@[simp]
theorem rightRegularExtBoundary_apply (f : S.X₁ →ₗ[Aᵐᵒᵖ] A) :
    rightRegularExtBoundary hS f = hS.extClass.comp
      (Ext.mk₀ (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ f))) (add_zero 1) :=
  homBoundaryEnd_apply hS _ _

/-- The kernel of the regular-module boundary consists of the functional restrictions from the
middle term. -/
theorem exact_lcomp_rightRegularExtBoundary :
    Function.Exact (S.f.hom.lcomp A A) hS.rightRegularExtBoundary := by
  intro f
  rw [rightRegularExtBoundary_eq_homBoundaryEnd, exact_comp_homBoundaryEnd hS _ _]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨ULift.moduleEquiv.toLinearMap ∘ₗ g.hom, LinearMap.ext fun x ↦ ?_⟩
    -- Read `hg` on `x` and take the lowered value.
    exact congrArg ULift.down (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) x)
  · rintro ⟨g, rfl⟩
    exact ⟨ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ g),
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)⟩

/-- Every degree-one class is represented by a map from the kernel of a projective presentation. -/
theorem rightRegularExtBoundary_surjective [Projective S.X₂] :
    Function.Surjective (rightRegularExtBoundary hS) := by
  intro x
  obtain ⟨f, hf⟩ := homBoundaryEnd_surjective hS _ x
  refine ⟨ULift.moduleEquiv.toLinearMap ∘ₗ f.hom, ?_⟩
  rw [rightRegularExtBoundary_eq_homBoundaryEnd, ← hf]
  exact congrArg (homBoundaryEnd hS _) (ModuleCat.uliftHom_down f)

/-- For a projective presentation, the boundary identifies the quotient of the maps from the
kernel to the right regular module by the restrictions from the middle term with `Ext¹`. -/
def quotRangeEquivRightRegularExt [Projective S.X₂] :
    ((S.X₁ →ₗ[Aᵐᵒᵖ] A) ⧸ (S.f.hom.lcomp A A).range) ≃ₗ[A]
      Ext S.X₃ (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) 1 :=
  (Submodule.quotEquivOfEq _ _
    (LinearMap.exact_iff.mp hS.exact_lcomp_rightRegularExtBoundary).symm).trans
    (hS.rightRegularExtBoundary.quotKerEquivOfSurjective hS.rightRegularExtBoundary_surjective)

/-- The comparison sends the class of a map to its boundary. -/
@[simp]
theorem quotRangeEquivRightRegularExt_mk [Projective S.X₂] (f : S.X₁ →ₗ[Aᵐᵒᵖ] A) :
    hS.quotRangeEquivRightRegularExt (Submodule.Quotient.mk f) =
      hS.rightRegularExtBoundary f :=
  (rfl)

/-- Dimension shifting with regular coefficients respects the left action on Ext. -/
def rightRegularExtSuccEquiv [Projective S.X₂] (n : ℕ) :
    Ext S.X₁ (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) (n + 1) ≃ₗ[A]
      Ext S.X₃ (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) (n + 2) :=
  LinearEquiv.ofBijective (hS.extClass.rightRegularPrecomp (show 1 + (n + 1) = n + 2 by lia)) <| by
    convert precomp_extClass_bijective hS (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n using 1
    exact funext (Ext.rightRegularPrecomp_apply hS.extClass _)

/-- The dimension shift is Yoneda composition with the presentation's extension class. -/
@[simp]
theorem rightRegularExtSuccEquiv_apply [Projective S.X₂] (n : ℕ)
    (x : Ext S.X₁ (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) (n + 1)) :
    rightRegularExtSuccEquiv hS n x = hS.extClass.comp x (by lia) :=
  Ext.rightRegularPrecomp_apply hS.extClass _ x

end CategoryTheory.ShortComplex.ShortExact

namespace ModuleCat

variable {A : Type u} [Ring A]

/-- Bundling a right-linear map into the right regular module as a degree-zero class is linear
for the left actions. -/
private def rightRegularExtMk₀ (M : ModuleCat.{u} Aᵐᵒᵖ) :
    (M →ₗ[Aᵐᵒᵖ] A) →ₗ[A] Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) 0 where
  toFun f := Ext.mk₀ (uliftHom f)
  map_add' f g := by rw [uliftHom_add, Ext.mk₀_add]
  map_smul' a f := by
    rw [uliftHom_smul, Ext.mk₀_end_smul, RingHom.id_apply, Ext.rightRegular_smul_eq_end_smul]

/-- Ext groups of a finitely generated right module into the regular bimodule are finitely
generated left modules over a two-sided Noetherian ring. -/
theorem finite_rightRegularExt [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    (M : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ M] (n : ℕ) :
    Module.Finite A (Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) n) := by
  induction n generalizing M with
  | zero =>
    refine Module.Finite.of_surjective (rightRegularExtMk₀ M) fun x ↦ ?_
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A))).2 x
    exact ⟨ULift.moduleEquiv.toLinearMap ∘ₗ f.hom, congrArg Ext.mk₀ (uliftHom_down f)⟩
  | succ n ih =>
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ M
    let hS := q.shortExact_shortComplexKer hq
    cases n with
    | zero =>
      exact Module.Finite.of_surjective hS.rightRegularExtBoundary
        hS.rightRegularExtBoundary_surjective
    | succ n =>
      have := ih (ModuleCat.of Aᵐᵒᵖ q.ker)
      exact Module.Finite.equiv (hS.rightRegularExtSuccEquiv n)

section Vanishing

variable {I : Type u} [AddCommGroup I] [Module A I] [Module.Projective A I] [Module.Injective A I]

/-- Let `S` be a short exact sequence of right modules with finitely generated kernel term and
projective middle term. Every left-linear map from `Ext¹(S.X₃, A)` to a projective-injective left
module vanishes on the image of the boundary. -/
private theorem comp_rightRegularExtBoundary_eq_zero
    {S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ)} (hS : S.ShortExact)
    [Module.Finite Aᵐᵒᵖ S.X₁] [Module.Projective Aᵐᵒᵖ S.X₂]
    (g : Ext S.X₃ (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) 1 →ₗ[A] I) :
    g ∘ₗ hS.rightRegularExtBoundary = 0 := by
  have := hS.mono_f
  refine unopDual_hom_eq_zero_of_comp_lcomp_eq_zero
    ((ModuleCat.mono_iff_injective S.f).mp inferInstance) _ (LinearMap.ext fun a ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    hS.exact_lcomp_rightRegularExtBoundary.apply_apply_eq_zero, map_zero, LinearMap.zero_apply]

private theorem subsingleton_hom_rightRegularExtOne [IsNoetherianRing Aᵐᵒᵖ]
    (M : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ M] :
    Subsingleton (Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) 1 →ₗ[A] I) := by
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ M
  let hS := q.shortExact_shortComplexKer hq
  apply subsingleton_of_forall_eq 0
  intro g
  exact (LinearMap.cancel_right hS.rightRegularExtBoundary_surjective).mp
    ((comp_rightRegularExtBoundary_eq_zero hS g).trans
      (LinearMap.zero_comp hS.rightRegularExtBoundary).symm)

/-- Over a right Noetherian ring, positive Ext from a finitely generated right module into the
right regular module has no nonzero left-linear maps to a projective-injective left module. -/
theorem subsingleton_hom_rightRegularExt_succ [IsNoetherianRing Aᵐᵒᵖ]
    (M : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ M] (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) (n + 1) →ₗ[A] I) := by
  induction n generalizing M with
  | zero => exact subsingleton_hom_rightRegularExtOne M
  | succ n ih =>
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ M
    have := ih (ModuleCat.of Aᵐᵒᵖ q.ker)
    let e := (q.shortExact_shortComplexKer hq).rightRegularExtSuccEquiv n
    exact (e.surjective.injective_linearMapComp_right (g := e.toLinearMap)).subsingleton

/-- Over a right Noetherian ring, if the left regular module embeds in a projective-injective
left module, the left regular dual of every positive regular Ext group of a finitely generated
right module vanishes. -/
theorem subsingleton_dual_rightRegularExt_succ [IsNoetherianRing Aᵐᵒᵖ]
    (M : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ M] (n : ℕ)
    (i : A →ₗ[A] I) (hi : Function.Injective i) :
    Subsingleton (Module.Dual A (Ext M (ModuleCat.of Aᵐᵒᵖ (ULift.{u} A)) (n + 1))) := by
  have := subsingleton_hom_rightRegularExt_succ (I := I) M n
  exact hi.injective_linearMapComp_left.subsingleton

end Vanishing

end ModuleCat
