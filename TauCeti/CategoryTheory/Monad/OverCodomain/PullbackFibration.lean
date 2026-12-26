/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import TauCeti.CategoryTheory.FiberedCategory.DiscretePullbackFibration
public import TauCeti.CategoryTheory.Monad.OverCodomain.Basic

/-!
# Pulling back algebras of a monad over the codomain

Let `R` be a monad on the arrow category of `C`. If `R` is isomorphic to a monad over the codomain,
then an algebra structure on `g` can be pulled back, in a unique way, to every base change of `g`:
the forgetful functor from algebras is a discrete pullback-fibration. If `C` has pullbacks, the
converse holds. So, when `C` has pullbacks, the monads isomorphic to a monad over the codomain are
recognized by the behaviour of their algebras under base change. This is a necessary condition for a
monad to be the right half of an algebraic weak factorization system, which also requires a
composition of algebras.

## References

* J. Bourke and R. Garner, *Algebraic weak factorisation systems I: accessible AWFS*,
  J. Pure Appl. Algebra 220 (2016), Proposition 8.
-/

public section

universe v u

namespace CategoryTheory.Monad

open Limits

variable {C : Type u} [Category.{v} C] {R : Monad (Arrow C)}

section Pullback

variable {f : Arrow C} {X Y Z : R.Algebra}

/-- If the unit of `R` at `e` is epi on codomains, a map of arrows from `R e` into the left side of
a pullback square is determined by its composites with the unit and with the square. -/
private lemma hom_ext_of_isPullback {e g : Arrow C} [Epi (R.η.app e).right] {φ : f ⟶ g}
    (hφ : IsPullback φ.left f.hom g.hom φ.right) {α β : R.obj e ⟶ f}
    (h : α ≫ φ = β ≫ φ) (hη : R.η.app e ≫ α = R.η.app e ≫ β) : α = β :=
  Arrow.hom_ext_of_isPullback hφ h ((cancel_epi (R.η.app e).right).1 congr(($hη).right))

/-- Let `ψ : Y ⟶ X` be a map of algebras over a pullback square, and `Z` an algebra at which the
unit of `R` is epi on codomains. A map of arrows from `Z` to `Y` is a map of algebras as soon as its
composite with `ψ` is one. -/
lemma map_comp_a_eq_of_isPullback [Epi (R.η.app Z.A).right] (ψ : Y ⟶ X)
    (hψ : IsPullback ψ.f.left Y.A.hom X.A.hom ψ.f.right) (χ : Z.A ⟶ Y.A) (θ : Z ⟶ X)
    (hθ : χ ≫ ψ.f = θ.f) : R.map χ ≫ Y.a = Z.a ≫ χ := by
  refine hom_ext_of_isPullback hψ ?_ ?_
  · rw [Category.assoc, Category.assoc, ← ψ.h, ← R.map_comp_assoc, hθ, θ.h]
  · dsimp only [Functor.id_obj]
    rw [Y.η_app_comp_map_comp_a, Z.unit_assoc]

/-- Two algebra structures on the same arrow for which the same pullback square is a map of algebras
into `X` agree, if the unit of `R` at this arrow is epi on codomains. -/
private lemma over_mk_eq_over_mk [Epi (R.η.app Y.A).right] {ψ : Y ⟶ X} {ψ' : Z ⟶ X}
    (hψ : IsPullback ψ.f.left Y.A.hom X.A.hom ψ.f.right) (hA : Z.A = Y.A)
    (h : ψ'.f = eqToHom hA ≫ ψ.f) : Over.mk ψ' = Over.mk ψ := by
  obtain ⟨A, a, hu, ha⟩ := Y
  obtain ⟨A', a', hu', ha'⟩ := Z
  obtain ⟨φ, hφ⟩ := ψ
  obtain ⟨φ', hφ'⟩ := ψ'
  dsimp only at hA h hψ
  subst hA
  obtain rfl : φ' = φ := by simpa using h
  obtain rfl : a' = a :=
    hom_ext_of_isPullback hψ (hφ'.symm.trans hφ) (hu'.trans hu.symm)
  rfl

variable [∀ f, IsIso (R.η.app f).right]

/-- The structure map of the pullback of an algebra along a pullback square. -/
private lemma exists_comp_eq_map_comp_a (φ : f ⟶ X.A)
    (hφ : IsPullback φ.left f.hom X.A.hom φ.right) :
    ∃ a : R.obj f ⟶ f, R.η.app f ≫ a = 𝟙 f ∧ a ≫ φ = R.map φ ≫ X.a := by
  have hr : (R.η.app f).right ≫ (R.map φ ≫ X.a).right = φ.right :=
    congr(($(X.η_app_comp_map_comp_a φ)).right)
  let a : R.obj f ⟶ f :=
    Arrow.homMk (hφ.lift (R.map φ ≫ X.a).left ((R.obj f).hom ≫ inv (R.η.app f).right)
      (by rw [Arrow.w, ← hr]; simp)) (inv (R.η.app f).right) (by simp)
  have ha : a ≫ φ = R.map φ ≫ X.a :=
    Arrow.hom_ext _ _ (by simp [a]) (by rw [Arrow.comp_right, ← hr]; simp [a])
  refine ⟨a, Arrow.hom_ext_of_isPullback hφ ?_ (by simp [a]), ha⟩
  dsimp only [Functor.id_obj]
  rw [Category.assoc, ha, X.η_app_comp_map_comp_a, Category.id_comp]

/-- If the unit of `R` is invertible on codomains, a pullback square into the underlying arrow of an
algebra `X` lifts to a map of algebras into `X`. -/
private lemma exists_isHomLift_of_isPullback (φ : f ⟶ X.A)
    (hφ : IsPullback φ.left f.hom X.A.hom φ.right) :
    ∃ (Y : R.Algebra) (ψ : Y ⟶ X), R.forget.IsHomLift φ ψ := by
  obtain ⟨a, hu, ha⟩ := exists_comp_eq_map_comp_a φ hφ
  have assoc : R.μ.app f ≫ a = R.map a ≫ a := by
    refine hom_ext_of_isPullback hφ ?_ ?_
    · rw [Category.assoc, Category.assoc, ha, ← R.map_comp_assoc, ha, R.map_comp_assoc, ← X.assoc,
        R.mu_naturality_assoc]
    · dsimp only [Functor.id_obj]
      rw [← R.unit_naturality_assoc, hu, R.left_unit_assoc, Category.comp_id]
  let Y : R.Algebra := { A := f, a := a, unit := hu, assoc := assoc }
  let ψ : Y ⟶ X := { f := φ, h := ha.symm }
  exact ⟨Y, ψ, IsHomLift.of_fac' R.forget φ ψ rfl rfl (by simp [ψ])⟩

variable (R) in
/-- If the unit of `R` is invertible on codomains, the forgetful functor from `R`-algebras to the
arrow category is a discrete pullback-fibration. -/
lemma isDiscretePullbackFibration_forget : R.forget.IsDiscretePullbackFibration where
  existsUnique_isHomLift {f X} φ hφ := by
    obtain ⟨Y, ψ, hψ⟩ := exists_isHomLift_of_isPullback φ hφ
    refine ⟨Over.mk ψ, hψ, fun ψ' hψ' => ?_⟩
    obtain rfl : Y.A = f := IsHomLift.domain_eq R.forget φ ψ
    obtain rfl : φ = ψ.f := IsHomLift.eq_of_isHomLift R.forget φ ψ
    exact over_mk_eq_over_mk hφ (IsHomLift.domain_eq R.forget ψ.f ψ'.hom)
      (by simpa using IsHomLift.fac' R.forget ψ.f ψ'.hom)
  isStronglyCartesian {f X Y} φ hφ ψ _ := by
    obtain rfl : Y.A = f := IsHomLift.domain_eq R.forget φ ψ
    obtain rfl : φ = ψ.f := IsHomLift.eq_of_isHomLift R.forget φ ψ
    refine { universal_property' := fun {Z} χ θ _ => ?_ }
    have hθ : χ ≫ ψ.f = θ.f := IsHomLift.eq_of_isHomLift R.forget (χ ≫ ψ.f) θ
    let χ₀ : Z ⟶ Y := { f := χ, h := map_comp_a_eq_of_isPullback ψ hφ χ θ hθ }
    refine ⟨χ₀, ⟨IsHomLift.of_fac' R.forget χ χ₀ rfl rfl (by simp [χ₀]), Algebra.Hom.ext hθ⟩,
      fun χ' ⟨_, _⟩ => ?_⟩
    exact Algebra.Hom.ext (IsHomLift.eq_of_isHomLift R.forget χ χ').symm

end Pullback

/-- If the forgetful functor from `R`-algebras is a discrete pullback-fibration, the unit of `R` is
invertible on codomains. -/
lemma isIso_η_app_right_of_isDiscretePullbackFibration_forget [HasPullbacks C]
    (h : R.forget.IsDiscretePullbackFibration) (f : Arrow C) : IsIso (R.η.app f).right := by
  -- Pull back the free algebra `R f` along the codomain component of the unit at `f`.
  let sq : Arrow.mk (pullback.snd (R.obj f).hom (R.η.app f).right) ⟶ (R.free.obj f).A :=
    Arrow.homMk (pullback.fst _ _) (R.η.app f).right pullback.condition
  obtain ⟨Y, ψ, hY, hψ⟩ := h.exists_map_eq (a := R.free.obj f) sq (IsPullback.of_hasPullback _ _)
  let t : f ⟶ Arrow.mk (pullback.snd (R.obj f).hom (R.η.app f).right) :=
    Arrow.homMk (pullback.lift (R.η.app f).left f.hom (Arrow.w _)) (𝟙 _) (by simp)
  have ht : t ≫ sq = R.η.app f :=
    Arrow.hom_ext _ _ (pullback.lift_fst _ _ _) (Category.id_comp _)
  rw [forget_map] at hψ
  -- The factorization `t` of the unit extends to a map `R f ⟶ Y` of algebras, which is a section
  -- of `ψ`. Its codomain component inverts that of the unit.
  let T : R.obj f ⟶ Y.A := R.map (t ≫ eqToHom hY.symm) ≫ Y.a
  have hT : R.η.app f ≫ T ≫ eqToHom hY = t := by
    simp [T, -Functor.map_comp]
  have hTψ : (T ≫ eqToHom hY) ≫ sq = 𝟙 (R.obj f) := by
    have hu : (t ≫ eqToHom hY.symm) ≫ ψ.f = R.η.app f := by simp [hψ, ht]
    rw [Category.assoc, ← hψ, Category.assoc, ← ψ.h, ← R.map_comp_assoc, hu]
    exact R.right_unit f
  exact ⟨(T ≫ eqToHom hY).right, congr(($hT).right), congr(($hTψ).right)⟩

variable (R) in
/-- If `C` has pullbacks, a monad on the arrow category is isomorphic to a monad over the codomain
exactly when the forgetful functor from its algebras is a discrete pullback-fibration.
(Bourke–Garner, Proposition 8.) -/
theorem exists_iso_isOverCodomain_iff_isDiscretePullbackFibration_forget [HasPullbacks C] :
    (∃ S : Monad (Arrow C), S.IsOverCodomain ∧ Nonempty (R ≅ S)) ↔
      R.forget.IsDiscretePullbackFibration := by
  rw [exists_iso_isOverCodomain_iff_forall_isIso]
  exact ⟨fun _ => R.isDiscretePullbackFibration_forget,
    isIso_η_app_right_of_isDiscretePullbackFibration_forget⟩

end CategoryTheory.Monad
