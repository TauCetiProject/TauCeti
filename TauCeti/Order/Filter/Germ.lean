/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Algebras of germs

Composition along a map or germ tending to a filter is a ring or algebra homomorphism on germs.
Germs of algebra-valued functions inherit the pointwise scalar algebra structure.
The projection from functions to germs is an algebra homomorphism. This lets subalgebras
of germs retain the same scalars as their representatives.
-/

public section

namespace Filter.Germ

/-- Composition of germs along a map tending to the target filter, as a ring homomorphism. -/
def compTendstoRingHom {α β R : Type*} [Semiring R] {l : Filter α} {l' : Filter β}
    (f : α → β) (hf : Tendsto f l l') : Germ l' R →+* Germ l R where
  toFun s := s.compTendsto f hf
  map_one' := const_compTendsto (1 : R) hf
  map_mul' s t := by
    -- On representatives, composition preserves pointwise multiplication by definition.
    exact inductionOn₂ s t fun _ _ ↦ rfl
  map_zero' := const_compTendsto (0 : R) hf
  map_add' s t := by
    -- On representatives, composition preserves pointwise addition by definition.
    exact inductionOn₂ s t fun _ _ ↦ rfl

/-- The ring homomorphism on germs acts by composition. -/
@[simp]
theorem compTendstoRingHom_apply {α β R : Type*} [Semiring R]
    {l : Filter α} {l' : Filter β} (f : α → β) (hf : Tendsto f l l') (s : Germ l' R) :
    compTendstoRingHom (R := R) f hf s = s.compTendsto f hf := (rfl)

/-- Congruence of germ composition along equal germs tending to the target filter. -/
theorem compTendsto'_congr {α β γ : Type*} {l : Filter α} {l' : Filter β}
    (s : Germ l' γ) {g₁ g₂ : Germ l β} (hg : g₁ = g₂) (hg₁ : g₁.Tendsto l')
    (hg₂ : g₂.Tendsto l') :
    s.compTendsto' g₁ hg₁ = s.compTendsto' g₂ hg₂ := by
  subst hg; rfl

variable {α R A : Type*} {l : Filter α}
  [CommSemiring R] [Semiring A] [Algebra R A]

/-- The pointwise algebra structure on germs, compatible with their existing scalar action. -/
instance algebra : Algebra R (Germ l A) where
  algebraMap := (coeRingHom l).comp (algebraMap R (α → A))
  commutes' r g := inductionOn g fun f ↦
    (congrArg (fun f : α → A ↦ (f : Germ l A)) (Algebra.commutes r f))
  smul_def' r g := inductionOn g fun f ↦
    (congrArg (fun f : α → A ↦ (f : Germ l A)) (Algebra.smul_def r f))

/-- A constant germ is the germ of the corresponding constant function. -/
theorem const_eq_coe {α β : Type*} {l : Filter α} (b : β) :
    (b : Germ l β) = (fun _ : α ↦ b : Germ l β) := (rfl)

/-- The scalar map to germs is represented by the pointwise scalar map. -/
theorem algebraMap_eq (r : R) :
    algebraMap R (Germ l A) r = (fun _ : α ↦ algebraMap R A r : Germ l A) := (rfl)

/-- For a commutative semiring `R`, the scalar map into `Germ l R` sends `r` to the constant germ
`(r : Germ l R)`. -/
@[simp]
theorem algebraMap_self_eq (r : R) :
    algebraMap R (Germ l R) r = (r : Germ l R) :=
  (algebraMap_eq r).trans <|
    (congrArg (fun f : α → R ↦ (f : Germ l R))
      (funext fun _ ↦ Algebra.algebraMap_self_apply r)).trans
      (const_eq_coe r).symm

/-- Projection of algebra-valued functions to their germs. -/
def coeAlgHom (l : Filter α) : (α → A) →ₐ[R] Germ l A where
  __ := coeRingHom l
  commutes' _ := rfl

@[simp]
theorem coeAlgHom_apply (f : α → A) : coeAlgHom (R := R) l f = (f : Germ l A) := (rfl)

/-- Composition of algebra-valued germs along a germ tending to the target filter, as an algebra
homomorphism. -/
def compTendsto'AlgHom {β : Type*} {l' : Filter β} (g : Germ l β) (hg : g.Tendsto l') :
    Germ l' A →ₐ[R] Germ l A where
  toFun f := f.compTendsto' g hg
  map_one' := const_compTendsto' (1 : A) hg
  map_mul' f₁ f₂ := by
    revert hg
    exact inductionOn₂ f₁ f₂ fun _ _ ↦ inductionOn g fun _ _ ↦ rfl
  map_zero' := const_compTendsto' (0 : A) hg
  map_add' f₁ f₂ := by
    revert hg
    exact inductionOn₂ f₁ f₂ fun _ _ ↦ inductionOn g fun _ _ ↦ rfl
  commutes' r := const_compTendsto' (algebraMap R A r) hg

/-- The algebra homomorphism on germs acts by germ composition. -/
@[simp]
theorem compTendsto'AlgHom_apply {β : Type*} {l' : Filter β} (g : Germ l β)
    (hg : g.Tendsto l') (f : Germ l' A) :
    compTendsto'AlgHom (R := R) g hg f = f.compTendsto' g hg := (rfl)

end Filter.Germ
