/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Algebras of germs

Composition along a map or germ tending to a filter is a ring or algebra homomorphism on germs.
Germs of algebra-valued functions inherit the pointwise scalar algebra structure.
The projection from functions to germs is an algebra homomorphism. This lets subalgebras
of germs retain the same scalars as their representatives. Along a nontrivial filter the
canonical map into germs is a local homomorphism, constant germs of regular elements remain
regular, and divisibility of constant germs agrees with divisibility in the base semigroup.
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

variable {α R A : Type*} {l : Filter α}
  [CommSemiring R] [Semiring A] [Algebra R A]

/-- The pointwise algebra structure on germs, compatible with their existing scalar action. -/
instance algebra : Algebra R (Germ l A) where
  algebraMap := (coeRingHom l).comp (algebraMap R (α → A))
  commutes' r g := inductionOn g fun f ↦
    (congrArg (fun f : α → A ↦ (f : Germ l A)) (Algebra.commutes r f))
  smul_def' r g := inductionOn g fun f ↦
    (congrArg (fun f : α → A ↦ (f : Germ l A)) (Algebra.smul_def r f))

/-- The scalar map to germs is represented by the pointwise scalar map. -/
theorem algebraMap_eq (r : R) :
    algebraMap R (Germ l A) r = (fun _ : α ↦ algebraMap R A r : Germ l A) := (rfl)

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

/-- The constant germ of `1` equals `1`. -/
@[simp]
theorem const_one {α U : Type*} [One U] {l : Filter α} :
    (const (1 : U) : l.Germ U) = 1 :=
  -- `const` is definitionally the germ of the constant function, and `1` is pointwise.
  Germ.coe_one

/-- The constant germ of a product equals the product of the constant germs. -/
@[simp]
theorem const_mul {α U : Type*} [Mul U] {l : Filter α} (a b : U) :
    (const (a * b) : l.Germ U) = const a * const b :=
  -- `const` is definitionally the germ of the constant function, and `Mul` is pointwise.
  (Germ.coe_mul (fun _ ↦ a) (fun _ ↦ b)).symm

/-- Along a nontrivial filter `l`, divisibility of constant germs agrees with divisibility
in `U`. -/
@[simp]
theorem const_dvd_const_iff {α U : Type*} [Semigroup U] {l : Filter α} [l.NeBot] {a b : U} :
    (const a : l.Germ U) ∣ const b ↔ a ∣ b :=
  ⟨fun ⟨g, hg⟩ ↦ Germ.inductionOn g (fun f hf ↦ by
      -- `const` is definitionally the germ of the constant function.
      have h : ∀ᶠ k in l, b = a * f k := Germ.coe_eq.mp (hf.trans (Germ.coe_mul (fun _ ↦ a) f))
      obtain ⟨k, hk⟩ := h.exists
      exact ⟨f k, hk⟩) hg,
    fun ⟨c, hc⟩ ↦ ⟨const c, by rw [hc, const_mul]⟩⟩

end Filter.Germ

/-- The canonical algebra map `U →+* l.Germ U` is a local homomorphism whenever `l` is
nontrivial. -/
theorem Filter.Germ.isLocalHom_algebraMap {α U : Type*} [CommSemiring U] {l : Filter α}
    [l.NeBot] : IsLocalHom (algebraMap U (l.Germ U)) :=
  ⟨fun z ⟨v, hv⟩ ↦ by
    obtain ⟨w, hw⟩ : ∃ w : α → U, (w : l.Germ U) = v.inv :=
      Filter.Germ.inductionOn v.inv fun w ↦ ⟨w, rfl⟩
    have hv' : (v : l.Germ U) = ((fun _ : α ↦ z) : l.Germ U) := by
      simpa [Filter.Germ.algebraMap_eq] using hv
    have h1 : ∀ᶠ i in l, z * w i = 1 :=
      Filter.Germ.coe_eq.mp ((Filter.Germ.coe_mul (fun _ ↦ z) w).trans <| by
        rw [hw, ← hv', v.val_inv]; exact Filter.Germ.coe_one.symm)
    have h2 : ∀ᶠ i in l, w i * z = 1 :=
      Filter.Germ.coe_eq.mp ((Filter.Germ.coe_mul w (fun _ ↦ z)).trans <| by
        rw [hw, ← hv', v.inv_val]; exact Filter.Germ.coe_one.symm)
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    exact ⟨⟨z, w i, hi1, hi2⟩, rfl⟩⟩

/-- The constant germ of a regular element is regular along any filter. -/
theorem IsRegular.germ_const {α U : Type*} [Mul U] {l : Filter α} {u : U} (hu : IsRegular u) :
    IsRegular (u : l.Germ U) := by
  have hu_eq : (u : l.Germ U) = ((fun _ : α ↦ u) : l.Germ U) := rfl
  refine ⟨fun x y hxy ↦ Filter.Germ.inductionOn₂ x y (fun a b hab ↦ ?_) hxy,
    fun x y hxy ↦ Filter.Germ.inductionOn₂ x y (fun a b hab ↦ ?_) hxy⟩
  · dsimp only at hab
    rw [hu_eq, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul] at hab
    exact Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hab).mono fun _ h ↦ hu.left h)
  · dsimp only at hab
    rw [hu_eq, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul] at hab
    exact Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hab).mono fun _ h ↦ hu.right h)
