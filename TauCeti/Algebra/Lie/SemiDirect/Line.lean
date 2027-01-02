/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Hom
public import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# Morphisms between Lie algebras with an adjoined derivation

Let `D` be a derivation of a Lie algebra `K` over a commutative ring `R`. The semidirect sum
`K ⋊⁅D.lineHom⁆ R` adjoins to `K` an element `d = inr 1` with `⁅d, x⁆ = D x`. Let `D'` be a
derivation of `K'`. A Lie algebra morphism `f : K → K'` extends to these semidirect sums as soon as
it intertwines `D` and `D'` up to an inner derivation: if `f (D x) = D' (f x) + ⁅w, f x⁆` for some
`w ∈ K'`, then

`x + t d ↦ f x + t (w + d)`

is a morphism (`LieDerivation.lineMap`). It is an isomorphism if `f` is
(`LieDerivation.lineEquiv`). If a group or a monoid `Γ` acts on `K` by automorphisms `ρ g`, and the
elements `w g` form a cocycle, `w (g h) = w g + ρ g (w h)`, then these extensions are an action of
`Γ` on `K ⋊⁅D.lineHom⁆ R` (`LieDerivation.lineAutHom`).

The morphisms are constructed by the universal property `LieAlgebra.SemiDirectSum.lift` of the
semidirect sum.

The example is the action of a loop group on the affine Lie algebra with the degree derivation
adjoined.
-/

public section

namespace LieDerivation

open LieAlgebra LieAlgebra.SemiDirectSum

-- The ring of scalars is used as a one-dimensional abelian Lie algebra.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R K K' : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [LieRing K'] [LieAlgebra R K']

/-- The morphism `t ↦ t (w + d)` from the one-dimensional Lie algebra `R`. -/
private def lineInr (D' : LieDerivation R K' K') (w : K') : R →ₗ⁅R⁆ (K' ⋊⁅D'.lineHom⁆ R) where
  toLinearMap := LinearMap.toSpanSingleton R _ ⟨w, 1⟩
  map_lie' {s t} := by ext <;> simp [Ring.lie_def, mul_comm, smul_comm s t]

private theorem lineInr_apply (D' : LieDerivation R K' K') (w : K') (t : R) :
    lineInr D' w t = ⟨t • w, t⟩ :=
  (LinearMap.toSpanSingleton_apply R _ _ t).trans <| by ext <;> simp

/-- **Extending a morphism to an adjoined derivation.** If `f (D x) = D' (f x) + ⁅w, f x⁆` for all
`x`, then `x + t d ↦ f x + t (w + d)` is a morphism from `K ⋊⁅D.lineHom⁆ R` to
`K' ⋊⁅D'.lineHom⁆ R`. -/
def lineMap (D : LieDerivation R K K) (D' : LieDerivation R K' K') (f : K →ₗ⁅R⁆ K') (w : K')
    (h : ∀ x, f (D x) = D' (f x) + ⁅w, f x⁆) :
    (K ⋊⁅D.lineHom⁆ R) →ₗ⁅R⁆ (K' ⋊⁅D'.lineHom⁆ R) :=
  lift ((inl _).comp f) (lineInr D' w) fun t x ↦ by
    ext
    · simpa [h, lineInr_apply] using add_comm (t • ⁅w, f x⁆) (t • D' (f x))
    · simp

/-- The extension of `f` is `x + t d ↦ f x + t (w + d)`. -/
@[simp]
theorem lineMap_apply (D : LieDerivation R K K) (D' : LieDerivation R K' K') (f : K →ₗ⁅R⁆ K')
    (w : K') (h : ∀ x, f (D x) = D' (f x) + ⁅w, f x⁆) (z : K ⋊⁅D.lineHom⁆ R) :
    lineMap D D' f w h z = ⟨f z.left + z.right • w, z.right⟩ := by
  simp [lineMap, lineInr_apply]

/-- The extension of the identity by `w = 0` is the identity. -/
@[simp]
theorem lineMap_id (D : LieDerivation R K K) :
    lineMap D D (LieHom.id : K →ₗ⁅R⁆ K) 0 (by simp) = LieHom.id :=
  LieHom.ext fun _ ↦ by ext <;> simp

/-- The composite of the extensions of `f` by `w` and of `f'` by `w'` is the extension of `f' ∘ f`
by `f' w + w'`. -/
theorem lineMap_comp {K'' : Type*} [LieRing K''] [LieAlgebra R K''] {D : LieDerivation R K K}
    {D' : LieDerivation R K' K'} {D'' : LieDerivation R K'' K''} {f : K →ₗ⁅R⁆ K'} {w : K'}
    (h : ∀ x, f (D x) = D' (f x) + ⁅w, f x⁆) {f' : K' →ₗ⁅R⁆ K''} {w' : K''}
    (h' : ∀ x, f' (D' x) = D'' (f' x) + ⁅w', f' x⁆) :
    (lineMap D' D'' f' w' h').comp (lineMap D D' f w h) =
      lineMap D D'' (f'.comp f) (f' w + w') fun x ↦ by
        rw [LieHom.comp_apply, h, map_add, h', LieHom.map_lie, LieHom.comp_apply, add_lie,
          add_assoc, add_comm ⁅w', _⁆] :=
  LieHom.ext fun _ ↦ by ext <;> simp [add_assoc]

/-- **Extending an isomorphism to an adjoined derivation.** If `e (D x) = D' (e x) + ⁅w, e x⁆` for
all `x`, then `x + t d ↦ e x + t (w + d)` is an isomorphism from `K ⋊⁅D.lineHom⁆ R` to
`K' ⋊⁅D'.lineHom⁆ R`. -/
def lineEquiv (D : LieDerivation R K K) (D' : LieDerivation R K' K') (e : K ≃ₗ⁅R⁆ K') (w : K')
    (h : ∀ x, e (D x) = D' (e x) + ⁅w, e x⁆) :
    (K ⋊⁅D.lineHom⁆ R) ≃ₗ⁅R⁆ (K' ⋊⁅D'.lineHom⁆ R) :=
  .ofLieHoms (lineMap D D' e.toLieHom w h)
    (lineMap D' D e.symm.toLieHom (-e.symm w) fun y ↦ e.injective <| by
      simp [h, LieEquiv.map_lie, -lie_skew, ← lie_skew w y])
    (LieHom.ext fun _ ↦ by ext <;> simp) (LieHom.ext fun _ ↦ by ext <;> simp)

/-- The extension of `e` is `x + t d ↦ e x + t (w + d)`. -/
@[simp]
theorem lineEquiv_apply (D : LieDerivation R K K) (D' : LieDerivation R K' K') (e : K ≃ₗ⁅R⁆ K')
    (w : K') (h : ∀ x, e (D x) = D' (e x) + ⁅w, e x⁆) (z : K ⋊⁅D.lineHom⁆ R) :
    lineEquiv D D' e w h z = ⟨e z.left + z.right • w, z.right⟩ := by
  simp [lineEquiv]

/-- The morphism underlying the extension of `e` is the extension of the morphism `e`. -/
theorem lineEquiv_toLieHom (D : LieDerivation R K K) (D' : LieDerivation R K' K') (e : K ≃ₗ⁅R⁆ K')
    (w : K') (h : ∀ x, e (D x) = D' (e x) + ⁅w, e x⁆) :
    (lineEquiv D D' e w h).toLieHom = lineMap D D' e.toLieHom w h :=
  LieHom.ext fun _ ↦ by ext <;> simp

/-- The extension of the identity by `w = 0` is the identity. -/
@[simp]
theorem lineEquiv_refl (D : LieDerivation R K K) :
    lineEquiv D D (LieEquiv.refl : K ≃ₗ⁅R⁆ K) 0 (by simp) = LieEquiv.refl :=
  LieEquiv.ext fun _ ↦ by ext <;> simp

/-- The composite of the extensions of `e` by `w` and of `e'` by `w'` is the extension of `e' ∘ e`
by `e' w + w'`. -/
theorem lineEquiv_trans {K'' : Type*} [LieRing K''] [LieAlgebra R K''] {D : LieDerivation R K K}
    {D' : LieDerivation R K' K'} {D'' : LieDerivation R K'' K''} {e : K ≃ₗ⁅R⁆ K'} {w : K'}
    (h : ∀ x, e (D x) = D' (e x) + ⁅w, e x⁆) {e' : K' ≃ₗ⁅R⁆ K''} {w' : K''}
    (h' : ∀ x, e' (D' x) = D'' (e' x) + ⁅w', e' x⁆) :
    (lineEquiv D D' e w h).trans (lineEquiv D' D'' e' w' h') =
      lineEquiv D D'' (e.trans e') (e' w + w') fun x ↦ by
        simp only [LieEquiv.trans_apply, h, h', map_add, LieEquiv.map_lie, add_lie, add_assoc,
          add_comm ⁅w', _⁆] :=
  LieEquiv.ext fun _ ↦ by ext <;> simp [add_assoc]

/-- The inverse of the extension of `e` is `y + t d ↦ e⁻¹ (y - t w) + t d`. -/
@[simp]
theorem lineEquiv_symm_apply (D : LieDerivation R K K) (D' : LieDerivation R K' K')
    (e : K ≃ₗ⁅R⁆ K') (w : K') (h : ∀ x, e (D x) = D' (e x) + ⁅w, e x⁆)
    (z : K' ⋊⁅D'.lineHom⁆ R) :
    (lineEquiv D D' e w h).symm z = ⟨e.symm (z.left - z.right • w), z.right⟩ := by
  refine (lineEquiv D D' e w h).injective ?_
  ext <;> simp

/-- **Extending an action to an adjoined derivation.** Let a group or a monoid act on `K` by
automorphisms `ρ g` with `ρ g (D x) = D (ρ g x) + ⁅w g, ρ g x⁆`, for elements with
`w (g h) = w g + ρ g (w h)`. Then `g · (x + t d) = ρ g x + t (w g + d)` is an action on
`K ⋊⁅D.lineHom⁆ R`. -/
def lineAutHom {Γ : Type*} [MulOneClass Γ] (D : LieDerivation R K K) (ρ : Γ →* (K ≃ₗ⁅R⁆ K))
    (w : Γ → K) (hw : ∀ g h, w (g * h) = w g + ρ g (w h))
    (h : ∀ g x, ρ g (D x) = D (ρ g x) + ⁅w g, ρ g x⁆) :
    Γ →* ((K ⋊⁅D.lineHom⁆ R) ≃ₗ⁅R⁆ (K ⋊⁅D.lineHom⁆ R)) where
  toFun g := lineEquiv D D (ρ g) (w g) (h g)
  map_one' := LieEquiv.ext fun z ↦ by
    have hw₁ : w 1 = 0 := by simpa using hw 1 1
    ext <;> simp [hw₁]
  map_mul' g g' := LieEquiv.ext fun z ↦ by
    ext <;> simp [hw, mul_apply_eq_comp, add_assoc, add_comm (z.right • w g)]

/-- An element `g` acts by the extension of `ρ g` by `w g`. -/
theorem lineAutHom_eq_lineEquiv {Γ : Type*} [MulOneClass Γ] (D : LieDerivation R K K)
    (ρ : Γ →* (K ≃ₗ⁅R⁆ K)) (w : Γ → K) (hw : ∀ g h, w (g * h) = w g + ρ g (w h))
    (h : ∀ g x, ρ g (D x) = D (ρ g x) + ⁅w g, ρ g x⁆) (g : Γ) :
    lineAutHom D ρ w hw h g = lineEquiv D D (ρ g) (w g) (h g) :=
  (rfl)

/-- The extended action is `g · (x + t d) = ρ g x + t (w g + d)`. -/
@[simp]
theorem lineAutHom_apply {Γ : Type*} [MulOneClass Γ] (D : LieDerivation R K K)
    (ρ : Γ →* (K ≃ₗ⁅R⁆ K)) (w : Γ → K) (hw : ∀ g h, w (g * h) = w g + ρ g (w h))
    (h : ∀ g x, ρ g (D x) = D (ρ g x) + ⁅w g, ρ g x⁆) (g : Γ) (z : K ⋊⁅D.lineHom⁆ R) :
    lineAutHom D ρ w hw h g z = ⟨ρ g z.left + z.right • w g, z.right⟩ := by
  rw [lineAutHom_eq_lineEquiv, lineEquiv_apply]

end LieDerivation
