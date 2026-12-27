/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Cocycle
public import TauCeti.CategoryTheory.Monoidal.FSymbols.DoubleDual

/-!
# Duality for the F-symbols of a 3-cocycle on a group

Let `G` be a finite group and `ω` a normalized `3`-cocycle on `G` with values in the units of a
commutative semiring `R`, for the trivial action (`TauCeti.GradedObject.TwistingCocycle`, indexed by
`Additive G`). For the F-symbols `F^{ghl}_{ghl} = ω(g, h, l)⁻¹` of the group fusion rules
(`TauCeti.FSymbols.ofTwistingCocycle`), the inverse gives duals of the labels. The zigzag scalars
are `s_g = ω(g⁻¹, g, g⁻¹)⁻¹`, and the only entry of the matrix `Ρ^{ghl}` of the rotation, where
`l = g * h`, is `ω(g, g⁻¹, g) ω(g⁻¹, g, h) ω(g⁻¹, l, l⁻¹)`.

## Main results

* `TauCeti.FSymbols.isDuality_ofTwistingCocycle`: the inverse gives duals.
* `TauCeti.FSymbols.scalar_ofTwistingCocycle`: the zigzag scalars.
* `TauCeti.FSymbols.rotation_ofTwistingCocycle`: the entries of the rotation matrices.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, eq. (186), p. 74, for the scalar `s_a`, and §E.2.3, eq. (197), p. 77, for the
  maps that raise or lower one index of a fusion space, both over `ℂ`.
-/

public section

namespace TauCeti.FSymbols

open GradedObject

universe u v

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {R : Type v} [CommSemiring R]
  (c : TwistingCocycle (Additive G) R)

/-- For the F-symbols of a `3`-cocycle on a group, the inverse gives duals of the labels. -/
theorem isDuality_ofTwistingCocycle : (ofTwistingCocycle c).IsDuality fun g : G ↦ g⁻¹ where
  involutive := inv_inv
  N_bar_self_unit _ := by simp
  isUnit _ _ _ := by
    rw [ofTwistingCocycle_F]
    exact Units.isUnit _

/-- The zigzag scalar of `g` for the F-symbols of a `3`-cocycle `ω` is `ω(g⁻¹, g, g⁻¹)⁻¹`. -/
@[simp]
theorem scalar_ofTwistingCocycle (g : G) :
    (isDuality_ofTwistingCocycle c).scalar g =
      (c.ω (.ofMul g⁻¹) (.ofMul g) (.ofMul g⁻¹))⁻¹ := by
  let h := isDuality_ofTwistingCocycle c
  exact Units.ext <| (h.F_unit_eq_scalar (a' := g⁻¹) rfl ⟨0, h.N_bar_self_unit_pos rfl⟩
    ⟨0, h.N_self_bar_unit_pos rfl⟩).symm.trans (ofTwistingCocycle_F ..)

/-- The entry of the matrix `Ρ^{ghl}` of the rotation for the F-symbols of a `3`-cocycle `ω` is
`ω(g, g⁻¹, g) ω(g⁻¹, g, h) ω(g⁻¹, l, l⁻¹)`. The labels `g'` and `l'` are the inverses of `g` and
`l`; they are variables, so that the lemma also applies to `g⁻¹` and its inverse `g`. -/
@[simp]
theorem rotation_ofTwistingCocycle {g g' l l' : G} (hg : g⁻¹ = g') (hl : l⁻¹ = l') (b : G)
    (i : Fin ((FusionRules.ofMul G).N g b l)) (m : Fin ((FusionRules.ofMul G).N b l' g')) :
    (isDuality_ofTwistingCocycle c).rotation hg hl b i m =
      ↑(c.ω (.ofMul g) (.ofMul g') (.ofMul g) * c.ω (.ofMul g') (.ofMul g) (.ofMul b) *
        c.ω (.ofMul g') (.ofMul l) (.ofMul l')) := by
  let h := isDuality_ofTwistingCocycle c
  subst hg hl
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  -- The fusion space of the sum has rank one.
  have hN : (FusionRules.ofMul G).N g⁻¹ (g * b) b = 1 := by simp
  rw [h.rotation_apply rfl rfl b ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_self_bar_unit_pos rfl⟩]
  simp only [ofTwistingCocycle_Finv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hN,
    one_smul, scalar_ofTwistingCocycle, inv_inv, Units.val_mul, mul_assoc]

end TauCeti.FSymbols
