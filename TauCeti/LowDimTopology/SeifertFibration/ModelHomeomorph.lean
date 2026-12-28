/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic

/-!
# Fibre-preserving homeomorphisms between the fibred solid tori

The model fibred solid torus `V(p, q)` is the solid torus `D² × S¹` decomposed into the classes of
`TauCeti.SolidTorus.fiberSetoid p q`. The twist `(z, w) ↦ (z wᵏ, w)` of the solid torus carries the
fibres of `V(p, q)` onto those of `V(p + k q, q)`, and the reflection `(z, w) ↦ (conj z, w)`
carries them onto those of `V(-p, q)`. Hence `V(p, q)` and `V(p', q)` are fibre-preservingly
homeomorphic whenever `p' ≡ ±p (mod q)`.

## Main results

* `TauCeti.SolidTorus.comap_twist_fiberSetoid`: the twist carries the fibres of `V(p, q)` onto
  those of `V(p + k q, q)`.
* `TauCeti.SolidTorus.comap_conjDisc_fiberSetoid`: the reflection carries the fibres of `V(p, q)`
  onto those of `V(-p, q)`.
* `TauCeti.SolidTorus.exists_comap_fiberSetoid_eq_of_modEq`: `V(p, q)` and `V(p', q)` are
  fibre-preservingly homeomorphic when `p' ≡ ±p (mod q)`.

## References

* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. 15 (1983), Section 3.
-/

public section

namespace TauCeti

namespace SolidTorus

/-- **The twist is fibre preserving.** The twist `(z, w) ↦ (z wᵏ, w)` carries two points into the
same fibre of `V(p + k q, q)` exactly when they lie in the same fibre of `V(p, q)`. -/
@[simp]
theorem fiberSetoid_twist_iff (k p q : ℤ) {a b : SolidTorus} :
    fiberSetoid (p + k * q) q (twist k a) (twist k b) ↔ fiberSetoid p q a b := by
  simp only [fiberSetoid_iff, coe_twist_apply_fst, twist_apply_snd]
  refine exists_congr fun t ↦ and_congr_left fun h₂ ↦ ?_
  rw [← h₂]
  have : ((t ^ (p + k * q) : Circle) : ℂ) * ((a.1 : ℂ) * ((a.2 ^ k : Circle) : ℂ)) =
      ((t ^ p : Circle) : ℂ) * a.1 * (((t ^ q * a.2) ^ k : Circle) : ℂ) := by
    simp only [zpow_add, mul_comm k q, zpow_mul, mul_zpow, Circle.coe_mul]
    ring
  rw [this, mul_left_inj' (Circle.coe_ne_zero _)]

/-- The twist `(z, w) ↦ (z wᵏ, w)` pulls the fibres of `V(p + k q, q)` back to those of
`V(p, q)`. -/
@[simp]
theorem comap_twist_fiberSetoid (k p q : ℤ) :
    (fiberSetoid (p + k * q) q).comap (twist k) = fiberSetoid p q :=
  Setoid.ext fun _ _ ↦ fiberSetoid_twist_iff k p q

/-- **The reflection of the disc is fibre preserving.** The reflection `(z, w) ↦ (conj z, w)`
carries two points into the same fibre of `V(-p, q)` exactly when they lie in the same fibre of
`V(p, q)`. -/
@[simp]
theorem fiberSetoid_conjDisc_iff (p q : ℤ) {a b : SolidTorus} :
    fiberSetoid (-p) q (conjDisc a) (conjDisc b) ↔ fiberSetoid p q a b := by
  simp only [fiberSetoid_iff, coe_conjDisc_fst, conjDisc_snd]
  refine exists_congr fun t ↦ and_congr_left fun _ ↦ ?_
  rw [zpow_neg, Circle.coe_inv_eq_conj, ← map_mul, (RingHom.injective _).eq_iff]

/-- The reflection `(z, w) ↦ (conj z, w)` pulls the fibres of `V(-p, q)` back to those of
`V(p, q)`. -/
@[simp]
theorem comap_conjDisc_fiberSetoid (p q : ℤ) :
    (fiberSetoid (-p) q).comap conjDisc = fiberSetoid p q :=
  Setoid.ext fun _ _ ↦ fiberSetoid_conjDisc_iff p q

/-- **Fibre-preserving homeomorphisms between the models.** If `p' ≡ p` or `p' ≡ -p (mod q)`, a
homeomorphism of the solid torus carries the fibres of `V(p, q)` onto those of `V(p', q)`: a twist,
preceded in the second case by the reflection of the disc. -/
theorem exists_comap_fiberSetoid_eq_of_modEq {p p' q : ℤ}
    (h : p' ≡ p [ZMOD q] ∨ p' ≡ -p [ZMOD q]) :
    ∃ φ : SolidTorus ≃ₜ SolidTorus, (fiberSetoid p' q).comap φ = fiberSetoid p q := by
  rcases h with h | h <;> obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h.symm
  · refine ⟨twist k, ?_⟩
    rw [show p' = p + k * q by linear_combination hk, comap_twist_fiberSetoid]
  · refine ⟨conjDisc.trans (twist k), Setoid.ext fun a b ↦ ?_⟩
    rw [show p' = -p + k * q by linear_combination hk, Setoid.comap_rel, Homeomorph.trans_apply,
      Homeomorph.trans_apply, fiberSetoid_twist_iff, fiberSetoid_conjDisc_iff]

end SolidTorus

end TauCeti
