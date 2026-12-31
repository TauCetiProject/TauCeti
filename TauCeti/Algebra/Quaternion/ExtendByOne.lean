/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.IdempotentCut
public import TauCeti.Algebra.Group.Idempotent
public import TauCeti.Algebra.Quaternion.Map

/-!
# Extending quaternions by one along a factor of the coefficient ring

Let `R = L × L'` be a product of commutative rings. A quaternion `x` over `L` extends to the
quaternion `(x, 1)` over `R`, and this is a homomorphism of monoids. For the adele ring of a number
field `F` and the completion `L = F_v` it is the embedding of the local points of the unit group of
a quaternion algebra into its adelic points.

The factor `L` of `R` is presented by a homomorphism `p : R → L` with an additive section
`s : L → R` satisfying `s (p t * y) = t * s y`. Then `s 1` is an idempotent, and
`TauCeti.QuaternionAlgebra.extendByOne` is `x ↦ s x + (1 - s 1)`. On the image of a quaternion over
`R` it is the cut `IsIdempotentElem.cut` along `s 1`.

## Main definitions

* `TauCeti.QuaternionAlgebra.extendByOne`: the extension by one.

## Main results

* `TauCeti.QuaternionAlgebra.map_extendByOne`, `TauCeti.QuaternionAlgebra.extendByOne_map`: its two
  composites with the map induced by `p`.
* `TauCeti.QuaternionAlgebra.mul_extendByOne_eq_extendByOne_mul`,
  `TauCeti.QuaternionAlgebra.mul_unitsMap_extendByOne_mul_inv`: conjugation of an extension by one.
* `TauCeti.QuaternionAlgebra.normForm_extendByOne`,
  `TauCeti.QuaternionAlgebra.reducedTrace_extendByOne`: its reduced norm and its reduced trace.
-/

public section

open scoped Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti

namespace QuaternionAlgebra

variable {R L : Type*} [CommRing R] [CommRing L] {a b c : R} {a' b' c' : L} {p : R →+* L}
  {s : L →+ R}

/-- Two quaternions over `R` have the same image over `L` exactly when their multiples by the
idempotent `s 1` agree. -/
theorem section_one_smul_eq_iff_map_eq_map (hs : ∀ t y, s (p t * y) = t * s y)
    (hps : ∀ y, p (s y) = y) (ha : p a = a') (hb : p b = b') (hc : p c = c') {x y : ℍ[R,a,b,c]} :
    s 1 • x = s 1 • y ↔ map a b c p ha hb hc x = map a b c p ha hb hc y := by
  have key (t u : R) : s 1 * t = s 1 * u ↔ p t = p u := by
    rw [mul_comm, mul_comm _ u, ← hs, ← hs, mul_one, mul_one]
    exact (Function.LeftInverse.injective hps).eq_iff
  simp [QuaternionAlgebra.ext_iff, key]

/-- **The extension by one of a quaternion** along a section `s` of a homomorphism `p : R → L` of
coefficient rings that is linear over `R`: the quaternion `x` over `L` is sent to
`s x + (1 - s 1)`, which maps to `x` over `L` and agrees with `1` on the complementary factor of
`R`. It is a homomorphism of monoids, not of rings. -/
def extendByOne (a b c : R) (p : R →+* L) (s : L →+ R) (hs : ∀ t y, s (p t * y) = t * s y)
    (hps : ∀ y, p (s y) = y) (ha : p a = a') (hb : p b = b') (hc : p c = c') :
    ℍ[L,a',b',c'] →* ℍ[R,a,b,c] where
  toFun x := (IsIdempotentElem.section_one hs hps).cut ⟨s x.re, s x.imI, s x.imJ, s x.imK⟩
  map_one' := by
    rw [IsIdempotentElem.cut_eq_one_iff, section_one_smul_eq_iff_map_eq_map hs hps ha hb hc]
    ext <;> simp [hps]
  map_mul' x y := by
    rw [← map_mul, IsIdempotentElem.cut_eq_cut_iff,
      section_one_smul_eq_iff_map_eq_map hs hps ha hb hc, map_mul]
    ext <;> simp [hps]

variable (hs : ∀ t y, s (p t * y) = t * s y) (hps : ∀ y, p (s y) = y)
  (ha : p a = a') (hb : p b = b') (hc : p c = c')

/-- The extension by one of the image of `x` is the cut of `x` along the idempotent `s 1`. -/
@[simp]
theorem extendByOne_map (x : ℍ[R,a,b,c]) :
    extendByOne a b c p s hs hps ha hb hc (map a b c p ha hb hc x) =
      (IsIdempotentElem.section_one hs hps).cut x := by
  refine (IsIdempotentElem.cut_eq_cut_iff _).2 ?_
  rw [section_one_smul_eq_iff_map_eq_map hs hps ha hb hc]
  ext <;> simp [hps]

/-- The coordinates of the extension by one. -/
theorem extendByOne_apply (x : ℍ[L,a',b',c']) :
    extendByOne a b c p s hs hps ha hb hc x =
      ⟨s x.re + (1 - s 1), s x.imI, s x.imJ, s x.imK⟩ := by
  have key (t : L) : s 1 * s t = s t := by rw [← hs, hps, one_mul]
  ext <;> simp [extendByOne, key]

/-- The extension by one of `x` maps to `x`. -/
@[simp]
theorem map_extendByOne (x : ℍ[L,a',b',c']) :
    map a b c p ha hb hc (extendByOne a b c p s hs hps ha hb hc x) = x := by
  rw [extendByOne_apply]
  ext <;> simp [hps]

/-- The extension by one is injective. -/
theorem extendByOne_injective : Function.Injective (extendByOne a b c p s hs hps ha hb hc) :=
  Function.LeftInverse.injective (map_extendByOne hs hps ha hb hc)

/-- A homomorphism of coefficient rings that kills the section maps every extension by one to
`1`. -/
theorem map_extendByOne_eq_one {L' : Type*} [CommRing L'] {a'' b'' c'' : L'} (q : R →+* L')
    (hq : ∀ y, q (s y) = 0) (ha' : q a = a'') (hb' : q b = b'') (hc' : q c = c'')
    (x : ℍ[L,a',b',c']) :
    map a b c q ha' hb' hc' (extendByOne a b c p s hs hps ha hb hc x) = 1 := by
  rw [extendByOne_apply]
  ext <;> simp [hq]

/-- **Conjugating an extension by one.** If `x` conjugates `y` to `z` over `L`, then `x` conjugates
the extension by one of `y` to that of `z`. -/
theorem mul_extendByOne_eq_extendByOne_mul {x : ℍ[R,a,b,c]} {y z : ℍ[L,a',b',c']}
    (h : map a b c p ha hb hc x * y = z * map a b c p ha hb hc x) :
    x * extendByOne a b c p s hs hps ha hb hc y =
      extendByOne a b c p s hs hps ha hb hc z * x := by
  have he := IsIdempotentElem.section_one hs hps
  have key (w : ℍ[L,a',b',c']) : he.cut (extendByOne a b c p s hs hps ha hb hc w) =
      extendByOne a b c p s hs hps ha hb hc w := by
    rw [← extendByOne_map hs hps ha hb hc, map_extendByOne]
  -- `x` and the extension by one of its image have the same cut
  have hx := he.mul_cut_eq_cut_mul_of_cut_eq
    (h := x) (g := extendByOne a b c p s hs hps ha hb hc (map a b c p ha hb hc x))
    (y := extendByOne a b c p s hs hps ha hb hc y) (z := extendByOne a b c p s hs hps ha hb hc z)
    (by rw [key, extendByOne_map]) (by rw [← map_mul, h, map_mul])
  rwa [key, key] at hx

/-- Conjugating the extension by one of a unit `d` over `L` by a unit `g` over `R` amounts to
conjugating `d` by the image of `g`. -/
theorem mul_unitsMap_extendByOne_mul_inv (g : ℍ[R,a,b,c]ˣ) (d : ℍ[L,a',b',c']ˣ) :
    g * Units.map (extendByOne a b c p s hs hps ha hb hc) d * g⁻¹ =
      Units.map (extendByOne a b c p s hs hps ha hb hc)
        (Units.map (map a b c p ha hb hc).toMonoidHom g * d *
          (Units.map (map a b c p ha hb hc).toMonoidHom g)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1
  simp only [Units.val_mul, Units.coe_map]
  refine mul_extendByOne_eq_extendByOne_mul hs hps ha hb hc ?_
  simp [mul_assoc, ← map_mul]

/-- The reduced norm of the extension by one is the extension by one of the reduced norm. -/
@[simp]
theorem normForm_extendByOne (x : ℍ[L,a',b',c']) :
    normForm a b c (extendByOne a b c p s hs hps ha hb hc x) =
      s (normForm a' b' c' x) + (1 - s 1) := by
  obtain ⟨x, rfl⟩ : ∃ X, map a b c p ha hb hc X = x := ⟨_, map_extendByOne hs hps ha hb hc x⟩
  have he := (IsIdempotentElem.section_one hs hps).eq
  have key (t : R) : s (p t) = t * s 1 := by rw [← hs, mul_one]
  rw [extendByOne_map, normForm_map, key]
  simp only [IsIdempotentElem.cut_apply, normForm_apply_coordinates, re_add, re_smul, imI_add,
    imI_smul, imJ_add, imJ_smul, imK_add, imK_smul, re_one, imI_one, imJ_one, imK_one, smul_eq_mul]
  linear_combination (x.re ^ 2 + b * x.re * x.imI - a * x.imI ^ 2 - c * x.imJ ^ 2 -
    b * c * x.imJ * x.imK + a * c * x.imK ^ 2 - 2 * x.re + 1 - b * x.imI) * he

/-- The reduced trace of the extension by one is the reduced trace on the factor `L`, and `2` on the
complementary factor. -/
@[simp]
theorem reducedTrace_extendByOne (x : ℍ[L,a',b',c']) :
    reducedTrace a b c (extendByOne a b c p s hs hps ha hb hc x) =
      s (reducedTrace a' b' c' x) + 2 * (1 - s 1) := by
  obtain ⟨x, rfl⟩ : ∃ X, map a b c p ha hb hc X = x := ⟨_, map_extendByOne hs hps ha hb hc x⟩
  have key (t : R) : s (p t) = t * s 1 := by rw [← hs, mul_one]
  rw [extendByOne_map, reducedTrace_map, key, IsIdempotentElem.cut_apply, map_add, map_smul,
    map_smul, reducedTrace_one, smul_eq_mul, smul_eq_mul]
  ring

end QuaternionAlgebra

end TauCeti
