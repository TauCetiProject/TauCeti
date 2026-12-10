/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.ZMod.LocalRing
-- `RingHom.natCard_units_eq_natCard_ker_mul`, in one proof only.
import TauCeti.RingTheory.LocalRing.RingHom.Basic
-- `ZMod.natCard_ker_castHom`, in one proof only.
import TauCeti.Data.ZMod.MulCastHom

/-!
# Quadratic algebras along unit-reflecting homomorphisms

Let `f : R →+* S` be a homomorphism of commutative rings and `a b : R`. It induces
`QuadraticAlgebra.mapRingHom f a b : QuadraticAlgebra R a b →+* QuadraticAlgebra S (f a) (f b)`,
which applies `f` to both coordinates. An element of a quadratic algebra is a unit exactly when its
norm is (`QuadraticAlgebra.isUnit_iff_norm_isUnit`), and the norm commutes with `f`, so the induced
map reflects units as soon as `f` does (`QuadraticAlgebra.isLocalHom_mapRingHom`). Its kernel is
the set of elements with both coordinates in the kernel of `f`.

When moreover `f` is surjective, the units of `QuadraticAlgebra R a b` are the preimage of the units
of `QuadraticAlgebra S (f a) (f b)`, and each fibre is a coset of a kernel with `|ker f|²` elements,
so `|(QuadraticAlgebra R a b)ˣ| = |ker f|² · |(QuadraticAlgebra S (f a) (f b))ˣ|`. For the reduction
`ℤ/mʳ → ℤ/m` with `m ≠ 0` and `r ≥ 1`, whose kernel has `m^(r - 1)` elements, this reduces the
count of units of every quadratic algebra over `ℤ/mʳ` to one over `ℤ/m`
(`QuadraticAlgebra.natCard_units_zmod_pow`). This is how the orders of the Cartan subgroups of
`GL₂(ℤ/pʳ)` are computed from those over `𝔽_p`.

## Main results

* `QuadraticAlgebra.isLocalHom_mapRingHom`: `mapRingHom f a b` reflects units when `f` does.
* `QuadraticAlgebra.natCard_ker_mapRingHom`: its kernel has `|ker f|²` elements.
* `QuadraticAlgebra.natCard_units_eq_natCard_ker_sq_mul`: along a surjective unit-reflecting `f`,
  `|(QuadraticAlgebra R a b)ˣ| = |ker f|² · |(QuadraticAlgebra S (f a) (f b))ˣ|`.
* `QuadraticAlgebra.natCard_units_zmod_pow`: over `ℤ/mʳ`, the number of units is `m^(2(r - 1))`
  times the number of units of the reduced algebra over `ℤ/m`.
-/

public section

namespace QuadraticAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R)

/-- The map of quadratic algebras induced by a unit-reflecting homomorphism reflects units: an
element is a unit exactly when its norm is, and the norm commutes with `f`. -/
instance isLocalHom_mapRingHom [IsLocalHom f] : IsLocalHom (mapRingHom f a b) where
  map_nonunit z hz := by
    rw [isUnit_iff_norm_isUnit, norm_mapRingHom, isUnit_map_iff] at hz
    exact isUnit_iff_norm_isUnit.mpr hz

variable {f a b} in
/-- An element lies in the kernel of `mapRingHom f a b` exactly when both of its coordinates lie in
the kernel of `f`. -/
theorem mem_ker_mapRingHom {z : QuadraticAlgebra R a b} :
    z ∈ RingHom.ker (mapRingHom f a b) ↔ z.re ∈ RingHom.ker f ∧ z.im ∈ RingHom.ker f := by
  simp [RingHom.mem_ker, QuadraticAlgebra.ext_iff]

/-- The kernel of `mapRingHom f a b` has `|ker f|²` elements, through the coordinates. -/
theorem natCard_ker_mapRingHom :
    Nat.card (RingHom.ker (mapRingHom f a b)) = Nat.card (RingHom.ker f) ^ 2 := by
  rw [sq, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun z := (⟨z.val.re, (mem_ker_mapRingHom.1 z.property).1⟩,
        ⟨z.val.im, (mem_ker_mapRingHom.1 z.property).2⟩)
      invFun p := ⟨⟨p.1, p.2⟩, mem_ker_mapRingHom.2 ⟨p.1.property, p.2.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **Units of a quadratic algebra along a surjective unit-reflecting homomorphism.** If
`f : R →+* S` is surjective and reflects units, then
`|(QuadraticAlgebra R a b)ˣ| = |ker f|² · |(QuadraticAlgebra S (f a) (f b))ˣ|`. -/
theorem natCard_units_eq_natCard_ker_sq_mul [IsLocalHom f] (hf : Function.Surjective f) :
    Nat.card (QuadraticAlgebra R a b)ˣ =
      Nat.card (RingHom.ker f) ^ 2 * Nat.card (QuadraticAlgebra S (f a) (f b))ˣ := by
  rw [← natCard_ker_mapRingHom f a b]
  exact (mapRingHom f a b).natCard_units_eq_natCard_ker_mul (mapRingHom_surjective f a b hf)

/-- **Units of a quadratic algebra over `ℤ/mʳ`.** For `m ≠ 0` and `r ≠ 0`, a quadratic algebra over
`ℤ/mʳ` has `m^(2(r - 1))` times as many units as its reduction modulo `m`. At `m = 0` the
statement fails for `r ≥ 2`: the Gaussian integers have four units. -/
theorem natCard_units_zmod_pow {m r : ℕ} [NeZero m] (hr : r ≠ 0) (a b : ZMod (m ^ r)) :
    Nat.card (QuadraticAlgebra (ZMod (m ^ r)) a b)ˣ =
      m ^ (2 * (r - 1)) *
        Nat.card (QuadraticAlgebra (ZMod m) (ZMod.castHom (dvd_pow_self m hr) (ZMod m) a)
          (ZMod.castHom (dvd_pow_self m hr) (ZMod m) b))ˣ := by
  have := ZMod.isLocalHom_castHom_pow (n := m) hr
  rw [natCard_units_eq_natCard_ker_sq_mul _ a b (ZMod.castHom_surjective (dvd_pow_self m hr)),
    ZMod.natCard_ker_castHom m (pow_sub_one_mul hr m) (NeZero.ne m), ← pow_mul, mul_comm (r - 1)]

end QuadraticAlgebra
