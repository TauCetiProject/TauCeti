/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-!
# Restricting the enveloping action to a Lie subalgebra

Let `A` be a Lie subalgebra of a Lie algebra `L`, and let `U(A)` act on Lie modules `M` and `N`
of `L` through the bracket: the canonical generator `ι x` of `U(A)` acts as `⁅x, ·⁆`. This is
the case of the action through `U(A) → U(L)` on a `U(L)`-module whose action extends the bracket.

An element `h` of `L` normalizing `A` does not commute with `U(A)`, but moving it past a
generator `ι x` only costs the generator `ι ⁅h, x⁆`. Hence a `U(A)`-linear map `M → N` commutes
with `⁅h, ·⁆` as soon as it does on a set generating `M` over `U(A)`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.ι_smul_eq_lie_of_smul_eq_map_smul`: `U(A)` acts through the
  bracket when it acts through `U(L)` on a `U(L)`-module whose action extends the bracket.
* `LinearMap.map_lie_of_span_eq_top`: a `U(A)`-linear map commutes with an element normalizing
  `A` as soon as it does on a generating set.
-/

public section

namespace TauCeti

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {A : LieSubalgebra R L}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [Module (_root_.UniversalEnvelopingAlgebra R A) M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [Module (_root_.UniversalEnvelopingAlgebra R A) N]

omit [Module R M] [LieModule R L M] in
/-- **The generators of `U(A)` act through the bracket**, when `U(A)` acts through `U(A) → U(L)` on
a `U(L)`-module whose action extends the bracket. -/
theorem UniversalEnvelopingAlgebra.ι_smul_eq_lie_of_smul_eq_map_smul
    [Module (_root_.UniversalEnvelopingAlgebra R L) M]
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆)
    (hA : ∀ (a : _root_.UniversalEnvelopingAlgebra R A) (m : M),
      a • m = UniversalEnvelopingAlgebra.map R A.incl a • m) (x : A) (m : M) :
    _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅(x : L), m⁆ := by
  rw [hA, UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl, hM]

variable [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R A) M]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R A) N]

/-- **A `U(A)`-linear map commutes with an element normalizing `A` as soon as it does on a
generating set.** Let `U(A)` act on `M` and `N` through the bracket, and let `h ∈ L` normalize the
Lie subalgebra `A`. A `U(A)`-linear map `f : M → N` with `f ⁅h, m⁆ = ⁅h, f m⁆` for `m` in a set
generating `M` over `U(A)` satisfies it for every `m`: moving `h` past a generator `x` of `U(A)`
costs the generator `⁅h, x⁆`, which `f` commutes with. -/
theorem _root_.LinearMap.map_lie_of_span_eq_top (f : M →ₗ[_root_.UniversalEnvelopingAlgebra R A] N)
    (hM : ∀ (x : A) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅(x : L), m⁆)
    (hN : ∀ (x : A) (n : N), _root_.UniversalEnvelopingAlgebra.ι R x • n = ⁅(x : L), n⁆)
    {s : Set M} (hs : Submodule.span (_root_.UniversalEnvelopingAlgebra R A) s = ⊤) {h : L}
    (hh : ∀ x ∈ A, ⁅h, x⁆ ∈ A) (hf : ∀ m ∈ s, f ⁅h, m⁆ = ⁅h, f m⁆) (m : M) :
    f ⁅h, m⁆ = ⁅h, f m⁆ := by
  -- The elements `a` of `U(A)` for which the identity passes from `m` to `a • m` are all of them.
  have key (a : _root_.UniversalEnvelopingAlgebra R A) (m : M) (hm : f ⁅h, m⁆ = ⁅h, f m⁆) :
      f ⁅h, a • m⁆ = ⁅h, f (a • m)⁆ := by
    induction a using UniversalEnvelopingAlgebra.induction_ι generalizing m with
    | ι x =>
      -- Moving `h` past `x` costs the generator `y = ⁅h, x⁆` of `U(A)`, in `M` and in `N` alike.
      set y : A := ⟨⁅h, (x : L)⁆, hh x x.property⟩
      have hM' : ⁅h, _root_.UniversalEnvelopingAlgebra.ι R x • m⁆ =
          _root_.UniversalEnvelopingAlgebra.ι R y • m +
            _root_.UniversalEnvelopingAlgebra.ι R x • ⁅h, m⁆ := by
        rw [hM x m, hM y m, hM x ⁅h, m⁆, leibniz_lie]
      have hN' : ⁅h, _root_.UniversalEnvelopingAlgebra.ι R x • f m⁆ =
          _root_.UniversalEnvelopingAlgebra.ι R y • f m +
            _root_.UniversalEnvelopingAlgebra.ι R x • ⁅h, f m⁆ := by
        rw [hN x (f m), hN y (f m), hN x ⁅h, f m⁆, leibniz_lie]
      rw [hM', map_add, map_smul, map_smul, hm, ← hN', map_smul]
    | algebraMap r =>
      rw [algebraMap_smul, lie_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hm,
        lie_smul]
    | add a a' ha ha' => rw [add_smul, lie_add, map_add, ha m hm, ha' m hm, map_add, lie_add]
    | mul a a' ha ha' => rw [mul_smul]; exact ha _ (ha' m hm)
  have hm : m ∈ Submodule.span (_root_.UniversalEnvelopingAlgebra R A) s := hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem m hm => exact hf m hm
  | zero => rw [lie_zero, map_zero, lie_zero]
  | add m m' _ _ hm hm' => rw [lie_add, map_add, hm, hm', map_add, lie_add]
  | smul a m _ hm => exact key a m hm

end TauCeti
