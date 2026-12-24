/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Exact.Basic

/-!
# The induced orientation of a short exact sequence with zero quotient

Let `0 → A → B → C → 0` be a short exact sequence of finite free modules over a linearly ordered
commutative ring, with `C = 0`, so that `f : A → B` is an isomorphism. An orientation `o` of `A`
and an orientation `p` of `C`, which is a sign, induce an orientation of `B`
(`Orientation.ofExact`). This file identifies it: it is `o` carried to `B` by `f`, scaled by the
sign of `p` relative to the empty basis of `C`. It is the form for exact sequences of the statement
`Orientation.reindex_prod_of_right_eq_zero` on product orientations.

## Main results

* `Orientation.reindex_ofExact_of_right_eq_zero`: the induced orientation of a short exact
  sequence with zero quotient.
-/

public section

open Module

namespace Orientation

variable {R A B C : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [Module.Free R A] [Module.Finite R A] [Module.Free R C] [Module.Finite R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m n k : ℕ}

/-- **A zero quotient.** When the injection `f` of a short exact sequence `0 → A → B → C → 0` is the
isomorphism `e`, so that `C` is zero, the orientation of `B` induced by `o` and `p`, reindexed by
the dimension `k` of `B`, is the orientation `o` of `A`, reindexed likewise and carried to `B` by
`e`, scaled by the sign of `p` relative to the empty basis of `C`. -/
theorem reindex_ofExact_of_right_eq_zero (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (o : Orientation R A (Fin m)) (p : Orientation R C (Fin n))
    (hm : finrank R A = m) (hn : finrank R C = n) (hk : m + n = k) (hmk : m = k)
    (e : A ≃ₗ[R] B) (he : ∀ x, e x = f x) :
    reindex R B (finCongr hk) (ofExact hf hfg hg o p hm hn) =
      Units.map (Int.castRingHom R).toMonoidHom (signBasis p (finBasisOfFinrankEq R C hn)) •
        Orientation.map (Fin k) e (reindex R A (finCongr hmk) o) := by
  -- The quotient is zero, since `g` is surjective and vanishes on the range of `f`, all of `B`.
  have hC (z : C) : z = 0 := by
    obtain ⟨y, rfl⟩ := hg z
    rw [← e.apply_symm_apply y, he, hfg.apply_apply_eq_zero]
  -- The splitting `(x, z) ↦ f x` of the sequence.
  let i : A ≃ₗ[R] A × C :=
    LinearEquiv.ofBijective (LinearMap.inl R A C)
      ⟨LinearMap.inl_injective, fun z ↦ ⟨z.1, Prod.ext rfl (hC z.2).symm⟩⟩
  have hi (x : A) : i x = (x, 0) := rfl
  rw [ofExact_eq_map_prod hf hfg hg (LinearEquiv.refl R A) (i.symm.trans e)
      (fun x ↦ by
        rw [LinearEquiv.refl_apply, ← hi, LinearEquiv.trans_apply, i.symm_apply_apply, he])
      (fun z ↦ (hC _).trans (hC _).symm) o p hm hn,
    map_refl, Equiv.refl_apply, ← map_reindex, reindex_prod_of_right_eq_zero o p hm hn hk hmk i hi,
    map_units_smul, ← map_trans, ← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_trans]

end Orientation
