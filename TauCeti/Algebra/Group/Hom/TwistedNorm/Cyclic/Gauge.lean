/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Logic.Function.Iterate
import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.TwistedConj
import TauCeti.Data.Fin.PartialProd

/-!
# Normalizing a cyclic tuple by a based gauge

Let `σ` be an endomorphism of a group `H`. A tuple `b : Fin (n + 1) → H` is gauged by
`g : Fin (n + 1) → H` to the tuple `i ↦ g i * b i * (σ (g (i + 1)))⁻¹`, where the index `i + 1`
wraps around from the last position to the first. This file shows that a unique gauge with
`g 0 = 1` brings `b` to the tuple whose first entry is the ordered product
`b 0 * σ (b 1) * ⋯ * σ^n (b n)` and whose other entries are `1`.

## Main results

* `MonoidHom.existsUnique_cyclicGauge`: for each tuple `b` there is exactly one gauge `g` with
  `g 0 = 1` that brings `b` to `(N, 1, …, 1)`, where `N` is the ordered twisted product of `b`.

This is the case of a constant family of `TauCeti.existsUnique_mul_mul_cyclicShift_inv_eq`, which
allows a different endomorphism at each step of the cycle.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  Section 6.5.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

namespace MonoidHom

variable {H : Type*} [Group H]

/-- Let `σ` be an endomorphism of a group `H` and `b : Fin (n + 1) → H`. There is exactly one
`g : Fin (n + 1) → H` with `g 0 = 1` such that `g i * b i * (σ (g (i + 1)))⁻¹` is the ordered
product `b 0 * σ (b 1) * ⋯ * σ^n (b n)` for `i = 0` and is `1` for every other `i`. Here
`i + 1` is taken in `Fin (n + 1)`, so that the last index is followed by `0`. -/
theorem existsUnique_cyclicGauge (σ : H →* H) {n : ℕ} (b : Fin (n + 1) → H) :
    ∃! g : Fin (n + 1) → H, g 0 = 1 ∧ ∀ i, g i * b i * (σ (g (i + 1)))⁻¹ =
      if i = 0 then (List.ofFn fun k : Fin (n + 1) => (⇑σ)^[(k : ℕ)] (b k)).prod else 1 := by
  -- This is the case of a constant family, for the gauge `1` at `0` and the tuple `(N, 1, …, 1)`.
  -- The family has values in `Monoid.End H`, so `σ` is first seen as an element `θ` of this monoid.
  obtain ⟨θ, hθ⟩ : ∃ θ : Monoid.End H, ⇑θ = ⇑σ := ⟨σ, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : H →* H, Fin.partialProd (fun _ ↦ θ) (Fin.last (n + 1)) = τ := ⟨_, rfl⟩
  have h := TauCeti.existsUnique_mul_mul_cyclicShift_inv_eq hτ (b := b)
    (c := Pi.mulSingle 0 (TauCeti.familyTwistedProd (fun _ ↦ θ) b)) (h := 1)
    (by simp only [map_one, inv_one, one_mul, mul_one, TauCeti.familyTwistedProd_mulSingle_zero])
  have hN : TauCeti.familyTwistedProd (fun _ ↦ θ) b =
      (List.ofFn fun k : Fin (n + 1) => (⇑σ)^[(k : ℕ)] (b k)).prod :=
    (Monoid.End.familyTwistedProd_const θ b).trans
      (hθ ▸ MonoidHom.twistedProd_def (Θ := (θ : H →* H)) b)
  simpa only [funext_iff, Pi.mul_apply, Pi.inv_apply, TauCeti.cyclicShift_apply, finRotate_apply,
    Pi.mulSingle_apply, hN, hθ] using h

end MonoidHom
