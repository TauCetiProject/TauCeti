/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.SubquotientPresentation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.OrderIsoNat
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Strict chains in the kernel of an additive invariant

If an additive invariant takes finitely many values along an infinite strictly increasing chain,
some quotient contains an infinite strictly increasing chain on which the invariant vanishes.
This allows a chain condition to be proved in stages, one additive invariant at a time.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.AbelianK0

/-- If the values of an additive invariant along a strictly increasing chain form a finite set,
there is a quotient of the ambient object by one term of the chain with a strictly increasing
chain of subobjects of invariant zero. -/
theorem exists_strictMono_subobject_map_eq_zero {C : Type u} [Category.{v} C] [Abelian C]
    [EssentiallySmall.{w} C] {G : Type*} [AddGroup G] (φ : AbelianK0 C →+ G)
    {X : C} {f : ℕ → Subobject X} (hf : StrictMono f)
    (hφ : (Set.range fun n ↦ φ (of (f n : C))).Finite) :
    ∃ k : ℕ, ∃ g : ℕ → Subobject (cokernel (f k).arrow),
      StrictMono g ∧ ∀ n, φ (of (g n : C)) = 0 := by
  let a := fun n ↦ φ (of (f n : C))
  let := hφ.fintype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (Set.rangeFactorization a)
  let u := Nat.Subtype.orderIsoOfNat (Set.rangeFactorization a ⁻¹' {y})
  have hu : StrictMono fun n ↦ (u n).val := fun _ _ h ↦ u.strictMono h
  have ha (n : ℕ) : a (u n).val = y.val := by
    have h : Set.rangeFactorization a (u n).val = y := (u n).property
    exact congrArg Subtype.val h
  let P := SubquotientPresentation.ofEpiTop (cokernel.π (f (u 0).val).arrow)
  have hB : P.B = f (u 0).val := by simp [P]
  have hle (n : ℕ) : P.B ≤ f (u n).val := by
    rw [hB]
    exact hf.monotone (hu.monotone (Nat.zero_le n))
  have htop (n : ℕ) : f (u n).val ≤ P.Z := by simp [P]
  refine ⟨(u 0).val, fun n ↦ P.image (f (u n).val),
    fun i j hij ↦ P.image_lt_image (hle i) (htop j) (hf (hu hij)), fun n ↦ ?_⟩
  rw [of_eq_sub_of_subquotientPresentation
    (P.trans (SubquotientPresentation.ofMono (P.image (f (u n).val)).arrow))]
  simp only [SubquotientPresentation.trans_Z, SubquotientPresentation.trans_B,
    SubquotientPresentation.ofMono_Z, SubquotientPresentation.ofMono_B, Subobject.mk_arrow,
    P.preimage_image (hle n) (htop n), P.preimage_bot, hB, map_sub, sub_eq_zero]
  exact (ha n).trans (ha 0).symm

end TauCeti.AbelianK0
