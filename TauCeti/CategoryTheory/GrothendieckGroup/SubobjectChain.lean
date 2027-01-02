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

open TauCeti TauCeti.AbelianK0

/-- If the values of an additive invariant along a strictly increasing chain form a finite set,
there is a quotient of the ambient object by one term of the chain with a strictly increasing
chain of subobjects of invariant zero. -/
theorem AddMonoidHom.exists_strictMono_subobject_map_eq_zero {C : Type u} [Category.{v} C]
    [Abelian C] [EssentiallySmall.{w} C] {G : Type*} [AddZero G] (φ : AbelianK0 C →+ G)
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
  -- The class of `f (u n)`, the preimage of its image in the quotient by `f (u 0)`, is the sum of
  -- the classes of `f (u 0)` and of this image.
  have h := of_preimage P (P.image (f (u n).val))
  rw [P.preimage_image (hle n) (htop n), hB, ← neg_add_eq_iff_eq_add] at h
  have hn : φ (of (f (u n).val : C)) = φ (of (f (u 0).val : C)) := (ha n).trans (ha 0).symm
  rw [← h, map_add, hn]
  exact map_add_eq_zero φ (neg_add_cancel _)
