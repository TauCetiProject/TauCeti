/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Involution in symmetric Hecke representations

When the generators act symmetrically, word reversal and conjugation of scalars give
the adjoint pairing for every algebra element.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.TypeAHeckeAlgebra

variable {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜ˣ} {n : ℕ}
  {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- If the generators act symmetrically, the action of `star x` is adjoint to that of `x`. -/
theorem inner_rep_star [Fact (IsSelfAdjoint (q : 𝕜))]
    {ρ : TypeAHeckeAlgebra 𝕜 q n →ₐ[𝕜] Module.End 𝕜 V}
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) (x : TypeAHeckeAlgebra 𝕜 q n) (f g : V) :
    ⟪ρ x f, g⟫_𝕜 = ⟪f, ρ (star x) g⟫_𝕜 := by
  have hx : x ∈ Algebra.adjoin 𝕜 (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  -- Multiplication applies the induction hypotheses to transformed vectors.
  induction hx using Algebra.adjoin_induction generalizing f g with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa only [star_T] using
      hρ i f g
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    simp only [map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self,
      inner_smul_left, inner_smul_right, starRingEnd_apply]
  | add x y _ _ hx hy => simp [inner_add_left, inner_add_right, hx, hy]
  | mul x y _ _ hx hy =>
    simpa only [map_mul, mul_apply_eq_comp, star_mul] using (hx _ g).trans (hy f _)

end TauCeti.TypeAHeckeAlgebra
