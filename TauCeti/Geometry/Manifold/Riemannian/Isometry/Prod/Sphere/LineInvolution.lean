/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Classification

/-!
# Free isometric involutions of the round sphere crossed with a line

For `n ≥ 2`, an involutive isometry of the round `Sⁿ × ℝ` splits into its sphere and line
factors. The line factor is the identity or a reflection. Since it has a fixed point, a free
involution must act antipodally on the sphere.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 9.42.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Function Manifold Metric Module
open scoped ContDiff Manifold TauCeti

noncomputable section

namespace TauCeti.RiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

/-- A fixed-point-free involutive isometry of the round `Sⁿ × ℝ`, for `n ≥ 2`, is antipodal
on the sphere and either fixes the line or reflects it about a point. -/
theorem sphereProdReal_eq_neg_prod_id_or_neg_prod_pointReflection_of_involutive_of_ne (hn : 2 ≤ n)
    (Q : Isom P (S × ℝ)) (hinv : Involutive Q) (hfree : ∀ p, Q p ≠ p) :
    (∀ p, Q p = (-p.1, p.2)) ∨ ∃ a : ℝ, ∀ p, Q p = (-p.1, 2 * a - p.2) := by
  let Φ := (sphereProdRealIsomMulEquiv hn).symm Q
  have hfactor (p : S × ℝ) : Q p = (Φ.1 p.1, Φ.2 p.2) :=
    (sphereProdRealIsomMulEquiv_symm_apply hn Q p).symm
  have hcomp (p : S × ℝ) : (Φ.1 (Φ.1 p.1), Φ.2 (Φ.2 p.2)) = p := by
    simpa only [hfactor] using hinv p
  have hAinv : Involutive Φ.1 := fun x ↦ congrArg Prod.fst (hcomp (x, 0))
  have hB : (∀ z, Φ.2 z = z) ∨ ∃ a : ℝ, ∀ z, Φ.2 z = 2 * a - z := by
    have hE : finrank ℝ E = n + 1 := Fact.out
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
    have hx : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x, hx⟩ := hx
    exact real_eq_id_or_pointReflection_of_involutive Φ.2 fun z ↦
      congrArg Prod.snd (hcomp (⟨x, hx⟩, z))
  have hfixed : ∃ z, Φ.2 z = z := by
    rcases hB with h | ⟨a, h⟩
    · exact ⟨0, h 0⟩
    · exact ⟨a, by rw [h]; ring⟩
  obtain ⟨z, hz⟩ := hfixed
  have hAfree (x : S) (hx : Φ.1 x = x) : False :=
    hfree (x, z) ((hfactor _).trans (Prod.ext hx hz))
  have hA := sphere_eq_neg_of_involutive_of_ne Φ.1 hAinv hAfree
  exact hB.imp (fun h p ↦ (hfactor p).trans (Prod.ext (hA p.1) (h p.2)))
    (fun ⟨a, h⟩ ↦ ⟨a, fun p ↦ (hfactor p).trans (Prod.ext (hA p.1) (h p.2))⟩)

end TauCeti.RiemannianIsometry

end
