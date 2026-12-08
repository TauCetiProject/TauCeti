/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.SatoTate.Hodge.Numbers
public import TauCeti.NumberTheory.SatoTate.IdentityComponent

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Algebra.Group.Connected

/-!
# The Hodge-circle condition

`IsHodgeCircle` uses `HodgeNumbers` to prescribe eigenvalue multiplicities for a continuous
circle homomorphism into the `identityComponent` of a closed unitary subgroup.
`isHodgeCircle_conj` shows that this condition is invariant under unitary conjugation.
-/

public section

open Polynomial

namespace TauCeti.SatoTate

variable {w d : ℕ}

/-- A Hodge circle lands in the identity component and has eigenvalue `u ^ (2*p - w)`
with prescribed multiplicity `H.h p` in the characteristic polynomial at each `u`.
See Fité–Kedlaya–Sutherland, *Sato–Tate groups of some weight 3 motives*,
Contemp. Math. 663 (2016), §2.2 and Remark 2.3, and Serre, *Lectures on N_X(p)*, §8.2
for the original axiom. -/
def IsHodgeCircle (H : HodgeNumbers w d) (G : ClosedSubgroup (U d))
    (θ : Circle →ₜ* G.toSubgroup) : Prop :=
  (∀ u, θ u ∈ identityComponent G) ∧
    ∀ u, ((θ u : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
      ∏ p : Fin (w + 1), (X - C ((u ^ (2 * (p.val : ℤ) - w) : Circle) : ℂ)) ^ H.h p

/-- The characteristic polynomial at a value of a Hodge circle factors with the prescribed
Hodge multiplicities. -/
theorem IsHodgeCircle.charpoly_eq {H : HodgeNumbers w d} {G : ClosedSubgroup (U d)}
    {θ : Circle →ₜ* G.toSubgroup} (h : IsHodgeCircle H G θ) (u : Circle) :
    ((θ u : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
      ∏ p : Fin (w + 1), (X - C ((u ^ (2 * (p.val : ℤ) - w) : Circle) : ℂ)) ^ H.h p :=
  h.2 u

/-- Since `Circle` is connected, only the characteristic-polynomial identities need to be
checked for a continuous circle homomorphism to be a Hodge circle. -/
theorem isHodgeCircle_iff_charpoly (H : HodgeNumbers w d) (G : ClosedSubgroup (U d))
    (θ : Circle →ₜ* G.toSubgroup) :
    IsHodgeCircle H G θ ↔
      ∀ u, ((θ u : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
        ∏ p : Fin (w + 1), (X - C ((u ^ (2 * (p.val : ℤ) - w) : Circle) : ℂ)) ^ H.h p := by
  exact ⟨fun h u ↦ h.charpoly_eq u, fun h ↦ ⟨θ.mem_connectedComponentOfOne, h⟩⟩

/-- A pointwise unitary conjugate of a Hodge circle is a Hodge circle, including when
the codomain is transported to the conjugate subgroup. -/
theorem isHodgeCircle_conj {H : HodgeNumbers w d} {G K : ClosedSubgroup (U d)}
    {θ : Circle →ₜ* G.toSubgroup} {ψ : Circle →ₜ* K.toSubgroup} (g : U d)
    (hconj : ∀ u, (ψ u : U d) = g * (θ u : U d) * g⁻¹)
    (hθ : IsHodgeCircle H G θ) : IsHodgeCircle H K ψ := by
  refine (isHodgeCircle_iff_charpoly H K ψ).2 fun u ↦ ?_
  have hpoly :
      ((ψ u : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
        ((θ u : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly := by
    rw [hconj u, Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul,
      inv_mul_cancel_left]
  exact hpoly.trans (hθ.charpoly_eq u)

end TauCeti.SatoTate
