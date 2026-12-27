/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.SymmetricPower.ProjectiveLine
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Sym.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# The symmetric power of the Riemann sphere is complex projective space

The binary form `Sym.binaryForm` sends an unordered `n`-tuple of points `[vᵢ₀ : vᵢ₁]` of the
projective line `ℙ¹ = ℙ K (Fin 2 → K)` to the point of `ℙⁿ = ℙ K (Fin (n + 1) → K)` given by the
coefficients of `∏ᵢ (vᵢ₁ X - vᵢ₀ Y)`. Those coefficients are polynomial in the homogeneous
coordinates `vᵢ` (`TauCeti.continuous_binaryFormCoeff`), and a tuple of points of `ℙ¹` lifts
locally to a tuple of nonzero vectors because the quotient map `Fin n → (K² ∖ 0) → Fin n → ℙ¹` is
an open quotient map. So the binary form is continuous for the quotient topology of the symmetric
power, over any topological field (`Sym.continuous_binaryForm`).

Over `ℂ` the binary form is a bijection (`Sym.binaryFormEquiv`), the symmetric power of the compact
space `ℂP¹` is compact, and `ℂPⁿ` is Hausdorff, so it is a homeomorphism
`Sym.binaryFormHomeomorph : Sym ℂP¹ n ≃ₜ ℂPⁿ`. This is the topological identification of the
`n`-th symmetric power of the Riemann sphere with complex projective `n`-space. On the tuples of
finite points it is the elementary symmetric chart `Sym.coeffEquiv`, whose topological form is
`Sym.coeffHomeomorph`, followed by the inverse of the standard affine chart of `ℂPⁿ` at the top
coordinate (`Sym.binaryForm_map_eq_affineChart_symm_coeffEquiv`).

## Main declarations

* `TauCeti.continuous_binaryFormCoeff`: the coefficients of `∏ᵢ (vᵢ₁ X - vᵢ₀ Y)` depend
  continuously on the vectors `vᵢ`.
* `Sym.continuous_binaryForm`: the binary form of an unordered tuple of points of the projective
  line depends continuously on the tuple.
* `Sym.binaryFormHomeomorph`: the homeomorphism `Sym ℂP¹ n ≃ₜ ℂPⁿ`.

## References

* I. G. Macdonald, *Symmetric products of an algebraic curve*, Topology **1** (1962), 319–343, for
  the symmetric products of curves, of which `Sym^n(ℙ¹) ≅ ℙⁿ` is the genus-zero case.
-/

public section

open Polynomial Projectivization Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}

/-- The coefficients of the binary form `∏ᵢ (vᵢ₁ X - vᵢ₀ Y)` are continuous in the vectors `vᵢ`:
each is a polynomial in their coordinates. -/
theorem continuous_binaryFormCoeff :
    Continuous (binaryFormCoeff : (Fin n → Fin 2 → R) → Fin (n + 1) → R) := by
  refine continuous_pi fun k => continuous_iff_continuousAt.2 fun v₀ => ?_
  simp only [binaryFormCoeff_apply]
  refine Polynomial.continuousAt_coeff_prod
    (f := fun i (v : Fin n → Fin 2 → R) => C (v i 1) * X - C (v i 0)) Finset.univ
    fun i _ j _ => ?_
  simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
  split_ifs <;> exact Continuous.continuousAt (by fun_prop)

end TauCeti

namespace Sym

open TauCeti

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}

/-- **The binary form is continuous**: the point of `ℙⁿ` of the binary form of an unordered
`n`-tuple of points of the projective line depends continuously on the tuple. -/
theorem continuous_binaryForm :
    Continuous (binaryForm : Sym (ℙ K (Fin 2 → K)) n → ℙ K (Fin (n + 1) → K)) := by
  rw [Sym.continuous_iff_comp_ofFn]
  -- lift a tuple of points of `ℙ¹` to a tuple of nonzero vectors, through an open quotient map
  have hq : IsQuotientMap (Pi.map fun _ : Fin n => mk' K (V := Fin 2 → K)) :=
    (IsOpenQuotientMap.piMap fun _ => isOpenQuotientMap_mk').isQuotientMap
  rw [hq.continuous_iff]
  have h : (binaryForm ∘ ofFn) ∘ Pi.map (fun _ : Fin n => mk' K (V := Fin 2 → K)) =
      fun w => Projectivization.mk K (binaryFormCoeff fun i => (w i : Fin 2 → K))
        (binaryFormCoeff_ne_zero fun i => (w i).property) := by
    funext w
    exact binaryForm_ofFn_mk (fun i => (w i : Fin 2 → K)) fun i => (w i).property
  rw [h]
  exact continuous_mk (continuous_binaryFormCoeff.comp (by fun_prop)) _

/-- **The symmetric power of the Riemann sphere is complex projective space**: the binary form is
a homeomorphism from the `n`-th symmetric power of `ℂP¹` onto `ℂPⁿ`. It is a continuous bijection
from a compact space onto a Hausdorff space. -/
noncomputable def binaryFormHomeomorph : Sym (ℙ ℂ (Fin 2 → ℂ)) n ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ) :=
  Continuous.homeoOfEquivCompactToT2 (f := binaryFormEquiv)
    (by rw [coe_binaryFormEquiv]; exact continuous_binaryForm)

@[simp]
theorem coe_binaryFormHomeomorph :
    ⇑(binaryFormHomeomorph (n := n)) = binaryForm := by
  rw [← coe_binaryFormEquiv, ← Homeomorph.coe_toEquiv, binaryFormHomeomorph,
    Continuous.toEquiv_homeoOfEquivCompactToT2]

end Sym
