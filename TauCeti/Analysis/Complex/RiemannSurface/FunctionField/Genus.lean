/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The genus of the field of meromorphic functions

Let `X` be a compact connected Riemann surface and `M(X)` its field of meromorphic functions, an
algebraic function field of one variable over `ℂ`
(`TauCeti.RiemannSurface.MeromorphicFunction.isFunctionField`) whose places are the points of `X`
(`TauCeti.RiemannSurface.MeromorphicFunction.placeEquiv`). This file shows that the genus of the
function field `M(X) / ℂ`, defined by Riemann's theorem as the largest value of
`deg D + 1 - ℓ(D)` over its divisors (`TauCeti.genus`), is the topological genus of `X`.

Relabelling points as places identifies the divisors of `X` with those of `M(X)`
(`TauCeti.RiemannSurface.MeromorphicFunction.divisorEquiv`). Every place is rational, so this
preserves degrees, and the Riemann–Roch space `L(D)` of the function field is the image of the
global sections of the divisor sheaf `𝒪(D)` in `M(X)`: both are the meromorphic functions whose
order at every point `x` is at least `-D(x)`. So `ℓ(D) = h⁰(𝒪(D))`, and the analytic
Riemann–Roch theorem bounds `deg D + 1 - ℓ(D)` by the analytic genus, with equality in large
degree. The analytic genus is the topological genus
(`TauCeti.RiemannSurface.analyticGenus_eq_genus`).

This lets the theorems on algebraic function fields over an algebraically closed field apply to
compact Riemann surfaces with the genus read off from their topology.

## Main definitions

* `TauCeti.RiemannSurface.MeromorphicFunction.divisorEquiv`: the divisors of `X` are the divisors
  of the function field `M(X) / ℂ`.

## Main results

* `TauCeti.RiemannSurface.MeromorphicFunction.degree_divisorEquiv`: the identification preserves
  degrees.
* `TauCeti.RiemannSurface.MeromorphicFunction.riemannRochSpace_divisorEquiv` and
  `TauCeti.RiemannSurface.MeromorphicFunction.dim_divisorEquiv`: the Riemann–Roch space of the
  function field is the image of the global sections of the divisor sheaf, and
  `ℓ(D) = h⁰(𝒪(D))`.
* `TauCeti.RiemannSurface.MeromorphicFunction.genus_eq`: the genus of `M(X) / ℂ` is the genus of
  `X`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §16 (Riemann–Roch for
  divisors on compact Riemann surfaces).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Definition 1.4.15 and Theorem 1.4.17 (the genus of a function field and Riemann's theorem).
-/

public noncomputable section

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

variable (X) in
/-- **Divisors of a compact Riemann surface are divisors of its function field.** Relabelling each
point `x` of `X` by its place `ord_x` identifies the Weil divisors of `X` with the divisors of the
function field `M(X) / ℂ`. -/
def divisorEquiv : WeilDivisor X ≃+ Divisor ℂ (MeromorphicFunction X) :=
  Finsupp.domCongr placeEquiv

/-- The coefficient of the divisor of `M(X)` at the place at `x` is the coefficient of the divisor
of `X` at `x`. -/
@[simp]
theorem divisorEquiv_apply_place (D : WeilDivisor X) (x : X) :
    divisorEquiv X D (place x) = D x := by
  rw [divisorEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    ← placeEquiv_apply, Equiv.symm_apply_apply]

/-- The coefficient at `x` of the divisor of `X` attached to a divisor of `M(X)` is its coefficient
at the place at `x`. -/
@[simp]
theorem divisorEquiv_symm_apply (D : Divisor ℂ (MeromorphicFunction X)) (x : X) :
    (divisorEquiv X).symm D x = D (place x) := by
  rw [divisorEquiv, Finsupp.domCongr_symm, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_symm, placeEquiv_apply]

/-- The point divisor of `x` corresponds to the place divisor of the place at `x`. -/
@[simp]
theorem divisorEquiv_ofPoint (x : X) :
    divisorEquiv X (WeilDivisor.ofPoint x) = WeilDivisor.ofPoint (place x) := by
  rw [divisorEquiv, WeilDivisor.domCongr_ofPoint, placeEquiv_apply]

/-- **The identification preserves degrees**, since every place of `M(X) / ℂ` is rational. -/
@[simp]
theorem degree_divisorEquiv (D : WeilDivisor X) :
    Divisor.degree (divisorEquiv X D) = WeilDivisor.degree D := by
  rw [Divisor.degree_eq_weightedDegree, divisorEquiv, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, ← WeilDivisor.pushforward_apply,
    WeilDivisor.weightedDegree_pushforward, ← WeilDivisor.weightedDegree_one_eq_degree]
  congr 2
  funext x
  simp

/-- **The Riemann–Roch space of the function field is the space of global sections of the divisor
sheaf.** The functions of `M(X)` whose poles are bounded by the divisor of `M(X)` attached to `D`
are exactly the meromorphic functions represented by the global sections of `𝒪(D)`. -/
theorem riemannRochSpace_divisorEquiv (D : WeilDivisor X) :
    riemannRochSpace (divisorEquiv X D) = LinearMap.range (divisorSections.toMeromorphic D) := by
  ext f
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [Submodule.zero_mem]
  rw [mem_riemannRochSpace_iff_neg_le_ord hf, LinearMap.mem_range,
    ← LinearMap.mem_range, divisorSections.mem_range_toMeromorphic_iff,
    placeEquiv.surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [placeEquiv_apply, WeilDivisor.coeff_eq_apply, divisorEquiv_apply_place, ← coe_ord_place x hf,
    WithTop.coe_le_coe]

/-- **`ℓ(D) = h⁰(𝒪(D))`.** The dimension of the Riemann–Roch space of the divisor of `M(X)`
attached to `D` is the dimension of the global sections of the divisor sheaf `𝒪(D)`. -/
theorem dim_divisorEquiv (D : WeilDivisor X) :
    Divisor.dim (divisorEquiv X D) =
      Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) := by
  rw [Divisor.dim_def, riemannRochSpace_divisorEquiv,
    LinearMap.finrank_range_of_inj (divisorSections.toMeromorphic_injective D)]
  exact (divisorSheafSectionsEquiv D ⊤).finrank_eq.symm

/-- **The genus of the function field is the genus of the surface.** For a compact connected
Riemann surface `X`, the genus of the algebraic function field `M(X) / ℂ` is the topological genus
of `X`. -/
theorem genus_eq : TauCeti.genus ℂ (MeromorphicFunction X) = RiemannSurface.genus X := by
  have hF := isFunctionField (X := X)
  rw [← analyticGenus_eq_genus]
  refine le_antisymm ?_ ?_
  · -- The genus is attained at some divisor, where analytic Riemann–Roch bounds it.
    obtain ⟨D, hD⟩ := exists_degree_add_one_sub_dim_eq_genus hF isIntegrallyClosedIn_of_isAlgClosed
    obtain ⟨E, rfl⟩ := (divisorEquiv X).surjective D
    have h := degree_add_one_sub_analyticGenus_le_finrank_divisorSheaf E
    rw [degree_divisorEquiv, dim_divisorEquiv] at hD
    omega
  · -- In degree above `2 g_an - 2` analytic Riemann–Roch is an equality.
    obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
    let E : WeilDivisor X := (2 * analyticGenus X) • WeilDivisor.ofPoint x
    have hE : WeilDivisor.degree E = 2 * analyticGenus X := by
      simp [E, WeilDivisor.degree_ofPoint]
    have h := finrank_divisorSheaf_of_degree_gt (D := E) (by omega)
    have h' := Divisor.degree_add_one_sub_dim_le_genus hF (divisorEquiv X E)
    rw [degree_divisorEquiv, dim_divisorEquiv] at h'
    omega

end TauCeti.RiemannSurface.MeromorphicFunction
