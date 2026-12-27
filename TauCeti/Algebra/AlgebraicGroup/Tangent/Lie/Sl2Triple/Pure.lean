/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
public import TauCeti.NumberTheory.WeilNumber.GradedPure
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Spectrum
import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.NumberTheory.WeilNumber.Twist

/-!
# Purity on the monodromy filtration of an `sl₂` triple

Let `(h, e, f)` be an `sl₂` triple in the Lie algebra of an affine group `G` over a field `k` of
characteristic zero, with cocharacter `μ : 𝔾ₘ → G` (`IsSl2Triple.cocharacter`). On a representation
of `G`, `μ(s)` acts on the eigenspace of `h` for the integer `j` by `s ^ j`, and these eigenspaces
grade the monodromy filtration of `f`. So for a rational point `x` of `G` with `Ad(x) h = h`,
dividing `x` by `μ(q ^ (1 / 2))` evens out the weights: `x` is pure of weight `w` on the graded
pieces of the monodromy filtration of `f` exactly when `x μ(q ^ (1 / 2))⁻¹` has only eigenvalues of
weight `w`. To avoid the square root of `q`, which need not lie in `k`, this is stated for the
square `x ^ 2 μ(q)⁻¹` relative to `q ^ 2`. It turns purity, a condition on the pair `(x, f)`, into a
condition on the weights of a single point of `G`.

## Main results

* `IsSl2Triple.isGradedPure_basePointsRepresentation_iff`: purity of a point on the monodromy
  filtration of the lowering element, as purity of the same weight of a single point.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
-/

public section

open Module TauCeti TauCeti.Cocharacter WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsSl2Triple

universe u v

variable {k H : Type u} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **Purity on the monodromy filtration as purity of a single point.** Let `(h, e, f)` be an `sl₂`
triple in the Lie algebra of an affine group `G`, with cocharacter `μ`, let `x` be a rational point
of `G` with `Ad(x) h = h`, and let `s` be a unit of weight `1` relative to `q ^ 2`, for instance
`s = q`. On a representation of `G`, the point `x` is pure of weight `w` relative to `q` on the
graded pieces of the monodromy filtration of `f` exactly when the point `x ^ 2 μ(s)⁻¹` is pure of
weight `w` relative to `q ^ 2`. -/
theorem isGradedPure_basePointsRepresentation_iff (t : IsSl2Triple h e f)
    {x : WithConv (H →ₐ[k] k)}
    (hx : Derivation.adDerivation k ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm x) h = h)
    {q : ℝ} (hq : 0 ≤ q) {w : ℤ} {s : kˣ} (hs : IsWeilNumber (q ^ 2) 1 (s : k)) (M : Type v)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    haveI := algebraRat.charZero k
    IsGradedPure q w (Comodule.differential (R := k) (H := H) (M := M) f).monodromyFiltration
        (Comodule.basePointsRepresentation M x) ↔
      IsPure (q ^ 2) w (Comodule.basePointsRepresentation M
        (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹)) := by
  have := algebraRat.charZero k
  let ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  let G (j : ℤ) := (Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (j : k)
  have tM := t.isSl2TripleOrZero.map (Comodule.differential (R := k) (H := H) (M := M))
  -- The point `x` commutes with `h`, so it preserves the eigenspaces of `h`.
  have hxh : Commute (ρ x) (Comodule.differential (R := k) (H := H) (M := M) h) := by
    rw [commute_iff_eq, Comodule.basePointsRepresentation_mul_differential, hx]
  have hGx (j : ℤ) : ∀ v ∈ G j, ρ x v ∈ G j := fun v hv ↦
    Module.End.mapsTo_genEigenspace_of_comm hxh.symm _ _ hv
  -- On the eigenspace for `j`, the point `x ^ 2 μ(s)⁻¹` acts by `s ^ (-j) • ρ(x) ^ 2`.
  have hact (j : ℤ) {v : M} (hv : v ∈ G j) :
      ρ (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹) v = ((s : k) ^ (-j)) • ρ x (ρ x v) := by
    have h1 := t.basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace M s⁻¹ hv
    rw [map_inv] at h1
    rw [map_mul, mul_apply_eq_comp, h1, map_smul, map_pow, pow_two, mul_apply_eq_comp]
    simp [ρ]
  have hGb (j : ℤ) : G j ≤ (G j).comap (ρ (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹)) :=
    fun v hv ↦ by
      rw [Submodule.mem_comap, hact j hv]
      exact Submodule.smul_mem _ _ (hGx j _ (hGx j v hv))
  have htop : ⨆ j, G j = ⊤ := by
    have := tM.iSup_eigenspace_toEnd_intCast_eq_top (K := k) (M := M)
    rwa [LieModule.toEnd_module_end] at this
  rw [tM.isGradedPure_monodromyFiltration_iff hxh, isPure_iff_forall_isPure_restrict hGb htop]
  refine forall_congr' fun j ↦ ?_
  have hrestrict : (ρ (x ^ 2 * (pointsHom k t.cocharacter s)⁻¹)).restrict (hGb j) =
      ((s : k) ^ (-j)) • (ρ x).restrict (hGx j) ^ 2 :=
    LinearMap.ext fun v ↦ Subtype.ext <| (hact j v.property).trans <| by simp [pow_two]
  have := isPure_smul_iff (F := (ρ x).restrict (hGx j) ^ 2) (n := w + j)
    (hs.zpow (-j))
  rw [mul_one, neg_add_cancel_comm_assoc] at this
  rw [hrestrict, this, isPure_pow_iff two_ne_zero hq]

end IsSl2Triple
