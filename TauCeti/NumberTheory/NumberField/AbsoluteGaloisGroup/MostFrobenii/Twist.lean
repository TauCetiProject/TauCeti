/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RepresentationTheory.Character.Twist

/-!
# Twisting attached Galois representations by continuous characters

Let `ρ` be a continuous representation of a topological monoid `H` on a finite-dimensional normed
vector space `M` over a normed field `K`, attached to a system of polynomials `Q` along
`mostFrobenii F` through `j : H → G_F` (`TauCeti.ContinuousRep.IsAttached`). Twisting `ρ` by a
continuous character `χ : H →ₜ* Kˣ` scales the characteristic polynomial at each `x : H` via
`Polynomial.scaleRoots`: `(ρ.twist χ x).charpoly = (ρ x).charpoly.scaleRoots (χ x)`.

Consequently, whenever along `mostFrobenii F` we have `‖(χ x : K)‖ ≤ 1`, `(χ x : K) = z w`,
`(Q w).natDegree = finrank K M`, and `(Q w).scaleRoots (z w) = P w` for all `x` with
`j x = y.frob`, the twisted representation `ρ.twist χ` is attached to `P`
(`TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq`). When `H` is compact (for example
`H = G_F`), every continuous character into `Kˣ` automatically satisfies `‖(χ x : K)‖ = 1`, giving
the norm-free version `TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq_of_compactSpace`.

## Main results

* `Representation.isSemisimpleRepresentation_charTwist_iff`: twisting a representation by a linear
  character preserves and reflects semisimplicity.
* `TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq`: twisting an attached representation by
  a continuous character whose values at most Frobenii have norm at most `1` and match `z` produces
  a representation attached to `w ↦ (Q w).scaleRoots (z w)`.
* `TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq_of_compactSpace`: specialization for a
  compact topological monoid `H`, where the norm bound holds automatically.

## Provenance

Adapted and generalized from `New.GaloisRep.Attached.twistByChar_of_scaleRoots_eq` in
`src/Lib/GaloisRep/Main/AllRanks.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace Representation

/-- Twisting a representation by a linear character preserves and reflects semisimplicity. -/
theorem isSemisimpleRepresentation_charTwist_iff {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] (χ : G →* kˣ) (ρ : Representation k G V) :
    (charTwist χ ρ).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation :=
  (subrepresentationCharTwistOrderIso χ ρ).complementedLattice_iff

end Representation

namespace TauCeti.ContinuousRep

open GaloisRep

namespace IsAttached

variable {F H K M : Type*} [Field F] [Monoid H] [TopologicalSpace H] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M] [ContinuousSMul K M]
  {ρ : ContinuousRep H K M} {P Q : HeightOneSpectrum (𝓞 F) → K[X]}
  {z : HeightOneSpectrum (𝓞 F) → K} {j : H → Field.absoluteGaloisGroup F}

/-- If `ρ` is attached to `Q` through `j` and `χ : H →ₜ* Kˣ` is a continuous character such that,
along `mostFrobenii F` for every `x : H` with `j x = y.frob`, we have `‖(χ x : K)‖ ≤ 1`,
`(χ x : K) = z y.place`, `(Q y.place).natDegree = Module.finrank K M`, and
`(Q y.place).scaleRoots (z y.place) = P y.place`, then `ρ.twist χ` is attached to `P` through `j`.
-/
theorem twist_of_scaleRoots_eq (hρ : ρ.IsAttached Q j) (χ : H →ₜ* Kˣ)
    (hev : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      ‖(χ x : K)‖ ≤ 1 ∧ (χ x : K) = z y.place ∧
        (Q y.place).natDegree = Module.finrank K M ∧
        (Q y.place).scaleRoots (z y.place) = P y.place) :
    (ρ.twist χ).IsAttached P j := by
  obtain ⟨hρ_ss, hρ_open, hρ_approx⟩ := isAttached_iff_supNorm_le.mp hρ
  rw [isAttached_iff_supNorm_le]
  refine ⟨by
    rw [toRepresentation_twist]
    exact (Representation.isSemisimpleRepresentation_charTwist_iff (χ : H →* Kˣ)
      ρ.toRepresentation).mpr hρ_ss, hρ_open, fun η hη ↦ ?_⟩
  filter_upwards [hρ_approx η hη, hev] with y hy hye x hx
  obtain ⟨hχ_norm, hχ_val, hQ_deg, hQ_scale⟩ := hye x hx
  rw [Polynomial.supNorm_le_iff]
  intro i
  have hcoeff := Polynomial.supNorm_le_iff.mp (hy x hx) i
  rw [Polynomial.coeff_sub] at hcoeff ⊢
  rw [twist_apply_eq_smul, LinearMap.charpoly_smul_eq_scaleRoots, ← hQ_scale, ← hχ_val,
    Polynomial.coeff_scaleRoots, Polynomial.coeff_scaleRoots,
    LinearMap.charpoly_natDegree, hQ_deg, ← sub_mul, norm_mul, norm_pow]
  have hpow : ‖(χ x : K)‖ ^ (Module.finrank K M - i) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hχ_norm
  calc ‖(ρ x).charpoly.coeff i - (Q y.place).coeff i‖ * ‖(χ x : K)‖ ^ (Module.finrank K M - i)
      ≤ ‖(ρ x).charpoly.coeff i - (Q y.place).coeff i‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖(ρ x).charpoly.coeff i - (Q y.place).coeff i‖ := mul_one _
    _ ≤ η := hcoeff

/-- If `H` is compact, `ρ` is attached to `Q` through `j`, and `χ : H →ₜ* Kˣ` is a continuous
character whose values along `mostFrobenii F` match `z` with
`(Q y.place).natDegree = Module.finrank K M` and `(Q y.place).scaleRoots (z y.place) = P y.place`,
then `ρ.twist χ` is attached to `P` through `j`. -/
theorem twist_of_scaleRoots_eq_of_compactSpace [CompactSpace H] (hρ : ρ.IsAttached Q j)
    (χ : H →ₜ* Kˣ)
    (hev : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      (χ x : K) = z y.place ∧ (Q y.place).natDegree = Module.finrank K M ∧
        (Q y.place).scaleRoots (z y.place) = P y.place) :
    (ρ.twist χ).IsAttached P j :=
  hρ.twist_of_scaleRoots_eq χ <| hev.mono fun _ hy x hx ↦
    ⟨(ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace χ x).le, hy x hx⟩

end IsAttached

end TauCeti.ContinuousRep
