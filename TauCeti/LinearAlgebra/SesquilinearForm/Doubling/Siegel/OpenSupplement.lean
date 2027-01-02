/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Iwasawa
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Lattice.Bezout
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Valuation.Integral.Basic
import TauCeti.RingTheory.Valuation.Integral.ReducedArtinian
import TauCeti.Topology.Algebra.Algebra.IsIntegral
import TauCeti.Topology.Algebra.Module.FullLattice

/-!
# An open supplement of the Siegel parabolic

Let `F` be a topological field with an open valuation subring `O`, such as a non-archimedean local
field, `E / F` a quadratic étale algebra with involution, that is, a quadratic field extension or
`F × F`, in which `2` is invertible, and `V ≠ 0` a signed hermitian space over `E`. This file
constructs an open subgroup `K` of the similitude group `GU(W)` of `W = V ⊕ (-V)` with
`GU(W) = P K`, for the Siegel parabolic `P`, such that the absolute values `|ν|` of the multiplier
and `|det Δ|_E` of the determinant on the diagonal are trivial on `P ∩ K`: the stabilizer `K` of the
lattice `Λ(L)` of `W` attached to a lattice `L` of `V` over the integral closure `𝒪_E` of `O` in `E`
(`TauCeti.SignedHermitianSpace.siegelLatticeStabilizer`).

The equality `GU(W) = P K` is the Iwasawa decomposition
(`TauCeti.SignedHermitianSpace.siegelParabolic_mul_siegelLatticeStabilizer_eq_univ`). It applies
because `𝒪_E` is a Bézout ring with total ring of fractions `E`. The residue characteristic of `O`
may be `2`, and `E` may be ramified.

## Main results

* `TauCeti.SignedHermitianSpace.isOpen_siegelLatticeStabilizer`: the stabilizer of `Λ(L)` is open in
  `GU(W)`, when `L` is a free full lattice whose coefficient ring is open in `E`.
* `TauCeti.SignedHermitianSpace.exists_isOpen_siegelParabolic_mul_eq_univ`: there is an open
  subgroup `K` with `GU(W) = P K` on which `|ν|` is trivial, and with `|det Δ|_E` trivial on
  `P ∩ K`, for every multiplicative `v = |·|` on `F` bounded by `1` on `O`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.2.
* [J. Tits, *Reductive groups over local fields*], §3.3.2.
-/

public section

open Module
open scoped NNReal Pointwise

namespace TauCeti.SignedHermitianSpace

/-! ### The stabilizer of the lattice is open -/

section Open

variable {R F E V : Type*} [CommRing R] [Monoid F] [CommRing E] [DistribMulAction F E]
  [Algebra R E] [IsFractionRing R E] [Invertible (2 : E)] [AddCommGroup V] [Module E V]
  [Module R V] [IsScalarTower R E V] {σ : E →+* E} [RingHomInvPair σ σ] {ε : ℤˣ}
  {H : SignedHermitianSpace E V σ ε}
  [TopologicalSpace E] [IsSemitopologicalRing E] [TopologicalSpace F]

/-- **The stabilizer of `Λ(L)` is open** in the similitude group of `V ⊕ (-V)`, for a free full
lattice `L` of `V` over a ring `R` whose image in `E` is open. -/
theorem isOpen_siegelLatticeStabilizer (hR : IsOpen (Set.range (algebraMap R E)))
    (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)) (L : Submodule R V)
    [L.IsFullLattice E] [Module.Free R L] :
    IsOpen (H.siegelLatticeStabilizer hσ L F : Set (H.form.doubled.similitudeGroup F)) := by
  have := isFullLattice_siegelLattice (H := H) hσ L
  have h := Submodule.IsFullLattice.isOpen_stabilizer_of_isOpen_range_algebraMap
    (H.siegelLattice hσ L) hR
  rw [siegelLatticeStabilizer_eq_comap, Subgroup.coe_comap]
  exact h.preimage <| (continuous_fst.comp continuous_subtypeVal).congr fun g ↦
    (H.form.doubled.similitudeToLinearEquiv_apply F g).symm

end Open

/-! ### The supplement -/

section Quadratic

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module.Free E V]
  [Module.Finite E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)
  [TopologicalSpace F] [IsTopologicalRing F]
  [TopologicalSpace E] [IsModuleTopology F E]

/-- **An open supplement of the Siegel parabolic.** Let `O` be an open valuation subring of `F`, for
instance the ring of integers of a non-archimedean local field, `E / F` a quadratic étale algebra
in which `2` is invertible, and `V ≠ 0`. The similitude group `GU(W)` of `W = V ⊕ (-V)` has an open
subgroup `K` with `GU(W) = P K` for the Siegel parabolic `P`, such that for every multiplicative
`v = |·| : F → ℝ≥0` bounded by `1` on `O` the multipliers of the elements of `K` satisfy `|ν| = 1`
and the elements of `P ∩ K` satisfy `|det Δ|_E = 1`. -/
theorem exists_isOpen_siegelParabolic_mul_eq_univ [Nontrivial V]
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (O : ValuationSubring F) (hO : IsOpen (O : Set F)) :
    ∃ K : Subgroup (H.form.doubled.similitudeGroup F),
      IsOpen (K : Set (H.form.doubled.similitudeGroup F)) ∧
      ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
        (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ ∧
      ∀ v : F →*₀ ℝ≥0, (∀ x ∈ O, v x ≤ 1) →
        (∀ g ∈ K, v ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1) ∧
        ∀ p : H.form.siegelParabolic F, Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
          v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1 := by
  have := Module.nontrivial E V
  have : Invertible (2 : F) := invertibleOfNonzero fun h2 ↦
    (isUnit_of_invertible (2 : E)).ne_zero <| by
      rw [← map_ofNat (algebraMap F E) 2, h2, map_zero]
  have := isQuadraticExtension_of_mem_skewAdjoint hfix ht
  have : Module.Finite F E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  have := IsModuleTopology.isTopologicalRing F E
  have := isReduced_of_mem_skewAdjoint hfix ht
  have := isFractionRing_integralClosure O F E
  have hR : IsOpen (Set.range (algebraMap (integralClosure O E) E)) :=
    (Subtype.range_coe (s := (integralClosure O E : Set E))).symm ▸
      (nonZeroDivisors O).isOpen_integralClosure (A := F)
        ((Subtype.range_coe (s := (O : Set F))).symm ▸ hO) E
  -- the lattice spanned by a basis of `V` over the integral closure of `O` in `E`
  let L : Submodule (integralClosure O E) V :=
    Submodule.span _ (Set.range (Module.Free.chooseBasis E V))
  have : L.IsFullLattice E := (Module.Free.chooseBasis E V).isFullLattice_span_range
  have := Submodule.IsFullLattice.free_of_isBezout E L
  -- the involution of `E` fixes `O`, so it preserves the integral closure
  let : StarRing O := starRingOfComm
  have : StarModule O E := ⟨fun r x ↦
    (star_smul (r : F) x).trans (congrArg (· • star x) (star_trivial (r : F)))⟩
  have hσ (r : integralClosure O E) : starRingEnd E (algebraMap _ E r) ∈
      (1 : Submodule (integralClosure O E) E) :=
    Submodule.mem_one.2 ⟨⟨_, r.property.star⟩, rfl⟩
  refine ⟨H.siegelLatticeStabilizer hσ L F,
    isOpen_siegelLatticeStabilizer hR hσ L,
    siegelParabolic_mul_siegelLatticeStabilizer_eq_univ hσ L,
    fun v hv ↦ ⟨fun g hg ↦ ?_, fun p hp ↦ ?_⟩⟩
  · -- the multipliers of `g` and `g⁻¹` are integral
    have key {g} (hg : g ∈ H.siegelLatticeStabilizer hσ L F) : IsIntegral O
        (algebraMap F E ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F)) := by
      obtain ⟨u, hu⟩ := exists_units_algebraMap_eq_multiplier hg
      exact hu ▸ (u : integralClosure O E).property
    exact O.map_eq_one_of_isIntegral_algebraMap hv (Units.mul_inv _) (key hg) (key (inv_mem hg))
  · -- and so are the norms of the determinant of `Δ(p)`, a unit `u`, and of its inverse
    obtain ⟨u, hu⟩ := exists_units_algebraMap_eq_det_siegelDiagHom hp
    have key (r : integralClosure O E) :
        IsIntegral O (algebraMap F E (Algebra.norm F (algebraMap _ E r))) := by
      rw [algebraMap_norm_eq_star_mul_self hfix ht]
      exact r.property.star.mul r.property
    rw [← hu]
    exact O.map_eq_one_of_isIntegral_algebraMap hv
      (by rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]) (key u)
      (key (u⁻¹ : (integralClosure O E)ˣ))

end Quadratic

end TauCeti.SignedHermitianSpace
