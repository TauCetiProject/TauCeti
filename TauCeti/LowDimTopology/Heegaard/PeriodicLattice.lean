/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.BetaComponent
public import TauCeti.LowDimTopology.Heegaard.PeriodicNorm

/-!
# The `α`-multiplicities detect the periodic domains

Let `(Σ, α, β, z₁, …, z_b)` be a pointed Heegaard diagram in which every component of `Σ - β`
contains a basepoint, as in every balanced diagram of a closed `3`-manifold. The boundary of a
periodic domain `P` is a combination `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` of whole attaching curves. This file
shows that the `α`-multiplicities `aᵢ(P)` determine `P`: if they all vanish, then `P` takes the
same value on the two sides of every `α`-arc, so it is constant on each component of `Σ - β`,
and it vanishes at the basepoint of that component. So the periodic domains form a lattice of rank
at most the number `n` of `α`-curves, embedded in `ℤⁿ` by their `α`-multiplicities.

This is the detection hypothesis of the admissibility criteria by winding along curves dual to
the `α`-curves: crossing `αᵢ` changes the multiplicity of `P` by `aᵢ(P)`, and the criteria of
`TauCeti.LowDimTopology.Heegaard.Winding` and `TauCeti.LowDimTopology.Heegaard.PeriodicNorm` ask
for coordinates of the periodic domains, or a norm on them, that vanish only at `0`. The
`α`-multiplicities provide both. In particular, the Maslov index of a periodic domain at a
generator, which on an actual diagram is the pairing of `c₁` of its spin^c structure with the
homology class of the domain, is bounded by a constant times the largest `α`-multiplicity.

The incidence data `TauCeti.HeegaardRegionSystem` records the `α`-boundary of a domain on the
`α`-arcs, indexed by their starting points. On a periodic domain it is constant along each
`α`-curve, so a choice `s` of one point `s i` on each `α`-curve `αᵢ`, such as the points of a
generator, reads off the multiplicities (`TauCeti.HeegaardRegionSystem.alphaMultiplicity`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.alphaMultiplicity`: the coefficients of the `α`-boundary of a
  domain at chosen points `s i`, the multiplicities `aᵢ(P)` of the `α`-curves in the boundary of a
  periodic domain `P` when `s i` lies on `αᵢ`.

## Main results

* `TauCeti.HeegaardRegionSystem.eq_zero_of_alphaBoundary_eq_zero`: a domain with no `α`-boundary
  and multiplicity zero at the basepoints vanishes, when every component of `Σ - β` contains a
  basepoint; `TauCeti.HeegaardRegionSystem.eq_zero_of_betaBoundary_eq_zero` is the same statement
  with `α` and `β` exchanged.
* `TauCeti.HeegaardRegionSystem.alphaBoundary_eq_alphaMultiplicity_alpha`: the `α`-boundary of a
  periodic domain is `∑ aᵢ(P) αᵢ`.
* `TauCeti.HeegaardRegionSystem.eq_zero_of_alphaMultiplicity_eq_zero`: the `α`-multiplicities
  detect the periodic domains, the hypothesis of the admissibility criteria by winding.
* `TauCeti.HeegaardRegionSystem.finrank_periodicDomains_le`: the periodic domains form a lattice of
  rank at most `n`.
* `TauCeti.HeegaardRegionSystem.exists_abs_maslovIndex_le_mul_norm_alphaMultiplicity`: the Maslov
  indices of periodic domains are bounded by a constant times their largest `α`-multiplicity.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (periodic domains) and §5,
  Lemmas 5.2 and 5.4 (admissibility by winding along curves dual to the `α`-curves).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {n : ℕ} {Point Region Basepoint : Type*}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Detection

/-- **A domain without `α`-boundary vanishes.** When every component of `Σ - β` contains a
basepoint, a domain with no `α`-boundary and multiplicity zero at the basepoints is zero: it is
constant on each component of `Σ - β`. -/
theorem eq_zero_of_alphaBoundary_eq_zero
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) {D : Region → ℤ}
    (hz : ∀ z, D (H.basepoint z) = 0) (hD : H.alphaBoundary D = 0) : D = 0 := by
  funext r
  obtain ⟨z, hr⟩ := hcover r
  rw [Pi.zero_apply, ← hz z]
  exact hr.apply_eq fun p => sub_eq_zero.mp (by simpa using congrFun hD p)

/-- **A domain without `β`-boundary vanishes.** When every component of `Σ - α` contains a
basepoint, a domain with no `β`-boundary and multiplicity zero at the basepoints is zero: it is
constant on each component of `Σ - α`. -/
theorem eq_zero_of_betaBoundary_eq_zero
    (hcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) {D : Region → ℤ}
    (hz : ∀ z, D (H.basepoint z) = 0) (hD : H.betaBoundary D = 0) : D = 0 := by
  funext r
  obtain ⟨z, hr⟩ := hcover r
  rw [Pi.zero_apply, ← hz z]
  exact hr.apply_eq fun p => sub_eq_zero.mp (by simpa using congrFun hD p)

end Detection

section Multiplicity

variable (H) in
/-- The coefficients of the `α`-boundary of a domain on the `α`-arcs starting at the points
`s i`. When `s i` lies on the `α`-curve `αᵢ` and `P` is a periodic domain, this is the multiplicity
`aᵢ(P)` of `αᵢ` in the boundary `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` of `P`
(`TauCeti.HeegaardRegionSystem.alphaBoundary_eq_alphaMultiplicity_alpha`). -/
def alphaMultiplicity (s : Fin n → Point) : (Region → ℤ) →+ (Fin n → ℤ) where
  toFun D i := H.alphaBoundary D (s i)
  map_zero' := by ext; simp only [map_zero, Pi.zero_apply]
  map_add' D E := by ext; simp only [map_add, Pi.add_apply]

@[simp]
theorem alphaMultiplicity_apply (s : Fin n → Point) (D : Region → ℤ) (i : Fin n) :
    H.alphaMultiplicity s D i = H.alphaBoundary D (s i) :=
  (rfl)

variable {s : Fin n → Point}

/-- **The `α`-boundary of a periodic domain is a combination of whole `α`-curves.** Its
coefficient on each `α`-arc is the multiplicity of the `α`-curve containing the arc, read off at
the chosen points `s i ∈ αᵢ`. -/
theorem alphaBoundary_eq_alphaMultiplicity_alpha (hs : ∀ i, H.alpha (s i) = i)
    {P : Region → ℤ} (hP : P ∈ H.periodicDomains) (p : Point) :
    H.alphaBoundary P p = H.alphaMultiplicity s P (H.alpha p) := by
  obtain ⟨a, ha⟩ := (H.alphaArcBoundary_eq_zero_iff _).mp (mem_periodicDomains_iff.mp hP).2.1
  rw [alphaMultiplicity_apply, ha, ha, hs]

/-- **The `α`-multiplicities detect the periodic domains.** When every component of `Σ - β`
contains a basepoint and `s i` lies on `αᵢ` for each `i`, a periodic domain whose `α`-curves all
have multiplicity zero in its boundary vanishes. This is the hypothesis on the winding
coordinates in the admissibility criteria of `TauCeti.LowDimTopology.Heegaard.Winding`. -/
theorem eq_zero_of_alphaMultiplicity_eq_zero
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (hs : ∀ i, H.alpha (s i) = i)
    {P : Region → ℤ} (hP : P ∈ H.periodicDomains) (h : H.alphaMultiplicity s P = 0) : P = 0 :=
  eq_zero_of_alphaBoundary_eq_zero hcover (basepoint_eq_zero_of_mem_periodicDomains hP) <|
    funext fun p => by
      rw [alphaBoundary_eq_alphaMultiplicity_alpha hs hP, h, Pi.zero_apply, Pi.zero_apply]

/-- The `α`-multiplicities embed the periodic domains in `ℤⁿ`, when every component of `Σ - β`
contains a basepoint and `s i` lies on `αᵢ` for each `i`. -/
theorem injective_alphaMultiplicity_comp_subtype
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (hs : ∀ i, H.alpha (s i) = i) :
    Function.Injective ((H.alphaMultiplicity s).comp H.periodicDomains.subtype) :=
  (injective_iff_map_eq_zero _).mpr fun P hP =>
    Subtype.ext (eq_zero_of_alphaMultiplicity_eq_zero hcover hs P.property hP)

/-- **The periodic domains form a lattice of rank at most the number of `α`-curves**, when every
component of `Σ - β` contains a basepoint and every `α`-curve meets the `β`-curves, as it does
when the diagram has a generator. -/
theorem finrank_periodicDomains_le
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (hs : ∀ i, H.alpha (s i) = i) :
    Module.finrank ℤ H.periodicDomains ≤ n := by
  simpa using LinearMap.finrank_le_finrank_of_injective
    (f := ((H.alphaMultiplicity s).comp H.periodicDomains.subtype).toIntLinearMap)
    (injective_alphaMultiplicity_comp_subtype hcover hs)

/-- **The Maslov index of periodic domains is bounded by their `α`-multiplicities.** When every
component of `Σ - β` contains a basepoint and `s i` lies on `αᵢ` for each `i`, there is a constant
`C ≥ 0` with `|μ_x(P)| ≤ C * maxᵢ |aᵢ(P)|` for every periodic domain `P` and every generator `x`. On
an actual diagram `μ_x(P)` is the pairing of `c₁(s_z(x))` with the homology class of `P`, so this
bounds the Chern class pairing by the `α`-multiplicities, as the winding argument for strong
admissibility requires. -/
theorem exists_abs_maslovIndex_le_mul_norm_alphaMultiplicity [Fintype Point] [Fintype Region]
    [DecidableEq Region] (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z))
    (hs : ∀ i, H.alpha (s i) = i) (χ : Region → ℤ) :
    ∃ C, 0 ≤ C ∧ ∀ (x : H.Generator), ∀ P ∈ H.periodicDomains,
      |(H.maslovIndex χ x x P : ℝ)| ≤ C * ‖H.alphaMultiplicity s P‖ :=
  exists_abs_maslovIndex_le_mul_norm
    (fun _ hP => eq_zero_of_alphaMultiplicity_eq_zero hcover hs hP) χ

end Multiplicity

end HeegaardRegionSystem

end TauCeti
