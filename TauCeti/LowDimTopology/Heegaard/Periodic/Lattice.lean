/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LowDimTopology.Heegaard.BetaComponent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The `α`-multiplicities detect the periodic domains

Let `(Σ, α, β, z₁, …, z_b)` be a pointed Heegaard diagram in which every component of `Σ - β`
contains a basepoint, as in every balanced diagram of a closed `3`-manifold. The boundary of a
periodic domain `P` is a combination `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` of whole attaching curves. This file
shows that the `α`-multiplicities `aᵢ(P)` determine `P`: if they all vanish, then `P` has no
`α`-boundary, so it is constant on each component of `Σ - β`
(`TauCeti.HeegaardRegionSystem.eq_zero_of_alphaBoundary_eq_zero`), and it vanishes at the
basepoint of that component. So the periodic domains form a lattice of rank at most the number `n`
of `α`-curves, embedded in `ℤⁿ` by their `α`-multiplicities.

This is the detection hypothesis of the admissibility criteria by winding along curves dual to
the `α`-curves: crossing `αᵢ` changes the multiplicity of `P` by `aᵢ(P)`, and the criteria of
`TauCeti.LowDimTopology.Heegaard.Winding` and `TauCeti.LowDimTopology.Heegaard.Periodic.Norm` ask
for coordinates of the periodic domains, or a norm on them, that vanish only at `0`. The
`α`-multiplicities provide both: the coordinates `a` of the winding criteria are
`TauCeti.HeegaardRegionSystem.periodicAlphaMultiplicity`, detected by
`TauCeti.HeegaardRegionSystem.eq_zero_of_periodicAlphaMultiplicity_eq_zero`, and the norm `ν` of
the criteria of `TauCeti.LowDimTopology.Heegaard.Periodic.Norm`, including the bound
`TauCeti.HeegaardRegionSystem.exists_abs_maslovIndex_le_mul_norm` of the Maslov index, is
`TauCeti.HeegaardRegionSystem.alphaMultiplicity`, detected by
`TauCeti.HeegaardRegionSystem.eq_zero_of_alphaMultiplicity_eq_zero`.

The incidence data `TauCeti.HeegaardRegionSystem` records the `α`-boundary of a domain on the
`α`-arcs, indexed by their starting points. On a periodic domain it is constant along each
`α`-curve, so a choice `s` of one point `s i` on each `α`-curve `αᵢ`, such as the points of a
generator, reads off the multiplicities (`TauCeti.HeegaardRegionSystem.alphaMultiplicity`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.alphaMultiplicity`: the coefficients of the `α`-boundary of a
  domain at chosen points `s i`, the multiplicities `aᵢ(P)` of the `α`-curves in the boundary of a
  periodic domain `P` when `s i` lies on `αᵢ`.
* `TauCeti.HeegaardRegionSystem.periodicAlphaMultiplicity`: the multiplicity `aᵢ(P)` as an
  additive map on the periodic domains, one for each `α`-curve.

## Main results

* `TauCeti.HeegaardRegionSystem.alphaBoundary_eq_alphaMultiplicity_alpha`: the `α`-boundary of a
  periodic domain is `∑ aᵢ(P) αᵢ`.
* `TauCeti.HeegaardRegionSystem.eq_zero_of_alphaMultiplicity_eq_zero` and
  `TauCeti.HeegaardRegionSystem.eq_zero_of_periodicAlphaMultiplicity_eq_zero`: the
  `α`-multiplicities detect the periodic domains, the hypothesis of the admissibility criteria by
  winding.
* `TauCeti.HeegaardRegionSystem.finrank_periodicDomains_le`: the periodic domains form a lattice of
  rank at most `n`.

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

variable (H) in
/-- The multiplicity `aᵢ(P)` of the `α`-curve `αᵢ` in the boundary of a periodic domain `P`, as an
additive map on the periodic domains: the `i`-th coordinate of
`TauCeti.HeegaardRegionSystem.alphaMultiplicity`. These are the coordinates `a` of the
admissibility criteria by winding of `TauCeti.LowDimTopology.Heegaard.Winding`, for the lattice of
periodic domains. -/
def periodicAlphaMultiplicity (s : Fin n → Point) (i : Fin n) : H.periodicDomains →+ ℤ :=
  (Pi.evalAddMonoidHom _ i).comp ((H.alphaMultiplicity s).comp H.periodicDomains.subtype)

@[simp]
theorem periodicAlphaMultiplicity_apply (s : Fin n → Point) (i : Fin n)
    (P : H.periodicDomains) :
    H.periodicAlphaMultiplicity s i P = H.alphaBoundary (P : Region → ℤ) (s i) :=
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
have multiplicity zero in its boundary vanishes. This is the hypothesis on the norm in the
admissibility criteria of `TauCeti.LowDimTopology.Heegaard.Periodic.Norm`. -/
theorem eq_zero_of_alphaMultiplicity_eq_zero
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (hs : ∀ i, H.alpha (s i) = i)
    {P : Region → ℤ} (hP : P ∈ H.periodicDomains) (h : H.alphaMultiplicity s P = 0) : P = 0 :=
  eq_zero_of_alphaBoundary_eq_zero hcover (basepoint_eq_zero_of_mem_periodicDomains hP) <|
    funext fun p => by
      rw [alphaBoundary_eq_alphaMultiplicity_alpha hs hP, h, Pi.zero_apply, Pi.zero_apply]

/-- **The `α`-multiplicities are coordinates detecting the periodic domains.** When every
component of `Σ - β` contains a basepoint and `s i` lies on `αᵢ` for each `i`, a periodic domain
on which every coordinate `TauCeti.HeegaardRegionSystem.periodicAlphaMultiplicity` vanishes is
zero. This is the hypothesis on the winding coordinates in the admissibility criteria of
`TauCeti.LowDimTopology.Heegaard.Winding`. -/
theorem eq_zero_of_periodicAlphaMultiplicity_eq_zero
    (hcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z)) (hs : ∀ i, H.alpha (s i) = i)
    (P : H.periodicDomains) (h : ∀ i, H.periodicAlphaMultiplicity s i P = 0) : P = 0 :=
  Subtype.ext <| eq_zero_of_alphaMultiplicity_eq_zero hcover hs P.property (funext h)

/-- The `α`-multiplicities embed the periodic domains in `ℤⁿ`, when every component of `Σ - β`
contains a basepoint and `s i` lies on `αᵢ` for each `i`. -/
theorem alphaMultiplicity_comp_subtype_injective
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
    (alphaMultiplicity_comp_subtype_injective hcover hs)

end HeegaardRegionSystem

end TauCeti
