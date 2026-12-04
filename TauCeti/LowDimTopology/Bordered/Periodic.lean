/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LowDimTopology.Bordered.Domain
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The `α`-multiplicities detect the periodic domains of a bordered Heegaard diagram

Let `H` be a bordered Heegaard diagram of Lipshitz, Ozsváth and Thurston: a surface `Σ` with one
boundary circle, `α`-arcs with their ends on `∂Σ`, `α`-circles and `β`-circles, and a basepoint on
`∂Σ`. The boundary of a periodic domain `P` is a combination of whole `α`-arcs, `α`-circles and
`β`-circles, together with a part along `∂Σ`. This file shows that the multiplicities `a_c(P)` of
the `α`-curves `c` in that boundary determine `P`, as soon as `Σ - β` is connected, as it is in
every bordered Heegaard diagram: if they all vanish, then `P` has no `α`-boundary, so it is
constant on `Σ - β` (`TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_alphaBoundary_eq_zero`), and
it vanishes at the basepoint.

For a provincial periodic domain the multiplicities of the `α`-arcs vanish already: the
multiplicity of an arc is the border class at its initial end
(`TauCeti.BorderedHeegaardRegionSystem.alphaMultiplicity_inl`). So the multiplicities of the
`α`-circles alone detect the provincial periodic domains
(`TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_alphaMultiplicity_inr_eq_zero`). The periodic
domains form a lattice of rank at most the number of `α`-curves, and the provincial ones a lattice
of rank at most the number of `α`-circles.

These are the detection hypotheses of the admissibility criteria by winding: crossing an `α`-curve
`c` changes the multiplicity of `P` by `a_c(P)`, so winding along curves dual to the `α`-circles
makes a diagram provincially admissible, and winding along curves dual to all the `α`-curves makes
it admissible (`TauCeti.LowDimTopology.Bordered.Winding`).

The `α`-part of the boundary of a domain is recorded on the `α`-segments, indexed by their
starting nodes. On a periodic domain it is constant along each `α`-curve. Each `α`-arc `a` has the
node `Sum.inr a` at the boundary, at which its multiplicity is read off; for the `α`-circles we
choose a point `s c` on each `α`-circle `c`, such as the points of a generator.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.SameBetaComponent`: two regions lie in the same component
  of `Σ - β`.
* `TauCeti.BorderedHeegaardRegionSystem.alphaMultiplicity`: the multiplicities `a_c(D)` of the
  `α`-curves in the boundary of a domain.
* `TauCeti.BorderedHeegaardRegionSystem.periodicAlphaMultiplicity`,
  `TauCeti.BorderedHeegaardRegionSystem.provincialAlphaMultiplicity`: the multiplicities of the
  `α`-curves as coordinates on the periodic domains, and those of the `α`-circles as coordinates on
  the provincial periodic domains.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_alphaBoundary_eq_zero`: when `Σ - β` is
  connected, a domain with no `α`-boundary and multiplicity zero at the basepoint vanishes.
* `TauCeti.BorderedHeegaardRegionSystem.alphaBoundary_eq_alphaMultiplicity_alphaCurve`: the
  `α`-boundary of a periodic domain is `∑ a_c(P) c`.
* `TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_alphaMultiplicity_eq_zero` and
  `TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_periodicAlphaMultiplicity_eq_zero`: the
  multiplicities of the `α`-curves detect the periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_alphaMultiplicity_inr_eq_zero` and
  `TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_provincialAlphaMultiplicity_eq_zero`: the
  multiplicities of the `α`-circles detect the provincial periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.finrank_periodicDomains_le` and
  `TauCeti.BorderedHeegaardRegionSystem.finrank_provincialPeriodicDomains_le`: the rank bounds.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4:
  bordered Heegaard diagrams, in which `Σ - β` is connected, their periodic and provincial periodic
  domains, and admissibility by isotopy.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5, for the closed-diagram argument,
  formalized in `TauCeti.LowDimTopology.Heegaard.Periodic.Lattice`, which this file adapts. The
  components of `Σ - β` adapt `TauCeti.LowDimTopology.Heegaard.BetaComponent`.
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

/-! ### The components of `Σ - β` -/

section BetaComponent

/-- Two regions lie in the same component of `Σ - β`: they are joined by a chain of regions,
consecutive ones on the two sides of an `α`-segment, on an `α`-arc or on an `α`-circle. -/
def SameBetaComponent (r r' : Region) : Prop :=
  Relation.EqvGen (fun a b => ∃ v, H.alphaLeft v = a ∧ H.alphaRight v = b) r r'

/-- Two regions lie in the same component of `Σ - β` when they are related by the equivalence
relation generated by the two sides of the `α`-segments. -/
theorem sameBetaComponent_iff {r r' : Region} :
    H.SameBetaComponent r r' ↔
      Relation.EqvGen (fun a b => ∃ v, H.alphaLeft v = a ∧ H.alphaRight v = b) r r' :=
  Iff.rfl

/-- The two sides of an `α`-segment lie in the same component of `Σ - β`. -/
theorem sameBetaComponent_alphaLeft_alphaRight (v : Point ⊕ Arc) :
    H.SameBetaComponent (H.alphaLeft v) (H.alphaRight v) :=
  Relation.EqvGen.rel _ _ ⟨v, rfl, rfl⟩

variable {H}

/-- **Elimination principle for components of `Σ - β`.** A function of the regions taking the same
value on the two sides of every `α`-segment takes the same value on two regions of a common
component. -/
theorem SameBetaComponent.apply_eq {α : Sort*} {f : Region → α}
    (hf : ∀ v, f (H.alphaLeft v) = f (H.alphaRight v)) {r r' : Region}
    (h : H.SameBetaComponent r r') : f r = f r' :=
  Relation.eqvGen_le (r' := InvImage Eq f) (fun _ _ ⟨v, ha, hb⟩ => ha ▸ hb ▸ hf v) r r' h

@[refl]
theorem SameBetaComponent.refl (r : Region) : H.SameBetaComponent r r :=
  Relation.EqvGen.refl r

@[symm]
theorem SameBetaComponent.symm {r r' : Region} (h : H.SameBetaComponent r r') :
    H.SameBetaComponent r' r :=
  Relation.EqvGen.symm r r' h

@[trans]
theorem SameBetaComponent.trans {r r' r'' : Region} (h : H.SameBetaComponent r r')
    (h' : H.SameBetaComponent r' r'') : H.SameBetaComponent r r'' :=
  Relation.EqvGen.trans r r' r'' h h'

/-- **A domain without `α`-boundary vanishes.** When `Σ - β` is connected, a domain with no
`α`-boundary and multiplicity zero at the region of the basepoint is zero: it is constant on
`Σ - β`. -/
theorem eq_zero_of_alphaBoundary_eq_zero
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0)) {D : Region → ℤ}
    (h₀ : D (H.borderRegion 0) = 0) (hD : H.alphaBoundary D = 0) : D = 0 := by
  funext r
  rw [Pi.zero_apply, ← h₀]
  exact (hconn r).apply_eq fun v => sub_eq_zero.mp (by simpa using congrFun hD v)

end BetaComponent

/-! ### The multiplicities of the `α`-curves -/

section Multiplicity

/-- The multiplicities of the `α`-curves in the boundary of a domain: for an `α`-arc `a`, the
coefficient of the `α`-part of the boundary on its initial segment, and for an `α`-circle `c`, the
coefficient on the segment starting at the chosen point `s c`. When `s c` lies on `c` for each `c`
and `P` is a periodic domain, these are the multiplicities `a_c(P)` of the `α`-curves in the
boundary of `P`
(`TauCeti.BorderedHeegaardRegionSystem.alphaBoundary_eq_alphaMultiplicity_alphaCurve`). -/
def alphaMultiplicity (s : AlphaCircle → Point) : (Region → ℤ) →+ (Arc ⊕ AlphaCircle → ℤ) where
  toFun D := Sum.elim (fun a => H.alphaBoundary D (.inr a)) fun c => H.alphaBoundary D (.inl (s c))
  map_zero' := by ext (a | c) <;> simp
  map_add' D E := by ext (a | c) <;> simp only [map_add, Pi.add_apply, Sum.elim_inl, Sum.elim_inr]

variable {H} {s : AlphaCircle → Point}

/-- The multiplicity of an `α`-arc in the boundary of a domain is its border class at the initial
end of the arc. -/
@[simp]
theorem alphaMultiplicity_inl (D : Region → ℤ) (a : Arc) :
    H.alphaMultiplicity s D (.inl a) = H.borderClass D (H.arcEnd (.inl a)) :=
  (H.borderClass_arcEnd_inl D a).symm

@[simp]
theorem alphaMultiplicity_inr (D : Region → ℤ) (c : AlphaCircle) :
    H.alphaMultiplicity s D (.inr c) = H.alphaBoundary D (.inl (s c)) :=
  (rfl)

/-- **The `α`-boundary of a periodic domain is a combination of whole `α`-curves.** Its coefficient
on each `α`-segment is the multiplicity of the `α`-curve containing the segment, read off at the
initial segment of an arc and at the chosen point `s c ∈ c` of an `α`-circle. -/
theorem alphaBoundary_eq_alphaMultiplicity_alphaCurve (hs : ∀ c, H.alpha (s c) = .inr c)
    {P : Region → ℤ} (hP : P ∈ H.periodicDomains) (v : Point ⊕ Arc) :
    H.alphaBoundary P v = H.alphaMultiplicity s P (H.alphaCurve v) := by
  obtain ⟨a, ha⟩ := (H.alphaArcBoundary_eq_zero_iff _).mp (H.mem_periodicDomains_iff.mp hP).2.1
  have hm : H.alphaMultiplicity s P = a := by
    ext (b | c)
    · rw [alphaMultiplicity_inl, borderClass_arcEnd_inl, ha, alphaCurve_inr]
    · rw [alphaMultiplicity_inr, ha, alphaCurve_inl, hs]
  rw [hm, ha]

/-- **The multiplicities of the `α`-curves detect the periodic domains.** When `Σ - β` is connected
and `s c` lies on `c` for each `α`-circle `c`, a periodic domain in whose boundary every `α`-curve
has multiplicity zero vanishes. -/
theorem eq_zero_of_alphaMultiplicity_eq_zero
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0)) (hs : ∀ c, H.alpha (s c) = .inr c)
    {P : Region → ℤ} (hP : P ∈ H.periodicDomains) (h : H.alphaMultiplicity s P = 0) : P = 0 :=
  eq_zero_of_alphaBoundary_eq_zero hconn (H.mem_periodicDomains_iff.mp hP).1 <| funext fun v => by
    rw [alphaBoundary_eq_alphaMultiplicity_alphaCurve hs hP, h, Pi.zero_apply, Pi.zero_apply]

/-- **The multiplicities of the `α`-circles detect the provincial periodic domains.** When `Σ - β`
is connected and `s c` lies on `c` for each `α`-circle `c`, a provincial periodic domain in whose
boundary every `α`-circle has multiplicity zero vanishes: its `α`-arcs have multiplicity zero
anyway. -/
theorem eq_zero_of_alphaMultiplicity_inr_eq_zero
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0)) (hs : ∀ c, H.alpha (s c) = .inr c)
    {P : Region → ℤ} (hP : P ∈ H.provincialPeriodicDomains)
    (h : ∀ c, H.alphaMultiplicity s P (.inr c) = 0) : P = 0 :=
  eq_zero_of_alphaMultiplicity_eq_zero hconn hs (H.provincialPeriodicDomains_le_periodicDomains hP)
    (funext fun c => by
      rcases c with a | c
      exacts [H.alphaBoundary_eq_zero_of_mem_provincialPeriodicDomains hP (H.alphaCurve_inr a),
        h c])

end Multiplicity

/-! ### The lattices of periodic domains -/

section Lattice

variable {H}

variable (H) in
/-- The multiplicity of the `α`-curve `c` in the boundary of a periodic domain `P`, as an additive
map on the periodic domains: the coefficient of the `α`-part of the boundary on the initial segment
of an `α`-arc, and at the chosen point `s c` of an `α`-circle. This is `a_c(P)` when `s c` lies on
`c` for each `α`-circle `c`. These are the coordinates of the admissibility criterion by
winding of `TauCeti.LowDimTopology.Bordered.Winding`, for the lattice of periodic domains. -/
def periodicAlphaMultiplicity (s : AlphaCircle → Point) (c : Arc ⊕ AlphaCircle) :
    H.periodicDomains →+ ℤ :=
  (Pi.evalAddMonoidHom _ c).comp ((H.alphaMultiplicity s).comp H.periodicDomains.subtype)

@[simp]
theorem periodicAlphaMultiplicity_apply (s : AlphaCircle → Point) (c : Arc ⊕ AlphaCircle)
    (P : H.periodicDomains) :
    H.periodicAlphaMultiplicity s c P = H.alphaMultiplicity s (P : Region → ℤ) c :=
  (rfl)

variable (H) in
/-- The coefficient of the `α`-part of the boundary of a provincial periodic domain `P` on the
segment starting at the chosen point `s c`, as an additive map on the provincial periodic domains.
This is the multiplicity `a_c(P)` of the `α`-circle `c` when `s c` lies on `c`. These are the
coordinates of the provincial admissibility criterion by winding of
`TauCeti.LowDimTopology.Bordered.Winding`. -/
def provincialAlphaMultiplicity (s : AlphaCircle → Point) (c : AlphaCircle) :
    H.provincialPeriodicDomains →+ ℤ :=
  (Pi.evalAddMonoidHom _ (.inr c)).comp
    ((H.alphaMultiplicity s).comp H.provincialPeriodicDomains.subtype)

@[simp]
theorem provincialAlphaMultiplicity_apply (s : AlphaCircle → Point) (c : AlphaCircle)
    (P : H.provincialPeriodicDomains) :
    H.provincialAlphaMultiplicity s c P = H.alphaMultiplicity s (P : Region → ℤ) (.inr c) :=
  (rfl)

variable {s : AlphaCircle → Point}

/-- **The multiplicities of the `α`-curves are coordinates detecting the periodic domains**, when
`Σ - β` is connected and `s c` lies on `c` for each `α`-circle `c`. -/
theorem eq_zero_of_periodicAlphaMultiplicity_eq_zero
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0)) (hs : ∀ c, H.alpha (s c) = .inr c)
    (P : H.periodicDomains) (h : ∀ c, H.periodicAlphaMultiplicity s c P = 0) : P = 0 :=
  Subtype.ext <| eq_zero_of_alphaMultiplicity_eq_zero hconn hs P.property (funext h)

/-- **The multiplicities of the `α`-circles are coordinates detecting the provincial periodic
domains**, when `Σ - β` is connected and `s c` lies on `c` for each `α`-circle `c`. -/
theorem eq_zero_of_provincialAlphaMultiplicity_eq_zero
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0)) (hs : ∀ c, H.alpha (s c) = .inr c)
    (P : H.provincialPeriodicDomains) (h : ∀ c, H.provincialAlphaMultiplicity s c P = 0) :
    P = 0 :=
  Subtype.ext <| eq_zero_of_alphaMultiplicity_inr_eq_zero hconn hs P.property h

/-- **The periodic domains form a lattice of rank at most the number of `α`-curves**, when `Σ - β`
is connected and every `α`-circle meets the `β`-circles, as it does when the diagram has a
generator. -/
theorem finrank_periodicDomains_le [Fintype Arc] [Fintype AlphaCircle]
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0)) (hs : ∀ c, H.alpha (s c) = .inr c) :
    Module.finrank ℤ H.periodicDomains ≤ Fintype.card Arc + Fintype.card AlphaCircle := by
  have hinj : Function.Injective ((H.alphaMultiplicity s).comp H.periodicDomains.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun P hP =>
      Subtype.ext (eq_zero_of_alphaMultiplicity_eq_zero hconn hs P.property hP)
  simpa using LinearMap.finrank_le_finrank_of_injective
    (f := ((H.alphaMultiplicity s).comp H.periodicDomains.subtype).toIntLinearMap) hinj

/-- **The provincial periodic domains form a lattice of rank at most the number of
`α`-circles**, when `Σ - β` is connected and every `α`-circle meets the `β`-circles. -/
theorem finrank_provincialPeriodicDomains_le [Fintype AlphaCircle]
    (hconn : ∀ r, H.SameBetaComponent r (H.borderRegion 0)) (hs : ∀ c, H.alpha (s c) = .inr c) :
    Module.finrank ℤ H.provincialPeriodicDomains ≤ Fintype.card AlphaCircle := by
  let f : H.provincialPeriodicDomains →+ (AlphaCircle → ℤ) :=
    AddMonoidHom.pi fun c => H.provincialAlphaMultiplicity s c
  have hinj : Function.Injective f :=
    (injective_iff_map_eq_zero _).mpr fun P hP =>
      eq_zero_of_provincialAlphaMultiplicity_eq_zero hconn hs P (congrFun hP)
  simpa using LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hinj

end Lattice

end BorderedHeegaardRegionSystem

end TauCeti
