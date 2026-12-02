/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Periodic
public import TauCeti.LowDimTopology.Heegaard.Winding

/-!
# Admissibility of bordered Heegaard diagrams by winding

Lipshitz, Ozsváth and Thurston make a bordered Heegaard diagram admissible or provincially
admissible by isotopy, following the winding argument of Ozsváth and Szabó for closed diagrams:
an `α`-curve `c` is isotoped `N` times around a curve dual to it, away from the boundary. The
periodic domains of the wound diagram correspond to those of the original one, and in the winding
region along the dual curve a periodic domain `P` has regions with multiplicities
`p_c(P) + N a_c(P)` on one side and `q_c(P) - N a_c(P)` on the other, where `a_c(P)` is the
multiplicity of `c` in the boundary of `P`. Once the `a_c` detect the periodic domains, for large
`N` every nonzero periodic domain of the wound diagram has a positive and a negative coefficient
(`TauCeti.exists_forall_nonneg_eq_zero_of_winding`, with a single `N₀` for all `N ≥ N₀`).

This file applies that estimate to bordered diagrams. For admissibility the coordinates are the
multiplicities of all the `α`-curves, arcs and circles, which detect the periodic domains when
`Σ - β` is connected
(`TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_periodicAlphaMultiplicity_eq_zero`).
For provincial admissibility the multiplicities of the `α`-circles suffice
(`TauCeti.BorderedHeegaardRegionSystem.eq_zero_of_provincialAlphaMultiplicity_eq_zero`), so it is
enough to wind the `α`-circles: the `α`-arcs need not be wound.

As in `TauCeti.LowDimTopology.Heegaard.Winding`, the lattice `L` stands for the periodic domains of
the original diagram, transported to the wound diagram by an additive map `e : L →+ (Region → ℤ)`
onto the (provincial) periodic domains of the wound region system; the winding regions and the
transport are hypotheses. Constructing the wound diagram of an actual bordered Heegaard diagram is
a separate geometric step.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `exists_forall_admissible_of_winding` and `exists_forall_provinciallyAdmissible_of_winding`:
  sufficiently wound bordered region systems are admissible, respectively provincially admissible,
  for any detecting coordinates on a lattice `L`.
* `exists_forall_admissible_of_winding_alphaCurve`: winding along curves dual to all the
  `α`-curves of a bordered diagram with `Σ - β` connected gives admissible diagrams.
* `exists_forall_provinciallyAdmissible_of_winding_alphaCircle`: winding along curves dual to the
  `α`-circles alone gives provincially admissible diagrams.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §4.4:
  admissibility and provincial admissibility of bordered Heegaard diagrams, and their
  achievement by isotopy.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5, Lemma 5.2 (weakly admissible
  diagrams by winding).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {L ι : Type*} [AddCommGroup L] [Finite ι]

/-- **Admissibility by winding.** Let the coordinates `aᵢ` detect the elements of `L`. Then there is
`N₀` such that, for every `N ≥ N₀`, a bordered region system is admissible as soon as an additive
map `e : L →+ (Region → ℤ)` reaches all its periodic domains and, for each `i`, there are regions
on which `e P` has multiplicities `p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`. -/
theorem exists_forall_admissible_of_winding {a : ι → L →+ ℤ}
    (ha : ∀ P, (∀ i, a i P = 0) → P = 0) (p q : ι → L →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v}
      {Point : Type w} {Region : Type r}
      (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
      (e : L →+ (Region → ℤ)), (∀ D ∈ H.periodicDomains, ∃ P, e P = D) →
      (∀ i, ∃ r, ∀ P, e P r = p i P + N * a i P) →
      (∀ i, ∃ r, ∀ P, e P r = q i P - N * a i P) → H.Admissible := by
  obtain ⟨N₀, hN₀⟩ := exists_forall_nonneg_eq_zero_of_winding ha p q
  exact ⟨N₀, fun N hN g n Arc AlphaCircle Point Region H e he hp hq =>
    H.admissible_iff.mpr (hN₀ N hN H.periodicDomains e he hp hq)⟩

/-- **Provincial admissibility by winding.** Let the coordinates `aᵢ` detect the elements of `L`.
Then there is `N₀` such that, for every `N ≥ N₀`, a bordered region system is provincially
admissible as soon as an additive map `e : L →+ (Region → ℤ)` reaches all its provincial periodic
domains and, for each `i`, there are regions on which `e P` has multiplicities
`p_i(P) + N aᵢ(P)` and `q_i(P) - N aᵢ(P)`. -/
theorem exists_forall_provinciallyAdmissible_of_winding {a : ι → L →+ ℤ}
    (ha : ∀ P, (∀ i, a i P = 0) → P = 0) (p q : ι → L →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v}
      {Point : Type w} {Region : Type r}
      (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
      (e : L →+ (Region → ℤ)), (∀ D ∈ H.provincialPeriodicDomains, ∃ P, e P = D) →
      (∀ i, ∃ r, ∀ P, e P r = p i P + N * a i P) →
      (∀ i, ∃ r, ∀ P, e P r = q i P - N * a i P) → H.ProvinciallyAdmissible := by
  obtain ⟨N₀, hN₀⟩ := exists_forall_nonneg_eq_zero_of_winding ha p q
  exact ⟨N₀, fun N hN g n Arc AlphaCircle Point Region H e he hp hq =>
    H.provinciallyAdmissible_iff.mpr (hN₀ N hN H.provincialPeriodicDomains e he hp hq)⟩

variable {g₀ n₀ : ℕ} {Arc₀ AlphaCircle₀ Point₀ Region₀ : Type*}
  {H₀ : BorderedHeegaardRegionSystem g₀ n₀ Arc₀ AlphaCircle₀ Point₀ Region₀}
  {s : AlphaCircle₀ → Point₀}

/-- **Admissibility by winding along all the `α`-curves.** Let `H₀` be a bordered region system in
which `Σ - β` is connected, with a point `s c` on each `α`-circle `c`. Then there is `N₀` such
that, for every `N ≥ N₀`, a bordered region system `H` is admissible as soon as an additive map
`e` from the periodic domains of `H₀` reaches all the periodic domains of `H` and, for each
`α`-curve `c` of `H₀`, there are regions on which `e P` has multiplicities `p_c(P) + N a_c(P)` and
`q_c(P) - N a_c(P)`, where `a_c(P)` is the multiplicity of `c` in the boundary of `P`. -/
theorem exists_forall_admissible_of_winding_alphaCurve [Finite Arc₀] [Finite AlphaCircle₀]
    (hconn : ∀ r, H₀.SameBetaComponent r (H₀.borderRegion 0))
    (hs : ∀ c, H₀.alpha (s c) = .inr c) (p q : Arc₀ ⊕ AlphaCircle₀ → H₀.periodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v}
      {Point : Type w} {Region : Type r}
      (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
      (e : H₀.periodicDomains →+ (Region → ℤ)), (∀ D ∈ H.periodicDomains, ∃ P, e P = D) →
      (∀ c, ∃ r, ∀ P, e P r = p c P + N * H₀.periodicAlphaMultiplicity s c P) →
      (∀ c, ∃ r, ∀ P, e P r = q c P - N * H₀.periodicAlphaMultiplicity s c P) →
      H.Admissible :=
  exists_forall_admissible_of_winding (eq_zero_of_periodicAlphaMultiplicity_eq_zero hconn hs) p q

/-- **Provincial admissibility by winding along the `α`-circles.** Let `H₀` be a bordered region
system in which `Σ - β` is connected, with a point `s c` on each `α`-circle `c`. Then there is `N₀`
such that, for every `N ≥ N₀`, a bordered region system `H` is provincially admissible as soon as an
additive map `e` from the provincial periodic domains of `H₀` reaches all the provincial periodic
domains of `H` and, for each `α`-circle `c` of `H₀`, there are regions on which `e P` has
multiplicities `p_c(P) + N a_c(P)` and `q_c(P) - N a_c(P)`, where `a_c(P)` is the multiplicity of
`c` in the boundary of `P`. No winding along the `α`-arcs is needed. -/
theorem exists_forall_provinciallyAdmissible_of_winding_alphaCircle [Finite AlphaCircle₀]
    (hconn : ∀ r, H₀.SameBetaComponent r (H₀.borderRegion 0))
    (hs : ∀ c, H₀.alpha (s c) = .inr c) (p q : AlphaCircle₀ → H₀.provincialPeriodicDomains →+ ℤ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v}
      {Point : Type w} {Region : Type r}
      (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
      (e : H₀.provincialPeriodicDomains →+ (Region → ℤ)),
      (∀ D ∈ H.provincialPeriodicDomains, ∃ P, e P = D) →
      (∀ c, ∃ r, ∀ P, e P r = p c P + N * H₀.provincialAlphaMultiplicity s c P) →
      (∀ c, ∃ r, ∀ P, e P r = q c P - N * H₀.provincialAlphaMultiplicity s c P) →
      H.ProvinciallyAdmissible :=
  exists_forall_provinciallyAdmissible_of_winding
    (eq_zero_of_provincialAlphaMultiplicity_eq_zero hconn hs) p q

end BorderedHeegaardRegionSystem

end TauCeti
