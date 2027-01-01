/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery
public import TauCeti.LowDimTopology.Heegaard.StableInvariant
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Qify
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# The genus-zero Heegaard diagram of the Hopf link

On the sphere `S²` let `α` be an oriented great circle, with four points `x₀`, `x₁`, `x₂`, `x₃` in
this order along it, and call the hemisphere on its left the inside. The curve `β` passes through
the same four points in the same order, crossing `α` at each of them, and runs alternately outside
and inside `α`, close to it: from `x₀` to `x₁` and from `x₂` to `x₃` outside, from `x₁` to `x₂` and
from `x₃` to `x₀` inside. So `α` and `β` cut the sphere into six disks:

* four bigons, each bounded by an arc of `α` and an arc of `β`: `B₀` inside, along the arc from
  `x₁` to `x₂`; `B₁` outside, along the arc from `x₀` to `x₁`; `B₂` inside, along the arc from `x₃`
  to `x₀`; `B₃` outside, along the arc from `x₂` to `x₃`;
* two rectangles with four corners: `R_in`, the rest of the inside, and `R_out`, the rest of the
  outside.

Placing `w₁`, `w₂`, `z₁`, `z₂` in `B₀`, `B₁`, `B₂`, `B₃` gives a four-pointed genus-zero diagram of
a two-component link, in which `w₁` and `z₁` mark the first component and `w₂` and `z₂` the second:
each of the two components of `S² - α` and of `S² - β` contains exactly one `w` and one `z` of the
same component. This is the standard genus-zero diagram of the Hopf link. The identification of the
link, like that of the region labels below with the complementary regions of the curves, is
geometric and is not formalized here; the computations below concern the recorded incidence data.

`TauCeti.HeegaardRegionSystem.hopfLink b` records this incidence data, with the points indexed by
`Fin 4`, the regions `B₀`, `B₁`, `B₂`, `B₃`, `R_in`, `R_out` by `0, …, 5 : Fin 6`, and a basepoint
`t` in the region `b t`. The link diagram is `hopfLink ![0, 1, 2, 3]`, with the basepoints
`w₁, w₂, z₁, z₂ = 0, 1, 2, 3`; the `w`'s and `z`'s of the component `q : Fin 2` are
`![{0}, {1}] q` and `![{2}, {3}] q`.

**Domains.** A domain from `x_a` to `x_c` is determined by three linear equations
(`TauCeti.HeegaardRegionSystem.isDomainBetween_hopfLink_iff`) in which only the sum of the
multiplicities of the two rectangles enters. For regions that are disks, the Maslov index is
explicit (`TauCeti.HeegaardRegionSystem.maslovIndex_hopfLink`). The nonnegative domains of Maslov
index one, the domains counted by the minus differential, are:

* the bigon `B₀` from `x₁` to `x₂`, `B₁` from `x₁` to `x₀`, `B₂` from `x₃` to `x₀` and `B₃` from
  `x₃` to `x₂`, each the only one between its two generators
  (`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_one_two` and its three companions);
* in the opposite directions, two domains each: the complements of the reversed bigon in the two
  disks bounded by `α` and by `β` that contain it, such as `B₂ + R_in` and `B₂ + R_out` from `x₂`
  to `x₁` (`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_two_one` and its three
  companions);
* nothing between generators of the same parity, whose domains have even Maslov index
  (`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_eq_empty_of_even`).

The periodic domains of the link diagram are the multiples of `R_out - R_in`
(`TauCeti.HeegaardRegionSystem.periodicDomains_hopfLink`), so it is weakly admissible
(`TauCeti.HeegaardRegionSystem.weaklyAdmissible_hopfLink`).

**Gradings.** The generators `x₀`, `x₁`, `x₂`, `x₃` have the Alexander multigradings `(0, 1)`,
`(0, 0)`, `(1, 0)`, `(1, 1)` (`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading`), the
symmetric multigradings `(±1/2, ±1/2)` of the Hopf link shifted by `(1/2, 1/2)` to make them
integers: every domain `D` from `x` to `y` has `A_q(x) - A_q(y) = n_{z_q}(D) - n_{w_q}(D)`
(`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading`), and the
periodic values vanish
(`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_hopfLink`). Relative to the `w`'s,
their Maslov gradings are `-1`, `-2`, `-1`, `0`
(`TauCeti.HeegaardRegionSystem.hopfLinkMaslovGrading_sub_hopfLinkMaslovGrading`), normalized here by
`M(x₃) = 0`; the absolute normalization is not formalized here.

**The full complex.** With one variable for each basepoint, the full multi-pointed differential is
`∂ x₁ = X_{w₂} x₀ + X_{w₁} x₂`, `∂ x₃ = X_{z₁} x₀ + X_{z₂} x₂` and `∂ x₀ = ∂ x₂ = 0`
(`TauCeti.HeegaardRegionSystem.fullCoefficient_hopfLink`): the two domains counted in each opposite
direction have the same multiplicities at the basepoints and cancel modulo two. It squares to zero
(`TauCeti.HeegaardRegionSystem.fullDifferential_hopfLink_comp_self_eq_zero`). Every counted domain
meets a basepoint, so the hat differential vanishes and `HFL̂` of the diagram has rank four
(`TauCeti.HeegaardRegionSystem.finrank_hatHomology_hopfLink`), one generator in each Alexander
multigrading, as `HFL̂` of the Hopf link does.

**The generalized Floer complexes.** For `s = (s₀, s₁)`, the generalized Floer complex `A⁻(H, s)`
of Manolescu and Ozsváth (`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential`) is the free
`𝔽₂[U₀, U₁]`-module on the four generators with differential
(`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient_hopfLink`)

`∂_s x₁ = U₁^{[s₁ ≥ 1]} x₀ + U₀^{[s₀ ≥ 1]} x₂`,  `∂_s x₃ = U₀^{[s₀ ≤ 0]} x₀ + U₁^{[s₁ ≤ 0]} x₂`,

and `∂_s x₀ = ∂_s x₂ = 0`, where `[P]` is `1` when `P` holds and `0` otherwise. In the symmetric
normalization the conditions `s_q ≥ 1` and `s_q ≤ 0` read `s_q ≥ 1/2` and `s_q ≤ -1/2`. It squares
to zero for every `s`
(`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_hopfLink_comp_self_eq_zero`). On the span
of `x₁` and `x₃` its matrix has determinant `U₁ - U₀` for every `s`, so the cycles are the chains
supported on `x₀` and `x₂`
(`TauCeti.HeegaardRegionSystem.mem_ker_linkSurgeryDifferential_hopfLink_iff`), and

`H_*(A⁻(H, s)) ≅ 𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)`

for every `s` (`TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`): a single tower,
on which the two variables act alike.
These complexes, with the inclusion and vertical maps of
`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`, are the vertices and the first maps of the
surgery hypercube of the Hopf link; their maps on homology are computed in
`TauCeti.LowDimTopology.Heegaard.HopfLink.LinkSurgery`.

As for the other differentials of `TauCeti.HeegaardRegionSystem`, the coefficients count domains
rather than holomorphic disks. In a genus-zero diagram every counted domain here is a disk with two
convex corners, so each has a unique holomorphic representative up to translation; that
identification is not formalized here. Manolescu and Ozsváth work over the power series ring; the
complexes here are the polynomial ones.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hopfLink`: the diagram, with its basepoints in given regions.
* `TauCeti.HeegaardRegionSystem.hopfLinkGenerator` and
  `TauCeti.HeegaardRegionSystem.hopfLinkGeneratorEquiv`: its four generators.
* `TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading` and
  `TauCeti.HeegaardRegionSystem.hopfLinkMaslovGrading`: their integer gradings.
* `TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`: the homology of `A⁻(H, s)`.

## Main results

* `TauCeti.HeegaardRegionSystem.isDomainBetween_hopfLink_iff`: the domains of the diagram.
* `TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_one_two` and its companions: the domains
  counted by the minus differential.
* `TauCeti.HeegaardRegionSystem.weaklyAdmissible_hopfLink`: the link diagram is weakly admissible.
* `TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading` and
  `TauCeti.HeegaardRegionSystem.hopfLinkMaslovGrading_sub_hopfLinkMaslovGrading`: the gradings.
* `TauCeti.HeegaardRegionSystem.fullCoefficient_hopfLink`: the full link Floer differential.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomology_hopfLink`: `HFL̂` has rank four.
* `TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient_hopfLink` and
  `TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_hopfLink_comp_self_eq_zero`: the
  generalized Floer complexes `A⁻(H, s)`.
* `TauCeti.HeegaardRegionSystem.mem_ker_linkSurgeryDifferential_hopfLink_iff` and
  `TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`: the homology of `A⁻(H, s)` is
  `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` for every `s`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), for multi-pointed diagrams of links,
  the Alexander multigrading and link Floer homology.
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §3.2 and §3.6, for the generalized Floer
  complexes `A⁻(H, s)` and their description by free modules.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {B : Type*}

/-- The genus-zero Heegaard diagram of the Hopf link, with a basepoint `t` in the region `b t`.
The points `x₀`, `x₁`, `x₂`, `x₃` are indexed by `Fin 4` and follow each other in this order
along both curves. The regions `0, …, 5` are the bigons `B₀`, `B₁`, `B₂`, `B₃` and the rectangles
`R_in`, `R_out`. The `α`-arc starting at `x_j` has `R_in`, `B₀`, `R_in`, `B₂` on its left and
`B₁`, `R_out`, `B₃`, `R_out` on its right, for `j = 0, 1, 2, 3`; the `β`-arc starting at `x_j` has
`B₁`, `R_in`, `B₃`, `R_in` on its left and `R_out`, `B₀`, `R_out`, `B₂` on its right. -/
def hopfLink (b : B → Fin 6) : HeegaardRegionSystem 1 (Fin 4) (Fin 6) B where
  pointFintype := inferInstance
  alpha _ := 0
  beta _ := 0
  alphaNext := finRotate 4
  alphaNext_isCycleOn i :=
    Set.eq_univ_of_forall (s := {_p : Fin 4 | (0 : Fin 1) = i}) (fun _ => Subsingleton.elim _ _) ▸
      isCycleOn_finRotate
  betaNext := finRotate 4
  betaNext_isCycleOn i :=
    Set.eq_univ_of_forall (s := {_p : Fin 4 | (0 : Fin 1) = i}) (fun _ => Subsingleton.elim _ _) ▸
      isCycleOn_finRotate
  alphaLeft := ![4, 0, 4, 2]
  alphaRight := ![1, 5, 3, 5]
  betaLeft := ![1, 4, 3, 4]
  betaRight := ![5, 0, 5, 2]
  regionNonempty := inferInstance
  crossingCompatible := by simp only [isCrossingCompatible_iff]; decide
  regionCovered r := Or.inl (by revert r; decide)
  basepoint := b

variable {b : B → Fin 6}

/-- All four intersection points lie on the unique `α`-curve. -/
@[simp]
theorem hopfLink_alpha (j : Fin 4) : (hopfLink b).alpha j = 0 :=
  (rfl)

/-- All four intersection points lie on the unique `β`-curve. -/
@[simp]
theorem hopfLink_beta (j : Fin 4) : (hopfLink b).beta j = 0 :=
  (rfl)

@[simp]
theorem hopfLink_alphaNext_apply (j : Fin 4) : (hopfLink b).alphaNext j = j + 1 :=
  finRotate_apply j

@[simp]
theorem hopfLink_betaNext_apply (j : Fin 4) : (hopfLink b).betaNext j = j + 1 :=
  finRotate_apply j

@[simp]
theorem hopfLink_alphaNext_symm_apply (j : Fin 4) : (hopfLink b).alphaNext.symm j = j - 1 := by
  rw [Equiv.symm_apply_eq, hopfLink_alphaNext_apply, sub_add_cancel]

@[simp]
theorem hopfLink_betaNext_symm_apply (j : Fin 4) : (hopfLink b).betaNext.symm j = j - 1 := by
  rw [Equiv.symm_apply_eq, hopfLink_betaNext_apply, sub_add_cancel]

@[simp]
theorem hopfLink_alphaLeft (j : Fin 4) : (hopfLink b).alphaLeft j = ![4, 0, 4, 2] j :=
  (rfl)

@[simp]
theorem hopfLink_alphaRight (j : Fin 4) : (hopfLink b).alphaRight j = ![1, 5, 3, 5] j :=
  (rfl)

@[simp]
theorem hopfLink_betaLeft (j : Fin 4) : (hopfLink b).betaLeft j = ![1, 4, 3, 4] j :=
  (rfl)

@[simp]
theorem hopfLink_betaRight (j : Fin 4) : (hopfLink b).betaRight j = ![5, 0, 5, 2] j :=
  (rfl)

@[simp]
theorem hopfLink_basepoint (t : B) : (hopfLink b).basepoint t = b t :=
  (rfl)

/-- Moving the basepoints of `hopfLink b` gives `hopfLink b'`. -/
@[simp]
theorem withBasepoints_hopfLink {B' : Type*} (b' : B' → Fin 6) :
    (hopfLink b).withBasepoints b' = hopfLink b' :=
  (rfl)

/-! ### Generators and domains -/

/-- The generator of `hopfLink b` at the intersection point `x_a`. -/
def hopfLinkGenerator (b : B → Fin 6) (a : Fin 4) : (hopfLink b).Generator :=
  (hopfLink b).generatorOf 1 (fun _ => a) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The unique point chosen by `hopfLinkGenerator b a` is `x_a`. -/
@[simp 1100]
theorem hopfLinkGenerator_point (a : Fin 4) (i : Fin 1) :
    (hopfLink b).point (hopfLinkGenerator b a) i = a := by
  simp [hopfLinkGenerator]

/-- Every generator of `hopfLink b` is the generator at its intersection point. -/
@[simp]
theorem hopfLinkGenerator_snd_zero (x : (hopfLink b).Generator) :
    hopfLinkGenerator b (x.2 0) = x :=
  HeegaardIntersectionSystem.point_injective _ (funext fun i => by simp [Subsingleton.elim i 0])

/-- The generators of `hopfLink b` correspond to the intersection points `x₀`, `x₁`, `x₂`,
`x₃`. -/
@[expose, simps apply symm_apply]
def hopfLinkGeneratorEquiv (b : B → Fin 6) : Fin 4 ≃ (hopfLink b).Generator where
  toFun := hopfLinkGenerator b
  invFun x := x.2 0
  left_inv a := by
    simpa only [HeegaardIntersectionSystem.point_apply] using hopfLinkGenerator_point (b := b) a 0
  right_inv := hopfLinkGenerator_snd_zero

/-- Generators at distinct intersection points are distinct. -/
@[simp]
theorem hopfLinkGenerator_inj {a c : Fin 4} :
    hopfLinkGenerator b a = hopfLinkGenerator b c ↔ a = c :=
  (hopfLinkGeneratorEquiv b).injective.eq_iff

/-- The generator chain of `hopfLinkGenerator b a` is supported at `x_a`. -/
@[simp 1100]
theorem generatorChain_hopfLinkGenerator (a q : Fin 4) :
    (hopfLink b).generatorChain (hopfLinkGenerator b a) q = if a = q then 1 else 0 := by
  rw [HeegaardIntersectionSystem.generatorChain_apply]
  simp [hopfLinkGenerator]

/-- The value of the `α`-boundary cycle condition of `hopfLink b` at the four points. -/
private theorem alphaArcBoundary_alphaBoundary_hopfLink (D : Fin 6 → ℤ) (q : Fin 4) :
    (hopfLink b).alphaArcBoundary ((hopfLink b).alphaBoundary D) q =
      ![D 1 + D 2 - (D 4 + D 5), D 4 + D 5 - (D 0 + D 1), D 0 + D 3 - (D 4 + D 5),
        D 4 + D 5 - (D 2 + D 3)] q := by
  fin_cases q <;> simp <;> ring

/-- The value of the `β`-boundary cycle condition of `hopfLink b` at the four points. -/
private theorem betaArcBoundary_betaBoundary_hopfLink (D : Fin 6 → ℤ) (q : Fin 4) :
    (hopfLink b).betaArcBoundary ((hopfLink b).betaBoundary D) q =
      ![D 4 + D 5 - (D 1 + D 2), D 0 + D 1 - (D 4 + D 5), D 4 + D 5 - (D 0 + D 3),
        D 2 + D 3 - (D 4 + D 5)] q := by
  fin_cases q <;> simp <;> ring

/-- A domain of `hopfLink b` joins `x_a` to `x_c` exactly when its multiplicities satisfy three
linear equations, one for each of the points `x₀`, `x₁`, `x₂`. Only the sum `D R_in + D R_out` of
the two rectangles enters. -/
theorem isDomainBetween_hopfLink_iff (a c : Fin 4) (D : Fin 6 → ℤ) :
    (hopfLink b).IsDomainBetween (hopfLinkGenerator b a) (hopfLinkGenerator b c) D ↔
      D 1 + D 2 - (D 4 + D 5) = (if c = 0 then 1 else 0) - (if a = 0 then 1 else 0) ∧
        D 4 + D 5 - (D 0 + D 1) = (if c = 1 then 1 else 0) - (if a = 1 then 1 else 0) ∧
          D 0 + D 3 - (D 4 + D 5) = (if c = 2 then 1 else 0) - (if a = 2 then 1 else 0) := by
  simp only [isDomainBetween_iff, funext_iff, alphaArcBoundary_alphaBoundary_hopfLink,
    betaArcBoundary_betaBoundary_hopfLink, Pi.sub_apply, generatorChain_hopfLinkGenerator]
  constructor
  · intro h
    have h0 := h.1 0
    have h1 := h.1 1
    have h2 := h.1 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    exact ⟨h0.trans (by simp), h1.trans (by simp), h2.trans (by simp)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun q => ?_, fun q => ?_⟩ <;>
      fin_cases a <;> fin_cases c <;> fin_cases q <;> simp_all <;> omega

/-- Every two generators of `hopfLink b` are joined by a domain. -/
theorem exists_isDomainBetween_hopfLink (x y : (hopfLink b).Generator) :
    ∃ D, (hopfLink b).IsDomainBetween x y D := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective y
  simp_rw [hopfLinkGeneratorEquiv_apply, isDomainBetween_hopfLink_iff]
  -- the domain with `D B₀ = e₂`, `D B₁ = -e₁ - e₂`, `D B₂ = e₀ + e₁ + e₂` and zero on `B₃` and the
  -- rectangles, where `e_q` is the right-hand side of the equation at `x_q`
  let e : Fin 4 → ℤ := fun q => (if c = q then 1 else 0) - (if a = q then 1 else 0)
  refine ⟨![e 2, -e 1 - e 2, e 0 + e 1 + e 2, 0, 0, 0], ?_⟩
  fin_cases a <;> fin_cases c <;> decide

/-- The four bigons have two corners each and the two rectangles have four. -/
@[simp]
theorem cornerCount_hopfLink (r : Fin 6) : (hopfLink b).cornerCount r = ![2, 2, 2, 2, 4, 4] r := by
  simp only [cornerCount_eq_card, cornerRegion_eq, hopfLink_alphaLeft, hopfLink_alphaRight,
    hopfLink_alphaNext_symm_apply]
  revert r
  decide

/-- **The Maslov index of a domain of `hopfLink b`**, for regions that are disks. The bigons have
Euler measure `1 / 2` and the rectangles `0`, and the point measure at `x_a` is a quarter of the
sum of the multiplicities at the four corners there: the two rectangles and two of the bigons. -/
theorem maslovIndex_hopfLink (a c : Fin 4) (D : Fin 6 → ℤ) :
    (hopfLink b).maslovIndex 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) D =
      ((2 * (D 0 + D 1 + D 2 + D 3) + 2 * (D 4 + D 5) +
        ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] a +
        ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] c : ℤ) : ℚ) / 4 := by
  simp only [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
    pointMeasure_apply, cornerCount_hopfLink, Fin.sum_univ_succ, Fin.sum_univ_zero,
    hopfLinkGenerator_point]
  fin_cases a <;> fin_cases c <;> simp <;> ring

/-! ### The domains counted by the minus differential -/

/-- The domains of `hopfLink b` counted by the minus differential, the nonnegative domains of
Maslov index one, as linear conditions on their multiplicities. -/
private theorem mem_minusDomains_hopfLink_iff (a c : Fin 4) (D : Fin 6 → ℤ) :
    D ∈ (hopfLink b).minusDomains 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) ↔
      (D 1 + D 2 - (D 4 + D 5) = (if c = 0 then 1 else 0) - (if a = 0 then 1 else 0) ∧
        D 4 + D 5 - (D 0 + D 1) = (if c = 1 then 1 else 0) - (if a = 1 then 1 else 0) ∧
          D 0 + D 3 - (D 4 + D 5) = (if c = 2 then 1 else 0) - (if a = 2 then 1 else 0)) ∧
        (0 ≤ D 0 ∧ 0 ≤ D 1 ∧ 0 ≤ D 2 ∧ 0 ≤ D 3 ∧ 0 ≤ D 4 ∧ 0 ≤ D 5) ∧
          2 * (D 0 + D 1 + D 2 + D 3) + 2 * (D 4 + D 5) +
            ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] a +
            ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] c = 4 := by
  rw [mem_minusDomains_iff, isDomainBetween_hopfLink_iff, maslovIndex_hopfLink,
    div_eq_one_iff_eq (by norm_num), Pi.le_def]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Pi.zero_apply]
  norm_cast

/-- Two generators of the same parity are not joined by a domain counted by the minus
differential: no domain between them has Maslov index one. -/
theorem minusDomains_hopfLink_eq_empty_of_even {a c : Fin 4} (h : Even ((a : ℕ) + c)) :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨⟨h0, h1, h2⟩, -, hμ⟩ := (mem_minusDomains_hopfLink_iff a c D).mp hD
  fin_cases a <;> fin_cases c <;> simp [Nat.even_iff] at h h0 h1 h2 hμ <;> omega

/-- The bigon `B₀` is the only domain from `x₁` to `x₂` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_one_two :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 1) (hopfLinkGenerator b 2) =
      {Pi.single 0 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon `B₁` is the only domain from `x₁` to `x₀` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_one_zero :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 1) (hopfLinkGenerator b 0) =
      {Pi.single 1 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon `B₂` is the only domain from `x₃` to `x₀` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_three_zero :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 3) (hopfLinkGenerator b 0) =
      {Pi.single 2 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon `B₃` is the only domain from `x₃` to `x₂` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_three_two :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 3) (hopfLinkGenerator b 2) =
      {Pi.single 3 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From `x₂` back to `x₁` the minus differential counts two domains, the complements
`B₂ + R_in` and `B₂ + R_out` of the bigon `B₀` in the disk inside `α` and in the disk bounded by `β`
that contains it. -/
@[simp]
theorem minusDomains_hopfLink_two_one :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 2) (hopfLinkGenerator b 1) =
      {Pi.single 2 1 + Pi.single 4 1, Pi.single 2 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From `x₀` back to `x₁` the minus differential counts two domains, the complements
`B₃ + R_in` and `B₃ + R_out` of the bigon `B₁` in the two disks bounded by `β` and by `α` that
contain it. -/
@[simp]
theorem minusDomains_hopfLink_zero_one :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 0) (hopfLinkGenerator b 1) =
      {Pi.single 3 1 + Pi.single 4 1, Pi.single 3 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From `x₀` back to `x₃` the minus differential counts two domains, the complements
`B₀ + R_in` and `B₀ + R_out` of the bigon `B₂` in the two disks bounded by `α` and by `β` that
contain it. -/
@[simp]
theorem minusDomains_hopfLink_zero_three :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 0) (hopfLinkGenerator b 3) =
      {Pi.single 0 1 + Pi.single 4 1, Pi.single 0 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From `x₂` back to `x₃` the minus differential counts two domains, the complements
`B₁ + R_in` and `B₁ + R_out` of the bigon `B₃` in the two disks bounded by `β` and by `α` that
contain it. -/
@[simp]
theorem minusDomains_hopfLink_two_three :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 2) (hopfLinkGenerator b 3) =
      {Pi.single 1 1 + Pi.single 4 1, Pi.single 1 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-! ### The link diagram: periodic domains and the Alexander multigrading -/

/-- **The periodic domains of the Hopf link diagram** are the multiples of `R_out - R_in`: once
the four basepoints `w₁`, `w₂`, `z₁`, `z₂` are placed in the four bigons, only the two rectangles
carry a domain whose boundary is a combination of whole curves. -/
theorem periodicDomains_hopfLink :
    (hopfLink ![0, 1, 2, 3]).periodicDomains =
      AddSubgroup.zmultiples (Pi.single 5 1 - Pi.single 4 1) := by
  ext P
  rw [AddSubgroup.mem_zmultiples_iff, mem_periodicDomains_iff,
    ← isDomainBetween_self_iff_arcBoundary_eq_zero (x := hopfLinkGenerator _ 0),
    isDomainBetween_hopfLink_iff]
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, hopfLink_basepoint]
  constructor <;> intro h <;> simp at h ⊢ <;> omega

/-- **The Hopf link diagram is weakly admissible**: its periodic domains `k (R_out - R_in)` have
coefficients of both signs unless they vanish. -/
theorem weaklyAdmissible_hopfLink : (hopfLink ![0, 1, 2, 3]).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff, periodicDomains_hopfLink]
  rintro P ⟨k, rfl⟩ hP
  have h4 := hP 4
  have h5 := hP 5
  simp at h4 h5
  simp [show k = 0 by omega]

/-- The Alexander multigrading of the generators of the Hopf link diagram, for the components
`0` (with `w₁` and `z₁`) and `1` (with `w₂` and `z₂`): the generators `x₀`, `x₁`, `x₂`, `x₃` have
the multigradings `(0, 1)`, `(0, 0)`, `(1, 0)` and `(1, 1)`. These are the symmetric gradings
`(±1/2, ±1/2)` of the Hopf link shifted by `(1/2, 1/2)`, which makes them integers. -/
def hopfLinkAlexanderGrading (q : Fin 2) (x : (hopfLink ![0, 1, 2, 3]).Generator) : ℤ :=
  ![![0, 0, 1, 1], ![1, 0, 0, 1]] q ((hopfLink ![0, 1, 2, 3]).point x 0)

@[simp]
theorem hopfLinkAlexanderGrading_hopfLinkGenerator (q : Fin 2) (a : Fin 4) :
    hopfLinkAlexanderGrading q (hopfLinkGenerator _ a) = ![![0, 0, 1, 1], ![1, 0, 0, 1]] q a := by
  simp [hopfLinkAlexanderGrading]

/-- The Alexander multigrading of the Hopf link diagram is nonnegative. -/
theorem hopfLinkAlexanderGrading_nonneg (q : Fin 2) (x : (hopfLink ![0, 1, 2, 3]).Generator) :
    0 ≤ hopfLinkAlexanderGrading q x := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkAlexanderGrading_hopfLinkGenerator]
  fin_cases q <;> fin_cases a <;> simp

/-- The Alexander multigrading of the Hopf link diagram is at most `1`. -/
theorem hopfLinkAlexanderGrading_le_one (q : Fin 2) (x : (hopfLink ![0, 1, 2, 3]).Generator) :
    hopfLinkAlexanderGrading q x ≤ 1 := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkAlexanderGrading_hopfLinkGenerator]
  fin_cases q <;> fin_cases a <;> simp

/-- **The Alexander multigrading of the Hopf link diagram.** For every domain `D` from `x` to `y`
and each component `q`, `A_q(x) - A_q(y) = n_{z_q}(D) - n_{w_q}(D)`. This is the hypothesis on the
multigrading under which the generalized Floer complexes `A⁻(H, s)` are defined. -/
theorem hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading
    {x y : (hopfLink ![0, 1, 2, 3]).Generator} {D : Fin 6 → ℤ}
    (hD : (hopfLink ![0, 1, 2, 3]).IsDomainBetween x y D) (q : Fin 2) :
    hopfLinkAlexanderGrading q x - hopfLinkAlexanderGrading q y =
      (hopfLink ![0, 1, 2, 3]).componentAlexanderMultiplicity ![{0}, {1}] ![{2}, {3}] D q := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkGeneratorEquiv_apply] at hD ⊢
  obtain ⟨h0, h1, h2⟩ := (isDomainBetween_hopfLink_iff a c D).mp hD
  fin_cases q <;> fin_cases a <;> fin_cases c <;> simp at h0 h1 h2 ⊢ <;> omega

/-- The periodic values of the Alexander multigrading of the Hopf link diagram vanish, so its
relative Alexander multigrading is a vector of integers. -/
@[simp]
theorem periodicComponentAlexanderValues_hopfLink :
    (hopfLink ![0, 1, 2, 3]).periodicComponentAlexanderValues ![{0}, {1}] ![{2}, {3}] = ⊥ := by
  refine periodicComponentAlexanderValues_eq_bot_iff.mpr fun E hα hβ => funext fun q => ?_
  have hE := (isDomainBetween_self_iff_arcBoundary_eq_zero
    (x := hopfLinkGenerator ![0, 1, 2, 3] 0)).mpr ⟨hα, hβ⟩
  rw [← hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading hE,
    sub_self, Pi.zero_apply]

/-- The relative Alexander multigrading of the Hopf link diagram is the difference of the
multigradings `hopfLinkAlexanderGrading`. -/
theorem relativeComponentAlexanderGrading_hopfLink (x y : (hopfLink ![0, 1, 2, 3]).Generator) :
    (hopfLink ![0, 1, 2, 3]).relativeComponentAlexanderGrading ![{0}, {1}] ![{2}, {3}] x y =
      fun q => hopfLinkAlexanderGrading q x - hopfLinkAlexanderGrading q y := by
  obtain ⟨D, hD⟩ := exists_isDomainBetween_hopfLink x y
  rw [hD.relativeComponentAlexanderGrading_eq periodicComponentAlexanderValues_hopfLink]
  exact funext fun q => (hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading hD q).symm

/-- The Maslov grading of the generators `x₀`, `x₁`, `x₂`, `x₃` of the Hopf link diagram, relative
to the `w`'s: `-1`, `-2`, `-1` and `0`. -/
def hopfLinkMaslovGrading (x : (hopfLink ![0, 1, 2, 3]).Generator) : ℤ :=
  ![-1, -2, -1, 0] ((hopfLink ![0, 1, 2, 3]).point x 0)

@[simp]
theorem hopfLinkMaslovGrading_hopfLinkGenerator (a : Fin 4) :
    hopfLinkMaslovGrading (hopfLinkGenerator _ a) = ![-1, -2, -1, 0] a := by
  simp [hopfLinkMaslovGrading]

/-- **The Maslov grading of the Hopf link diagram.** For every domain `D` from `x` to `y`,
`M(x) - M(y) = μ(D) - 2 (n_{w₁}(D) + n_{w₂}(D))`, where the regions are disks. -/
theorem hopfLinkMaslovGrading_sub_hopfLinkMaslovGrading
    {x y : (hopfLink ![0, 1, 2, 3]).Generator} {D : Fin 6 → ℤ}
    (hD : (hopfLink ![0, 1, 2, 3]).IsDomainBetween x y D) :
    (hopfLinkMaslovGrading x - hopfLinkMaslovGrading y : ℚ) =
      (hopfLink ![0, 1, 2, 3]).maslovIndex 1 x y D - 2 * (D 0 + D 1) := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkGeneratorEquiv_apply] at hD ⊢
  obtain ⟨h0, h1, h2⟩ := (isDomainBetween_hopfLink_iff a c D).mp hD
  rw [maslovIndex_hopfLink]
  qify at h0 h1 h2
  fin_cases a <;> fin_cases c <;> simp at h0 h1 h2 ⊢ <;> linarith

/-! ### The full link Floer complex -/

section Full

open MvPolynomial

/-- The domains `B + R_in` and `B + R_out` are distinct. -/
private theorem single_add_single_four_ne (r : Fin 6) :
    (Pi.single r 1 + Pi.single 4 1 : Fin 6 → ℤ) ≠ Pi.single r 1 + Pi.single 5 1 :=
  fun he => by simpa [Pi.single_apply] using congrFun he 4

/-- The domains `B + R_in` and `B + R_out` have the same multiplicities at the four basepoints of
the link diagram, which lie in the bigons. -/
private theorem single_add_single_four_basepoint_hopfLink (r : Fin 6) (t : Fin 4) :
    (Pi.single r 1 + Pi.single 4 1 : Fin 6 → ℤ) ((hopfLink ![0, 1, 2, 3]).basepoint t) =
      (Pi.single r 1 + Pi.single 5 1 : Fin 6 → ℤ) ((hopfLink ![0, 1, 2, 3]).basepoint t) := by
  fin_cases t <;> simp [Pi.single_apply]

/-- When the minus differential counts the two domains `B + R_in` and `B + R_out` from `x_a` to
`x_c`, for a region `B`, the full coefficient vanishes: the two domains have the same
multiplicities at the basepoints, so their monomials cancel modulo two. -/
private theorem fullCoefficient_hopfLink_eq_zero_of_pair {a c : Fin 4} (r : Fin 6)
    (h : (hopfLink ![0, 1, 2, 3]).minusDomains 1 (hopfLinkGenerator _ a)
      (hopfLinkGenerator _ c) = {Pi.single r 1 + Pi.single 4 1, Pi.single r 1 + Pi.single 5 1}) :
    (hopfLink ![0, 1, 2, 3]).fullCoefficient 1 (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) =
      0 := by
  rw [fullCoefficient_def, h, finsum_mem_pair (single_add_single_four_ne r)]
  simp only [single_add_single_four_basepoint_hopfLink, CharTwo.add_self_eq_zero]

/-- **The full link Floer differential of the Hopf link diagram**, with one variable for each
basepoint `w₁`, `w₂`, `z₁`, `z₂` (`0`, `1`, `2`, `3`): the coefficient from `x_a` to `x_c` is the
entry `(a, c)` of this matrix. The four bigons give the four nonzero entries
`x₁ ↦ X_{w₂} x₀ + X_{w₁} x₂` and `x₃ ↦ X_{z₁} x₀ + X_{z₂} x₂`. The two domains counted in each
opposite direction carry the same monomial and cancel modulo two. -/
theorem fullCoefficient_hopfLink (a c : Fin 4) :
    (hopfLink ![0, 1, 2, 3]).fullCoefficient 1 (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) =
      ![![0, 0, 0, 0], ![X 1, 0, X 0, 0], ![0, 0, 0, 0], ![X 2, 0, X 3, 0]] a c := by
  have heven {a c : Fin 4} (h : Even ((a : ℕ) + c)) :
      (hopfLink ![0, 1, 2, 3]).fullCoefficient 1 (hopfLinkGenerator _ a)
        (hopfLinkGenerator _ c) = 0 :=
    fullCoefficient_eq_zero_of_minusDomains_eq_empty (minusDomains_hopfLink_eq_empty_of_even h)
  fin_cases a <;> fin_cases c
  -- the entries `(a, c)` in lexicographic order: generators of the same parity, pairs of domains
  -- cancelling modulo two, and the four bigons
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 3 minusDomains_hopfLink_zero_one
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 0 minusDomains_hopfLink_zero_three
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 2 minusDomains_hopfLink_two_one
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 1 minusDomains_hopfLink_two_three
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)

/-- The full differential of the Hopf link diagram on the generator `x₁`:
`∂ x₁ = X_{w₂} x₀ + X_{w₁} x₂`. -/
theorem fullDifferential_hopfLink_single_one (p : MvPolynomial (Fin 4) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 (Finsupp.single (hopfLinkGenerator _ 1) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * X 1) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * X 0) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, fullDifferential_single_apply, fullCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The full differential of the Hopf link diagram on the generator `x₃`:
`∂ x₃ = X_{z₁} x₀ + X_{z₂} x₂`. -/
theorem fullDifferential_hopfLink_single_three (p : MvPolynomial (Fin 4) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 (Finsupp.single (hopfLinkGenerator _ 3) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * X 2) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * X 3) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, fullDifferential_single_apply, fullCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The full differential of the Hopf link diagram vanishes on the generators `x₀` and `x₂`. -/
theorem fullDifferential_hopfLink_single_of_even {a : Fin 4} (ha : Even (a : ℕ))
    (p : MvPolynomial (Fin 4) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 (Finsupp.single (hopfLinkGenerator _ a) p) =
      0 := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, fullDifferential_single_apply, fullCoefficient_hopfLink]
  fin_cases a <;> fin_cases c <;> simp [Nat.even_iff] at ha ⊢

/-- **The full differential of the Hopf link diagram squares to zero**: it maps `x₁` and `x₃`
into the span of `x₀` and `x₂`, on which it vanishes. -/
theorem fullDifferential_hopfLink_comp_self_eq_zero :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 ∘ₗ (hopfLink ![0, 1, 2, 3]).fullDifferential 1 =
      0 := by
  refine Finsupp.lhom_ext fun x p => ?_
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  rw [hopfLinkGeneratorEquiv_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  all_goals first
    | rw [fullDifferential_hopfLink_single_of_even (by decide), map_zero]
    | rw [fullDifferential_hopfLink_single_one, map_add,
        fullDifferential_hopfLink_single_of_even (a := 0) (by decide),
        fullDifferential_hopfLink_single_of_even (a := 2) (by decide), add_zero]
    | rw [fullDifferential_hopfLink_single_three, map_add,
        fullDifferential_hopfLink_single_of_even (a := 0) (by decide),
        fullDifferential_hopfLink_single_of_even (a := 2) (by decide), add_zero]

/-- The minus differential of the Hopf link diagram counts finitely many domains between any two
generators. -/
theorem finite_minusDomains_hopfLink (x y : (hopfLink b).Generator) :
    ((hopfLink b).minusDomains 1 x y).Finite := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective y
  fin_cases a <;> fin_cases c <;>
    simp [minusDomains_hopfLink_eq_empty_of_even, Nat.even_iff, Set.finite_insert]

/-- **The hat differential of the Hopf link diagram vanishes**: each domain counted by the minus
differential meets one of the four basepoints. -/
@[simp]
theorem hatDifferential_hopfLink : (hopfLink ![0, 1, 2, 3]).hatDifferential 1 = 0 := by
  refine hatDifferential_eq_zero_iff.mpr fun x y => ?_
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkGeneratorEquiv_apply,
    ← constantCoeff_fullCoefficient (finite_minusDomains_hopfLink _ _), fullCoefficient_hopfLink]
  fin_cases a <;> fin_cases c <;> simp

/-- The hat differential of the Hopf link diagram squares to zero, since it vanishes. -/
theorem hatDifferential_hopfLink_comp_self_eq_zero :
    (hopfLink ![0, 1, 2, 3]).hatDifferential 1 ∘ₗ (hopfLink ![0, 1, 2, 3]).hatDifferential 1 =
      0 := by
  rw [hatDifferential_hopfLink, LinearMap.zero_comp]

/-- **The hat link Floer homology of the Hopf link diagram has rank four**, one generator in each
of the four Alexander multigradings, as `HFL̂` of the Hopf link does. -/
theorem finrank_hatHomology_hopfLink :
    Module.finrank (ZMod 2)
      ((hopfLink ![0, 1, 2, 3]).hatHomology 1 hatDifferential_hopfLink_comp_self_eq_zero) = 4 := by
  rw [finrank_hatHomology_of_hatDifferential_eq_zero hatDifferential_hopfLink,
    Fintype.card_congr (hopfLinkGeneratorEquiv _).symm,
    Fintype.card_fin]

end Full

/-! ### The generalized Floer complexes `A⁻(H, s)` -/

section LinkSurgery

open MvPolynomial

/-- The exponent of `U_q` contributed by a bigon of `w_q` from a generator of Alexander grading `0`
to one of Alexander grading `1` is `1` when `s_q ≥ 1` and `0` otherwise. -/
private theorem X_pow_toNat_one_add_max_sub_max (q : Fin 2) (t : ℤ) :
    (X q : MvPolynomial (Fin 2) (ZMod 2)) ^ (1 + max (-t) 0 - max (1 - t) 0).toNat =
      if 1 ≤ t then X q else 1 := by
  split_ifs with h
  · rw [show (1 + max (-t) 0 - max (1 - t) 0).toNat = 1 by omega, pow_one]
  · rw [show (1 + max (-t) 0 - max (1 - t) 0).toNat = 0 by omega, pow_zero]

/-- The exponent of `U_q` contributed by a bigon of `z_q` from a generator of Alexander grading `1`
to one of Alexander grading `0` is `1` when `s_q ≤ 0` and `0` otherwise. -/
private theorem X_pow_toNat_max_sub_max (q : Fin 2) (t : ℤ) :
    (X q : MvPolynomial (Fin 2) (ZMod 2)) ^ (max (1 - t) 0 - max (-t) 0).toNat =
      if t ≤ 0 then X q else 1 := by
  split_ifs with h
  · rw [show (max (1 - t) 0 - max (-t) 0).toNat = 1 by omega, pow_one]
  · rw [show (max (1 - t) 0 - max (-t) 0).toNat = 0 by omega, pow_zero]

/-- When the minus differential counts the two domains `B + R_in` and `B + R_out` from `x_a` to
`x_c`, the coefficient of `A⁻(H, s)` vanishes: the two domains have the same multiplicities at the
basepoints, so their monomials cancel modulo two. -/
private theorem linkSurgeryCoefficient_hopfLink_eq_zero_of_pair (s : Fin 2 → ℤ) {a c : Fin 4}
    (r : Fin 6)
    (h : (hopfLink ![0, 1, 2, 3]).minusDomains 1 (hopfLinkGenerator _ a)
      (hopfLinkGenerator _ c) = {Pi.single r 1 + Pi.single 4 1, Pi.single r 1 + Pi.single 5 1}) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryCoefficient 1 ![{0}, {1}] hopfLinkAlexanderGrading s
      (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) = 0 := by
  rw [linkSurgeryCoefficient_def, h, finsum_mem_pair (single_add_single_four_ne r)]
  simp only [single_add_single_four_basepoint_hopfLink, CharTwo.add_self_eq_zero]

/-- **The generalized Floer complexes `A⁻(H, s)` of the Hopf link diagram.** For the
Alexander multigrading `hopfLinkAlexanderGrading` and `s = (s₀, s₁)`, the coefficient of the
differential of `A⁻(H, s)` from `x_a` to `x_c` is the entry `(a, c)` of this matrix over
`𝔽₂[U₀, U₁]`, `U_q = X q`: the bigons of `w₁` and `w₂` contribute `U_q` when `s_q ≥ 1` and `1`
otherwise, and those of `z₁` and `z₂` contribute `U_q` when `s_q ≤ 0` and `1` otherwise. -/
theorem linkSurgeryCoefficient_hopfLink (s : Fin 2 → ℤ) (a c : Fin 4) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryCoefficient 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) =
      ![![0, 0, 0, 0], ![if 1 ≤ s 1 then X 1 else 1, 0, if 1 ≤ s 0 then X 0 else 1, 0],
        ![0, 0, 0, 0], ![if s 0 ≤ 0 then X 0 else 1, 0, if s 1 ≤ 0 then X 1 else 1, 0]] a c := by
  have heven {a c : Fin 4} (h : Even ((a : ℕ) + c)) :
      (hopfLink ![0, 1, 2, 3]).linkSurgeryCoefficient 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) = 0 := by
    rw [linkSurgeryCoefficient_def, minusDomains_hopfLink_eq_empty_of_even h, finsum_mem_empty]
  fin_cases a <;> fin_cases c
  -- the entries `(a, c)` in lexicographic order: generators of the same parity, pairs of domains
  -- cancelling modulo two, and the four bigons
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 3 minusDomains_hopfLink_zero_one
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 0 minusDomains_hopfLink_zero_three
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_one_add_max_sub_max]
  · exact heven (by decide)
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_one_add_max_sub_max]
  · exact heven (by decide)
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 2 minusDomains_hopfLink_two_one
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 1 minusDomains_hopfLink_two_three
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_max_sub_max]
  · exact heven (by decide)
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_max_sub_max]
  · exact heven (by decide)

/-- The differential of `A⁻(H, s)` on the generator `x₁`:
`∂_s x₁ = U₁^{[s₁ ≥ 1]} x₀ + U₀^{[s₀ ≥ 1]} x₂`, from the bigons of `w₂` and `w₁`. -/
theorem linkSurgeryDifferential_hopfLink_single_one (s : Fin 2 → ℤ)
    (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (Finsupp.single (hopfLinkGenerator _ 1) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * if 1 ≤ s 1 then X 1 else 1) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * if 1 ≤ s 0 then X 0 else 1) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_single_apply,
    linkSurgeryCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The differential of `A⁻(H, s)` on the generator `x₃`:
`∂_s x₃ = U₀^{[s₀ ≤ 0]} x₀ + U₁^{[s₁ ≤ 0]} x₂`, from the bigons of `z₁` and `z₂`. -/
theorem linkSurgeryDifferential_hopfLink_single_three (s : Fin 2 → ℤ)
    (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (Finsupp.single (hopfLinkGenerator _ 3) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * if s 0 ≤ 0 then X 0 else 1) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * if s 1 ≤ 0 then X 1 else 1) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_single_apply,
    linkSurgeryCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The differential of `A⁻(H, s)` vanishes on the generators `x₀` and `x₂`. -/
theorem linkSurgeryDifferential_hopfLink_single_of_even (s : Fin 2 → ℤ) {a : Fin 4}
    (ha : Even (a : ℕ)) (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (Finsupp.single (hopfLinkGenerator _ a) p) = 0 := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_single_apply,
    linkSurgeryCoefficient_hopfLink]
  fin_cases a <;> fin_cases c <;> simp [Nat.even_iff] at ha ⊢

/-- **The differential of `A⁻(H, s)` squares to zero** for every `s`, since the full differential
of the Hopf link diagram does. -/
theorem linkSurgeryDifferential_hopfLink_comp_self_eq_zero (s : Fin 2 → ℤ) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s ∘ₗ
        (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
          s =
      0 :=
  linkSurgeryDifferential_comp_self_eq_zero (zs := ![{2}, {3}])
    hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading
    fullDifferential_hopfLink_comp_self_eq_zero

/-- **The differential of `A⁻(H, s)` on a chain.** The coefficients of `∂_s c` at `x₀` and `x₂`
are `c₁ U₁^{[s₁ ≥ 1]} + c₃ U₀^{[s₀ ≤ 0]}` and `c₁ U₀^{[s₀ ≥ 1]} + c₃ U₁^{[s₁ ≤ 0]}`, where `c_a`
is the coefficient of `x_a` in `c`; its coefficients at `x₁` and `x₃` vanish. -/
theorem linkSurgeryDifferential_hopfLink_apply (s : Fin 2 → ℤ)
    (c : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) (e : Fin 4) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s c
        (hopfLinkGenerator _ e) =
      ![c (hopfLinkGenerator _ 1) * (if 1 ≤ s 1 then X 1 else 1) +
          c (hopfLinkGenerator _ 3) * (if s 0 ≤ 0 then X 0 else 1), 0,
        c (hopfLinkGenerator _ 1) * (if 1 ≤ s 0 then X 0 else 1) +
          c (hopfLinkGenerator _ 3) * (if s 1 ≤ 0 then X 1 else 1), 0] e := by
  rw [linkSurgeryDifferential_apply, Finsupp.sum_fintype _ _ (by simp),
    ← (hopfLinkGeneratorEquiv _).sum_comp, Fin.sum_univ_four]
  fin_cases e <;> simp [linkSurgeryCoefficient_hopfLink]

/-- **The cycles of `A⁻(H, s)`** are the chains supported on `x₀` and `x₂`. The two components of
the differential on the span of `x₁` and `x₃` form a matrix of determinant `U₁ - U₀`, which is not
a zero divisor. -/
theorem mem_ker_linkSurgeryDifferential_hopfLink_iff (s : Fin 2 → ℤ)
    {c : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)} :
    c ∈ LinearMap.ker ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
        hopfLinkAlexanderGrading s) ↔
      c (hopfLinkGenerator _ 1) = 0 ∧ c (hopfLinkGenerator _ 3) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h0 := congr($h (hopfLinkGenerator _ 0))
    have h2 := congr($h (hopfLinkGenerator _ 2))
    simp only [linkSurgeryDifferential_hopfLink_apply, FunLike.coe_zero, Pi.zero_apply,
      Matrix.cons_val] at h0 h2
    -- The two components form the matrix `M` applied to `(c₁, c₃)`, and `det M = U₁ - U₀`.
    have hv := Matrix.eq_zero_of_mulVec_eq_zero (v := ![c (hopfLinkGenerator _ 1),
        c (hopfLinkGenerator _ 3)])
      (M := !![if 1 ≤ s 1 then X 1 else 1, if s 0 ≤ 0 then X 0 else 1;
        if 1 ≤ s 0 then X 0 else 1, if s 1 ≤ 0 then X 1 else 1]) (by
        rw [Matrix.det_fin_two_of]
        convert (prime_X_sub_X (R := ZMod 2) (by decide : (1 : Fin 2) ≠ 0)).ne_zero using 1
        split_ifs <;> first | (exfalso; omega) | ring) (by
        funext i
        fin_cases i
        · simpa [mul_comm] using h0
        · simpa [mul_comm] using h2)
    exact ⟨congr_fun hv 0, congr_fun hv 1⟩
  · rintro ⟨h1, h3⟩
    ext y
    obtain ⟨e, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
    rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_hopfLink_apply, h1, h3]
    fin_cases e <;> simp

/-- The class in `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` of a chain `c` of `A⁻(H, s)`: the class of
`u c₀ - v c₂`, where `(u, v)` is `(U₀, 1)` when `s₀ ≥ 1` and `s₁ ≤ 0`, `(1, U₁)` when `s₀ ≤ 0`
and `s₁ ≥ 1`, and `(1, 1)` otherwise. -/
private noncomputable def hopfLinkHomologyClass (s : Fin 2 → ℤ) :
    ((hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) →ₗ[
      MvPolynomial (Fin 2) (ZMod 2)]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} :=
  (Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}).mkQ ∘ₗ
    ((if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1 : MvPolynomial (Fin 2) (ZMod 2)) •
        FunLike.evalLinearMap (MvPolynomial (Fin 2) (ZMod 2))
        ((hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
        (hopfLinkGenerator _ 0) -
      (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1 : MvPolynomial (Fin 2) (ZMod 2)) • FunLike.evalLinearMap
        (MvPolynomial (Fin 2) (ZMod 2))
        ((hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
        (hopfLinkGenerator _ 2))

private theorem hopfLinkHomologyClass_apply (s : Fin 2 → ℤ)
    (c : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    hopfLinkHomologyClass s c = Submodule.Quotient.mk
      ((if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1) * c (hopfLinkGenerator _ 0) -
        (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1) * c (hopfLinkGenerator _ 2)) := by
  simp only [hopfLinkHomologyClass, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, FunLike.evalLinearMap_apply, smul_eq_mul, Submodule.mkQ_apply]

/-- The class of a boundary is zero. -/
private theorem hopfLinkHomologyClass_linkSurgeryDifferential (s : Fin 2 → ℤ)
    (e : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    hopfLinkHomologyClass s ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s e) = 0 := by
  rw [hopfLinkHomologyClass_apply, Submodule.Quotient.mk_eq_zero,
    linkSurgeryDifferential_hopfLink_apply, linkSurgeryDifferential_hopfLink_apply,
    Ideal.mem_span_singleton']
  simp only [Matrix.cons_val, show ∀ t : ℤ, t ≤ 0 ↔ ¬ 1 ≤ t by omega]
  by_cases h0 : 1 ≤ s 0 <;> by_cases h1 : 1 ≤ s 1 <;>
    simp only [h0, h1, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false]
  · exact ⟨-e (hopfLinkGenerator _ 1), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 3), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 3), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 3), by ring⟩

/-- A cycle of class zero is a boundary. -/
private theorem exists_linkSurgeryDifferential_hopfLink_eq (s : Fin 2 → ℤ)
    {z : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)}
    (hd : (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s z = 0)
    (hz : hopfLinkHomologyClass s z = 0) :
    ∃ e, (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s e = z := by
  obtain ⟨hz1, hz3⟩ := (mem_ker_linkSurgeryDifferential_hopfLink_iff s).mp hd
  rw [hopfLinkHomologyClass_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton'] at hz
  obtain ⟨k, hk⟩ := hz
  -- A preimage `e₁ x₁ + e₃ x₃`, from the coefficients `e₁` and `e₃`.
  suffices h : ∃ e₁ e₃ : MvPolynomial (Fin 2) (ZMod 2),
      e₁ * (if 1 ≤ s 1 then X 1 else 1) + e₃ * (if s 0 ≤ 0 then X 0 else 1) =
          z (hopfLinkGenerator _ 0) ∧
        e₁ * (if 1 ≤ s 0 then X 0 else 1) + e₃ * (if s 1 ≤ 0 then X 1 else 1) =
          z (hopfLinkGenerator _ 2) by
    obtain ⟨e₁, e₃, h0, h2⟩ := h
    refine ⟨Finsupp.single (hopfLinkGenerator _ 1) e₁ + Finsupp.single (hopfLinkGenerator _ 3) e₃,
      Finsupp.ext fun y => ?_⟩
    obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
    rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_hopfLink_apply]
    fin_cases c <;> simp [hz1, hz3, ← h0, ← h2]
  simp only [show ∀ t : ℤ, t ≤ 0 ↔ ¬ 1 ≤ t by omega] at hk ⊢
  by_cases h0 : 1 ≤ s 0 <;> by_cases h1 : 1 ≤ s 1 <;>
    simp only [h0, h1, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
      and_false] at hk ⊢
  · exact ⟨-k, z (hopfLinkGenerator _ 0) + k * X 1, by ring, by linear_combination -hk⟩
  · exact ⟨z (hopfLinkGenerator _ 0) - k, k, by ring, by linear_combination -hk⟩
  · exact ⟨z (hopfLinkGenerator _ 2) - k, k, by linear_combination hk, by ring⟩
  · exact ⟨z (hopfLinkGenerator _ 0) - k * X 0, k, by ring, by linear_combination -hk⟩

/-- Every class of `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` is the class of a cycle supported on `x₀` or on
`x₂`. -/
private theorem exists_linkSurgeryDifferential_hopfLink_eq_zero_hopfLinkHomologyClass_eq
    (s : Fin 2 → ℤ) (r : MvPolynomial (Fin 2) (ZMod 2) ⧸
      Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) :
    ∃ z, (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s z = 0 ∧ hopfLinkHomologyClass s z = r := by
  induction r using Submodule.Quotient.induction_on with
  | H r =>
  by_cases h : 1 ≤ s 0 ∧ s 1 ≤ 0
  · refine ⟨_, linkSurgeryDifferential_hopfLink_single_of_even s (a := 2) (by decide) (-r), ?_⟩
    rw [hopfLinkHomologyClass_apply]
    simp [h, show ¬ s 0 ≤ 0 by omega]
  · refine ⟨_, linkSurgeryDifferential_hopfLink_single_of_even s (a := 0) (by decide) r, ?_⟩
    rw [hopfLinkHomologyClass_apply]
    simp [h]

/-- **The homology of the generalized Floer complexes of the Hopf link.** For every `s`, the
homology of `A⁻(H, s)` is `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)`, a single tower on which the two variables act
alike. The cycles are the chains supported on `x₀` and `x₂`, and the class of `c₀ x₀ + c₂ x₂` is
the class of `u c₀ - v c₂`, where `(u, v)` is `(U₀, 1)` when `s₀ ≥ 1` and `s₁ ≤ 0`, `(1, U₁)` when
`s₀ ≤ 0` and `s₁ ≥ 1`, and `(1, 1)` otherwise. -/
noncomputable def hopfLinkLinkSurgeryHomologyEquiv (s : Fin 2 → ℤ) :
    ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
        s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      ≃ₗ[MvPolynomial (Fin 2) (ZMod 2)]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} :=
  LinearMap.homologyEquivOfExact _ _ (hopfLinkHomologyClass s)
    (hopfLinkHomologyClass_linkSurgeryDifferential s)
    (fun _ hd hz => exists_linkSurgeryDifferential_hopfLink_eq s hd hz)
    (exists_linkSurgeryDifferential_hopfLink_eq_zero_hopfLinkHomologyClass_eq s)

/-- `hopfLinkLinkSurgeryHomologyEquiv s` sends the class of a cycle `c₀ x₀ + c₂ x₂` of `A⁻(H, s)`
to the class of `u c₀ - v c₂`, where `(u, v)` is `(U₀, 1)` when `s₀ ≥ 1` and `s₁ ≤ 0`, `(1, U₁)`
when `s₀ ≤ 0` and `s₁ ≥ 1`, and `(1, 1)` otherwise. -/
@[simp]
theorem hopfLinkLinkSurgeryHomologyEquiv_mk (s : Fin 2 → ℤ)
    (z : LinearMap.ker ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s)) :
    hopfLinkLinkSurgeryHomologyEquiv s (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      ((if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1) *
          (z : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
            (hopfLinkGenerator _ 0) -
        (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1) *
          (z : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
            (hopfLinkGenerator _ 2)) := by
  rw [hopfLinkLinkSurgeryHomologyEquiv, LinearMap.homologyEquivOfExact_mk,
    hopfLinkHomologyClass_apply]

end LinkSurgery

end HeegaardRegionSystem

end TauCeti
