/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Perm.Fin

/-!
# The genus-zero Heegaard diagram of the Hopf link

On the sphere `S²` let `α` be a circle and let `β` be a long thin circle crossing it in four points
`x₀`, `x₁`, `x₂`, `x₃`, which follow each other in this order along both curves. The complement of
`α ∪ β` has six regions: four bigons `B₀`, `B₁`, `B₂`, `B₃`, each bounded by the `α`-arc starting
at `x_t` and a `β`-arc, the region `M` inside both circles and the region `O` outside both, each
with four corners. The bigons `B₀` and `B₂` lie inside `α` and outside `β`, the bigons `B₁` and
`B₃` inside `β` and outside `α`. Placing `w₁` in `B₀`, `z₁` in `B₂`, `w₂` in `B₃` and `z₂` in `B₁`
gives a two-component link diagram in `S³`: each of the two disks into which `α` cuts the sphere,
and each of the two disks into which `β` cuts it, contains one `w` and one `z`. The link is the
Hopf link. The identification of the link, like that of the region labels below with the
complementary regions of the curves, is geometric and is not formalized here; the computations
below concern the recorded incidence data.

`TauCeti.HeegaardRegionSystem.hopfLink b` records this incidence data, with the points indexed by
`Fin 4`, the regions `B₀`, `B₁`, `B₂`, `B₃`, `M`, `O` by `0, …, 5 : Fin 6`, and a basepoint `t` in
the region `b t`. The link diagram is `hopfLink hopfLinkBasepoint`, with the basepoint `t : Fin 4`
in the bigon `B_t`.

The domains of this diagram are determined by three linear equations
(`TauCeti.HeegaardRegionSystem.isDomainBetween_hopfLink_iff`), and the nonnegative domains of
Maslov index one, for regions that are disks, are:

* the bigons `B₀` from `x₀` to `x₁`, `B₃` from `x₀` to `x₃`, `B₁` from `x₂` to `x₁` and `B₂` from
  `x₂` to `x₃`;
* two domains in each of the opposite directions, for instance `B₂ + M` and `B₂ + O` from `x₁` to
  `x₀`, the two halves into which `β` cuts the complement of `B₀`;
* nothing else (`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_eq_empty`).

The two domains of each opposite pair have the same multiplicities at the basepoints, so they
cancel modulo two. Hence, with one variable `X_t` for each basepoint:

* the full differential sends `x₀` to `X₀ x₁ + X₃ x₃` and `x₂` to `X₁ x₁ + X₂ x₃`, and vanishes on
  `x₁` and `x₃` (`TauCeti.HeegaardRegionSystem.fullCoefficient_hopfLink`), so it squares to zero
  (`TauCeti.HeegaardRegionSystem.fullDifferential_hopfLink_comp_self`);
* the hat differential vanishes, so `HFL̂` of the diagram has rank four
  (`TauCeti.HeegaardRegionSystem.finrank_homology_hatDifferential_hopfLink`), the rank of the hat
  link Floer homology of the Hopf link;
* the generators `x₀`, `x₁`, `x₂`, `x₃` have the Alexander multigradings `(0, 0)`, `(1, 0)`,
  `(1, 1)`, `(0, 1)`, the symmetric multigradings `(± 1/2, ± 1/2)` shifted to integers
  (`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading`).

## The generalized Floer complexes

For the link surgery formula of Manolescu and Ozsváth, `A⁻(H, s)` is the free module over
`𝔽₂[U₁, U₂]` on the generators with the differential of
`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential`. For the Hopf link, with `e_q = 1` when
`s_q ≥ 1` and `e_q = 0` otherwise, it sends `x₀` to `U₁^{e₁} x₁ + U₂^{e₂} x₃` and `x₂` to
`U₂^{1 - e₂} x₁ + U₁^{1 - e₁} x₃` (`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient_hopfLink`).
On the span of `x₀` and `x₂` its matrix has determinant `U₁ - U₂` for every `s`. So the cycles are
the chains supported on `x₁` and `x₃`
(`TauCeti.HeegaardRegionSystem.mem_ker_linkSurgeryDifferential_hopfLink_iff`), and

`H_*(A⁻(H, s)) ≅ 𝔽₂[U₁, U₂] ⧸ (U₁ - U₂)`

for every `s` (`TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`): a single tower,
on which the two variables act alike. These are the vertex complexes of the surgery hypercube of
the Hopf link; the edge maps between them and the surgery formula itself are not part of this
file. As elsewhere in `TauCeti.HeegaardRegionSystem`, the coefficients count domains rather than
holomorphic disks; the diagram is nice, since `M` and `O` are rectangles and the other regions are
bigons, which is the condition under which the two counts agree, but that agreement is not
formalized here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hopfLink`: the diagram, with its basepoints in given regions.
* `TauCeti.HeegaardRegionSystem.hopfLinkGenerator`: its four generators.
* `TauCeti.HeegaardRegionSystem.hopfLinkBasepoint`, `TauCeti.HeegaardRegionSystem.hopfLinkWs` and
  `TauCeti.HeegaardRegionSystem.hopfLinkZs`: the basepoints of the link.
* `TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading`: the Alexander multigrading.
* `TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`: the homology of `A⁻(H, s)`.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §4 (the generalized Floer complexes).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286) (link Floer homology).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {B : Type*}

/-- The genus-zero Heegaard diagram of the Hopf link, with a basepoint `t` in the region `b t`.
The points `x₀`, `x₁`, `x₂`, `x₃` are indexed by `Fin 4` and follow each other in this order along
both curves. The regions `0`, `1`, `2`, `3`, `4`, `5` are the bigons `B₀`, `B₁`, `B₂`, `B₃`, the
region `M` inside both curves and the region `O` outside both. The `α`-arc starting at `x_t` has
`B_t` on its left and `O` on its right for even `t`, and `M` on its left and `B_t` on its right for
odd `t`; the `β`-arc starting at `x_t` has `M` on its left and `B_t` on its right for even `t`, and
`B_t` on its left and `O` on its right for odd `t`. -/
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
  alphaLeft := ![0, 4, 2, 4]
  alphaRight := ![5, 1, 5, 3]
  betaLeft := ![4, 1, 4, 3]
  betaRight := ![0, 5, 2, 5]
  regionNonempty := inferInstance
  crossingCompatible := by simp only [isCrossingCompatible_iff]; decide
  regionCovered r := Or.inl (by revert r; decide)
  basepoint := b

variable {b : B → Fin 6}

@[simp]
theorem hopfLink_alpha (j : Fin 4) : (hopfLink b).alpha j = 0 :=
  (rfl)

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
theorem hopfLink_alphaLeft (j : Fin 4) : (hopfLink b).alphaLeft j = ![0, 4, 2, 4] j :=
  (rfl)

@[simp]
theorem hopfLink_alphaRight (j : Fin 4) : (hopfLink b).alphaRight j = ![5, 1, 5, 3] j :=
  (rfl)

@[simp]
theorem hopfLink_betaLeft (j : Fin 4) : (hopfLink b).betaLeft j = ![4, 1, 4, 3] j :=
  (rfl)

@[simp]
theorem hopfLink_betaRight (j : Fin 4) : (hopfLink b).betaRight j = ![0, 5, 2, 5] j :=
  (rfl)

@[simp]
theorem hopfLink_basepoint (t : B) : (hopfLink b).basepoint t = b t :=
  (rfl)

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
def hopfLinkGeneratorEquiv (b : B → Fin 6) : Fin 4 ≃ (hopfLink b).Generator where
  toFun := hopfLinkGenerator b
  invFun x := x.2 0
  left_inv a := by
    simpa only [HeegaardIntersectionSystem.point_apply] using hopfLinkGenerator_point (b := b) a 0
  right_inv := hopfLinkGenerator_snd_zero

/-- `hopfLinkGeneratorEquiv b` sends `a` to the generator at `x_a`. -/
@[simp]
theorem hopfLinkGeneratorEquiv_apply (a : Fin 4) :
    hopfLinkGeneratorEquiv b a = hopfLinkGenerator b a :=
  (rfl)

/-- The inverse of `hopfLinkGeneratorEquiv b` sends a generator to its intersection point. -/
@[simp]
theorem hopfLinkGeneratorEquiv_symm_apply (x : (hopfLink b).Generator) :
    (hopfLinkGeneratorEquiv b).symm x = x.2 0 :=
  (rfl)

/-- Distinct intersection points give distinct generators. -/
theorem hopfLinkGenerator_injective : Function.Injective (hopfLinkGenerator b) :=
  (hopfLinkGeneratorEquiv b).injective

/-- The generator chain of `hopfLinkGenerator b a` is supported at `x_a`. -/
@[simp 1100]
theorem generatorChain_hopfLinkGenerator (a q : Fin 4) :
    (hopfLink b).generatorChain (hopfLinkGenerator b a) q = if a = q then 1 else 0 := by
  rw [HeegaardIntersectionSystem.generatorChain_apply]
  simp [hopfLinkGenerator]

/-! ### Domains -/

/-- In `Fin 4`, `-1 = 3`. -/
private theorem neg_one_fin_four : (-1 : Fin 4) = 3 :=
  rfl

/-- The value of the `α`-boundary cycle condition of `hopfLink b` at the four points. -/
private theorem alphaArcBoundary_alphaBoundary_hopfLink (D : Fin 6 → ℤ) (q : Fin 4) :
    (hopfLink b).alphaArcBoundary ((hopfLink b).alphaBoundary D) q =
      ![D 4 + D 5 - D 0 - D 3, D 0 + D 1 - D 4 - D 5, D 4 + D 5 - D 1 - D 2,
        D 2 + D 3 - D 4 - D 5] q := by
  fin_cases q
  · simp [neg_one_fin_four]
    ring
  · simp
    ring
  · simp
    ring
  · simp
    ring

/-- The value of the `β`-boundary cycle condition of `hopfLink b` at the four points. -/
private theorem betaArcBoundary_betaBoundary_hopfLink (D : Fin 6 → ℤ) (q : Fin 4) :
    (hopfLink b).betaArcBoundary ((hopfLink b).betaBoundary D) q =
      -![D 4 + D 5 - D 0 - D 3, D 0 + D 1 - D 4 - D 5, D 4 + D 5 - D 1 - D 2,
        D 2 + D 3 - D 4 - D 5] q := by
  fin_cases q
  · simp [neg_one_fin_four]
    ring
  · simp
    ring
  · simp
    ring
  · simp
    ring

/-- A domain of `hopfLink b` joins `x_a` to `x_c` exactly when its multiplicities satisfy three
linear equations, one for each of the points `x₁`, `x₂`, `x₃`. -/
theorem isDomainBetween_hopfLink_iff (a c : Fin 4) (D : Fin 6 → ℤ) :
    (hopfLink b).IsDomainBetween (hopfLinkGenerator b a) (hopfLinkGenerator b c) D ↔
      D 0 + D 1 - D 4 - D 5 = (if c = 1 then 1 else 0) - (if a = 1 then 1 else 0) ∧
        D 4 + D 5 - D 1 - D 2 = (if c = 2 then 1 else 0) - (if a = 2 then 1 else 0) ∧
        D 2 + D 3 - D 4 - D 5 = (if c = 3 then 1 else 0) - (if a = 3 then 1 else 0) := by
  simp only [isDomainBetween_iff, funext_iff, alphaArcBoundary_alphaBoundary_hopfLink,
    betaArcBoundary_betaBoundary_hopfLink, Pi.sub_apply, generatorChain_hopfLinkGenerator]
  constructor
  · intro h
    have h1 := h.1 1
    have h2 := h.1 2
    have h3 := h.1 3
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
    exact ⟨h1.trans (by simp), h2.trans (by simp), h3.trans (by simp)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun q => ?_, fun q => ?_⟩ <;>
      fin_cases a <;> fin_cases c <;> fin_cases q <;> simp_all <;> omega

/-- The four bigons have two corners each, and the regions `M` and `O` four. -/
@[simp]
theorem cornerCount_hopfLink (r : Fin 6) : (hopfLink b).cornerCount r = ![2, 2, 2, 2, 4, 4] r := by
  simp only [cornerCount_eq_card, cornerRegion_eq, hopfLink_alphaLeft, hopfLink_alphaRight,
    hopfLink_alphaNext_symm_apply]
  revert r
  decide

/-- **The Maslov index of a domain of `hopfLink b`**, for regions that are disks: four times it is
twice the total multiplicity on the four bigons plus the multiplicities at the eight corners of
the two generators. -/
theorem four_mul_maslovIndex_hopfLink (a c : Fin 4) (D : Fin 6 → ℤ) :
    4 * (hopfLink b).maslovIndex 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) D =
      ((2 * (D 0 + D 1 + D 2 + D 3) +
          (![D 3 + D 0, D 0 + D 1, D 1 + D 2, D 2 + D 3] a + D 4 + D 5) +
          (![D 3 + D 0, D 0 + D 1, D 1 + D 2, D 2 + D 3] c + D 4 + D 5) : ℤ) : ℚ) := by
  have hp (q : Fin 4) : 4 * (hopfLink b).pointMeasure D q =
      ((![D 3 + D 0, D 0 + D 1, D 1 + D 2, D 2 + D 3] q + D 4 + D 5 : ℤ) : ℚ) := by
    fin_cases q <;> simp [pointMeasure_apply, neg_one_fin_four] <;> ring
  simp only [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
    hopfLinkGenerator_point, mul_add, hp, cornerCount_hopfLink,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-! ### The domains of Maslov index one -/

/-- The nonnegative domains of Maslov index one from `x_a` to `x_c`, as linear conditions on
their multiplicities. -/
private theorem mem_minusDomains_hopfLink_iff {a c : Fin 4} {D : Fin 6 → ℤ} :
    D ∈ (hopfLink b).minusDomains 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) ↔
      (D 0 + D 1 - D 4 - D 5 = (if c = 1 then 1 else 0) - (if a = 1 then 1 else 0) ∧
        D 4 + D 5 - D 1 - D 2 = (if c = 2 then 1 else 0) - (if a = 2 then 1 else 0) ∧
        D 2 + D 3 - D 4 - D 5 = (if c = 3 then 1 else 0) - (if a = 3 then 1 else 0)) ∧
      (0 ≤ D 0 ∧ 0 ≤ D 1 ∧ 0 ≤ D 2 ∧ 0 ≤ D 3 ∧ 0 ≤ D 4 ∧ 0 ≤ D 5) ∧
      2 * (D 0 + D 1 + D 2 + D 3) +
          (![D 3 + D 0, D 0 + D 1, D 1 + D 2, D 2 + D 3] a + D 4 + D 5) +
          (![D 3 + D 0, D 0 + D 1, D 1 + D 2, D 2 + D 3] c + D 4 + D 5) = 4 := by
  have hμ : (hopfLink b).maslovIndex 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) D = 1 ↔
      2 * (D 0 + D 1 + D 2 + D 3) +
          (![D 3 + D 0, D 0 + D 1, D 1 + D 2, D 2 + D 3] a + D 4 + D 5) +
          (![D 3 + D 0, D 0 + D 1, D 1 + D 2, D 2 + D 3] c + D 4 + D 5) = 4 := by
    rw [← mul_right_inj' (four_ne_zero (α := ℚ)), four_mul_maslovIndex_hopfLink, mul_one]
    norm_cast
  rw [mem_minusDomains_iff, isDomainBetween_hopfLink_iff, hμ, Pi.le_def]
  simp only [Fin.forall_fin_succ, Pi.zero_apply, IsEmpty.forall_iff, and_true, Fin.reduceSucc]

/-- The bigon `B₀` is the only nonnegative domain of Maslov index one from `x₀` to `x₁`. -/
@[simp]
theorem minusDomains_hopfLink_zero_one :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 0) (hopfLinkGenerator b 1) =
      {Pi.single 0 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon `B₃` is the only nonnegative domain of Maslov index one from `x₀` to `x₃`. -/
@[simp]
theorem minusDomains_hopfLink_zero_three :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 0) (hopfLinkGenerator b 3) =
      {Pi.single 3 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon `B₁` is the only nonnegative domain of Maslov index one from `x₂` to `x₁`. -/
@[simp]
theorem minusDomains_hopfLink_two_one :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 2) (hopfLinkGenerator b 1) =
      {Pi.single 1 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon `B₂` is the only nonnegative domain of Maslov index one from `x₂` to `x₃`. -/
@[simp]
theorem minusDomains_hopfLink_two_three :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 2) (hopfLinkGenerator b 3) =
      {Pi.single 2 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The two nonnegative domains of Maslov index one from `x₁` to `x₀` are the bigons `B₂ + M`
and `B₂ + O`: the two halves into which `β` cuts the complement of `B₀`. -/
@[simp]
theorem minusDomains_hopfLink_one_zero :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 1) (hopfLinkGenerator b 0) =
      {Pi.single 2 1 + Pi.single 4 1, Pi.single 2 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The two nonnegative domains of Maslov index one from `x₁` to `x₂` are `B₃ + M` and
`B₃ + O`. -/
@[simp]
theorem minusDomains_hopfLink_one_two :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 1) (hopfLinkGenerator b 2) =
      {Pi.single 3 1 + Pi.single 4 1, Pi.single 3 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The two nonnegative domains of Maslov index one from `x₃` to `x₀` are `B₁ + M` and
`B₁ + O`. -/
@[simp]
theorem minusDomains_hopfLink_three_zero :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 3) (hopfLinkGenerator b 0) =
      {Pi.single 1 1 + Pi.single 4 1, Pi.single 1 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The two nonnegative domains of Maslov index one from `x₃` to `x₂` are `B₀ + M` and
`B₀ + O`. -/
@[simp]
theorem minusDomains_hopfLink_three_two :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 3) (hopfLinkGenerator b 2) =
      {Pi.single 0 1 + Pi.single 4 1, Pi.single 0 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff]
  simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- No nonnegative domain of Maslov index one joins `x_a` to `x_c` when `c` is `a` or `a + 2`:
the Maslov index of a domain between them is even. -/
theorem minusDomains_hopfLink_eq_empty {a c : Fin 4} (h : c = a ∨ c = a + 2) :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  rw [mem_minusDomains_hopfLink_iff] at hD
  fin_cases a <;> fin_cases c <;> simp at h hD ⊢ <;> omega

/-- Summing over the two bigons `B + M` and `B + O` with the same bigon `B`. -/
private theorem finsum_mem_pair_hopfLink {M : Type*} [AddCommMonoid M] (f : (Fin 6 → ℤ) → M)
    (r : Fin 6) :
    ∑ᶠ D ∈ ({Pi.single r 1 + Pi.single 4 1, Pi.single r 1 + Pi.single 5 1} : Set (Fin 6 → ℤ)),
        f D = f (Pi.single r 1 + Pi.single 4 1) + f (Pi.single r 1 + Pi.single 5 1) :=
  finsum_mem_pair fun h => by simpa [Pi.single_apply] using congrFun h 4

/-! ### The full complex of the link -/

/-- The placement of the four basepoints of the Hopf link: the basepoint `t` lies in the bigon
`B_t`. The first component carries `w₁ = 0` and `z₁ = 2`, the second one `w₂ = 3` and
`z₂ = 1`. -/
def hopfLinkBasepoint : Fin 4 → Fin 6 :=
  ![0, 1, 2, 3]

@[simp]
theorem hopfLinkBasepoint_apply (t : Fin 4) : hopfLinkBasepoint t = ![0, 1, 2, 3] t :=
  (rfl)

open MvPolynomial

/-- **The full coefficients of the Hopf link diagram.** In the polynomial ring with one variable
`X_t` for each basepoint `t`, the full differential sends `x₀` to `X₀ x₁ + X₃ x₃` and `x₂` to
`X₁ x₁ + X₂ x₃`, and vanishes on `x₁` and `x₃`: the two domains of Maslov index one from `x₁` to
`x₀`, and from `x₃` to `x₂`, have the same multiplicities at the basepoints and cancel modulo
two, and likewise from `x₁` to `x₂` and from `x₃` to `x₀`. -/
theorem fullCoefficient_hopfLink (a c : Fin 4) :
    (hopfLink hopfLinkBasepoint).fullCoefficient 1 (hopfLinkGenerator _ a)
        (hopfLinkGenerator _ c) =
      ![![0, X 0, 0, X 3], ![0, 0, 0, 0], ![0, X 1, 0, X 2], ![0, 0, 0, 0]] a c := by
  fin_cases a <;> fin_cases c <;>
    simp [-Set.mem_insert_iff, -Set.mem_singleton_iff, fullCoefficient_def,
      minusDomains_hopfLink_eq_empty, finsum_mem_pair_hopfLink, finsum_mem_singleton,
      Fin.prod_univ_four, CharTwo.add_self_eq_zero]

/-- **The full differential of the Hopf link diagram squares to zero.** Every differential lands
in the span of `x₁` and `x₃`, on which it vanishes. -/
theorem fullDifferential_hopfLink_comp_self :
    (hopfLink hopfLinkBasepoint).fullDifferential 1 ∘ₗ
        (hopfLink hopfLinkBasepoint).fullDifferential 1 = 0 := by
  refine Finsupp.lhom_ext fun x r => Finsupp.ext fun y => ?_
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective y
  rw [LinearMap.comp_apply, fullDifferential_apply, Finsupp.sum_fintype _ _ (by simp),
    ← (hopfLinkGeneratorEquiv hopfLinkBasepoint).sum_comp, Fin.sum_univ_four]
  fin_cases a <;> fin_cases c <;> simp [fullCoefficient_hopfLink]

/-! ### Hat link Floer homology -/

/-- No nonnegative domain of Maslov index one between two generators avoids the four basepoints:
each such domain contains one of the four bigons. -/
@[simp]
theorem hatDomains_hopfLink (x y : (hopfLink hopfLinkBasepoint).Generator) :
    (hopfLink hopfLinkBasepoint).hatDomains 1 x y = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hD, hz, hnn, hμ⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective y
  have hm := mem_minusDomains_iff.mpr ⟨hD, hnn, hμ⟩
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkGeneratorEquiv_apply,
    mem_minusDomains_hopfLink_iff] at hm
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  simp only [hopfLink_basepoint, hopfLinkBasepoint_apply] at h0 h1 h2 h3
  fin_cases a <;> fin_cases c <;> simp at h0 h1 h2 h3 hm <;> omega

/-- **The hat link Floer differential of the Hopf link diagram vanishes**, so `HFL̂` of this
diagram has the four generators `x₀`, `x₁`, `x₂`, `x₃`, one in each Alexander bigrading. -/
@[simp]
theorem hatDifferential_hopfLink : (hopfLink hopfLinkBasepoint).hatDifferential 1 = 0 :=
  hatDifferential_eq_zero_iff.mpr fun x y =>
    hatCoefficient_eq_zero_of_hatDomains_eq_empty (hatDomains_hopfLink x y)

/-- The hat link Floer differential of the Hopf link diagram squares to zero, since it
vanishes. -/
theorem hatDifferential_hopfLink_comp_self :
    (hopfLink hopfLinkBasepoint).hatDifferential 1 ∘ₗ
        (hopfLink hopfLinkBasepoint).hatDifferential 1 = 0 := by
  rw [hatDifferential_hopfLink, LinearMap.zero_comp]

/-- **`HFL̂` of the Hopf link diagram has rank four.** -/
theorem finrank_homology_hatDifferential_hopfLink :
    Module.finrank (ZMod 2)
      (((hopfLink hopfLinkBasepoint).hatDifferential 1).homology
        hatDifferential_hopfLink_comp_self) = 4 := by
  rw [(((hopfLink hopfLinkBasepoint).hatDifferential 1).homologyEquivOfEqZero _
      hatDifferential_hopfLink).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_congr (hopfLinkGeneratorEquiv _).symm,
    Fintype.card_fin]

/-! ### The Alexander multigrading and the generalized Floer complexes -/

/-- The `w`'s of the two components of the Hopf link: `w₁ = 0` and `w₂ = 3`. -/
def hopfLinkWs : Fin 2 → Finset (Fin 4) :=
  ![{0}, {3}]

@[simp]
theorem hopfLinkWs_apply (q : Fin 2) : hopfLinkWs q = ![{0}, {3}] q :=
  (rfl)

/-- The `z`'s of the two components of the Hopf link: `z₁ = 2` and `z₂ = 1`. -/
def hopfLinkZs : Fin 2 → Finset (Fin 4) :=
  ![{2}, {1}]

@[simp]
theorem hopfLinkZs_apply (q : Fin 2) : hopfLinkZs q = ![{2}, {1}] q :=
  (rfl)

/-- The Alexander multigrading of the Hopf link diagram: the generators `x₀`, `x₁`, `x₂`, `x₃`
have the Alexander gradings `(0, 0)`, `(1, 0)`, `(1, 1)` and `(0, 1)`. These are the symmetric
gradings `(± 1/2, ± 1/2)` shifted by `1/2` to make them integers. -/
def hopfLinkAlexanderGrading (q : Fin 2) (x : (hopfLink hopfLinkBasepoint).Generator) : ℤ :=
  ![![0, 1, 1, 0], ![0, 0, 1, 1]] q ((hopfLink hopfLinkBasepoint).point x 0)

@[simp]
theorem hopfLinkAlexanderGrading_hopfLinkGenerator (q : Fin 2) (a : Fin 4) :
    hopfLinkAlexanderGrading q (hopfLinkGenerator _ a) = ![![0, 1, 1, 0], ![0, 0, 1, 1]] q a := by
  simp [hopfLinkAlexanderGrading]

/-- **The Alexander multigrading of the Hopf link.** For every domain `D` from `x` to `y`, the
difference of the Alexander gradings of `x` and `y` on the component `q` is
`∑_{z ∈ zs q} n_z(D) - ∑_{w ∈ ws q} n_w(D)`. -/
theorem hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading
    {x y : (hopfLink hopfLinkBasepoint).Generator} {D : Fin 6 → ℤ}
    (hD : (hopfLink hopfLinkBasepoint).IsDomainBetween x y D) (q : Fin 2) :
    hopfLinkAlexanderGrading q x - hopfLinkAlexanderGrading q y =
      (hopfLink hopfLinkBasepoint).componentAlexanderMultiplicity hopfLinkWs hopfLinkZs D q := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective y
  simp only [hopfLinkGeneratorEquiv_apply, hopfLinkAlexanderGrading_hopfLinkGenerator] at hD ⊢
  rw [isDomainBetween_hopfLink_iff] at hD
  fin_cases q <;> fin_cases a <;> fin_cases c <;>
    simp [hopfLinkWs, hopfLinkZs] at hD ⊢ <;> omega

/-- The power of `U_q` along a bigon containing the `w` of the component `q`, from a generator
of Alexander grading `0` to one of Alexander grading `1` on it. -/
private theorem pow_toNat_one_add_max_sub_max {M : Type*} [Monoid M] (x : M) (s : ℤ) :
    x ^ (1 + max (-s) 0 - max (1 - s) 0).toNat = if 1 ≤ s then x else 1 := by
  split_ifs with h
  · have hpow : (1 + max (-s) 0 - max (1 - s) 0).toNat = 1 := by omega
    simp [hpow]
  · have hpow : (1 + max (-s) 0 - max (1 - s) 0).toNat = 0 := by omega
    simp [hpow]

/-- The power of `U_q` along a bigon containing the `z` of the component `q`, from a generator
of Alexander grading `1` to one of Alexander grading `0` on it. -/
private theorem pow_toNat_max_sub_max {M : Type*} [Monoid M] (x : M) (s : ℤ) :
    x ^ (max (1 - s) 0 - max (-s) 0).toNat = if 1 ≤ s then 1 else x := by
  split_ifs with h
  · have hpow : (max (1 - s) 0 - max (-s) 0).toNat = 0 := by omega
    simp [hpow]
  · have hpow : (max (1 - s) 0 - max (-s) 0).toNat = 1 := by omega
    simp [hpow]

/-- **The generalized Floer coefficients of the Hopf link.** The differential of `A⁻(H, s)` sends
`x₀` to `U₁^{e₁} x₁ + U₂^{e₂} x₃` and `x₂` to `U₂^{1 - e₂} x₁ + U₁^{1 - e₁} x₃`, where `e_q` is
`1` when `s_q ≥ 1` and `0` otherwise, and vanishes on `x₁` and `x₃`. -/
theorem linkSurgeryCoefficient_hopfLink (s : Fin 2 → ℤ) (a c : Fin 4) :
    (hopfLink hopfLinkBasepoint).linkSurgeryCoefficient 1 hopfLinkWs hopfLinkAlexanderGrading s
        (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) =
      ![![0, if 1 ≤ s 0 then X 0 else 1, 0, if 1 ≤ s 1 then X 1 else 1], ![0, 0, 0, 0],
        ![0, if 1 ≤ s 1 then 1 else X 1, 0, if 1 ≤ s 0 then 1 else X 0], ![0, 0, 0, 0]] a c := by
  fin_cases a <;> fin_cases c <;>
    simp [-Set.mem_insert_iff, -Set.mem_singleton_iff, linkSurgeryCoefficient_def,
      minusDomains_hopfLink_eq_empty, finsum_mem_pair_hopfLink, finsum_mem_singleton,
      Fin.prod_univ_two, hopfLinkWs, CharTwo.add_self_eq_zero, pow_toNat_one_add_max_sub_max,
      pow_toNat_max_sub_max]

/-- **The generalized Floer complexes of the Hopf link are chain complexes**: for every `s`, the
differential of `A⁻(H, s)` squares to zero. -/
theorem linkSurgeryDifferential_hopfLink_comp_self (s : Fin 2 → ℤ) :
    (hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs hopfLinkAlexanderGrading s ∘ₗ
        (hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs
          hopfLinkAlexanderGrading s = 0 :=
  linkSurgeryDifferential_comp_self_eq_zero
    (hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading (y := _))
    fullDifferential_hopfLink_comp_self

/-- **The differential of `A⁻(H, s)` for the Hopf link.** The coefficients of `∂_s c` at `x₁`
and `x₃` are `c₀ U₁^{e₁} + c₂ U₂^{1 - e₂}` and `c₀ U₂^{e₂} + c₂ U₁^{1 - e₁}`, where `c_a` is the
coefficient of `x_a` in `c` and `e_q` is `1` when `s_q ≥ 1` and `0` otherwise; its coefficients
at `x₀` and `x₂` vanish. -/
theorem linkSurgeryDifferential_hopfLink_apply (s : Fin 2 → ℤ)
    (c : (hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) (e : Fin 4) :
    (hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs hopfLinkAlexanderGrading s
        c (hopfLinkGenerator _ e) =
      ![0, c (hopfLinkGenerator _ 0) * (if 1 ≤ s 0 then X 0 else 1) +
          c (hopfLinkGenerator _ 2) * (if 1 ≤ s 1 then 1 else X 1), 0,
        c (hopfLinkGenerator _ 0) * (if 1 ≤ s 1 then X 1 else 1) +
          c (hopfLinkGenerator _ 2) * (if 1 ≤ s 0 then 1 else X 0)] e := by
  rw [linkSurgeryDifferential_apply, Finsupp.sum_fintype _ _ (by simp),
    ← (hopfLinkGeneratorEquiv hopfLinkBasepoint).sum_comp, Fin.sum_univ_four]
  fin_cases e <;> simp [linkSurgeryCoefficient_hopfLink]

/-- `U₁ - U₂` is not zero. -/
private theorem X_zero_sub_X_one_ne_zero : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 :=
  sub_ne_zero.mpr ((X_injective (σ := Fin 2) (R := ZMod 2)).ne (by decide))

/-- **The cycles of `A⁻(H, s)` for the Hopf link** are the chains supported on `x₁` and `x₃`.
The two components of the differential on the span of `x₀` and `x₂` form a matrix of determinant
`U₁ - U₂`, which is not a zero divisor. -/
theorem mem_ker_linkSurgeryDifferential_hopfLink_iff (s : Fin 2 → ℤ)
    {c : (hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)} :
    c ∈ LinearMap.ker ((hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs
        hopfLinkAlexanderGrading s) ↔
      c (hopfLinkGenerator _ 0) = 0 ∧ c (hopfLinkGenerator _ 2) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := congr($h (hopfLinkGenerator _ 1))
    have h3 := congr($h (hopfLinkGenerator _ 3))
    simp only [linkSurgeryDifferential_hopfLink_apply, FunLike.coe_zero, Pi.zero_apply,
      Matrix.cons_val] at h1 h3
    -- The two components form the matrix `M` applied to `(c₀, c₂)`, and `det M = U₁ - U₂`.
    have hv := Matrix.eq_zero_of_mulVec_eq_zero (v := ![c (hopfLinkGenerator _ 0),
        c (hopfLinkGenerator _ 2)])
      (M := !![if 1 ≤ s 0 then X 0 else 1, if 1 ≤ s 1 then 1 else X 1;
        if 1 ≤ s 1 then X 1 else 1, if 1 ≤ s 0 then 1 else X 0]) (by
        rw [Matrix.det_fin_two_of]
        convert X_zero_sub_X_one_ne_zero using 1
        split_ifs <;> ring) (by
        funext i
        fin_cases i
        · simpa [mul_comm] using h1
        · simpa [mul_comm] using h3)
    exact ⟨congr_fun hv 0, congr_fun hv 1⟩
  · rintro ⟨h0, h2⟩
    refine Finsupp.ext fun y => ?_
    obtain ⟨e, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective y
    rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_hopfLink_apply, h0, h2]
    fin_cases e <;> simp

/-- The weights `(u, v)` of the coefficients of `x₁` and `x₃` in the homology class of a cycle of
`A⁻(H, s)`: `(U₁^{1 - e₁}, -U₂^{1 - e₂})` when `e₁ = 1` or `e₂ = 1`, and `(1, -1)` otherwise. -/
private noncomputable def hopfLinkHomologyWeight (s : Fin 2 → ℤ) :
    MvPolynomial (Fin 2) (ZMod 2) × MvPolynomial (Fin 2) (ZMod 2) :=
  if 1 ≤ s 0 ∨ 1 ≤ s 1 then ((if 1 ≤ s 0 then 1 else X 0), -(if 1 ≤ s 1 then 1 else X 1))
  else (1, -1)

/-- The class in `𝔽₂[U₁, U₂] ⧸ (U₁ - U₂)` of a chain `c` of `A⁻(H, s)`: the class of
`u c₁ + v c₃` for the weights `(u, v)` of `hopfLinkHomologyWeight s`. -/
private noncomputable def hopfLinkHomologyClass (s : Fin 2 → ℤ) :
    ((hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) →ₗ[
      MvPolynomial (Fin 2) (ZMod 2)]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} :=
  (Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}).mkQ ∘ₗ
    ((hopfLinkHomologyWeight s).1 • FunLike.evalLinearMap (MvPolynomial (Fin 2) (ZMod 2))
        ((hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
        (hopfLinkGenerator _ 1) +
      (hopfLinkHomologyWeight s).2 • FunLike.evalLinearMap (MvPolynomial (Fin 2) (ZMod 2))
        ((hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
        (hopfLinkGenerator _ 3))

private theorem hopfLinkHomologyClass_apply (s : Fin 2 → ℤ)
    (c : (hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    hopfLinkHomologyClass s c = Submodule.Quotient.mk
      ((hopfLinkHomologyWeight s).1 * c (hopfLinkGenerator _ 1) +
        (hopfLinkHomologyWeight s).2 * c (hopfLinkGenerator _ 3)) := by
  simp [hopfLinkHomologyClass]

/-- The class of a boundary is zero. -/
private theorem hopfLinkHomologyClass_linkSurgeryDifferential (s : Fin 2 → ℤ)
    (e : (hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    hopfLinkHomologyClass s ((hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs
      hopfLinkAlexanderGrading s e) = 0 := by
  rw [hopfLinkHomologyClass_apply, Submodule.Quotient.mk_eq_zero,
    linkSurgeryDifferential_hopfLink_apply, linkSurgeryDifferential_hopfLink_apply,
    Ideal.mem_span_singleton']
  simp only [hopfLinkHomologyWeight, Matrix.cons_val]
  by_cases h0 : 1 ≤ s 0 <;> by_cases h1 : 1 ≤ s 1 <;> simp only [h0, h1, ↓reduceIte, or_true,
    true_or, or_self]
  · exact ⟨e (hopfLinkGenerator _ 0), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 0), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 0), by ring⟩
  · exact ⟨-e (hopfLinkGenerator _ 2), by ring⟩

/-- A cycle of class zero is a boundary. -/
private theorem exists_linkSurgeryDifferential_hopfLink_eq (s : Fin 2 → ℤ)
    {z : (hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)}
    (hd : (hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs
      hopfLinkAlexanderGrading s z = 0)
    (hz : hopfLinkHomologyClass s z = 0) :
    ∃ e, (hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs
      hopfLinkAlexanderGrading s e = z := by
  obtain ⟨hz0, hz2⟩ := (mem_ker_linkSurgeryDifferential_hopfLink_iff s).mp hd
  rw [hopfLinkHomologyClass_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton'] at hz
  obtain ⟨k, hk⟩ := hz
  -- A preimage `e₀ x₀ + e₂ x₂`, from the coefficients `e₀` and `e₂`.
  suffices h : ∃ e₀ e₂ : MvPolynomial (Fin 2) (ZMod 2),
      e₀ * (if 1 ≤ s 0 then X 0 else 1) + e₂ * (if 1 ≤ s 1 then 1 else X 1) =
          z (hopfLinkGenerator _ 1) ∧
        e₀ * (if 1 ≤ s 1 then X 1 else 1) + e₂ * (if 1 ≤ s 0 then 1 else X 0) =
          z (hopfLinkGenerator _ 3) by
    obtain ⟨e₀, e₂, h1, h3⟩ := h
    refine ⟨Finsupp.single (hopfLinkGenerator _ 0) e₀ + Finsupp.single (hopfLinkGenerator _ 2) e₂,
      Finsupp.ext fun y => ?_⟩
    obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv hopfLinkBasepoint).surjective y
    rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_hopfLink_apply]
    fin_cases c <;>
      simp [hopfLinkGenerator_injective.eq_iff, hz0, hz2, ← h1, ← h3]
  simp only [hopfLinkHomologyWeight] at hk
  by_cases h0 : 1 ≤ s 0 <;> by_cases h1 : 1 ≤ s 1 <;>
    simp only [h0, h1, ↓reduceIte, or_true, true_or, or_self] at hk ⊢
  · exact ⟨k, z (hopfLinkGenerator _ 3) - X 1 * k, by linear_combination hk, by ring⟩
  · exact ⟨k, z (hopfLinkGenerator _ 3) - k, by linear_combination hk, by ring⟩
  · exact ⟨k, z (hopfLinkGenerator _ 1) - k, by ring, by linear_combination -hk⟩
  · exact ⟨z (hopfLinkGenerator _ 1) + k * X 1, -k, by ring, by linear_combination -hk⟩

/-- Every class of `𝔽₂[U₁, U₂] ⧸ (U₁ - U₂)` is the class of a cycle supported on `x₁` or on
`x₃`. -/
private theorem exists_linkSurgeryDifferential_hopfLink_eq_zero_hopfLinkHomologyClass_eq
    (s : Fin 2 → ℤ) (r : MvPolynomial (Fin 2) (ZMod 2) ⧸
      Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) :
    ∃ z, (hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs
      hopfLinkAlexanderGrading s z = 0 ∧ hopfLinkHomologyClass s z = r := by
  induction r using Submodule.Quotient.induction_on with
  | H r =>
  -- The chains `r x₁` and `-r x₃` are cycles.
  have hc (a : Fin 4) (ha : a = 1 ∨ a = 3) (r' : MvPolynomial (Fin 2) (ZMod 2)) :
      (hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs hopfLinkAlexanderGrading s
        (Finsupp.single (hopfLinkGenerator hopfLinkBasepoint a) r') = 0 := by
    rw [← LinearMap.mem_ker, mem_ker_linkSurgeryDifferential_hopfLink_iff]
    rcases ha with rfl | rfl <;> simp [hopfLinkGenerator_injective.eq_iff]
  by_cases h : 1 ≤ s 0 ∨ ¬ 1 ≤ s 1
  · refine ⟨_, hc 1 (Or.inl rfl) r, ?_⟩
    rw [hopfLinkHomologyClass_apply, hopfLinkHomologyWeight]
    rcases h with h | h <;> by_cases h0 : 1 ≤ s 0 <;>
      simp [h, h0, hopfLinkGenerator_injective.eq_iff]
  · refine ⟨_, hc 3 (Or.inr rfl) (-r), ?_⟩
    rw [not_or, not_not] at h
    rw [hopfLinkHomologyClass_apply, hopfLinkHomologyWeight]
    simp [h.1, h.2, hopfLinkGenerator_injective.eq_iff]

/-- **The homology of the generalized Floer complexes of the Hopf link.** For every `s`, the
homology of `A⁻(H, s)` is `𝔽₂[U₁, U₂] ⧸ (U₁ - U₂)`, a single tower on which the two variables act
alike. The cycles are the chains supported on `x₁` and `x₃`, and the class of `c₁ x₁ + c₃ x₃` is
the class of `u c₁ + v c₃`, with `(u, v) = (U₁^{1 - e₁}, -U₂^{1 - e₂})` when `s₁ ≥ 1` or
`s₂ ≥ 1`, and `(u, v) = (1, -1)` otherwise. -/
noncomputable def hopfLinkLinkSurgeryHomologyEquiv (s : Fin 2 → ℤ) :
    ((hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs hopfLinkAlexanderGrading
        s).homology (linkSurgeryDifferential_hopfLink_comp_self s) ≃ₗ[MvPolynomial (Fin 2) (ZMod 2)]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} :=
  LinearMap.homologyEquivOfExact _ _ (hopfLinkHomologyClass s)
    (hopfLinkHomologyClass_linkSurgeryDifferential s)
    (fun _ hd hz => exists_linkSurgeryDifferential_hopfLink_eq s hd hz)
    (exists_linkSurgeryDifferential_hopfLink_eq_zero_hopfLinkHomologyClass_eq s)

/-- `hopfLinkLinkSurgeryHomologyEquiv s` sends the class of a cycle `c₁ x₁ + c₃ x₃` of `A⁻(H, s)`
to the class of `u c₁ - v c₃`, with `(u, v) = (U₁^{1 - e₁}, U₂^{1 - e₂})` when `s₁ ≥ 1` or
`s₂ ≥ 1`, and `(u, v) = (1, 1)` otherwise. -/
@[simp]
theorem hopfLinkLinkSurgeryHomologyEquiv_mk (s : Fin 2 → ℤ)
    (z : LinearMap.ker ((hopfLink hopfLinkBasepoint).linkSurgeryDifferential 1 hopfLinkWs
      hopfLinkAlexanderGrading s)) :
    hopfLinkLinkSurgeryHomologyEquiv s (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      ((if 1 ≤ s 0 ∨ 1 ≤ s 1 then (if 1 ≤ s 0 then 1 else X 0) else 1) *
          (z : (hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
            (hopfLinkGenerator _ 1) -
        (if 1 ≤ s 0 ∨ 1 ≤ s 1 then (if 1 ≤ s 1 then 1 else X 1) else 1) *
          (z : (hopfLink hopfLinkBasepoint).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
            (hopfLinkGenerator _ 3)) := by
  rw [hopfLinkLinkSurgeryHomologyEquiv, LinearMap.homologyEquivOfExact_mk,
    hopfLinkHomologyClass_apply, hopfLinkHomologyWeight]
  congr 1
  split_ifs <;> ring

end HeegaardRegionSystem

end TauCeti
