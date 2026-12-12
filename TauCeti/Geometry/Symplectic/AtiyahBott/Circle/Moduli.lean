/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CircleHolonomy
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Basic
import TauCeti.Algebra.Module.Equiv.IntLinear

/-!
# The moduli torus of flat connections on the trivial circle bundle

The flat connections `d + i a` on the trivial circle bundle over a manifold `M` are the closed
real `1`-forms `a`, and the gauge group `C^∞(M, U(1))` acts on them by the translations
`a ↦ a - circleLogDeriv u` (`TauCeti.circleGaugeAction`). On a closed oriented surface they form
the zero level of the Atiyah–Bott moment map (`TauCeti.atiyahBottMoment_eq_zero_iff`). This file
computes the quotient, with no compactness or connectedness assumption:

`{flat connections} / C^∞(M, U(1)) ≃ H¹_dR(M) / 2π H¹(M; ℤ)`

(`TauCeti.flatCircleModuliEquiv`). Here `2π H¹(M; ℤ)` denotes the subgroup
`TauCeti.deRhamCohomology.circlePeriodLattice` of de Rham classes whose periods on the first
singular homology group `H₁(M; ℤ)` lie in `2πℤ`. The real logarithmic derivative of a smooth map
`u : M → U(1)` has periods `2π` times the winding numbers of `u`, and conversely every closed form
with periods in `2πℤ` is the real logarithmic derivative of a circle-valued map. So two flat
connections are gauge equivalent exactly when their classes differ by an element of the lattice
(`TauCeti.exists_circleGaugeAction_eq_iff`). Exact forms `df` are the infinitesimal part of this
identification: they are the real logarithmic derivatives of the maps `exp (i f)`.

On a closed oriented surface this quotient is the moduli space of flat `U(1)`-connections on the
trivial bundle. On a connected manifold every connection has the constant maps `U(1)` as its
stabilizer (`TauCeti.circleGaugeAction_apply_eq_self_iff`), so the gauge action is not effective.

**Holonomy.** The holonomy of `d + i a` around a class `z ∈ H₁(M; ℤ)` is `exp (i ∮_z a)`, that is,
the period `∮_z a` modulo `2π` (`TauCeti.deRhamCohomology.circleHolonomy`). Two flat connections
are gauge equivalent exactly when their holonomies agree around every class
(`TauCeti.exists_circleGaugeAction_eq_iff_forall_coe_homologyPeriodHom_eq`), so the moduli space
embeds into the homomorphisms `H₁(M; ℤ) → ℝ / 2πℤ` (`TauCeti.flatCircleHolonomy_injective`).
Reading periods modulo `2π`, and not modulo `1`, is what makes this true: the lattice
`2π H¹(M; ℤ)` is `2π` times the integral classes
(`TauCeti.deRhamCohomology.circlePeriodLattice_eq_map_integralLattice`).

**Holonomy representations.** If `M` is path-connected and σ-compact and `H₁(M; ℤ)` is projective,
equivalently free, every homomorphism `H₁(M; ℤ) → ℝ / 2πℤ` is the holonomy of a flat connection
(`TauCeti.flatCircleHolonomy_surjective`): lift it to a real homomorphism and realize that as the
periods of a closed form by the de Rham theorem in degree one. So the moduli space is
`Hom(H₁(M; ℤ), U(1)) = Hom(π₁(M), U(1))` (`TauCeti.flatCircleHolonomyEquiv`). Without freeness the
holonomy misses the characters that are nontrivial on torsion classes.

**The torus.** If moreover `M` is path-connected and σ-compact with finitely generated
`H₁(M; ℤ)`, the holonomies around the integral homology classes `c₁, …, c_b`,
`b = dim H¹_dR(M)` (`TauCeti.deRhamCohomology.integralHomologyClass`), identify the moduli space
with the torus `(ℝ / 2πℤ)^b` (`TauCeti.flatCircleModuliTorusEquiv`). This applies to every
compact connected boundaryless manifold
(`TauCeti.nonempty_flatCircleModuli_addEquiv_of_compactSpace`), in particular to a closed
connected oriented surface. The equivalences are of additive groups; no topology on the moduli
space is constructed here.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (flat connections modulo gauge, and the torus of
  flat `U(1)`-connections).
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff Real

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (I M) in
/-- The real logarithmic derivatives of the smooth circle-valued maps, as a subgroup of the
closed `1`-forms: the gauge orbit of the trivial connection. -/
def circleLogDerivSubgroup : AddSubgroup (closedForms I M 1) where
  carrier := {a | ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, u.circleLogDeriv = a.val}
  add_mem' {a b} := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by rw [ContMDiffMap.circleLogDeriv_mul, hu, hv, Submodule.coe_add]⟩
  zero_mem' := ⟨1, by rw [ContMDiffMap.circleLogDeriv_one, Submodule.coe_zero]⟩
  neg_mem' {a} := by
    rintro ⟨u, hu⟩
    exact ⟨u⁻¹, by rw [ContMDiffMap.circleLogDeriv_inv, hu, Submodule.coe_neg]⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp]
theorem mem_circleLogDerivSubgroup_iff {a : closedForms I M 1} :
    a ∈ circleLogDerivSubgroup I M ↔ ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, u.circleLogDeriv = a.val :=
  Iff.rfl

/-- **The real logarithmic derivatives are the closed forms with periods in `2πℤ`.** A closed
`1`-form is the real logarithmic derivative of a smooth circle-valued map exactly when its de Rham
class lies in `2π H¹(M; ℤ)`. -/
theorem mem_circleLogDerivSubgroup_iff_mk_mem_circlePeriodLattice {a : closedForms I M 1} :
    a ∈ circleLogDerivSubgroup I M ↔
      deRhamCohomology.mk I 1 a ∈ deRhamCohomology.circlePeriodLattice I M := by
  rw [mem_circleLogDerivSubgroup_iff, deRhamCohomology.mk_mem_circlePeriodLattice_iff]

/-- **Gauge equivalence of flat connections.** Two flat connections `a` and `b` on the trivial
circle bundle are related by a gauge transformation exactly when their de Rham classes differ by
an element of `2π H¹(M; ℤ)`. -/
theorem exists_circleGaugeAction_eq_iff {a b : closedForms I M 1} :
    (∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, circleGaugeAction u a.val = b.val) ↔
      deRhamCohomology.mk I 1 a - deRhamCohomology.mk I 1 b ∈
        deRhamCohomology.circlePeriodLattice I M := by
  rw [← map_sub, ← mem_circleLogDerivSubgroup_iff_mk_mem_circlePeriodLattice,
    mem_circleLogDerivSubgroup_iff]
  refine exists_congr fun u ↦ ?_
  rw [circleGaugeAction_apply, Submodule.coe_sub, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
    eq_comm]

/-- Two flat connections define the same gauge orbit exactly when a gauge transformation relates
them. -/
theorem circleLogDerivSubgroup_mk_eq_mk_iff {a b : closedForms I M 1} :
    (QuotientAddGroup.mk a : closedForms I M 1 ⧸ circleLogDerivSubgroup I M) =
        QuotientAddGroup.mk b ↔
      ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, circleGaugeAction u a.val = b.val := by
  have hab : -a + b = -(a - b) := by abel
  rw [QuotientAddGroup.eq, hab, AddSubgroup.neg_mem_iff,
    mem_circleLogDerivSubgroup_iff_mk_mem_circlePeriodLattice, exists_circleGaugeAction_eq_iff,
    ← map_sub]

/-- The map from flat connections to `H¹_dR(M) / 2π H¹(M; ℤ)` taking `a` to its de Rham class. -/
private def flatCircleModuliMap :
    closedForms I M 1 →+ deRhamCohomology I M 1 ⧸ deRhamCohomology.circlePeriodLattice I M :=
  (QuotientAddGroup.mk' _).comp (deRhamCohomology.mk I 1).toAddMonoidHom

private theorem flatCircleModuliMap_surjective :
    Function.Surjective (flatCircleModuliMap (I := I) (M := M)) :=
  (QuotientAddGroup.mk'_surjective _).comp (deRhamCohomology.mk_surjective I 1)

private theorem circleLogDerivSubgroup_eq_ker_flatCircleModuliMap :
    circleLogDerivSubgroup I M = (flatCircleModuliMap (I := I) (M := M)).ker := by
  ext a
  rw [AddMonoidHom.mem_ker, flatCircleModuliMap, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    mem_circleLogDerivSubgroup_iff_mk_mem_circlePeriodLattice, LinearMap.toAddMonoidHom_coe]

variable (I M) in
/-- **Flat circle connections modulo gauge.** Taking de Rham classes identifies, as additive
groups, the gauge orbits of flat connections on the trivial circle bundle over `M` with
`H¹_dR(M) / 2π H¹(M; ℤ)`. For a closed surface `M` this quotient is the moduli torus of flat
`U(1)`-connections; no topology on it is constructed here. -/
def flatCircleModuliEquiv :
    closedForms I M 1 ⧸ circleLogDerivSubgroup I M ≃+
      deRhamCohomology I M 1 ⧸ deRhamCohomology.circlePeriodLattice I M :=
  QuotientAddGroup.liftEquiv (circleLogDerivSubgroup I M) flatCircleModuliMap_surjective
    circleLogDerivSubgroup_eq_ker_flatCircleModuliMap

@[simp]
theorem flatCircleModuliEquiv_mk (a : closedForms I M 1) :
    flatCircleModuliEquiv I M (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (deRhamCohomology.mk I 1 a) := by
  simp [flatCircleModuliEquiv, flatCircleModuliMap]

/-! ### Holonomy -/

/-- **Flat connections are gauge equivalent exactly when they have the same holonomy.** Two flat
connections `a` and `b` on the trivial circle bundle are related by a gauge transformation exactly
when `∮_z a ≡ ∮_z b` modulo `2π` for every class `z ∈ H₁(M; ℤ)`. -/
theorem exists_circleGaugeAction_eq_iff_forall_coe_homologyPeriodHom_eq
    {a b : closedForms I M 1} :
    (∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, circleGaugeAction u a.val = b.val) ↔
      ∀ z, ((homologyPeriodHom (a.val : RoughForm I M ℝ 1) z : ℝ) : AddCircle (2 * π)) =
        (homologyPeriodHom (b.val : RoughForm I M ℝ 1) z : ℝ) := by
  rw [exists_circleGaugeAction_eq_iff,
    ← deRhamCohomology.circleHolonomy_eq_circleHolonomy_iff, DFunLike.ext_iff]
  simp only [deRhamCohomology.circleHolonomy_apply, deRhamCohomology.homologyPeriod_mk]

variable (I M) in
/-- The **holonomy of a flat connection modulo gauge**: the gauge orbit of `d + i a` goes to the
homomorphism `z ↦ ∮_z a` modulo `2π` on `H₁(M; ℤ)`. -/
def flatCircleHolonomy :
    closedForms I M 1 ⧸ circleLogDerivSubgroup I M →+
      ((singularChains ℤ).obj (.of M)).homology 1 →+ AddCircle (2 * π) :=
  (deRhamCohomology.quotientCircleHolonomy I M).comp (flatCircleModuliEquiv I M).toAddMonoidHom

@[simp]
theorem flatCircleHolonomy_mk_apply (a : closedForms I M 1)
    (z : ((singularChains ℤ).obj (.of M)).homology 1) :
    flatCircleHolonomy I M (QuotientAddGroup.mk a) z =
      ((homologyPeriodHom (a.val : RoughForm I M ℝ 1) z : ℝ) : AddCircle (2 * π)) := by
  simp [flatCircleHolonomy]

/-- **A flat connection modulo gauge is determined by its holonomy.** -/
theorem flatCircleHolonomy_injective : Function.Injective (flatCircleHolonomy I M) :=
  deRhamCohomology.quotientCircleHolonomy_injective.comp (flatCircleModuliEquiv I M).injective

section Surjective

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [Module.Projective ℤ (((singularChains ℤ).obj (.of M)).homology 1)]

/-- **Every circle-valued homomorphism of a free first homology group is a holonomy.** On a
path-connected σ-compact manifold whose first integral homology group `H₁(M; ℤ)` is projective
(equivalently free), every homomorphism `H₁(M; ℤ) → ℝ / 2πℤ` is the holonomy of a flat connection
on the trivial circle bundle. Without this hypothesis it fails: the holonomy of such a connection
is a period modulo `2π`, so it vanishes on the torsion of `H₁(M; ℤ)`. -/
theorem flatCircleHolonomy_surjective : Function.Surjective (flatCircleHolonomy I M) := by
  intro f
  -- Lift `f` through `ℝ → ℝ / 2πℤ`, using that `H₁(M; ℤ)` is projective, then realize the lift as
  -- the periods of a closed form by the de Rham theorem in degree one.
  obtain ⟨h, hh⟩ := Module.projective_lifting_property
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * π))).toIntLinearMap
    (intLinearMapAddEquivAddMonoidHom.symm f)
    (QuotientAddGroup.mk'_surjective _)
  obtain ⟨c, hc⟩ := deRhamCohomology.homologyPeriod_surjective (I := I) (M := M) h.toAddMonoidHom
  obtain ⟨a, rfl⟩ := deRhamCohomology.mk_surjective I 1 c
  refine ⟨QuotientAddGroup.mk a, AddMonoidHom.ext fun z ↦ ?_⟩
  rw [flatCircleHolonomy_mk_apply, ← deRhamCohomology.homologyPeriod_mk, hc]
  exact (LinearMap.congr_fun hh z).trans (intLinearMapAddEquivAddMonoidHom_symm_apply_apply f z)

variable (I M) in
/-- **Flat circle connections modulo gauge are the homomorphisms `H₁(M; ℤ) → U(1)`.** On a
path-connected σ-compact manifold with projective (equivalently free) first integral homology, the
holonomy identifies the gauge orbits of flat connections on the trivial circle bundle with the
homomorphisms `H₁(M; ℤ) → ℝ / 2πℤ`, that is, with `Hom(π₁(M), U(1))`. -/
def flatCircleHolonomyEquiv :
    closedForms I M 1 ⧸ circleLogDerivSubgroup I M ≃+
      (((singularChains ℤ).obj (.of M)).homology 1 →+ AddCircle (2 * π)) :=
  AddEquiv.ofBijective (flatCircleHolonomy I M)
    ⟨flatCircleHolonomy_injective, flatCircleHolonomy_surjective⟩

@[simp]
theorem flatCircleHolonomyEquiv_apply (x : closedForms I M 1 ⧸ circleLogDerivSubgroup I M) :
    flatCircleHolonomyEquiv I M x = flatCircleHolonomy I M x :=
  (rfl)

end Surjective

/-! ### The moduli torus -/

section Torus

variable [SigmaCompactSpace M] [PathConnectedSpace M]

variable (I M) in
/-- **Flat circle connections modulo gauge form a torus of dimension `b = dim H¹_dR(M)`.** On a
path-connected σ-compact manifold with finitely generated `H₁(M; ℤ)`, the holonomies around the
integral homology classes `c₁, …, c_b` identify the gauge orbits of flat connections on the trivial
circle bundle with `(ℝ / 2πℤ)^b`. -/
def flatCircleModuliTorusEquiv [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)] :
    closedForms I M 1 ⧸ circleLogDerivSubgroup I M ≃+
      (Fin (Module.finrank ℝ (deRhamCohomology I M 1)) → AddCircle (2 * π)) :=
  (flatCircleModuliEquiv I M).trans (deRhamCohomology.quotientCirclePeriodLatticeEquiv I M)

/-- The torus coordinates of the gauge orbit of `d + i a` are the periods of `a` modulo `2π` on the
integral homology classes. -/
@[simp]
theorem flatCircleModuliTorusEquiv_mk [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]
    (a : closedForms I M 1) (i : Fin (Module.finrank ℝ (deRhamCohomology I M 1))) :
    flatCircleModuliTorusEquiv I M (QuotientAddGroup.mk a) i =
      ((homologyPeriodHom (a.val : RoughForm I M ℝ 1)
        (deRhamCohomology.integralHomologyClass I M i) : ℝ) : AddCircle (2 * π)) := by
  simp [flatCircleModuliTorusEquiv]

end Torus

variable (I M) in
/-- **On a compact connected boundaryless manifold, flat circle connections modulo gauge form the
torus `(ℝ / 2πℤ)^b`**, `b = dim H¹_dR(M)`: the first integral homology is finitely generated, so
`TauCeti.flatCircleModuliTorusEquiv` applies. -/
theorem nonempty_flatCircleModuli_addEquiv_of_compactSpace [I.Boundaryless] [CompactSpace M]
    [PathConnectedSpace M] :
    Nonempty (closedForms I M 1 ⧸ circleLogDerivSubgroup I M ≃+
      (Fin (Module.finrank ℝ (deRhamCohomology I M 1)) → AddCircle (2 * π))) :=
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold I 1
  ⟨flatCircleModuliTorusEquiv I M⟩

end TauCeti
