/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.IntegralLattice

/-!
# Circle holonomy of first de Rham classes and the torus `H¹_dR(M) / 2π H¹(M; ℤ)`

A closed real `1`-form `a` on a manifold `M` is a flat connection `d + i a` on the trivial circle
bundle, and its holonomy around a loop `z` is `exp (i ∮_z a)`: the period `∮_z a` read modulo
`2π`. This file studies this reduction of periods modulo `2π` on the first de Rham cohomology.

The **circle holonomy** of a class `c ∈ H¹_dR(M)` (`TauCeti.deRhamCohomology.circleHolonomy`) is
the homomorphism `H₁(M; ℤ) → ℝ / 2πℤ` sending a class `z` to the period `⟨c, z⟩` modulo `2π`. Its
kernel is the lattice `2π H¹(M; ℤ)` of classes with periods in `2πℤ`
(`TauCeti.deRhamCohomology.ker_circleHolonomy`), so two classes have the same holonomy exactly
when they differ by an element of this lattice
(`TauCeti.deRhamCohomology.circleHolonomy_eq_circleHolonomy_iff`), and the holonomy is injective
on `H¹_dR(M) / 2π H¹(M; ℤ)`
(`TauCeti.deRhamCohomology.quotientCircleHolonomy_injective`).

The lattice `TauCeti.deRhamCohomology.circlePeriodLattice` is defined through periods in `2πℤ`.
It is `2π` times the integral lattice `TauCeti.deRhamCohomology.integralLattice` of classes with
integer periods (`TauCeti.deRhamCohomology.circlePeriodLattice_eq_map_integralLattice`), so the
factor `2π` cannot be dropped: a class whose periods are integers but not multiples of `2π` has
nontrivial holonomy.

When `M` is path-connected and σ-compact and `H₁(M; ℤ)` is finitely generated, for instance when
`M` is a compact connected boundaryless manifold, the integral lattice is the `ℤ`-span of the
integral basis `θ₁, …, θ_b` of `H¹_dR(M)`, `b = dim H¹_dR(M)`, whose coordinates are the periods
on the integral homology classes `c₁, …, c_b ∈ H₁(M; ℤ)`
(`TauCeti.deRhamCohomology.integralBasis`). Hence the holonomies around `c₁, …, c_b` identify the
quotient with a torus of dimension `b`:

`H¹_dR(M) / 2π H¹(M; ℤ) ≃ (ℝ / 2πℤ)^b`

(`TauCeti.deRhamCohomology.quotientCirclePeriodLatticeEquiv`). This is the torus of flat
`U(1)`-connections on the trivial bundle modulo gauge, by
`TauCeti.flatCircleModuliEquiv`.

## Main definitions

* `TauCeti.deRhamCohomology.circleHolonomy`: the periods of a class modulo `2π`.
* `TauCeti.deRhamCohomology.quotientCircleHolonomy`: the circle holonomy on
  `H¹_dR(M) / 2π H¹(M; ℤ)`.
* `TauCeti.deRhamCohomology.quotientCirclePeriodLatticeEquiv`: the identification
  `H¹_dR(M) / 2π H¹(M; ℤ) ≃ (ℝ / 2πℤ)^b` by the holonomies around the integral homology classes.

## Main results

* `TauCeti.deRhamCohomology.ker_circleHolonomy`: the classes with trivial holonomy are the
  lattice `2π H¹(M; ℤ)`.
* `TauCeti.deRhamCohomology.circlePeriodLattice_eq_map_integralLattice`: this lattice is `2π`
  times the integral lattice.
* `TauCeti.deRhamCohomology.quotientCircleHolonomy_injective`: a class modulo the lattice is
  determined by its holonomy.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the torus of flat `U(1)`-connections).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (integral de Rham classes).
-/

public section

noncomputable section

open CategoryTheory Module Submodule
open scoped ContDiff Manifold Real

namespace TauCeti

namespace deRhamCohomology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-! ### Holonomy modulo `2π` -/

variable (I M) in
/-- The **circle holonomy** of a first de Rham class `c`: the homomorphism `H₁(M; ℤ) → ℝ / 2πℤ`
taking a class `z` to the period `⟨c, z⟩` modulo `2π`. For the class of a closed form `a` this is
the holonomy `exp (i ∮_z a)` of the flat connection `d + i a` on the trivial circle bundle. -/
def circleHolonomy :
    deRhamCohomology I M 1 →+
      ((singularChains ℤ).obj (.of M)).homology 1 →+ AddCircle (2 * π) :=
  (AddMonoidHom.compHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * π)))).comp
    (homologyPeriod (I := I) (M := M)).toAddMonoidHom

@[simp]
theorem circleHolonomy_apply (c : deRhamCohomology I M 1)
    (z : ((singularChains ℤ).obj (.of M)).homology 1) :
    circleHolonomy I M c z = (homologyPeriod c z : AddCircle (2 * π)) :=
  (rfl)

variable (I M) in
/-- **The classes with trivial holonomy are the lattice `2π H¹(M; ℤ)`** of classes whose periods
lie in `2πℤ`. -/
theorem ker_circleHolonomy : (circleHolonomy I M).ker = circlePeriodLattice I M := by
  ext c
  rw [AddMonoidHom.mem_ker, mem_circlePeriodLattice_iff, DFunLike.ext_iff]
  refine forall_congr' fun z ↦ ?_
  rw [circleHolonomy_apply, AddMonoidHom.zero_apply, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_comm]

/-- Two classes have the same holonomy exactly when they differ by an element of the lattice
`2π H¹(M; ℤ)`. -/
theorem circleHolonomy_eq_circleHolonomy_iff {c d : deRhamCohomology I M 1} :
    circleHolonomy I M c = circleHolonomy I M d ↔ c - d ∈ circlePeriodLattice I M := by
  rw [← ker_circleHolonomy, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

variable (I M) in
/-- The circle holonomy on the quotient `H¹_dR(M) / 2π H¹(M; ℤ)`. -/
def quotientCircleHolonomy :
    deRhamCohomology I M 1 ⧸ circlePeriodLattice I M →+
      ((singularChains ℤ).obj (.of M)).homology 1 →+ AddCircle (2 * π) :=
  QuotientAddGroup.lift (circlePeriodLattice I M) (circleHolonomy I M)
    (ker_circleHolonomy I M).ge

@[simp]
theorem quotientCircleHolonomy_mk (c : deRhamCohomology I M 1) :
    quotientCircleHolonomy I M (QuotientAddGroup.mk c) = circleHolonomy I M c :=
  (rfl)

/-- **A class modulo `2π H¹(M; ℤ)` is determined by its holonomy.** -/
theorem quotientCircleHolonomy_injective :
    Function.Injective (quotientCircleHolonomy I M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rwa [quotientCircleHolonomy_mk, ← AddMonoidHom.mem_ker, ker_circleHolonomy,
      ← QuotientAddGroup.eq_zero_iff] at hx

/-! ### The lattice `2π H¹(M; ℤ)` -/

/-- **The lattice `2π H¹(M; ℤ)` is `2π` times the integral lattice**: a class has periods in
`2πℤ` exactly when `(2π)⁻¹` times it has integer periods. -/
theorem mem_circlePeriodLattice_iff_inv_smul_mem_integralLattice
    {c : deRhamCohomology I M 1} :
    c ∈ circlePeriodLattice I M ↔ (2 * π)⁻¹ • c ∈ integralLattice I M := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  simp only [mem_circlePeriodLattice_iff, mem_integralLattice, map_smul,
    AddMonoidHom.smul_apply, smul_eq_mul]
  refine forall_congr' fun z ↦ exists_congr fun n ↦ ?_
  rw [inv_mul_eq_iff_eq_mul₀ h2π, mul_comm]

/-- A multiple `2π x` lies in `2π H¹(M; ℤ)` exactly when `x` is integral. -/
theorem two_pi_smul_mem_circlePeriodLattice_iff {x : deRhamCohomology I M 1} :
    (2 * π) • x ∈ circlePeriodLattice I M ↔ x ∈ integralLattice I M := by
  rw [mem_circlePeriodLattice_iff_inv_smul_mem_integralLattice, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

variable (I M) in
/-- **`2π H¹(M; ℤ)` is the image of the integral lattice under multiplication by `2π`.** -/
theorem circlePeriodLattice_eq_map_integralLattice :
    circlePeriodLattice I M =
      (integralLattice I M).toAddSubgroup.map
        (smulAddHom ℝ (deRhamCohomology I M 1) (2 * π)) := by
  ext c
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
    smulAddHom_apply]
  refine ⟨fun hc ↦ ⟨(2 * π)⁻¹ • c, mem_circlePeriodLattice_iff_inv_smul_mem_integralLattice.1 hc,
    ?_⟩, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  · rintro ⟨x, hx, rfl⟩
    exact two_pi_smul_mem_circlePeriodLattice_iff.2 hx

/-! ### The torus `H¹_dR(M) / 2π H¹(M; ℤ)` -/

section Torus

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

variable (I M) in
/-- The holonomies of a class around the integral homology classes `c₁, …, c_b`. -/
private def circleHolonomyCoordinates :
    deRhamCohomology I M 1 →+ (Fin (finrank ℝ (deRhamCohomology I M 1)) → AddCircle (2 * π)) :=
  AddMonoidHom.pi fun i ↦ (AddMonoidHom.eval (integralHomologyClass I M i)).comp
    (circleHolonomy I M)

private theorem circleHolonomyCoordinates_apply (c : deRhamCohomology I M 1)
    (i : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    circleHolonomyCoordinates I M c i =
      (homologyPeriod c (integralHomologyClass I M i) : AddCircle (2 * π)) :=
  (rfl)

private theorem surjective_circleHolonomyCoordinates :
    Function.Surjective (circleHolonomyCoordinates I M) := by
  intro t
  -- Lift each angle to a real number and take the class with these coordinates.
  choose r hr using fun i ↦ QuotientAddGroup.mk_surjective (t i)
  refine ⟨(integralBasis I M).equivFun.symm r, funext fun i ↦ ?_⟩
  rw [circleHolonomyCoordinates_apply, ← integralBasis_repr_apply, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, ← hr]

private theorem circlePeriodLattice_eq_ker_circleHolonomyCoordinates :
    circlePeriodLattice I M = (circleHolonomyCoordinates I M).ker := by
  ext c
  rw [AddMonoidHom.mem_ker, mem_circlePeriodLattice_iff_inv_smul_mem_integralLattice,
    mem_integralLattice_iff_integralBasis_repr, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  simp only [circleHolonomyCoordinates_apply, map_smul, Finsupp.smul_apply,
    integralBasis_repr_apply, smul_eq_mul, Pi.zero_apply, AddCircle.coe_eq_zero_iff, zsmul_eq_mul]
  refine exists_congr fun n ↦ ?_
  rw [inv_mul_eq_iff_eq_mul₀ h2π, mul_comm, eq_comm]

variable (I M) in
/-- **`H¹_dR(M) / 2π H¹(M; ℤ)` is a torus of dimension `b = dim H¹_dR(M)`.** On a path-connected
σ-compact manifold with finitely generated first integral homology, for instance a compact
connected boundaryless manifold, the holonomies around the integral homology classes
`c₁, …, c_b` identify the quotient with `(ℝ / 2πℤ)^b`. -/
def quotientCirclePeriodLatticeEquiv :
    deRhamCohomology I M 1 ⧸ circlePeriodLattice I M ≃+
      (Fin (finrank ℝ (deRhamCohomology I M 1)) → AddCircle (2 * π)) :=
  QuotientAddGroup.liftEquiv (circlePeriodLattice I M) surjective_circleHolonomyCoordinates
    circlePeriodLattice_eq_ker_circleHolonomyCoordinates

/-- The coordinates of a class in the torus `(ℝ / 2πℤ)^b` are its holonomies around the integral
homology classes. -/
@[simp]
theorem quotientCirclePeriodLatticeEquiv_mk (c : deRhamCohomology I M 1)
    (i : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    quotientCirclePeriodLatticeEquiv I M (QuotientAddGroup.mk c) i =
      circleHolonomy I M c (integralHomologyClass I M i) :=
  (rfl)

end Torus

end deRhamCohomology

end TauCeti
