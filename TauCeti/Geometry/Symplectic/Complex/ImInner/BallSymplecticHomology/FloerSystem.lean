/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.BallSymplecticHomology.Basic
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Continuation.Monotone
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The Floer continuation system of the ball, and `SH_*(D²ⁿ) = 0`

Let `G` be a nonzero complex inner product space of complex dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫_ℂ`; for `G = ℂⁿ` this is the completion of the ball `D²ⁿ`. The symplectic homology of
the ball is the direct limit over slopes `a → ∞` of the Floer homology of the Hamiltonians
`a ‖z‖²`, `a ∉ π ℤ`, along the continuation maps. This file computes the mod-two counts of Floer
trajectories and of continuation cylinders of these Hamiltonians, assembles them into a
continuation system (`TauCeti.ContinuationSystem.mulNormSq`), and concludes that the direct limit
vanishes.

* **Generators.** For `a ∉ π ℤ` the only one-periodic orbit is the constant orbit at the origin
  (`TauCeti.periodicOrbitsIn_mul_norm_sq`), of Floer degree `-n (2 ⌊a / π⌋ + 1)`
  (`TauCeti.floerDegree_mul_norm_sq`). So the Floer differential vanishes
  (`TauCeti.floerMatrix_mul_norm_sq`), and Floer homology is one-dimensional, in this degree
  (`TauCeti.finrank_homology_floerComplex_mul_norm_sq`).
* **Continuation cylinders.** For slopes `a ≤ b` the continuation homotopy from `a ‖z‖²` to
  `b ‖z‖²` is monotone, and the origin is an orbit of action zero of each of its Hamiltonians. By
  the rigidity of monotone continuation cylinders between orbits of equal action, the only
  continuation cylinder from the origin to itself is the constant one
  (`TauCeti.connectingCylinderSet_continuationHomotopy_mul_norm_sq`). This holds for every smooth
  family of tame almost complex structures that is cylindrical near the ends, and for cylinders with
  values in all of `G`.
* **Continuation matrix.** So the entry of the continuation matrix is `1` if no multiple of `π` lies
  between `a` and `b`, and `0` otherwise, since then the Conley–Zehnder indices of the two
  generators differ (`TauCeti.continuationMatrix_continuationHomotopy_mul_norm_sq_apply`).
* **The system.** These matrices compose strictly
  (`TauCeti.mulNormSqContinuationCocycle_comp`), and the matrix from a slope to itself is the
  identity (`TauCeti.mulNormSqContinuationCocycle_self`). They define a continuation system over
  every preorder with a monotone family of slopes outside `π ℤ`.
* **The direct limit.** The system is graded by the Hamiltonians `a i ‖z‖²`
  (`TauCeti.ContinuationSystem.isGradedByMulNormSq_mulNormSq`), so its indices escape upwards when
  the slopes are unbounded, and its direct limit vanishes
  (`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_mulNormSq`), in particular over
  the set of all slopes outside `π ℤ`
  (`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_mulNormSq_nonresonant`).

**Coefficients.** The counts are taken modulo two and pushed into a differential graded algebra
`(𝒜, d)` over `ZMod 2`, and the coefficients are a differential graded right `𝒜`-module. The
vanishing theorems assume `𝒜` concentrated in cohomological degrees `≤ 0`, as for the chains on a
based loop space. The case `𝒜 = ZMod 2` in degree zero is the classical symplectic homology with
`ZMod 2` coefficients.

**What is counted.** The entries count all solutions, and no regularity is assumed or proved; the
almost complex structures are not required to be periodic in `t`. If a multiple of `π` lies between
`a` and `b`, the constant cylinder at the origin still solves the continuation equation, but its two
ends have different indices, so the continuation matrix does not count it. Only cylinders between
orbits of the same index are counted; a continuation cocycle over an algebra in degrees `≤ 0` has no
other nonzero entries here, because the index never decreases along the slopes. That this system
computes an invariant of the ball, independent of the choice of Hamiltonians, belongs to the theory
of symplectic homology of Liouville domains and is not addressed here.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3 (the direct limit over slopes, and the symplectic cohomology of the ball).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.7 (symplectic homology with DG
  coefficients).
-/

public section

open CategoryTheory Limits Function Module Set
open TauCeti.Floer TauCeti.SymplecticForm

namespace TauCeti

universe w uA uM uG

variable {G : Type uG} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The generators and the Floer differential -/

section Generators

variable {a : ℝ} {B : Set G}

/-- **The degree of the generator.** At a slope `a ∉ π ℤ` the one-periodic orbit of `a ‖z‖²` has
Floer degree `-n (2 ⌊a / π⌋ + 1)`, for `n` the complex dimension. -/
theorem floerDegree_mul_norm_sq (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2))
    (x : (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B) :
    floerDegree hH x = -(finrank ℂ G * (2 * ⌊a / Real.pi⌋ + 1)) := by
  rw [floerDegree_def, orbitConleyZehnderIndex_mul_norm_sq_of_periodic ha hH
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.periodic x), Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- **The Floer differential vanishes at a non-resonant slope.** For `a ∉ π ℤ` the Floer matrix of
`a ‖z‖²` is zero, for every `J` and every `B`: there is at most one generator. -/
theorem floerMatrix_mul_norm_sq (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (J : ℝ → G → AlmostComplexStructure G)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm G).floerMatrix J B hH = 0 := by
  have := subsingleton_periodicOrbitsIn_mul_norm_sq (G := G) (B := B) ha
  ext x y
  rw [Subsingleton.elim y x, floerMatrix_apply_self, Matrix.zero_apply]

/-- At a non-resonant slope the Floer matrix of `a ‖z‖²` squares to zero, being zero. -/
theorem floerMatrix_mul_norm_sq_mul_self_eq_zero (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (J : ℝ → G → AlmostComplexStructure G)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2))
    [Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B)] :
    (imInnerSymplecticForm G).floerMatrix J B hH * (imInnerSymplecticForm G).floerMatrix J B hH =
      0 := by
  rw [floerMatrix_mul_norm_sq ha, zero_mul]

/-- **The Floer homology of `a ‖z‖²`.** At a slope `a ∉ π ℤ`, and for a set `B` containing the
origin, the Floer homology of `a ‖z‖²` over `ZMod 2` is one-dimensional in degree
`-n (2 ⌊a / π⌋ + 1)`, for `n` the complex dimension, and vanishes in all other degrees. -/
theorem finrank_homology_floerComplex_mul_norm_sq (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hB : 0 ∈ B)
    (J : ℝ → G → AlmostComplexStructure G)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2))
    [Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B)] (m : ℤ) :
    finrank (ZMod 2)
        ((floerComplex (floerMatrix_mul_norm_sq_mul_self_eq_zero (B := B) ha J hH)).homology m) =
      if m = -(finrank ℂ G * (2 * ⌊a / Real.pi⌋ + 1)) then 1 else 0 := by
  classical
  have := subsingleton_periodicOrbitsIn_mul_norm_sq (G := G) (B := B) ha
  let x₀ : (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B :=
    ⟨0, (periodicOrbitsIn_mul_norm_sq ha hB).superset rfl⟩
  rw [finrank_homology_floerComplex_of_forall_ne _ m fun x y hxy ↦ by
    rw [Subsingleton.elim y x] at hxy
    omega]
  simp_rw [floerDegree_mul_norm_sq ha hH, eq_comm (b := m)]
  split_ifs with hm
  · exact Fintype.card_eq_one_iff.2 ⟨⟨x₀, hm⟩, fun x ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun x ↦ hm x.property⟩

end Generators

/-! ### The continuation cylinders and the continuation matrix -/

section Continuation

variable {a b : ℝ} {B : Set G} {J : ℝ × ℝ → G → AlmostComplexStructure G}
  {Jm Jp : ℝ → G → AlmostComplexStructure G} {R : ℝ} {u₀ : ℝ × ℝ → G}
  (hab : a ≤ b)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0)
    (continuationHomotopy (fun _ y ↦ a * ‖y‖ ^ 2) fun _ y ↦ b * ‖y‖ ^ 2) Jm Jp
    (fun _ y ↦ a * ‖y‖ ^ 2) (fun _ y ↦ b * ‖y‖ ^ 2) R u₀)
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × G ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJt : ∀ z, ∀ x ∈ closure B, (imInnerSymplecticForm G).Tames (J z x))
include hab hcyl hJ hJt

/-- **The continuation cylinders between two slopes.** Let `a ≤ b`, and let `J` be a smooth family
of tame almost complex structures, cylindrical near the ends. The only Floer cylinder from the
origin to the origin for the continuation homotopy from `a ‖z‖²` to `b ‖z‖²` is the constant one. -/
theorem connectingCylinderSet_continuationHomotopy_mul_norm_sq (hB : 0 ∈ B) :
    (imInnerSymplecticForm G).connectingCylinderSet J (fun _ _ ↦ 0)
      (continuationHomotopy (fun _ y ↦ a * ‖y‖ ^ 2) fun _ y ↦ b * ‖y‖ ^ 2) B 0 0 = {0} := by
  have hH (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun (_ : ℝ) (y : G) ↦ c * ‖y‖ ^ 2) :=
    contDiff_uncurry_mul_norm_sq ℂ c
  refine connectingCylinderSet_eq_singleton_of_monotone hcyl
    (contDiff_uncurry_continuationHomotopy (hH a) (hH b)) hJ
    (continuationHomotopy_add_one (fun _ ↦ rfl) fun _ ↦ rfl) hJt (fun z _ x _ ↦ ?_)
    (fun _ ↦ rfl) (fun s t ↦ ?_) (fun _ ↦ hB) ?_
  · -- The homotopy is monotone, since `∂_s H = β'(s) (b - a) ‖x‖²`.
    rw [fderiv_continuationHomotopy_stdComplexLineReal (differentiableAt_const _)
      (differentiableAt_const _), ← sub_mul]
    exact mul_nonneg (Real.smoothTransition.deriv_nonneg _)
      (mul_nonneg (sub_nonneg.2 hab) (sq_nonneg _))
  · -- Every Hamiltonian of the homotopy is a multiple of `‖x‖²`, so the origin is an orbit.
    have hs : continuationHomotopy (fun _ y ↦ a * ‖y‖ ^ 2) (fun _ y ↦ b * ‖y‖ ^ 2) (s, t) =
        fun y : G ↦ (a + Real.smoothTransition s * (b - a)) * ‖y‖ ^ 2 := by
      funext y
      rw [continuationHomotopy_def]
      ring
    rw [hs]
    exact hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq _ t
  · -- Both actions of the constant loop at the origin vanish.
    simp [Pi.zero_def]

/-- **The continuation matrix between two slopes.** Let `a ≤ b` be outside `π ℤ`, and let `J` be a
smooth family of tame almost complex structures, cylindrical near the ends. The entry of the mod-two
continuation matrix from `a ‖z‖²` to `b ‖z‖²` is `1` if `a` and `b` lie in the same component of
`ℝ \ π ℤ`, where the constant cylinder is counted, and `0` otherwise, where the two generators have
different Conley–Zehnder indices. -/
theorem continuationMatrix_continuationHomotopy_mul_norm_sq_apply [Nontrivial G]
    (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hb : ∀ k : ℤ, b ≠ k * Real.pi)
    (hHa : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2))
    (hHb : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ b * ‖y‖ ^ 2)) (x y) :
    (imInnerSymplecticForm G).continuationMatrix J (fun _ _ ↦ 0)
      (continuationHomotopy (fun _ y ↦ a * ‖y‖ ^ 2) fun _ y ↦ b * ‖y‖ ^ 2) hHa hHb B x y =
      if ⌊a / Real.pi⌋ = ⌊b / Real.pi⌋ then 1 else 0 := by
  obtain ⟨hxp, hxd, hxB⟩ := mem_periodicOrbitsIn.1 x.property
  obtain ⟨hyp, hyd, -⟩ := mem_periodicOrbitsIn.1 y.property
  have hx := orbitConleyZehnderIndex_mul_norm_sq_of_periodic ha hHa hxd hxp
  have hy := orbitConleyZehnderIndex_mul_norm_sq_of_periodic hb hHb hyd hyp
  split_ifs with hab'
  · have hx₀ : x.val = 0 := eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic
      imInnerSymplecticForm_apply_ofComplexModule_eq_inner ha hxd hxp
    -- The generator `x` is the origin and has values in `B`.
    have hB : 0 ∈ B := by simpa [hx₀] using hxB 0
    have hy₀ : y.val = 0 :=
      (periodicOrbitsIn_mul_norm_sq hb hB).subset y.property
    rw [continuationMatrix_apply_of_eq (hx.trans (by rw [hab', hy])), hx₀, hy₀,
      connectingCylinderSet_continuationHomotopy_mul_norm_sq hab hcyl hJ hJt hB]
    simp
  · refine continuationMatrix_apply_of_ne fun h ↦ hab' ?_
    have hn : (finrank ℂ G : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    have h' := mul_left_cancel₀ (neg_ne_zero.2 hn) (hx.symm.trans (h.trans hy))
    have : 2 * ⌊a / Real.pi⌋ + 1 = 2 * ⌊b / Real.pi⌋ + 1 := by exact_mod_cast h'
    omega

end Continuation

/-! ### The cocycles of the Floer counts -/

section Cocycles

variable {A : Type uA} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A}
  [GradedAlgebra 𝒜] {d : A →ₗ[ZMod 2] A} (hd : d 1 = 0)

/-- **The twisting cocycle of the Floer differential of `a ‖z‖²`**, for a slope `a ∉ π ℤ` and
almost complex structures `J_t`: the cocycle `TauCeti.SymplecticForm.floerTwistingCocycle` of the
Floer matrix for trajectories with values in all of `G`. The generators are the one-periodic orbits
and the index is minus the Floer degree, `-CZ`. The entries all vanish
(`TauCeti.floerMatrix_mul_norm_sq`). -/
noncomputable def mulNormSqTwistingCocycle {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (J : ℝ → G → AlmostComplexStructure G)
    [Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) univ)] :
    TwistingCocycle 𝒜 d ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) univ)
      fun x ↦ -floerDegree (contDiff_uncurry_mul_norm_sq ℂ a) x :=
  floerTwistingCocycle (hH := contDiff_uncurry_mul_norm_sq ℂ a)
    (floerMatrix_mul_norm_sq_mul_self_eq_zero ha J _) hd

/-- The entries of the twisting cocycle of `a ‖z‖²` are the entries of the Floer matrix. -/
@[simp]
theorem mulNormSqTwistingCocycle_m {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (J : ℝ → G → AlmostComplexStructure G)
    [Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) univ)] (x y) :
    (mulNormSqTwistingCocycle (𝒜 := 𝒜) hd ha J).m x y = algebraMap (ZMod 2) A
      ((imInnerSymplecticForm G).floerMatrix J univ (contDiff_uncurry_mul_norm_sq ℂ a) x y) :=
  floerTwistingCocycle_m (𝒜 := 𝒜) _ hd x y

variable (h : IsDGAlgebra 𝒜 d) {a b : ℝ}
  (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hb : ∀ k : ℤ, b ≠ k * Real.pi)
  {Jm Jp : ℝ → G → AlmostComplexStructure G}
  (hJmt : ∀ t x, (imInnerSymplecticForm G).Tames (Jm t x))
  (hJpt : ∀ t x, (imInnerSymplecticForm G).Tames (Jp t x))

include ha hb in
/-- The mod-two continuation matrix of the homotopies from `(J₋, a ‖z‖²)` to `(J₊, b ‖z‖²)`, for
solutions with values in all of `G`. -/
private theorem continuationMatrix_continuationAlmostComplex_mul_norm_sq_apply [Nontrivial G]
    (hab : a ≤ b)
    (hJm : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × G ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × G ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (x y) :
    (imInnerSymplecticForm G).continuationMatrix
      (continuationAlmostComplex imInnerSymplecticForm_compatible Jm Jp hJmt hJpt) (fun _ _ ↦ 0)
      (continuationHomotopy (fun _ y ↦ a * ‖y‖ ^ 2) fun _ y ↦ b * ‖y‖ ^ 2)
      (contDiff_uncurry_mul_norm_sq ℂ a) (contDiff_uncurry_mul_norm_sq ℂ b) univ x y =
      if ⌊a / Real.pi⌋ = ⌊b / Real.pi⌋ then 1 else 0 :=
  continuationMatrix_continuationHomotopy_mul_norm_sq_apply hab
    (isCylindricalNearEnds_continuationHomotopy _ (hJm.of_le (by simp)) (hJp.of_le (by simp))
      (contDiff_uncurry_mul_norm_sq ℂ a) (contDiff_uncurry_mul_norm_sq ℂ b) 0)
    (contDiff_continuationAlmostComplex _ hJm hJp)
    (fun z x _ ↦ tames_continuationAlmostComplex _ z x) ha hb _ _ x y

variable [Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) univ)]
  [Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ b * ‖y‖ ^ 2) univ)]

/-- **The continuation cocycle from `a ‖z‖²` to `b ‖z‖²`**, for slopes outside `π ℤ` and families
`J₋`, `J₊` of tame almost complex structures. Its entries are the mod-two counts of
`TauCeti.SymplecticForm.continuationMatrix` for the continuation homotopies from `(J₋, a ‖z‖²)` to
`(J₊, b ‖z‖²)` and solutions with values in all of `G`. -/
noncomputable def mulNormSqContinuationCocycle :
    ContinuationCocycle (mulNormSqTwistingCocycle (𝒜 := 𝒜) h.map_one_eq_zero ha Jm)
      (mulNormSqTwistingCocycle (𝒜 := 𝒜) h.map_one_eq_zero hb Jp) where
  ν x y := algebraMap (ZMod 2) A ((imInnerSymplecticForm G).continuationMatrix
    (continuationAlmostComplex imInnerSymplecticForm_compatible Jm Jp hJmt hJpt) (fun _ _ ↦ 0)
    (continuationHomotopy (fun _ y ↦ a * ‖y‖ ^ 2) fun _ y ↦ b * ‖y‖ ^ 2)
    (contDiff_uncurry_mul_norm_sq ℂ a) (contDiff_uncurry_mul_norm_sq ℂ b) univ x y)
  mem_graded x y := by
    -- Only cylinders between orbits of the same index are counted.
    by_cases hxy : (imInnerSymplecticForm G).orbitConleyZehnderIndex
        (contDiff_uncurry_mul_norm_sq ℂ a) (periodicOrbitsIn.continuous x) =
      (imInnerSymplecticForm G).orbitConleyZehnderIndex
        (contDiff_uncurry_mul_norm_sq ℂ b) (periodicOrbitsIn.continuous y)
    · rw [floerDegree_def, floerDegree_def, hxy, sub_self]
      exact SetLike.algebraMap_mem_graded 𝒜 _
    · rw [continuationMatrix_apply_of_ne hxy, map_zero]
      exact zero_mem _
  continuation := by
    simp [floerMatrix_mul_norm_sq ha, floerMatrix_mul_norm_sq hb,
      h.map_algebraMap]

/-- The entries of the continuation cocycle from `a ‖z‖²` to `b ‖z‖²` are the entries of the
continuation matrix. -/
theorem mulNormSqContinuationCocycle_ν (x y) :
    (mulNormSqContinuationCocycle h ha hb hJmt hJpt).ν x y =
      algebraMap (ZMod 2) A ((imInnerSymplecticForm G).continuationMatrix
        (continuationAlmostComplex imInnerSymplecticForm_compatible Jm Jp hJmt hJpt) (fun _ _ ↦ 0)
        (continuationHomotopy (fun _ y ↦ a * ‖y‖ ^ 2) fun _ y ↦ b * ‖y‖ ^ 2)
        (contDiff_uncurry_mul_norm_sq ℂ a) (contDiff_uncurry_mul_norm_sq ℂ b) univ x y) :=
  (rfl)

variable [Nontrivial G] (hab : a ≤ b)
  (hJm : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × G ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJp : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × G ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)

include hab hJm hJp in
/-- **The value of the continuation cocycle.** For slopes `a ≤ b` and smooth `J₋` and `J₊`, the
entry from `a ‖z‖²` to `b ‖z‖²` is `1` if no multiple of `π` lies between `a` and `b`, and `0`
otherwise. -/
@[simp]
theorem mulNormSqContinuationCocycle_ν_eq_ite (x y) :
    (mulNormSqContinuationCocycle h ha hb hJmt hJpt).ν x y =
      if ⌊a / Real.pi⌋ = ⌊b / Real.pi⌋ then 1 else 0 := by
  rw [mulNormSqContinuationCocycle_ν,
    continuationMatrix_continuationAlmostComplex_mul_norm_sq_apply ha hb hJmt hJpt hab hJm hJp]
  split_ifs <;> simp

include hJm in
/-- **The continuation cocycle from `(J, a ‖z‖²)` to itself is the Kronecker cocycle**, since the
constant cylinder at the origin is counted. -/
theorem mulNormSqContinuationCocycle_self [DecidableEq
      ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) univ)] :
    mulNormSqContinuationCocycle h ha ha hJmt hJmt =
      .refl h.map_one_eq_zero (mulNormSqTwistingCocycle (𝒜 := 𝒜) h.map_one_eq_zero ha Jm) := by
  have := subsingleton_periodicOrbitsIn_mul_norm_sq (G := G) (B := univ) ha
  ext x y
  rw [mulNormSqContinuationCocycle_ν_eq_ite h ha ha hJmt hJmt le_rfl hJm hJm,
    ContinuationCocycle.refl_ν, Subsingleton.elim y x, Matrix.one_apply_eq, ite_eq_left rfl]

include hab hJm hJp in
/-- **The continuation cocycles of the ball compose strictly.** For slopes `a ≤ b ≤ c` outside
`π ℤ`, the composite of the cocycles from `a ‖z‖²` to `b ‖z‖²` and from `b ‖z‖²` to `c ‖z‖²` is the
cocycle from `a ‖z‖²` to `c ‖z‖²`: no multiple of `π` lies between `a` and `c` exactly when none
lies in either step. -/
theorem mulNormSqContinuationCocycle_comp {c : ℝ} (hbc : b ≤ c) (hc : ∀ k : ℤ, c ≠ k * Real.pi)
    {Jq : ℝ → G → AlmostComplexStructure G}
    (hJq : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × G ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqt : ∀ t x, (imInnerSymplecticForm G).Tames (Jq t x))
    [Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ c * ‖y‖ ^ 2) univ)] :
    (mulNormSqContinuationCocycle h ha hb hJmt hJpt).comp h
        (mulNormSqContinuationCocycle h hb hc hJpt hJqt) =
      mulNormSqContinuationCocycle h ha hc hJmt hJqt := by
  have := subsingleton_periodicOrbitsIn_mul_norm_sq (G := G) (B := univ) hb
  ext x z
  -- The only generator at the slope `b` is the origin.
  let y : (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ b * ‖y‖ ^ 2) univ :=
    ⟨0, (periodicOrbitsIn_mul_norm_sq hb (mem_univ 0)).superset rfl⟩
  rw [ContinuationCocycle.comp_ν_apply, Fintype.sum_subsingleton _ y,
    mulNormSqContinuationCocycle_ν_eq_ite h ha hb hJmt hJpt hab hJm hJp,
    mulNormSqContinuationCocycle_ν_eq_ite h hb hc hJpt hJqt hbc hJp hJq,
    mulNormSqContinuationCocycle_ν_eq_ite h ha hc hJmt hJqt (hab.trans hbc) hJm hJq,
    ite_zero_mul_ite_zero, mul_one]
  have h₁ : ⌊a / Real.pi⌋ ≤ ⌊b / Real.pi⌋ := by gcongr
  have h₂ : ⌊b / Real.pi⌋ ≤ ⌊c / Real.pi⌋ := by gcongr
  exact if_congr (by omega) rfl rfl

end Cocycles

/-! ### The continuation system and its direct limit -/

namespace ContinuationSystem

variable {A : Type uA} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A}
  [GradedAlgebra 𝒜] {d : A →ₗ[ZMod 2] A} (h : IsDGAlgebra 𝒜 d) {ι : Type w} [Preorder ι]
  {a : ι → ℝ} (hmono : Monotone a) (ha : ∀ i (k : ℤ), a i ≠ k * Real.pi)
  {J : ι → ℝ → G → AlmostComplexStructure G}
  (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
    fun p : ℝ × G ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJt : ∀ i t x, (imInnerSymplecticForm G).Tames (J i t x)) [Nontrivial G]

open scoped Classical in
/-- **The Floer continuation system of the ball.** Let `a : ι → ℝ` be a monotone family of slopes
outside `π ℤ`, and let `J i` be smooth families of almost complex structures tamed by
`Im ⟪·, ·⟫_ℂ`. The generators at `i` are the one-periodic orbits of `a i ‖z‖²` on `G`, the index is
minus the Floer degree, `-CZ`, the twisting cocycle has the entries of the Floer matrix
(`TauCeti.mulNormSqTwistingCocycle`) and the continuation cocycle from `i` to `j ≥ i` has the
entries of the continuation matrix of the homotopies from `(J i, a i ‖z‖²)` to `(J j, a j ‖z‖²)`
(`TauCeti.mulNormSqContinuationCocycle`), all pushed from `ZMod 2` to the coefficient algebra. The
body is exposed: the generators and cocycles are the ones just listed. -/
@[expose]
noncomputable def mulNormSq : ContinuationSystem.{w, 0, uA, uG} 𝒜 d h ι :=
  letI (i : ι) := fintypePeriodicOrbitsInMulNormSq (G := G) (B := univ) (ha i)
  { P := fun i ↦ (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a i * ‖y‖ ^ 2) univ
    ind := fun i x ↦ -floerDegree (contDiff_uncurry_mul_norm_sq ℂ (a i)) x
    m := fun i ↦ mulNormSqTwistingCocycle (𝒜 := 𝒜) h.map_one_eq_zero (ha i) (J i)
    ν := fun i j _ ↦ mulNormSqContinuationCocycle h (ha i) (ha j) (hJt i) (hJt j)
    nonempty_refl := fun i ↦
      ⟨.ofEq (mulNormSqContinuationCocycle_self h (ha i) (hJt i) (hJ i)).symm⟩
    nonempty_comp := fun i j k hij hjk ↦ ⟨.ofEq (mulNormSqContinuationCocycle_comp h (ha i) (ha j)
      (hJt i) (hJt j) (hmono hij) (hJ i) (hJ j) (hmono hjk) (ha k) (hJ k) (hJt k))⟩ }

@[simp]
theorem mulNormSq_P (i : ι) : (mulNormSq h hmono ha hJ hJt).P i =
    (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a i * ‖y‖ ^ 2) univ :=
  (rfl)

@[simp]
theorem mulNormSq_ind (i : ι)
    (x : (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a i * ‖y‖ ^ 2) univ) :
    (mulNormSq h hmono ha hJ hJt).ind i x =
      -floerDegree (contDiff_uncurry_mul_norm_sq ℂ (a i)) x :=
  (rfl)

@[simp]
theorem mulNormSq_m (i : ι) :
    letI := fintypePeriodicOrbitsInMulNormSq (G := G) (B := univ) (ha i)
    (mulNormSq h hmono ha hJ hJt).m i =
      mulNormSqTwistingCocycle (𝒜 := 𝒜) h.map_one_eq_zero (ha i) (J i) :=
  (rfl)

@[simp]
theorem mulNormSq_ν {i j : ι} (hij : i ≤ j) :
    letI := fintypePeriodicOrbitsInMulNormSq (G := G) (B := univ) (ha i)
    letI := fintypePeriodicOrbitsInMulNormSq (G := G) (B := univ) (ha j)
    (mulNormSq h hmono ha hJ hJt).ν hij = mulNormSqContinuationCocycle h (ha i) (ha j)
      (hJt i) (hJt j) :=
  (rfl)

/-- **The transition cocycles of the Floer continuation system of the ball.** The entry of the
continuation cocycle from `i` to `j ≥ i` is `1` if no multiple of `π` lies between the slopes `a i`
and `a j`, and `0` otherwise. -/
@[simp↓]
theorem mulNormSq_ν_apply {i j : ι} (hij : i ≤ j) (x y) :
    ((mulNormSq h hmono ha hJ hJt).ν hij).ν x y =
      if ⌊a i / Real.pi⌋ = ⌊a j / Real.pi⌋ then 1 else 0 := by
  let := fintypePeriodicOrbitsInMulNormSq (G := G) (B := univ) (ha i)
  let := fintypePeriodicOrbitsInMulNormSq (G := G) (B := univ) (ha j)
  rw [mulNormSq_ν]
  exact mulNormSqContinuationCocycle_ν_eq_ite _ _ _ _ _ (hmono hij) (hJ i) (hJ j) ..

/-- **The Floer continuation system of the ball is graded by the Hamiltonians `a i ‖z‖²`**: its
generators are one-periodic orbits, with minus their Floer degrees, which are minus their
Conley–Zehnder indices, as indices. -/
theorem isGradedByMulNormSq_mulNormSq :
    (mulNormSq h hmono ha hJ hJt).IsGradedByMulNormSq G a := by
  refine (isGradedByMulNormSq_iff _ _).2 fun i (x : (imInnerSymplecticForm G).periodicOrbitsIn
    (fun _ y ↦ a i * ‖y‖ ^ 2) univ) ↦
      ⟨x.val, periodicOrbitsIn.hasDerivAt x, periodicOrbitsIn.periodic x, ?_⟩
  rw [orbitConleyZehnderIndex_mul_norm_sq_of_periodic (ha i) _ (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.periodic x), mulNormSq_ind, floerDegree_mul_norm_sq (ha i)]
  push_cast
  ring

variable {M : Type uM} [AddCommGroup M] [Module (ZMod 2) M] [Module Aᵐᵒᵖ M]
  [IsScalarTower (ZMod 2) Aᵐᵒᵖ M] [SMulCommClass (ZMod 2) Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule (ZMod 2) M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[ZMod 2] M}

/-- **The symplectic homology of the ball vanishes.** Consider the Floer continuation system of the
Hamiltonians `a i ‖z‖²` on a nonzero space, for a monotone and unbounded family of slopes outside
`π ℤ`, indexed by a directed preorder, with coefficients in a differential graded algebra over
`ZMod 2` concentrated in cohomological degrees `≤ 0`. Every colimit of its cohomology, in every
degree and for every differential graded right module of coefficients, is zero. -/
theorem isZero_of_isColimit_homologyFunctor_mulNormSq [IsDirectedOrder ι]
    (hunb : ¬ BddAbove (range a)) (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)
    (n : ℤ) {c : Cocone ((mulNormSq h hmono ha hJ hJt).homologyFunctor hM n)}
    (hc : IsColimit c) : IsZero c.pt := by
  refine (isGradedByMulNormSq_mulNormSq h hmono ha hJ hJt).isZero_of_isColimit_homologyFunctor ha
    (fun i ↦ ?_) hM h𝒜 n hc
  -- Some slope exceeds `a i + π`, and a common upper bound of its index and `i` has a slope across
  -- a multiple of `π`.
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.1 hunb (a i + Real.pi)
  obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
  refine ⟨j, hij, Int.lt_iff_add_one_le.2 ?_⟩
  rw [← Int.floor_add_one, ← div_self Real.pi_ne_zero, ← add_div]
  gcongr
  exact hk.le.trans (hmono hkj)

/-- **The direct limit over all slopes vanishes.** The direct limit of the Floer cohomology of the
Hamiltonians `a ‖z‖²` over the set of all slopes `a ∉ π ℤ`, ordered as real numbers, vanishes. This
is the case of `TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_mulNormSq` in which
the index set is the set of slopes. -/
theorem isZero_of_isColimit_homologyFunctor_mulNormSq_nonresonant
    {J : {a : ℝ // ∀ k : ℤ, a ≠ k * Real.pi} → ℝ → G → AlmostComplexStructure G}
    (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
      fun p : ℝ × G ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJt : ∀ i t x, (imInnerSymplecticForm G).Tames (J i t x)) (hM : IsDGRightModule h ℳ dM)
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (n : ℤ)
    {c : Cocone ((mulNormSq h (Subtype.val_monotone _) (fun i ↦ i.property) hJ hJt).homologyFunctor
      hM n)} (hc : IsColimit c) : IsZero c.pt := by
  -- The slopes outside the countable set `π ℤ` are dense, so they are not bounded above.
  have hdense := (countable_range fun k : ℤ ↦ k * Real.pi).dense_compl ℝ
  refine isZero_of_isColimit_homologyFunctor_mulNormSq h _ _ hJ hJt
    (not_bddAbove_iff.2 fun r ↦ ?_) hM h𝒜 n hc
  obtain ⟨b, hb, hrb⟩ := hdense.exists_gt r
  exact ⟨b, ⟨⟨b, fun k hk ↦ hb ⟨k, hk.symm⟩⟩, rfl⟩, hrb⟩

end ContinuationSystem

end TauCeti
