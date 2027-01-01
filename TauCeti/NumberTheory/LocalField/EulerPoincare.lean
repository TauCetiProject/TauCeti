/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Standard
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
public import TauCeti.MeasureTheory.Group.OrbitCutoff.EulerPoincare
public import TauCeti.NumberTheory.LocalField.GL2.AveragedConstantTerm
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import TauCeti.GroupTheory.BruhatTits.LatticeClass.End
import TauCeti.GroupTheory.BruhatTits.LatticeClass.LocalField
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.MeasureTheory.Group.AveragedConstantTerm.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.OrbitCutoff.ClosedOrbit
import TauCeti.MeasureTheory.Group.QuotientMeasure.Proper
import TauCeti.NumberTheory.LocalField.EllipticCentralizer
import TauCeti.NumberTheory.LocalField.GeneralLinear
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ClosedConjugacy
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.LocallyConstant.Compact

/-!
# The Euler–Poincaré function of `GL₂` over a local field

Let `F` be a nonarchimedean local field. The group `GL₂(F)` acts on the tree of homothety classes
of lattices in `F²`, and an oriented edge `(v, w)` of the tree defines the Euler–Poincaré function
`ζ = TauCeti.eulerPoincareFunction` of this action, a locally constant function on `GL₂(F)`. This
file computes its orbital integrals at the non-scalar elements `γ` of `GL₂(F)`.

*Elliptic elements.* Let the characteristic polynomial of `γ` be irreducible. With `T` the
centralizer of `γ` and `Γ` the group of powers of a scalar uniformizer,
`∫ ζ(x⁻¹ γ x) dx = vol(Γ \ S) / vol(Γ \ T)`, the integral being over `T \ GL₂(F)`,
where `S` is the stabilizer of the oriented edge. The numerator does not depend on `γ`, so up to a
constant the orbital integral is the inverse of the volume of `T` modulo the centre. The sign is
opposite to that of the character of the Steinberg representation at elliptic elements.

The input from the geometry of the tree is that `γ` preserves a finite set of vertices, an orbit of
its centralizer. This follows from the compactness of `T` modulo the centre
(`TauCeti.isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq`).
The conjugacy class of `γ` is closed, so its orbital measure is finite on compact sets.

*Split elements.* If `γ` has an eigenvalue in `F`, the orbital integral of `ζ` is zero.
This vanishing is needed of every function on `GL₂(F)` whose orbital integrals match those of a
function on the unit group of the quaternion division algebra over `F`. An eigenvector of `γ`
defines an end of the tree, which the centralizer of `γ` fixes. Every vertex has exactly one
neighbour in the direction of this end, and every edge joins a vertex to this neighbour. So the
vertices and the edges fixed by `γ` cancel in the orbital integral.

It follows that the constant term of `ζ`, averaged over `GL₂(𝒪)`, vanishes on the diagonal torus:
at a regular element it is a multiple of an orbital integral, and it is continuous on the torus.
The same holds for the products of `ζ` with functions of the characteristic polynomial. Hence the
unipotent integral of such a product vanishes at `s = 0`.

## Main results

* `TauCeti.exists_isCompact_support_eulerPoincareFunction_subset`: the support of the
  Euler–Poincaré function is compact modulo the powers of a scalar uniformizer.
* `TauCeti.exists_isCompact_support_eulerPoincareFunction_subset_mul_center`: it is compact modulo
  the centre.
* `TauCeti.cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_pos`,
  `TauCeti.cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_lt_top`: the volume of the
  stabilizer of an oriented edge modulo the powers of a scalar uniformizer is positive and finite.
* `TauCeti.integral_orbitalMeasure_count_eulerPoincareFunction_of_irreducible`: the orbital integral
  of the Euler–Poincaré function at an elliptic element, over the quotient by the powers of a scalar
  uniformizer.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_of_irreducible`: the orbital integral of
  the Euler–Poincaré function at an elliptic element.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_pos_of_irreducible`: it is positive.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_eq_zero_of_mulVec_eq_smul`: the orbital
  integral at `γ` over `H \ GL₂(F)` vanishes if `γ` and `H` have a common eigenvector.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_eq_zero_of_isRoot`: the orbital integral
  vanishes at a non-scalar element with an eigenvalue in `F`.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_eq_zero_iff`: at a non-scalar element, it
  vanishes if and only if the characteristic polynomial is reducible.
* `TauCeti.GL2.averagedConstantTerm_eulerPoincareFunction_diagonal_eq_zero`,
  `TauCeti.GL2.averagedConstantTerm_eulerPoincareFunction_smul_diagonal_eq_zero`: the averaged
  constant term of the Euler–Poincaré function, and of its products with functions of the
  characteristic polynomial, is zero on the diagonal torus.
* `TauCeti.GL2.unipotentIntegral_eulerPoincareFunction_smul_apply_zero_eq_zero`: the unipotent
  integral of such a product vanishes at `s = 0`.

## References

* R. E. Kottwitz, *Tamagawa numbers*, Annals of Mathematics 127 (1988), 629–646, §2.
* H. Jacquet, R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Mathematics 114,
  §§15–16.
* J.-P. Serre, *Trees*, Chapter II, §1.
-/

public section

open HeckeRing.GLn Matrix Module Polynomial MeasureTheory Measure Set ValuativeRel
open Matrix.GeneralLinearGroup (scalar det)
open TauCeti.LatticeClass

open scoped Pointwise MatrixGroups

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euler–Poincaré function of `GL_n(F)` is invariant under left multiplication by the
centre. -/
@[simp]
theorem eulerPoincareFunction_glToGraphIso_scalar_mul (v w : LatticeClass 𝒪[F] F (ι → F)) (a : Fˣ)
    (g : GL ι F) :
    eulerPoincareFunction (glToGraphIso 𝒪[F] F ι) v w (scalar ι a * g) =
      eulerPoincareFunction (glToGraphIso 𝒪[F] F ι) v w g :=
  eulerPoincareFunction_mul_left (glToGraphIso_scalar a) v w g

/-- The Euler–Poincaré function of `GL_n(F)` is invariant under right multiplication by the
centre. -/
@[simp]
theorem eulerPoincareFunction_glToGraphIso_mul_scalar (v w : LatticeClass 𝒪[F] F (ι → F)) (a : Fˣ)
    (g : GL ι F) :
    eulerPoincareFunction (glToGraphIso 𝒪[F] F ι) v w (g * scalar ι a) =
      eulerPoincareFunction (glToGraphIso 𝒪[F] F ι) v w g :=
  eulerPoincareFunction_mul_right (glToGraphIso_scalar a) v w g

/-- The support of the Euler–Poincaré function of `GL_n(F)` is compact modulo the powers of a scalar
uniformizer, and so modulo the centre. -/
theorem exists_isCompact_support_eulerPoincareFunction_subset {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (v w : LatticeClass 𝒪[F] F (ι → F)) :
    ∃ C : Set (GL ι F), IsCompact C ∧
      Function.support (eulerPoincareFunction (glToGraphIso 𝒪[F] F ι) v w) ⊆
        (Subgroup.zpowers (scalar ι ϖ) : Set (GL ι F)) * C := by
  -- An element of the support carries `v` to `v` or to `w`.
  obtain ⟨C, -, hC, hSC⟩ := exists_isCompact_subset_zpowers_scalar_mul hϖ
    (S := {g | glToGraphIso 𝒪[F] F ι g v = v ∨ glToGraphIso 𝒪[F] F ι g v = w})
    (by rintro _ ⟨k, rfl⟩ g hg; simpa using hg) (fun n ↦ by
      convert (isCompact_setOf_glToGraphIso_apply_eq_and_normalizedValuation_det_eq v v n).union
        (isCompact_setOf_glToGraphIso_apply_eq_and_normalizedValuation_det_eq v w n) using 1
      ext g
      simp [or_and_right])
  refine ⟨C, hC, fun g hg ↦ hSC ?_⟩
  by_contra h
  rw [mem_ofPred_eq, not_or] at h
  exact hg (eulerPoincareFunction_eq_zero h.1 h.2)

/-- The support of the Euler–Poincaré function of `GL_n(F)` is compact modulo the centre. -/
theorem exists_isCompact_support_eulerPoincareFunction_subset_mul_center
    (v w : LatticeClass 𝒪[F] F (ι → F)) :
    ∃ C : Set (GL ι F), IsCompact C ∧
      Function.support (eulerPoincareFunction (glToGraphIso 𝒪[F] F ι) v w) ⊆
        C * (Subgroup.center (GL ι F) : Set (GL ι F)) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  obtain ⟨C, hC, hζ⟩ := exists_isCompact_support_eulerPoincareFunction_subset hϖ v w
  refine ⟨C, hC, hζ.trans ?_⟩
  rintro _ ⟨z, hz, c, hc, rfl⟩
  have hz' := (Subgroup.zpowers_le.2 (scalar_mem_center ϖ)) hz
  exact ⟨c, hc, z, hz', Subgroup.mem_center_iff.1 hz' c⟩

end Support

section Orbital

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (GL ι F)] [BorelSpace (GL ι F)] (μ : Measure (GL ι F))
  {γ : GL ι F} {H : Subgroup (GL ι F)} {ν : Measure H}
  (hH : H ≤ Subgroup.centralizer {γ}) {v w : LatticeClass 𝒪[F] F (ι → F)}

/-- If the orbital measure is finite on compact sets, the elements carrying one lattice class to
another have finite orbital mass: only those with the determinant of `γ` contribute. -/
theorem orbitalMeasure_setOf_glToGraphIso_apply_eq_ne_top
    [IsFiniteMeasureOnCompacts (μ.orbitalMeasure ν hH)]
    (x y : LatticeClass 𝒪[F] F (ι → F)) :
    μ.orbitalMeasure ν hH {g | glToGraphIso 𝒪[F] F ι g x = y} ≠ ⊤ := by
  have hK := isCompact_setOf_glToGraphIso_apply_eq_and_normalizedValuation_det_eq x y
    (normalizedValuation F (det γ)).toAdd
  refine ne_of_eq_of_ne ?_ (hK.measure_ne_top (μ := μ.orbitalMeasure ν hH))
  rw [orbitalMeasure_apply _ _ _
    ((isLocallyConstant_glToGraphIso_apply x).isOpen_fiber y).measurableSet,
    orbitalMeasure_apply _ _ _ hK.measurableSet]
  congr 1
  ext g
  simp

/-- The elements fixing two lattice classes have positive volume in the quotient of `GL_n(F)` by the
powers of the scalar matrix `ϖ`. -/
theorem cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_pos [μ.IsHaarMeasure] {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) :
    0 < (Subgroup.zpowers (scalar ι ϖ)).cutoffMeasure μ
      {x | glToGraphIso 𝒪[F] F ι x v = v ∧ glToGraphIso 𝒪[F] F ι x w = w} := by
  have := discreteTopology_zpowers_scalar ι hϖ
  have : HasOrbitCutoff (count : Measure (Subgroup.zpowers (scalar ι ϖ))) (GL ι F) :=
    hasOrbitCutoff_of_properSMul
  have hopen := isOpen_setOf_apply_apply (ρ := glToGraphIso 𝒪[F] F ι)
    isLocallyConstant_glToGraphIso_apply v w fun a b ↦ a = v ∧ b = w
  rw [pos_iff_ne_zero]
  intro h
  -- The set is invariant under the powers of `ϖ`, so it would be a null set for `μ` as well.
  have hμ := (ae_cutoffMeasure_iff (H := Subgroup.zpowers (scalar ι ϖ)) (ν := count) (μ := μ)
    (p := fun x ↦ ¬(glToGraphIso 𝒪[F] F ι x v = v ∧ glToGraphIso 𝒪[F] F ι x w = w))
    hopen.measurableSet.compl (by rintro ⟨_, k, rfl⟩ x; simp [Subgroup.smul_def])).1
      (measure_eq_zero_iff_ae_notMem.1 h)
  exact (hopen.measure_pos μ ⟨1, by simp⟩).ne' (measure_eq_zero_iff_ae_notMem.2 hμ)

/-- The elements fixing two lattice classes have finite volume in the quotient of `GL_n(F)` by the
powers of the scalar matrix `ϖ`. -/
theorem cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_lt_top [μ.IsHaarMeasure] {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) :
    (Subgroup.zpowers (scalar ι ϖ)).cutoffMeasure μ
      {x | glToGraphIso 𝒪[F] F ι x v = v ∧ glToGraphIso 𝒪[F] F ι x w = w} < ⊤ := by
  have := discreteTopology_zpowers_scalar ι hϖ
  have : HasOrbitCutoff (count : Measure (Subgroup.zpowers (scalar ι ϖ))) (GL ι F) :=
    hasOrbitCutoff_of_properSMul
  obtain ⟨C, -, hC, hvC⟩ := exists_isCompact_subset_zpowers_scalar_mul hϖ
    (S := {g | glToGraphIso 𝒪[F] F ι g v = v}) (by rintro _ ⟨k, rfl⟩ g hg; simpa using hg)
    (isCompact_setOf_glToGraphIso_apply_eq_and_normalizedValuation_det_eq v v)
  refine cutoffMeasure_lt_top_of_forall_exists_smul_mem hC fun x hx ↦ ?_
  obtain ⟨a, ha, c, hc, rfl⟩ := hvC hx.1
  exact ⟨⟨a, ha⟩⁻¹, by simpa [Subgroup.smul_def] using hc⟩

end Orbital

section Elliptic

variable {γ : GL (Fin 2) F}

/-- The orbit of a lattice class under the centralizer of an elliptic element is finite. -/
theorem finite_image_glToGraphIso_centralizer (hγ : Irreducible γ.val.charpoly)
    (x : LatticeClass 𝒪[F] F (Fin 2 → F)) :
    ((glToGraphIso 𝒪[F] F (Fin 2) · x) ''
      (Subgroup.centralizer {γ} : Set (GL (Fin 2) F))).Finite := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  obtain ⟨C, -, hC, hTC⟩ := exists_isCompact_centralizer_subset_zpowers_scalar_mul hγ hϖ
  refine ((isLocallyConstant_glToGraphIso_apply x).finite_image_of_isCompact hC).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨_, ⟨k, rfl⟩, c, hc, rfl⟩ := hTC hh
  exact ⟨c, hc, by simp⟩

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] (μ : Measure (GL (Fin 2) F))
  [μ.IsHaarMeasure] {v w : LatticeClass 𝒪[F] F (Fin 2 → F)}

/-- **The elliptic orbital integral modulo the powers of a scalar uniformizer.** Let `γ` be an
element of `GL₂(F)` with irreducible characteristic polynomial, let `v` and `w` be adjacent lattice
classes, and let `Γ` be the group of powers of a scalar uniformizer. The orbital integral of the
Euler–Poincaré function at `γ` over `Γ \ GL₂(F)`, instead of the quotient by the centralizer of `γ`,
is the volume of `Γ \ S`, where `S` is the stabilizer of the oriented edge `(v, w)`. -/
theorem integral_orbitalMeasure_count_eulerPoincareFunction_of_irreducible
    (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g
        ∂μ.orbitalMeasure count (zpowers_scalar_le_centralizer ϖ {γ}) =
      ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ).real
        {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_modularCharacter_eq_one μ
    (DFunLike.congr_fun Matrix.GeneralLinearGroup.modularCharacter_eq_one)
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have : IsClosed (Subgroup.zpowers (scalar (Fin 2) ϖ) : Set (GL (Fin 2) F)) :=
    Subgroup.isClosed_of_discreteTopology
  have : HasOrbitCutoff (count : Measure (Subgroup.zpowers (scalar (Fin 2) ϖ))) (GL (Fin 2) F) :=
    hasOrbitCutoff_of_properSMul
  have := (Subgroup.zpowers (scalar (Fin 2) ϖ)).countable_of_discreteTopology
  have hΓT := zpowers_scalar_le_centralizer ϖ {γ}
  obtain ⟨C, -, hC, hTC⟩ := exists_isCompact_centralizer_subset_zpowers_scalar_mul hγ hϖ
  have := isFiniteMeasureOnCompacts_orbitalMeasure μ count hΓT
    (GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly hγ.squarefree) hC hTC
  refine integral_orbitalMeasure_eulerPoincareFunction_of_finite hΓT
    (graph_isTree (by simp)) isLocallyConstant_glToGraphIso_apply hvw
    (fun x y hxy ↦ exists_glToGraphIso_apply_eq_of_adj hvw hxy) ?_
    (finite_image_glToGraphIso_centralizer hγ v) ⟨_, 1, one_mem _, rfl⟩ ?_
    (orbitalMeasure_setOf_glToGraphIso_apply_eq_ne_top μ hΓT v v)
    (measure_ne_top_of_subset (fun g hg ↦ hg.1)
      (orbitalMeasure_setOf_glToGraphIso_apply_eq_ne_top μ hΓT v w))
  · rintro _ ⟨k, rfl⟩
    simp
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨γ * h, mul_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) hh, by simp⟩

/-- **The orbital integral of the Euler–Poincaré function at an elliptic element.** Let `γ` be an
element of `GL₂(F)` with irreducible characteristic polynomial and centralizer `T`, let `v` and `w`
be adjacent lattice classes, and let `Γ` be the group of powers of a scalar uniformizer. The orbital
integral at `γ` is `vol(Γ \ S) / vol(Γ \ T)`, where `S` is the stabilizer of the oriented edge
`(v, w)`; the numerator does not depend on `γ`. Both volumes are finite
(`cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_lt_top`,
`isFiniteMeasure_cutoffMeasure_centralizer`) and nonzero
(`cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_pos` for the numerator). -/
theorem integral_orbitalMeasure_eulerPoincareFunction_of_irreducible
    (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure]
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g ∂μ.orbitalMeasure ν le_rfl =
      ((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ).real
          {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} /
        (((Subgroup.zpowers (scalar (Fin 2) ϖ)).subgroupOf
          (Subgroup.centralizer {γ})).cutoffMeasure ν).real univ := by
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have hcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) := isClosed_centralizer _
  have := hcl.locallyCompactSpace
  -- The centralizer is commutative, so its Haar measures are right invariant.
  have := isMulCommutative_centralizer_of_notMem_range_scalar
    (notMem_range_scalar_of_irreducible_charpoly hγ)
  have : ν.IsMulRightInvariant :=
    ⟨fun g ↦ by simpa only [mul_comm' _ g] using map_mul_left_eq_self ν g⟩
  have := Subgroup.discreteTopology_subgroupOf (Subgroup.zpowers (scalar (Fin 2) ϖ))
    (Subgroup.centralizer {γ})
  have := isFiniteMeasure_cutoffMeasure_centralizer hγ hϖ ν
  have key := integral_orbitalMeasure_count_eulerPoincareFunction_of_irreducible μ hγ hϖ hvw
  rw [orbitalMeasure_count_eq_smul μ ν le_rfl (zpowers_scalar_le_centralizer ϖ _),
    integral_smul_measure, smul_eq_mul, ← measureReal_def] at key
  rw [eq_div_iff measureReal_univ_ne_zero, mul_comm, key]

/-- The orbital integral of the Euler–Poincaré function at an elliptic element is positive. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_pos_of_irreducible
    (hγ : Irreducible γ.val.charpoly) (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure]
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    0 < ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g
      ∂μ.orbitalMeasure ν le_rfl := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have hcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) := isClosed_centralizer _
  have := hcl.locallyCompactSpace
  have := Subgroup.discreteTopology_subgroupOf (Subgroup.zpowers (scalar (Fin 2) ϖ))
    (Subgroup.centralizer {γ})
  have := isFiniteMeasure_cutoffMeasure_centralizer hγ hϖ ν
  rw [integral_orbitalMeasure_eulerPoincareFunction_of_irreducible μ hγ hϖ ν hvw]
  exact div_pos (ENNReal.toReal_pos
    (cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_pos μ hϖ).ne'
    (cutoffMeasure_setOf_glToGraphIso_apply_eq_apply_eq_lt_top μ hϖ).ne) measureReal_univ_pos

end Elliptic

section Split

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] (μ : Measure (GL (Fin 2) F))
  [μ.IsHaarMeasure] {γ : GL (Fin 2) F}
  {H : Subgroup (GL (Fin 2) F)} {ν : Measure H} [SFinite ν] [ν.IsInvInvariant]
  [HasOrbitCutoff ν (GL (Fin 2) F)] {v w : LatticeClass 𝒪[F] F (Fin 2 → F)}

/-- **Vanishing of the orbital integral of the Euler–Poincaré function at elements fixing an end.**
Let `e ≠ 0` be an eigenvector of `γ` and of all elements of the subgroup `H` of the centralizer of
`γ`. For adjacent lattice classes `v` and `w`, the orbital integral of the Euler–Poincaré function
at `γ` over `H \ GL₂(F)` is zero. This includes the convention that it is zero if it does not
converge. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_eq_zero_of_mulVec_eq_smul
    (hH : H ≤ Subgroup.centralizer {γ}) (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w)
    {e : Fin 2 → F} (he : e ≠ 0) (hγ : ∃ c : F, γ.val *ᵥ e = c • e)
    (hHe : ∀ h ∈ H, ∃ c : F, h.val *ᵥ e = c • e) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g ∂μ.orbitalMeasure ν hH = 0 := by
  by_cases hfin : μ.orbitalMeasure ν hH {g | glToGraphIso 𝒪[F] F (Fin 2) g v = v} = ⊤
  · refine integral_eulerPoincareFunction_eq_zero_of_measure_eq_top ?_ hfin
    rw [natCard_neighborSet (by simp)]
    have := Finite.one_lt_card (α := IsLocalRing.ResidueField 𝒪[F])
    omega
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_modularCharacter_eq_one μ
    (DFunLike.congr_fun Matrix.GeneralLinearGroup.modularCharacter_eq_one)
  have hP {h : GL (Fin 2) F} (hh : ∃ c : F, h.val *ᵥ e = c • e)
      (x y : LatticeClass 𝒪[F] F (Fin 2 → F)) :
      IsToward e (glToGraphIso 𝒪[F] F (Fin 2) h x) (glToGraphIso 𝒪[F] F (Fin 2) h y) ↔
        IsToward e x y := by
    obtain ⟨c, hc⟩ := hh
    simpa only [glToGraphIso_apply] using
      isToward_linearEquiv_smul_iff_of_apply_eq_smul (c := c) (by simpa using hc)
  exact integral_orbitalMeasure_eulerPoincareFunction_eq_zero (P := IsToward e) hH
    isLocallyConstant_glToGraphIso_apply hvw
    (fun x y hxy ↦ exists_glToGraphIso_apply_eq_of_adj hvw hxy)
    (fun x y ↦ graph_adj_iff_isToward_or_isToward he) (fun x y h ↦ h.not_isToward)
    (existsUnique_isToward (by simp) he) (fun x y ↦ (hP hγ x y).2) (fun h hh ↦ hP (hHe h hh)) hfin

/-- **The orbital integral of the Euler–Poincaré function at an element with an eigenvalue in `F`.**
Let `γ` be a non-scalar element of `GL₂(F)` with an eigenvalue in `F`, for instance a regular
element of a split torus, and let `H` be a subgroup of its centralizer. For adjacent lattice classes
`v` and `w`, the orbital integral of the Euler–Poincaré function at `γ` over `H \ GL₂(F)` is zero.
This includes the convention that it is zero if it does not converge. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_eq_zero_of_isRoot
    (hH : H ≤ Subgroup.centralizer {γ}) (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w)
    (hγ : γ.val ∉ range (Matrix.scalar (Fin 2))) {a : F} (ha : γ.val.charpoly.IsRoot a) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g ∂μ.orbitalMeasure ν hH = 0 := by
  -- The eigenspace of `a` is a line, which every element commuting with `γ` preserves.
  obtain ⟨e, he, hae⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly γ.val a).symm.trans ha)
  have hne : Matrix.scalar (Fin 2) a - γ.val ≠ 0 := fun h ↦ hγ ⟨a, sub_eq_zero.1 h⟩
  have heig {h : GL (Fin 2) F} (hh : h ∈ Subgroup.centralizer {γ}) :
      ∃ c : F, h.val *ᵥ e = c • e := by
    have hcomm : Commute (Matrix.scalar (Fin 2) a - γ.val) h.val :=
      (scalar_commute a (fun _ ↦ mul_comm _ _) _).sub_left
        (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.1 hh)).symm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <|
      mem_span_singleton_of_mulVec_eq_zero_fin_two hne he hae (u := h.val *ᵥ e)
        (by rw [mulVec_mulVec, hcomm.eq, ← mulVec_mulVec, hae, mulVec_zero])
    exact ⟨c, hc.symm⟩
  exact integral_orbitalMeasure_eulerPoincareFunction_eq_zero_of_mulVec_eq_smul μ hH hvw he
    (heig (Subgroup.mem_centralizer_singleton_iff.2 rfl)) fun h hh ↦ heig (hH hh)

/-- **The Euler–Poincaré function detects elliptic elements.** Let `γ` be a non-scalar element of
`GL₂(F)`. For adjacent lattice classes `v` and `w`, the orbital integral of the Euler–Poincaré
function at `γ` is zero if and only if the characteristic polynomial of `γ` is reducible. Otherwise
it is positive (`TauCeti.integral_orbitalMeasure_eulerPoincareFunction_pos_of_irreducible`). -/
theorem integral_orbitalMeasure_eulerPoincareFunction_eq_zero_iff
    (hγ : γ.val ∉ range (Matrix.scalar (Fin 2))) (ν : Measure (Subgroup.centralizer {γ}))
    [ν.IsHaarMeasure] (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g ∂μ.orbitalMeasure ν le_rfl = 0 ↔
      ¬Irreducible γ.val.charpoly := by
  refine ⟨fun h hirr ↦
    (integral_orbitalMeasure_eulerPoincareFunction_pos_of_irreducible μ hirr ν hvw).ne' h,
    fun hred ↦ ?_⟩
  have hdeg : γ.val.charpoly.natDegree = 2 := by simp [charpoly_natDegree_eq_dim]
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero <|
    mt (irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge (by omega)).2 hred
  have hcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) := isClosed_centralizer _
  have := hcl.locallyCompactSpace
  have := isMulCommutative_centralizer_of_notMem_range_scalar hγ
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  have := ν.isInvInvariant_of_isMulRightInvariant
  have := Subgroup.hasOrbitCutoff_of_isClosed ν
  exact integral_orbitalMeasure_eulerPoincareFunction_eq_zero_of_isRoot μ le_rfl hvw hγ
    (isRoot_of_mem_roots ha)

end Split

namespace GL2

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin 2) F)]
  [BorelSpace (GL (Fin 2) F)] (κ : Measure (integralGL 𝒪[F] F (Fin 2)))
  [κ.IsHaarMeasure] (μ : Measure F) [μ.IsAddHaarMeasure] {v w : LatticeClass 𝒪[F] F (Fin 2 → F)}

/-- **The averaged constant term of the Euler–Poincaré function of `GL₂(F)` vanishes** on the
diagonal torus. -/
theorem averagedConstantTerm_eulerPoincareFunction_diagonal_eq_zero
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) (t : Fin 2 → Fˣ) :
    (UpperUnitriangularGroup.finTwoMeasure μ).averagedConstantTerm κ
      (eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w)
        (GeneralLinearGroup.diagonal t) = 0 := by
  obtain ⟨C, hC, hζ⟩ := exists_isCompact_support_eulerPoincareFunction_subset_mul_center v w
  have hcl : IsClosed (diagonalTorus F 2 : Set (GL (Fin 2) F)) := isClosed_diagonalTorus
  have := hcl.locallyCompactSpace
  let ν : Measure (diagonalTorus F 2) := haar
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  have := ν.isInvInvariant_of_isMulRightInvariant
  have := Subgroup.hasOrbitCutoff_of_isClosed ν
  refine (forall_averagedConstantTerm_diagonal_eq_zero_iff μ κ ν haar
    (isLocallyConstant_eulerPoincareFunction isLocallyConstant_glToGraphIso_apply v w).continuous
    hC hζ).2 (fun t ht ↦ ?_) t
  exact integral_orbitalMeasure_eulerPoincareFunction_eq_zero_of_isRoot _ _ hvw
    (notMem_range_scalar_diagGL (ht.ne zero_ne_one)) (a := t 0)
    (by simp [Matrix.charpoly_fin_two]; ring)

/-- **Products of the Euler–Poincaré function with functions of the characteristic polynomial** have
vanishing averaged constant term on the diagonal torus. -/
theorem averagedConstantTerm_eulerPoincareFunction_smul_diagonal_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w)
    {Φ : GL (Fin 2) F → E}
    (hΦ : ∀ g h : GL (Fin 2) F, g.val.charpoly = h.val.charpoly → Φ g = Φ h) (t : Fin 2 → Fˣ) :
    (UpperUnitriangularGroup.finTwoMeasure μ).averagedConstantTerm κ
      (fun g ↦ eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g • Φ g)
        (GeneralLinearGroup.diagonal t) = 0 := by
  by_cases hE : CompleteSpace E
  · rw [averagedConstantTerm_smul_of_charpoly _ _ _ hΦ,
      averagedConstantTerm_eulerPoincareFunction_diagonal_eq_zero κ μ hvw, zero_smul]
  · rw [averagedConstantTerm_def, integral_of_not_completeSpace hE]

/-- The unipotent integral `θ(s, f)` of the product `f` of the Euler–Poincaré function with a
function of the characteristic polynomial vanishes at `s = 0`. -/
theorem unipotentIntegral_eulerPoincareFunction_smul_apply_zero_eq_zero
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) {Φ : GL (Fin 2) F → ℂ}
    (hΦ : ∀ g h : GL (Fin 2) F, g.val.charpoly = h.val.charpoly → Φ g = Φ h) :
    unipotentIntegral κ
      (fun g ↦ eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g • Φ g) 0 = 0 := by
  obtain ⟨C, hC, hζ⟩ := exists_isCompact_support_eulerPoincareFunction_subset_mul_center v w
  have h := unipotentIntegral_apply_zero_eq_zero κ addHaar
    (Complex.continuous_ofReal.comp (isLocallyConstant_eulerPoincareFunction
      isLocallyConstant_glToGraphIso_apply v w).continuous) hC
    ((Function.support_comp_subset Complex.ofReal_zero _).trans hζ) <| by
      simpa [Function.comp_def] using
        averagedConstantTerm_eulerPoincareFunction_smul_diagonal_eq_zero κ addHaar hvw
          (Φ := fun _ ↦ (1 : ℂ)) (fun _ _ _ ↦ rfl) 1
  have hmul := unipotentIntegral_mul_of_charpoly κ
    (Complex.ofReal ∘ eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w) hΦ 0
  rw [h, zero_mul] at hmul
  simpa using hmul

end GL2

end TauCeti
