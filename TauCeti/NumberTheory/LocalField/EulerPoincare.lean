/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Standard
public import TauCeti.MeasureTheory.Group.OrbitCutoff.EulerPoincare
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import TauCeti.GroupTheory.BruhatTits.LatticeClass.LocalField
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.OrbitCutoff.ClosedOrbit
import TauCeti.NumberTheory.LocalField.GeneralLinear
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ClosedConjugacy
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ContinuousDet

/-!
# The Euler–Poincaré function of `GL₂` over a local field at elliptic elements

Let `F` be a nonarchimedean local field. The group `GL₂(F)` acts on the tree of homothety classes
of lattices in `F²`, and an oriented edge `(v, w)` of the tree defines the Euler–Poincaré function
`TauCeti.eulerPoincareFunction` of this action, a locally constant function on `GL₂(F)`. This file
computes its orbital integral at an elliptic element `γ`, that is, one with irreducible
characteristic polynomial. With `T` the centralizer of `γ` and `Γ` the group of powers of a scalar
uniformizer,
`∫ ζ(x⁻¹ γ x) dx = -vol(Γ \ S) / vol(Γ \ T)`, the integral being over `T \ GL₂(F)`,
where `S` is the stabilizer of the oriented edge. The numerator does not depend on `γ`, so up to a
constant the orbital integral is minus the inverse of the volume of `T` modulo the centre. The sign
is that of the character of the Steinberg representation at elliptic elements.

The input from the geometry of the tree is that `γ` preserves a finite set of vertices, an orbit of
its centralizer. This follows from the compactness of `T` modulo the centre: the determinant is an
anisotropic quadratic form on the plane `F + F γ`, so its sublevel sets there are compact. The
conjugacy class of `γ` is closed, so its orbital measure is finite on compact sets.

## Main results

* `TauCeti.isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq` and
  `TauCeti.isFiniteMeasure_cutoffMeasure_centralizer`: the centralizer of an elliptic element is
  compact modulo the centre, with finite volume.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_of_irreducible`: the orbital integral of
  the Euler–Poincaré function at an elliptic element.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_neg_of_irreducible`: it is negative.

## References

* R. E. Kottwitz, *Tamagawa numbers*, Annals of Mathematics 127 (1988), 629–646, §2.
* H. Jacquet, R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Mathematics 114,
  §15.
* J.-P. Serre, *Trees*, Chapter II, §1.
-/

public section

open Matrix Module Polynomial MeasureTheory Measure Set ValuativeRel
open Matrix.GeneralLinearGroup (scalar det)
open TauCeti.LatticeClass

open scoped Pointwise MatrixGroups

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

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
  have hK := isCompact_setOf_glToGraphIso_apply_eq x y (normalizedValuation F (det γ)).toAdd
  refine ne_of_eq_of_ne ?_ (hK.measure_ne_top (μ := μ.orbitalMeasure ν hH))
  rw [orbitalMeasure_apply _ _ _
    ((isLocallyConstant_glToGraphIso_apply x).isOpen_fiber y).measurableSet,
    orbitalMeasure_apply _ _ _ hK.measurableSet]
  congr 1
  ext g
  simp

/-- The elements fixing two lattice classes have positive volume in the quotient of `GL_n(F)` by the
powers of the scalar matrix `ϖ`. -/
theorem cutoffMeasure_setOf_glToGraphIso_apply_eq_pos [μ.IsHaarMeasure] {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) :
    0 < (Subgroup.zpowers (scalar ι ϖ)).cutoffMeasure μ
      {x | glToGraphIso 𝒪[F] F ι x v = v ∧ glToGraphIso 𝒪[F] F ι x w = w} := by
  have := discreteTopology_zpowers_scalar ι hϖ
  have : HasOrbitCutoff (count : Measure (Subgroup.zpowers (scalar ι ϖ))) (GL ι F) :=
    hasOrbitCutoff_of_properSMul
  have hopen := isOpen_setOf_apply_apply (ρ := glToGraphIso 𝒪[F] F ι)
    isLocallyConstant_glToGraphIso_apply v w fun a b ↦ a = v ∧ b = w
  rw [pos_iff_ne_zero, ne_eq, ← compl_compl {x | _ ∧ _}, ← mem_ae_iff]
  intro h
  have := (ae_cutoffMeasure_iff (H := Subgroup.zpowers (scalar ι ϖ)) (ν := count) (μ := μ)
    (p := fun x ↦ ¬(glToGraphIso 𝒪[F] F ι x v = v ∧ glToGraphIso 𝒪[F] F ι x w = w))
    hopen.measurableSet.compl ?_).1 h
  · refine (hopen.measure_pos μ ⟨1, by simp⟩).ne' ?_
    simpa [ae_iff] using this
  · rintro ⟨_, k, rfl⟩ x
    simp [Subgroup.smul_def]

end Orbital

section Elliptic

variable {γ : GL (Fin 2) F}

/-- **The centralizer of an elliptic element of `GL₂(F)` is compact modulo the centre.** If the
characteristic polynomial of `γ` is irreducible, the elements of the centralizer of `γ` whose
determinant has a given valuation form a compact set. -/
theorem isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq
    (hγ : Irreducible γ.val.charpoly) (n : ℤ) :
    IsCompact {h : GL (Fin 2) F | h ∈ Subgroup.centralizer {γ} ∧
      normalizedValuation F (det h) = .ofAdd n} := by
  -- The determinant of `x + y γ` is an anisotropic quadratic form in `(x, y)`.
  let p (i : Fin 2) : (Fin 2 → F) →ₗ[F] F := LinearMap.proj i
  let Q : QuadraticForm F (Fin 2 → F) :=
    .linMulLin (p 0 + γ.val.trace • p 1) (p 0) + γ.val.det • .linMulLin (p 1) (p 1)
  have hQ_apply (z : Fin 2 → F) :
      Q z = (z 0 + γ.val.trace * z 1) * z 0 + γ.val.det * (z 1 * z 1) := by
    simp [Q, p, add_mul]
  have hQ : Q.Anisotropic := by
    intro z hz
    rw [hQ_apply] at hz
    have h1 : z 1 = 0 := by
      by_contra h1
      refine hγ.not_isRoot_of_natDegree_ne_one (by simp [charpoly_natDegree_eq_dim])
        (x := -(z 0 / z 1)) ?_
      simp only [charpoly_fin_two, IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul,
        eval_C]
      field_simp
      linear_combination hz
    have h0 : z 0 = 0 := by simpa [h1] using hz
    ext i
    fin_cases i <;> simp [h0, h1]
  have hdet (z : Fin 2 → F) : (Matrix.scalar (Fin 2) (z 0) + z 1 • γ.val).det = Q z := by
    rw [hQ_apply]
    simp [det_fin_two, trace_fin_two]
    ring
  have hA := hQ.isCompact_setOf_normalizedAbsoluteValue_apply_le ((Nat.card 𝓀[F] : ℝ) ^ (-n))
  refine (GeneralLinearGroup.isCompact_setOf_val_mem_and_det_mem
    (hA.image (f := fun z ↦ Matrix.scalar (Fin 2) (z 0) + z 1 • γ.val) ?_)
    (isCompact_valuationShell (K := F) n)).of_isClosed_subset ?_ ?_
  · simp only [Matrix.scalar_apply]
    fun_prop
  · exact (Set.isClosed_centralizer _).inter (isClosed_singleton.preimage
      ((TauCeti.continuous_normalizedValuation F).comp GeneralLinearGroup.continuous_det))
  · rintro h ⟨hh, hn⟩
    obtain ⟨x, y, hxy⟩ := (commute_fin_two_iff
      (notMem_range_scalar_of_irreducible_charpoly hγ)).1
      (mem_centralizer_singleton_iff_commute_val.1 hh)
    have hshell : det h ∈ valuationShell F n := by rw [mem_valuationShell, hn, toAdd_ofAdd]
    refine ⟨⟨![x, y], ?_, by simp [hxy]⟩, hshell⟩
    rw [mem_ofPred_eq, ← hdet, ← normalizedAbsoluteValue_of_mem_valuationShell hshell,
      GeneralLinearGroup.val_det_apply, hxy]
    simp

/-- Up to a power of the scalar matrix `ϖ`, the determinant has valuation `0` or `1`. -/
private theorem exists_normalizedValuation_det_scalar_zpow_mul {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (g : GL (Fin 2) F) : ∃ k : ℤ,
      normalizedValuation F (det ((scalar (Fin 2) ϖ ^ k)⁻¹ * g)) = .ofAdd 0 ∨
      normalizedValuation F (det ((scalar (Fin 2) ϖ ^ k)⁻¹ * g)) = .ofAdd 1 := by
  refine ⟨(normalizedValuation F (det g)).toAdd / 2, ?_⟩
  simp only [map_mul, map_inv, normalizedValuation_det_scalar_zpow hϖ,
    Fintype.card_fin, ← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]
  lia

/-- A subgroup of `GL₂(F)` is contained in the product of the powers of the scalar matrix `ϖ` and of
its elements with determinant of valuation `0` or `1`, if it contains the scalar matrix `ϖ`. -/
private theorem subset_zpowers_scalar_mul {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {T : Subgroup (GL (Fin 2) F)} (hT : scalar (Fin 2) ϖ ∈ T) :
    (T : Set (GL (Fin 2) F)) ⊆ (Subgroup.zpowers (scalar (Fin 2) ϖ) : Set (GL (Fin 2) F)) *
      ({h | h ∈ T ∧ normalizedValuation F (det h) = .ofAdd 0} ∪
        {h | h ∈ T ∧ normalizedValuation F (det h) = .ofAdd 1}) := by
  intro h hh
  obtain ⟨k, hk⟩ := exists_normalizedValuation_det_scalar_zpow_mul hϖ h
  have hmem : (scalar (Fin 2) ϖ ^ k)⁻¹ * h ∈ T := mul_mem (inv_mem (zpow_mem hT k)) hh
  exact ⟨_, ⟨k, rfl⟩, _, hk.imp (⟨hmem, ·⟩) (⟨hmem, ·⟩), mul_inv_cancel_left _ _⟩

/-- The orbit of a lattice class under the centralizer of an elliptic element is finite. -/
theorem finite_image_glToGraphIso_centralizer (hγ : Irreducible γ.val.charpoly)
    (x : LatticeClass 𝒪[F] F (Fin 2 → F)) :
    ((glToGraphIso 𝒪[F] F (Fin 2) · x) ''
      (Subgroup.centralizer {γ} : Set (GL (Fin 2) F))).Finite := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have hC := (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 0).union
    (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 1)
  have := isCompact_iff_compactSpace.1 hC
  refine ((isLocallyConstant_glToGraphIso_apply x).comp_continuous
    (continuous_subtypeVal (p := (· ∈ {h | h ∈ Subgroup.centralizer {γ} ∧
      normalizedValuation F (det h) = .ofAdd 0} ∪ {h | h ∈ Subgroup.centralizer {γ} ∧
      normalizedValuation F (det h) = .ofAdd 1})))).range_finite.subset ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨_, ⟨k, rfl⟩, c, hc, rfl⟩ := subset_zpowers_scalar_mul hϖ
    (zpowers_scalar_le_centralizer ϖ _ (Subgroup.mem_zpowers _)) hh
  exact ⟨⟨c, hc⟩, by simp⟩

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] (μ : Measure (GL (Fin 2) F))
  [μ.IsHaarMeasure] {v w : LatticeClass 𝒪[F] F (Fin 2 → F)}

/-- The stabilizer of an oriented edge has finite volume in the quotient of `GL₂(F)` by the powers
of the scalar matrix `ϖ`. -/
theorem cutoffMeasure_setOf_glToGraphIso_apply_eq_lt_top {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    (Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ
      {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} < ⊤ := by
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have : IsClosed (Subgroup.zpowers (scalar (Fin 2) ϖ) : Set (GL (Fin 2) F)) :=
    Subgroup.isClosed_of_discreteTopology
  refine Subgroup.cutoffMeasure_lt_top_of_subset_mul μ count
    ((isCompact_setOf_glToGraphIso_apply_eq v v 0).union
      (isCompact_setOf_glToGraphIso_apply_eq v v 1)) fun x hx ↦ ?_
  obtain ⟨k, hk⟩ := exists_normalizedValuation_det_scalar_zpow_mul hϖ x
  have hv : glToGraphIso 𝒪[F] F (Fin 2) ((scalar (Fin 2) ϖ ^ k)⁻¹ * x) v = v := by simp [hx.1]
  exact ⟨_, ⟨k, rfl⟩, _, hk.imp (⟨hv, ·⟩) (⟨hv, ·⟩), mul_inv_cancel_left _ _⟩

/-- **The centralizer of an elliptic element has finite volume modulo the centre.** -/
theorem isFiniteMeasure_cutoffMeasure_centralizer (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure] :
    IsFiniteMeasure (((Subgroup.zpowers (scalar (Fin 2) ϖ)).subgroupOf
      (Subgroup.centralizer {γ})).cutoffMeasure ν) := by
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have hcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) := isClosed_centralizer _
  have := hcl.locallyCompactSpace
  have := Subgroup.discreteTopology_subgroupOf (Subgroup.zpowers (scalar (Fin 2) ϖ))
    (Subgroup.centralizer {γ})
  have hC := (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 0).union
    (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 1)
  refine Subgroup.isFiniteMeasure_cutoffMeasure_of_isCompact _
    (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC) (eq_univ_iff_forall.2 fun h ↦ ?_)
  obtain ⟨g, hg, c, hc, hgc⟩ := subset_zpowers_scalar_mul hϖ
    (zpowers_scalar_le_centralizer ϖ _ (Subgroup.mem_zpowers _)) h.property
  exact ⟨⟨g, zpowers_scalar_le_centralizer ϖ _ hg⟩, hg, ⟨c, hc.elim And.left And.left⟩, hc,
    Subtype.ext hgc⟩

/-- The orbital integral of the Euler–Poincaré function at an elliptic element, over the quotient by
the powers of a scalar matrix instead of the full centralizer. -/
private theorem integral_orbitalMeasure_count_eulerPoincareFunction_of_irreducible
    (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g
        ∂μ.orbitalMeasure count (zpowers_scalar_le_centralizer ϖ {γ}) =
      -((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ).real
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
  have := isFiniteMeasureOnCompacts_orbitalMeasure μ count hΓT
    (GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly hγ.squarefree)
    ((isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 0).union
      (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 1))
    (subset_zpowers_scalar_mul hϖ (hΓT (Subgroup.mem_zpowers _)))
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
integral at `γ` is `-vol(Γ \ S) / vol(Γ \ T)`, where `S` is the stabilizer of the oriented edge
`(v, w)`; the numerator does not depend on `γ`. Both volumes are finite
(`cutoffMeasure_setOf_glToGraphIso_apply_eq_lt_top`, `isFiniteMeasure_cutoffMeasure_centralizer`)
and nonzero (`cutoffMeasure_setOf_glToGraphIso_apply_eq_pos` for the numerator). -/
theorem integral_orbitalMeasure_eulerPoincareFunction_of_irreducible
    (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure]
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g ∂μ.orbitalMeasure ν le_rfl =
      -(((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ).real
          {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} /
        (((Subgroup.zpowers (scalar (Fin 2) ϖ)).subgroupOf
          (Subgroup.centralizer {γ})).cutoffMeasure ν).real univ) := by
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
  rw [← neg_div, eq_div_iff measureReal_univ_ne_zero, mul_comm, key]

/-- The orbital integral of the Euler–Poincaré function at an elliptic element is negative. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_neg_of_irreducible
    (hγ : Irreducible γ.val.charpoly) (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure]
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g
      ∂μ.orbitalMeasure ν le_rfl < 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have := discreteTopology_zpowers_scalar (Fin 2) hϖ
  have hcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) := isClosed_centralizer _
  have := hcl.locallyCompactSpace
  have := Subgroup.discreteTopology_subgroupOf (Subgroup.zpowers (scalar (Fin 2) ϖ))
    (Subgroup.centralizer {γ})
  have := isFiniteMeasure_cutoffMeasure_centralizer hγ hϖ ν
  rw [integral_orbitalMeasure_eulerPoincareFunction_of_irreducible μ hγ hϖ ν hvw, neg_lt_zero]
  exact div_pos (ENNReal.toReal_pos (cutoffMeasure_setOf_glToGraphIso_apply_eq_pos μ hϖ).ne'
    (cutoffMeasure_setOf_glToGraphIso_apply_eq_lt_top μ hϖ).ne) measureReal_univ_pos

end Elliptic

end TauCeti
