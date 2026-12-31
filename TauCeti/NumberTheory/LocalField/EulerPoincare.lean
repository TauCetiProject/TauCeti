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
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.OrbitCutoff.ClosedOrbit
import TauCeti.MeasureTheory.Measure.Count.Topology
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CompactConjugacy
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ContinuousDet
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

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
conjugacy class of `γ` is closed, which makes all orbital integrals converge.

## Main results

* `TauCeti.isLocallyConstant_glToGraphIso_apply`, `TauCeti.isCompact_setOf_glToGraphIso_apply_eq`:
  `GL_n(F)` acts on the lattice classes of `Fⁿ` with locally constant orbit maps, and with
  stabilizers that are compact once the valuation of the determinant is fixed.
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

section Action

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orbit maps of `GL_n(F)` on lattice classes are locally constant. -/
theorem isLocallyConstant_glToGraphIso_apply (x : LatticeClass 𝒪[F] F (ι → F)) :
    IsLocallyConstant fun g : GL ι F ↦ glToGraphIso 𝒪[F] F ι g x := by
  obtain ⟨h, rfl⟩ := exists_glToGraphIso_apply_eq (mk (stdLattice 𝒪[F] F ι)) x
  -- The stabilizer of the standard vertex contains the open subgroup `GL_n(𝒪)`.
  have hstd : IsLocallyConstant fun g : GL ι F ↦
      glToGraphIso 𝒪[F] F ι g (mk (stdLattice 𝒪[F] F ι)) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun g ↦
      ⟨(g⁻¹ * ·) ⁻¹' (HeckeRing.GLn.integralGL 𝒪[F] F ι : Set (GL ι F)),
        (HeckeRing.GLn.isOpen_integralGL_integer F ι).preimage (continuous_const_mul _),
        by rw [mem_preimage, inv_mul_cancel]; exact one_mem _, fun g' hg' ↦ ?_⟩
    have := glToGraphIso_apply_mk_stdLattice_eq_iff.2
      ⟨1, g⁻¹ * g', hg', by rw [map_one, one_mul]⟩
    simpa [← RelIso.mul_apply, ← map_mul] using
      congrArg (glToGraphIso 𝒪[F] F ι g) this
  simpa only [Function.comp_def, map_mul, RelIso.mul_apply] using
    hstd.comp_continuous (continuous_mul_const h)

/-- The elements of `GL_n(F)` which carry one lattice class to another and have determinant of a
given valuation form a compact set. -/
theorem isCompact_setOf_glToGraphIso_apply_eq (x y : LatticeClass 𝒪[F] F (ι → F)) (n : ℤ) :
    IsCompact {g : GL ι F | glToGraphIso 𝒪[F] F ι g x = y ∧
      normalizedValuation F (det g) = .ofAdd n} := by
  cases isEmpty_or_nonempty ι
  · exact (Set.toFinite _).isCompact
  have hclosed : IsClosed {g : GL ι F | glToGraphIso 𝒪[F] F ι g x = y ∧
      normalizedValuation F (det g) = .ofAdd n} :=
    ((isLocallyConstant_glToGraphIso_apply x).isClosed_fiber y).inter
      (isClosed_singleton.preimage ((TauCeti.continuous_normalizedValuation F).comp
        GeneralLinearGroup.continuous_det))
  obtain ⟨h, rfl⟩ := exists_glToGraphIso_apply_eq (mk (stdLattice 𝒪[F] F ι)) x
  obtain ⟨h', rfl⟩ := exists_glToGraphIso_apply_eq (mk (stdLattice 𝒪[F] F ι)) y
  -- After translation, the set consists of products `a k` with `k ∈ GL_n(𝒪)` and `a` a scalar of
  -- fixed valuation.
  let m : ℤ := (n + (normalizedValuation F (det h)).toAdd -
    (normalizedValuation F (det h')).toAdd) / Fintype.card ι
  refine (((((isCompact_valuationShell (K := F) m).image
    (GeneralLinearGroup.continuous_scalar (n := ι))).mul
    (HeckeRing.GLn.isCompact_integralGL_integer F ι)).image
      ((continuous_const_mul h').mul_const h⁻¹))).of_isClosed_subset hclosed ?_
  rintro g ⟨hg, hdet⟩
  have hfix : glToGraphIso 𝒪[F] F ι (h'⁻¹ * g * h) (mk (stdLattice 𝒪[F] F ι)) =
      mk (stdLattice 𝒪[F] F ι) := by
    rw [map_mul, map_mul, map_inv, RelIso.mul_apply, RelIso.mul_apply, hg, RelIso.inv_apply_self]
  obtain ⟨a, k, hk, hak⟩ := glToGraphIso_apply_mk_stdLattice_eq_iff.1 hfix
  have hval := congrArg (fun g ↦ (normalizedValuation F (det g)).toAdd) hak
  simp only [map_mul, map_inv, hdet, GeneralLinearGroup.det_scalar, map_pow,
    HeckeRing.GLn.normalizedValuation_det_of_mem_integralGL hk, mul_one, toAdd_mul, toAdd_inv,
    toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at hval
  have ha : a ∈ valuationShell F m := by
    rw [mem_valuationShell]
    refine (Int.ediv_eq_of_eq_mul_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ?_).symm
    linarith
  refine ⟨h'⁻¹ * g * h, hak ▸ mul_mem_mul (mem_image_of_mem _ ha) hk, ?_⟩
  simp [mul_assoc]

/-- Every lattice class of `F²` has finitely many neighbours. -/
private theorem finite_neighborSet (x : LatticeClass 𝒪[F] F (Fin 2 → F)) :
    Finite ((graph 𝒪[F] F (Fin 2 → F)).neighborSet x) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_neighborSet (by simp)]; simp)

end Action

section Orbital

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] (μ : Measure (GL (Fin 2) F))
  {γ : GL (Fin 2) F} {H : Subgroup (GL (Fin 2) F)} {ν : Measure H}
  (hH : H ≤ Subgroup.centralizer {γ}) {v w : LatticeClass 𝒪[F] F (Fin 2 → F)}

/-- If the orbital measure is finite on compact sets, the elements carrying one lattice class to
another have finite orbital mass: only those with the determinant of `γ` contribute. -/
theorem orbitalMeasure_setOf_glToGraphIso_apply_eq_ne_top
    [IsFiniteMeasureOnCompacts (μ.orbitalMeasure ν hH)]
    (x y : LatticeClass 𝒪[F] F (Fin 2 → F)) :
    μ.orbitalMeasure ν hH {g | glToGraphIso 𝒪[F] F (Fin 2) g x = y} ≠ ⊤ := by
  have hK := isCompact_setOf_glToGraphIso_apply_eq x y (normalizedValuation F (det γ)).toAdd
  refine ne_of_eq_of_ne ?_ (hK.measure_ne_top (μ := μ.orbitalMeasure ν hH))
  rw [orbitalMeasure_apply _ _ _
    ((isLocallyConstant_glToGraphIso_apply x).isOpen_fiber y).measurableSet,
    orbitalMeasure_apply _ _ _ hK.measurableSet]
  congr 1
  ext g
  simp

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
    rfl

/-- The determinant of a power of the scalar matrix `ϖ` has valuation twice the exponent. -/
private theorem normalizedValuation_det_scalar_zpow {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) (k : ℤ) :
    normalizedValuation F (det (scalar (Fin 2) ϖ ^ k)) = .ofAdd (2 * k) := by
  rw [map_zpow, map_zpow, GeneralLinearGroup.det_scalar, map_pow, (isUniformizer_def ϖ).1 hϖ,
    Fintype.card_fin, ← ofAdd_nsmul, ← ofAdd_zsmul]
  simp [mul_comm]

/-- Up to a power of the scalar matrix `ϖ`, the determinant has valuation `0` or `1`. -/
private theorem exists_normalizedValuation_det_scalar_zpow_mul {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (g : GL (Fin 2) F) : ∃ k : ℤ,
      normalizedValuation F (det ((scalar (Fin 2) ϖ ^ k)⁻¹ * g)) = .ofAdd 0 ∨
      normalizedValuation F (det ((scalar (Fin 2) ϖ ^ k)⁻¹ * g)) = .ofAdd 1 := by
  refine ⟨(normalizedValuation F (det g)).toAdd / 2, ?_⟩
  simp only [map_mul, map_inv, normalizedValuation_det_scalar_zpow hϖ,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]
  lia

/-- The powers of the scalar matrix `ϖ` form a discrete subgroup. -/
theorem discreteTopology_zpowers_scalar {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    DiscreteTopology (Subgroup.zpowers (scalar (Fin 2) ϖ)) := by
  refine .of_continuous_injective
    (f := fun g : Subgroup.zpowers (scalar (Fin 2) ϖ) ↦ normalizedValuation F (det g.val))
    ((TauCeti.continuous_normalizedValuation F).comp
      (GeneralLinearGroup.continuous_det.comp continuous_subtypeVal)) ?_
  rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ h
  have h' : k = l := by
    simp only [normalizedValuation_det_scalar_zpow hϖ, EmbeddingLike.apply_eq_iff_eq] at h
    lia
  simp [h']

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The powers of a scalar matrix commute with `γ`. -/
private theorem zpowers_scalar_le_centralizer (ϖ : Fˣ) :
    Subgroup.zpowers (scalar (Fin 2) ϖ) ≤ Subgroup.centralizer {γ} :=
  (Subgroup.zpowers_le.2 (scalar_mem_center ϖ)).trans (Subgroup.center_le_centralizer _)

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
    (zpowers_scalar_le_centralizer ϖ (Subgroup.mem_zpowers _)) hh
  exact ⟨⟨c, hc⟩, by simp⟩

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] (μ : Measure (GL (Fin 2) F))
  [μ.IsHaarMeasure] {v w : LatticeClass 𝒪[F] F (Fin 2 → F)}

omit [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] in
/-- The powers of the scalar matrix `ϖ` form a closed subgroup. -/
private theorem isClosed_zpowers_scalar {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    IsClosed (Subgroup.zpowers (scalar (Fin 2) ϖ) : Set (GL (Fin 2) F)) :=
  have := discreteTopology_zpowers_scalar hϖ
  Subgroup.isClosed_of_discreteTopology

/-- Integrals over the quotient of `GL₂(F)` by the powers of the scalar matrix `ϖ` can be computed
with an orbit cutoff. -/
private theorem hasOrbitCutoff_zpowers_scalar {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    HasOrbitCutoff (count : Measure (Subgroup.zpowers (scalar (Fin 2) ϖ))) (GL (Fin 2) F) := by
  have := discreteTopology_zpowers_scalar hϖ
  have := isClosed_zpowers_scalar hϖ
  have := (Subgroup.zpowers (scalar (Fin 2) ϖ)).countable_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed _

/-- The stabilizer of an oriented edge has positive volume in the quotient of `GL₂(F)` by the powers
of the scalar matrix `ϖ`. -/
theorem cutoffMeasure_setOf_glToGraphIso_apply_eq_pos {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    0 < (Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ
      {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} := by
  have := discreteTopology_zpowers_scalar hϖ
  have := hasOrbitCutoff_zpowers_scalar hϖ
  have hopen := isOpen_setOf_apply_apply (ρ := glToGraphIso 𝒪[F] F (Fin 2))
    isLocallyConstant_glToGraphIso_apply v w fun a b ↦ a = v ∧ b = w
  rw [pos_iff_ne_zero, ne_eq, ← compl_compl {x | _ ∧ _}, ← mem_ae_iff]
  intro h
  have := (ae_cutoffMeasure_iff (H := Subgroup.zpowers (scalar (Fin 2) ϖ)) (ν := count) (μ := μ)
    (p := fun x ↦ ¬(glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w))
    hopen.measurableSet.compl ?_).1 h
  · refine (hopen.measure_pos μ ⟨1, by simp⟩).ne' ?_
    simpa [ae_iff] using this
  · rintro ⟨_, k, rfl⟩ x
    simp [Subgroup.smul_def]

/-- The stabilizer of an oriented edge has finite volume in the quotient of `GL₂(F)` by the powers
of the scalar matrix `ϖ`. -/
theorem cutoffMeasure_setOf_glToGraphIso_apply_eq_lt_top {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    (Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ
      {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} < ⊤ := by
  have := discreteTopology_zpowers_scalar hϖ
  have := isClosed_zpowers_scalar hϖ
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
  have := discreteTopology_zpowers_scalar hϖ
  have hcl : IsClosed (Subgroup.centralizer {γ} : Set (GL (Fin 2) F)) := isClosed_centralizer _
  have := hcl.locallyCompactSpace
  have := Subgroup.discreteTopology_subgroupOf (Subgroup.zpowers (scalar (Fin 2) ϖ))
    (Subgroup.centralizer {γ})
  have hC := (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 0).union
    (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 1)
  refine Subgroup.isFiniteMeasure_cutoffMeasure_of_isCompact _
    (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC) (eq_univ_iff_forall.2 fun h ↦ ?_)
  obtain ⟨g, hg, c, hc, hgc⟩ := subset_zpowers_scalar_mul hϖ
    (zpowers_scalar_le_centralizer ϖ (Subgroup.mem_zpowers _)) h.property
  exact ⟨⟨g, zpowers_scalar_le_centralizer ϖ hg⟩, hg, ⟨c, hc.elim And.left And.left⟩, hc,
    Subtype.ext hgc⟩

/-- The orbital integral of the Euler–Poincaré function at an elliptic element, over the quotient by
the powers of a scalar matrix instead of the full centralizer. -/
private theorem integral_orbitalMeasure_count_eulerPoincareFunction_of_irreducible
    (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g
        ∂μ.orbitalMeasure count (zpowers_scalar_le_centralizer (γ := γ) ϖ) =
      -((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ).real
        {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_modularCharacter_eq_one μ
    (DFunLike.congr_fun Matrix.GeneralLinearGroup.modularCharacter_eq_one)
  have := discreteTopology_zpowers_scalar hϖ
  have := isClosed_zpowers_scalar hϖ
  have := hasOrbitCutoff_zpowers_scalar hϖ
  have := (Subgroup.zpowers (scalar (Fin 2) ϖ)).countable_of_discreteTopology
  have hΓT := zpowers_scalar_le_centralizer (γ := γ) ϖ
  have := isFiniteMeasureOnCompacts_orbitalMeasure μ count hΓT
    (GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly hγ.squarefree)
    ((isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 0).union
      (isCompact_setOf_mem_centralizer_and_normalizedValuation_det_eq hγ 1))
    (subset_zpowers_scalar_mul hϖ (hΓT (Subgroup.mem_zpowers _)))
  have hfinite := finite_neighborSet v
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
`(v, w)`; the numerator does not depend on `γ`, and both volumes are positive and finite. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_of_irreducible
    (hγ : Irreducible γ.val.charpoly) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure]
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g ∂μ.orbitalMeasure ν le_rfl =
      -(((Subgroup.zpowers (scalar (Fin 2) ϖ)).cutoffMeasure μ).real
          {x | glToGraphIso 𝒪[F] F (Fin 2) x v = v ∧ glToGraphIso 𝒪[F] F (Fin 2) x w = w} /
        (((Subgroup.zpowers (scalar (Fin 2) ϖ)).subgroupOf
          (Subgroup.centralizer {γ})).cutoffMeasure ν).real univ) := by
  have := discreteTopology_zpowers_scalar hϖ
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
  rw [orbitalMeasure_count_eq_smul μ ν le_rfl (zpowers_scalar_le_centralizer ϖ),
    integral_smul_measure, smul_eq_mul, ← measureReal_def] at key
  rw [← neg_div, eq_div_iff measureReal_univ_ne_zero, mul_comm, key]

/-- The orbital integral of the Euler–Poincaré function at an elliptic element is negative. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_neg_of_irreducible
    (hγ : Irreducible γ.val.charpoly) (ν : Measure (Subgroup.centralizer {γ})) [ν.IsHaarMeasure]
    (hvw : (graph 𝒪[F] F (Fin 2 → F)).Adj v w) :
    ∫ g, eulerPoincareFunction (glToGraphIso 𝒪[F] F (Fin 2)) v w g
      ∂μ.orbitalMeasure ν le_rfl < 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have := discreteTopology_zpowers_scalar hϖ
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
