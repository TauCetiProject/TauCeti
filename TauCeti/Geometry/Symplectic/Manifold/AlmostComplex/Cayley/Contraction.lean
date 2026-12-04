/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cayley.Contractible
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import TauCeti.Topology.UnitInterval

/-!
# The spaces of tame and of compatible almost complex structures are contractible

Let `σ` be a nondegenerate smooth two-form on a manifold `M` with finite-dimensional model, and let
`J₀` be a `Cⁿ` almost complex structure compatible with `σ` at every point. The Cayley chart at
`J₀` (`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyEquiv`) identifies the `Cⁿ` almost
complex structures tamed by `σ` with the `Cⁿ` sections `η` of `End(TM)` whose values lie in the
Cayley balls of `σ` at `J₀`. Each of these balls is balanced, so `η` can be shrunk radially:

`J_t = J₀.cayleyParam ((1 - t) • J₀.cayleyCoord J)`,

for `t ∈ [0, 1]` (`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`). At each point
this is the contraction `TauCeti.SymplecticForm.Compatible.cayleyContraction` of the tame linear
complex structures of the tangent space onto `J₀ x`
(`TauCeti.ContMDiffAlmostComplexStructure.almostComplexStructureAt_tameCayleyContraction`). It
starts at `J`, ends at `J₀`, keeps `J₀` fixed, and keeps compatible structures compatible.

Both the Cayley parametrization and the Cayley coordinate are continuous for the `Cⁿ` topologies
of a covering frame system of `End(TM)`
(`TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyParam_frameTopology`,
`TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyCoord_frameTopology`), and so is scalar
multiplication of sections. So the contraction is continuous jointly in the time and the structure
(`TauCeti.ContMDiffAlmostComplexStructure.continuous_tameCayleyContraction_frameTopology`): it is
a homotopy relative to `J₀` from the identity to the constant map at `J₀`, for the `Cⁿ` topology
and for every regularity `n`, including `n = ∞`. Its restriction to compatible structures is one
too. Since a nondegenerate two-form on a Hausdorff σ-compact manifold admits a compatible smooth
almost complex structure (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`), the spaces of
tame and of compatible `Cⁿ` almost complex structures are contractible, hence path-connected.

These are the parameter spaces of transversality arguments for pseudoholomorphic curves; the
contraction connects any choice of tame or compatible structure, and any continuous family of
them, to a fixed compatible one through structures of the same kind.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`: the radial Cayley contraction
  of the tame `Cⁿ` structures onto `J₀`, at time `t`.
* `TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyContraction`: its restriction to the
  compatible `Cⁿ` structures.
* `TauCeti.ContMDiffAlmostComplexStructure.tameCayleyHomotopy`,
  `TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyHomotopy`: the two contractions as
  homotopies relative to `J₀`, for the `Cⁿ` topology of a covering frame system.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord_tameCayleyContraction`: the contraction
  multiplies the Cayley coordinate at `J₀` by `1 - t`.
* `TauCeti.ContMDiffAlmostComplexStructure.almostComplexStructureAt_tameCayleyContraction`: at
  each point it is the linear Cayley contraction of the tangent space.
* `TauCeti.ContMDiffAlmostComplexStructure.continuous_tameCayleyContraction_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.continuous_compatibleCayleyContraction_frameTopology`:
  the contractions are jointly continuous for the `Cⁿ` topology.
* `TauCeti.ContMDiffAlmostComplexStructure.contractibleSpace_tames_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.contractibleSpace_compatible_frameTopology`: on a
  Hausdorff σ-compact manifold, the tame and the compatible `Cⁿ` structures form contractible
  spaces.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Proposition 2.5.13 and Section 4.1 (the spaces of tame and of compatible almost
  complex structures on a symplectic manifold are contractible).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.2 (spaces of almost complex structures of
  finite regularity).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {J₀ : ContMDiffAlmostComplexStructure I n M}
  (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))

/-! ### The contraction -/

/-- The values of `1 - t` times the Cayley coordinate at `J₀` of a structure tamed by `σ` lie in
the Cayley balls of `σ` at `J₀`. -/
private theorem symm_smul_cayleyCoord_apply_mem_cayleyBall (t : unitInterval)
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) (x : M) :
    (((unitInterval.symm t : ℝ) •
        J₀.cayleyCoord J (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (hJ x))) x).toLinearMap ∈
      (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) :=
  smul_mem_cayleyBall hσ (fun x ↦ (h₀ x).tames) (cayleyCoord_apply_mem_cayleyBall hσ h₀ hJ)
    (unitInterval.abs_coe_le_one _) x

/-- **The radial Cayley contraction of tame structures.** For a `Cⁿ` almost complex structure
`J₀` compatible with `σ` at every point, the `Cⁿ` structure tamed by `σ` whose Cayley coordinate
at `J₀` is `1 - t` times that of `J`, namely
`J₀.cayleyParam ((1 - t) • J₀.cayleyCoord J)`. At time `0` it is `J`, at time `1` it is `J₀`. -/
def tameCayleyContraction (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} :=
  ⟨J₀.cayleyParam ((unitInterval.symm t : ℝ) •
      J₀.cayleyCoord J (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x)))
    (fun x ↦ isUnit_one_add_of_mem_cayleyBall hσ
      (symm_smul_cayleyCoord_apply_mem_cayleyBall hσ h₀ t J.property x)),
    fun x ↦ (tames_cayleyParam_iff hσ (h₀ x) (mul_eq_neg_mul_of_mem_cayleyBall hσ
      (symm_smul_cayleyCoord_apply_mem_cayleyBall hσ h₀ t J.property x)) _).2
      (symm_smul_cayleyCoord_apply_mem_cayleyBall hσ h₀ t J.property x)⟩

/-- The radial Cayley contraction is the Cayley parametrization of `1 - t` times the Cayley
coordinate. -/
theorem coe_tameCayleyContraction (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    (tameCayleyContraction hσ h₀ t J : ContMDiffAlmostComplexStructure I n M) =
      J₀.cayleyParam ((unitInterval.symm t : ℝ) •
          J₀.cayleyCoord J (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x)))
        (fun x ↦ isUnit_one_add_of_mem_cayleyBall hσ
          (smul_mem_cayleyBall hσ (fun x ↦ (h₀ x).tames)
            (cayleyCoord_apply_mem_cayleyBall hσ h₀ J.property)
            (unitInterval.abs_coe_le_one _) x)) :=
  (rfl)

/-- **The radial Cayley contraction multiplies the Cayley coordinate by `1 - t`.** -/
@[simp]
theorem cayleyCoord_tameCayleyContraction (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    J₀.cayleyCoord (tameCayleyContraction hσ h₀ t J)
        (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames
          ((tameCayleyContraction hσ h₀ t J).property x)) =
      (unitInterval.symm t : ℝ) •
        J₀.cayleyCoord J (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x)) := by
  simp only [coe_tameCayleyContraction]
  exact cayleyCoord_cayleyParam (fun x ↦ mul_eq_neg_mul_of_mem_cayleyBall hσ
    (symm_smul_cayleyCoord_apply_mem_cayleyBall hσ h₀ t J.property x)) _

/-- **The radial Cayley contraction is the linear Cayley contraction at every point.** At each
point `x`, the contraction of a tame structure `J` at time `t` induces on the tangent space the
contraction `TauCeti.SymplecticForm.Compatible.cayleyContraction` at time `t` of the tame complex
structure `J x` onto `J₀ x`. -/
theorem almostComplexStructureAt_tameCayleyContraction (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) (x : M) :
    (tameCayleyContraction hσ h₀ t J).val.almostComplexStructureAt x =
      (SymplecticForm.Compatible.cayleyContraction (V := E) (h₀ x)
        (t, ⟨J.val.almostComplexStructureAt x, J.property x⟩)).val := by
  refine (h₀ x).eq_of_cayley_eq ((tameCayleyContraction hσ h₀ t J).property x)
    (SymplecticForm.Compatible.cayleyContraction (V := E) (h₀ x) _).property ?_
  have h := SymplecticForm.Compatible.cayley_cayleyContraction (V := E) (h₀ x) t
    ⟨J.val.almostComplexStructureAt x, J.property x⟩
  refine Eq.trans ?_ h.symm
  rw [cayley_almostComplexStructureAt, ← cayleyCoord_apply
      (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames ((tameCayleyContraction hσ h₀ t J).property x)),
    cayleyCoord_tameCayleyContraction, ContMDiffSection.coe_smul, Pi.smul_apply, cayleyCoord_apply,
    ContinuousLinearMap.toLinearMap_smul, ← cayley_almostComplexStructureAt]
  -- The sides differ by `Subtype.coe_mk` and by reading `TangentSpace I x` as its model `E`.
  rfl

/-- At time `0` the radial Cayley contraction is the identity. -/
@[simp]
theorem tameCayleyContraction_zero
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    tameCayleyContraction hσ h₀ 0 J = J := by
  refine Subtype.ext ?_
  simp only [coe_tameCayleyContraction, unitInterval.symm_zero, Set.Icc.coe_one, one_smul,
    cayleyParam_cayleyCoord]

/-- At time `1` the radial Cayley contraction is the constant map at `J₀`. -/
@[simp]
theorem tameCayleyContraction_one
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    tameCayleyContraction hσ h₀ 1 J = ⟨J₀, fun x ↦ (h₀ x).tames⟩ := by
  refine Subtype.ext ?_
  rw [coe_tameCayleyContraction]
  refine Eq.trans ?_ (cayleyParam_zero (J₀ := J₀) fun x ↦ by simp)
  congr 1
  ext x
  simp

/-- The radial Cayley contraction fixes `J₀` at all times. -/
@[simp]
theorem tameCayleyContraction_self (t : unitInterval) :
    tameCayleyContraction hσ h₀ t ⟨J₀, fun x ↦ (h₀ x).tames⟩ = ⟨J₀, fun x ↦ (h₀ x).tames⟩ := by
  refine Subtype.ext ?_
  rw [coe_tameCayleyContraction]
  refine Eq.trans ?_ (cayleyParam_zero (J₀ := J₀) fun x ↦ by simp)
  congr 1
  ext x
  simp

/-- **The radial Cayley contraction keeps compatible structures compatible.** -/
theorem compatible_tameCayleyContraction (t : unitInterval)
    {J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.val.almostComplexStructureAt x)) (x : M) :
    (hσ.symplecticFormAt x).Compatible
      ((tameCayleyContraction hσ h₀ t J).val.almostComplexStructureAt x) := by
  rw [almostComplexStructureAt_tameCayleyContraction]
  exact SymplecticForm.Compatible.compatible_cayleyContraction (V := E) (h₀ x) t (hJ x)

/-- **The radial Cayley contraction of compatible structures.** For a `Cⁿ` almost complex structure
`J₀` compatible with `σ` at every point, the restriction of
`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction` to the `Cⁿ` structures compatible
with `σ`. At time `0` it is the identity, at time `1` it is the constant map at `J₀`. -/
def compatibleCayleyContraction (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} :=
  ⟨tameCayleyContraction hσ h₀ t ⟨J, fun x ↦ (J.property x).tames⟩,
    compatible_tameCayleyContraction hσ h₀ t J.property⟩

/-- The radial Cayley contraction of compatible structures is that of tame structures. -/
@[simp]
theorem coe_compatibleCayleyContraction (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    (compatibleCayleyContraction hσ h₀ t J : ContMDiffAlmostComplexStructure I n M) =
      tameCayleyContraction hσ h₀ t ⟨J, fun x ↦ (J.property x).tames⟩ :=
  (rfl)

/-- At time `0` the radial Cayley contraction of compatible structures is the identity. -/
@[simp]
theorem compatibleCayleyContraction_zero
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    compatibleCayleyContraction hσ h₀ 0 J = J :=
  Subtype.ext (by simp)

/-- At time `1` the radial Cayley contraction of compatible structures is the constant map at
`J₀`. -/
@[simp]
theorem compatibleCayleyContraction_one
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    compatibleCayleyContraction hσ h₀ 1 J = ⟨J₀, h₀⟩ :=
  Subtype.ext (by simp)

/-- The radial Cayley contraction of compatible structures fixes `J₀` at all times. -/
@[simp]
theorem compatibleCayleyContraction_self (t : unitInterval) :
    compatibleCayleyContraction hσ h₀ t ⟨J₀, h₀⟩ = ⟨J₀, h₀⟩ :=
  Subtype.ext (by simp)

/-! ### Continuity for the `Cⁿ` topology -/

variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **The radial Cayley contraction is continuous** jointly in the time and the structure, for the
`Cⁿ` topology of a covering frame system of `End(TM)`. -/
theorem continuous_tameCayleyContraction_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    Continuous fun p : unitInterval × {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} ↦
      tameCayleyContraction hσ h₀ p.1 p.2 := by
  intro _
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  have := ContMDiffSection.continuousSMul_frameTopology (𝕜 := ℝ) (I := I) (n := n) e U hU
  have hcoord := continuous_cayleyCoord_frameTopology e U hU hcover
    (J₀ := fun _ : unitInterval × {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} ↦ J₀)
    (J := fun p ↦ p.2.val) (fun p x ↦ isUnit_add_of_tames hσ (h₀ x).tames (p.2.property x))
    continuous_const (continuous_subtypeVal.comp continuous_snd)
  have hsmul := ((continuous_subtypeVal.comp unitInterval.continuous_symm).comp
    continuous_fst).smul hcoord
  refine Continuous.subtype_mk ?_ _
  exact (continuous_cayleyParam_frameTopology e U hU hcover (J₀ := fun _ ↦ J₀) _
    continuous_const hsmul).congr fun p ↦ (coe_tameCayleyContraction hσ h₀ p.1 p.2).symm

/-- **The radial Cayley contraction of compatible structures is continuous** jointly in the time
and the structure, for the `Cⁿ` topology of a covering frame system of `End(TM)`. -/
theorem continuous_compatibleCayleyContraction_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    Continuous fun p : unitInterval × {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} ↦
      compatibleCayleyContraction hσ h₀ p.1 p.2 := by
  intro _
  refine Continuous.subtype_mk (continuous_subtypeVal.comp
    ((continuous_tameCayleyContraction_frameTopology hσ h₀ e U hU hcover).comp
      (continuous_fst.prodMk ?_))) _
  exact (continuous_subtypeVal.comp continuous_snd).subtype_mk _

/-! ### Homotopies and contractibility -/

/-- **The tame structures deform onto `J₀`.** For a `Cⁿ` almost complex structure `J₀` compatible
with `σ` at every point, the radial Cayley contraction
`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction` as a homotopy relative to `{J₀}`
from the identity of the space of `Cⁿ` structures tamed by `σ` to the constant map at `J₀`, for
the `Cⁿ` topology of a covering frame system of `End(TM)`. -/
def tameCayleyHomotopy (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := frameTopology (n := n) e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)})
      (ContinuousMap.const _ ⟨J₀, fun x ↦ (h₀ x).tames⟩) {⟨J₀, fun x ↦ (h₀ x).tames⟩} :=
  letI := frameTopology (n := n) e U hU
  { toFun p := tameCayleyContraction hσ h₀ p.1 p.2
    continuous_toFun := continuous_tameCayleyContraction_frameTopology hσ h₀ e U hU hcover
    map_zero_left := tameCayleyContraction_zero hσ h₀
    map_one_left := tameCayleyContraction_one hσ h₀
    prop' t J hJ := by
      rw [Set.mem_singleton_iff] at hJ
      subst hJ
      exact tameCayleyContraction_self hσ h₀ t }

/-- The homotopy `TauCeti.ContMDiffAlmostComplexStructure.tameCayleyHomotopy` is the radial Cayley
contraction. -/
@[simp]
theorem tameCayleyHomotopy_apply (hcover : ∀ x, ∃ i, x ∈ U i) (p : unitInterval ×
    {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    letI := frameTopology (n := n) e U hU
    tameCayleyHomotopy hσ h₀ e U hU hcover p = tameCayleyContraction hσ h₀ p.1 p.2 :=
  (rfl)

/-- **The compatible structures deform onto `J₀`.** For a `Cⁿ` almost complex structure `J₀`
compatible with `σ` at every point, the radial Cayley contraction
`TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyContraction` as a homotopy relative to
`{J₀}` from the identity of the space of `Cⁿ` structures compatible with `σ` to the constant map
at `J₀`, for the `Cⁿ` topology of a covering frame system of `End(TM)`. -/
def compatibleCayleyHomotopy (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := frameTopology (n := n) e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)})
      (ContinuousMap.const _ ⟨J₀, h₀⟩) {⟨J₀, h₀⟩} :=
  letI := frameTopology (n := n) e U hU
  { toFun p := compatibleCayleyContraction hσ h₀ p.1 p.2
    continuous_toFun := continuous_compatibleCayleyContraction_frameTopology hσ h₀ e U hU hcover
    map_zero_left := compatibleCayleyContraction_zero hσ h₀
    map_one_left := compatibleCayleyContraction_one hσ h₀
    prop' t J hJ := by
      rw [Set.mem_singleton_iff] at hJ
      subst hJ
      exact compatibleCayleyContraction_self hσ h₀ t }

/-- The homotopy `TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyHomotopy` is the radial
Cayley contraction of compatible structures. -/
@[simp]
theorem compatibleCayleyHomotopy_apply (hcover : ∀ x, ∃ i, x ∈ U i) (p : unitInterval ×
    {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    letI := frameTopology (n := n) e U hU
    compatibleCayleyHomotopy hσ h₀ e U hU hcover p = compatibleCayleyContraction hσ h₀ p.1 p.2 :=
  (rfl)

/-- A nondegenerate smooth two-form on a Hausdorff σ-compact manifold admits a `Cⁿ` almost complex
structure compatible with it at every point. -/
private theorem exists_compatible_contMDiff [T2Space M] [SigmaCompactSpace M] :
    ∃ J₀ : ContMDiffAlmostComplexStructure I n M,
      ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x) := by
  obtain ⟨J, hJ⟩ := hσ.exists_compatible
  exact ⟨J.toContMDiff n, fun x ↦ by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt] using
      hJ.compatibleAt x⟩

/-- **The tame almost complex structures form a contractible space.** On a Hausdorff σ-compact
manifold with finite-dimensional model, the `Cⁿ` almost complex structures tamed by a
nondegenerate smooth two-form `σ` at every point form a contractible space, for the `Cⁿ` topology
of any covering frame system of `End(TM)`. -/
theorem contractibleSpace_tames_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    ContractibleSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  let _ := frameTopology (n := n) e U hU
  obtain ⟨J₀, h₀⟩ := exists_compatible_contMDiff (n := n) hσ
  exact (contractible_iff_id_nullhomotopic _).2
    ⟨⟨J₀, fun x ↦ (h₀ x).tames⟩, ⟨(tameCayleyHomotopy hσ h₀ e U hU hcover).toHomotopy⟩⟩

/-- **The compatible almost complex structures form a contractible space.** On a Hausdorff
σ-compact manifold with finite-dimensional model, the `Cⁿ` almost complex structures compatible
with a nondegenerate smooth two-form `σ` at every point form a contractible space, for the `Cⁿ`
topology of any covering frame system of `End(TM)`. -/
theorem contractibleSpace_compatible_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    ContractibleSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} := by
  let _ := frameTopology (n := n) e U hU
  obtain ⟨J₀, h₀⟩ := exists_compatible_contMDiff (n := n) hσ
  exact (contractible_iff_id_nullhomotopic _).2
    ⟨⟨J₀, h₀⟩, ⟨(compatibleCayleyHomotopy hσ h₀ e U hU hcover).toHomotopy⟩⟩

end ContMDiffAlmostComplexStructure

end TauCeti
