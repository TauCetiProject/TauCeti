/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
public import TauCeti.Topology.UnitInterval
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# The spaces of tame and compatible almost complex structures are contractible

Let `σ` be a nondegenerate smooth two-form on a manifold `M` with finite-dimensional model, and
let `J₀` be a `Cⁿ` almost complex structure compatible with `σ`. The Cayley chart at `J₀`
(`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyEquiv`) identifies the `Cⁿ` almost complex
structures tamed by `σ` with the `Cⁿ` sections `η` of `End(TM)` whose value at every point lies in
the Cayley ball of `σ` at `J₀`, and it is a homeomorphism for the `Cⁿ` topologies of any covering
frame system of `End(TM)`
(`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_tameCayleyEquiv_frameTopology`). The
Cayley balls are balanced (`TauCeti.SymplecticForm.Tames.balanced_cayleyBall`), so multiplying the
coordinate `η` of `J` by `1 - t` stays in the chart. Since scalar multiplication of sections is
continuous for the `Cⁿ` topology, this is a homotopy from the identity of the space of `σ`-tame
`Cⁿ` structures to the constant map at `J₀`, which keeps `J₀` fixed at all times
(`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`). At every point it scales the
linear Cayley coordinate of the induced complex structure on the tangent space, as the linear
contraction `TauCeti.SymplecticForm.Compatible.cayleyContraction` does. The compatible Cayley
balls are balanced too, so the deformation keeps `σ`-compatible structures compatible, and
restricts to a contraction of the space of `σ`-compatible `Cⁿ` structures onto `J₀`
(`TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyContraction`).

On a Hausdorff σ-compact manifold a compatible `Cⁿ` structure exists for every regularity `n`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_contMDiff`), so the spaces of `σ`-tame
and of `σ`-compatible `Cⁿ` almost complex structures are contractible. Through the
homeomorphism `TauCeti.ContMDiffAlmostComplexStructure.smoothEquiv` at `n = ∞`, so are the spaces
of `σ`-tame and of `σ`-compatible smooth almost complex structures with the `C^∞` topology of
compact convergence of all derivatives.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`: for a `σ`-compatible `J₀`, the
  deformation of the `σ`-tame `Cⁿ` structures onto `J₀`, as a homotopy relative to `{J₀}`.
* `TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyContraction`: its restriction to the
  `σ`-compatible `Cⁿ` structures.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord_tameCayleyContraction`: at time `t` the
  deformation multiplies the Cayley coordinate at `J₀` by `1 - t`.
* `TauCeti.ContMDiffAlmostComplexStructure.cayley_almostComplexStructureAt_tameCayleyContraction`:
  so it multiplies the linear Cayley coordinate at every point by `1 - t`.
* `TauCeti.ContMDiffAlmostComplexStructure.compatible_tameCayleyContraction`: it keeps compatible
  structures compatible.
* `TauCeti.ContMDiffAlmostComplexStructure.contractibleSpace_tames_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.contractibleSpace_compatible_frameTopology`: on a
  Hausdorff σ-compact manifold the spaces of `σ`-tame and of `σ`-compatible `Cⁿ` almost complex
  structures are contractible.
* `TauCeti.SmoothAlmostComplexStructure.contractibleSpace_tames_frameTopology`,
  `TauCeti.SmoothAlmostComplexStructure.contractibleSpace_compatible_frameTopology`: so are the
  spaces of `σ`-tame and of `σ`-compatible smooth almost complex structures.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Section 4.1
  (the spaces of tame and of compatible almost complex structures on a symplectic manifold are
  contractible).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2
  (the spaces of almost complex structures of finite regularity).
-/

public noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {J₀ : ContMDiffAlmostComplexStructure I n M}

omit [FiniteDimensional ℝ E] in
/-- Multiplying a section with values in the Cayley balls of `σ` at `J₀` by a scalar of absolute
value at most one keeps its values in the Cayley balls. -/
theorem smul_mem_cayleyBall
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ∀ x, (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x))
    {s : ℝ} (hs : |s| ≤ 1) (x : M) :
    ((s • η) x).toLinearMap ∈
      (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
  rw [ContMDiffSection.coe_smul, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul]
  exact (h₀ x).tames.balanced_cayleyBall.smul_mem (by rwa [Real.norm_eq_abs]) (hη x)

variable (J₀) in
/-- **The Cayley contraction of tame almost complex structures.** Let `J₀` be a `Cⁿ` almost
complex structure compatible with a nondegenerate two-form `σ`. At time `t` the deformation sends a
`σ`-tame `Cⁿ` structure `J` to the `σ`-tame `Cⁿ` structure whose Cayley coordinate at `J₀` is
`1 - t` times that of `J`. For the `Cⁿ` topology of a covering frame system of `End(TM)`, it is a
homotopy from the identity to the constant map at `J₀` which fixes `J₀`. -/
def tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := frameTopology (n := n) e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)})
      (ContinuousMap.const _ ⟨J₀, fun x ↦ (h₀ x).tames⟩) {⟨J₀, fun x ↦ (h₀ x).tames⟩} :=
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  haveI := ContMDiffSection.continuousSMul_frameTopology (I := I) (n := n) e U hU
  let Φ := J₀.tameCayleyEquiv hσ h₀
  have hΦ : IsHomeomorph Φ := isHomeomorph_tameCayleyEquiv_frameTopology e U hU hσ hcover J₀ h₀
  have hΦ₀ : (Φ.symm ⟨J₀, fun x ↦ (h₀ x).tames⟩ : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = 0 :=
    (coe_tameCayleyEquiv_symm_apply hσ h₀ _).trans (cayleyCoord_self _)
  { toFun := fun p ↦ Φ ⟨(unitInterval.symm p.1 : ℝ) • (Φ.symm p.2 : ContMDiffSection I
        (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x),
      smul_mem_cayleyBall hσ h₀ (Φ.symm p.2).property (unitInterval.abs_coe_le_one _)⟩
    continuous_toFun := hΦ.continuous.comp <| Continuous.subtype_mk
      ((continuous_subtypeVal.comp (unitInterval.continuous_symm.comp continuous_fst)).smul
        (continuous_subtypeVal.comp
          (((Equiv.isHomeomorph_symm_iff Φ).2 hΦ).continuous.comp continuous_snd))) _
    map_zero_left J := (congrArg Φ (Subtype.ext (by simp))).trans (Φ.apply_symm_apply J)
    map_one_left J := (congrArg Φ (Subtype.ext (by
      dsimp only [ContinuousMap.const_apply]
      rw [unitInterval.symm_one, Set.Icc.coe_zero, hΦ₀]
      exact ContMDiffSection.ext fun x ↦ by simp))).trans (Φ.apply_symm_apply _)
    prop' t J hJ := by
      rw [Set.mem_singleton_iff] at hJ
      subst hJ
      exact (congrArg Φ (Subtype.ext (by
        dsimp only [ContinuousMap.id_apply]
        rw [hΦ₀]
        exact ContMDiffSection.ext fun x ↦ by simp))).trans (Φ.apply_symm_apply _) }

/-- At time `t` the deformation `tameCayleyContraction` sends `J` to the image under the Cayley
chart at `J₀` of `1 - t` times the Cayley coordinate of `J`. -/
theorem tameCayleyContraction_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    let _ := frameTopology (n := n) e U hU
    tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J) =
      J₀.tameCayleyEquiv hσ h₀ ⟨(unitInterval.symm t : ℝ) • ((J₀.tameCayleyEquiv hσ h₀).symm J :
        ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x),
        smul_mem_cayleyBall hσ h₀ ((J₀.tameCayleyEquiv hσ h₀).symm J).property
          (unitInterval.abs_coe_le_one _)⟩ :=
  (rfl)

/-- **The Cayley contraction scales the Cayley coordinate.** At time `t` the deformation
`tameCayleyContraction` multiplies the Cayley coordinate at `J₀` by `1 - t`. -/
@[simp]
theorem cayleyCoord_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    let _ := frameTopology (n := n) e U hU
    J₀.cayleyCoord (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val
        (fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames
          ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x)) =
      (unitInterval.symm t : ℝ) •
        J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x) := by
  intro _
  rw [← coe_tameCayleyEquiv_symm_apply hσ h₀, ← coe_tameCayleyEquiv_symm_apply hσ h₀,
    tameCayleyContraction_apply, Equiv.symm_apply_apply]

/-- **The Cayley contraction at every point.** At every point `x`, the structure
`tameCayleyContraction` assigns to `J` at time `t` has linear Cayley coordinate at `J₀` equal to
`1 - t` times that of `J`, as for the linear contraction
`TauCeti.SymplecticForm.Compatible.cayleyContraction` of the tame complex structures on the
tangent space. -/
@[simp]
theorem cayley_almostComplexStructureAt_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) (x : M) :
    let _ := frameTopology (n := n) e U hU
    (J₀.almostComplexStructureAt x).cayley
        ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.almostComplexStructureAt x) =
      (unitInterval.symm t : ℝ) •
        (J₀.almostComplexStructureAt x).cayley (J.val.almostComplexStructureAt x) := by
  intro _
  rw [cayley_almostComplexStructureAt, cayley_almostComplexStructureAt,
    ← cayleyCoord_apply fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames
      ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x),
    ← cayleyCoord_apply fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x),
    cayleyCoord_tameCayleyContraction, ContMDiffSection.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.toLinearMap_smul]

/-- **The Cayley contraction keeps compatible structures compatible.** If `J` is compatible with
`σ`, so is the structure `tameCayleyContraction` assigns to it at every time. -/
theorem compatible_tameCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    {J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.val.almostComplexStructureAt x)) (x : M) :
    let _ := frameTopology (n := n) e U hU
    (hσ.symplecticFormAt x).Compatible
      ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val.almostComplexStructureAt x) := by
  intro _
  rw [← (h₀ x).cayley_mem_compatibleCayleyBall_iff
      ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property x),
    cayley_almostComplexStructureAt_tameCayleyContraction]
  exact (h₀ x).smul_cayley_mem_compatibleCayleyBall (hJ x) (unitInterval.abs_coe_le_one _)

variable (J₀) in
/-- **The Cayley contraction of compatible almost complex structures.** Let `J₀` be a `Cⁿ` almost
complex structure compatible with a nondegenerate two-form `σ`. The restriction of
`tameCayleyContraction` to the `σ`-compatible `Cⁿ` structures is, for the `Cⁿ` topology of a
covering frame system of `End(TM)`, a homotopy from the identity to the constant map at `J₀` which
fixes `J₀`. -/
def compatibleCayleyContraction (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := frameTopology (n := n) e U hU
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : ContMDiffAlmostComplexStructure I n M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)})
      (ContinuousMap.const _ ⟨J₀, h₀⟩) {⟨J₀, h₀⟩} :=
  let _ := frameTopology (n := n) e U hU
  let F := tameCayleyContraction e U hU hσ J₀ hcover h₀
  { toFun := fun p ↦ ⟨(F (p.1, ⟨p.2, fun x ↦ (p.2.property x).tames⟩)).val,
      compatible_tameCayleyContraction e U hU hσ hcover h₀ p.1 p.2.property⟩
    continuous_toFun := Continuous.subtype_mk (continuous_subtypeVal.comp
      (F.continuous.comp (continuous_fst.prodMk
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))) _
    map_zero_left J := Subtype.ext (by simp [F])
    map_one_left J := Subtype.ext (by simp [F])
    prop' t J hJ := by
      rw [Set.mem_singleton_iff] at hJ
      subst hJ
      exact Subtype.ext <| by simpa using congrArg Subtype.val (F.eq_fst t rfl) }

/-- The deformation `compatibleCayleyContraction` is `tameCayleyContraction` on the compatible
structures. -/
@[simp]
theorem coe_compatibleCayleyContraction_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (t : unitInterval)
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    let _ := frameTopology (n := n) e U hU
    (compatibleCayleyContraction e U hU hσ J₀ hcover h₀ (t, J) :
        ContMDiffAlmostComplexStructure I n M) =
      tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, ⟨J, fun x ↦ (J.property x).tames⟩) :=
  (rfl)

/-- **The tame almost complex structures form a contractible space.** On a Hausdorff σ-compact
manifold with finite-dimensional model, the `Cⁿ` almost complex structures tamed by a
nondegenerate two-form `σ` form a contractible space for the `Cⁿ` topology of any covering frame
system of `End(TM)`. -/
theorem contractibleSpace_tames_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    ContractibleSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  intro _
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible_contMDiff (n := n)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨J₀, fun x ↦ (h₀ x).tames⟩,
    ⟨(tameCayleyContraction e U hU hσ J₀ hcover h₀).toHomotopy⟩⟩

/-- **The compatible almost complex structures form a contractible space.** On a Hausdorff
σ-compact manifold with finite-dimensional model, the `Cⁿ` almost complex structures compatible
with a nondegenerate two-form `σ` form a contractible space for the `Cⁿ` topology of any covering
frame system of `End(TM)`. -/
theorem contractibleSpace_compatible_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    ContractibleSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} := by
  intro _
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible_contMDiff (n := n)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨J₀, h₀⟩,
    ⟨(compatibleCayleyContraction e U hU hσ J₀ hcover h₀).toHomotopy⟩⟩

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- The identification of smooth almost complex structures with those of regularity `⊤` is a
homeomorphism for the `C^∞` topologies, and it restricts to the structures satisfying any
pointwise condition. -/
private def smoothEquivSubtype (P : ∀ x, AlmostComplexStructure (TangentSpace I x) → Prop) :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    {J : SmoothAlmostComplexStructure I M // ∀ x, P x (J.almostComplexStructureAt x)} ≃ₜ
      {J : ContMDiffAlmostComplexStructure I ⊤ M // ∀ x, P x (J.almostComplexStructureAt x)} :=
  let _ := frameTopology e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
  ((Equiv.isHomeomorph_symm_iff _).2
    (ContMDiffAlmostComplexStructure.isHomeomorph_smoothEquiv_frameTopology e U hU)).homeomorph
    |>.subtype fun J ↦ by
      simp [IsHomeomorph.homeomorph, toContMDiff_almostComplexStructureAt]

include hσ in
/-- **The tame smooth almost complex structures form a contractible space.** On a Hausdorff
σ-compact manifold with finite-dimensional model, the smooth almost complex structures tamed by a
nondegenerate two-form `σ` form a contractible space for the `C^∞` topology of any covering frame
system of `End(TM)`. -/
theorem contractibleSpace_tames_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    ContractibleSpace {J : SmoothAlmostComplexStructure I M // σ.Tames J} := by
  intro _
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
  have := ContMDiffAlmostComplexStructure.contractibleSpace_tames_frameTopology (n := ⊤) e U hU hσ
    hcover
  exact ((Homeomorph.subtype (.refl _) fun J ↦ hσ.tames_iff).trans
    (smoothEquivSubtype e U hU _)).contractibleSpace

include hσ in
/-- **The compatible smooth almost complex structures form a contractible space.** On a Hausdorff
σ-compact manifold with finite-dimensional model, the smooth almost complex structures compatible
with a nondegenerate two-form `σ` form a contractible space for the `C^∞` topology of any covering
frame system of `End(TM)`. -/
theorem contractibleSpace_compatible_frameTopology [T2Space M] [SigmaCompactSpace M]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    ContractibleSpace {J : SmoothAlmostComplexStructure I M // σ.Compatible J} := by
  intro _
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
  have := ContMDiffAlmostComplexStructure.contractibleSpace_compatible_frameTopology (n := ⊤) e U hU
    hσ hcover
  exact ((Homeomorph.subtype (.refl _) fun J ↦ hσ.compatible_iff).trans
    (smoothEquivSubtype e U hU _)).contractibleSpace

end SmoothAlmostComplexStructure

end TauCeti
