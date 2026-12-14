/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Cayley
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Admissible almost complex structures on a symplectic suspension

Let `φ` be a diffeomorphism of a finite-dimensional locally compact Hausdorff smooth manifold `M`
preserving a two-form `σ`, let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping
torus, with suspension vector field `T = ∂_t`, and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry the form
`Ω = ds ∧ dt + σ_v`. At every point the tangent space splits as `T X_φ = V ⊕ H` into the vertical
space `V` (`TauCeti.SmoothMappingTorus.suspensionVerticalSubspace`) and the horizontal plane
`H = span(∂_s, T)`, and `V` is a smooth vector bundle of rank `dim M`
(`TauCeti.SmoothMappingTorus.isContMDiffDistribution_suspensionVerticalSubspace`).

A smooth complex structure `J` on the vertical bundle, a smooth section of its endomorphism bundle
with `J² = -1`, extends to the *block* almost complex structure

`J_X (v + a ∂_s + b T) = J v - b ∂_s + a T`,  `v ∈ V`,

on `X_φ` (`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure`). It acts as `J` on `V`
(`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_of_mem`) and sends `∂_s` to `T`
(`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_symm_one_zero`), and it is the only
smooth almost complex structure on `X_φ` with these two properties
(`TauCeti.SmoothMappingTorus.eq_blockAlmostComplexStructure_iff`). It is smooth because the
projection `ξ ↦ ξ - ds(ξ) ∂_s - dt(ξ) T` of `T X_φ` onto `V` along `H` is a smooth bundle map,
`ds` and `dt` being smooth one-forms and `∂_s` and `T` smooth vector fields.

In the splitting, `Ω(ξ, η) = a d - c b + ω_v(v, w)` for `ξ = v + a ∂_s + b T` and
`η = w + c ∂_s + d T`, where `ω_v` is the fiber form pulled back to `X_φ`
(`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_add_smul_add_smul`). Hence
`Ω(ξ, J_X ξ) = a² + b² + ω_v(v, J v)`, and for a nondegenerate `σ` the block structure is
compatible with `Ω` exactly when `J` is compatible with the restriction of `ω_v` to every fibre of
`V` (`TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_iff`).
On `X_φ` these play the role of the admissible almost complex structures of Hutchings and
Sullivan on `ℝ × Y_φ`. Since the vertical
bundle of a σ-compact `M` carries a compatible smooth complex structure
(`exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff`, in the namespace
`TauCeti.SmoothMappingTorus`), `X_φ` carries an `Ω`-compatible almost complex structure sending
`∂_s` to `T` and preserving `V` (`TauCeti.SmoothMappingTorus.exists_compatible_suspensionForm`).
No `φ`-invariant almost complex structure on `M` and no path of structures across the seam
`t ∼ t + 1` is chosen. Every such structure descends from a smooth periodic vertical family
satisfying the seam identity, by
`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eq_iff`.

For smooth complex structures `J₀` and `J₁` on `V`, both compatible with `ω_v`, the Cayley path
`J_t` of `TauCeti.Bundle.ContinuousComplexStructure.cayleyPath` from `J₀` to `J₁` consists of
smooth `ω_v`-compatible complex structures on `V`. Their block structures are therefore
`Ω`-compatible at every time
(`TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_cayleyPath`),
and they are the block structure of `J₀` for `t ≤ 0` and that of `J₁` for `t ≥ 1`
(`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_cayleyPath_of_nonpos`,
`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_cayleyPath_of_one_le`).

The block structure depends smoothly on `J`. Let `J p` be complex structures on `V` depending on a
parameter `p` in a manifold `P`. Their block structures form a smooth section
`(p, q) ↦ (J_X p)_q` of the tangent endomorphism bundle of `X_φ` along the projection
`P × X_φ → X_φ` exactly when `(p, q) ↦ J p q` is a smooth section of the endomorphism bundle of
`V` along it (`TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_family`,
`TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_family_iff`). Since the Cayley
path is jointly smooth in the time and the base point, its block structures are jointly smooth in
the time and the point of `X_φ`
(`TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_cayleyPath`). They are a smooth
homotopy of almost complex structures on `X_φ` from the block structure of `J₀` to that of `J₁`,
`Ω`-compatible at every time when `J₁` is compatible with `ω_v`. With a parameter, the smooth
families of Cayley paths `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath_family`
give smooth families of such homotopies in the same way.

The block structure also depends continuously on `J` for the `C^∞` topologies on compact sets.
The smooth sections of the endomorphism bundle of `V` carry the compact derivative topology
`ContMDiffSection.frameTopology` of a covering frame system, and the smooth almost complex
structures on `X_φ` carry the `C^∞` topology
`TauCeti.SmoothAlmostComplexStructure.frameTopology`. At each point, `A ↦ A_X` is a fixed affine
map of fibre endomorphisms, `A_X = ι_V ∘ A ∘ π_V + R` with the inclusion `ι_V`, the projection
`π_V` along `H` and the horizontal rotation `R = ds ⊗ T - dt ⊗ ∂_s`, and it is smooth on total
spaces. So it acts continuously on sections (`ContMDiffSection.continuous_map_frameTopology`): for
complex structures `J p` on `V` whose sections depend continuously on a parameter `p`, the block
structures `J_X p` depend continuously on `p`
(`TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_frameTopology`). Conversely
`J p = π_V ∘ J_X p ∘ ι_V`, which is again a smooth fibrewise operation, so the vertical structures
depend continuously on `p` exactly when their block structures do
(`TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_frameTopology_iff`). Hence a
homotopy of complex structures on `V` which is continuous in this topology gives a homotopy of
block structures on `X_φ` whose frame coefficients converge, with all their derivatives,
uniformly on compact subsets of the frame domains, to those of the block structure at the limit
parameter.

The same holds in every finite order. For a `C^n` section `S` of the endomorphism bundle of `V`,
`n ≤ ∞`, the block section `S_X` (`TauCeti.SmoothMappingTorus.blockSection`) is the `C^n` section
`v + a ∂_s + b T ↦ S v - b ∂_s + a T` of the tangent endomorphism bundle of `X_φ`. It is
characterized by acting as `S` on `V`, sending `∂_s` to `T` and `T` to `-∂_s`
(`TauCeti.SmoothMappingTorus.eq_blockSection_iff`), and it squares to `-1` when `S` does
(`TauCeti.SmoothMappingTorus.blockSection_comp_self`). Conversely, every `C^n` section `B` sending
`∂_s` to `T` and `T` to `-∂_s` and preserving `V` is a block section, that of its vertical part
`π_V ∘ B ∘ ι_V` (`TauCeti.SmoothMappingTorus.exists_eq_blockSection_iff`). So a complex
structure `J` on `V` given by a `C^n` section `S` has a block `C^n` almost complex structure on
`X_φ` (`TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure`) with endomorphism section
`S_X`; for `n = ∞` this is the block structure above. For covering frame systems, `S ↦ S_X` is a
closed embedding for the compact derivative topologies of `C^n` sections
(`TauCeti.SmoothMappingTorus.isClosedEmbedding_blockSection_frameTopology`): block sections
converge, uniformly on compact sets with their derivatives of order at most `n`, exactly when
their vertical parts do, and limits of block sections are block sections. Hence a family of block
`C^n` structures is continuous for the `C^n` topology exactly when its vertical sections are
(`TauCeti.SmoothMappingTorus.continuous_blockContMDiffAlmostComplexStructure_frameTopology_iff`),
and the two `C^∞` statements above are the case `n = ∞`. Composed with the continuity of Cayley
paths in these topologies
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_frameTopology`), the block
`C^n` structures of the Cayley path between `C^n` complex structures on `V` form a continuous
path for the `C^n` topology
(`continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology`),
and the block structures of the Cayley path between smooth ones a continuous path for the `C^∞`
topology
(`TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_cayleyPath_frameTopology`).

## Main definitions

* `TauCeti.SmoothMappingTorus.blockAlmostComplexStructure φ J hJ`: the block almost complex
  structure on `X_φ` of a smooth complex structure `J` on the vertical bundle.
* `TauCeti.SmoothMappingTorus.blockSection φ S`: the `C^n` block section of a `C^n` section `S`
  of the endomorphism bundle of the vertical bundle.
* `TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure φ J S hS`: the block `C^n`
  almost complex structure on `X_φ` of a complex structure `J` on the vertical bundle given by a
  `C^n` section `S`; `blockAlmostComplexStructure` is its smooth case.

## Main results

* `TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_of_mem`,
  `TauCeti.SmoothMappingTorus.blockAlmostComplexStructure_apply_symm_one_zero`: the block
  structure acts as `J` on `V` and sends `∂_s` to `T`.
* `TauCeti.SmoothMappingTorus.eq_blockAlmostComplexStructure_iff`: these properties characterize
  it.
* `TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_iff`: it is
  compatible with `Ω` exactly when `J` is compatible with `ω_v` on `V`.
* `TauCeti.SmoothMappingTorus.exists_compatible_suspensionForm`: for a σ-compact symplectic
  manifold, `X_φ` carries an `Ω`-compatible almost complex structure sending `∂_s` to `T` and
  preserving `V`.
* `TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_cayleyPath`:
  the block structures along the Cayley path between two `ω_v`-compatible complex structures on
  `V` are `Ω`-compatible.
* `TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_family`,
  `TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_family_iff`: a family of block
  structures is smooth in the parameter and the base point exactly when its vertical structures
  are.
* `TauCeti.SmoothMappingTorus.contMDiff_blockAlmostComplexStructure_cayleyPath`: the block
  structures along a Cayley path are jointly smooth in the time and the base point.
* `TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_frameTopology`,
  `TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_frameTopology_iff`: a family
  of block structures is continuous for the `C^∞` topology exactly when its vertical structures
  are continuous for the compact derivative topology of sections.
* `TauCeti.SmoothMappingTorus.eq_blockSection_iff`,
  `TauCeti.SmoothMappingTorus.blockSection_comp_self`: the characterization of the block section,
  and `S_X² = -1` when `S² = -1`.
* `TauCeti.SmoothMappingTorus.exists_eq_blockSection_iff`: the block sections are exactly the
  sections sending `∂_s` to `T` and `T` to `-∂_s` and preserving `V`.
* `TauCeti.SmoothMappingTorus.blockSection_apply_inj`: two block sections agree at a point exactly
  when their vertical parts do.
* `TauCeti.SmoothMappingTorus.isClosedEmbedding_blockSection_frameTopology`: for every `n ≤ ∞`,
  `S ↦ S_X` is a closed embedding for the compact derivative topologies of `C^n` sections.
* `TauCeti.SmoothMappingTorus.continuous_blockContMDiffAlmostComplexStructure_frameTopology_iff`:
  a family of block `C^n` structures is continuous for the `C^n` topology exactly when its
  vertical sections are continuous for the compact derivative topology.
* `continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology`,
  `TauCeti.SmoothMappingTorus.continuous_blockAlmostComplexStructure_cayleyPath_frameTopology`:
  the block `C^n`, respectively smooth, structures along a Cayley path form a continuous path for
  the `C^n`, respectively `C^∞`, topology.

## Implementation notes

The fibre and vector bundle structures of `V` come from its smooth distribution structure, which
chooses local frames. They are declared once, as the local instances
`TauCeti.SmoothMappingTorus.instFiberBundleSuspensionVerticalSubspace` and
`TauCeti.SmoothMappingTorus.instVectorBundleSuspensionVerticalSubspace`. These are definitionally
the structures in the statement of
`exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff`. For the topologies
on sections, the smooth vector bundle structure of `V` is the local instance
`TauCeti.SmoothMappingTorus.instContMDiffVectorBundleSuspensionVerticalSubspace`.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  `ℝ × Y_φ`).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (compatible complex structures on symplectic vector bundles).
-/

public noncomputable section

open Bundle Function Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}

/-! ### The horizontal frame and coframe -/

variable (φ) in
/-- The circle field `∂_s` of `X_φ = (ℝ / ℤ) × Y_φ`. -/
private def circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  Manifold.prodVectorField (AddCircle.timeVectorField 1) (fun _ ↦ 0) q

variable (φ) in
/-- The suspension field `T` of the mapping torus factor of `X_φ`. -/
private def suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  Manifold.prodVectorField (fun _ ↦ 0) (timeVectorField φ) q

variable (φ) in
/-- The circle covector `ds` of `X_φ`. -/
private def circleCovector (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ :=
  SmoothForm.degreeOneEquiv (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) q

variable (φ) in
/-- The time covector `dt` of `X_φ`, pulled back from the mapping torus factor. -/
private def timeCovector (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ :=
  SmoothForm.degreeOneEquiv (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) q

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tangentSpaceProdEquiv_circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    Manifold.tangentSpaceProdEquiv q (circleField φ q) = ((1 : ℝ), 0) := by
  rw [circleField, Manifold.tangentSpaceProdEquiv_prodVectorField,
    AddCircle.timeVectorField_apply]
  -- The zero of `T_{q.2} Y_φ` is the zero of its model space.
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tangentSpaceProdEquiv_suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    Manifold.tangentSpaceProdEquiv q (suspensionField φ q) = ((0 : ℝ), timeVectorField φ q.2) := by
  rw [suspensionField, Manifold.tangentSpaceProdEquiv_prodVectorField]
  -- The zero of `T_{q.1} (ℝ / ℤ)` is the real number `0`.
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem circleField_eq (q : UnitAddCircle × SmoothMappingTorus φ) :
    circleField φ q = (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) :=
  (Manifold.tangentSpaceProdEquiv q).eq_symm_apply.2 (tangentSpaceProdEquiv_circleField q)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem suspensionField_eq (q : UnitAddCircle × SmoothMappingTorus φ) :
    suspensionField φ q =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) :=
  (Manifold.tangentSpaceProdEquiv q).eq_symm_apply.2 (tangentSpaceProdEquiv_suspensionField q)

omit [FiniteDimensional ℝ E] in
private theorem circleCovector_apply (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    circleCovector φ q ξ = (Manifold.tangentSpaceProdEquiv q ξ).1 := by
  rw [circleCovector, SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_fst_apply,
    AddCircle.timeForm_apply]

omit [FiniteDimensional ℝ E] in
private theorem timeCovector_apply (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    timeCovector φ q ξ =
      mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) q.2 (Manifold.tangentSpaceProdEquiv q ξ).2 := by
  rw [timeCovector, SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.mpullback_snd_apply,
    timeForm_apply]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_circleField :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)).tangent ∞
      (fun q ↦ (⟨q, circleField φ q⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ))) :=
  Manifold.contMDiff_prodVectorField (AddCircle.contMDiff_timeVectorField 1)
    (contMDiff_zeroSection ℝ _)

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_suspensionField :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)).tangent ∞
      (fun q ↦ (⟨q, suspensionField φ q⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ))) :=
  Manifold.contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) (contMDiff_timeVectorField φ)

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_circleCovector :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ)
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ) q (circleCovector φ q)) :=
  (SmoothForm.degreeOneEquiv
    (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))).contMDiff

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_timeCovector :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ)
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ) q (timeCovector φ q)) :=
  (SmoothForm.degreeOneEquiv
    (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ))).contMDiff

omit [FiniteDimensional ℝ E] in
private theorem circleCovector_circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    circleCovector φ q (circleField φ q) = 1 := by
  rw [circleCovector_apply, tangentSpaceProdEquiv_circleField]

omit [FiniteDimensional ℝ E] in
private theorem timeCovector_circleField (q : UnitAddCircle × SmoothMappingTorus φ) :
    timeCovector φ q (circleField φ q) = 0 := by
  rw [timeCovector_apply, tangentSpaceProdEquiv_circleField]
  exact map_zero _

omit [FiniteDimensional ℝ E] in
private theorem circleCovector_suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    circleCovector φ q (suspensionField φ q) = 0 := by
  rw [circleCovector_apply, tangentSpaceProdEquiv_suspensionField]

omit [FiniteDimensional ℝ E] in
private theorem timeCovector_suspensionField (q : UnitAddCircle × SmoothMappingTorus φ) :
    timeCovector φ q (suspensionField φ q) = 1 := by
  rw [timeCovector_apply, tangentSpaceProdEquiv_suspensionField, mfderiv_proj_timeVectorField]

omit [FiniteDimensional ℝ E] in
private theorem circleCovector_eq_zero {q : UnitAddCircle × SmoothMappingTorus φ}
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    circleCovector φ q ξ = 0 := by
  rw [circleCovector_apply]
  exact (mem_suspensionVerticalSubspace_iff.1 hξ).1

omit [FiniteDimensional ℝ E] in
private theorem timeCovector_eq_zero {q : UnitAddCircle × SmoothMappingTorus φ}
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    timeCovector φ q ξ = 0 := by
  rw [timeCovector_apply]
  exact (mem_suspensionVerticalSubspace_iff.1 hξ).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mk_zero_suspensionVerticalSubspace {q : UnitAddCircle × SmoothMappingTorus φ}
    (h : 0 ∈ suspensionVerticalSubspace φ q) :
    (⟨0, h⟩ : suspensionVerticalSubspace φ q) = 0 :=
  (Submodule.mk_eq_zero _ _).2 rfl

/-! ### The vertical projection -/

variable (φ) in
/-- The projection `ξ ↦ ξ - ds(ξ) ∂_s - dt(ξ) T` of `T X_φ` onto the vertical space along the
horizontal plane, as an endomorphism of the tangent space. -/
private def verticalProj (q : UnitAddCircle × SmoothMappingTorus φ) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  ContinuousLinearMap.id ℝ _ - (circleCovector φ q).smulRight (circleField φ q) -
    (timeCovector φ q).smulRight (suspensionField φ q)

omit [FiniteDimensional ℝ E] in
private theorem verticalProj_add_smul_add_smul (q : UnitAddCircle × SmoothMappingTorus φ)
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q)
    (a b : ℝ) :
    verticalProj φ q (v + a • circleField φ q + b • suspensionField φ q) = v := by
  simp only [verticalProj, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, circleCovector_eq_zero hv,
    timeCovector_eq_zero hv, circleCovector_circleField, circleCovector_suspensionField,
    timeCovector_circleField, timeCovector_suspensionField]
  module

omit [FiniteDimensional ℝ E] in
private theorem verticalProj_mem (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    verticalProj φ q ξ ∈ suspensionVerticalSubspace φ q := by
  obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
  rwa [← circleField_eq, ← suspensionField_eq, verticalProj_add_smul_add_smul q hv]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_verticalProj :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        q (verticalProj φ q)) :=
  (contMDiff_id_endomorphism.sub_section
    fun q ↦ (contMDiff_circleCovector q).clm_bundle_smulRight (contMDiff_circleField q)).sub_section
    fun q ↦ (contMDiff_timeCovector q).clm_bundle_smulRight (contMDiff_suspensionField q)

/-! ### The block endomorphism -/

section Endomorphism

variable (q : UnitAddCircle × SmoothMappingTorus φ)
  (A : suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)

/-- The endomorphism `ξ ↦ A ξ_V + ds(ξ) T - dt(ξ) ∂_s` of `T_q X_φ`. -/
private def blockEndomorphism :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  (suspensionVerticalSubspace φ q).subtypeL ∘L A ∘L
      (verticalProj φ q).codRestrict _ (verticalProj_mem q) +
    (circleCovector φ q).smulRight (suspensionField φ q) -
    (timeCovector φ q).smulRight (circleField φ q)

omit [FiniteDimensional ℝ E] in
private theorem blockEndomorphism_apply (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    blockEndomorphism q A ξ =
      (A ⟨verticalProj φ q ξ, verticalProj_mem q ξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) +
        circleCovector φ q ξ • suspensionField φ q - timeCovector φ q ξ • circleField φ q := by
  have hP : (verticalProj φ q).codRestrict _ (verticalProj_mem q) ξ =
      ⟨verticalProj φ q ξ, verticalProj_mem q ξ⟩ :=
    Subtype.ext (ContinuousLinearMap.coe_codRestrict_apply _ _ _ ξ)
  simp only [blockEndomorphism, add_apply, sub_apply, ContinuousLinearMap.comp_apply, hP,
    Submodule.subtypeL_apply, ContinuousLinearMap.smulRight_apply]

omit [FiniteDimensional ℝ E] in
private theorem blockEndomorphism_add_smul_add_smul
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q)
    (a b : ℝ) :
    blockEndomorphism q A (v + a • circleField φ q + b • suspensionField φ q) =
      (A ⟨v, hv⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) + (-b) • circleField φ q +
        a • suspensionField φ q := by
  rw [blockEndomorphism_apply]
  simp only [verticalProj_add_smul_add_smul q hv, map_add, map_smul, circleCovector_eq_zero hv,
    timeCovector_eq_zero hv, circleCovector_circleField, circleCovector_suspensionField,
    timeCovector_circleField, timeCovector_suspensionField]
  module

omit [FiniteDimensional ℝ E] in
private theorem blockEndomorphism_comp_self (hA : A.comp A = -ContinuousLinearMap.id ℝ _) :
    (blockEndomorphism q A).comp (blockEndomorphism q A) = -ContinuousLinearMap.id ℝ _ := by
  ext1 ξ
  obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
  rw [← circleField_eq, ← suspensionField_eq]
  have hAA : (A (A ⟨v, hv⟩) : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) = -v := by
    rw [← ContinuousLinearMap.comp_apply, hA]
    simp
  rw [ContinuousLinearMap.comp_apply, blockEndomorphism_add_smul_add_smul q A hv,
    blockEndomorphism_add_smul_add_smul q A (A ⟨v, hv⟩).property, hAA]
  simp only [neg_apply, ContinuousLinearMap.id_apply]
  module

end Endomorphism

/-! ### The vertical bundle structure -/

variable (φ) in
/-- The vertical bundle `V` of `X_φ` as a fibre bundle with fibre `ℝ^{dim M}`, through its
smooth distribution structure (`TauCeti.IsContMDiffDistribution.fiberBundle`). It chooses local
frames, so it is only a local instance, fixed once for the statements of this file. -/
local instance instFiberBundleSuspensionVerticalSubspace :
    FiberBundle (Fin (finrank ℝ E) → ℝ)
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q :=
  (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).fiberBundle

variable (φ) in
/-- The vertical bundle `V` of `X_φ` is a vector bundle for
`TauCeti.SmoothMappingTorus.instFiberBundleSuspensionVerticalSubspace`. -/
local instance instVectorBundleSuspensionVerticalSubspace :
    VectorBundle ℝ (Fin (finrank ℝ E) → ℝ)
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q :=
  (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).vectorBundle

variable (φ) in
/-- `X_φ` is a `C^(∞ + 1)` manifold, the smoothness that the smooth distribution API asks of the
base for the `C^∞` vertical bundle `V`. -/
local instance instIsManifoldTopAddOne :
    IsManifold (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((∞ : WithTop ℕ∞) + 1)
      (UnitAddCircle × SmoothMappingTorus φ) :=
  .of_le (n := ∞) (by simp)

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

/-- The vertical projection `T X_φ → V` along the horizontal plane, as a smooth section of the
bundle of linear maps from the tangent bundle to `V`. -/
private theorem contMDiff_verticalProj_codRestrict :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] suspensionVerticalSubspace φ q)
        q ((verticalProj φ q).codRestrict _ (verticalProj_mem q))) := by
  have hD := isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)
  have hP := (contMDiff_hom_bundle_iff (verticalProj φ)).1 contMDiff_verticalProj
  exact (contMDiff_hom_bundle_iff _).2 fun p ↦
    hD.contMDiffAt_totalSpace_mk (hP p) fun p ↦ verticalProj_mem _ _

/-- The inclusion `ι_V : V → T X_φ` of the vertical bundle, as a smooth section of the bundle of
linear maps from `V` to the tangent bundle. -/
private theorem contMDiff_subtypeL_suspensionVerticalSubspace :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (ℝ × (ℝ × E)))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          suspensionVerticalSubspace φ q →L[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        q (suspensionVerticalSubspace φ q).subtypeL) := by
  simpa only [IsContMDiffDistribution.inclusionHom_apply] using
    (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).inclusionHom.contMDiff

/-- The block endomorphisms of a family of endomorphisms of `V` along a smooth map `f` into `X_φ`,
smooth as a section along `f`, are smooth as a section along `f`. -/
private theorem contMDiff_blockEndomorphism_comp {f : P → UnitAddCircle × SmoothMappingTorus φ}
    (hf : ContMDiff IP (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ f)
    {A : ∀ p, suspensionVerticalSubspace φ (f p) →L[ℝ] suspensionVerticalSubspace φ (f p)}
    (hA : ContMDiff IP
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun p ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) (f p)
          (A p))) :
    ContMDiff IP ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun p ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        (f p) (blockEndomorphism (f p) (A p))) := by
  -- The vertical part `ξ ↦ A ξ_V` composes the vertical projection, `A` and the inclusion.
  have hπA : ContMDiff IP
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun p ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] suspensionVerticalSubspace φ q)
        (f p) ((A p).comp ((verticalProj φ (f p)).codRestrict _ (verticalProj_mem (f p))))) :=
    hA.clm_bundle_comp (V₁ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
      (V₂ := fun q ↦ suspensionVerticalSubspace φ q) (V₃ := fun q ↦ suspensionVerticalSubspace φ q)
      (contMDiff_verticalProj_codRestrict.comp hf)
  have hV : ContMDiff IP
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun p ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        (f p) ((suspensionVerticalSubspace φ (f p)).subtypeL ∘L
          ((A p).comp ((verticalProj φ (f p)).codRestrict _ (verticalProj_mem (f p)))))) :=
    (contMDiff_subtypeL_suspensionVerticalSubspace.comp hf).clm_bundle_comp
      (V₁ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
      (V₂ := fun q ↦ suspensionVerticalSubspace φ q)
      (V₃ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) hπA
  -- The horizontal part `ξ ↦ ds(ξ) T - dt(ξ) ∂_s` does not depend on `A`.
  have hds : ContMDiff IP ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ)
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ) (f p) (circleCovector φ (f p))) :=
    contMDiff_circleCovector.comp hf
  have hdt : ContMDiff IP ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ)
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ] ℝ) (f p) (timeCovector φ (f p))) :=
    contMDiff_timeCovector.comp hf
  have hs : ContMDiff IP (𝓘(ℝ).prod (𝓘(ℝ).prod I)).tangent ∞
      (fun p ↦ (⟨f p, circleField φ (f p)⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ))) :=
    contMDiff_circleField.comp hf
  have hT : ContMDiff IP (𝓘(ℝ).prod (𝓘(ℝ).prod I)).tangent ∞
      (fun p ↦ (⟨f p, suspensionField φ (f p)⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ))) :=
    contMDiff_suspensionField.comp hf
  exact (hV.add_sectionAlong fun p ↦ (hds p).clm_bundle_smulRight (hT p)).sub_sectionAlong
    fun p ↦ (hdt p).clm_bundle_smulRight (hs p)

variable {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-! ### Block sections of finite order -/

/-- The block endomorphism `A ↦ A_X` of the fibres is a smooth map from the total space of the
endomorphism bundle of `V` to that of the tangent endomorphism bundle of `X_φ`. -/
private theorem contMDiff_totalSpace_blockEndomorphism :
    ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun p : TotalSpace ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) ↦
        (⟨p.proj, blockEndomorphism p.proj p.snd⟩ :
          TotalSpace ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
            (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
                TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q))) :=
  -- This is the block endomorphism of the tautological section along the projection.
  contMDiff_blockEndomorphism_comp (Bundle.contMDiff_proj _) contMDiff_id

variable {n : ℕ∞}

variable (φ) in
/-- **The block section of a `C^n` section of `End(V)`.** For a `C^n` section `S` of the
endomorphism bundle of the vertical bundle `V` of `X_φ`, `n ≤ ∞`, this is the `C^n` section
`q ↦ S_X q` of the tangent endomorphism bundle of `X_φ` with

`S_X q (v + a ∂_s + b T) = S q v - b ∂_s + a T`,  `v ∈ V`.

When `S` is a complex structure on `V`, its block section squares to `-1`
(`TauCeti.SmoothMappingTorus.blockSection_comp_self`); it is then the endomorphism section of the
block `C^n` almost complex structure
(`TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure`) on `X_φ`. -/
def blockSection
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) :
    Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯ :=
  ContMDiffSection.map (fun q A ↦ blockEndomorphism q A)
    (contMDiff_totalSpace_blockEndomorphism.of_le (WithTop.coe_le_coe.2 le_top)) S

section BlockSection

variable (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
  (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
  fun q : UnitAddCircle × SmoothMappingTorus φ ↦
    suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯)
  (q : UnitAddCircle × SmoothMappingTorus φ)

/-- The block section at `q` is the block endomorphism of `S q`. -/
private theorem blockSection_apply : blockSection φ S q = blockEndomorphism q (S q) :=
  ContMDiffSection.map_apply _ _ S q

/-- The block section in the splitting `ξ = v + a ∂_s + b T` of a tangent vector. -/
private theorem blockSection_add_smul_add_smul {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hv : v ∈ suspensionVerticalSubspace φ q) (a b : ℝ) :
    blockSection φ S q (v + a • circleField φ q + b • suspensionField φ q) =
      (S q ⟨v, hv⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) + (-b) • circleField φ q +
        a • suspensionField φ q := by
  rw [blockSection_apply]
  exact blockEndomorphism_add_smul_add_smul q (S q) hv a b

/-- **The block section acts as `S` on the vertical bundle.** -/
@[simp]
theorem blockSection_apply_of_mem {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockSection φ S q ξ = (S q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) := by
  simpa using blockSection_add_smul_add_smul S q hξ 0 0

/-- **The block section sends `∂_s` to the suspension vector field `T`.** Both are written in the
product splitting `T_q X_φ = T_{q.1} (ℝ / ℤ) × T_{q.2} Y_φ`, the simp normal form of tangent
vectors of `X_φ`. -/
@[simp]
theorem blockSection_apply_one_zero :
    blockSection φ S q
        (((1 : ℝ), 0) : TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) =
      (((0 : ℝ), timeVectorField φ q.2) :
        TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) := by
  have h : blockSection φ S q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) := by
    rw [← circleField_eq, ← suspensionField_eq]
    simpa [mk_zero_suspensionVerticalSubspace] using
      blockSection_add_smul_add_smul S q (Submodule.zero_mem (suspensionVerticalSubspace φ q)) 1 0
  rwa [Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply] at h

/-- **The block section sends the suspension vector field `T` to `-∂_s`.** Both are written in the
product splitting `T_q X_φ = T_{q.1} (ℝ / ℤ) × T_{q.2} Y_φ`, the simp normal form of tangent
vectors of `X_φ`. -/
@[simp]
theorem blockSection_apply_zero_timeVectorField :
    blockSection φ S q
        (((0 : ℝ), timeVectorField φ q.2) :
          TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) =
      -(((1 : ℝ), 0) : TangentSpace 𝓘(ℝ) q.1 × TangentSpace (𝓘(ℝ).prod I) q.2) := by
  have h : blockSection φ S q
      ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
        -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) := by
    rw [← circleField_eq, ← suspensionField_eq]
    simpa [mk_zero_suspensionVerticalSubspace] using
      blockSection_add_smul_add_smul S q (Submodule.zero_mem (suspensionVerticalSubspace φ q)) 0 1
  rwa [Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply] at h

/-- The block section preserves the vertical bundle. -/
theorem blockSection_apply_mem {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockSection φ S q ξ ∈ suspensionVerticalSubspace φ q := by
  rw [blockSection_apply_of_mem S q hξ]
  exact (S q ⟨ξ, hξ⟩).property

/-- **The block section at a point is determined by `S` at that point.** Two `C^n` sections of
`End(V)` have the same block section at `q` exactly when they agree at `q`. -/
@[simp]
theorem blockSection_apply_inj
    {S' : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯} :
    blockSection φ S q = blockSection φ S' q ↔ S q = S' q := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_, fun h ↦ by
    rw [blockSection_apply, blockSection_apply, h]⟩
  have hv := ContinuousLinearMap.ext_iff.1 h v
  rwa [blockSection_apply_of_mem S q v.property, blockSection_apply_of_mem S' q v.property] at hv

/-- **The block section is determined by `S`.** A `C^n` section of the tangent endomorphism bundle
of `X_φ` is the block section of `S` exactly when it sends `∂_s` to the suspension vector field
`T`, sends `T` to `-∂_s`, and acts as `S` on the vertical bundle. -/
theorem eq_blockSection_iff
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯) :
    B = blockSection φ S ↔
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
          -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        (hξ : ξ ∈ suspensionVerticalSubspace φ q),
        B q ξ = (S q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) := by
  refine ⟨?_, fun ⟨hs, hT, hV⟩ ↦
    ContMDiffSection.ext fun q ↦ ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  · rintro rfl
    simp only [Manifold.tangentSpaceProdEquiv_symm_apply]
    exact ⟨blockSection_apply_one_zero S, blockSection_apply_zero_timeVectorField S,
      fun q _ hξ ↦ blockSection_apply_of_mem S q hξ⟩
  · -- Both sections are linear at `q` and agree on `V`, on `∂_s` and on `T`.
    obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
    rw [← circleField_eq, ← suspensionField_eq, blockSection_add_smul_add_smul S q hv]
    have hs' : B q (circleField φ q) = suspensionField φ q := by
      rw [circleField_eq, suspensionField_eq, hs]
    have hT' : B q (suspensionField φ q) = -circleField φ q := by
      rw [suspensionField_eq, circleField_eq, hT]
    simp only [map_add, map_smul, hV q v hv, hs', hT']
    module

/-- **The block section of a complex structure squares to `-1`.** If `S q` is a complex
structure on the vertical space at `q`, then so is the block section on the tangent space. -/
theorem blockSection_comp_self (hS : (S q).comp (S q) = -ContinuousLinearMap.id ℝ _) :
    (blockSection φ S q).comp (blockSection φ S q) = -ContinuousLinearMap.id ℝ _ := by
  rw [blockSection_apply]
  exact blockEndomorphism_comp_self q (S q) hS

end BlockSection

variable (φ) in
/-- **The block `C^n` almost complex structure of a `C^n` complex structure on `V`.** For a
complex structure `J` on the vertical bundle `V` of `X_φ` given by a `C^n` section `S` of its
endomorphism bundle, `n ≤ ∞`, this is the `C^n` almost complex structure on `X_φ` whose
endomorphism section is the block section `S_X`: it acts as `J` on `V`, sends `∂_s` to the
suspension vector field `T` and `T` to `-∂_s`. -/
def blockContMDiffAlmostComplexStructure
    (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q))
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯)
    (hS : ∀ q, S q = J q) :
    ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ) where
  toEndomorphism := blockSection φ S
  square_neg q := blockSection_comp_self S q (by rw [hS q]; exact J.comp_self q)

/-- The endomorphism section of the block `C^n` almost complex structure is the block section. -/
@[simp]
theorem blockContMDiffAlmostComplexStructure_toEndomorphism
    (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q))
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯)
    (hS : ∀ q, S q = J q) :
    (blockContMDiffAlmostComplexStructure φ J S hS).toEndomorphism = blockSection φ S :=
  (rfl)

/-! ### The block almost complex structure -/

section Block

variable (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q))
  (hJ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J q)))

variable (φ) in
/-- **The block almost complex structure of a complex structure on the vertical bundle.** For a
complex structure `J` on the vertical bundle `V` of `X_φ = (ℝ / ℤ) × Y_φ` which is a smooth
section of its endomorphism bundle, this is the smooth almost complex structure
`v + a ∂_s + b T ↦ J v - b ∂_s + a T` on `X_φ`, `v ∈ V`: it acts as `J` on `V`, sends `∂_s` to
the suspension vector field `T` and `T` to `-∂_s`. It is the block `C^∞` almost complex structure
`TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure`, as a smooth structure. -/
def blockAlmostComplexStructure :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ) :=
  (blockContMDiffAlmostComplexStructure φ (n := ⊤) J ⟨fun q ↦ J q, hJ⟩ fun _ ↦ rfl).toSmooth

/-- **The block almost complex structure is the block section.** For a smooth complex structure
`J` on the vertical bundle, given by the smooth section `S` of its endomorphism bundle, the
endomorphism section of the block almost complex structure of `J` is the block section of `S`. -/
theorem blockAlmostComplexStructure_toEndomorphism
    {S : Cₛ^∞⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS : ∀ q, S q = J q) :
    (blockAlmostComplexStructure φ J hJ).toEndomorphism = blockSection φ S := by
  rw [blockAlmostComplexStructure, ContMDiffAlmostComplexStructure.toSmooth_toEndomorphism,
    blockContMDiffAlmostComplexStructure_toEndomorphism]
  exact congrArg (blockSection φ) (ContMDiffSection.ext fun q ↦ (hS q).symm)

/-- The block structure acts as the block section of `J`. -/
private theorem blockAlmostComplexStructure_apply (q : UnitAddCircle × SmoothMappingTorus φ)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    blockAlmostComplexStructure φ J hJ q ξ = blockSection φ ⟨fun q ↦ J q, hJ⟩ q ξ :=
  congrArg (fun B ↦ B q ξ) (blockAlmostComplexStructure_toEndomorphism J hJ fun _ ↦ rfl)

/-- The endomorphism section of the block structure is the block endomorphism of `J`. -/
private theorem blockAlmostComplexStructure_toEndomorphism_apply
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    (blockAlmostComplexStructure φ J hJ).toEndomorphism q = blockEndomorphism q (J q) := by
  rw [blockAlmostComplexStructure_toEndomorphism J hJ (S := ⟨fun q ↦ J q, hJ⟩) fun _ ↦ rfl]
  exact blockSection_apply _ q

/-- The block structure in the splitting `ξ = v + a ∂_s + b T` of a tangent vector. -/
private theorem blockAlmostComplexStructure_add_smul_add_smul
    (q : UnitAddCircle × SmoothMappingTorus φ) {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hv : v ∈ suspensionVerticalSubspace φ q) (a b : ℝ) :
    blockAlmostComplexStructure φ J hJ q (v + a • circleField φ q + b • suspensionField φ q) =
      (J q ⟨v, hv⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) + (-b) • circleField φ q +
        a • suspensionField φ q :=
  (blockAlmostComplexStructure_apply J hJ q _).trans (blockSection_add_smul_add_smul _ q hv a b)

/-- **The block structure acts as `J` on the vertical bundle.** -/
theorem blockAlmostComplexStructure_apply_of_mem (q : UnitAddCircle × SmoothMappingTorus φ)
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockAlmostComplexStructure φ J hJ q ξ =
      (J q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :=
  (blockAlmostComplexStructure_apply J hJ q ξ).trans (blockSection_apply_of_mem _ q hξ)

/-- **The block structure sends `∂_s` to the suspension vector field `T`.** -/
theorem blockAlmostComplexStructure_apply_symm_one_zero
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    blockAlmostComplexStructure φ J hJ q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) := by
  rw [blockAlmostComplexStructure_apply, Manifold.tangentSpaceProdEquiv_symm_apply,
    Manifold.tangentSpaceProdEquiv_symm_apply]
  exact blockSection_apply_one_zero _ q

/-- The block structure preserves the vertical bundle. -/
theorem blockAlmostComplexStructure_apply_mem (q : UnitAddCircle × SmoothMappingTorus φ)
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ∈ suspensionVerticalSubspace φ q) :
    blockAlmostComplexStructure φ J hJ q ξ ∈ suspensionVerticalSubspace φ q := by
  rw [blockAlmostComplexStructure_apply]
  exact blockSection_apply_mem _ q hξ

/-- **The block structure is determined by `J`.** A smooth almost complex structure on `X_φ` is
the block structure of `J` exactly when it sends `∂_s` to the suspension vector field `T` and acts
as `J` on the vertical bundle. -/
theorem eq_blockAlmostComplexStructure_iff
    (J' : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)) :
    J' = blockAlmostComplexStructure φ J hJ ↔
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        J' q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
        (hξ : ξ ∈ suspensionVerticalSubspace φ q),
        J' q ξ = (J q ⟨ξ, hξ⟩ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) := by
  rw [← SmoothAlmostComplexStructure.toEndomorphism_injective.eq_iff,
    blockAlmostComplexStructure_toEndomorphism J hJ (S := ⟨fun q ↦ J q, hJ⟩) fun _ ↦ rfl,
    eq_blockSection_iff]
  -- An almost complex structure with `J' ∂_s = T` sends `T` to `-∂_s`.
  exact ⟨fun ⟨hs, _, hV⟩ ↦ ⟨hs, hV⟩,
    fun ⟨hs, hV⟩ ↦ ⟨hs, fun q ↦ apply_symm_zero_timeVectorField (hs q), hV⟩⟩

/-- **Compatibility of the block structure.** For a nondegenerate `σ`, the block structure of `J`
is compatible with `Ω = ds ∧ dt + σ_v` exactly when `J` is compatible, on every fibre of the
vertical bundle, with the restriction of `ω_v`, the fiber form pulled back to `X_φ`. -/
theorem compatible_suspensionForm_blockAlmostComplexStructure_iff (hσn : σ.IsNondegenerate) :
    (suspensionForm φ σ hσ).Compatible (blockAlmostComplexStructure φ J hJ) ↔
      ∀ q, (SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
          (J.almostComplexStructureAt q) := by
  simp only [SymplecticForm.compatible_iff, SymplecticForm.invariant_iff, SymplecticForm.Tames,
    SmoothTwoForm.restrictSymplecticForm_apply,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply]
  constructor
  · -- Restrict the invariance and tameness of `Ω` to vertical vectors.
    rintro ⟨hinv, htame⟩ q
    refine ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩
    · have h := SmoothTwoForm.invariant_iff.1 hinv q v w
      rwa [blockAlmostComplexStructure_apply_of_mem J hJ q v.property,
        blockAlmostComplexStructure_apply_of_mem J hJ q w.property,
        eval₂_suspensionForm_of_mem_suspensionVerticalSubspace (J q v).property (J q w).property,
        eval₂_suspensionForm_of_mem_suspensionVerticalSubspace v.property w.property] at h
    · have h := SmoothTwoForm.tames_iff.1 htame q v (by simpa using hv)
      rwa [blockAlmostComplexStructure_apply_of_mem J hJ q v.property,
        eval₂_suspensionForm_of_mem_suspensionVerticalSubspace v.property (J q v).property] at h
  · -- In the splitting `ξ = v + a ∂_s + b T`, `Ω(ξ, J ξ) = a² + b² + ω_v(v, J v)`.
    intro h
    refine ⟨SmoothTwoForm.invariant_iff.2 fun q ξ η ↦ ?_,
      SmoothTwoForm.tames_iff.2 fun q ξ hξ ↦ ?_⟩
    · obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
      obtain ⟨w, hw, c, d, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q η
      rw [← circleField_eq, ← suspensionField_eq,
        blockAlmostComplexStructure_add_smul_add_smul J hJ q hv,
        blockAlmostComplexStructure_add_smul_add_smul J hJ q hw, circleField_eq, suspensionField_eq,
        eval₂_suspensionForm_add_smul_add_smul q (J q ⟨v, hv⟩).property (J q ⟨w, hw⟩).property,
        eval₂_suspensionForm_add_smul_add_smul q hv hw, (h q).1 ⟨v, hv⟩ ⟨w, hw⟩]
      ring
    · exact eval₂_suspensionForm_apply_pos (blockAlmostComplexStructure_apply_symm_one_zero J hJ q)
        (fun v hv ↦ by
          rw [blockAlmostComplexStructure_apply_of_mem J hJ q hv]; exact (J q ⟨v, hv⟩).property)
        (fun v hv hv0 ↦ by
          rw [blockAlmostComplexStructure_apply_of_mem J hJ q hv]
          exact (h q).2 ⟨v, hv⟩ (by simpa using hv0)) hξ

end Block

/-! ### Smooth families of block structures -/

section Family

variable {J : P → Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
  (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}

/-- **Block structures depend smoothly on the vertical structure.** Let `J p` be complex
structures on the vertical bundle `V` of `X_φ` depending smoothly on a parameter `p` in a manifold
`P`, in the sense that `(p, q) ↦ J p q` is a smooth section of the endomorphism bundle of `V` along
the projection `P × X_φ → X_φ`. Then the block structures of the `J p` form a smooth section
`(p, q) ↦ (J_X p)_q` of the tangent endomorphism bundle of `X_φ` along the same projection. -/
theorem contMDiff_blockAlmostComplexStructure_family
    (hJ : ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
            (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) r.2
            (J r.1 r.2))) :
    ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
          (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
          r.2 ((blockAlmostComplexStructure φ (J r.1)
            (hJ.comp (contMDiff_const.prodMk contMDiff_id))).toEndomorphism r.2)) := by
  -- The endomorphism of `blockAlmostComplexStructure` at `q` is `blockEndomorphism q (J q)`, so
  -- this is the lemma for `blockEndomorphism` along `Prod.snd`.
  simpa only [blockAlmostComplexStructure_toEndomorphism_apply] using
    contMDiff_blockEndomorphism_comp contMDiff_snd hJ

/-- **A family of block structures is smooth exactly when its vertical structures are.** For
complex structures `J p` on the vertical bundle `V` of `X_φ`, each a smooth section of the
endomorphism bundle of `V`, the block structures `(p, q) ↦ (J_X p)_q` form a smooth section of the
tangent endomorphism bundle of `X_φ` along the projection `P × X_φ → X_φ` if and only if
`(p, q) ↦ J p q` is a smooth section of the endomorphism bundle of `V` along it. -/
theorem contMDiff_blockAlmostComplexStructure_family_iff
    (hJ : ∀ p, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
          (J p q))) :
    ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
        (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
            (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
                TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
            r.2 ((blockAlmostComplexStructure φ (J r.1) (hJ r.1)).toEndomorphism r.2)) ↔
      ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
            (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) r.2
            (J r.1 r.2)) := by
  refine ⟨fun hB ↦ ?_, contMDiff_blockAlmostComplexStructure_family⟩
  have hD := isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)
  -- On `P × V`, the map `(p, v) ↦ J p v` is the block structure of `J p` applied to `v` as a
  -- tangent vector, which lies in `V` again.
  have hB' := ((contMDiff_hom_bundle_prod_iff fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
      (blockAlmostComplexStructure φ (J r.1) (hJ r.1)).toEndomorphism r.2).1 hB).comp
    (contMDiff_fst.prodMk (hD.contMDiff_totalSpace_inclusion.comp contMDiff_snd))
  refine (contMDiff_hom_bundle_prod_iff fun r ↦ J r.1 r.2).2 fun p ↦
    (hD.contMDiffAt_totalSpace_mk (hB' p) fun p ↦ blockAlmostComplexStructure_apply_mem
      (J p.1) (hJ p.1) p.2.proj p.2.snd.property).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1
  exact Subtype.ext
    (blockAlmostComplexStructure_apply_of_mem (J p.1) (hJ p.1) p.2.proj p.2.snd.property).symm

end Family

/-! ### Continuity in the `C^n` topologies -/

section Topology

variable (φ) in
/-- The vertical bundle `V` of `X_φ` is a smooth vector bundle for
`TauCeti.SmoothMappingTorus.instFiberBundleSuspensionVerticalSubspace`, so its smooth sections and
those of its endomorphism bundle carry the compact derivative topologies. -/
local instance instContMDiffVectorBundleSuspensionVerticalSubspace :
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)
      (𝓘(ℝ).prod (𝓘(ℝ).prod I)) :=
  (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).contMDiffVectorBundle

omit [FiniteDimensional ℝ E] in
/-- The vertical projection is the identity on the vertical bundle. -/
private theorem verticalProj_of_mem {q : UnitAddCircle × SmoothMappingTorus φ}
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q) :
    verticalProj φ q v = v := by
  simpa using verticalProj_add_smul_add_smul q hv 0 0

/-- The vertical block `B ↦ π_V ∘ B ∘ ι_V` of the fibres is a smooth map from the total space of
the tangent endomorphism bundle of `X_φ` to that of the endomorphism bundle of `V`. -/
private theorem contMDiff_totalSpace_verticalBlock :
    ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E))))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun p : TotalSpace ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
          (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) ↦
        (⟨p.proj, (verticalProj φ p.proj).codRestrict _ (verticalProj_mem p.proj) ∘L p.snd ∘L
            (suspensionVerticalSubspace φ p.proj).subtypeL⟩ :
          TotalSpace ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
            (fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q))) := by
  have hBι : ContMDiff ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E))))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun p : TotalSpace ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
          (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) ↦
        TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (ℝ × (ℝ × E)))
          (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            suspensionVerticalSubspace φ q →L[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
          p.proj (p.snd ∘L (suspensionVerticalSubspace φ p.proj).subtypeL)) :=
    contMDiff_id.clm_bundle_comp (V₁ := fun q ↦ suspensionVerticalSubspace φ q)
      (V₂ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
      (V₃ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
      (contMDiff_subtypeL_suspensionVerticalSubspace.comp (Bundle.contMDiff_proj _))
  exact ((contMDiff_verticalProj_codRestrict (φ := φ)).comp
    (Bundle.contMDiff_proj _)).clm_bundle_comp
    (V₁ := fun q ↦ suspensionVerticalSubspace φ q)
    (V₂ := fun q ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
    (V₃ := fun q ↦ suspensionVerticalSubspace φ q) hBι

variable (φ) in
/-- The vertical block `B ↦ π_V ∘ B ∘ ι_V` of `C^n` sections of the tangent endomorphism bundle,
a left inverse of `blockSection`. -/
private def verticalBlockSection
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯) :
    Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯ :=
  ContMDiffSection.map (fun q B ↦ (verticalProj φ q).codRestrict _ (verticalProj_mem q) ∘L B ∘L
      (suspensionVerticalSubspace φ q).subtypeL)
    (contMDiff_totalSpace_verticalBlock.of_le (WithTop.coe_le_coe.2 le_top)) B

/-- The vertical block of `B` at a vertical vector is the vertical projection of its image. -/
private theorem verticalBlockSection_apply_coe
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯)
    (q : UnitAddCircle × SmoothMappingTorus φ) (v : suspensionVerticalSubspace φ q) :
    (verticalBlockSection φ B q v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) =
      verticalProj φ q (B q v) := by
  simp only [verticalBlockSection, ContMDiffSection.map_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_codRestrict_apply, Submodule.subtypeL_apply]

/-- The vertical block of the block section of `S` is `S`. -/
private theorem verticalBlockSection_blockSection
    (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) :
    verticalBlockSection φ (blockSection φ S) = S :=
  ContMDiffSection.ext fun q ↦ ContinuousLinearMap.ext fun v ↦ Subtype.ext <| by
    rw [verticalBlockSection_apply_coe, blockSection_apply_of_mem S q v.property]
    exact verticalProj_of_mem (S q v).property

/-- **The block sections are the sections of block form.** A `C^n` section `B` of the tangent
endomorphism bundle of `X_φ` is the block section of a `C^n` section of the endomorphism bundle
of `V` exactly when it sends `∂_s` to the suspension vector field `T`, sends `T` to `-∂_s` and
preserves the vertical bundle. -/
theorem exists_eq_blockSection_iff
    (B : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q⟯) :
    (∃ S, B = blockSection φ S) ↔
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        B q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
          -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q),
        ξ ∈ suspensionVerticalSubspace φ q → B q ξ ∈ suspensionVerticalSubspace φ q := by
  refine ⟨?_, fun ⟨hs, hT, hV⟩ ↦ ⟨verticalBlockSection φ B, (eq_blockSection_iff _ B).2
    ⟨hs, hT, fun q ξ hξ ↦ ?_⟩⟩⟩
  · rintro ⟨S, rfl⟩
    obtain ⟨hs, hT, -⟩ := (eq_blockSection_iff S _).1 rfl
    exact ⟨hs, hT, fun q _ hξ ↦ blockSection_apply_mem S q hξ⟩
  · -- The vertical block of `B` at a vertical vector is the vertical projection of its image,
    -- which is that image since `B` preserves `V`.
    rw [verticalBlockSection_apply_coe]
    exact (verticalProj_of_mem (hV q ξ hξ)).symm

variable {ι κ : Type*}
  (e : ι → Trivialization ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (π ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU : ∀ i, (U i : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e i).baseSet)
  (e' : κ → Trivialization ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
    (π ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU' : ∀ j, (U' j : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e' j).baseSet)
  {Λ : Type*} [TopologicalSpace Λ]
  {J : Λ → Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}
  (hJ : ∀ p, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
      𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
    (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
      (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
      (J p q)))
  {S : Λ → Cₛ^∞⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
    (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
    fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}

/-- **Block sections depend continuously on `S` in every `C^n` topology.** For `n ≤ ∞`, a
covering frame system of the endomorphism bundle of the vertical bundle `V` of `X_φ` and any frame
system of the tangent endomorphism bundle, the map `S ↦ S_X` from `C^n` sections of `End(V)` to
`C^n` sections of `End(T X_φ)` is continuous for the compact derivative topologies: on compact
subsets of the frame domains `U' j`, the derivatives of order at most `n` of the frame
coefficients of `S_X` converge uniformly when those of `S` do on the domains `U i`. -/
theorem continuous_blockSection_frameTopology (hcover : ∀ q, ∃ i, q ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
    Continuous (blockSection φ (n := n)) :=
  -- At each point `A ↦ A_X` is a fixed fibre map, smooth on total spaces.
  ContMDiffSection.continuous_map_frameTopology _ _ e U hU e' U' hU' hcover

/-- **The block sections form a closed subspace, with the topology of their vertical parts.** For
`n ≤ ∞` and covering frame systems of the endomorphism bundles of `V` and of `T X_φ`, the map
`S ↦ S_X` is a closed embedding for the compact derivative topologies of `C^n` sections. So a
family of block sections converges exactly when its vertical parts do, and a limit of block
sections is a block section. -/
theorem isClosedEmbedding_blockSection_frameTopology (hcover : ∀ q, ∃ i, q ∈ U i)
    (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
    Topology.IsClosedEmbedding (blockSection φ (n := n)) := by
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
  have := ContMDiffSection.t2Space_frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n)
    e' U' hU' hcover'
  -- Taking vertical blocks is a fibre map smooth on total spaces, and it inverts `S ↦ S_X`.
  exact Function.LeftInverse.isClosedEmbedding verticalBlockSection_blockSection
    (ContMDiffSection.continuous_map_frameTopology _ _ e' U' hU' e U hU hcover')
    (continuous_blockSection_frameTopology e U hU e' U' hU' hcover)

/-- **Block `C^n` structures converge exactly when their vertical parts do.** For `n ≤ ∞`,
complex structures `J p` on the vertical bundle `V` of `X_φ` given by `C^n` sections `S p` of its
endomorphism bundle, and covering frame systems of the endomorphism bundles of `V` and of the
tangent bundle of `X_φ`, the block `C^n` almost complex structures of the `J p` depend continuously
on `p` for the `C^n` topology exactly when the sections `S p` do for the compact derivative
topology. -/
theorem continuous_blockContMDiffAlmostComplexStructure_frameTopology_iff
    (hcover : ∀ q, ∃ i, q ∈ U i) (hcover' : ∀ q, ∃ j, q ∈ U' j)
    {S : Λ → Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS : ∀ p q, S p q = J p q) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    (Continuous fun p ↦ blockContMDiffAlmostComplexStructure φ (J p) (S p) (hS p)) ↔
      Continuous S := by
  intro _ _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
  exact (ContMDiffAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').trans
    (isClosedEmbedding_blockSection_frameTopology e U hU e' U' hU' hcover
      hcover').isEmbedding.continuous_iff.symm

/-- **Block structures depend continuously on the vertical structure in the `C^∞` topology.**
Let `J p` be smooth complex structures on the vertical bundle `V` of `X_φ` depending on a
parameter `p` in a topological space, whose smooth sections `S p` of the endomorphism bundle of
`V` depend continuously on `p` for the compact derivative topology of a covering frame system.
Then their block structures `J_X p` depend continuously on `p` for the `C^∞` topology on smooth
almost complex structures on `X_φ`, in any frame system of the tangent endomorphism bundle: on
compact subsets of the frame domains `U' j`, all derivatives of the frame coefficients of `J_X p`
converge uniformly. -/
theorem continuous_blockAlmostComplexStructure_frameTopology
    (hcover : ∀ q, ∃ i, q ∈ U i) (hS : ∀ p q, S p q = J p q) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e U hU
    let _ := SmoothAlmostComplexStructure.frameTopology e' U' hU'
    Continuous S → Continuous fun p ↦ blockAlmostComplexStructure φ (J p) (hJ p) := by
  intro _ _ hSc
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e' U' hU'
  refine (SmoothAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').2 ?_
  rw [funext fun p ↦ blockAlmostComplexStructure_toEndomorphism (J p) (hJ p) (hS p)]
  exact (continuous_blockSection_frameTopology e U hU e' U' hU' hcover).comp hSc

/-- **The vertical structures converge exactly when their block structures do.** For complex
structures `J p` on the vertical bundle `V` of `X_φ` with smooth sections `S p` of its
endomorphism bundle, and covering frame systems of the endomorphism bundles of `V` and of the
tangent bundle of `X_φ`, the block structures `J_X p` depend continuously on `p` for the `C^∞`
topology exactly when the sections `S p` do for the compact derivative topology. -/
theorem continuous_blockAlmostComplexStructure_frameTopology_iff
    (hcover : ∀ q, ∃ i, q ∈ U i) (hcover' : ∀ q, ∃ j, q ∈ U' j) (hS : ∀ p q, S p q = J p q) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e U hU
    let _ := SmoothAlmostComplexStructure.frameTopology e' U' hU'
    (Continuous fun p ↦ blockAlmostComplexStructure φ (J p) (hJ p)) ↔ Continuous S := by
  intro _ _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e' U' hU'
  refine (SmoothAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').trans ?_
  rw [funext fun p ↦ blockAlmostComplexStructure_toEndomorphism (J p) (hJ p) (hS p)]
  exact (isClosedEmbedding_blockSection_frameTopology e U hU e' U' hU' hcover
    hcover').isEmbedding.continuous_iff.symm

section CayleyPath

open Bundle.ContinuousComplexStructure

variable {J₀ J₁ : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}
  {hσn : σ.IsNondegenerate}
  (h₀ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
      (J₀.almostComplexStructureAt q))
  (h₁ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Tames
      (J₁.almostComplexStructureAt q))

/-- **Block structures along a Cayley path form a continuous path in every `C^n` topology.** Let
`J₀` and `J₁` be complex structures on the vertical bundle `V` of `X_φ`, `J₀` compatible with and
`J₁` tamed by `ω_v` on every fibre, given by `C^n` sections `S₀` and `S₁` of the endomorphism bundle
of `V`, `n ≤ ∞`. Then the block `C^n` almost complex structures of the Cayley path `J_t` from `J₀`
to `J₁`, given by its `C^n` sections `S t`, depend continuously on the time `t` for the `C^n`
topology on `C^n` almost complex structures on `X_φ`, in any frame system of its tangent
endomorphism bundle. -/
theorem continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology
    {S₀ S₁ : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS₀ : ∀ q, S₀ q = J₀ q) (hS₁ : ∀ q, S₁ q = J₁ q)
    {S : ℝ → Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯}
    (hS : ∀ t q, S t q = cayleyPath h₀ h₁ t q) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    Continuous fun t ↦
      blockContMDiffAlmostComplexStructure φ (cayleyPath h₀ h₁ t) (S t) (hS t) := by
  intro _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
  refine (ContMDiffAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').2 ?_
  -- Give the `C^n` sections of `End(V)` the compact derivative topology of a covering frame
  -- system, such as the trivialization atlas.
  obtain ⟨e₀, _, U₀, hU₀, hcover⟩ := ContMDiffSection.exists_covering_frames
    ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e₀ U₀ hU₀
  exact (continuous_blockSection_frameTopology e₀ U₀ hU₀ e' U' hU' hcover).comp
    (continuous_cayleyPath_frameTopology h₀ h₁ e₀ U₀ hU₀ hcover hS₀ hS₁ hS)

/-- **Block structures along a Cayley path form a continuous path in the `C^∞` topology.** For
smooth complex structures `J₀`, compatible with `ω_v`, and `J₁`, tamed by `ω_v`, on the vertical
bundle of `X_φ`, the block structures of the Cayley path `J_t` from `J₀` to `J₁` depend
continuously on `t` for the `C^∞` topology on smooth almost complex structures on `X_φ`. -/
theorem continuous_blockAlmostComplexStructure_cayleyPath_frameTopology
    (hJ₀ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₀ q)))
    (hJ₁ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₁ q))) :
    let _ := SmoothAlmostComplexStructure.frameTopology e' U' hU'
    Continuous fun t ↦ blockAlmostComplexStructure φ (cayleyPath h₀ h₁ t)
      (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t) := by
  intro _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := ∞) e' U' hU'
  refine (SmoothAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').2 ?_
  rw [funext fun t ↦ blockAlmostComplexStructure_toEndomorphism _ _
      (S := ⟨fun q ↦ cayleyPath h₀ h₁ t q, contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t⟩)
      fun _ ↦ rfl]
  exact (ContMDiffAlmostComplexStructure.continuous_frameTopology_iff e' U' hU').1
    (continuous_blockContMDiffAlmostComplexStructure_cayleyPath_frameTopology e' U' hU'
      (hσn := hσn) h₀ h₁ (S₀ := ⟨fun q ↦ J₀ q, hJ₀⟩) (S₁ := ⟨fun q ↦ J₁ q, hJ₁⟩) (fun _ ↦ rfl)
      (fun _ ↦ rfl) fun _ _ ↦ rfl)

end CayleyPath

end Topology

/-! ### Cayley paths of compatible block structures -/

section CayleyPath

open Bundle.ContinuousComplexStructure

variable {J₀ J₁ : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q)}
  (hJ₀ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₀ q)))
  (hJ₁ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
        (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
        (J₁ q)))
  {hσn : σ.IsNondegenerate}
  (h₀ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
      (J₀.almostComplexStructureAt q))
  (h₁ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Tames
      (J₁.almostComplexStructureAt q))

/-- **Compatible block structures along a Cayley path.** Let `J₀` and `J₁` be smooth complex
structures on the vertical bundle of `X_φ`, both compatible with `ω_v` on every fibre. Every
complex structure `J_t` on the Cayley path from `J₀` to `J₁` is smooth and compatible with `ω_v`,
so its block structure is an almost complex structure on `X_φ` compatible with
`Ω = ds ∧ dt + σ_v`. -/
theorem compatible_suspensionForm_blockAlmostComplexStructure_cayleyPath
    (h₁ : ∀ q, (SmoothTwoForm.restrictSymplecticForm
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
      (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)).Compatible
        (J₁.almostComplexStructureAt q)) (t : ℝ) :
    (suspensionForm φ σ hσ).Compatible (blockAlmostComplexStructure φ
      (cayleyPath h₀ (fun q ↦ (h₁ q).tames) t)
      (contMDiff_cayleyPath_apply h₀ (fun q ↦ (h₁ q).tames) hJ₀ hJ₁ t)) :=
  (compatible_suspensionForm_blockAlmostComplexStructure_iff _ _ hσn).2
    (compatible_cayleyPath h₀ h₁ t)

/-- On the incoming collar `t ≤ 0`, the block structures along the Cayley path from `J₀` to a
tame `J₁` are the block structure of `J₀`. -/
theorem blockAlmostComplexStructure_cayleyPath_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    blockAlmostComplexStructure φ (cayleyPath h₀ h₁ t)
        (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t) =
      blockAlmostComplexStructure φ J₀ hJ₀ := by
  congr 1
  exact cayleyPath_of_nonpos h₀ _ ht

/-- On the outgoing collar `1 ≤ t`, the block structures along the Cayley path from `J₀` to a
tame `J₁` are the block structure of `J₁`. -/
theorem blockAlmostComplexStructure_cayleyPath_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    blockAlmostComplexStructure φ (cayleyPath h₀ h₁ t)
        (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ t) =
      blockAlmostComplexStructure φ J₁ hJ₁ := by
  congr 1
  exact cayleyPath_of_one_le h₀ _ ht

/-- **The block structures along a Cayley path are jointly smooth.** For smooth complex
structures `J₀` compatible with `ω_v` and `J₁` tamed by `ω_v` on the vertical bundle of `X_φ`, the
block structures of the Cayley path `J_t` from `J₀` to `J₁` form a smooth section
`(t, q) ↦ (J_X t)_q` of the tangent endomorphism bundle of `X_φ` along the projection
`ℝ × X_φ → X_φ`. With `blockAlmostComplexStructure_cayleyPath_of_nonpos` and
`blockAlmostComplexStructure_cayleyPath_of_one_le`, this is a smooth homotopy of almost complex
structures from the block structure of `J₀` to that of `J₁`, constant for `t ≤ 0` and for
`t ≥ 1`. -/
theorem contMDiff_blockAlmostComplexStructure_cayleyPath :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))) ∞
      (fun r : ℝ × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
          (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)
          r.2 ((blockAlmostComplexStructure φ (cayleyPath h₀ h₁ r.1)
            (contMDiff_cayleyPath_apply h₀ h₁ hJ₀ hJ₁ r.1)).toEndomorphism r.2)) :=
  contMDiff_blockAlmostComplexStructure_family (contMDiff_cayleyPath h₀ h₁ hJ₀ hJ₁)

end CayleyPath

/-- **Compatible block structures exist.** For a diffeomorphism `φ` of a σ-compact manifold
preserving a nondegenerate two-form `σ`, the space `X_φ = (ℝ / ℤ) × Y_φ` carries a smooth almost
complex structure compatible with `Ω = ds ∧ dt + σ_v` which sends `∂_s` to the suspension vector
field `T` and preserves the vertical bundle: the block structure of a compatible complex structure
on the vertical bundle. -/
theorem exists_compatible_suspensionForm [SigmaCompactSpace M] (hσn : σ.IsNondegenerate) :
    ∃ J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ),
      (suspensionForm φ σ hσ).Compatible J ∧
      (∀ q : UnitAddCircle × SmoothMappingTorus φ,
        J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) ∧
      ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q),
        ξ ∈ suspensionVerticalSubspace φ q → J q ξ ∈ suspensionVerticalSubspace φ q := by
  obtain ⟨J, hc, hJ⟩ :=
    exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff (φ := φ)
      (hσ := hσ) hσn
  exact ⟨blockAlmostComplexStructure φ J hJ,
    (compatible_suspensionForm_blockAlmostComplexStructure_iff J hJ hσn).2 hc,
    blockAlmostComplexStructure_apply_symm_one_zero J hJ,
    fun q _ hξ ↦ blockAlmostComplexStructure_apply_mem J hJ q hξ⟩

end TauCeti.SmoothMappingTorus
