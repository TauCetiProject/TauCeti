/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Regular levels in the interior of a manifold with corners

Let `M` be a manifold modelled with corners on a finite-dimensional `𝕜`-space `E`, possibly with
boundary, and let `f : M → F` be a map to a finite-dimensional `𝕜`-space. Let `p` be a predicate
cutting out the interior points `x` of `M` with `f x = c`, at each of which `f` is `C¹` and has a
regular point. Then the actual subtype `{x : M // p x}` carries the regular-level atlas
`TauCeti.regularLevelChartedSpace` of the restriction of `f` to the interior `I.interior M`, a
boundaryless manifold modelled on `E` (`ModelWithCorners.instChartedSpaceInterior`), transported
along the identity of points.

This is how a level lying in the interior of a manifold with boundary is an embedded submanifold,
for instance a positive time slice of a spacetime whose time function vanishes exactly on the
boundary.

* `TauCeti.regularLevelInteriorChartedSpace`: the atlas, modelled on `Fin n → 𝕜` for
  `n = dim E - dim F`.
* `TauCeti.regularLevelInteriorChartedSpace_chartAt` and
  `TauCeti.regularLevelInteriorChartedSpace_atlas`: its charts are the preferred charts
  `TauCeti.regularLevelChartAt` of the restriction of `f` to the interior of `M`, read through the
  identification `TauCeti.regularLevelOnHomeomorph` of the two levels.
* `TauCeti.isManifold_regularLevelInterior`: when `f` is `C^m` at the points of the level,
  `m ≥ 1`, the level is a `C^m` manifold.
* `TauCeti.contMDiff_coe_regularLevelInterior`: its inclusion into `M` is `C^m`.
* `TauCeti.range_mfderiv_coe_regularLevelInterior`: its tangent space at `z` is the kernel of the
  differential of `f` at `z`.
* `TauCeti.isSmoothEmbedding_coe_regularLevelInterior`: when the level has positive dimension,
  its inclusion into `M` is a `C^m` smooth embedding. In dimension zero the conclusion fails for a
  half-space model, whose immersion normal form at a point would send the point to the boundary
  (see `ContMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv_of_isInteriorPoint`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Corollary 5.14 (regular level sets) and Proposition 5.38 (their tangent
  spaces); Chapter 1 for the interior of a manifold with boundary.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 E H M F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : M → F} {c : F} {p : M → Prop} {n : ℕ}

/-- If `f` is `C^m` at the points of `{x : M // p x}`, its restriction to the interior of `M` is
`C^m` at the points of its level. -/
theorem contMDiffAt_restrict_regularLevelInterior {m : ℕ∞ω}
    (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c) (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) m f x)
    (y : I.interior M) (hy : f y = c) :
    ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) m (fun y : I.interior M ↦ f y) y :=
  (hf y ((hp y).2 ⟨y.property, hy⟩)).comp y (I.contMDiff_subtypeVal_interior y)

/-- If `f` has a regular point at each point of `{x : M // p x}`, then `c` is a regular value of
the restriction of `f` to the interior of `M`. -/
theorem isRegularValue_restrict_regularLevelInterior
    (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) :
    IsRegularValue 𝓘(𝕜, E) 𝓘(𝕜, F) (fun y : I.interior M ↦ f y) c := by
  refine isRegularValue_iff.2 fun y hy ↦ (hreg y ((hp y).2 ⟨y.property, hy⟩)).comp ?_
  rw [isRegularPoint_iff, I.mfderiv_subtypeVal_interior]
  exact fun v ↦ ⟨v, rfl⟩

variable [FiniteDimensional 𝕜 F]

/-- The regular-level atlas of the level of the restriction of `f` to the interior of `M`. -/
@[instance_reducible]
private def regularLevelInteriorLevelChartedSpace
    (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x) (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n) :
    ChartedSpace (Fin n → 𝕜) {y : I.interior M // f y = c} :=
  regularLevelChartedSpace (contMDiffAt_restrict_regularLevelInterior hp hf)
    (isRegularValue_restrict_regularLevelInterior hp hreg) hn

/-- The **atlas of a regular level in the interior** of a manifold with corners. Let `p` be a
predicate cutting out the interior points `x` of `M` with `f x = c`, at each of which `f` is `C¹`
and has a regular point. This is the regular-level atlas `TauCeti.regularLevelChartedSpace` of the
restriction of `f` to the interior of `M`, carried to `{x : M // p x}` along the identity of
points, and modelled on `Fin n → 𝕜` for `n = dim E - dim F`. -/
@[instance_reducible]
def regularLevelInteriorChartedSpace (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x)
    (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n) :
    ChartedSpace (Fin n → 𝕜) {x : M // p x} :=
  letI := regularLevelInteriorLevelChartedSpace hf hp hreg hn
  (regularLevelOnHomeomorph hp).pullbackChartedSpace

/-- The chart at `x` of the atlas `TauCeti.regularLevelInteriorChartedSpace` is the preferred
chart `TauCeti.regularLevelChartAt` of the level of the restriction of `f` to the interior of `M`
at the same point, read through the identification `TauCeti.regularLevelOnHomeomorph`. -/
theorem regularLevelInteriorChartedSpace_chartAt
    (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x) (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n)
    (x : {x : M // p x}) :
    @chartAt (Fin n → 𝕜) _ {x : M // p x} _ (regularLevelInteriorChartedSpace hf hp hreg hn) x =
      (regularLevelOnHomeomorph hp).transOpenPartialHomeomorph
        (regularLevelChartAt (contMDiffAt_restrict_regularLevelInterior hp hf)
          (isRegularValue_restrict_regularLevelInterior hp hreg) hn
          (regularLevelOnHomeomorph hp x)) :=
  letI := regularLevelInteriorLevelChartedSpace hf hp hreg hn
  ((regularLevelOnHomeomorph hp).pullbackChartedSpace_chartAt x).trans
    (congrArg _ (regularLevelChartedSpace_chartAt _ _ _ _))

/-- The atlas `TauCeti.regularLevelInteriorChartedSpace` consists of the preferred charts
`TauCeti.regularLevelChartAt` of the level of the restriction of `f` to the interior of `M`, read
through the identification `TauCeti.regularLevelOnHomeomorph` of the two levels. -/
theorem regularLevelInteriorChartedSpace_atlas
    (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x) (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n) :
    @atlas (Fin n → 𝕜) _ {x : M // p x} _ (regularLevelInteriorChartedSpace hf hp hreg hn) =
      ((regularLevelOnHomeomorph hp).transOpenPartialHomeomorph ·) ''
        Set.range (regularLevelChartAt (contMDiffAt_restrict_regularLevelInterior hp hf)
          (isRegularValue_restrict_regularLevelInterior hp hreg) hn) :=
  letI := regularLevelInteriorLevelChartedSpace hf hp hreg hn
  (regularLevelOnHomeomorph hp).pullbackChartedSpace_atlas.trans
    (congrArg _ (regularLevelChartedSpace_atlas _ _ _))

section Smooth

variable {m : ℕ∞ω} [IsManifold I m M] (hm : 1 ≤ m)
  (hfm : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) m f x) (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
  (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n)

private theorem isManifold_regularLevelInteriorLevel :
    letI := regularLevelInteriorLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    IsManifold 𝓘(𝕜, Fin n → 𝕜) m {y : I.interior M // f y = c} :=
  isManifold_regularLevel hm (contMDiffAt_restrict_regularLevelInterior hp hfm)
    (isRegularValue_restrict_regularLevelInterior hp hreg) hn

/-- **A regular level in the interior is a manifold.** If `f` is `C^m` at the points of
`{x : M // p x}`, `m ≥ 1`, this is a `C^m` manifold of dimension `dim E - dim F` for the atlas
`TauCeti.regularLevelInteriorChartedSpace`. -/
theorem isManifold_regularLevelInterior :
    letI := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    IsManifold 𝓘(𝕜, Fin n → 𝕜) m {x : M // p x} :=
  letI := regularLevelInteriorLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  letI := isManifold_regularLevelInteriorLevel hm hfm hp hreg hn
  (regularLevelOnHomeomorph hp).pullback_isManifold _ _

/-- The inclusion of `{x : M // p x}` into the interior of `M`, through the level of the
restriction of `f`, is a `C^m` smooth embedding. -/
private theorem isSmoothEmbedding_coe_regularLevelInterior_interior :
    letI := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, E) m
      (fun x : {x : M // p x} ↦ (regularLevelOnHomeomorph hp x : I.interior M)) := by
  let := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  let := regularLevelInteriorLevelChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  have := isManifold_regularLevelInterior hm hfm hp hreg hn
  have := isManifold_regularLevelInteriorLevel hm hfm hp hreg hn
  have h := isSmoothEmbedding_comp_diffeomorph
    ((regularLevelOnHomeomorph hp).pullbackDiffeomorph 𝓘(𝕜, Fin n → 𝕜) m)
    (isSmoothEmbedding_coe_regularLevel hm (contMDiffAt_restrict_regularLevelInterior hp hfm)
      (isRegularValue_restrict_regularLevelInterior hp hreg) hn)
  rwa [Homeomorph.coe_pullbackDiffeomorph] at h

omit [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] in
/-- The inclusion of `{x : M // p x}` into `M` is the inclusion of the interior of `M` after the
inclusion into the interior. -/
private theorem coe_eq_coe_comp_regularLevelOnHomeomorph_interior :
    (Subtype.val : {x : M // p x} → M) =
      Subtype.val ∘ fun x : {x : M // p x} ↦ (regularLevelOnHomeomorph hp x : I.interior M) :=
  funext fun x ↦ (coe_coe_regularLevelOnHomeomorph_apply hp x).symm

/-- **The inclusion of a regular level in the interior is smooth.** If `f` is `C^m` at the points
of `{x : M // p x}`, `m ≥ 1`, its inclusion into `M` is `C^m` for the atlas
`TauCeti.regularLevelInteriorChartedSpace`. -/
theorem contMDiff_coe_regularLevelInterior :
    letI := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) I m (Subtype.val : {x : M // p x} → M) := by
  let := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  rw [coe_eq_coe_comp_regularLevelOnHomeomorph_interior hp]
  exact I.contMDiff_subtypeVal_interior.comp
    (isSmoothEmbedding_coe_regularLevelInterior_interior hm hfm hp hreg hn).contMDiff

/-- The differential of the inclusion of a regular level in the interior is injective. -/
theorem injective_mfderiv_coe_regularLevelInterior (z : {x : M // p x}) :
    letI := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    Function.Injective (mfderiv 𝓘(𝕜, Fin n → 𝕜) I (Subtype.val : {x : M // p x} → M) z) := by
  let := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  have := isManifold_regularLevelInterior hm hfm hp hreg hn
  have hg := isSmoothEmbedding_coe_regularLevelInterior_interior hm hfm hp hreg hn
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  -- The inclusion into `M` has the derivative of the inclusion into the interior.
  have hd := (I.hasMFDerivAt_subtypeVal_comp_iff).2
    ((hg.contMDiff z).mdifferentiableAt hm0).hasMFDerivAt
  rw [← coe_eq_coe_comp_regularLevelOnHomeomorph_interior hp] at hd
  rw [hd.mfderiv]
  exact hg.isImmersion.mfderiv_injective hm0 z

end Smooth

/-- **The tangent space of a regular level in the interior is the kernel of `df`.** At a point `z`
of `{x : M // p x}`, the differential of the inclusion, for the atlas
`TauCeti.regularLevelInteriorChartedSpace`, has range the kernel of the differential of `f` at
`z`. -/
theorem range_mfderiv_coe_regularLevelInterior [IsManifold I 1 M]
    (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x) (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n)
    (z : {x : M // p x}) :
    letI := regularLevelInteriorChartedSpace hf hp hreg hn
    (mfderiv 𝓘(𝕜, Fin n → 𝕜) I (Subtype.val : {x : M // p x} → M) z).range =
      (mfderiv I 𝓘(𝕜, F) f z).ker := by
  let := regularLevelInteriorChartedSpace hf hp hreg hn
  have hz := hreg z z.property
  -- `{x : M // p x}` lies in the level of `f`, has injective differential and has the dimension
  -- of that level, so its tangent space is the kernel of `df`.
  have hdim := hz.finrank_ker_mfderiv_add_finrank
  refine hz.range_mfderiv_eq_ker_mfderiv (.of_forall fun q ↦ ((hp q).1 q.property).2)
    (injective_mfderiv_coe_regularLevelInterior le_rfl hf hp hreg hn z) ?_
  rw [finrank_fin_fun]
  omega

/-- **A regular level in the interior is an embedded submanifold.** If `f` is `C^m` at the points
of `{x : M // p x}`, `m ≥ 1`, and the level has positive dimension `n`, then for the atlas
`TauCeti.regularLevelInteriorChartedSpace` the inclusion of `{x : M // p x}` into `M` is a `C^m`
smooth embedding. -/
theorem isSmoothEmbedding_coe_regularLevelInterior [NeZero n] {m : ℕ∞ω} [IsManifold I m M]
    (hm : 1 ≤ m) (hfm : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) m f x)
    (hp : ∀ x, p x ↔ x ∈ I.interior M ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n) :
    letI := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin n → 𝕜) I m (Subtype.val : {x : M // p x} → M) := by
  let := regularLevelInteriorChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  have := isManifold_regularLevelInterior hm hfm hp hreg hn
  refine ⟨isImmersion_iff_forall_isImmersionAt.2 fun z ↦ ?_, Topology.IsEmbedding.subtypeVal⟩
  exact (contMDiff_coe_regularLevelInterior hm hfm hp hreg hn).contMDiffOn
    |>.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint isOpen_univ (mem_univ z) hm
      (BoundarylessManifold.isInteriorPoint) ((hp z).1 z.property).1
      (injective_mfderiv_coe_regularLevelInterior hm hfm hp hreg hn z)

end TauCeti
