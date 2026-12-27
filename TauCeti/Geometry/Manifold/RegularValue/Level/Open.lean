/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic

import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Regular levels on an open set

Let `f : M → F` be a map from a boundaryless manifold modelled on a finite-dimensional `𝕜`-space
`E` to a finite-dimensional normed `𝕜`-space `F`, let `U` be an open subset of `M` and let `p` be a
predicate cutting out the points `x ∈ U` with `f x = c`. If `f` is `C¹` and has a regular point at
every point satisfying `p`, then `c` is a regular value of the restriction of `f` to the open
submanifold `U`, and the actual subtype `{x : M // p x}` carries the regular-level atlas
`TauCeti.regularLevelChartedSpace` of that restriction, transported along the identity of points.
Regularity is only needed on `U`: outside `U` the level `f⁻¹(c)` may be singular. The predicate
`p` lets users keep their own description of the set, such as a cross-section
`{x ∈ U | μ(x) ∈ S°}` of a moment map read in coordinates.

* `TauCeti.regularLevelOnChartedSpace`: the atlas, modelled on `Fin n → 𝕜` for
  `n = dim E - dim F`.
* `TauCeti.regularLevelOnChartedSpace_chartAt` and `TauCeti.regularLevelOnChartedSpace_atlas`: its
  charts are the preferred charts `TauCeti.regularLevelChartAt` of the restriction of `f` to `U`,
  read through the identification `TauCeti.regularLevelOnHomeomorph` of the two levels.
* `TauCeti.isManifold_regularLevelOn`: when `f` is `C^m` at the points of the level, `m ≥ 1`, the
  level is a `C^m` manifold.
* `TauCeti.isSmoothEmbedding_coe_regularLevelOn`: its inclusion into `M` is a `C^m` smooth
  embedding.
* `TauCeti.range_mfderiv_coe_regularLevelOn`: its tangent space at `z` is the kernel of the
  differential of `f` at `z`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Corollary 5.14 (regular level sets) and Proposition 5.38 (their tangent
  spaces).
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 E H M F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {c : F} {U : TopologicalSpace.Opens M}
  {p : M → Prop} {n : ℕ}

/-- A set cut out by `f x = c` among the points satisfying `q` is the level of the restriction of
`f` to the subtype of `q`, with the same points. For instance, `q` may be membership in an open
submanifold `U` or in the interior of `M`. -/
def regularLevelOnHomeomorph {q : M → Prop} (hp : ∀ x, p x ↔ q x ∧ f x = c) :
    {x : M // p x} ≃ₜ {x : Subtype q // f x = c} where
  toFun x := ⟨⟨x.val, ((hp x).1 x.property).1⟩, ((hp x).1 x.property).2⟩
  invFun y := ⟨y.val.val, (hp y.val).2 ⟨y.val.property, y.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [NormedAddCommGroup F] in
/-- The identification of the two levels does not move points. -/
@[simp]
theorem coe_coe_regularLevelOnHomeomorph_apply {q : M → Prop}
    (hp : ∀ x, p x ↔ q x ∧ f x = c) (x : {x : M // p x}) :
    ((regularLevelOnHomeomorph hp x : Subtype q) : M) = x :=
  (rfl)

omit [NormedAddCommGroup F] in
/-- The inverse identification of the two levels does not move points. -/
@[simp]
theorem coe_regularLevelOnHomeomorph_symm_apply {q : M → Prop}
    (hp : ∀ x, p x ↔ q x ∧ f x = c) (y : {x : Subtype q // f x = c}) :
    ((regularLevelOnHomeomorph hp).symm y : M) = y :=
  (rfl)

/-- If `f` is `C^m` at the points of `{x : M // p x}`, its restriction to `U` is `C^m` at the
points of its level. -/
theorem contMDiffAt_restrict_regularLevelOn {m : ℕ∞ω} (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c)
    (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) m f x) (x : U) (hx : f x = c) :
    ContMDiffAt I 𝓘(𝕜, F) m (fun x : U ↦ f x) x :=
  contMDiffAt_subtype_iff.2 (hf x ((hp x).2 ⟨x.property, hx⟩))

/-- If `f` has a regular point at each point of `{x : M // p x}`, then `c` is a regular value of
the restriction of `f` to `U`. -/
theorem isRegularValue_restrict_regularLevelOn (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) :
    IsRegularValue I 𝓘(𝕜, F) (fun x : U ↦ f x) c :=
  isRegularValue_iff.2 fun x hx ↦
    (hreg x ((hp x).2 ⟨x.property, hx⟩)).comp (isRegularPoint_subtype_val x)

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [I.Boundaryless]

/-- The regular-level atlas of the level of the restriction of `f` to `U`. -/
@[instance_reducible]
private def regularLevelOnOpensChartedSpace (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x)
    (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c) (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x)
    (hn : finrank 𝕜 E - finrank 𝕜 F = n) :
    ChartedSpace (Fin n → 𝕜) {x : U // f x = c} :=
  regularLevelChartedSpace (contMDiffAt_restrict_regularLevelOn hp hf)
    (isRegularValue_restrict_regularLevelOn hp hreg) hn

/-- The **atlas of a regular level on an open set**. Let `U` be an open subset of `M` and `p` a
predicate cutting out the points `x ∈ U` with `f x = c`, at each of which `f` is `C¹` and has a
regular point. This is the regular-level atlas `TauCeti.regularLevelChartedSpace` of the
restriction of `f` to the open submanifold `U`, carried to `{x : M // p x}` along the identity of
points, and modelled on `Fin n → 𝕜` for `n = dim E - dim F`. -/
@[instance_reducible]
def regularLevelOnChartedSpace (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x)
    (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c) (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x)
    (hn : finrank 𝕜 E - finrank 𝕜 F = n) :
    ChartedSpace (Fin n → 𝕜) {x : M // p x} :=
  letI := regularLevelOnOpensChartedSpace hf hp hreg hn
  (regularLevelOnHomeomorph hp).pullbackChartedSpace

/-- The chart at `x` of the atlas `TauCeti.regularLevelOnChartedSpace` is the preferred chart
`TauCeti.regularLevelChartAt` of the level of the restriction of `f` to `U` at the same point, read
through the identification `TauCeti.regularLevelOnHomeomorph` of the two levels. -/
theorem regularLevelOnChartedSpace_chartAt (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x)
    (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c) (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x)
    (hn : finrank 𝕜 E - finrank 𝕜 F = n) (x : {x : M // p x}) :
    @chartAt (Fin n → 𝕜) _ {x : M // p x} _ (regularLevelOnChartedSpace hf hp hreg hn) x =
      (regularLevelOnHomeomorph hp).transOpenPartialHomeomorph
        (regularLevelChartAt (contMDiffAt_restrict_regularLevelOn hp hf)
          (isRegularValue_restrict_regularLevelOn hp hreg) hn
          (regularLevelOnHomeomorph hp x)) :=
  letI := regularLevelOnOpensChartedSpace hf hp hreg hn
  ((regularLevelOnHomeomorph hp).pullbackChartedSpace_chartAt x).trans
    (congrArg _ (regularLevelChartedSpace_chartAt _ _ _ _))

/-- The atlas `TauCeti.regularLevelOnChartedSpace` consists of the preferred charts
`TauCeti.regularLevelChartAt` of the level of the restriction of `f` to `U`, read through the
identification `TauCeti.regularLevelOnHomeomorph` of the two levels. -/
theorem regularLevelOnChartedSpace_atlas (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x)
    (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c) (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x)
    (hn : finrank 𝕜 E - finrank 𝕜 F = n) :
    @atlas (Fin n → 𝕜) _ {x : M // p x} _ (regularLevelOnChartedSpace hf hp hreg hn) =
      ((regularLevelOnHomeomorph hp).transOpenPartialHomeomorph ·) ''
        Set.range (regularLevelChartAt (contMDiffAt_restrict_regularLevelOn hp hf)
          (isRegularValue_restrict_regularLevelOn hp hreg) hn) :=
  letI := regularLevelOnOpensChartedSpace hf hp hreg hn
  (regularLevelOnHomeomorph hp).pullbackChartedSpace_atlas.trans
    (congrArg _ (regularLevelChartedSpace_atlas _ _ _))

section Smooth

variable {m : ℕ∞ω} [IsManifold I m M] (hm : 1 ≤ m) (hfm : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) m f x)
  (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c) (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x)
  (hn : finrank 𝕜 E - finrank 𝕜 F = n)

private theorem isManifold_regularLevelOnOpens :
    letI := regularLevelOnOpensChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    IsManifold 𝓘(𝕜, Fin n → 𝕜) m {x : U // f x = c} :=
  isManifold_regularLevel hm (contMDiffAt_restrict_regularLevelOn hp hfm)
    (isRegularValue_restrict_regularLevelOn hp hreg) hn

/-- The level of the restriction of `f` to `U` is diffeomorphic to `{x : M // p x}` by the identity
of points. -/
private def regularLevelOnDiffeomorph :
    letI := regularLevelOnChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    letI := regularLevelOnOpensChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    {x : M // p x} ≃ₘ^m⟮𝓘(𝕜, Fin n → 𝕜), 𝓘(𝕜, Fin n → 𝕜)⟯ {x : U // f x = c} :=
  letI := regularLevelOnOpensChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  (regularLevelOnHomeomorph hp).pullbackDiffeomorph _ _

omit [IsManifold I m M] in
/-- The inclusion of `{x : M // p x}` is the inclusion of the level of the restriction of `f` in
`U`, followed by the inclusion of `U`, after the identification of the two levels. -/
private theorem coe_comp_regularLevelOnDiffeomorph :
    letI := regularLevelOnChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    letI := regularLevelOnOpensChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    (Subtype.val ∘ Subtype.val) ∘ regularLevelOnDiffeomorph hm hfm hp hreg hn =
      (Subtype.val : {x : M // p x} → M) := by
  let := regularLevelOnChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  let := regularLevelOnOpensChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  funext x
  rw [Function.comp_apply, regularLevelOnDiffeomorph, Homeomorph.coe_pullbackDiffeomorph,
    Function.comp_apply, coe_coe_regularLevelOnHomeomorph_apply]

/-- **A regular level on an open set is a manifold.** If `f` is `C^m` at the points of
`{x : M // p x}`, `m ≥ 1`, this is a `C^m` manifold of dimension `dim E - dim F` for the atlas
`TauCeti.regularLevelOnChartedSpace`. -/
theorem isManifold_regularLevelOn :
    letI := regularLevelOnChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    IsManifold 𝓘(𝕜, Fin n → 𝕜) m {x : M // p x} :=
  letI := regularLevelOnOpensChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  letI := isManifold_regularLevelOnOpens hm hfm hp hreg hn
  (regularLevelOnHomeomorph hp).pullback_isManifold _ _

/-- **A regular level on an open set is an embedded submanifold.** If `f` is `C^m` at the points of
`{x : M // p x}`, `m ≥ 1`, then for the atlas `TauCeti.regularLevelOnChartedSpace` the inclusion of
`{x : M // p x}` into `M` is a `C^m` smooth embedding. -/
theorem isSmoothEmbedding_coe_regularLevelOn :
    letI := regularLevelOnChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
    Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin n → 𝕜) I m (Subtype.val : {x : M // p x} → M) := by
  let := regularLevelOnChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  let := regularLevelOnOpensChartedSpace (fun x hx ↦ (hfm x hx).of_le hm) hp hreg hn
  have := isManifold_regularLevelOn hm hfm hp hreg hn
  have := isManifold_regularLevelOnOpens hm hfm hp hreg hn
  rw [← coe_comp_regularLevelOnDiffeomorph hm hfm hp hreg hn]
  exact isSmoothEmbedding_comp_diffeomorph _ <| isSmoothEmbedding_subtypeVal_comp_iff.2 <|
    isSmoothEmbedding_coe_regularLevel hm (contMDiffAt_restrict_regularLevelOn hp hfm)
      (isRegularValue_restrict_regularLevelOn hp hreg) hn

end Smooth

/-- **The tangent space of a regular level on an open set is the kernel of `df`.** At a point `z`
of `{x : M // p x}`, the differential of the inclusion, for the atlas
`TauCeti.regularLevelOnChartedSpace`, has range the kernel of the differential of `f` at `z`. -/
theorem range_mfderiv_coe_regularLevelOn [IsManifold I 1 M]
    (hf : ∀ x, p x → ContMDiffAt I 𝓘(𝕜, F) 1 f x) (hp : ∀ x, p x ↔ x ∈ U ∧ f x = c)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(𝕜, F) f x) (hn : finrank 𝕜 E - finrank 𝕜 F = n)
    (z : {x : M // p x}) :
    letI := regularLevelOnChartedSpace hf hp hreg hn
    (mfderiv 𝓘(𝕜, Fin n → 𝕜) I (Subtype.val : {x : M // p x} → M) z).range =
      (mfderiv I 𝓘(𝕜, F) f z).ker := by
  let := regularLevelOnChartedSpace hf hp hreg hn
  have := isManifold_regularLevelOn le_rfl hf hp hreg hn
  have hz := hreg z z.property
  -- `{x : M // p x}` lies in the level of `f`, has injective differential and has the dimension
  -- of that level, so its tangent space is the kernel of `df`.
  have hdim := hz.finrank_ker_mfderiv_add_finrank
  refine hz.range_mfderiv_eq_ker_mfderiv (.of_forall fun q ↦ ((hp q).1 q.property).2)
    ((isSmoothEmbedding_coe_regularLevelOn le_rfl hf hp hreg hn).isImmersion.mfderiv_injective
      one_ne_zero z) ?_
  rw [finrank_fin_fun]
  omega

end TauCeti
