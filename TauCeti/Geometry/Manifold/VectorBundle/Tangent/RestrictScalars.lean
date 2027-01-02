/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Restriction of scalars of tangent bundles

The tangent bundle of a complex manifold and that of its underlying real manifold have
canonically diffeomorphic total spaces over the real field. The identification fixes the base
and reads a tangent vector in the same preferred chart coordinates on both sides. It commutes
with tangent maps of differentiable maps. In particular, realification preserves not just
pointwise derivatives but the smooth structure of the whole tangent bundle.

`restrictScalarsDiffeomorph` upgrades `restrictScalarsHomeomorph` to any regularity `n` for the
smaller-field product model. Only `C¹` base structures are needed to form the topological tangent
bundles: the comparison is the identity in their bundle coordinates even when the total spaces
are not themselves `C^n` manifolds. For a smooth complex manifold, it identifies its realified
complex tangent bundle with the tangent bundle of the underlying real manifold.

We work with arbitrary compatible normed field extensions and self-modelled manifolds.
The fibrewise linear comparison uses the native self-model over the smaller field.
The comparison uses `ModelWithCorners.tangentCoordChange_restrictScalars` on chart overlaps;
no equality of the two tangent-bundle topologies is assumed. Both manifold instances are
explicit so that both tangent-bundle topologies can be named. The smaller-field instance can
always be installed locally using `IsManifold.restrictScalars`.

## Main results

* `TangentSpace.complexToRealEquiv`: the fibrewise real-linear comparison for `ℝ ⊆ ℂ`. It is smooth
  as a section of the bundle of homomorphisms, together with its inverse
  (`TangentSpace.contMDiff_complexToRealEquiv`, `TangentSpace.contMDiff_complexToRealEquiv_symm`),
  and it takes the vector field extending a tangent vector with constant coordinates to the vector
  field extending the same vector on the real tangent bundle
  (`TangentSpace.complexToRealEquiv_extend`).
* `TangentBundle.restrictScalarsHomeomorph` and `TangentBundle.restrictScalarsDiffeomorph`:
  the topological and smooth total-space comparisons.
* `TangentBundle.restrictScalarsHomeomorph_tangentMap`: compatibility with tangent maps.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Chapter 1.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The tangent space at `x` of a complex manifold is, over `ℝ`, the tangent space at `x` of the
underlying real manifold: a tangent vector is read in the same model coordinates on both sides.
This is the fibre of `TangentBundle.restrictScalarsHomeomorph` for `ℝ ⊆ ℂ`. It is stated only
for this pair of fields because Mathlib gives tangent spaces over `ℂ` their real structure through
`Module.complexToReal`; for a general field extension there is no `𝕜`-module structure on tangent
spaces over `𝕜'`. -/
def complexToRealEquiv (x : M) : TangentSpace 𝓘(ℂ, E) x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  ((tangentSpaceCastModel 𝓘(ℂ, E) x).restrictScalars ℝ).trans
    (tangentSpaceCastModel 𝓘(ℝ, E) x).symm

@[simp]
theorem complexToRealEquiv_apply (x : M) (v : TangentSpace 𝓘(ℂ, E) x) :
    complexToRealEquiv x v =
      (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x v) :=
  (rfl)

@[simp]
theorem complexToRealEquiv_symm_apply (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (complexToRealEquiv x).symm v =
      (tangentSpaceCastModel 𝓘(ℂ, E) x).symm (tangentSpaceCastModel 𝓘(ℝ, E) x v) :=
  (rfl)

end TangentSpace

namespace TangentBundle

variable (𝕜 : Type*) {𝕜' : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- The identification of tangent-bundle carriers reads both tangent vectors in the same
preferred model coordinates. Continuity is established separately using bundle charts. -/
private def restrictScalarsEquiv : TangentBundle 𝓘(𝕜', E) M ≃ TangentBundle 𝓘(𝕜, E) M where
  toFun p := ⟨p.proj, (tangentSpaceCastModel 𝓘(𝕜, E) p.proj).symm
    (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd)⟩
  invFun p := ⟨p.proj, (tangentSpaceCastModel 𝓘(𝕜', E) p.proj).symm
    (tangentSpaceCastModel 𝓘(𝕜, E) p.proj p.snd)⟩
  left_inv p := by simp
  right_inv p := by simp

variable [IsManifold 𝓘(𝕜', E) 1 M] [IsManifold 𝓘(𝕜, E) 1 M]

private theorem trivializationAt_restrictScalarsEquiv (x : M)
    (p : TangentBundle 𝓘(𝕜', E) M) (hp : p.proj ∈ (chartAt E x).source) :
    trivializationAt E (TangentSpace 𝓘(𝕜, E)) x (restrictScalarsEquiv 𝕜 M p) =
      trivializationAt E (TangentSpace 𝓘(𝕜', E)) x p := by
  have h := TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply 𝕜 (𝕜' := 𝕜')
    ⟨mem_chart_source E p.proj, hp⟩ (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd)
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  -- The carrier equivalence is defined through the model casts; the coordinate changes
  -- below act on the resulting vectors in E.
  change (p.proj, tangentCoordChange 𝓘(𝕜, E) p.proj x p.proj
    (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd)) =
    (p.proj, tangentCoordChange 𝓘(𝕜', E) p.proj x p.proj
      (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd))
  rw [h]

private theorem continuous_restrictScalarsEquiv :
    Continuous (restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') (E := E) M) := by
  apply continuous_iff_continuousAt.2
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜', E))).continuousAt, ?_⟩
  have hchart := ((FiberBundle.continuousAt_totalSpace E
    (id : TangentBundle 𝓘(𝕜', E) M → _) (x₀ := p)).1 continuousAt_id).2
  apply hchart.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜', E))).continuousAt
    ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))] with q hq
  exact congrArg Prod.snd (trivializationAt_restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') M p.proj q hq)

private theorem continuous_restrictScalarsEquiv_symm :
    Continuous (restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') (E := E) M).symm := by
  apply continuous_iff_continuousAt.2
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜, E))).continuousAt, ?_⟩
  have hchart := ((FiberBundle.continuousAt_totalSpace E
    (id : TangentBundle 𝓘(𝕜, E) M → _) (x₀ := p)).1 continuousAt_id).2
  apply hchart.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜, E))).continuousAt
    ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))] with q hq
  have h := congrArg Prod.snd
    (trivializationAt_restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') M p.proj
      ((restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') M).symm q) hq).symm
  rw [Equiv.apply_symm_apply] at h
  -- The inverse carrier equivalence fixes the base by its definition.
  convert h using 1 <;> rfl

/-- The tangent bundle over a normed field extension is canonically homeomorphic to the
tangent bundle of the manifold with scalars restricted. The base point and preferred tangent
coordinates are unchanged. For `ℝ ⊆ ℂ`, this identifies the complex tangent bundle with the
real tangent bundle as topological bundles. -/
def restrictScalarsHomeomorph : TangentBundle 𝓘(𝕜', E) M ≃ₜ TangentBundle 𝓘(𝕜, E) M where
  toEquiv := restrictScalarsEquiv 𝕜 M
  continuous_toFun := continuous_restrictScalarsEquiv 𝕜 M
  continuous_invFun := continuous_restrictScalarsEquiv_symm 𝕜 M

/-- Scalar restriction fixes the base point of a tangent vector. -/
@[simp]
theorem restrictScalarsHomeomorph_proj (p : TangentBundle 𝓘(𝕜', E) M) :
    (restrictScalarsHomeomorph 𝕜 M p).proj = p.proj := (rfl)

/-- The inverse scalar comparison also fixes the base point. -/
@[simp]
theorem restrictScalarsHomeomorph_symm_proj (p : TangentBundle 𝓘(𝕜, E) M) :
    ((restrictScalarsHomeomorph 𝕜 (𝕜' := 𝕜') M).symm p).proj = p.proj := (rfl)

/-- Scalar restriction reads the tangent vector in the same model coordinates. -/
@[simp]
theorem restrictScalarsHomeomorph_apply (x : M) (v : TangentSpace 𝓘(𝕜', E) x) :
    restrictScalarsHomeomorph 𝕜 M ⟨x, v⟩ =
      ⟨x, (tangentSpaceCastModel 𝓘(𝕜, E) x).symm
        (tangentSpaceCastModel 𝓘(𝕜', E) x v)⟩ := (rfl)

/-- The inverse scalar comparison reads the tangent vector in the same model coordinates. -/
@[simp]
theorem restrictScalarsHomeomorph_symm_apply (x : M) (v : TangentSpace 𝓘(𝕜, E) x) :
    (restrictScalarsHomeomorph 𝕜 (𝕜' := 𝕜') M).symm ⟨x, v⟩ =
      ⟨x, (tangentSpaceCastModel 𝓘(𝕜', E) x).symm
        (tangentSpaceCastModel 𝓘(𝕜, E) x v)⟩ := (rfl)

/-- On each bundle chart, scalar restriction is the identity in base and fibre coordinates. -/
@[simp]
theorem trivializationAt_restrictScalarsHomeomorph (x : M)
    (p : TangentBundle 𝓘(𝕜', E) M) (hp : p.proj ∈ (chartAt E x).source) :
    trivializationAt E (TangentSpace 𝓘(𝕜, E)) x (restrictScalarsHomeomorph 𝕜 M p) =
      trivializationAt E (TangentSpace 𝓘(𝕜', E)) x p :=
  trivializationAt_restrictScalarsEquiv 𝕜 M x p hp

/-- On each bundle chart, the inverse scalar comparison is also the identity in coordinates. -/
@[simp]
theorem trivializationAt_restrictScalarsHomeomorph_symm (x : M)
    (p : TangentBundle 𝓘(𝕜, E) M) (hp : p.proj ∈ (chartAt E x).source) :
    trivializationAt E (TangentSpace 𝓘(𝕜', E)) x
        ((restrictScalarsHomeomorph 𝕜 (𝕜' := 𝕜') M).symm p) =
      trivializationAt E (TangentSpace 𝓘(𝕜, E)) x p := by
  simpa only [restrictScalarsHomeomorph_symm_proj, Homeomorph.apply_symm_apply] using
    (trivializationAt_restrictScalarsHomeomorph 𝕜 M x
    ((restrictScalarsHomeomorph 𝕜 (𝕜' := 𝕜') M).symm p) hp).symm

/-- The canonical tangent-bundle comparison is `C^n` for the smaller-field product model. -/
theorem contMDiff_restrictScalarsHomeomorph (n : ℕ∞ω) :
    ContMDiff (𝓘(𝕜, E).prod 𝓘(𝕜, E)) (𝓘(𝕜, E).prod 𝓘(𝕜, E)) n
      (restrictScalarsHomeomorph 𝕜 (𝕜' := 𝕜') (E := E) M) := by
  intro p
  rw [contMDiffAt_totalSpace_iff]
  simp only [restrictScalarsHomeomorph_proj]
  refine ⟨contMDiffAt_proj (TangentSpace 𝓘(𝕜', E)), ?_⟩
  have h := Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := 𝓘(𝕜, E)) (n := n) p
  apply h.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜', E))).continuousAt
    ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))] with q hq
  exact congrArg Prod.snd (trivializationAt_restrictScalarsHomeomorph 𝕜 M p.proj q hq)

/-- The inverse tangent-bundle comparison is `C^n` for the smaller-field product model. -/
theorem contMDiff_restrictScalarsHomeomorph_symm (n : ℕ∞ω) :
    ContMDiff (𝓘(𝕜, E).prod 𝓘(𝕜, E)) (𝓘(𝕜, E).prod 𝓘(𝕜, E)) n
      (restrictScalarsHomeomorph 𝕜 (𝕜' := 𝕜') (E := E) M).symm := by
  intro p
  rw [contMDiffAt_totalSpace_iff]
  simp only [restrictScalarsHomeomorph_symm_proj]
  refine ⟨contMDiffAt_proj (TangentSpace 𝓘(𝕜, E)), ?_⟩
  have h := Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := 𝓘(𝕜, E)) (n := n) p
  apply h.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜, E))).continuousAt
    ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))] with q hq
  exact congrArg Prod.snd (trivializationAt_restrictScalarsHomeomorph_symm 𝕜 M p.proj q hq)

/-- Restriction of scalars commutes with the tangent bundle, as a diffeomorphism over the smaller
field. The source is the original tangent bundle with its existing bundle charts, read over
`𝕜`; the target is the tangent bundle of the scalar-restricted manifold. -/
def restrictScalarsDiffeomorph (n : ℕ∞ω) :
    Diffeomorph (𝓘(𝕜, E).prod 𝓘(𝕜, E)) (𝓘(𝕜, E).prod 𝓘(𝕜, E))
      (TangentBundle 𝓘(𝕜', E) M) (TangentBundle 𝓘(𝕜, E) M) n where
  toEquiv := (restrictScalarsHomeomorph 𝕜 M).toEquiv
  contMDiff_toFun := contMDiff_restrictScalarsHomeomorph 𝕜 M n
  contMDiff_invFun := contMDiff_restrictScalarsHomeomorph_symm 𝕜 M n

/-- Forgetting regularity recovers the canonical tangent-bundle homeomorphism. -/
@[simp]
theorem restrictScalarsDiffeomorph_toHomeomorph (n : ℕ∞ω) :
    (restrictScalarsDiffeomorph 𝕜 (𝕜' := 𝕜') (E := E) M n).toHomeomorph =
      restrictScalarsHomeomorph 𝕜 M := (rfl)

/-- The tangent-bundle diffeomorphism has the canonical scalar-comparison map. -/
@[simp]
theorem coe_restrictScalarsDiffeomorph (n : ℕ∞ω) :
    ⇑(restrictScalarsDiffeomorph 𝕜 (𝕜' := 𝕜') (E := E) M n) =
      restrictScalarsHomeomorph 𝕜 M := (rfl)

/-- The inverse diffeomorphism has the inverse scalar-comparison map. -/
@[simp]
theorem coe_restrictScalarsDiffeomorph_symm (n : ℕ∞ω) :
    ⇑(restrictScalarsDiffeomorph 𝕜 (𝕜' := 𝕜') (E := E) M n).symm =
      (restrictScalarsHomeomorph 𝕜 M).symm := (rfl)

variable {M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜' E'] [IsScalarTower 𝕜 𝕜' E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(𝕜', E') 1 N] [IsManifold 𝓘(𝕜, E') 1 N]

/-- The scalar comparison commutes with the tangent map at a vector whose base point is a
point of differentiability over the larger field. In particular, the real tangent map of a
holomorphic map is its complex tangent map under the canonical topological identifications. -/
theorem restrictScalarsHomeomorph_tangentMap {f : M → N}
    (p : TangentBundle 𝓘(𝕜', E) M) (hf : MDifferentiableAt 𝓘(𝕜', E) 𝓘(𝕜', E') f p.proj) :
    restrictScalarsHomeomorph 𝕜 N (tangentMap 𝓘(𝕜', E) 𝓘(𝕜', E') f p) =
      tangentMap 𝓘(𝕜, E) 𝓘(𝕜, E') f (restrictScalarsHomeomorph 𝕜 M p) := by
  obtain ⟨x, v⟩ := p
  rw [restrictScalarsHomeomorph_apply 𝕜 M x v]
  have h := hf.mfderiv_restrictScalarsSelf_apply 𝕜
    ((RestrictScalars.addEquiv 𝕜 𝕜' _).symm v)
  simp only [AddEquiv.apply_symm_apply,
    TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply] at h
  simpa only [tangentMap, restrictScalarsHomeomorph_apply] using
    congrArg (fun w : TangentSpace 𝓘(𝕜, E') (f x) ↦
      (⟨f x, w⟩ : TangentBundle 𝓘(𝕜, E') N)) h

end TangentBundle

/-! ### The fibrewise comparison as a smooth isomorphism of vector bundles -/

namespace TangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- A vector of the holomorphic tangent bundle and its image in the real tangent bundle have the
same coordinates in the chart at any point. -/
theorem trivializationAt_complexToRealEquiv_snd {x₀ x : M} (hx : x ∈ (chartAt E x₀).source)
    (v : TangentSpace 𝓘(ℂ, E) x) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, complexToRealEquiv x v⟩).2 =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀ ⟨x, v⟩).2 := by
  rw [complexToRealEquiv_apply, ← TangentBundle.restrictScalarsHomeomorph_apply ℝ M x v,
    TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ M x₀ ⟨x, v⟩ hx]

/-- In a chart, the identification of the holomorphic tangent bundle with the real tangent bundle
takes the vector field with constant coordinates `v` to the vector field with the same constant
coordinates. -/
theorem complexToRealEquiv_trivializationAt_symm {x₀ x : M} (hx : x ∈ (chartAt E x₀).source)
    (v : E) :
    complexToRealEquiv x ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm x v) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm x v := by
  have hℂ : x ∈ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).baseSet := by simpa using hx
  have hℝ : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by simpa using hx
  have h := trivializationAt_complexToRealEquiv_snd hx
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm x v)
  rw [Trivialization.apply_mk_symm _ hℂ] at h
  rw [← Trivialization.symm_apply_apply_mk _ hℝ (complexToRealEquiv x _), h]

/-- Near its base point, the vector field extending a tangent vector with constant coordinates is
the same on the holomorphic tangent bundle and on the real tangent bundle. -/
theorem complexToRealEquiv_extend {x y : M} (hy : y ∈ (chartAt E x).source)
    (v : TangentSpace 𝓘(ℂ, E) x) :
    complexToRealEquiv y (FiberBundle.extend E v y) =
      FiberBundle.extend E (complexToRealEquiv x v) y := by
  simp only [FiberBundle.extend, complexToRealEquiv_trivializationAt_symm hy,
    trivializationAt_complexToRealEquiv_snd (mem_chart_source E x)]

section Smooth

variable [VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type _)] {n : ℕ∞ω}

/-- The identification of the holomorphic tangent bundle with the real tangent bundle is a smooth
homomorphism of real vector bundles. -/
theorem contMDiff_complexToRealEquiv :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace 𝓘(ℂ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y) x
        (complexToRealEquiv (E := E) x).toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx hx' ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.inCoordinates_eq hx hx']
  have hx₀ : x ∈ (chartAt E a).source := by simpa using hx
  simp [complexToRealEquiv_trivializationAt_symm hx₀,
    Trivialization.apply_mk_symm _ hx', -complexToRealEquiv_apply]

/-- The identification of the real tangent bundle with the holomorphic tangent bundle is a smooth
homomorphism of real vector bundles. -/
theorem contMDiff_complexToRealEquiv_symm :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℂ, E) y) x
        (complexToRealEquiv (E := E) x).symm.toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx hx' ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.inCoordinates_eq hx hx']
  have hx₀ : x ∈ (chartAt E a).source := by simpa using hx
  simp [← complexToRealEquiv_trivializationAt_symm hx₀,
    Trivialization.apply_mk_symm _ hx', -complexToRealEquiv_symm_apply, -complexToRealEquiv_apply]

/-- A section of the holomorphic tangent bundle which is real differentiable at a point is a real
differentiable vector field there. -/
theorem mdifferentiableAt_complexToRealEquiv_apply {σ : Π x : M, TangentSpace 𝓘(ℂ, E) x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (T% fun y ↦ complexToRealEquiv y (σ y)) x :=
  ((contMDiff_complexToRealEquiv (n := 1)).mdifferentiable one_ne_zero x).clm_bundle_apply hσ

/-- A real vector field which is differentiable at a point is there a real differentiable section
of the holomorphic tangent bundle. -/
theorem mdifferentiableAt_complexToRealEquiv_symm_apply {σ : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    {x : M} (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% σ) x) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (T% fun y ↦ (complexToRealEquiv y).symm (σ y)) x :=
  ((contMDiff_complexToRealEquiv_symm (n := 1)).mdifferentiable one_ne_zero x).clm_bundle_apply hσ

end Smooth

end TangentSpace
