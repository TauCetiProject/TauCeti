/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The flat map of a stable Hamiltonian structure

A one-form `α` and a two-form `ω` on a manifold `M` give at each point the **characteristic flat
map** `T_x M → T_x^* M`, `v ↦ ι_v ω + α(v) α` (`TauCeti.SmoothForm.characteristicFlat`). It is the
sum of the flat map `v ↦ ι_v ω` of `ω` and of the rank-one map `v ↦ α(v) α`, and these maps form a
smooth section of the bundle `Hom(TM, Hom(TM, ℝ))`
(`TauCeti.SmoothForm.contMDiffAt_sectionAlong_characteristicFlat`).

At a point where `α_x` is contact for `ω_x`, that is, `α_x ≠ 0` and `ω_x` is nondegenerate on
`ker α_x`, the characteristic flat map is invertible
(`TauCeti.SmoothForm.isInvertible_characteristicFlat`), and the characteristic vector field `R`
(`TauCeti.SmoothForm.characteristicVectorField`) is the preimage of `α_x`: the solutions of
`ι_v ω + α(v) α = α` are exactly the vectors with `α(v) = 1` and `ι_v ω = 0`
(`TauCeti.SmoothForm.characteristicFlat_apply_eq_iff`). Since the inverses of a smooth section of
invertible maps form a smooth section, `R` is smooth near every such point
(`TauCeti.SmoothForm.contMDiffAt_characteristicVectorField`), and in particular the characteristic
vector field of a stable Hamiltonian structure is smooth
(`TauCeti.SmoothForm.IsStableHamiltonian.contMDiff_characteristicVectorField`).

For a contact form `α` and `ω = dα` this is the contact flat map
(`TauCeti.SmoothForm.contactFlat`) and `R` is the Reeb vector field; the contact versions in
`TauCeti.Geometry.Contact.Flat` are derived from the ones here.

## Main declarations

* `TauCeti.SmoothForm.characteristicFlat`: the map `v ↦ ι_v ω + α(v) α` at a point.
* `TauCeti.SmoothForm.contMDiffAt_sectionAlong_characteristicFlat`: these maps depend smoothly on
  the point and on parameters.
* `TauCeti.SmoothForm.isInvertible_characteristicFlat`: invertibility where `α` is contact for `ω`.
* `TauCeti.SmoothForm.characteristicVectorField_eq_inverse_characteristicFlat`: `R` is the inverse
  characteristic flat map applied to `α`.
* `TauCeti.SmoothForm.contMDiffAt_sectionAlong_characteristicVectorField`,
  `TauCeti.SmoothForm.contMDiffAt_characteristicVectorField`,
  `TauCeti.SmoothForm.IsStableHamiltonian.contMDiff_characteristicVectorField`: smoothness of the
  characteristic vector field.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

/-- The **characteristic flat map** of a one-form `α` and a two-form `ω` at a point `x`: the map
`v ↦ ι_v ω + α(v) α` from the tangent space to its dual. Where `α_x` is contact for `ω_x` it is
invertible (`TauCeti.SmoothForm.isInvertible_characteristicFlat`). -/
def characteristicFlat (α : SmoothForm I M ℝ 1) (ω : SmoothForm I M ℝ 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  SmoothTwoForm.flat ω x + (degreeOneEquiv α x).smulRight (degreeOneEquiv α x)

/-- The characteristic flat map evaluates as `(v, w) ↦ ω(v, w) + α(v) α(w)`. -/
@[simp]
theorem characteristicFlat_apply (α : SmoothForm I M ℝ 1) (ω : SmoothForm I M ℝ 2) (x : M)
    (v w : TangentSpace I x) :
    α.characteristicFlat ω x v w = ω.val x ![v, w] + α.val x ![v] * α.val x ![w] := by
  simp [characteristicFlat, SmoothBundleForm.eval₂_apply]

/-- The characteristic flat map evaluates as the bilinear form `ω + α ⊗ α` of linear algebra. -/
theorem characteristicFlat_apply_eq_bilinFormAt_add_smulRight (α : SmoothForm I M ℝ 1)
    (ω : SmoothForm I M ℝ 2) (x : M) (v w : TangentSpace I x) :
    α.characteristicFlat ω x v w = (ω.bilinFormAt x +
      (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ).smulRight
        (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)) v w := by
  simp [characteristicFlat, SmoothTwoForm.flat_apply, bilinFormAt_apply]

/-- **Characteristic flat maps of a smooth family of forms.** Let `α m` and `ω m` be one- and
two-forms on `M` depending on a parameter `m ∈ N`, and let `b : N → M`. If the values `(α m)_(b m)`
and `(ω m)_(b m)` depend `C^n` on `m`, as sections along `b`, then so do the characteristic flat
maps of `(α m, ω m)` at `b m`, as a section of `Hom(TM, Hom(TM, ℝ))` along `b`. -/
theorem contMDiffAt_sectionAlong_characteristicFlat {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} {b : N → M} {α : N → SmoothForm I M ℝ 1}
    {ω : N → SmoothForm I M ℝ 2} {m₀ : N}
    (hα : ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) (b m)
        ((α m).val (b m))) m₀)
    (hω : ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) (b m)
        ((ω m).val (b m))) m₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (b m)
        ((α m).characteristicFlat (ω m) (b m))) m₀ := by
  simp_rw [characteristicFlat, SmoothTwoForm.flat_def]
  have hα₁ : ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (b m)
        (degreeOneEquiv (α m) (b m))) m₀ :=
    contMDiffAt_sectionAlong_degreeOneEquiv_iff.2 hα
  exact (SmoothTwoForm.contMDiffAt_sectionAlong_flatL hω).add_sectionAlong
    (hα₁.clm_bundle_smulRight hα₁)

/-- **The characteristic flat map where `α` is contact for `ω` is invertible**, on a
finite-dimensional manifold. -/
theorem isInvertible_characteristicFlat [FiniteDimensional ℝ E] {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    (α.characteristicFlat ω x).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_separatingLeft fun (v : TangentSpace I x) hv ↦
    hc.separatingLeft_add_smulRight (isAlt_bilinFormAt _ x) v
      fun w ↦ (characteristicFlat_apply_eq_bilinFormAt_add_smulRight α ω x v w).symm.trans (hv w)

/-- Where `α_x` is contact for `ω_x`, a vector `v` solves `ι_v ω + α(v) α = α` exactly when it
satisfies the characteristic equations `α(v) = 1` and `ι_v ω = 0`. -/
theorem characteristicFlat_apply_eq_iff {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) {v : TangentSpace I x} :
    α.characteristicFlat ω x v = degreeOneEquiv α x ↔
      α.val x ![v] = 1 ∧ ∀ w, ω.val x ![v, w] = 0 := by
  have h := hc.add_smulRight_apply_eq_self_iff (isAlt_bilinFormAt _ x) (r := v)
  simp only [LinearMap.ext_iff, ← characteristicFlat_apply_eq_bilinFormAt_add_smulRight,
    LinearMap.zero_apply] at h
  rw [ContinuousLinearMap.ext_iff]
  simpa [bilinFormAt_apply] using h

/-- Where `α_x` is contact for `ω_x`, the characteristic vector is the image of `α` under the
inverse characteristic flat map. -/
theorem characteristicVectorField_eq_inverse_characteristicFlat [FiniteDimensional ℝ E] {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    α.characteristicVectorField ω x =
      (α.characteristicFlat ω x).inverse (degreeOneEquiv α x) := by
  rw [← (characteristicFlat_apply_eq_iff hc).2
    ⟨apply_characteristicVectorField hc, apply_characteristicVectorField_left hc⟩,
    (isInvertible_characteristicFlat hc).inverse_apply_self]

/-- **Characteristic vector fields of a smooth family of forms.** Let `α m` and `ω m` be one- and
two-forms on `M` depending on a parameter `m ∈ N`, let `b : N → M`, and suppose that `(α m)_(b m)`
is contact for `(ω m)_(b m)` for `m` near `m₀`. If the values `(α m)_(b m)` and `(ω m)_(b m)` depend
`C^n` on `m`, as sections along `b`, then so do the characteristic vectors of `(α m, ω m)` at
`b m`, as a map to the tangent bundle. -/
theorem contMDiffAt_sectionAlong_characteristicVectorField [FiniteDimensional ℝ E]
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : WithTop ℕ∞}
    {b : N → M} {α : N → SmoothForm I M ℝ 1} {ω : N → SmoothForm I M ℝ 2} {m₀ : N}
    (hc : ∀ᶠ m in 𝓝 m₀, Module.Dual.IsContact
      (degreeOneEquiv (α m) (b m) : TangentSpace I (b m) →ₗ[ℝ] ℝ) ((ω m).bilinFormAt (b m)))
    (hα : ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) (b m)
        ((α m).val (b m))) m₀)
    (hω : ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) (b m)
        ((ω m).val (b m))) m₀) :
    ContMDiffAt J I.tangent n
      (fun m ↦ (⟨b m, (α m).characteristicVectorField (ω m) (b m)⟩ : TangentBundle I M)) m₀ := by
  have h := (ContMDiffAt.clm_bundle_inverse (x := m₀)
    (ϕ := fun m ↦ (α m).characteristicFlat (ω m) (b m))
    (contMDiffAt_sectionAlong_characteristicFlat hα hω)
    (isInvertible_characteristicFlat hc.self_of_nhds)).clm_bundle_apply
      (contMDiffAt_sectionAlong_degreeOneEquiv_iff.2 hα)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc] with m hm
  rw [characteristicVectorField_eq_inverse_characteristicFlat hm]

/-- **The characteristic vector field is smooth where `α` is contact for `ω`.** If `α_y` is
contact for `ω_y` at every point `y` near `x`, the characteristic vector field of `(α, ω)` is
smooth at `x`. -/
theorem contMDiffAt_characteristicVectorField [FiniteDimensional ℝ E] {x : M}
    (hc : ∀ᶠ y in 𝓝 x, Module.Dual.IsContact (degreeOneEquiv α y : TangentSpace I y →ₗ[ℝ] ℝ)
      (ω.bilinFormAt y)) :
    ContMDiffAt I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, α.characteristicVectorField ω y⟩ : TangentBundle I M)) x :=
  contMDiffAt_sectionAlong_characteristicVectorField (b := id) (α := fun _ ↦ α) (ω := fun _ ↦ ω)
    hc (α.contMDiff x) (ω.contMDiff x)

/-- **The characteristic vector field of a stable Hamiltonian structure is smooth.** -/
theorem IsStableHamiltonian.contMDiff_characteristicVectorField [FiniteDimensional ℝ E]
    (h : α.IsStableHamiltonian ω) :
    ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun x ↦ (⟨x, α.characteristicVectorField ω x⟩ : TangentBundle I M)) :=
  fun _ ↦ contMDiffAt_characteristicVectorField (Filter.Eventually.of_forall h.isContact)

end TauCeti.SmoothForm
