/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Prod
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Diffeomorphisms isotopic to the identity through form-preserving diffeomorphisms

Let `σ` be a smooth differential form on a manifold `M`. Its stabilizer
`TauCeti.SmoothForm.diffeomorphStabilizer σ` is the group of smooth diffeomorphisms `φ` with
`φ^* σ = σ`; for a symplectic form `ω` it is `Symp(M, ω)`. This file defines the subgroup

`TauCeti.SmoothForm.isotopyStabilizer σ ≤ diffeomorphStabilizer σ`

of the final diffeomorphisms `φ₁` of the smooth diffeotopies `φ_t`, `t ∈ [0, 1]`, starting at the
identity, all of whose time slices preserve `σ`. For a symplectic form these are the
symplectomorphisms joined to the identity by a smooth symplectic isotopy. The diffeotopies are
those of `TauCeti.Diffeotopy`; they are not required to be constant near the ends of the time
interval.

It is a subgroup because the constant diffeotopy, pointwise composites `ψ_t ∘ φ_t` and pointwise
inverses `φ_t⁻¹` of `σ`-preserving diffeotopies preserve `σ`. Conjugating a `σ`-preserving
diffeotopy by an element `f` of the stabilizer gives the `σ`-preserving diffeotopy
`f ∘ φ_t ∘ f⁻¹` (`TauCeti.Diffeotopy.transDiffeomorph`), so the subgroup is normal in the
stabilizer (`TauCeti.SmoothForm.normal_isotopyStabilizer_subgroupOf`).

The subgroup `TauCeti.SmoothForm.compactIsotopyStabilizer σ ≤ isotopyStabilizer σ` is defined in
the same way from the diffeotopies which moreover are the identity outside one common compact set,
for all times; for a symplectic form on a noncompact manifold it is `Symp_(c,0)(M, ω)`. The
support conditions pass to pointwise composites, inverses and conjugates
(`TauCeti.Diffeotopy.eqOn_id_trans`, `TauCeti.Diffeotopy.eqOn_id_symm`,
`TauCeti.Diffeotopy.eqOn_id_transDiffeomorph`), so it is again a subgroup, normal in the
stabilizer of `σ` (`TauCeti.SmoothForm.normal_compactIsotopyStabilizer_subgroupOf`).

On a compact manifold the diffeomorphism group with its weak Whitney `C^∞` topology is a
topological group (`Diffeomorph.isTopologicalGroup`), and so is the stabilizer of `σ`. The path
component of the identity in the stabilizer, viewed in `Diff(M)`, is the subgroup
`TauCeti.SmoothForm.stabilizerPathComponentOne σ` of diffeomorphisms joined to the identity by a
continuous path of `σ`-preserving diffeomorphisms; for a symplectic form it is `Symp₀(M, ω)`. A
smooth diffeotopy traces such a path (`TauCeti.Diffeotopy.toPath`), so the endpoints of
`σ`-preserving isotopies lie in it
(`TauCeti.SmoothForm.isotopyStabilizer_le_stabilizerPathComponentOne`). Conversely, as soon as these
endpoints form a neighbourhood of the identity in the stabilizer, they are an open, hence clopen,
subgroup of it, which then contains its whole identity component: the two subgroups coincide
(`TauCeti.SmoothForm.stabilizerPathComponentOne_eq_isotopyStabilizer_of_mem_nhds`). For a
symplectic form on a compact manifold the neighbourhood statement is the local input that the
Weinstein chart of the diagonal provides
(`TauCeti.SmoothTwoForm.IsSymplectic.isotopyStabilizer_subgroupOf_mem_nhds_one`, in
`TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney`).

Stabilizers are natural under intertwining maps: if a smooth map `g : M' → M` satisfies
`g ∘ f' = f ∘ g` and `f` preserves `σ`, then `f'` preserves `g^* σ`
(`TauCeti.SmoothForm.mem_diffeomorphStabilizer_mpullback_of_semiconj`, in
`TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth`). Applied to the two
projections of a product, this shows that products `f × f'` of diffeomorphisms preserving `σ` on
`M` and `τ` on `N` preserve the form `pr₁^* σ + pr₂^* τ` on `M × N`, and products of
diffeomorphisms in the isotopy stabilizers lie in the isotopy stabilizer of `pr₁^* σ + pr₂^* τ`,
through the product diffeotopy `TauCeti.Diffeotopy.prodCongr`.

## Main definitions

* `TauCeti.SmoothForm.isotopyStabilizer σ`: the final diffeomorphisms of the diffeotopies
  preserving `σ` at every time.
* `TauCeti.SmoothForm.compactIsotopyStabilizer σ`: the final diffeomorphisms of the diffeotopies
  preserving `σ` at every time and equal to the identity outside a common compact set.
* `TauCeti.SmoothForm.stabilizerPathComponentOne σ`: on a compact manifold, the identity path
  component of the stabilizer of `σ` for the weak Whitney topology.

## Main results

* `TauCeti.SmoothForm.timeSlice_trans_mem_diffeomorphStabilizer`,
  `TauCeti.SmoothForm.timeSlice_symm_mem_diffeomorphStabilizer`,
  `TauCeti.SmoothForm.timeSlice_transDiffeomorph_mem_diffeomorphStabilizer`: pointwise
  composites, inverses and conjugates of `σ`-preserving diffeotopies preserve `σ`.
* `TauCeti.SmoothForm.mpullback_comp_eq_self_of_mem_diffeomorphStabilizer`: a smooth map
  preserving `σ`, composed with a diffeomorphism preserving `σ`, preserves `σ`.
* `TauCeti.SmoothForm.isotopyStabilizer_le_diffeomorphStabilizer`: these preserve `σ`.
* `TauCeti.SmoothForm.mul_mul_inv_mem_isotopyStabilizer`: conjugation by an element of the
  stabilizer preserves the subgroup.
* `TauCeti.SmoothForm.normal_isotopyStabilizer_subgroupOf`: the subgroup is normal in the
  stabilizer of `σ` (an instance).
* `TauCeti.SmoothForm.compactIsotopyStabilizer_le_isotopyStabilizer`,
  `TauCeti.SmoothForm.normal_compactIsotopyStabilizer_subgroupOf`: the compactly supported
  version is a smaller subgroup, also normal in the stabilizer.
* `TauCeti.SmoothForm.compactIsotopyStabilizer_le_compactSupportSubgroup`: its elements are
  compactly supported.
* `TauCeti.SmoothForm.timeSlice_mem_compactIsotopyStabilizer`: it contains all time slices of the
  diffeotopies which define it.
* `TauCeti.SmoothForm.prodCongr_mem_diffeomorphStabilizer`,
  `TauCeti.SmoothForm.timeSlice_prodCongr_mem_diffeomorphStabilizer`,
  `TauCeti.SmoothForm.prodCongr_mem_isotopyStabilizer`: products of form-preserving
  diffeomorphisms and diffeotopies preserve the sum of the pulled-back forms.
* `TauCeti.SmoothForm.mem_stabilizerPathComponentOne_iff`: on a compact manifold, the identity
  path component of the stabilizer consists of the diffeomorphisms joined to the identity by a
  continuous path of `σ`-preserving diffeomorphisms.
* `TauCeti.SmoothForm.isotopyStabilizer_le_stabilizerPathComponentOne`: the endpoints of smooth
  `σ`-preserving isotopies lie in the identity path component of the stabilizer.
* `TauCeti.SmoothForm.normal_stabilizerPathComponentOne_subgroupOf`: the identity path component
  is normal in the stabilizer of `σ` (an instance).
* `TauCeti.SmoothForm.stabilizerPathComponentOne_eq_isotopyStabilizer_of_mem_nhds`: the identity
  path component equals the isotopy stabilizer when the latter is a neighbourhood of the identity
  in the stabilizer.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {σ : SmoothForm J M F k}

/-- The time slices of the constant diffeotopy preserve `σ`. -/
theorem timeSlice_refl_mem_diffeomorphStabilizer (t : unitInterval) :
    (Diffeotopy.refl J ∞ M).timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_refl]
  exact (diffeomorphStabilizer σ).one_mem

/-- If two diffeotopies preserve `σ` at every time, so does their pointwise composite. -/
theorem timeSlice_trans_mem_diffeomorphStabilizer {Φ Ψ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ)
    (hΨ : ∀ t, Ψ.timeSlice t ∈ diffeomorphStabilizer σ) (t : unitInterval) :
    (Φ.trans Ψ).timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_trans, ← Diffeomorph.mul_def]
  exact (diffeomorphStabilizer σ).mul_mem (hΨ t) (hΦ t)

/-- If a diffeotopy preserves `σ` at every time, so does its pointwise inverse. -/
theorem timeSlice_symm_mem_diffeomorphStabilizer {Φ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) (t : unitInterval) :
    Φ.symm.timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_symm, ← Diffeomorph.inv_def]
  exact (diffeomorphStabilizer σ).inv_mem (hΦ t)

/-- If a diffeotopy `φ_t` preserves `σ` at every time and `f` preserves `σ`, then the conjugated
diffeotopy `f ∘ φ_t ∘ f⁻¹` preserves `σ` at every time. -/
theorem timeSlice_transDiffeomorph_mem_diffeomorphStabilizer {f : M ≃ₘ⟮J, J⟯ M}
    {Φ : Diffeotopy J ∞ M} (hf : f ∈ diffeomorphStabilizer σ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) (t : unitInterval) :
    (Φ.transDiffeomorph f).timeSlice t ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.timeSlice_transDiffeomorph_eq_mul_mul_inv]
  exact (diffeomorphStabilizer σ).mul_mem ((diffeomorphStabilizer σ).mul_mem hf (hΦ t))
    ((diffeomorphStabilizer σ).inv_mem hf)

/-- A smooth map `g` preserving `σ`, composed with a diffeomorphism `Φ` preserving `σ`, preserves
`σ`: `(g ∘ Φ)^* σ = Φ^* (g^* σ) = σ`. -/
theorem mpullback_comp_eq_self_of_mem_diffeomorphStabilizer {g : M → M}
    (hg : ContMDiff J J ∞ g) (hgσ : mpullback g hg σ = σ) {Φ : M ≃ₘ⟮J, J⟯ M}
    (hΦ : Φ ∈ diffeomorphStabilizer σ) : mpullback (g ∘ Φ) (hg.comp Φ.contMDiff) σ = σ := by
  rw [mpullback_comp Φ g Φ.contMDiff hg, LinearMap.comp_apply, hgσ, mem_diffeomorphStabilizer.1 hΦ]

/-- The **isotopy stabilizer** of a smooth form `σ`: the final diffeomorphisms `φ₁` of the smooth
diffeotopies `φ_t` all of whose time slices preserve `σ`. For a symplectic form these are the
symplectomorphisms joined to the identity by a smooth symplectic isotopy. -/
def isotopyStabilizer (σ : SmoothForm J M F k) : Subgroup (M ≃ₘ⟮J, J⟯ M) where
  carrier := {φ | ∃ Φ : Diffeotopy J ∞ M,
    (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ}
  one_mem' := ⟨Diffeotopy.refl J ∞ M, timeSlice_refl_mem_diffeomorphStabilizer,
    Diffeotopy.final_refl⟩
  mul_mem' := by
    rintro _ _ ⟨Φ, hΦ, rfl⟩ ⟨Ψ, hΨ, rfl⟩
    exact ⟨Ψ.trans Φ, timeSlice_trans_mem_diffeomorphStabilizer hΨ hΦ, by
      rw [Diffeotopy.final_trans, Diffeomorph.mul_def]⟩
  inv_mem' := by
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact ⟨Φ.symm, timeSlice_symm_mem_diffeomorphStabilizer hΦ, by
      rw [Diffeotopy.final_symm, Diffeomorph.inv_def]⟩

/-- A diffeomorphism lies in the isotopy stabilizer of `σ` exactly when it is the final
diffeomorphism of a diffeotopy all of whose time slices preserve `σ`. -/
theorem mem_isotopyStabilizer {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ isotopyStabilizer σ ↔
      ∃ Φ : Diffeotopy J ∞ M, (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ :=
  Iff.rfl

/-- The final diffeomorphism of a diffeotopy preserving `σ` at every time lies in the isotopy
stabilizer of `σ`. -/
theorem final_mem_isotopyStabilizer {Φ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) : Φ.final ∈ isotopyStabilizer σ :=
  ⟨Φ, hΦ, rfl⟩

/-- The final diffeomorphism of a diffeotopy preserving `σ` at every time preserves `σ`. -/
theorem final_mem_diffeomorphStabilizer {Φ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) : Φ.final ∈ diffeomorphStabilizer σ := by
  rw [Diffeotopy.final_def]
  exact hΦ 1

/-- Diffeomorphisms isotopic to the identity through `σ`-preserving diffeomorphisms preserve
`σ`. -/
theorem isotopyStabilizer_le_diffeomorphStabilizer :
    isotopyStabilizer σ ≤ diffeomorphStabilizer σ := by
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact final_mem_diffeomorphStabilizer hΦ

/-- Conjugating an element of the isotopy stabilizer of `σ` by an element `f` of the stabilizer
of `σ` gives an element of the isotopy stabilizer: if `φ_t` preserves `σ` at every time, so does
`f ∘ φ_t ∘ f⁻¹`. -/
theorem mul_mul_inv_mem_isotopyStabilizer {f φ : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ diffeomorphStabilizer σ) (hφ : φ ∈ isotopyStabilizer σ) :
    f * φ * f⁻¹ ∈ isotopyStabilizer σ := by
  obtain ⟨Φ, hΦ, rfl⟩ := hφ
  refine ⟨Φ.transDiffeomorph f, timeSlice_transDiffeomorph_mem_diffeomorphStabilizer hf hΦ, ?_⟩
  rw [Diffeotopy.final_transDiffeomorph_eq_mul_mul_inv]

/-- The isotopy stabilizer of `σ` is a normal subgroup of the stabilizer of `σ`. For a
symplectic form, the symplectomorphisms joined to the identity by a smooth symplectic isotopy form
a normal subgroup of `Symp(M, ω)`. -/
instance normal_isotopyStabilizer_subgroupOf :
    ((isotopyStabilizer σ).subgroupOf (diffeomorphStabilizer σ)).Normal :=
  (Subgroup.normal_subgroupOf_iff isotopyStabilizer_le_diffeomorphStabilizer).2
    fun _ _ hφ hf ↦ mul_mul_inv_mem_isotopyStabilizer hf hφ

/-! ### Compactly supported isotopies -/

/-- The **compactly supported isotopy stabilizer** of a smooth form `σ`: the final diffeomorphisms
`φ₁` of the smooth diffeotopies `φ_t` all of whose time slices preserve `σ` and which are the
identity outside one common compact set at every time. For a symplectic form on a noncompact
manifold this is the group `Symp_(c,0)(M, ω)` of endpoints of compactly supported symplectic
isotopies. -/
def compactIsotopyStabilizer (σ : SmoothForm J M F k) : Subgroup (M ≃ₘ⟮J, J⟯ M) where
  carrier := {φ | ∃ Φ : Diffeotopy J ∞ M,
    (∃ K, IsCompact K ∧ ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) ∧
      (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ}
  one_mem' := ⟨Diffeotopy.refl J ∞ M, ⟨∅, isCompact_empty, fun _ _ _ ↦ by simp⟩,
    timeSlice_refl_mem_diffeomorphStabilizer, Diffeotopy.final_refl⟩
  mul_mem' := by
    rintro _ _ ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩ ⟨Ψ, ⟨L, hL, hΨL⟩, hΨ, rfl⟩
    exact ⟨Ψ.trans Φ, ⟨L ∪ K, hL.union hK, Diffeotopy.eqOn_id_trans hΨL hΦK⟩,
      timeSlice_trans_mem_diffeomorphStabilizer hΨ hΦ, by
        rw [Diffeotopy.final_trans, Diffeomorph.mul_def]⟩
  inv_mem' := by
    rintro _ ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩
    exact ⟨Φ.symm, ⟨K, hK, Diffeotopy.eqOn_id_symm hΦK⟩,
      timeSlice_symm_mem_diffeomorphStabilizer hΦ, by
        rw [Diffeotopy.final_symm, Diffeomorph.inv_def]⟩

/-- A diffeomorphism lies in the compactly supported isotopy stabilizer of `σ` exactly when it is
the final diffeomorphism of a diffeotopy which is the identity outside a compact set and all of
whose time slices preserve `σ`. -/
theorem mem_compactIsotopyStabilizer {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ compactIsotopyStabilizer σ ↔
      ∃ Φ : Diffeotopy J ∞ M, (∃ K, IsCompact K ∧ ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) ∧
        (∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) ∧ Φ.final = φ :=
  Iff.rfl

/-- The final diffeomorphism of a diffeotopy which is the identity outside a compact set and
preserves `σ` at every time lies in the compactly supported isotopy stabilizer of `σ`. -/
theorem final_mem_compactIsotopyStabilizer {Φ : Diffeotopy J ∞ M} {K : Set M}
    (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) :
    Φ.final ∈ compactIsotopyStabilizer σ :=
  ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩

/-- Every time slice of a diffeotopy `φ_t` which is the identity outside a compact set and
preserves `σ` at every time lies in the compactly supported isotopy stabilizer of `σ`: the
diffeotopy `s ↦ φ_{s t}` ends at `φ_t`. -/
theorem timeSlice_mem_compactIsotopyStabilizer {Φ : Diffeotopy J ∞ M} {K : Set M}
    (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ) (t : unitInterval) :
    Φ.timeSlice t ∈ compactIsotopyStabilizer σ := by
  let ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯ := ⟨fun s ↦ s * t, contMDiff_mul_right⟩
  have h₀ : ρ 0 = 0 := zero_mul t
  have h₁ : ρ 1 = t := one_mul t
  refine ⟨Φ.reparam ρ, ⟨K, hK, Diffeotopy.mem_sliceSubgroup_fixingSubgroup_iff.1 <|
    Diffeotopy.reparam_mem_sliceSubgroup
      (Diffeotopy.mem_sliceSubgroup_fixingSubgroup_iff.2 hΦK) ρ⟩,
    Diffeotopy.mem_sliceSubgroup.1 <|
      Diffeotopy.reparam_mem_sliceSubgroup (Diffeotopy.mem_sliceSubgroup.2 hΦ) ρ, ?_⟩
  rw [Diffeotopy.final_reparam, h₀, h₁, Diffeotopy.timeSlice_zero, Diffeomorph.symm_refl,
    Diffeomorph.refl_trans]

/-- An element of the compactly supported isotopy stabilizer of `σ` is the identity outside a
compact set. -/
theorem exists_isCompact_mem_fixingSubgroup_of_mem_compactIsotopyStabilizer {φ : M ≃ₘ⟮J, J⟯ M}
    (hφ : φ ∈ compactIsotopyStabilizer σ) :
    ∃ K, IsCompact K ∧ φ ∈ Diffeomorph.fixingSubgroup (I := J) (n := ∞) Kᶜ := by
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, -, rfl⟩ := hφ
  exact ⟨K, hK, Diffeomorph.mem_fixingSubgroup_of_forall fun x hx ↦ by
    rw [Diffeotopy.final_def, Diffeotopy.timeSlice_apply]
    exact hΦK 1 hx⟩

/-- Endpoints of compactly supported `σ`-preserving isotopies are endpoints of `σ`-preserving
isotopies. -/
theorem compactIsotopyStabilizer_le_isotopyStabilizer :
    compactIsotopyStabilizer σ ≤ isotopyStabilizer σ := by
  rintro _ ⟨Φ, -, hΦ, rfl⟩
  exact final_mem_isotopyStabilizer hΦ

/-- Endpoints of compactly supported `σ`-preserving isotopies are compactly supported
diffeomorphisms. -/
theorem compactIsotopyStabilizer_le_compactSupportSubgroup :
    compactIsotopyStabilizer σ ≤ Diffeomorph.compactSupportSubgroup J M ∞ := fun _ hφ ↦
  Diffeomorph.mem_compactSupportSubgroup.2
    (exists_isCompact_mem_fixingSubgroup_of_mem_compactIsotopyStabilizer hφ)

/-- Endpoints of compactly supported `σ`-preserving isotopies are compactly supported
diffeomorphisms preserving `σ`. For a symplectic form, `Symp_(c,0)(M, ω)` is contained in
`Symp_c(M, ω)`. -/
theorem compactIsotopyStabilizer_le_inf_compactSupportSubgroup :
    compactIsotopyStabilizer σ ≤
      diffeomorphStabilizer σ ⊓ Diffeomorph.compactSupportSubgroup J M ∞ :=
  le_inf (compactIsotopyStabilizer_le_isotopyStabilizer.trans
    isotopyStabilizer_le_diffeomorphStabilizer) compactIsotopyStabilizer_le_compactSupportSubgroup

/-- Conjugating an element of the compactly supported isotopy stabilizer of `σ` by an element `f`
of the stabilizer of `σ` gives an element of the compactly supported isotopy stabilizer: if `φ_t`
is the identity outside a compact set `K`, then `f ∘ φ_t ∘ f⁻¹` is the identity outside the
compact set `f '' K`. -/
theorem mul_mul_inv_mem_compactIsotopyStabilizer {f φ : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ diffeomorphStabilizer σ) (hφ : φ ∈ compactIsotopyStabilizer σ) :
    f * φ * f⁻¹ ∈ compactIsotopyStabilizer σ := by
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, hΦ, rfl⟩ := hφ
  refine ⟨Φ.transDiffeomorph f, ⟨f '' K, hK.image f.continuous,
    Diffeotopy.eqOn_id_transDiffeomorph f hΦK⟩,
    timeSlice_transDiffeomorph_mem_diffeomorphStabilizer hf hΦ, ?_⟩
  rw [Diffeotopy.final_transDiffeomorph_eq_mul_mul_inv]

/-- The compactly supported isotopy stabilizer of `σ` is a normal subgroup of the stabilizer of
`σ`. For a symplectic form, `Symp_(c,0)(M, ω)` is normal in `Symp(M, ω)`. -/
instance normal_compactIsotopyStabilizer_subgroupOf :
    ((compactIsotopyStabilizer σ).subgroupOf (diffeomorphStabilizer σ)).Normal :=
  (Subgroup.normal_subgroupOf_iff (compactIsotopyStabilizer_le_isotopyStabilizer.trans
    isotopyStabilizer_le_diffeomorphStabilizer)).2
    fun _ _ hφ hf ↦ mul_mul_inv_mem_compactIsotopyStabilizer hf hφ

/-! ### The identity path component of the stabilizer -/

section PathComponent

open scoped Topology TauCeti.DiffeomorphWeakWhitney

variable [IsManifold J ∞ M] [CompactSpace M] [T2Space M] [LocallyCompactSpace E]

/-- The **identity path component** of the stabilizer of a smooth form `σ` on a compact manifold:
the path component of the identity in the topological group `diffeomorphStabilizer σ`, for the weak
Whitney `C^∞` topology, viewed as a subgroup of `Diff(M)`. Its elements are the diffeomorphisms
joined to the identity by a continuous path of `σ`-preserving diffeomorphisms
(`TauCeti.SmoothForm.mem_stabilizerPathComponentOne_iff`). For a symplectic form `ω` this is the
group `Symp₀(M, ω)`. -/
def stabilizerPathComponentOne (σ : SmoothForm J M F k) : Subgroup (M ≃ₘ⟮J, J⟯ M) :=
  (Subgroup.pathComponentOne (diffeomorphStabilizer σ)).map (diffeomorphStabilizer σ).subtype

/-- A diffeomorphism lies in the identity path component of the stabilizer of `σ` exactly when
it is joined to the identity by a path of `σ`-preserving diffeomorphisms, continuous for the weak
Whitney topology. -/
theorem mem_stabilizerPathComponentOne_iff {φ : M ≃ₘ⟮J, J⟯ M} :
    φ ∈ stabilizerPathComponentOne σ ↔
      JoinedIn (diffeomorphStabilizer σ : Set (M ≃ₘ⟮J, J⟯ M)) 1 φ := by
  refine ⟨?_, fun h ↦ ⟨⟨φ, h.mem.2⟩, ?_, rfl⟩⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rw [Subgroup.coe_pathComponentOne, mem_pathComponent_iff] at hψ
    exact (joinedIn_iff_joined (one_mem _) ψ.property).2 hψ
  · rw [Subgroup.coe_pathComponentOne, mem_pathComponent_iff]
    exact (joinedIn_iff_joined (one_mem _) h.mem.2).1 h

/-- The identity path component of the stabilizer of `σ` consists of diffeomorphisms preserving
`σ`. -/
theorem stabilizerPathComponentOne_le_diffeomorphStabilizer :
    stabilizerPathComponentOne σ ≤ diffeomorphStabilizer σ :=
  Subgroup.map_subtype_le _

/-- The identity path component of the stabilizer of `σ` lies in the identity path component of
the diffeomorphism group. -/
theorem stabilizerPathComponentOne_le_pathComponentOne :
    stabilizerPathComponentOne σ ≤ Subgroup.pathComponentOne (M ≃ₘ⟮J, J⟯ M) := fun _ hφ ↦ by
  rw [← SetLike.mem_coe, Subgroup.coe_pathComponentOne, mem_pathComponent_iff]
  exact (mem_stabilizerPathComponentOne_iff.1 hφ).joined

/-- The endpoints of smooth `σ`-preserving isotopies lie in the identity path component of the
stabilizer of `σ`. For a symplectic form, the endpoints of smooth symplectic isotopies lie in
`Symp₀(M, ω)`. -/
theorem isotopyStabilizer_le_stabilizerPathComponentOne :
    isotopyStabilizer σ ≤ stabilizerPathComponentOne σ := by
  -- A diffeotopy traces a continuous path from the identity to its final map.
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact mem_stabilizerPathComponentOne_iff.2
    ⟨Φ.toPath, fun t ↦ by simpa only [Diffeotopy.toPath_apply, SetLike.mem_coe] using hΦ t⟩

/-- The identity path component of the stabilizer of `σ` is a normal subgroup of the stabilizer.
For a symplectic form, `Symp₀(M, ω)` is normal in `Symp(M, ω)`. -/
instance normal_stabilizerPathComponentOne_subgroupOf :
    ((stabilizerPathComponentOne σ).subgroupOf (diffeomorphStabilizer σ)).Normal := by
  rw [stabilizerPathComponentOne, ← Subgroup.comap_subtype,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  infer_instance

/-- Conjugating an element of the identity path component of the stabilizer of `σ` by an element
`f` of the stabilizer stays in the identity path component. -/
theorem mul_mul_inv_mem_stabilizerPathComponentOne {f φ : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ diffeomorphStabilizer σ) (hφ : φ ∈ stabilizerPathComponentOne σ) :
    f * φ * f⁻¹ ∈ stabilizerPathComponentOne σ :=
  (Subgroup.normal_subgroupOf_iff stabilizerPathComponentOne_le_diffeomorphStabilizer).1
    normal_stabilizerPathComponentOne_subgroupOf _ _ hφ hf

/-- If the endpoints of smooth `σ`-preserving isotopies form a neighbourhood of the identity in the
stabilizer of `σ`, they are exactly the identity path component of the stabilizer. For a
symplectic form this identifies `Symp₀(M, ω)` with the endpoints
of smooth symplectic isotopies once these are known to be a weak Whitney neighbourhood of the
identity in `Symp(M, ω)`. -/
theorem stabilizerPathComponentOne_eq_isotopyStabilizer_of_mem_nhds
    (h : ((isotopyStabilizer σ).subgroupOf (diffeomorphStabilizer σ) :
      Set (diffeomorphStabilizer σ)) ∈ 𝓝 1) :
    stabilizerPathComponentOne σ = isotopyStabilizer σ := by
  refine le_antisymm ?_ isotopyStabilizer_le_stabilizerPathComponentOne
  -- A subgroup which is a neighbourhood of the identity contains the identity component.
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [Subgroup.coe_pathComponentOne] at hψ
  exact Subgroup.mem_subgroupOf.1 (Subgroup.connectedComponentOfOne_le_of_mem_nhds_one h
    (pathComponent_subset_component 1 hψ))

end PathComponent

/-! ### Naturality and products -/

section Naturality

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J' 1 M']

/-- The product `f × f'` of a diffeomorphism `f` of `M` preserving `σ` and a diffeomorphism `f'`
of `M'` preserving `τ` preserves the form `pr₁^* σ + pr₂^* τ` on `M × M'`. -/
theorem prodCongr_mem_diffeomorphStabilizer {τ : SmoothForm J' M' F k} {f : M ≃ₘ⟮J, J⟯ M}
    {f' : M' ≃ₘ⟮J', J'⟯ M'} (hf : f ∈ diffeomorphStabilizer σ)
    (hf' : f' ∈ diffeomorphStabilizer τ) :
    f.prodCongr f' ∈ diffeomorphStabilizer
      (mpullback Prod.fst contMDiff_fst σ + mpullback Prod.snd contMDiff_snd τ) := by
  have hfst := mem_diffeomorphStabilizer_mpullback_of_semiconj contMDiff_fst
    (f' := f.prodCongr f') (fun _ ↦ by rw [Diffeomorph.coe_prodCongr, Prod.map_fst]) hf
  have hsnd := mem_diffeomorphStabilizer_mpullback_of_semiconj contMDiff_snd
    (f' := f.prodCongr f') (fun _ ↦ by rw [Diffeomorph.coe_prodCongr, Prod.map_snd]) hf'
  rw [mem_diffeomorphStabilizer] at hfst hsnd ⊢
  rw [map_add, hfst, hsnd]

/-- If diffeotopies `φ_t` of `M` and `ψ_t` of `M'` preserve `σ` and `τ` at every time, their
product `φ_t × ψ_t` preserves `pr₁^* σ + pr₂^* τ` at every time. -/
theorem timeSlice_prodCongr_mem_diffeomorphStabilizer {τ : SmoothForm J' M' F k}
    {Φ : Diffeotopy J ∞ M} {Ψ : Diffeotopy J' ∞ M'}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer σ)
    (hΨ : ∀ t, Ψ.timeSlice t ∈ diffeomorphStabilizer τ) (t : unitInterval) :
    (Φ.prodCongr Ψ).timeSlice t ∈ diffeomorphStabilizer
      (mpullback Prod.fst contMDiff_fst σ + mpullback Prod.snd contMDiff_snd τ) := by
  rw [Diffeotopy.timeSlice_prodCongr]
  exact prodCongr_mem_diffeomorphStabilizer (hΦ t) (hΨ t)

/-- The product `f × f'` of a diffeomorphism `f` in the isotopy stabilizer of `σ` and a
diffeomorphism `f'` in the isotopy stabilizer of `τ` lies in the isotopy stabilizer of
`pr₁^* σ + pr₂^* τ`: the product of the two isotopies preserves this form at every time. -/
theorem prodCongr_mem_isotopyStabilizer {τ : SmoothForm J' M' F k} {f : M ≃ₘ⟮J, J⟯ M}
    {f' : M' ≃ₘ⟮J', J'⟯ M'} (hf : f ∈ isotopyStabilizer σ) (hf' : f' ∈ isotopyStabilizer τ) :
    f.prodCongr f' ∈ isotopyStabilizer
      (mpullback Prod.fst contMDiff_fst σ + mpullback Prod.snd contMDiff_snd τ) := by
  obtain ⟨Φ, hΦ, rfl⟩ := hf
  obtain ⟨Ψ, hΨ, rfl⟩ := hf'
  exact ⟨Φ.prodCongr Ψ, timeSlice_prodCongr_mem_diffeomorphStabilizer hΦ hΨ,
    Diffeotopy.final_prodCongr Φ Ψ⟩

end Naturality

end SmoothForm

end TauCeti
