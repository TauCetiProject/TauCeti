/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType

/-!
# Automorphic forms along an isomorphism of adelic unitary groups

Let `φ : G(s) ≃ G(t)` be an isomorphism of topological groups between the adelic unitary groups of
two hermitian spaces `V`, `W` (of signs `s` on `ι` and `t` on `κ`) that carries the rational points
of `V` onto those of `W` and the finite part to the finite part through `φ_f : G_f(ι) ≃ G_f(κ)`.
Then `F ↦ F ∘ φ⁻¹` identifies the bounded automorphic functions on `V` with those on `W`, and
commutes with right translation, read through `φ_f`. If moreover `φ` carries the real points
through `φ_∞ : G_∞(s) ≃ G_∞(t)`, it identifies the forms of type `e` on `V` with the forms of type
`e ∘ φ_∞⁻¹` on `W`, for the measure carried over along `φ_∞`.

The negative of a space (`TauCeti.FramedHermitianSpace.formsOfTypeNegEquiv`, where `φ` keeps the
matrices and changes the signs) is the case `φ = g ↦ g⁻`, `φ_f = id`; another application is
reindexing a space along a bijection of its index type.

## Main definitions

* `TauCeti.FramedHermitianSpace.BoundedAutomorphicFunction.transport`: `F ↦ F ∘ φ⁻¹`.
* `TauCeti.FramedHermitianSpace.formsOfTypeTransport`: its restriction to the forms of a type.

## Main results

* `TauCeti.adelicUnitaryGroup.infiniteConv_comp_symm`: convolution over the real points of
  functions carried over along `φ`.
* `FramedHermitianSpace.BoundedAutomorphicFunction.transport_boundedAutomorphicRepresentation`,
  `TauCeti.FramedHermitianSpace.formsOfTypeTransport_toRepresentation`: the transport commutes
  with right translation.
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField

namespace TauCeti

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}
  {φ : adelicUnitaryGroup E s ≃ₜ* adelicUnitaryGroup E t}
  {φf : finiteAdelicUnitaryGroup E ι ≃ₜ* finiteAdelicUnitaryGroup E κ}

namespace adelicUnitaryGroup

/-- If `φ` carries the finite part through `φ_f`, then `φ⁻¹` carries it through `φ_f⁻¹`. -/
theorem symm_ofFinite_of_forall
    (hf : ∀ k, φ (adelicUnitaryGroup.ofFinite E s k) = adelicUnitaryGroup.ofFinite E t (φf k))
    (k : finiteAdelicUnitaryGroup E κ) :
    φ.symm (adelicUnitaryGroup.ofFinite E t k) = adelicUnitaryGroup.ofFinite E s (φf.symm k) := by
  apply φ.injective
  rw [ContinuousMulEquiv.apply_symm_apply, hf, ContinuousMulEquiv.apply_symm_apply]

/-- **Right convolution over the real points along `φ`**: `R(k ∘ φ_∞⁻¹)(F ∘ φ⁻¹) = R(k)F ∘ φ⁻¹`,
for the measure carried over along `φ_∞`, if `φ` carries the real points through `φ_∞`. -/
theorem infiniteConv_comp_symm [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
    [BorelSpace (infiniteAdelicUnitaryGroup E t)]
    {φi : infiniteAdelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E t}
    (hi : ∀ z, φ (adelicUnitaryGroup.ofInfinite E s z) = adelicUnitaryGroup.ofInfinite E t (φi z))
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (F : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E t) :
    infiniteConv (μ.map φi) (k ∘ φi.symm) (F ∘ φ.symm) g = infiniteConv μ k F (φ.symm g) := by
  have hemb : MeasurableEmbedding φi := φi.toHomeomorph.measurableEmbedding
  rw [infiniteConv_apply, infiniteConv_apply, hemb.integral_map]
  congr 1
  ext z
  have hz : φ.symm (adelicUnitaryGroup.ofInfinite E t (φi z)) =
      adelicUnitaryGroup.ofInfinite E s z := by
    apply φ.injective
    rw [ContinuousMulEquiv.apply_symm_apply, hi]
  simp [hz]

end adelicUnitaryGroup

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable {V : FramedHermitianSpace E s} {W : FramedHermitianSpace E t}

variable (hf : ∀ k, φ (adelicUnitaryGroup.ofFinite E s k) = adelicUnitaryGroup.ofFinite E t (φf k))
  (hW : ∀ g, φ g ∈ W.rationalPoints ↔ g ∈ V.rationalPoints)

/-- **Automorphic functions along `φ : G(s) ≃ G(t)`**: the linear isomorphism `F ↦ F ∘ φ⁻¹` from the
bounded automorphic functions on `V` to those on `W`. -/
def BoundedAutomorphicFunction.transport :
    V.BoundedAutomorphicFunction ≃ₗ[ℂ] W.BoundedAutomorphicFunction where
  toFun F := ⟨F.val.compContinuous ⟨_, φ.symm.continuous⟩, by
    obtain ⟨K, hK⟩ := F.exists_openSubgroup
    refine (W.mem_boundedAutomorphicFunctions_iff _).2
      ⟨fun γ hγ g ↦ ?_, K.comap φf.symm.toMulEquiv.toMonoidHom φf.symm.continuous, fun k hk g ↦ ?_⟩
    · obtain ⟨γ, rfl⟩ := φ.surjective γ
      simpa using F.rationalPoint_mul ((hW γ).1 hγ) _
    · simpa [symm_ofFinite_of_forall hf] using hK _ hk (φ.symm g)⟩
  invFun F := ⟨F.val.compContinuous ⟨_, φ.continuous⟩, by
    obtain ⟨K, hK⟩ := F.exists_openSubgroup
    refine (V.mem_boundedAutomorphicFunctions_iff _).2
      ⟨fun γ hγ g ↦ ?_, K.comap φf.toMulEquiv.toMonoidHom φf.continuous, fun k hk g ↦ ?_⟩
    · simpa using F.rationalPoint_mul ((hW γ).2 hγ) _
    · simpa [hf] using hK _ hk (φ g)⟩
  map_add' F F' := by ext; simp
  map_smul' c F := by ext; simp
  left_inv F := by ext; simp
  right_inv F := by ext; simp

/-- The function of the transport of `F` is `F ∘ φ⁻¹`. -/
@[simp]
theorem BoundedAutomorphicFunction.coe_transport (F : V.BoundedAutomorphicFunction) :
    ⇑(BoundedAutomorphicFunction.transport hf hW F) = F ∘ φ.symm :=
  (rfl)

/-- The inverse of the transport is `F ↦ F ∘ φ`. -/
@[simp]
theorem BoundedAutomorphicFunction.coe_transport_symm (F : W.BoundedAutomorphicFunction) :
    ⇑((BoundedAutomorphicFunction.transport hf hW).symm F) = F ∘ φ :=
  (rfl)

/-- The transport keeps the supremum norm. -/
theorem BoundedAutomorphicFunction.norm_transport (F : V.BoundedAutomorphicFunction) :
    ‖BoundedAutomorphicFunction.transport hf hW F‖ = ‖F‖ := by
  refine le_antisymm (BoundedContinuousFunction.norm_compContinuous_le _ _)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g ↦ ?_)
  have h := (BoundedAutomorphicFunction.transport hf hW F).val.norm_coe_le_norm (φ g)
  have he : (BoundedAutomorphicFunction.transport hf hW F).val (φ g) = F.val g := by simp
  rwa [he] at h

/-- The transport commutes with right translation: by `k` on `V` and by `φ_f k` on `W`. -/
theorem BoundedAutomorphicFunction.transport_boundedAutomorphicRepresentation
    (k : finiteAdelicUnitaryGroup E ι) (F : V.BoundedAutomorphicFunction) :
    BoundedAutomorphicFunction.transport hf hW (V.boundedAutomorphicRepresentation k F) =
      W.boundedAutomorphicRepresentation (φf k) (BoundedAutomorphicFunction.transport hf hW F) := by
  ext g
  simp [symm_ofFinite_of_forall hf]

/-! ### Forms of a type -/

section FormsOfType

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [BorelSpace (infiniteAdelicUnitaryGroup E t)]
  {φi : infiniteAdelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E t}
  (hi : ∀ z, φ (adelicUnitaryGroup.ofInfinite E s z) = adelicUnitaryGroup.ofInfinite E t (φi z))
  {μ : Measure (infiniteAdelicUnitaryGroup E s)} {e : infiniteAdelicUnitaryGroup E s → ℂ}

include hi in
/-- **Forms along `φ`**: the transport of `F` is a form of type `e ∘ φ_∞⁻¹` on `W` exactly when
`F` is a form of type `e` on `V`. -/
theorem BoundedAutomorphicFunction.transport_mem_formsOfType_iff
    (F : V.BoundedAutomorphicFunction) :
    BoundedAutomorphicFunction.transport hf hW F ∈ W.formsOfType (μ.map φi) (e ∘ φi.symm) ↔
      F ∈ V.formsOfType μ e := by
  have hemb : MeasurableEmbedding φi := φi.toHomeomorph.measurableEmbedding
  have he : Integrable (e ∘ φi.symm) (μ.map φi) ↔ Integrable e μ := by
    rw [hemb.integrable_map_iff]
    simp [Function.comp_def]
  simp only [mem_formsOfType_iff, he, coe_transport, infiniteConv_comp_symm hi,
    Function.comp_apply, φ.symm.surjective.forall]

include hi in
variable (μ e) in
/-- **Forms of a type along `φ`**: the linear isomorphism `F ↦ F ∘ φ⁻¹` from the forms of type `e`
on `V` to the forms of type `e ∘ φ_∞⁻¹` on `W`. -/
def formsOfTypeTransport :
    (V.formsOfType μ e).toSubmodule ≃ₗ[ℂ] (W.formsOfType (μ.map φi) (e ∘ φi.symm)).toSubmodule :=
  (BoundedAutomorphicFunction.transport hf hW).ofSubmodules _ _ <| by
    ext F
    obtain ⟨F, rfl⟩ := (BoundedAutomorphicFunction.transport hf hW).surjective F
    simp [-mem_formsOfType_iff, BoundedAutomorphicFunction.transport_mem_formsOfType_iff hf hW hi]

/-- The bounded automorphic function underlying `formsOfTypeTransport` is the transport. -/
@[simp]
theorem coe_formsOfTypeTransport (F : (V.formsOfType μ e).toSubmodule) :
    (formsOfTypeTransport hf hW hi μ e F).val = BoundedAutomorphicFunction.transport hf hW F.val :=
  (rfl)

/-- The bounded automorphic function underlying the inverse of `formsOfTypeTransport` is the
inverse of the transport. -/
@[simp]
theorem coe_formsOfTypeTransport_symm
    (F : (W.formsOfType (μ.map φi) (e ∘ φi.symm)).toSubmodule) :
    ((formsOfTypeTransport hf hW hi μ e).symm F).val =
      (BoundedAutomorphicFunction.transport hf hW).symm F.val :=
  (rfl)

/-- On forms of a type, the transport commutes with right translation: by `k` on `V` and by
`φ_f k` on `W`. -/
theorem formsOfTypeTransport_toRepresentation (k : finiteAdelicUnitaryGroup E ι)
    (F : (V.formsOfType μ e).toSubmodule) :
    formsOfTypeTransport hf hW hi μ e ((V.formsOfType μ e).toRepresentation k F) =
      (W.formsOfType _ _).toRepresentation (φf k) (formsOfTypeTransport hf hW hi μ e F) :=
  Subtype.ext <| by
    simp only [coe_formsOfTypeTransport, Subrepresentation.coe_toRepresentation_apply,
      BoundedAutomorphicFunction.transport_boundedAutomorphicRepresentation]

end FormsOfType

end FramedHermitianSpace

end TauCeti
