/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Functoriality of conformal Sobolev spaces in the target

Let `U ⊆ ℝ × ℝ` carry a conformal weight `ρ`. This file shows that the Sobolev space
`W^{1,2}_0(U, V)` of `TauCeti.ConformalSobolev.H1` is functorial in the target `V`.

A continuous linear map `L : V → W` acts on conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` entrywise
(`TauCeti.ConformalSobolev.jetMap`), sends the jet of a test section `ξ` to the jet of `L ∘ ξ`
(`TauCeti.ConformalSobolev.jet_continuousLinearMap_comp`), and so maps `W^{1,2}_0(U, V)` to
`W^{1,2}_0(U, W)` (`TauCeti.ConformalSobolev.mapH1`). The induced maps respect identities
(`TauCeti.ConformalSobolev.mapH1_id`), composition (`TauCeti.ConformalSobolev.mapH1_comp`,
`TauCeti.ConformalSobolev.mapH1_mapH1`) and sums (`TauCeti.ConformalSobolev.mapH1_add`,
`TauCeti.ConformalSobolev.mapH1_zero`).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.ConformalSobolev

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-! ### Jets along a continuous linear map -/

/-- A continuous linear map `L : V → W` acting on each entry of a conformal jet
`(√ρ ξ, ∂s ξ, ∂t ξ)`. -/
def jetMap (L : V →L[ℝ] W) : V × V × V →L[ℝ] W × W × W :=
  L.prodMap (L.prodMap L)

/-- The action of a continuous linear map on conformal jets is entrywise. -/
@[simp]
theorem jetMap_apply (L : V →L[ℝ] W) (x : V × V × V) :
    jetMap L x = (L x.1, L x.2.1, L x.2.2) :=
  (rfl)

/-- The identity acts on conformal jets as the identity. -/
@[simp]
theorem jetMap_id : jetMap (ContinuousLinearMap.id ℝ V) = ContinuousLinearMap.id ℝ (V × V × V) :=
  (rfl)

/-- The action on conformal jets of a composite is the composite of the actions. -/
theorem jetMap_comp (L' : W →L[ℝ] X) (L : V →L[ℝ] W) :
    jetMap (L' ∘L L) = jetMap L' ∘L jetMap L :=
  (rfl)

/-- The action on conformal jets is additive in the continuous linear map. -/
theorem jetMap_add (L L' : V →L[ℝ] W) : jetMap (L + L') = jetMap L + jetMap L' := by
  ext <;> simp

/-- **The jet of a composite with a continuous linear map.** If `ξ` is differentiable at `z`,
the jet of `L ∘ ξ` at `z` is `L` applied to each entry of the jet of `ξ` at `z`. -/
theorem jet_continuousLinearMap_comp (L : V →L[ℝ] W) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) :
    jet ρ (fun w ↦ L (ξ w)) z = jetMap L (jet ρ ξ z) := by
  have h : fderiv ℝ (fun w ↦ L (ξ w)) z = L.comp (fderiv ℝ ξ z) :=
    (L.hasFDerivAt.comp z hξ.hasFDerivAt).fderiv
  simp [jet_apply, h]

/-- The composite of a test section with a continuous linear map is a test section. -/
theorem continuousLinearMap_comp_mem_testSection (L : V →L[ℝ] W) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection V U) : (fun w ↦ L (ξ w)) ∈ testSection W U := by
  obtain ⟨hξd, hξc, hξU⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨L.contDiff.comp hξd, hξc.comp_left L.map_zero,
    (tsupport_comp_subset L.map_zero ξ).trans hξU⟩

/-! ### Functoriality of the Sobolev space -/

/-- Applying a continuous linear map entrywise to `L²` jets maps `H1` into `H1`. -/
theorem jetMap_compLpL_mem_H1 (L : V →L[ℝ] W) {f : Lp (V × V × V) 2 (volume.restrict U)}
    (hf : f ∈ H1 V U ρ) : (jetMap L).compLpL 2 (volume.restrict U) f ∈ H1 W U ρ := by
  have h : (H1 V U ρ : Set (Lp (V × V × V) 2 (volume.restrict U))) ⊆
      (jetMap L).compLpL 2 (volume.restrict U) ⁻¹' H1 W U ρ :=
    H1_subset_of_isClosed ((isClosed_H1 (V := W)).preimage (ContinuousLinearMap.continuous _))
      fun g hg ↦ by
        obtain ⟨ξ, hξ, hg⟩ := mem_jetSubmodule_iff.1 hg
        refine jetSubmodule_le_H1
          (mem_jetSubmodule_iff.2 ⟨_, continuousLinearMap_comp_mem_testSection L hξ, ?_⟩)
        filter_upwards [(jetMap L).coeFn_compLpL g, hg] with z h₁ h₂
        rw [h₁, h₂, jet_continuousLinearMap_comp L
          ((mem_testSection_iff.1 hξ).1.differentiable (by norm_num) z)]
  exact h hf

variable (U ρ) in
/-- **Functoriality of `W^{1,2}_0`.** A continuous linear map `L : V → W` induces the map
`W^{1,2}_0(U, V) → W^{1,2}_0(U, W)` applying `L` to each entry of a jet. On the jet of a test
section `ξ` it is the jet of `L ∘ ξ` (`TauCeti.ConformalSobolev.jet_continuousLinearMap_comp`). -/
def mapH1 (L : V →L[ℝ] W) : H1 V U ρ →L[ℝ] H1 W U ρ :=
  ((jetMap L).compLpL 2 (volume.restrict U) ∘L (H1 V U ρ).subtypeL).codRestrict (H1 W U ρ)
    fun x ↦ jetMap_compLpL_mem_H1 L x.property

/-- The map of `H1` induced by `L` is the entrywise action of `L` on `L²` jets. -/
@[simp]
theorem coe_mapH1 (L : V →L[ℝ] W) (x : H1 V U ρ) :
    (mapH1 U ρ L x : Lp (W × W × W) 2 (volume.restrict U)) =
      (jetMap L).compLpL 2 (volume.restrict U) x :=
  (rfl)

/-- The map of `H1` induced by `L` acts pointwise on representatives of jets. -/
theorem coeFn_mapH1 (L : V →L[ℝ] W) (x : H1 V U ρ) :
    (mapH1 U ρ L x : Lp (W × W × W) 2 (volume.restrict U)) =ᵐ[volume.restrict U]
      fun z ↦ jetMap L ((x : Lp (V × V × V) 2 (volume.restrict U)) z) :=
  (jetMap L).coeFn_compLpL _

variable (U ρ) in
/-- The identity of `V` induces the identity of `W^{1,2}_0(U, V)`. -/
@[simp]
theorem mapH1_id : mapH1 U ρ (ContinuousLinearMap.id ℝ V) = ContinuousLinearMap.id ℝ _ := by
  ext1 x
  exact Subtype.ext (by simp)

variable (U ρ) in
/-- The map of `W^{1,2}_0` induced by a composite is the composite of the induced maps. -/
theorem mapH1_comp (L' : W →L[ℝ] X) (L : V →L[ℝ] W) :
    mapH1 U ρ (L' ∘L L) = mapH1 U ρ L' ∘L mapH1 U ρ L := by
  ext1 x
  exact Subtype.ext (by simp [jetMap_comp])

/-- Applying the maps of `W^{1,2}_0` induced by `L` and then by `L'` is applying the map induced
by `L' ∘ L`. -/
@[simp]
theorem mapH1_mapH1 (L' : W →L[ℝ] X) (L : V →L[ℝ] W) (x : H1 V U ρ) :
    mapH1 U ρ L' (mapH1 U ρ L x) = mapH1 U ρ (L' ∘L L) x := by
  rw [mapH1_comp, ContinuousLinearMap.comp_apply]

variable (U ρ) in
/-- The map of `W^{1,2}_0` induced by a sum is the sum of the induced maps. -/
theorem mapH1_add (L L' : V →L[ℝ] W) : mapH1 U ρ (L + L') = mapH1 U ρ L + mapH1 U ρ L' := by
  ext1 x
  exact Subtype.ext (by simp [jetMap_add, ContinuousLinearMap.add_compLpL])

variable (U ρ) in
/-- The zero map induces the zero map of `W^{1,2}_0`. -/
@[simp]
theorem mapH1_zero : mapH1 U ρ (0 : V →L[ℝ] W) = 0 := by
  ext1 x
  simpa using congr($(mapH1_add U ρ (0 : V →L[ℝ] W) 0) x)

end TauCeti.ConformalSobolev
