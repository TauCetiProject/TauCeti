/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Polar coordinates and homotopy type of an open annulus

In a real seminormed space `E`, an open annulus `{x : E | ‖x‖ ∈ Set.Ioo r R}` with `0 ≤ r` is
homeomorphic via polar coordinates to the product of the unit sphere and the open interval
`Set.Ioo r R` (`TauCeti.openAnnulusHomeomorph`). When `r < R`, contracting the interval onto its
midpoint gives a homotopy equivalence between the open annulus and the unit sphere
(`TauCeti.openAnnulusHomotopyEquiv`).

## Main definitions

* `TauCeti.openAnnulusHomeomorph`: polar coordinates on `{x : E | ‖x‖ ∈ Set.Ioo r R}`.
* `TauCeti.openAnnulusHomotopyEquiv`: the homotopy equivalence from the open annulus to the unit
  sphere.
-/

public section

namespace TauCeti

open Metric Set Topology

private lemma Ioo_subset_Ioi_zero {r R : ℝ} (hr : 0 ≤ r) :
    Set.Ioo r R ⊆ Set.Ioi (0 : ℝ) :=
  fun _ ht ↦ hr.trans_lt ht.1

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma annulus_subset_norm_pos {r R : ℝ} (hr : 0 ≤ r) :
    {x : E | ‖x‖ ∈ Set.Ioo r R} ⊆ {x : E | 0 < ‖x‖} :=
  fun _ hx ↦ hr.trans_lt hx.1

/-- Polar coordinates on the open annulus `{x : E | ‖x‖ ∈ Set.Ioo r R}` in a real seminormed space
for `0 ≤ r`, identifying it with `sphere (0 : E) 1 × Set.Ioo r R`. -/
noncomputable def openAnnulusHomeomorph {r R : ℝ} (hr : 0 ≤ r) :
    {x : E | ‖x‖ ∈ Set.Ioo r R} ≃ₜ sphere (0 : E) 1 × Set.Ioo r R :=
  (Homeomorph.Set.preimageVal (annulus_subset_norm_pos E hr)).symm.trans <|
    ((homeomorphUnitSphereProdOfNormPos E).subtype
      (p := (· ∈ (Subtype.val ⁻¹' {x : E | ‖x‖ ∈ Set.Ioo r R} : Set {x : E | 0 < ‖x‖})))
      (q := (· ∈ (Prod.snd ⁻¹' (Subtype.val ⁻¹' Set.Ioo r R) :
        Set (sphere (0 : E) 1 × Set.Ioi (0 : ℝ)))))
      fun _ ↦ by simp [homeomorphUnitSphereProdOfNormPos_apply_snd_coe]).trans <|
      (Homeomorph.Set.preimageSnd (Subtype.val ⁻¹' Set.Ioo r R)).trans <|
        (Homeomorph.refl _).prodCongr (Homeomorph.Set.preimageVal (Ioo_subset_Ioi_zero hr))

@[simp]
theorem openAnnulusHomeomorph_apply_fst_coe {r R : ℝ} (hr : 0 ≤ r)
    (x : {x : E | ‖x‖ ∈ Set.Ioo r R}) :
    ((openAnnulusHomeomorph E hr x).1 : E) = ‖x.val‖⁻¹ • x.val := by
  simp only [openAnnulusHomeomorph, Homeomorph.trans_apply, Homeomorph.coe_prodCongr,
    Prod.map_apply, Homeomorph.refl_apply, Homeomorph.Set.preimageSnd_apply,
    Homeomorph.subtype_apply_coe, id_eq, homeomorphUnitSphereProdOfNormPos_apply_fst_coe,
    Homeomorph.Set.preimageVal_symm_apply]

@[simp]
theorem openAnnulusHomeomorph_apply_snd_coe {r R : ℝ} (hr : 0 ≤ r)
    (x : {x : E | ‖x‖ ∈ Set.Ioo r R}) :
    ((openAnnulusHomeomorph E hr x).2 : ℝ) = ‖x.val‖ := by
  simp only [openAnnulusHomeomorph, Homeomorph.trans_apply, Homeomorph.coe_prodCongr,
    Prod.map_apply, Homeomorph.Set.preimageSnd_apply, Homeomorph.subtype_apply_coe,
    Homeomorph.Set.preimageVal_apply, homeomorphUnitSphereProdOfNormPos_apply_snd_coe,
    Homeomorph.Set.preimageVal_symm_apply]

@[simp]
theorem openAnnulusHomeomorph_symm_apply_coe {r R : ℝ} (hr : 0 ≤ r)
    (p : sphere (0 : E) 1 × Set.Ioo r R) :
    ((openAnnulusHomeomorph E hr).symm p : E) = (p.2 : ℝ) • (p.1 : E) := by
  obtain ⟨u, t⟩ := p
  simp only [openAnnulusHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Homeomorph.refl_symm,
    Homeomorph.refl_apply, Prod.map_apply, id_eq, Homeomorph.Set.preimageVal_apply,
    Homeomorph.subtype_symm_apply_coe, homeomorphUnitSphereProdOfNormPos_symm_apply_coe,
    Homeomorph.Set.preimageSnd_symm_apply_coe]
  exact congrArg (fun q : Subtype.val ⁻¹' Set.Ioo r R ↦ (q.val : ℝ) • (u : E))
    (Homeomorph.Set.preimageVal_symm_apply (Ioo_subset_Ioi_zero hr) t)

/-- The open annulus `{x : E | ‖x‖ ∈ Set.Ioo r R}` with `0 ≤ r < R` is homotopy equivalent to the
unit sphere `sphere (0 : E) 1`: the forward map projects radially onto the sphere, and the inverse
scales the sphere to the midpoint radius `(r + R) / 2`. -/
noncomputable def openAnnulusHomotopyEquiv {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ContinuousMap.HomotopyEquiv {x : E | ‖x‖ ∈ Set.Ioo r R} (sphere (0 : E) 1) :=
  have hm : (r + R) / 2 ∈ Set.Ioo r R := ⟨left_lt_add_div_two.2 hrR, add_div_two_lt_right.2 hrR⟩
  have : ContractibleSpace (Set.Ioo r R) := (convex_Ioo r R).contractibleSpace ⟨_, hm⟩
  (openAnnulusHomeomorph E hr).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractibleAt (sphere (0 : E) 1)
      ⟨(r + R) / 2, hm⟩).symm

@[simp]
theorem openAnnulusHomotopyEquiv_apply_coe {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (x : {x : E | ‖x‖ ∈ Set.Ioo r R}) :
    ((openAnnulusHomotopyEquiv E hr hrR x : sphere (0 : E) 1) : E) = ‖x.val‖⁻¹ • x.val := by
  simp [openAnnulusHomotopyEquiv]

@[simp]
theorem openAnnulusHomotopyEquiv_symm_apply_coe {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (u : sphere (0 : E) 1) :
    (((openAnnulusHomotopyEquiv E hr hrR).symm u : {x : E | ‖x‖ ∈ Set.Ioo r R}) : E) =
      ((r + R) / 2) • (u : E) := by
  simp only [openAnnulusHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_symm_apply,
    ContinuousMap.HomotopyEquiv.symm_symm, ContinuousMap.HomotopyEquiv.prodContractibleAt_apply,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.coe_toHomotopyEquiv,
    openAnnulusHomeomorph_symm_apply_coe]

end TauCeti
