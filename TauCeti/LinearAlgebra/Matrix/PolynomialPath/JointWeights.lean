/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PolynomialPath.Restriction
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Common weights of the positive factors

The finite family from `Module.End.exists_finite_joint_weights` covers every
eigenvalue. For a polynomial path, the restriction estimate on each joint
eigenspace gives a common time after which every split eigenvalue is at least one.
-/

public section

open Matrix Module TauCeti Set Filter

open TauCeti.Polynomial

namespace Matrix.PolynomialPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ℝ} {R a s : ℝ → GeneralLinearGroup ι ℝ}

/-- Eventually every eigenvalue of a split factor is at least one,
provided the factors commute and centralize the polynomial path. -/
theorem eventually_eigenvalue_ge_one
    (hp : ∀ i j, IsPolynomialOnTail T (fun t ↦ (R t).val i j))
    (h0 : R T = 1) (hprod : ∀ t ≥ T, R t = a t * s t)
    (hc : ∀ t ≥ T, ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℕ, a t ^ n ∈ K)
    (hd : ∀ t ≥ T, ∃ (b : Basis ι ℝ (ι → ℝ)) (d : ι → ℝ), (∀ i, 0 < d i) ∧
      ∀ i, (s t).val *ᵥ b i = d i • b i)
    (hs : ∀ t ≥ T, ∀ u ≥ T, Commute (s t) (s u))
    (hr : ∀ t ≥ T, ∀ u ≥ T, Commute (s t) (R u)) :
    ∀ᶠ t in atTop, ∀ (r : ℝ) (v : ι → ℝ), v ≠ 0 → (s t).val *ᵥ v = r • v → 1 ≤ r := by
  let f : Ici T → End ℝ (ι → ℝ) := fun t ↦ (s t).val.mulVecLin
  have hcomm : Pairwise fun i j ↦ Commute (f i) (f j) := fun i j _ ↦
    Matrix.commute_mulVecLin ((hs i i.property j j.property).map (Units.coeHom _))
  choose b d hpos hb using fun t : Ici T ↦ hd t t.property
  have hspan (i : Ici T) := End.iSup_eigenspace_eq_top_of_basis (f := f i) (b i)
    (d := d i) (hb i)
  obtain ⟨S, hfin, hS, he⟩ := End.exists_finite_joint_weights f hcomm (fun i ↦ by
    rw [← top_le_iff, ← hspan i]
    exact iSup_le fun j ↦ le_iSup _ (d i j))
  let w := fun (χ : Ici T → ℝ) (t : ℝ) ↦ if ht : T ≤ t then χ ⟨t, ht⟩ else 1
  have hw (χ : Ici T → ℝ) (t : ℝ) (ht : T ≤ t) : w χ t = χ ⟨t, ht⟩ := dite_eq_left ht
  have hbound (χ : Ici T → ℝ) (hχ : χ ∈ S) : ∀ᶠ t in atTop, 1 ≤ w χ t := by
    let W := ⨅ i, (f i).eigenspace (χ i)
    refine eventually_weight_ge_one hp h0 hprod hc (fun t ht ↦ hr t ht t ht) W (hS χ hχ)
      _ ?_ ?_ ?_
    · intro t ht v hv
      exact End.mapsTo_iInf_eigenspace_of_comm
        (f := f) (g := (R t).val.mulVecLin)
        (fun i ↦ Matrix.commute_mulVecLin ((hr i i.property t ht).map (Units.coeHom _))) χ hv
    · intro t ht v hv
      rw [hw χ t ht]
      exact End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv ⟨t, ht⟩)
    · intro t ht
      obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff W).mp (hS χ hχ)
      have hev := End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv ⟨t, ht⟩)
      obtain ⟨j, _, hj⟩ := End.exists_ne_bot_and_eq_of_iSup_eq_top (d := d ⟨t, ht⟩)
        (hspan ⟨t, ht⟩) (fun _ ↦ le_rfl) hv' hev
      rw [hw χ t ht]
      exact hj ▸ hpos ⟨t, ht⟩ j
  filter_upwards [eventually_ge_atTop T, (eventually_all_finite hfin).mpr hbound]
    with t ht hb r v hv hev
  obtain ⟨χ, hχ, h⟩ := he ⟨t, ht⟩ r v hv hev
  rw [← h]
  rw [← hw χ t ht]
  exact hb χ hχ

end Matrix.PolynomialPath
