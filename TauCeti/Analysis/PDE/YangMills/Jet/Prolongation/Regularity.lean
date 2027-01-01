/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Smooth

/-!
# Regularity in equation coordinates

A family of jets is smooth precisely when its free slots and independent
equations are smooth, as long as both principal blocks are regular and the
lower-order terms preserve smoothness. This can be tested on a subset of
parameter space. For a fixed background both directions of the coordinate
equivalence are smooth on their entire domains.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

variable {σ α β 𝕜 : Type*} {m : ℕ} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  [Fintype σ] [Fintype α] [Fintype β] [DecidableEq σ]
  {p : σ}

/-- No regularity or invertibility is required off `s`. -/
theorem contDiffOn_iff_free_equations {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {s : Set X} {K : X → Symbol σ α β 𝕜}
    {R : X → (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}
    (hk : ∀ i j k l, ContDiffOn 𝕜 n (fun u ↦ K u i j k l) s)
    (hr : ∀ x : X → Slot σ α β (m + 2) → 𝕜, ContDiffOn 𝕜 n x s →
      ContDiffOn 𝕜 n (fun u ↦ R u (x u)) s)
    (hd : ∀ u ∈ s, Nonempty (Blocks p (K u))) (hl : ∀ u ∈ s, IsLowerOrder (R u))
    (x : X → Slot σ α β (m + 2) → 𝕜) :
    ContDiffOn 𝕜 n x s ↔
      (∀ t : Free p α β m, ContDiffOn 𝕜 n (fun u ↦ x u t.val) s) ∧
        ContDiffOn 𝕜 n (fun u ↦ equations (K u) (R u) (x u)) s := by
  refine ⟨fun hx ↦ ⟨fun t ↦ contDiffOn_pi.mp hx t.val, contDiffOn_equations hk hr hx⟩, ?_⟩
  rintro ⟨hy, hv⟩
  classical
  apply (contDiffOn_solve (y := fun u t ↦ x u t.val) hk hr hd hy hv).congr
  intro u hu
  obtain ⟨D⟩ := hd u hu
  change x u = solve p (K u) (R u) _ _
  rw [D.solve_eq (hl u hu), Blocks.coordinates_symm_apply, Blocks.recover_leaders, fill_restrict]

namespace Blocks

variable [DecidableEq α] [DecidableEq β]
  {K : Symbol σ α β 𝕜} (D : Blocks p K) [Fintype (Free p α β m)]
  {R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}
  (hl : IsLowerOrder R) (hr : ContDiff 𝕜 n R)
include hr

/-- Smooth lower-order terms give a smooth forward chart at fixed regular symbol. -/
theorem contDiff_coordinates : ContDiff 𝕜 n (D.coordinates hl) := by
  rw [← contDiffOn_univ]
  have he := contDiffOn_equations (K := fun _ ↦ K) (R := fun _ ↦ R)
    (n := n) (s := Set.univ) (fun _ _ _ _ ↦ contDiffOn_const)
    (fun _ hx ↦ hr.comp_contDiffOn hx) (x := id) contDiffOn_id
  rw [show ⇑(D.coordinates hl) = _ from funext (D.coordinates_apply hl)]
  exact (contDiffOn_pi.mpr fun t ↦ contDiffOn_pi.mp contDiffOn_id t.val).prodMk he

/-- The inverse chart is smooth without a smallness condition on the lower terms. -/
theorem contDiff_coordinates_symm : ContDiff 𝕜 n (D.coordinates hl).symm := by
  rw [← contDiffOn_univ]
  apply (contDiffOn_iff_free_equations (K := fun _ ↦ K) (R := fun _ ↦ R)
    (fun _ _ _ _ ↦ contDiffOn_const) (fun _ hx ↦ hr.comp_contDiffOn hx)
    (fun _ _ ↦ ⟨D⟩) (fun _ _ ↦ hl) _).mpr
  constructor
  · intro t
    apply (contDiffOn_pi.mp contDiff_fst.contDiffOn t).congr
    rintro ⟨y, v⟩ _
    exact D.coordinates_symm_free hl y v t
  apply contDiff_snd.contDiffOn.congr
  rintro ⟨y, v⟩ _
  exact D.equations_coordinates_symm hl y v

end Blocks

end TauCeti.YangMillsJet.Prolongation
