/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Normalization
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Smooth substitution up to the regular locus

All data can depend on the parameters, including the symbol. Invertibility
is needed only on the set of interest. Smoothness of the lower-order term
is tested on smooth families of jets.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Matrix

variable {σ α β 𝕜 X : Type*} {m : ℕ} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : WithTop ℕ∞} {s : Set X}
  [Fintype σ] [Fintype α] [Fintype β] [DecidableEq σ]
  {p : σ} {K : X → Symbol σ α β 𝕜}
  {R : X → (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}
  {y : X → Free p α β m → 𝕜} {z : X → Row σ α β m → 𝕜}

theorem contDiffOn_fill (hy : ∀ t, ContDiffOn 𝕜 n (fun u ↦ y u t) s)
    (hz : ContDiffOn 𝕜 n z s) :
    ContDiffOn 𝕜 n (fun u ↦ fill p (y u) (z u)) s := by
  rw [contDiffOn_pi]
  intro i
  obtain ⟨j | t, rfl⟩ := (splitSlot p).surjective i
  · simp only [splitSlot_inl, fill_leader]
    exact contDiffOn_pi.mp hz j
  simp only [splitSlot_inr, fill_free]
  exact hy t

variable (hk : ∀ i j k l, ContDiffOn 𝕜 n (fun u ↦ K u i j k l) s)
  (hr : ∀ x : X → Slot σ α β (m + 2) → 𝕜, ContDiffOn 𝕜 n x s →
    ContDiffOn 𝕜 n (fun u ↦ R u (x u)) s)
  (hd : ∀ u ∈ s, Nonempty (Blocks p (K u)))

include hk

theorem contDiffOn_principal {x : X → Slot σ α β (m + 2) → 𝕜} (hx : ContDiffOn 𝕜 n x s) :
    ContDiffOn 𝕜 n (fun u ↦ principal (K u) (x u)) s := by
  rw [contDiffOn_pi]
  intro i
  simp only [principal]
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun q _ ↦ ?_
  exact (hk _ _ _ _).mul (contDiffOn_pi.mp hx _)

include hd in
theorem contDiffOn_normalizeRows [DecidableEq α] [DecidableEq β]
    (hz : ContDiffOn 𝕜 n z s) :
    ContDiffOn 𝕜 n (fun u ↦ normalizeRows p (K u) (z u)) s := by
  rw [contDiffOn_pi]
  rintro (⟨a, I⟩ | ⟨b, I⟩)
  · have hm : ∀ u ∈ s, (timeMatrix p (K u)).det ≠ 0 := by
      intro u hu
      exact ((isUnit_iff_isUnit_det _).mp (hd u hu).some.timeMatrix_isUnit).ne_zero
    have ht (a c : α) : ContDiffOn 𝕜 n (fun u ↦ timeMatrix p (K u) a c) s :=
      hk (.inl a) (.inl c) (some p) (some p)
    simp only [normalizeRows, mulVec, dotProduct]
    exact ContDiffOn.sum fun c _ ↦
      (ContDiffOn.matrix_inv_apply ht hm a c).mul (contDiffOn_pi.mp hz (.inl (c, I)))
  have hm : ∀ u ∈ s, (evolutionMatrix (K u)).det ≠ 0 := by
    intro u hu
    exact ((isUnit_iff_isUnit_det _).mp (hd u hu).some.evolutionMatrix_isUnit).ne_zero
  have ht (b c : β) : ContDiffOn 𝕜 n (fun u ↦ evolutionMatrix (K u) b c) s :=
    hk (.inr b) (.inr c) none none
  simp only [normalizeRows, mulVec, dotProduct]
  exact ContDiffOn.sum fun c _ ↦
    (ContDiffOn.matrix_inv_apply ht hm b c).mul (contDiffOn_pi.mp hz (.inr (c, I)))

include hr

theorem contDiffOn_equations {x : X → Slot σ α β (m + 2) → 𝕜} (hx : ContDiffOn 𝕜 n x s) :
    ContDiffOn 𝕜 n (fun u ↦ equations (K u) (R u) (x u)) s :=
  (contDiffOn_principal hk hx).add (hr x hx)

include hd

/-- Smooth dependence on the inputs and on the background coefficients. -/
theorem contDiffOn_solve [DecidableEq α] [DecidableEq β]
    (hy : ∀ t, ContDiffOn 𝕜 n (fun u ↦ y u t) s)
    (hz : ContDiffOn 𝕜 n z s) :
    ContDiffOn 𝕜 n (fun u ↦ solve p (K u) (R u) (y u) (z u)) s := by
  unfold solve
  apply contDiffOn_fill hy
  refine contDiffOn_forwardSubstitute ?_ _ (contDiffOn_normalizeRows hk hd hz)
  intro w hw
  exact (contDiffOn_normalizeRows hk hd
    (contDiffOn_equations hk hr (contDiffOn_fill hy hw))).sub hw

end TauCeti.YangMillsJet.Prolongation
