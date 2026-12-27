/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Normalization
public import TauCeti.Analysis.Calculus.ContDiff.Triangular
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

/-- Smooth free and leading entries assemble into a smooth jet. -/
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

private theorem contDiffOn_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : X → Matrix ι ι 𝕜} {w : X → ι → 𝕜}
    (hM : ∀ i j, ContDiffOn 𝕜 n (fun u ↦ M u i j) s) (hm : ∀ u ∈ s, IsUnit (M u))
    (hw : ∀ i, ContDiffOn 𝕜 n (fun u ↦ w u i) s) (i : ι) :
    ContDiffOn 𝕜 n (fun u ↦ ((M u)⁻¹ *ᵥ w u) i) s := by
  have hd : ∀ u ∈ s, (M u).det ≠ 0 := fun u hu ↦
    ((isUnit_iff_isUnit_det _).mp (hm u hu)).ne_zero
  simp only [mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ ↦ (ContDiffOn.matrix_inv_apply hM hd i j).mul (hw j)

include hk

/-- The principal sum varies smoothly with the symbol and the jet. -/
theorem contDiffOn_principal {x : X → Slot σ α β (m + 2) → 𝕜} (hx : ContDiffOn 𝕜 n x s) :
    ContDiffOn 𝕜 n (fun u ↦ principal (K u) (x u)) s := by
  rw [contDiffOn_pi]
  intro i
  simp only [principal_apply]
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun q _ ↦ ?_
  exact (hk _ _ _ _).mul (contDiffOn_pi.mp hx _)

include hd in
/-- Inverse block multiplication is smooth wherever both blocks are regular. -/
theorem contDiffOn_normalizeRows [DecidableEq α] [DecidableEq β]
    (hz : ContDiffOn 𝕜 n z s) :
    ContDiffOn 𝕜 n (fun u ↦ normalizeRows p (K u) (z u)) s := by
  rw [contDiffOn_pi]
  rintro (⟨a, I⟩ | ⟨b, I⟩)
  · simp only [normalizeRows_inl]
    refine contDiffOn_inv_mulVec (M := fun u ↦ timeMatrix p (K u))
      (w := fun u c ↦ z u (.inl (c, I))) ?_ (fun u hu ↦ (hd u hu).some.timeMatrix_isUnit)
      (fun c ↦ contDiffOn_pi.mp hz (.inl (c, I))) a
    intro j c
    simpa only [timeMatrix_apply] using hk (.inl j) (.inl c) (some p) (some p)
  simp only [normalizeRows_inr]
  refine contDiffOn_inv_mulVec (M := fun u ↦ evolutionMatrix (K u))
    (w := fun u c ↦ z u (.inr (c, I))) ?_ (fun u hu ↦ (hd u hu).some.evolutionMatrix_isUnit)
    (fun c ↦ contDiffOn_pi.mp hz (.inr (c, I))) b
  intro j c
  simpa only [evolutionMatrix_apply] using hk (.inr j) (.inr c) none none

include hr

/-- Smooth principal coefficients and lower terms give smooth equation values. -/
theorem contDiffOn_equations {x : X → Slot σ α β (m + 2) → 𝕜} (hx : ContDiffOn 𝕜 n x s) :
    ContDiffOn 𝕜 n (fun u ↦ equations (K u) (R u) (x u)) s := by
  simp only [equations_eq]
  exact (contDiffOn_principal hk hx).add (hr x hx)

include hd

/-- Smooth dependence on the inputs and on the background coefficients. -/
theorem contDiffOn_solve [DecidableEq α] [DecidableEq β]
    (hy : ∀ t, ContDiffOn 𝕜 n (fun u ↦ y u t) s)
    (hz : ContDiffOn 𝕜 n z s) :
    ContDiffOn 𝕜 n (fun u ↦ solve p (K u) (R u) (y u) (z u)) s := by
  simp only [solve_eq_fill]
  apply contDiffOn_fill hy
  refine contDiffOn_forwardSubstitute ?_ _ (contDiffOn_normalizeRows hk hd hz)
  intro w hw
  exact (contDiffOn_normalizeRows hk hd
    (contDiffOn_equations hk hr (contDiffOn_fill hy hw))).sub hw

end TauCeti.YangMillsJet.Prolongation
