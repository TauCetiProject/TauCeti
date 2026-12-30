/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Fract

/-!
# Perturbing a homotopy of periodic Hamiltonians inside a fundamental domain

A homotopy between two time-dependent Hamiltonians of period one is a function `H(s, t, y)` of
period one in `t` that is constant in `s` near the ends. To perturb it without losing the period and
the ends, add the periodization in `t` of a function `h((s, t), y)` that is supported over the open
rectangle `(-R, R) × (0, 1)`. This file defines the perturbed homotopy
`TauCeti.Floer.perturbHomotopy` and shows that it is again smooth and of period one, and cylindrical
near the ends with the end data of `H`:

* `TauCeti.Floer.perturbHomotopy_of_mem`: on the open strip `ℝ × (0, 1)` it is `H + h`;
* `TauCeti.Floer.perturbHomotopy_add_one`: it has period one in `t`;
* `TauCeti.Floer.contDiff_uncurry_perturbHomotopy`: it is as smooth as `H` and `h`;
* `TauCeti.Floer.IsCylindricalNearEnds.perturbHomotopy`: it is cylindrical near the ends, with the
  same ends;
* `TauCeti.Floer.IsCylindricalNearEnds.contDiff_and_isCylindricalNearEnds_perturbHomotopy`: the last
  two for a function `h` supported in a compact set over the rectangle.
-/

public section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold Distributions

namespace TauCeti.Floer

variable {V : Type*} {H : ℝ × ℝ → V → ℝ} {h : (ℝ × ℝ) × V → ℝ}

/-- The homotopy `H` perturbed by the periodization in `t` of a function `h` of `((s, t), y)`:
the Hamiltonian at the point `(s, t)` is `y ↦ H(s, t, y) + h((s, fract t), y)`. -/
noncomputable def perturbHomotopy (H : ℝ × ℝ → V → ℝ) (h : (ℝ × ℝ) × V → ℝ) (z : ℝ × ℝ)
    (y : V) : ℝ :=
  H z y + h ((z.1, Int.fract z.2), y)

/-- The definition of the perturbed homotopy. -/
theorem perturbHomotopy_apply (H : ℝ × ℝ → V → ℝ) (h : (ℝ × ℝ) × V → ℝ) (z : ℝ × ℝ) (y : V) :
    perturbHomotopy H h z y = H z y + h ((z.1, Int.fract z.2), y) :=
  (rfl)

/-- Over the strip `ℝ × [0, 1)` the perturbed homotopy is `H + h`. -/
theorem perturbHomotopy_of_mem (H : ℝ × ℝ → V → ℝ) (h : (ℝ × ℝ) × V → ℝ) {z : ℝ × ℝ}
    (hz : z.2 ∈ Ico (0 : ℝ) 1) : perturbHomotopy H h z = fun y ↦ H z y + h (z, y) :=
  funext fun y ↦ by rw [perturbHomotopy_apply, Int.fract_eq_self.2 hz]

/-- The perturbation by zero is the original homotopy. -/
@[simp]
theorem perturbHomotopy_zero (H : ℝ × ℝ → V → ℝ) : perturbHomotopy H 0 = H :=
  funext fun z ↦ funext fun y ↦ by simp [perturbHomotopy_apply]

/-- A homotopy of period one in `t` stays of period one in `t` when it is perturbed. -/
theorem perturbHomotopy_add_one (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (s t : ℝ) :
    perturbHomotopy H h (s, t + 1) = perturbHomotopy H h (s, t) :=
  funext fun y ↦ by simp only [perturbHomotopy_apply, hHper, Int.fract_add_one]

/-- Where the perturbation `h` has no support over the points `(s, ·)`, the perturbed homotopy is
the original one. -/
theorem perturbHomotopy_eq_of_notMem [TopologicalSpace V] {A : Set ℝ} {B : Set ℝ}
    (hs : tsupport h ⊆ (A ×ˢ B) ×ˢ univ) {z : ℝ × ℝ} (hz : z.1 ∉ A) :
    perturbHomotopy H h z = H z :=
  funext fun y ↦ by
    rw [perturbHomotopy_apply, image_eq_zero_of_notMem_tsupport fun hy ↦ hz (hs hy).1.1, add_zero]

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The perturbed homotopy is smooth.** If `H` and `h` are `C^n` and `h` has compact support over
`A × (0, 1)`, then the homotopy perturbed by `h` is `C^n`: the periodization of `h` vanishes near
the seams. -/
theorem contDiff_uncurry_perturbHomotopy {n : WithTop ℕ∞} (hH : ContDiff ℝ n (uncurry H))
    (hh : ContDiff ℝ n h) (hhc : HasCompactSupport h) {A : Set ℝ}
    (hs : tsupport h ⊆ (A ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ) :
    ContDiff ℝ n (uncurry (perturbHomotopy H h)) := by
  -- The perturbation vanishes for `t` near the seam `1`, by compactness of its support.
  have hK : IsClosed ((fun q : (ℝ × ℝ) × V ↦ q.1.2) '' tsupport h) :=
    (hhc.isCompact.image (continuous_snd.comp continuous_fst)).isClosed
  have h1 : (1 : ℝ) ∉ (fun q : (ℝ × ℝ) × V ↦ q.1.2) '' tsupport h := by
    rintro ⟨q, hq, hq1⟩
    exact (hs hq).1.2.2.ne hq1
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 1 h1
  have hG : ContDiff ℝ n fun q : (ℝ × V) × ℝ ↦ h ((q.1.1, q.2), q.1.2) :=
    hh.comp ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd)
  have hper : ContDiff ℝ n fun q : (ℝ × V) × ℝ ↦ h ((q.1.1, Int.fract q.2), q.1.2) := by
    refine contMDiff_iff_contDiff.1 ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    refine ContMDiff.comp_fract_snd (J := 𝓘(ℝ, ℝ × V)) (I := 𝓘(ℝ, ℝ))
      (G := fun q : (ℝ × V) × ℝ ↦ h ((q.1.1, q.2), q.1.2)) ?_ hε fun y t ht₁ ht₂ ↦ ?_
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hG.contMDiff
    · -- Both values vanish: `t` is outside `(0, 1)`, and `t + 1` is near the seam.
      refine (image_eq_zero_of_notMem_tsupport fun hy ↦ hεK (a := t + 1) ?_ ⟨_, hy, rfl⟩).trans
        (image_eq_zero_of_notMem_tsupport fun hy ↦ (hs hy).1.2.1.not_gt ht₂).symm
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
  exact hH.add (hper.comp ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd))

/-- **The perturbed homotopy has the same ends.** If the data `(J, K_s, H)` are cylindrical near the
ends with radius `R`, and `h` is `C²` of compact support over `(-R, R) × (0, 1)`, then the data with
`H` perturbed by `h` are cylindrical near the ends with the same end data and radius. -/
theorem IsCylindricalNearEnds.perturbHomotopy [FiniteDimensional ℝ V]
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks : ℝ × ℝ → V → ℝ}
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
    (hcyl : IsCylindricalNearEnds J Ks H Jm Jp Hm Hp R u₀) (hh : ContDiff ℝ 2 h)
    (hhc : HasCompactSupport h)
    (hs : tsupport h ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ) :
    IsCylindricalNearEnds J Ks (perturbHomotopy H h) Jm Jp Hm Hp R u₀ :=
  { hcyl with
    hamiltonianT_eq_of_le_neg := fun z hz ↦
      (perturbHomotopy_eq_of_notMem hs fun h ↦ h.1.not_ge hz).trans
        (hcyl.hamiltonianT_eq_of_le_neg z hz)
    hamiltonianT_eq_of_le := fun z hz ↦
      (perturbHomotopy_eq_of_notMem hs fun h ↦ h.2.not_ge hz).trans
        (hcyl.hamiltonianT_eq_of_le z hz)
    contDiffAt_hamiltonianT := fun z ↦ by
      -- The perturbation is the perturbed zero homotopy, which is `C²`.
      have h0 := contDiff_uncurry_perturbHomotopy (H := fun _ _ ↦ (0 : ℝ)) contDiff_const hh hhc hs
      have hsum : uncurry (Floer.perturbHomotopy H h) =
          uncurry H + uncurry (Floer.perturbHomotopy (fun _ _ ↦ (0 : ℝ)) h) :=
        funext fun ⟨z', y⟩ ↦ by
          simp only [uncurry_apply_pair, Pi.add_apply, Floer.perturbHomotopy_apply, zero_add]
      rw [hsum]
      exact (hcyl.contDiffAt_hamiltonianT z).add h0.contDiffAt }

/-- **Perturbing by a function supported in a compact set over the open rectangle.** Let the data
`(J, K_s, H)` be cylindrical near the ends with radius `R`, with `H` of class `C^n`, `2 ≤ n`, and
let `h` be a `C^n` function supported in a compact set `C` over `(-R, R) × (0, 1)`. Then the
homotopy perturbed by `h` is `C^n`, and the data with `H` perturbed by `h` are cylindrical near the
ends with the same end data and radius. -/
theorem IsCylindricalNearEnds.contDiff_and_isCylindricalNearEnds_perturbHomotopy
    [FiniteDimensional ℝ V] {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks : ℝ × ℝ → V → ℝ}
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
    (hcyl : IsCylindricalNearEnds J Ks H Jm Jp Hm Hp R u₀) {n : ℕ∞} (hn : 2 ≤ n)
    (hH : ContDiff ℝ n (uncurry H)) {C : Compacts ((ℝ × ℝ) × V)}
    (hC : (C : Set ((ℝ × ℝ) × V)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ)
    (h : 𝓓^{n}_{C}((ℝ × ℝ) × V, ℝ)) :
    ContDiff ℝ n (uncurry (Floer.perturbHomotopy H h)) ∧
      IsCylindricalNearEnds J Ks (Floer.perturbHomotopy H h) Jm Jp Hm Hp R u₀ :=
  have hs := h.tsupport_subset.trans hC
  have hn' : (2 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  ⟨contDiff_uncurry_perturbHomotopy hH h.contDiff h.hasCompactSupport hs,
    hcyl.perturbHomotopy (h.contDiff.of_le hn') h.hasCompactSupport hs⟩

end TauCeti.Floer
