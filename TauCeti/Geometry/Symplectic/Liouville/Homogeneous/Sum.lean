/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Separation of homogeneous degrees at infinity

A finite sum of functions homogeneous at infinity in distinct real degrees has compact support
exactly when every summand does. On a cylindrical end this separates the terms `r^a hₐ(y)`.
The argument uses only the Euler equations, without assuming a flow or even differentiability.
Where all terms are differentiable, applying `Z - a` eliminates the term of degree `a`.
Every nonzero-degree term is differentiable wherever it is nonzero, so any failure of
separation would persist on an open set where this elimination works.
-/

public section

open Set Filter VectorField
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {F : ℝ → M → ℝ} {s : Finset ℝ} {U : Set M}

private theorem mdiff_of_degree_ne_zero {f : M → ℝ} {a : ℝ} {x : M} (ha : a ≠ 0) (hx : f x ≠ 0)
    (h : mvfderiv I f x (Z x) = a * f x) : MDifferentiableAt I 𝓘(ℝ) f x := by
  by_contra hn
  rw [mvfderiv_zero_of_not_mdifferentiableAt hn, zero_apply] at h
  exact mul_ne_zero ha hx h.symm

private theorem exists_regular_open (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, ∀ a ∈ s, mvfderiv I (F a) x (Z x) = a * F a x) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ a ∈ s, a ≠ 0 → MDifferentiableAt I 𝓘(ℝ) (F a) x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U, Subset.rfl, hU, hne, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨V, hVU, ho, hv, hd⟩ := ih fun x hx b hb ↦ h x hx b (Finset.mem_insert_of_mem hb)
    by_cases ha : a = 0
    · exact ⟨V, hVU, ho, hv, fun x hx b hb hn ↦ hd x hx b
        ((Finset.mem_insert.mp hb).resolve_left (by rwa [ha])) hn⟩
    have der := fun x hx ↦ mdiff_of_degree_ne_zero ha (f := F a) (x := x)
      (h := h x (hVU hx) a (Finset.mem_insert_self ..))
    by_cases hn : ∃ x ∈ V, F a x ≠ 0
    · obtain ⟨x, hx, hn⟩ := hn
      obtain ⟨W, hw, hwopen, hxw⟩ := mem_nhds_iff.mp
        (Filter.Eventually.and (ho.mem_nhds hx) ((der x hx hn).continuousAt.eventually_ne hn))
      refine ⟨W, fun y hy ↦ hVU (hw hy).1, hwopen, ⟨x, hxw⟩, fun y hy b hb hne ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact der y (hw hy).1 (hw hy).2
      exact hd y (hw hy).1 b hb hne
    push Not at hn
    refine ⟨V, hVU, ho, hv, fun x hx b hb hne ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (mdifferentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (ho.mem_nhds hx) fun y hy ↦ hn y hy)
    exact hd x hx b hb hne

/-- Distinct Euler degrees cannot cancel on an open set, even for functions whose manifold
derivative takes its default value zero at points of nondifferentiability. -/
theorem eq_zero_of_sum_eq_zero_of_mvfderiv_eq_mul (hU : IsOpen U)
    (h : ∀ x ∈ U, ∀ a ∈ s, mvfderiv I (F a) x (Z x) = a * F a x)
    (hz : ∀ x ∈ U, ∑ a ∈ s, F a x = 0) :
    ∀ x ∈ U, ∀ a ∈ s, F a x = 0 := by
  induction s using Finset.strongInductionOn generalizing F U with
  | _ s ih =>
    suffices key : ∀ x ∈ U, ∀ a ∈ s, a ≠ 0 → F a x = 0 by
      intro x hx a ha
      by_cases hn : a = 0
      · rw [← Finset.sum_eq_single_of_mem a ha (fun b hb hba ↦ key x hx b hb (hn ▸ hba))]
        exact hz x hx
      exact key x hx a ha hn
    intro x hx a ha hn
    by_contra hf
    have hd := mdiff_of_degree_ne_zero (f := F a) hn hf (h x hx a ha)
    obtain ⟨W, hw, ho, hxw⟩ := mem_nhds_iff.mp
      (Filter.Eventually.and (hU.mem_nhds hx) (hd.continuousAt.eventually_ne hf))
    obtain ⟨V, hv, hvopen, ⟨y, hy⟩, hdV⟩ := exists_regular_open ho ⟨x, hxw⟩
      (fun z hz ↦ h z (hw hz).1)
    have sub : V ⊆ U := fun z hz ↦ (hw (hv hz)).1
    have reg : ∀ z ∈ V, ∀ b ∈ s, MDifferentiableAt I 𝓘(ℝ) (F b) z := by
      intro z hzV b hb
      by_cases hb0 : b = 0
      · have hd' := MDifferentiableAt.sum (t := s.erase b) (f := F) (z := z)
          fun c hc ↦ hdV z hzV c (Finset.mem_of_mem_erase hc)
            (hb0 ▸ Finset.ne_of_mem_erase hc)
        refine hd'.neg.congr_of_eventuallyEq ?_
        filter_upwards [hvopen.mem_nhds hzV] with w hwV
        simp [Finset.sum_apply, Finset.sum_erase_eq_sub hb, hz w (sub hwV)]
      exact hdV z hzV b hb hb0
    -- Apply Z - a on the regular open set to eliminate the chosen degree.
    let G : ℝ → M → ℝ := fun b ↦ (b - a) • F b
    have hg : ∀ z ∈ V, ∑ b ∈ s.erase a, G b z = 0 := by
      intro z hzV
      have he : (fun w ↦ ∑ b ∈ s, F b w) =ᶠ[𝓝 z] 0 :=
        mem_of_superset (hvopen.mem_nhds hzV) fun w hwV ↦ hz w (sub hwV)
      have de := congrArg (fun L : TangentSpace I z →L[ℝ] ℝ ↦ L (Z z)) he.mvfderiv_eq
      rw [mvfderiv_fun_sum (reg z hzV), sum_apply, Finset.sum_congr rfl (h z (sub hzV)),
        mvfderiv_zero, zero_apply] at de
      rw [Finset.sum_erase_eq_sub ha]
      simp only [G, Pi.smul_apply, smul_eq_mul, sub_self, zero_mul, sub_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, de, hz z (sub hzV), mul_zero]
    have zero := ih _ (Finset.erase_ssubset ha) (F := G) hvopen (fun z hzV b hb ↦ by
      simp only [G, mvfderiv_const_smul_field, smul_apply, Pi.smul_apply, smul_eq_mul,
        h z (sub hzV) b (Finset.mem_of_mem_erase hb), mul_left_comm]) hg
    have rest : ∀ b ∈ s, b ≠ a → F b y = 0 := fun b hb hba ↦
      (mul_eq_zero.mp (show (b - a) * F b y = 0 from
        zero y hy b (Finset.mem_erase.mpr ⟨hba, hb⟩))).resolve_left (sub_ne_zero.mpr hba)
    exact (hw (hv hy)).2 ((Finset.sum_eq_single_of_mem a ha rest).symm.trans (hz y (sub hy)))

/-- A finite sum of functions homogeneous at infinity in distinct degrees has compact support
if and only if each summand has compact support. This includes the degree-zero term. -/
theorem hasCompactSupport_sum_iff_of_isHomogeneousAtInfinity [R1Space M]
    (h : ∀ a ∈ s, IsHomogeneousAtInfinity Z a (F a)) :
    HasCompactSupport (∑ a ∈ s, F a) ↔ ∀ a ∈ s, HasCompactSupport (F a) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    EventuallyEq, Finset.sum_apply, Pi.zero_apply, ← eventually_all_finset]
  refine ⟨fun hz ↦ ?_, fun hh ↦ hh.mono fun x hx ↦ Finset.sum_eq_zero hx⟩
  have he : ∀ᶠ x in cocompact M, ∀ a ∈ s, mvfderiv I (F a) x (Z x) = a * F a x :=
    (eventually_all_finset s).mpr fun a ha ↦ isHomogeneousAtInfinity_def.mp (h a ha)
  obtain ⟨K, hk, hall⟩ := hasBasis_cocompact.eventually_iff.mp (he.and hz)
  refine hasBasis_cocompact.eventually_iff.mpr ⟨closure K, hk.closure, ?_⟩
  intro x hx
  exact eq_zero_of_sum_eq_zero_of_mvfderiv_eq_mul (U := (closure K)ᶜ) isClosed_closure.isOpen_compl
    (fun x hx ↦ (hall (fun hu ↦ hx (subset_closure hu))).1)
    (fun x hx ↦ (hall (fun hu ↦ hx (subset_closure hu))).2) x hx

end TauCeti
