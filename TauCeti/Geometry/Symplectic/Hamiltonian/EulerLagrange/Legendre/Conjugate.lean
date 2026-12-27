/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Legendre.Smooth
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Legendre.Image
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Hamiltonians on Legendre images and convex conjugates

For a differentiable velocity-convex Lagrangian, a momentum is admissible precisely when
the supremum defining the velocity conjugate is attained. The Hamiltonian on the image
is the value of that maximum. When the energy already descends, it suffices to have one
differentiable lift of the chosen momentum. The density can have corners elsewhere.

The comparison with `TauCeti.legendreTransformOn` only uses descent of the energy. It holds
even for a nonconvex Lagrangian, where the stationary value need not be a supremum.
-/

public section

open Set Function

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : E × E → ℝ} {q v : E} {p : StrongDual ℝ E}

/-- If the density is convex in the velocity and differentiable at `v`, the momentum
equation at `v` holds exactly when `v` maximizes the momentum pairing minus the density. -/
theorem linearLegendreMap_snd_eq_iff_isMaxOn
    (hc : ConvexOn ℝ univ fun w ↦ L (q, w))
    (hd : DifferentiableAt ℝ (fun w ↦ L (q, w)) v) :
    (linearLegendreMap L (q, v)).2 = p ↔ IsMaxOn (fun w ↦ p w - L (q, w)) univ v := by
  rw [linearLegendreMap_snd]
  constructor
  · intro he
    refine isMaxOn_univ_iff.mpr fun w ↦ ?_
    have h := hc.add_le_of_hasFDerivWithinAt (mem_univ v) (mem_univ w)
      hd.hasFDerivAt.hasFDerivWithinAt
    dsimp only at he
    rw [he, map_sub] at h
    linarith
  · intro hm
    have h := (hm.isLocalMax Filter.univ_mem).hasFDerivAt_eq_zero
      (p.hasFDerivAt.sub hd.hasFDerivAt)
    exact (sub_eq_zero.mp h).symm

/-- For a density convex and differentiable in the velocity, a momentum lies in the
primary constraint set exactly when its velocity conjugate is attained. -/
theorem mem_range_linearLegendreMap_iff_exists_isMaxOn
    (hc : ConvexOn ℝ univ fun w ↦ L (q, w))
    (hd : Differentiable ℝ fun w ↦ L (q, w)) :
    (q, p) ∈ range (linearLegendreMap L) ↔ ∃ v, IsMaxOn (fun w ↦ p w - L (q, w)) univ v := by
  constructor
  · rintro ⟨⟨r, v⟩, he⟩
    have hr : r = q := by simpa using congrArg Prod.fst he
    subst r
    exact ⟨v, (linearLegendreMap_snd_eq_iff_isMaxOn hc (hd v)).mp (congrArg Prod.snd he)⟩
  · rintro ⟨v, hv⟩
    exact ⟨(q, v), Prod.ext (linearLegendreMap_fst ..)
      ((linearLegendreMap_snd_eq_iff_isMaxOn hc (hd v)).mpr hv)⟩

/-- A Lagrangian convex and differentiable in the velocity has a single-valued Hamiltonian
on its Legendre image. Strict convexity is unnecessary. -/
theorem linearLagrangianEnergy_factorsThrough_of_convexOn
    (hc : ∀ q, ConvexOn ℝ univ fun w ↦ L (q, w))
    (hd : ∀ q, Differentiable ℝ fun w ↦ L (q, w)) :
    FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L) := by
  rintro ⟨q, u⟩ ⟨r, v⟩ h
  have hq : q = r := by simpa using congrArg Prod.fst h
  subst r
  have hu := (linearLegendreMap_snd_eq_iff_isMaxOn (hc q) (hd q u)).mp
    (congrArg Prod.snd h)
  have hv := (linearLegendreMap_snd_eq_iff_isMaxOn (hc q) (hd q v)).mp rfl
  rw [linearLagrangianEnergy_apply, linearLagrangianEnergy_apply, h]
  exact le_antisymm (isMaxOn_univ_iff.mp hv u) (isMaxOn_univ_iff.mp hu v)

/-- The inverse chosen in the slope-based Legendre transform has the same energy as any
other lift if the energy descends. This does not require convexity. -/
theorem legendreImageHamiltonian_eq_legendreTransformOn
    (h : FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (z : range (linearLegendreMap L)) :
    legendreImageHamiltonian h z =
      legendreTransformOn (fun v ↦ L (z.val.1, v)) univ z.val.2 := by
  let η := fun v ↦ L (z.val.1, v)
  have hm : ∃ v ∈ univ, fderiv ℝ η v = z.val.2 := by
    obtain ⟨⟨q, v⟩, hv⟩ := z.property
    refine ⟨v, mem_univ _, ?_⟩
    unfold η
    rw [← hv, linearLegendreMap_fst, linearLegendreMap_snd]
  let w := fun _ : E × StrongDual ℝ E ↦ invFunOn (fderiv ℝ η) univ z.val.2
  have hw : linearLegendreMap L (z.val.1, w z) = z.val := by
    refine Prod.ext (linearLegendreMap_fst ..) ?_
    rw [linearLegendreMap_snd]
    exact (invFunOn_pos hm).2
  rw [legendreImageHamiltonian_eq_legendreHamiltonian h z (w := w) hw,
    legendreHamiltonian_apply, legendreTransformOn_def]

/-- For a velocity-convex density, a single differentiable lift of the chosen momentum
suffices to identify the descended energy with the Legendre–Fenchel conjugate.
Other velocities at the same configuration need not be differentiability points. -/
theorem legendreImageHamiltonian_eq_fenchelConjugate
    (h : FactorsThrough (linearLagrangianEnergy L) (linearLegendreMap L))
    (z : range (linearLegendreMap L))
    (hc : ConvexOn ℝ univ fun w ↦ L (z.val.1, w))
    (hd : ∃ v, linearLegendreMap L (z.val.1, v) = z.val ∧
      DifferentiableAt ℝ (fun w ↦ L (z.val.1, w)) v) :
    (legendreImageHamiltonian h z : EReal) =
      fenchelConjugate (topDualPairing ℝ E).flip (fun v ↦ (L (z.val.1, v) : EReal)) z.val.2 := by
  obtain ⟨v, hv, hdv⟩ := hd
  have hm := (linearLegendreMap_snd_eq_iff_isMaxOn hc hdv).mp (congrArg Prod.snd hv)
  rw [legendreImageHamiltonian_eq_legendreHamiltonian h z (w := fun _ ↦ v) hv,
    legendreHamiltonian_apply]
  refine le_antisymm ?_ (fenchelConjugate_le (topDualPairing ℝ E).flip fun w ↦ ?_)
  · simpa using sub_le_fenchelConjugate (topDualPairing ℝ E).flip
      (fun w ↦ (L (z.val.1, w) : EReal)) v z.val.2
  · exact_mod_cast isMaxOn_univ_iff.mp hm w

end TauCeti
