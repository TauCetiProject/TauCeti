/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Intrinsic.Closure
import TauCeti.Analysis.Convex.Polyhedron.Rational.MinkowskiWeyl
import TauCeti.Geometry.Toric.Algebraic.Cone.Density

/-!
# Rational points in the relative interior of a polyhedron

For a fixed lattice, a point is rational when some positive natural multiple lies in the lattice.
Every point in a rational polyhedron is a limit of rational points in its relative interior.
This gives rational perturbations that stay feasible even for a polyhedron contained in a
proper affine subspace. The approximation uses the lattice-rational homogenization from
`IsRationalPolyhedron.isLatticeRational_homogenization`.
-/

public section

open Set

namespace TauCeti.IsRationalPolyhedron

open Toric

variable {N V : Type*}

/-- Dividing by the positive height makes its integral multiple the new denominator. -/
private theorem inv_height_smul_mem_nsmulSaturation [AddZeroClass N] [AddCommMonoid V] [Module ℝ V]
    {i : N →+ V} {y : V} {t : ℝ} (ht : 0 < t)
    (hy : (y, t) ∈ (AddMonoidHom.mrange (i.prodMap (Int.castAddHom ℝ))).nsmulSaturation) :
    t⁻¹ • y ∈ (AddMonoidHom.mrange i).nsmulSaturation := by
  obtain ⟨k, hk, ⟨a, l⟩, hkl⟩ := AddSubmonoid.mem_nsmulSaturation.1 hy
  have ha : i a = (k : ℝ) • y := by
    simpa [← Nat.cast_smul_eq_nsmul ℝ] using congrArg Prod.fst hkl
  have hl : (l : ℝ) = (k : ℝ) * t := by
    simpa [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul] using congrArg Prod.snd hkl
  have hlpos : 0 < (l : ℝ) := hl.symm ▸ mul_pos (Nat.cast_pos.2 hk) ht
  lift l to ℕ using (by exact_mod_cast hlpos.le : 0 ≤ l)
  have hl' : (l : ℝ) = (k : ℝ) * t := by exact_mod_cast hl
  refine AddSubmonoid.mem_nsmulSaturation.2 ⟨l, by exact_mod_cast hlpos, a, ?_⟩
  rw [ha, ← Nat.cast_smul_eq_nsmul ℝ, hl']
  simp [smul_smul, ht.ne']

variable [AddCommGroup N]

/-- Every point of a rational polyhedron can be approximated by rational points of the
same polyhedron. -/
theorem closure_inter_nsmulSaturation [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {i : N →+ V} {h : IsIntegralLattice i} {P : Set V} (hP : IsRationalPolyhedron h P) :
    closure (P ∩ (AddMonoidHom.mrange i).nsmulSaturation) = P := by
  have hc := hP.isRationalNormalPolyhedron.convex
  have hs := hP.isRationalNormalPolyhedron.isClosed
  refine (closure_minimal inter_subset_left hs).antisymm ?_
  intro x hx
  let C := (P.homogenization : Set (V × ℝ))
  let D := ((AddMonoidHom.mrange (i.prodMap (Int.castAddHom ℝ))).nsmulSaturation :
    Set (V × ℝ))
  let U := {z : V × ℝ | 0 < z.2}
  let f := fun z : V × ℝ => z.2⁻¹ • z.1
  have hxC : (x, (1 : ℝ)) ∈ C := mem_homogenization_one hx
  have hxD : (x, (1 : ℝ)) ∈ closure (C ∩ D) :=
    hP.isLatticeRational_homogenization.subset_closure_inter_nsmulSaturation hxC
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hf : ContinuousAt f (x, (1 : ℝ)) :=
    (continuous_snd.continuousAt.inv₀ one_ne_zero).smul continuous_fst.continuousAt
  have hxf : f (x, 1) = x := by simp [f]
  rw [← hxf]
  have hxU : (x, (1 : ℝ)) ∈ U := by simp [U]
  refine hf.continuousWithinAt.mem_closure (s := U ∩ (C ∩ D))
    (hU.inter_closure ⟨hxU, hxD⟩) ?_
  rintro ⟨y, t⟩ ⟨ht, hyC, hyD⟩
  exact ⟨(hc.mem_homogenization_pos_iff hs ht).1 hyC, inv_height_smul_mem_nsmulSaturation ht hyD⟩

/-- Rational points in the relative interior of a rational polyhedron are dense in the
whole polyhedron, including its boundary. -/
theorem closure_intrinsicInterior_inter_nsmulSaturation [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {i : N →+ V} {h : IsIntegralLattice i} {P : Set V} (hP : IsRationalPolyhedron h P) :
    closure (intrinsicInterior ℝ P ∩ (AddMonoidHom.mrange i).nsmulSaturation) = P := by
  let : FiniteDimensional ℝ V := h.finiteDimensional
  have hc := hP.isRationalNormalPolyhedron.convex
  have hs := hP.isRationalNormalPolyhedron.isClosed
  let R := ((AddMonoidHom.mrange i).nsmulSaturation : Set V)
  refine (closure_minimal (inter_subset_left.trans intrinsicInterior_subset) hs).antisymm ?_
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact empty_subset _
  have hDense : intrinsicInterior ℝ P ⊆ closure (intrinsicInterior ℝ P ∩ R) := by
    intro x hx
    obtain ⟨U, hU, hxU, hsub⟩ := mem_nhdsWithin.mp (intrinsicInterior_mem_nhdsWithin_affineSpan hx)
    have hxR : x ∈ closure (P ∩ R) := by
      rw [hP.closure_inter_nsmulSaturation]
      exact intrinsicInterior_subset hx
    refine closure_mono (s := U ∩ (P ∩ R)) ?_ (hU.inter_closure ⟨hxU, hxR⟩)
    rintro y ⟨hyU, hyP, hyR⟩
    exact ⟨hsub ⟨hyU, subset_affineSpan ℝ P hyP⟩, hyR⟩
  exact (hc.subset_closure_intrinsicInterior (hc.intrinsicInterior_nonempty.2 hne)).trans
    (closure_minimal hDense isClosed_closure)

end TauCeti.IsRationalPolyhedron
