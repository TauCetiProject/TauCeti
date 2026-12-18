/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis.Weights
public import TauCeti.LinearAlgebra.Determinant.InvariantSum
import Mathlib.Analysis.Real.Sqrt

/-!
# Determinants of positive diagonal actions

In the volume comparison, the determinant on each invariant subspace is
positive and factors into determinants on the contracting and expanding parts.
Suppose the action fixes `T ≤ S` pointwise. For a weight `r ≠ 1`, determinant
one on the sum of `T` and the part of `S` of weight `r` forces that part to vanish.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5, pp. 372–376,
  and Propositions 8.2–8.3, pp. 377–380, for the transverse comparison. See
  Lemmas 10.1–10.2, pp. 386–387, for the determinant argument.
-/

public section

open Module LinearMap

namespace Module.End.DiagonalBasis

variable {K V ι : Type*} [Field K] [LinearOrder K]
  [AddCommGroup V] [Module K V] [Finite ι]
  {F : Module.End K V} {D : Submodule K V} (C : DiagonalBasis F ι)

omit [LinearOrder K] in
private theorem det_eq_mul_of_parts (hd : ∀ x ∈ D, F x ∈ D)
    (p q : K → Prop) (hi : ∀ i, p (C.scale i) → ¬q (C.scale i))
    (hs : ∀ i, p (C.scale i) ∨ q (C.scale i)) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (C.part_invariant hd p)) *
        LinearMap.det (F.restrict (C.part_invariant hd q)) := by
  have := C.finiteDimensional
  exact det_restrict_eq_mul _ _ hd (C.disjoint_part D hi) (C.part_sup_part hd hs)

/-- The determinant is the product of the determinants on the contracting
and expanding parts. The action fixes the remaining part pointwise. -/
theorem det_restrict_eq_mul_part (hd : ∀ x ∈ D, F x ∈ D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict (C.part_invariant hd (· < 1))) *
        LinearMap.det (F.restrict (C.part_invariant hd (1 < ·))) := by
  let W := C.part D (1 ≤ ·)
  have hw : ∀ x ∈ W, F x ∈ W := C.part_invariant hd _
  have he : C.part W (1 < ·) = C.part D (1 < ·) := by
    ext x
    simp only [W, C.mem_part]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
      ⟨⟨h.1, fun i hi ↦ h.2 i (fun ht ↦ hi ht.le)⟩, h.2⟩⟩
  have hf : F.restrict (C.part_invariant hw (· ≤ 1)) = 1 := by
    refine LinearMap.ext fun x ↦ C.subtype_ext fun i ↦ ?_
    have hx := C.mem_part.mp x.property
    simp only [coe_restrict_apply, one_apply_eq_self]
    rw [C.diagonal]
    rcases lt_trichotomy (C.scale i) 1 with h | h | h
    · rw [(C.mem_part.mp hx.1).2 i h.not_ge, mul_zero]
    · rw [h, one_mul]
    · rw [hx.2 i h.not_ge, mul_zero]
  rw [C.det_eq_mul_of_parts hd (· < 1) (1 ≤ ·) (fun _ h ↦ h.not_ge) (fun _ ↦ lt_or_ge _ _),
    C.det_eq_mul_of_parts hw (· ≤ 1) (1 < ·) (fun _ h ↦ h.not_gt) (fun _ ↦ le_or_gt _ _),
    hf, map_one, one_mul, det_restrict_congr _ (C.part_invariant hd (1 < ·)) he]

end Module.End.DiagonalBasis

namespace Module.End.PositiveEigenbasis

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Finite ι]
  {F : Module.End ℝ V} {D : Submodule ℝ V} (C : PositiveEigenbasis F ι)

include C in
private theorem det_nonneg (hd : ∀ x ∈ D, F x ∈ D) :
    0 ≤ LinearMap.det (F.restrict hd) := by
  let f : Module.End ℝ V := C.e.symm.toLinearMap.comp
    (LinearMap.pi fun i ↦ Real.sqrt (C.scale i) •
      (LinearMap.proj i).comp C.e.toLinearMap)
  have hf (x : V) (i : ι) : C.e (f x) i = Real.sqrt (C.scale i) * C.e x i := by
    simp [f]
  have hm : D ≤ D.comap f := by
    apply C.le_of_weight_vectors hd
    intro r x hx hz
    have he := C.apply_eq_smul_of_diagonal (a := Real.sqrt) hf hz
    rw [Submodule.mem_comap, he]
    exact D.smul_mem _ hx
  have h : ∀ x ∈ D, f x ∈ D := fun _ hx ↦ hm hx
  have he : F.restrict hd = f.restrict h * f.restrict h := by
    refine LinearMap.ext fun x ↦ C.subtype_ext fun i ↦ ?_
    simp only [mul_apply_eq_comp, coe_restrict_apply]
    rw [C.diagonal, hf, hf, ← mul_assoc, Real.mul_self_sqrt (C.scale_pos i).le]
  rw [he, map_mul]
  exact mul_self_nonneg _

include C in
/-- Positive weights give a positive determinant on each invariant subspace. -/
theorem det_restrict_pos (hd : ∀ x ∈ D, F x ∈ D) : 0 < LinearMap.det (F.restrict hd) := by
  have := C.finiteDimensional
  have hi : Function.Injective (F.restrict hd) := by
    intro x y h
    have he : F (x : V) = F (y : V) := congrArg Subtype.val h
    apply C.subtype_ext
    intro i
    apply mul_left_cancel₀ (C.scale_pos i).ne'
    rw [← C.diagonal, ← C.diagonal, he]
  exact lt_of_le_of_ne (C.det_nonneg hd) fun h ↦
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h.symm) (LinearMap.ker_eq_bot.mpr hi)

end Module.End.PositiveEigenbasis

namespace Module.End.PositiveEigenbasis

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
  {A : End ℝ E} (C : PositiveEigenbasis A ι) {S T : Submodule ℝ E} {r : ℝ}

variable (ht : T ≤ S) (hf : ∀ v ∈ T, A v = v) (hr : r ≠ 1)

include ht hf hr

/-- Suppose `A` fixes `T ≤ S` pointwise.
If its determinant on `T ⊔ C.part S (· = r)` is one for a weight
`r ≠ 1`, the part of weight `r` in `S` is zero. -/
theorem part_eq_bot_of_det_restrict_eq_one
    (hs : ∀ v ∈ S, A v ∈ S)
    (hd : ∀ v ∈ T ⊔ C.part S (· = r), A v ∈ T ⊔ C.part S (· = r))
    (he : LinearMap.det (A.restrict hd) = 1) :
    C.part S (· = r) = ⊥ := by
  have := C.finiteDimensional
  have hat : ∀ v ∈ T, A v ∈ T := fun v hv ↦ (hf v hv).symm ▸ hv
  have ht' : A.restrict hat = 1 := LinearMap.ext fun v ↦ Subtype.ext (hf _ v.property)
  have hb := C.part_invariant hs (· = r)
  have hb' : A.restrict hb = r • (1 : End ℝ (C.part S (· = r))) :=
    LinearMap.ext fun v ↦
      Subtype.ext (C.apply_eq_smul_of_coord_eq_zero (C.mem_part.mp v.property).2)
  rw [det_restrict_eq_mul hat hb hd (C.disjoint_part_eq ht hf hr) rfl, ht', hb',
    LinearMap.det_smul, map_one, map_one, one_mul, mul_one] at he
  by_contra hne
  have : Nontrivial (C.part S (· = r)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hrp := C.pos_of_part_ne_bot hne
  exact hr ((pow_eq_one_iff_of_nonneg hrp.le finrank_pos.ne').mp he)

end Module.End.PositiveEigenbasis
