/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Order
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder

/-!
# Split selected factors and nonmaximal reflex orders

We prove that two coordinates of the reflex order of `ℤ + f 𝓞 L` agree modulo
`f 𝓞 k'` in any field `k'` containing the scalar field `k` and both embedding images.
For `f > 1` and at least two selected embeddings, this excludes each coordinate
idempotent from the reflex order.

When all selected images lie in `k`, these idempotents witness strict containment
in the integral closure. We use the coordinate descriptions of the selected factor
and its integral closure from `TauCeti.NumberTheory.NumberField.CMType.Reflex.SelectedFactor`,
given by `TauCeti.CMType.mem_typeFactor_iff_of_forall_mem` and
`TauCeti.CMType.mem_integralClosure_typeFactor_iff_of_forall_mem`.

The distinction matters when using the tensor image as the integral structure of a
selected factor, as in X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*,
Ann. of Math. **187** (2018), §2.2, p. 546.
-/

public section

open NumberField

namespace TauCeti.CMType

variable {k : IntermediateField ℚ ℂ}

open GlobalNumberFields

section Orders

variable {L : Type*} [Field L] [NumberField L] {Ψ : CMType L} {f : ℕ} [NeZero f]

/-- Two coordinates of the reflex order of `ℤ + f 𝓞 L` agree modulo `f 𝓞 k'` in any
field `k'` containing the scalar field and the images of both embeddings. -/
theorem exists_apply_sub_apply_eq_mul_of_mem_reflexOrder_intAddMulOrder {x : Ψ → ℂ}
    (hx : x ∈ Ψ.reflexOrder k (intAddMulOrder L f).toSubalgebra)
    {k' : IntermediateField ℚ ℂ} (hle : k ≤ k') (φ ψ : Ψ)
    (hφ : ∀ a, φ.val a ∈ k') (hψ : ∀ a, ψ.val a ∈ k') :
    ∃ r : 𝓞 k', x φ - x ψ = f * algebraMap (𝓞 k') ℂ r := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_reflexOrder] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨m, z, rfl⟩ := NumberFieldOrder.mem_intAddMulOrder.mp ha
    let u := RingOfIntegers.mapRingHom (φ.val.codRestrict k' hφ) z
    let v := RingOfIntegers.mapRingHom (ψ.val.codRestrict k' hψ) z
    -- The tower map to ℂ projects the integer to k' and then takes its value.
    -- This last projection also removes the codomain restriction on each embedding.
    have hu : algebraMap (𝓞 k') ℂ u = φ.val z := by
      exact congrArg Subtype.val (RingOfIntegers.mapRingHom_apply (φ.val.codRestrict k' hφ) z)
    have hv : algebraMap (𝓞 k') ℂ v = ψ.val z := by
      exact congrArg Subtype.val (RingOfIntegers.mapRingHom_apply (ψ.val.codRestrict k' hψ) z)
    exact ⟨u - v, by simp [hu, hv, mul_sub]⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨s, hs⟩ := hz
    refine ⟨r + s, ?_⟩
    simp only [Pi.add_apply, map_add, mul_add, ← hr, ← hs]
    abel
  | smul a y _ hy =>
    obtain ⟨r, hr⟩ := hy
    let b := RingOfIntegers.mapRingHom (IntermediateField.inclusion hle).toRingHom a
    -- Projecting the inclusion to ℂ recovers the original scalar.
    have hb : algebraMap (𝓞 k') ℂ b = algebraMap (𝓞 k) ℂ a := by
      exact congrArg Subtype.val
        (RingOfIntegers.mapRingHom_apply (IntermediateField.inclusion hle).toRingHom a)
    refine ⟨b * r, ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, hr, Algebra.smul_def, map_mul, hb,
      mul_left_comm]

/-- A coordinate idempotent distinguishing two embeddings cannot come from the integral
tensor image of `ℤ + f 𝓞 L` for `f > 1`. -/
theorem single_one_notMem_reflexOrder_intAddMulOrder [DecidableEq Ψ]
    (hf : 1 < f) {φ ψ : Ψ} (hne : ψ ≠ φ) :
    Pi.single φ (1 : ℂ) ∉ Ψ.reflexOrder k (intAddMulOrder L f).toSubalgebra := by
  intro hx
  obtain ⟨r, hr⟩ := exists_apply_sub_apply_eq_mul_of_mem_reflexOrder_intAddMulOrder
    hx le_top φ ψ
    (fun _ => IntermediateField.mem_top) (fun _ => IntermediateField.mem_top)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero] at hr
  have hu : IsUnit (f : 𝓞 (⊤ : IntermediateField ℚ ℂ)) := by
    refine isUnit_iff_dvd_one.mpr ⟨r, ?_⟩
    apply (FaithfulSMul.algebraMap_injective (𝓞 (⊤ : IntermediateField ℚ ℂ)) ℂ)
    simpa only [map_one, map_mul, map_natCast] using hr
  exact hf.ne' (isUnit_natCast_iff_eq_one.mp hu)

/-- For at least two selected embeddings, over a field containing their images,
the reflex order of `ℤ + f 𝓞 L` for `f > 1` is strictly smaller than the integral
closure of `𝓞 k` in the selected factor. Both are compared in evaluation coordinates. -/
theorem reflexOrder_intAddMulOrder_lt_integralClosure [Nontrivial Ψ]
    (hf : 1 < f) (hk : ∀ φ : Ψ, ∀ a, φ.val a ∈ k) :
    Ψ.reflexOrder k (intAddMulOrder L f).toSubalgebra <
      (integralClosure (𝓞 k) (Ψ.typeFactor k)).map
        ((Ψ.typeFactor k).val.restrictScalars (𝓞 k)) := by
  classical
  refine lt_of_le_not_ge (fun x hx => ?_) (fun h => ?_)
  · let y : Ψ.typeFactor k :=
      ⟨x, Ψ.reflexOrder_le_typeFactor k (intAddMulOrder L f).toSubalgebra hx⟩
    refine Subalgebra.mem_map.mpr ⟨y, ?_, rfl⟩
    rw [mem_integralClosure_iff, ← isIntegral_algHom_iff
      ((Ψ.typeFactor k).val.restrictScalars (𝓞 k)) Subtype.val_injective]
    exact Ψ.isIntegral_of_mem_reflexOrder k hx
  · obtain ⟨φ, ψ, hne⟩ := exists_pair_ne Ψ
    have hm : Pi.single φ (1 : ℂ) ∈ Ψ.typeFactor k := by
      refine (mem_typeFactor_iff_of_forall_mem hk).mpr fun χ => ?_
      simp [Pi.single_apply, ite_mem]
    apply single_one_notMem_reflexOrder_intAddMulOrder hf hne.symm
    apply h
    refine Subalgebra.mem_map.mpr ⟨⟨_, hm⟩, ?_, rfl⟩
    refine (mem_integralClosure_typeFactor_iff_of_forall_mem hk).mpr fun χ =>
      ⟨(Pi.single φ 1 : Ψ → 𝓞 k) χ, ?_⟩
    exact (Pi.apply_single (fun _ => algebraMap (𝓞 k) ℂ) (fun _ => map_zero _) φ 1 χ).trans
      (by rw [map_one])

end Orders

end TauCeti.CMType
