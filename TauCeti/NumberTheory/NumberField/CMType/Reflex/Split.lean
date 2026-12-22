/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Order
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import TauCeti.Algebra.Algebra.Subalgebra.Pi
import TauCeti.RingTheory.IntegralClosure.Pi

/-!
# Split selected factors and nonmaximal reflex orders

When the images of the selected embeddings lie in the scalar field `k`, the selected
factor is the full product of copies of `k`. Its integral closure over `𝓞 k` is the
corresponding product of rings of integers. In contrast, the reflex order of
`ℤ + f 𝓞 E` has all coordinates congruent modulo `f`. For `f > 1` and more than one
selected embedding, each coordinate idempotent witnesses strict containment.

The distinction matters when using the tensor image as the integral structure of a
selected factor, as in X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*,
Ann. of Math. **187** (2018), §2.2, p. 546.
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] [Algebra ℚ E] {Φ : CMType E} {k : IntermediateField ℚ ℂ}

/-- Over a field containing the selected images, the selected factor consists of all
tuples with entries in that field. -/
theorem mem_typeFactor_iff_of_forall_mem [Finite Φ]
    (hk : ∀ φ : Φ, ∀ a : E, φ.val a ∈ k) {x : Φ → ℂ} :
    x ∈ Φ.typeFactor k ↔ ∀ φ, x φ ∈ k := by
  constructor
  · rw [AlgHom.mem_range]
    rintro ⟨t, rfl⟩ φ
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simpa only [map_add, Pi.add_apply] using k.add_mem h₁ h₂
    | tmul r a => rw [typeEvaluation_tmul]; exact k.mul_mem r.property (hk φ a)
  · intro hx
    let ι : (Φ → k) →ₐ[k] (Φ → ℂ) :=
      AlgHom.pi fun φ => (Algebra.ofId k ℂ).comp (Pi.evalAlgHom k (fun _ => k) φ)
    have hι (y : Φ → k) (φ : Φ) : ι y φ = (y φ : ℂ) := rfl
    have htop : (Φ.typeFactor k).comap ι = ⊤ := by
      apply Subalgebra.eq_top_of_separatesPoints
      intro φ ψ h
      obtain ⟨a, ha⟩ := Function.ne_iff.mp
        (fun e : (φ.val : E → ℂ) = ψ.val => h (Subtype.ext (RingHom.ext (congrFun e))))
      refine ⟨fun χ => ⟨χ.val a, hk χ a⟩, ?_, fun e => ha (congrArg Subtype.val e)⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.mem_range]
      refine ⟨1 ⊗ₜ a, ?_⟩
      funext χ
      simp [hι]
    have hy : (fun φ => (⟨x φ, hx φ⟩ : k)) ∈ (Φ.typeFactor k).comap ι := by
      rw [htop]
      exact Algebra.mem_top
    -- The comap sends the tuple of subtypes back to its underlying complex tuple.
    exact (Subalgebra.mem_comap _ _ _).mp hy

/-- In a split selected factor the integral closure of the scalar ring of integers
is the product of the rings of integers, in evaluation coordinates. -/
theorem mem_integralClosure_typeFactor_iff_of_forall_mem [Finite Φ]
    (hk : ∀ φ : Φ, ∀ a : E, φ.val a ∈ k) {x : Φ.typeFactor k} :
    x ∈ integralClosure (𝓞 k) (Φ.typeFactor k) ↔
      ∀ φ, ∃ r : 𝓞 k, algebraMap (𝓞 k) ℂ r = x.val φ := by
  rw [mem_integralClosure_iff, ← isIntegral_algHom_iff
    ((Φ.typeFactor k).val.restrictScalars (𝓞 k)) Subtype.val_injective,
    AlgHom.restrictScalars_apply, Subalgebra.val_apply]
  -- The product algebra instance on functions reduces to the dependent Pi instance.
  refine (isIntegral_pi_iff (B := fun _ : Φ => ℂ) (R := 𝓞 k) (x := x.val)).trans ?_
  constructor
  · intro h φ
    have hm := (mem_typeFactor_iff_of_forall_mem hk).mp x.property φ
    exact (IsIntegralClosure.mem_range_algebraMap (𝓞 k) (B := k)
      (isIntegral_trans (R := ℤ) _ (h φ))).mp ⟨⟨_, hm⟩, rfl⟩
  · intro h φ
    obtain ⟨r, hr⟩ := h φ
    simpa only [hr] using
      (isIntegral_algebraMap (R := 𝓞 k) (A := ℂ) (x := r))

open GlobalNumberFields

section Orders

variable {L : Type*} [Field L] [NumberField L] {Ψ : CMType L} {f : ℕ} [NeZero f]

/-- Every pair of coordinates of the reflex order of `ℤ + f 𝓞 L` agrees modulo `f 𝓞 k`
when the two corresponding embeddings take values in `k`. -/
theorem sub_apply_of_mem_reflexOrder_intAddMulOrder {x : Ψ → ℂ}
    (hx : x ∈ Ψ.reflexOrder k (intAddMulOrder L f).toSubalgebra)
    (φ ψ : Ψ) (hφ : ∀ a, φ.val a ∈ k) (hψ : ∀ a, ψ.val a ∈ k) :
    ∃ r : 𝓞 k, x φ - x ψ = f * algebraMap (𝓞 k) ℂ r := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_reflexOrder] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨m, z, rfl⟩ := NumberFieldOrder.mem_intAddMulOrder.mp ha
    have hd : IsIntegral ℤ (φ.val z - ψ.val z) :=
      (z.isIntegral_coe.map φ.val.toIntAlgHom).sub (z.isIntegral_coe.map ψ.val.toIntAlgHom)
    obtain ⟨r, hr⟩ := (IsIntegralClosure.mem_range_algebraMap (𝓞 k) (B := k) hd).mp
      ⟨⟨_, k.sub_mem (hφ z) (hψ z)⟩, rfl⟩
    exact ⟨r, by simp [hr, mul_sub]⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨s, hs⟩ := hz
    refine ⟨r + s, ?_⟩
    simp only [Pi.add_apply, map_add, mul_add, ← hr, ← hs]
    abel
  | smul a y _ hy =>
    obtain ⟨r, hr⟩ := hy
    refine ⟨a * r, ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, hr, Algebra.smul_def, map_mul, mul_left_comm]

/-- A coordinate idempotent distinguishing two embeddings cannot come from the integral
tensor image of `ℤ + f 𝓞 L` for `f > 1`. -/
theorem single_one_notMem_reflexOrder_intAddMulOrder [DecidableEq Ψ]
    (hf : 1 < f) {φ ψ : Ψ} (hne : ψ ≠ φ)
    (hφ : ∀ a, φ.val a ∈ k) (hψ : ∀ a, ψ.val a ∈ k) :
    Pi.single φ (1 : ℂ) ∉ Ψ.reflexOrder k (intAddMulOrder L f).toSubalgebra := by
  intro hx
  obtain ⟨r, hr⟩ := sub_apply_of_mem_reflexOrder_intAddMulOrder hx φ ψ hφ hψ
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero] at hr
  have hu : IsUnit (f : 𝓞 k) := by
    refine isUnit_iff_dvd_one.mpr ⟨r, ?_⟩
    apply (FaithfulSMul.algebraMap_injective (𝓞 k) ℂ)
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
    have hid (χ : Ψ) : (Pi.single φ 1 : Ψ → ℂ) χ = 0 ∨ (Pi.single φ 1 : Ψ → ℂ) χ = 1 := by
      by_cases he : χ = φ
      · simp [he]
      · simp [Pi.single_eq_of_ne he]
    have hm : Pi.single φ (1 : ℂ) ∈ Ψ.typeFactor k := by
      refine (mem_typeFactor_iff_of_forall_mem hk).mpr fun χ => ?_
      rcases hid χ with hχ | hχ <;> simp [hχ]
    apply single_one_notMem_reflexOrder_intAddMulOrder hf hne.symm (hk φ) (hk ψ)
    apply h
    refine Subalgebra.mem_map.mpr ⟨⟨_, hm⟩, ?_, rfl⟩
    refine (mem_integralClosure_typeFactor_iff_of_forall_mem hk).mpr fun χ => ?_
    rcases hid χ with hχ | hχ
    · exact ⟨0, (map_zero _).trans hχ.symm⟩
    · exact ⟨1, (map_one _).trans hχ.symm⟩

end Orders

end TauCeti.CMType
