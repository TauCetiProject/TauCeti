/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CosetExpansion.Places

import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.LocallyConstant.Algebra

/-!
# Schwartz–Bruhat functions on `𝔸_K^ι` as tensors over the places

Let `K` be a number field and `ι` a finite type. This file shows that the Schwartz–Bruhat space
`S(𝔸_K^ι)` (`TauCeti.GlobalNumberFields.adelePiSchwartzBruhat`) is the `ℂ`-span of the tensors
`φ_∞ ⊗ ⊗_{v < ∞} f_v`, with `φ_∞` a Schwartz function on `K_∞^ι` and each `f_v` the indicator of a
compact open box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`
(`TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_eq_span_finprod`); each such tensor lies in
`S(𝔸_K^ι)` (`TauCeti.GlobalNumberFields.adelePiTensor_finprod_mem_adelePiSchwartzBruhat`). For each
such tensor, `f_v` is the indicator of `O_v^ι` for all but finitely many places `v`
(`IsDedekindDomain.FiniteAdeleRing.eventually_pi_localCoset_eq`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.mixedEmbedding Set
open scoped SchwartzMap

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

open scoped Classical in
/-- **Tensors over the places are Schwartz–Bruhat.** For finite ideles `tᵢ`, finite adeles `yᵢ` and
`φ` Schwartz on `K_∞^ι`, the tensor `x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)`, with `f_v` the indicator of the
box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`, lies in `S(𝔸_K^ι)`. -/
theorem adelePiTensor_finprod_mem_adelePiSchwartzBruhat (φ : 𝓢(ι → mixedSpace K, ℂ))
    (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f) :
    (adelePiTensor K φ fun b ↦ ∏ᶠ v,
      ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v) ∈
      adelePiSchwartzBruhat K ι := by
  simp_rw [← prod_indicator_finiteAdelicIdeal_sub_eq_finprod]
  exact adelePiTensor_prod_mem_adelePiSchwartzBruhat φ
    (fun i ↦ OpenAddSubgroup.isLocallyConstant_indicator_sub
      ⟨(finiteAdelicIdeal (toFractionalIdeal (t i))).toAddSubgroup,
        isOpen_finiteAdelicIdeal _⟩ (y i))
    fun i ↦ IsCompact.hasCompactSupport_indicator_sub
      (Units.isCompact_finiteAdelicIdeal (toFractionalIdeal (t i))) 1 (y i)

open scoped Classical in
variable (K ι) in
/-- **`S(𝔸_K^ι)` is spanned by tensors over the places.** The Schwartz–Bruhat space `S(𝔸_K^ι)` is
the `ℂ`-span of the tensors `x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)`, with `φ` Schwartz on `K_∞^ι` and `f_v`
the indicator of the box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`, for finite ideles `tᵢ` and finite
adeles `yᵢ`. -/
theorem adelePiSchwartzBruhat_eq_span_finprod :
    adelePiSchwartzBruhat K ι = Submodule.span ℂ {f | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ))
      (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), f = adelePiTensor K φ fun b ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v} := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · induction hf using adelePiSchwartzBruhat_induction with
    | tensor φ g hg hgc =>
      obtain ⟨t, s, hs⟩ := exists_eq_sum_finprod_indicator_localCoset
        (g := fun b ↦ ∏ i, g i (b i))
        (.finsetProd _ fun i _ ↦ (hg i).comp_continuous (continuous_apply i)) (.fintype_prod hgc)
      have heq : (adelePiTensor K φ fun b ↦ ∏ i, g i (b i)) =
          ∑ y ∈ s, (∏ i, g i (y i)) • adelePiTensor K φ fun b ↦ ∏ᶠ v,
            ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v := by
        ext x
        simp only [adelePiTensor_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hs fun i ↦ (x i).2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]
      exact sum_mem fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ, t, y, rfl⟩)
    | zero => exact zero_mem _
    | add _ _ _ _ hf hg => exact add_mem hf hg
    | smul c _ _ hf => exact Submodule.smul_mem _ c hf
  · rintro _ ⟨φ, t, y, rfl⟩
    exact adelePiTensor_finprod_mem_adelePiSchwartzBruhat φ t y

end TauCeti.GlobalNumberFields
