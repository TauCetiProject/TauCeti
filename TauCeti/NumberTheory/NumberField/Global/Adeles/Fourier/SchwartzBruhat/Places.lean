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
`S(𝔸_K^ι)` (`TauCeti.GlobalNumberFields.adelePiTensor_localCoset_mem_adelePiSchwartzBruhat`).
For each such tensor, `f_v` is the indicator of `O_v^ι` for all but finitely many places `v`
(`IsDedekindDomain.FiniteAdeleRing.eventually_pi_localCoset_eq`).

Conversely, for any `f_v : K_v^ι → ℂ` locally constant with compact support, with
`f_v = 1_{O_v^ι}` for all but finitely many `v`, the tensor `φ_∞ ⊗ ⊗_{v < ∞} f_v` lies in
`S(𝔸_K^ι)` (`TauCeti.GlobalNumberFields.adelePiTensor_finprod_mem_adelePiSchwartzBruhat`; for
`S(𝔸_K)`, `TauCeti.GlobalNumberFields.adeleTensor_finprod_mem_adeleSchwartzBruhat`). So `S(𝔸_K^ι)`
is exactly the span of these restricted tensors
(`TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_eq_span_finprod_isLocallyConstant`; for `S(𝔸_K)`,
`TauCeti.GlobalNumberFields.adeleSchwartzBruhat_eq_span_finprod_isLocallyConstant`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section
noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  NumberField.mixedEmbedding Set
open scoped SchwartzMap

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

open scoped Classical in
/-- **Tensors over the places are Schwartz–Bruhat.** For finite ideles `tᵢ`, finite adeles `yᵢ` and
`φ` Schwartz on `K_∞^ι`, the tensor `x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)`, with `f_v` the indicator of the
box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`, lies in `S(𝔸_K^ι)`. -/
theorem adelePiTensor_localCoset_mem_adelePiSchwartzBruhat (φ : 𝓢(ι → mixedSpace K, ℂ))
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
    exact adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y

/-! ### Restricted tensors of local test functions -/

open scoped Classical in
/-- **Restricted tensors are Schwartz–Bruhat on `𝔸_K`.** If `f_v : K_v → ℂ` is locally constant
with compact support for every finite place `v` and `f_v = 1_{O_v}` for all but finitely many
`v`, then `x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)` lies in `S(𝔸_K)` for every Schwartz function `φ` on
`K_∞`. -/
theorem adeleTensor_finprod_mem_adeleSchwartzBruhat (φ : 𝓢(mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ v, IsLocallyConstant (f v)) (hfc : ∀ v, HasCompactSupport (f v))
    (hfO : ∀ᶠ v in cofinite,
      f v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1) :
    adeleTensor K φ (fun x : 𝔸f ↦ ∏ᶠ v, f v (x v)) ∈ adeleSchwartzBruhat K :=
  -- `𝔸f` is by definition the restricted product `Πʳ v, [K_v, O_v]`, with the same coordinates.
  adeleTensor_mem_adeleSchwartzBruhat φ (RestrictedProduct.isLocallyConstant_finprod hf hfO)
    (RestrictedProduct.hasCompactSupport_finprod hfc
      (.of_forall fun v ↦ Valued.isClosed_valuationSubring (v.adicCompletion K)) hfO)

open scoped Classical in
variable (K) in
/-- **`S(𝔸_K)` is the span of the restricted tensors.** The Schwartz–Bruhat space `S(𝔸_K)` is the
`ℂ`-span of the tensors `x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)`, with `φ` Schwartz on `K_∞` and
`f_v : K_v → ℂ` locally constant with compact support, equal to `1_{O_v}` for all but finitely many
places `v`. -/
theorem adeleSchwartzBruhat_eq_span_finprod_isLocallyConstant :
    adeleSchwartzBruhat K = Submodule.span ℂ {F | ∃ (φ : 𝓢(mixedSpace K, ℂ))
      (f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ),
      (∀ v, IsLocallyConstant (f v)) ∧ (∀ v, HasCompactSupport (f v)) ∧
      (∀ᶠ v in cofinite,
        f v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1) ∧
      F = adeleTensor K φ fun x ↦ ∏ᶠ v, f v (x v)} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [adeleSchwartzBruhat_eq_span (K := K), Submodule.span_le]
    rintro _ ⟨φ, g, hg, hgc, rfl⟩
    obtain ⟨t, s, hs⟩ := exists_eq_sum_indicator_finiteAdelicIdeal hg hgc
    -- `g` is a combination of indicators of cosets `y + t Ô`, which factor over the places
    have heq : adeleTensor K φ g = ∑ y ∈ s,
        g y • adeleTensor K φ fun x ↦ ∏ᶠ v, (localCoset t y v).indicator 1 (x v) := by
      ext x
      simp only [adeleTensor_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hs x.2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← indicator_finiteAdelicIdeal_sub_eq_finprod]
      simp only [indicator_apply, Pi.one_apply]
      split_ifs <;> ring
    rw [heq]
    exact sum_mem fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨φ, fun v ↦ (localCoset t y v).indicator 1,
        fun v ↦ ((LocallyConstant.const _ (1 : ℂ)).indicator
          ⟨isClosed_localCoset t y v, isOpen_localCoset t y v⟩).isLocallyConstant,
        fun v ↦ .intro (isCompact_localCoset t y v) fun _ hx ↦ indicator_of_notMem hx _,
        (eventually_localCoset_eq t y).mono fun v hv ↦ by simp only [hv], rfl⟩)
  · rintro _ ⟨φ, f, hf, hfc, hfO, rfl⟩
    exact adeleTensor_finprod_mem_adeleSchwartzBruhat φ hf hfc hfO

open scoped Classical in
/-- **Restricted tensors are Schwartz–Bruhat on `𝔸_K^ι`.** If `f_v : K_v^ι → ℂ` is locally
constant with compact support for every finite place `v` and `f_v = 1_{O_v^ι}` for all but
finitely many `v`, then `x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)` lies in `S(𝔸_K^ι)` for every Schwartz
function `φ` on `K_∞^ι`. -/
theorem adelePiTensor_finprod_mem_adelePiSchwartzBruhat (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ v, IsLocallyConstant (f v)) (hfc : ∀ v, HasCompactSupport (f v))
    (hfO : ∀ᶠ v in cofinite, f v = ((univ : Set ι).pi fun _ ↦
      (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    adelePiTensor K φ (fun b ↦ ∏ᶠ v, f v fun i ↦ b i v) ∈ adelePiSchwartzBruhat K ι :=
  adelePiTensor_mem_adelePiSchwartzBruhat φ (isLocallyConstant_pi_finprod hf hfO)
    (hasCompactSupport_pi_finprod hfc hfO)

open scoped Classical in
variable (K ι) in
/-- **`S(𝔸_K^ι)` is the span of the restricted tensors.** The Schwartz–Bruhat space `S(𝔸_K^ι)` is
the `ℂ`-span of the tensors `x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)`, with `φ` Schwartz on `K_∞^ι` and
`f_v : K_v^ι → ℂ` locally constant with compact support, equal to `1_{O_v^ι}` for all but finitely
many places `v`. -/
theorem adelePiSchwartzBruhat_eq_span_finprod_isLocallyConstant :
    adelePiSchwartzBruhat K ι = Submodule.span ℂ {F | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ))
      (f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ),
      (∀ v, IsLocallyConstant (f v)) ∧ (∀ v, HasCompactSupport (f v)) ∧
      (∀ᶠ v in cofinite, f v = ((univ : Set ι).pi fun _ ↦
        (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) ∧
      F = adelePiTensor K φ fun b ↦ ∏ᶠ v, f v fun i ↦ b i v} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [adelePiSchwartzBruhat_eq_span_finprod K ι]
    refine Submodule.span_mono ?_
    rintro _ ⟨φ, t, y, rfl⟩
    refine ⟨φ, _, isLocallyConstant_indicator_pi_localCoset t y,
      fun v ↦ hasCompactSupport_indicator_pi_localCoset t y v,
      (eventually_pi_localCoset_eq t y).mono fun v hv ↦ by rw [hv], rfl⟩
  · rintro _ ⟨φ, f, hf, hfc, hfO, rfl⟩
    exact adelePiTensor_finprod_mem_adelePiSchwartzBruhat φ hf hfc hfO

end TauCeti.GlobalNumberFields
