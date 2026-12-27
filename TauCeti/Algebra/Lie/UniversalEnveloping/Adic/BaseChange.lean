/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Coefficients
public import TauCeti.RingTheory.AdicCompletion.BaseChangeCoord

/-!
# PBW series in the completed enveloping algebra with `π` inverted

Let `R` be `I`-adically complete, `L` an `R`-Lie algebra with a basis `b` indexed by a linearly
ordered type `ι`, and `K` an `R`-algebra. Write `Û(L) = I.envelopingAdicCompletion L` for the
integral completed enveloping algebra. Its base change `Û(L)_K = K ⊗[R] Û(L)` is a `K`-algebra;
for a complete discrete valuation ring `R` with uniformiser `π`, fraction field `K` and
`I = (π)` it is the `π`-adically completed enveloping algebra `Û(L)_K` of Ardakov and Wadsley,
whose unit ball is the image of `Û(L)`.

* `Module.Basis.envelopingAdicBaseChangeCoeff b I K α` is the `α`-th PBW coefficient on
  `K ⊗[R] Û(L)`, the base change of `Module.Basis.envelopingAdicCoeff`.
* If `K` is a localization of `R` at non-zero-divisors,
  `Module.Basis.envelopingAdicBaseChangeCoeffEquiv` identifies `K ⊗[R] Û(L)` with the families of
  PBW coefficients in `I.localizedRestrictedFamilies K (ι →₀ ℕ)`, the families with a common
  denominator whose numerators tend to zero `I`-adically.
* Over the integers `R` of a nonarchimedean field `K` and `I = (ϖ)` with `0 < ‖ϖ‖ < 1`, the PBW
  coefficients `c α ∈ K` of an element of `K ⊗[R] Û(L)` tend to zero, every family tending to zero
  occurs, and the coefficients determine the element
  (`Module.Basis.tendsto_envelopingAdicBaseChangeCoeff`,
  `Module.Basis.exists_envelopingAdicBaseChangeCoeff_eq_of_tendsto`,
  `Module.Basis.envelopingAdicBaseChangeCompletion_ext_elem_of_integers`). The image of `Û(L)`,
  which embeds by `Ideal.one_tmul_envelopingAdicCompletion_injective`, consists of the elements
  whose coefficients have norm at most one
  (`Module.Basis.exists_one_tmul_envelopingAdicCompletion_eq_iff_forall_norm_le_one`), and the norm
  whose unit ball is this image is the supremum `sup_α ‖c α‖` of the coefficients
  (`Module.Basis.latticeGauge_envelopingAdicBaseChange`). For this norm, every element is uniquely
  a convergent PBW series `∑ α, c α • u^α`: it is the limit of the partial sums of the series with
  its coefficients, and of no other such series
  (`Module.Basis.tendsto_latticeGauge_sub_sum_envelopingAdicBaseChangeCoeff_smul`,
  `Module.Basis.envelopingAdicBaseChangeCoeff_eq_of_tendsto_latticeGauge_sub_sum_smul`).
* For a flat `R`-algebra `K`, the base change `K ⊗[R] U(L) → K ⊗[R] Û(L)` of the canonical map
  is injective (`Ideal.lTensor_envelopingAdicToCompletionₐ_injective`).

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.7 and §10.4 (the display defining `Û(h)_K`).
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Annals of Mathematics
  200 (2024), §4.
-/

public section

open Filter TensorProduct
open scoped Topology

noncomputable section

namespace Module.Basis

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] {ι : Type*}
  [LinearOrder ι] (b : Basis ι R L) (I : Ideal R) [IsAdicComplete I R]

local notation "U" => UniversalEnvelopingAlgebra R L

section BaseChange

variable (K : Type*) [CommRing K] [Algebra R K]

/-- The `α`-th PBW coefficient on `K ⊗[R] Û(L)`: the base change to `K` of the PBW coefficient
`b.envelopingAdicCoeff I α` of the integral completed enveloping algebra. -/
def envelopingAdicBaseChangeCoeff (α : ι →₀ ℕ) : K ⊗[R] I.envelopingAdicCompletion L →ₗ[K] K :=
  (AlgebraTensorModule.rid R K K).toLinearMap ∘ₗ (b.envelopingAdicCoeff I α).baseChange K

@[simp]
theorem envelopingAdicBaseChangeCoeff_tmul (α : ι →₀ ℕ) (k : K)
    (x : I.envelopingAdicCompletion L) :
    b.envelopingAdicBaseChangeCoeff I K α (k ⊗ₜ x) =
      k * algebraMap R K (b.envelopingAdicCoeff I α x) := by
  simp [envelopingAdicBaseChangeCoeff, Algebra.smul_def, mul_comm]

/-- The PBW coefficients on `K ⊗[R] Û(L)` are the coordinates in the PBW basis on the base change
of the module-adic completion of `U(L)`. -/
theorem envelopingAdicBaseChangeCoeff_eq (α : ι →₀ ℕ) (y : K ⊗[R] I.envelopingAdicCompletion L) :
    b.envelopingAdicBaseChangeCoeff I K α y =
      b.pbwBasis.baseChangeAdicCompletionCoord I K α
        ((I.extendedIdealCompletionEquiv (A := U)).symm.baseChange R K _ _ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul k x => simp [envelopingAdicCoeff_apply]
  | add y z hy hz => simp [hy, hz]

/-- The PBW coefficients of an element of `K ⊗[R] Û(L)` lie in
`Ideal.localizedRestrictedFamilies`. -/
theorem envelopingAdicBaseChangeCoeff_mem_localizedRestrictedFamilies
    (y : K ⊗[R] I.envelopingAdicCompletion L) :
    (fun α => b.envelopingAdicBaseChangeCoeff I K α y) ∈
      I.localizedRestrictedFamilies K (ι →₀ ℕ) := by
  simpa only [envelopingAdicBaseChangeCoeff_eq] using
    b.pbwBasis.baseChangeAdicCompletionCoord_mem_localizedRestrictedFamilies I K _

variable (S : Submonoid R) [IsLocalization S K] (hS : S ≤ nonZeroDivisors R)

/-- **PBW coefficients on `Û(L)_K`.** If `K` is the localization of `R` at a submonoid `S` of
non-zero-divisors, the PBW coefficients identify `K ⊗[R] Û(L)` with
`I.localizedRestrictedFamilies K (ι →₀ ℕ)`, the families of coefficients with a common denominator
whose numerators tend to zero `I`-adically. -/
def envelopingAdicBaseChangeCoeffEquiv :
    K ⊗[R] I.envelopingAdicCompletion L ≃ₗ[K] I.localizedRestrictedFamilies K (ι →₀ ℕ) :=
  (I.extendedIdealCompletionEquiv (A := U)).symm.baseChange R K _ _ ≪≫ₗ
    b.pbwBasis.baseChangeAdicCompletionCoordEquiv I K S hS

/-- The equivalence `Module.Basis.envelopingAdicBaseChangeCoeffEquiv` sends an element to its
family of PBW coefficients. -/
@[simp]
theorem envelopingAdicBaseChangeCoeffEquiv_apply_coe (y : K ⊗[R] I.envelopingAdicCompletion L)
    (α : ι →₀ ℕ) :
    (b.envelopingAdicBaseChangeCoeffEquiv I K S hS y : (ι →₀ ℕ) → K) α =
      b.envelopingAdicBaseChangeCoeff I K α y := by
  simp [envelopingAdicBaseChangeCoeffEquiv, envelopingAdicBaseChangeCoeff_eq]

/-- The element of `K ⊗[R] Û(L)` with a prescribed family of PBW coefficients has these
coefficients. -/
@[simp]
theorem envelopingAdicBaseChangeCoeff_envelopingAdicBaseChangeCoeffEquiv_symm
    (c : I.localizedRestrictedFamilies K (ι →₀ ℕ)) (α : ι →₀ ℕ) :
    b.envelopingAdicBaseChangeCoeff I K α ((b.envelopingAdicBaseChangeCoeffEquiv I K S hS).symm c) =
      (c : (ι →₀ ℕ) → K) α := by
  rw [← b.envelopingAdicBaseChangeCoeffEquiv_apply_coe I K S hS, LinearEquiv.apply_symm_apply]

include hS in
/-- Elements of `K ⊗[R] Û(L)` with the same PBW coefficients are equal. -/
theorem envelopingAdicBaseChangeCompletion_ext_elem {y z : K ⊗[R] I.envelopingAdicCompletion L}
    (h : ∀ α, b.envelopingAdicBaseChangeCoeff I K α y = b.envelopingAdicBaseChangeCoeff I K α z) :
    y = z :=
  (b.envelopingAdicBaseChangeCoeffEquiv I K S hS).injective <| Subtype.ext <| funext fun α => by
    simpa using h α

include hS in
/-- **Every family with a common denominator whose numerators tend to zero is the family of PBW
coefficients** of an element of `K ⊗[R] Û(L)`. -/
theorem exists_envelopingAdicBaseChangeCoeff_eq {c : (ι →₀ ℕ) → K}
    (hc : c ∈ I.localizedRestrictedFamilies K (ι →₀ ℕ)) :
    ∃ y : K ⊗[R] I.envelopingAdicCompletion L,
      ∀ α, b.envelopingAdicBaseChangeCoeff I K α y = c α :=
  ⟨_, b.envelopingAdicBaseChangeCoeff_envelopingAdicBaseChangeCoeffEquiv_symm I K S hS ⟨c, hc⟩⟩

include hS in
/-- **The integral elements of `Û(L)_K`.** An element of `K ⊗[R] Û(L)` is `1 ⊗ x` for some
`x ∈ Û(L)` exactly when its PBW coefficients are the images of a family tending to zero
`I`-adically. -/
theorem exists_one_tmul_envelopingAdicCompletion_eq_iff
    {y : K ⊗[R] I.envelopingAdicCompletion L} :
    (∃ x : I.envelopingAdicCompletion L, (1 : K) ⊗ₜ x = y) ↔
      ∃ d ∈ I.restrictedFamilies (ι →₀ ℕ), ∀ α, b.envelopingAdicBaseChangeCoeff I K α y =
        algebraMap R K (d α) := by
  refine ⟨?_, fun ⟨d, hd, h⟩ => ⟨(b.envelopingAdicCoeffEquiv I).symm ⟨d, hd⟩, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, b.envelopingAdicCoeff_mem_restrictedFamilies I x, fun α => by simp⟩
  · exact b.envelopingAdicBaseChangeCompletion_ext_elem I K S hS fun α => by simp [h α]

end BaseChange

/-! ### Over the ring of integers of a nonarchimedean field -/

section Normed

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra R K]
  (hR : (NormedField.valuation (K := K)).Integers R) {ϖ : R} (hϖ : ϖ ≠ 0)
  (hϖ₁ : ‖algebraMap R K ϖ‖ < 1) [IsAdicComplete (Ideal.span {ϖ}) R]

include hR hϖ hϖ₁

/-- **The PBW coefficients tend to zero.** The PBW coefficients of an element of `Û(L)_K` tend to
zero in `K`. -/
theorem tendsto_envelopingAdicBaseChangeCoeff
    (y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L) :
    Tendsto (fun α => b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y) cofinite (𝓝 0) :=
  (Ideal.mem_localizedRestrictedFamilies_span_singleton_iff_tendsto hR hϖ hϖ₁).1
    (b.envelopingAdicBaseChangeCoeff_mem_localizedRestrictedFamilies _ K y)

/-- **Every family tending to zero in `K` is the family of PBW coefficients** of an element of
`Û(L)_K`. -/
theorem exists_envelopingAdicBaseChangeCoeff_eq_of_tendsto {c : (ι →₀ ℕ) → K}
    (hc : Tendsto c cofinite (𝓝 0)) :
    ∃ y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L,
      ∀ α, b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y = c α :=
  haveI := hR.isLocalization_powers hϖ hϖ₁
  b.exists_envelopingAdicBaseChangeCoeff_eq _ K _ (hR.powers_le_nonZeroDivisors hϖ)
    ((Ideal.mem_localizedRestrictedFamilies_span_singleton_iff_tendsto hR hϖ hϖ₁).2 hc)

/-- Elements of `Û(L)_K` with the same PBW coefficients are equal. -/
theorem envelopingAdicBaseChangeCompletion_ext_elem_of_integers
    {y z : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L}
    (h : ∀ α, b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y =
      b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α z) : y = z :=
  haveI := hR.isLocalization_powers hϖ hϖ₁
  b.envelopingAdicBaseChangeCompletion_ext_elem _ K _ (hR.powers_le_nonZeroDivisors hϖ) h

/-- **The unit ball of `Û(L)_K` is `Û(L)`.** An element of `K ⊗[R] Û(L)` is `1 ⊗ x` for some
`x ∈ Û(L)` exactly when all of its PBW coefficients have norm at most one. -/
theorem exists_one_tmul_envelopingAdicCompletion_eq_iff_forall_norm_le_one
    {y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L} :
    (∃ x, (1 : K) ⊗ₜ x = y) ↔
      ∀ α, ‖b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y‖ ≤ 1 := by
  let e := (Ideal.span {ϖ}).extendedIdealCompletionEquiv (A := U)
  simp only [envelopingAdicBaseChangeCoeff_eq]
  rw [← b.pbwBasis.exists_one_tmul_eq_iff_forall_norm_le_one hR hϖ hϖ₁]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, by simp [e]⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, (e.symm.baseChange R K _ _).injective (by simp [e, hx])⟩

/-- **The norm is the supremum of the PBW coefficients.** The norm on `Û(L)_K` whose unit ball is
`Û(L)`, the gauge of the image of `Û(L)`, sends `y` to `sup_α ‖c α‖`, where `c α` are the PBW
coefficients of `y`. -/
theorem latticeGauge_envelopingAdicBaseChange
    (y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L) :
    TauCeti.latticeGauge K (Set.range fun x => (1 : K) ⊗ₜ[R] x) y =
      ⨆ α, ‖b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y‖ :=
  TauCeti.latticeGauge_eq_iSup_norm _
    (fun _ => by
      rw [Set.mem_range,
        b.exists_one_tmul_envelopingAdicCompletion_eq_iff_forall_norm_le_one hR hϖ hϖ₁])
    (b.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁) y

/-- **Elements of `Û(L)_K` are convergent PBW series.** For the norm on `Û(L)_K` whose unit ball is
`Û(L)`, every element `y` is the limit of the partial sums of `∑ α, c α • u^α`, where `c α` are the
PBW coefficients of `y`. -/
theorem tendsto_latticeGauge_sub_sum_envelopingAdicBaseChangeCoeff_smul
    (y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L) :
    Tendsto (fun t : Finset (ι →₀ ℕ) =>
      TauCeti.latticeGauge K (Set.range fun x => (1 : K) ⊗ₜ[R] x)
        (y - ∑ α ∈ t, b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y • (1 : K) ⊗ₜ[R]
          ((Ideal.span {ϖ}).map (algebraMap R U)).algFiltration.toCompletion (b.pbwBasis α)))
      atTop (𝓝 0) :=
  TauCeti.tendsto_latticeGauge_sub_sum_smul _ _
    (fun _ => by
      rw [Set.mem_range,
        b.exists_one_tmul_envelopingAdicCompletion_eq_iff_forall_norm_le_one hR hϖ hϖ₁])
    (b.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁) (fun α => by simp)
    (fun α β h => by simp [h]) y

/-- **PBW series expansions in `Û(L)_K` are unique.** If the partial sums of `∑ α, c α • u^α`
converge to `y` for the norm on `Û(L)_K` whose unit ball is `Û(L)`, then the `c α` are the PBW
coefficients of `y`. -/
theorem envelopingAdicBaseChangeCoeff_eq_of_tendsto_latticeGauge_sub_sum_smul
    {y : K ⊗[R] (Ideal.span {ϖ}).envelopingAdicCompletion L} {c : (ι →₀ ℕ) → K}
    (h : Tendsto (fun t : Finset (ι →₀ ℕ) =>
      TauCeti.latticeGauge K (Set.range fun x => (1 : K) ⊗ₜ[R] x)
        (y - ∑ α ∈ t, c α • (1 : K) ⊗ₜ[R]
          ((Ideal.span {ϖ}).map (algebraMap R U)).algFiltration.toCompletion (b.pbwBasis α)))
      atTop (𝓝 0))
    (α : ι →₀ ℕ) : b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y = c α :=
  TauCeti.apply_eq_of_tendsto_latticeGauge_sub_sum_smul _ _
    (fun _ => by
      rw [Set.mem_range,
        b.exists_one_tmul_envelopingAdicCompletion_eq_iff_forall_norm_le_one hR hϖ hϖ₁])
    (b.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁) (fun α => by simp)
    (fun α β h => by simp [h]) h α

end Normed

end Module.Basis

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (L : Type*) [LieRing L]
  [LieAlgebra R L] [Module.Free R L] {K : Type*} [CommRing K] [Algebra R K] {S : Submonoid R}
  [IsLocalization S K]

/-- **`Û(L)` embeds in `Û(L)_K`.** For a Lie algebra that is free as an `R`-module and a
localization `K` of `R` at non-zero-divisors, `x ↦ 1 ⊗ x` from `Û(L)` to `K ⊗[R] Û(L)` is
injective. -/
theorem one_tmul_envelopingAdicCompletion_injective (hS : S ≤ nonZeroDivisors R) :
    Function.Injective fun x : I.envelopingAdicCompletion L => (1 : K) ⊗ₜ[R] x := by
  let : LinearOrder (Module.Free.ChooseBasisIndex R L) :=
    IsWellOrder.linearOrder WellOrderingRel
  let : Module.Free R (UniversalEnvelopingAlgebra R L) :=
    Module.Free.of_basis (Module.Free.chooseBasis R L).pbwBasis
  let e := I.extendedIdealCompletionEquiv (A := UniversalEnvelopingAlgebra R L)
  intro x y h
  refine e.symm.injective (AdicCompletion.one_tmul_injective (K := K) I _ hS ?_)
  simpa using congrArg (e.symm.baseChange R K _ _) h

omit [IsAdicComplete I R] [IsLocalization S K] in
/-- **`K ⊗[R] U(L)` embeds in `Û(L)_K`.** For a Lie algebra that is free as an `R`-module, an
`I`-adically separated `R` and a flat `R`-algebra `K`, the base change to `K` of the canonical map
`U(L) → Û(L)` is injective. -/
theorem lTensor_envelopingAdicToCompletionₐ_injective [IsHausdorff I R] [Module.Flat R K] :
    Function.Injective
      (Algebra.TensorProduct.lTensor (S := K) K (I.envelopingAdicToCompletionₐ L)) := by
  have h : ⇑(Algebra.TensorProduct.lTensor (S := K) K (I.envelopingAdicToCompletionₐ L)) =
      (I.envelopingAdicToCompletionₐ L).toLinearMap.lTensor K := by
    funext y
    induction y using TensorProduct.inductionOn with
    | tmul k u => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [h]
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (I.envelopingAdicToCompletionₐ_injective L)

end Ideal
