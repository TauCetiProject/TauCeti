/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.MatrixCoefficient.Simple
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.CoordinateAlgebra
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.FiniteDimensional
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CompleteReducibility
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.FiniteWeights
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Simple

/-!
# The Peter–Weyl decomposition of the quantized coordinate algebra

Let `D` be a Cartan datum of finite type, `K` any field, `q ∈ K` not a root of unity, and
`U = QuantizedEnvelopingAlgebra D q`. The quantized coordinate algebra `O_q`
(`TauCeti.QuantizedEnvelopingAlgebra.coordinateAlgebra`) is the span, in the convolution dual of
`U`, of the matrix coefficients `c_{φ,m}(x) = φ (x • m)` of the finite-dimensional type-1 weight
modules. This file proves that the matrix coefficient maps identify

```text
⨁_{λ ∈ X⁺} V(λ)* ⊗ V(λ) ≃ O_q,    φ ⊗ m ↦ c_{φ,m},
```

where `X⁺` is the set of dominant weights and `V(λ)` is the integrable highest-weight module
`TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable` (`peterWeylEquiv`). The index set is
the whole dominant cone of the weight lattice `X`, not only the dominant elements of the root
lattice.

The comultiplication of `O_q` on the image of `φ ⊗ m ∈ V(λ)* ⊗ V(λ)` is the image of
`∑ᵢ (φ ⊗ bᵢ) ⊗ (bᵢ* ⊗ m)`, taken in the same summand, for any basis `b` of `V(λ)`, and its counit
sends it to `φ m` (`comul_peterWeylEquiv_lof_tmul`, `counit_peterWeylEquiv_lof_tmul`). These are
the formulas of the comatrix coalgebra `V(λ)* ⊗ V(λ) ≅ End_K(V(λ))*`. This file does not define
that coalgebra structure on `⨁_{λ ∈ X⁺} V(λ)* ⊗ V(λ)`; the two formulas describe the coalgebra
structure of `O_q` in Peter–Weyl coordinates.

The proof has two halves, both over an arbitrary field:

* *Injectivity.* For generic `q` the modules `V(λ)` are finite-dimensional and simple, every
  `U`-linear endomorphism of `V(λ)` is a scalar, and `V(λ) ≅ V(μ)` only for `λ = μ`. So the matrix
  coefficients of the `V(λ)` are linearly independent, by Jacobson density for finitely many split
  simple modules at once
  (`TauCeti.ConvolutionDual.directSumMatrixCoefficientTensor_injective_of_forall_end_eq_smul`).
  No algebraic closure of `K` is needed.
* *Surjectivity.* Every element of `O_q` is a single matrix coefficient of a finite-dimensional
  type-1 weight module `M`. For generic `q`, `M` lies in Kashiwara's category `O_int`, so it is
  semisimple, and each of its simple submodules is isomorphic to some `V(λ)` with `λ` dominant.
  So the coefficients of `M` are combinations of coefficients of the `V(λ)`
  (`TauCeti.ConvolutionDual.matrixCoefficientSubmodule_le_iSup_of_isSemisimpleModule`).

## Main definitions and results

* `toSubmodule_coordinateAlgebra_eq_iSup_irreducibleIntegrable`: `O_q` is the sum of the spans
  of the matrix coefficients of the `V(λ)`, `λ` dominant.
* `directSumMatrixCoefficientTensor_irreducibleIntegrable_injective`: the matrix coefficient map
  `⨁_{λ ∈ X⁺} V(λ)* ⊗ V(λ) → U*` is injective.
* `peterWeylEquiv`: the Peter–Weyl isomorphism `⨁_{λ ∈ X⁺} V(λ)* ⊗ V(λ) ≃ O_q`, with its values
  `peterWeylEquiv_lof_tmul` and `peterWeylEquiv_symm_matrixCoefficient`.
* `comul_peterWeylEquiv_lof_tmul`, `counit_peterWeylEquiv_lof_tmul`: the coalgebra structure of
  `O_q` on the summands.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  §7.11.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Definition 5.8.5 and Exercise 5.8.6.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

open ConvolutionDual

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι] [Fintype ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q

/-- The modules `V(λ)`, indexed by the dominant weights. -/
local notation "𝒱" => fun lam : {lam : X // D.IsDominant lam} => IrreducibleIntegrable D q lam.val

/-- The summands `V(λ)* ⊗ V(λ)` of the Peter–Weyl decomposition, indexed by the dominant weights. -/
local notation "𝒲" => fun lam : {lam : X // D.IsDominant lam} =>
  Module.Dual K (IrreducibleIntegrable D q lam.val) ⊗[K] IrreducibleIntegrable D q lam.val

omit [DecidableEq X] in
/-- **`O_q` is spanned by the matrix coefficients of the `V(λ)`**: for `D` of finite type and `q`
not a root of unity, the quantized coordinate algebra is the sum of the spans of the matrix
coefficients of the modules `V(λ)`, `λ` dominant. -/
theorem toSubmodule_coordinateAlgebra_eq_iSup_irreducibleIntegrable (hD : D.IsFiniteType)
    (hq : IsGenericQuantumParameter q) :
    Subalgebra.toSubmodule (coordinateAlgebra D q) =
      ⨆ lam : {lam : X // D.IsDominant lam},
        matrixCoefficientSubmodule K U (IrreducibleIntegrable D q lam.val) := by
  refine le_antisymm (fun c hc => ?_) (iSup_le fun lam => ?_)
  · -- A coefficient of a finite-dimensional type-1 weight module `M` is a combination of
    -- coefficients of the simple submodules of `M`, which are isomorphic to modules `V(λ)`.
    obtain ⟨M, hM, φ, m, rfl⟩ := (mem_coordinateAlgebra_iff D q).mp hc
    have hO := hM.inOint_of_finite_of_isGenericQuantumParameter hq
    have := hO.isSemisimpleModule hq
    refine matrixCoefficientSubmodule_le_iSup_of_isSemisimpleModule (fun S hS => ?_)
      (matrixCoefficient_mem_submodule U φ m)
    obtain ⟨lam, ⟨hlam, ⟨e⟩⟩, -⟩ :=
      (hO.submodule S).existsUnique_nonempty_linearEquiv_of_isSimpleModule hq
    exact ⟨⟨lam, hlam⟩, ⟨e.symm⟩⟩
  · have := finite_irreducibleIntegrable hD hq lam.val
    exact matrixCoefficientSubmodule_le U fun φ m =>
      matrixCoefficient_mem_coordinateAlgebra D q isTypeOneWeightModule_irreducibleIntegrable φ m

omit [Fintype ι] [DecidableEq X] in
/-- The modules `V(λ)`, `λ` dominant, are semisimple for `q` not a root of unity. -/
private theorem isSemisimpleModule_irreducibleIntegrable (hq : IsGenericQuantumParameter q)
    (lam : {lam : X // D.IsDominant lam}) : IsSemisimpleModule U (𝒱 lam) :=
  have := isSimpleModule_irreducibleIntegrable hq lam.property
  inferInstance

omit [Fintype ι] [DecidableEq X] in
/-- The modules `V(λ)`, `λ` dominant, are pairwise non-isomorphic for `q` not a root of unity. -/
private theorem pairwise_isEmpty_linearEquiv_irreducibleIntegrable
    (hq : IsGenericQuantumParameter q) :
    Pairwise fun lam mu : {lam : X // D.IsDominant lam} => IsEmpty (𝒱 lam ≃ₗ[U] 𝒱 mu) :=
  fun lam _ h => ⟨fun e => h (Subtype.ext
    ((IrreducibleIntegrable.nonempty_linearEquiv_iff hq lam.property).mp ⟨e⟩))⟩

/-- **The matrix coefficients of the `V(λ)` are linearly independent**: for `D` of finite type and
`q` not a root of unity, the matrix coefficient map `⨁_{λ ∈ X⁺} V(λ)* ⊗ V(λ) → U*` is injective.
The field `K` is arbitrary: the `V(λ)` are split simple modules. -/
theorem directSumMatrixCoefficientTensor_irreducibleIntegrable_injective (hD : D.IsFiniteType)
    (hq : IsGenericQuantumParameter q) :
    Function.Injective (directSumMatrixCoefficientTensor K U 𝒱) := by
  have (lam : {lam : X // D.IsDominant lam}) : Module.Finite K (𝒱 lam) :=
    finite_irreducibleIntegrable hD hq lam.val
  have := isSemisimpleModule_irreducibleIntegrable (D := D) hq
  exact directSumMatrixCoefficientTensor_injective_of_forall_end_eq_smul
    (pairwise_isEmpty_linearEquiv_irreducibleIntegrable hq)
    fun _ => IrreducibleIntegrable.exists_eq_smul hq

/-- **The Peter–Weyl decomposition of `O_q`**: for `D` of finite type and `q` not a root of unity,
the matrix coefficient maps `φ ⊗ m ↦ c_{φ,m}` identify `⨁_{λ ∈ X⁺} V(λ)* ⊗ V(λ)` with the
quantized coordinate algebra `O_q`. It is the isomorphism
`TauCeti.ConvolutionDual.directSumMatrixCoefficientTensorEquiv` of the `V(λ)`, whose image is `O_q`
by `toSubmodule_coordinateAlgebra_eq_iSup_irreducibleIntegrable`. -/
noncomputable def peterWeylEquiv (hD : D.IsFiniteType) (hq : IsGenericQuantumParameter q) :
    (⨁ lam, 𝒲 lam) ≃ₗ[K] coordinateAlgebra D q :=
  have (lam : {lam : X // D.IsDominant lam}) : Module.Finite K (𝒱 lam) :=
    finite_irreducibleIntegrable hD hq lam.val
  have := isSemisimpleModule_irreducibleIntegrable (D := D) hq
  ((directSumMatrixCoefficientTensorEquiv (pairwise_isEmpty_linearEquiv_irreducibleIntegrable hq)
    fun _ => Algebra.lsmul_surjective_of_forall_end_eq_smul
      (IrreducibleIntegrable.exists_eq_smul hq)).trans
    (LinearEquiv.ofEq _ _
      (toSubmodule_coordinateAlgebra_eq_iSup_irreducibleIntegrable hD hq).symm)).trans
    (Subalgebra.toSubmoduleEquiv _)

/-- The Peter–Weyl isomorphism is the assembled matrix coefficient map. -/
@[simp]
theorem coe_peterWeylEquiv_apply (hD : D.IsFiniteType) (hq : IsGenericQuantumParameter q)
    (x : ⨁ lam, 𝒲 lam) :
    (peterWeylEquiv hD hq x : ConvolutionDual K U) = directSumMatrixCoefficientTensor K U 𝒱 x := by
  have (lam : {lam : X // D.IsDominant lam}) : Module.Finite K (𝒱 lam) :=
    finite_irreducibleIntegrable hD hq lam.val
  exact coe_directSumMatrixCoefficientTensorEquiv_apply _ _ x

/-- The Peter–Weyl isomorphism sends `φ ⊗ m` in the summand of `V(λ)` to the matrix coefficient
`c_{φ,m}`. -/
theorem peterWeylEquiv_lof_tmul (hD : D.IsFiniteType) (hq : IsGenericQuantumParameter q)
    (lam : {lam : X // D.IsDominant lam})
    (φ : Module.Dual K (IrreducibleIntegrable D q lam.val))
    (m : IrreducibleIntegrable D q lam.val) :
    (peterWeylEquiv hD hq (DirectSum.lof K _ 𝒲 lam (φ ⊗ₜ m)) : ConvolutionDual K U) =
      matrixCoefficient U φ m := by
  simp

/-- The inverse of the Peter–Weyl isomorphism sends a matrix coefficient `c_{φ,m}` of `V(λ)` to
`φ ⊗ m` in the summand of `V(λ)`. -/
@[simp]
theorem peterWeylEquiv_symm_matrixCoefficient (hD : D.IsFiniteType)
    (hq : IsGenericQuantumParameter q) (lam : {lam : X // D.IsDominant lam})
    (φ : Module.Dual K (IrreducibleIntegrable D q lam.val))
    (m : IrreducibleIntegrable D q lam.val) :
    (peterWeylEquiv hD hq).symm ⟨matrixCoefficient U φ m,
      have := finite_irreducibleIntegrable hD hq lam.val
      matrixCoefficient_mem_coordinateAlgebra D q isTypeOneWeightModule_irreducibleIntegrable φ m⟩ =
      DirectSum.lof K _ 𝒲 lam (φ ⊗ₜ m) := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (peterWeylEquiv_lof_tmul hD hq lam φ m).symm

/-- **The comultiplication of `O_q` on the Peter–Weyl summands** is that of the comatrix
coalgebra: on the image of `φ ⊗ m ∈ V(λ)* ⊗ V(λ)` it is `∑ᵢ (φ ⊗ bᵢ) ⊗ (bᵢ* ⊗ m)`, taken in the
summand of `V(λ)`, for any finite basis `b` of `V(λ)`. -/
theorem comul_peterWeylEquiv_lof_tmul (hD : D.IsFiniteType) (hq : IsGenericQuantumParameter q)
    (lam : {lam : X // D.IsDominant lam}) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ K (IrreducibleIntegrable D q lam.val))
    (φ : Module.Dual K (IrreducibleIntegrable D q lam.val))
    (m : IrreducibleIntegrable D q lam.val) :
    Coalgebra.comul (R := K) (peterWeylEquiv hD hq (DirectSum.lof K _ 𝒲 lam (φ ⊗ₜ m))) =
      ∑ i, peterWeylEquiv hD hq (DirectSum.lof K _ 𝒲 lam (φ ⊗ₜ b i)) ⊗ₜ
        peterWeylEquiv hD hq (DirectSum.lof K _ 𝒲 lam (b.coord i ⊗ₜ m)) := by
  have := finite_irreducibleIntegrable hD hq lam.val
  have h (ψ : Module.Dual K (IrreducibleIntegrable D q lam.val))
      (v : IrreducibleIntegrable D q lam.val) :
      peterWeylEquiv hD hq (DirectSum.lof K _ 𝒲 lam (ψ ⊗ₜ v)) =
        ⟨matrixCoefficient U ψ v, matrixCoefficient_mem_coordinateAlgebra D q
          isTypeOneWeightModule_irreducibleIntegrable ψ v⟩ :=
    Subtype.ext (peterWeylEquiv_lof_tmul hD hq lam ψ v)
  simp only [h]
  exact coordinateAlgebra_comul_matrixCoefficient D q isTypeOneWeightModule_irreducibleIntegrable
    b φ m

/-- **The counit of `O_q` on the Peter–Weyl summands** is that of the comatrix coalgebra: it sends
the image of `φ ⊗ m ∈ V(λ)* ⊗ V(λ)` to `φ m`. -/
theorem counit_peterWeylEquiv_lof_tmul (hD : D.IsFiniteType) (hq : IsGenericQuantumParameter q)
    (lam : {lam : X // D.IsDominant lam})
    (φ : Module.Dual K (IrreducibleIntegrable D q lam.val))
    (m : IrreducibleIntegrable D q lam.val) :
    Coalgebra.counit (R := K) (peterWeylEquiv hD hq (DirectSum.lof K _ 𝒲 lam (φ ⊗ₜ m))) =
      φ m := by
  rw [(isSubcoalgebra_coordinateAlgebra D q).bialgebra_counit_apply, peterWeylEquiv_lof_tmul,
    matrixCoefficient_apply_one]

end TauCeti.QuantizedEnvelopingAlgebra
