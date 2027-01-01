/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Rectangular
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Cauchy.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.HighestWeight
import TauCeti.LinearAlgebra.Projection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.HighestWeight
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight

/-!
# The summands of the Cauchy decomposition and their highest minor lines

Let `k` be a field of characteristic zero. The Cauchy decomposition
(`TauCeti.cauchyDecomposition`) writes the degree-`d` forms in the entries of an `m × n` matrix,
with `GL_m(k) × GL_n(k)` acting by `P(Z) ↦ P(gᵀ * Z * h)`, as the direct sum over the partitions
`μ` of `d` with at most `min m n` rows of the images of `𝕊^μ(kᵐ) ⊗ 𝕊^μ(kⁿ)`. This file names
these images, the **Cauchy summands** `TauCeti.cauchySummand k m n d μ`, which form an internal
direct sum, and their projectors `TauCeti.cauchyProjector k m n d μ`, the projections
`TauCeti.internalProjection` of that internal direct sum. The projectors are `k`-linear, commute
with the action of `GL_m(k) × GL_n(k)`, are idempotent and pairwise orthogonal, and add up to the
identity.

The summand of `μ` contains the **highest minor vector**
`Δ_μ = ∏_a Δ_a ^ (μ_a - μ_{a+1})` (`TauCeti.cauchyHighestMinor k m n d μ`), the product of the
leading principal minors `Δ_a` of the generic matrix weighted by the differences of the parts of
`μ` (`TauCeti.cauchyHighestMinor_mem_cauchySummand`). So the projector of `μ` fixes `Δ_μ`, and
every other projector kills it. Since `Δ_μ` is nonzero and the forms that transform under the
upper triangular Borel subgroups of both factors by the weight `μ` are its multiples
(`TauCeti.mem_span_cauchyHighestMinor_iff`), the line `k Δ_μ` is the highest weight line of the
summand of `μ`.

## The argument

Pick nonzero vectors `v` and `w` of the weight `μ` in `𝕊^μ(kᵐ)` and `𝕊^μ(kⁿ)`
(`TauCeti.weightSpace_weylRepOfShape_weightOfShape_ne_bot`). Over a field of characteristic zero
they are fixed by the upper unitriangular groups
(`TauCeti.weylRepOfShape_apply_transvectionUnit_eq_self`), so the upper triangular groups act on
them by the character `∏_a b_aa ^ μ_a` (`TauCeti.apply_eq_weightChar_diag_smul`). The image `F` of
`v ⊗ w` under the Cauchy decomposition is then a nonzero form
(`TauCeti.cauchyDecomposition_lof_tmul_ne_zero`) in the summand of `μ` with the joint Borel weight
of `Δ_μ`, hence a nonzero multiple of `Δ_μ`, and `Δ_μ` lies in the summand.

## Main definitions

* `TauCeti.cauchySummand k m n d μ`: the image of `𝕊^μ(kᵐ) ⊗ 𝕊^μ(kⁿ)` in the degree-`d` forms.
* `TauCeti.cauchyProjector k m n d μ`: the projector onto the summand of `μ` along the others.
* `TauCeti.cauchyLeadingMinorExponent m n μ`: the exponents of the leading minors, the differences
  `μ_a - μ_{a+1}` of the first `min m n` parts of `μ` followed by `0`; when `μ` has at most
  `min m n` parts, these are the differences of consecutive parts of `μ`.
* `TauCeti.cauchyHighestMinor k m n d μ`: the highest minor vector `Δ_μ` as a degree-`d` form.

## Main results

* `TauCeti.isIdempotentElem_cauchyProjector`, `TauCeti.cauchyProjector_mul_cauchyProjector_of_ne`,
  `TauCeti.sum_cauchyProjector`: the projectors are pairwise orthogonal idempotents with sum the
  identity.
* `TauCeti.cauchyProjector_comp_rectangularHomogeneousMatrixRep`: the projectors commute with the
  action of `GL_m(k) × GL_n(k)`.
* `TauCeti.range_cauchyProjector`, `TauCeti.ker_cauchyProjector` and
  `TauCeti.isInternal_cauchySummand`: the projector of `μ` has range the summand of `μ` and kernel
  the sum of the other summands, and the summands form an internal direct sum.
* `TauCeti.cauchyHighestMinor_ne_zero`, `TauCeti.rectangularHomogeneousMatrixRep_cauchyHighestMinor`
  and `TauCeti.mem_span_cauchyHighestMinor_iff`: the highest minor vector is nonzero, the upper
  triangular Borel subgroups scale it by the weight `μ`, and it spans the forms they scale by
  that weight.
* `TauCeti.cauchyHighestMinor_mem_cauchySummand`: **the highest minor vector of `μ` lies in the
  summand of `μ`**, so that `TauCeti.cauchyProjector_cauchyHighestMinor` and
  `TauCeti.cauchyProjector_cauchyHighestMinor_of_ne` hold.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), Lemma 4.4.8 and (100).
-/

public section

open Module Representation MvPolynomial Matrix
open scoped TensorProduct DirectSum

namespace TauCeti

section Summand

variable (k : Type*) [Field k] [CharZero k] (m n d : ℕ)

/-- **The Cauchy summand of a shape** `μ`: the image of `𝕊^μ(kᵐ) ⊗ 𝕊^μ(kⁿ)` in the degree-`d`
forms on `m × n` matrices under the Cauchy decomposition. -/
noncomputable def cauchySummand (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    Submodule k (homogeneousSubmodule (Fin m × Fin n) k d) :=
  (DirectSum.summand k _ μ).map (cauchyDecomposition k m n d).toLinearEquiv.toLinearMap

variable {k m n d}

/-- **The Cauchy summands form an internal direct sum** of the degree-`d` forms. -/
theorem isInternal_cauchySummand :
    DirectSum.IsInternal (cauchySummand k m n d) :=
  DirectSum.isInternal_summand.map_linearEquiv (cauchyDecomposition k m n d).toLinearEquiv

variable (k m n d) in
/-- **The Cauchy projector of a shape** `μ`: the projector of the degree-`d` forms onto the
Cauchy summand of `μ` along the summands of the other shapes. -/
noncomputable def cauchyProjector (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    Module.End k (homogeneousSubmodule (Fin m × Fin n) k d) :=
  (cauchySummand k m n d μ).subtype ∘ₗ internalProjection
    isInternal_cauchySummand.submodule_iSupIndep isInternal_cauchySummand.submodule_iSup_eq_top μ

/-- The summand of `μ` consists of the images of the elements of `𝕊^μ(kᵐ) ⊗ 𝕊^μ(kⁿ)`. -/
theorem mem_cauchySummand_iff {μ : {μ : d.Partition // μ.parts.card ≤ min m n}}
    {P : homogeneousSubmodule (Fin m × Fin n) k d} :
    P ∈ cauchySummand k m n d μ ↔
      ∃ x, cauchyDecomposition k m n d (DirectSum.lof k _ _ μ x) = P := by
  simp [cauchySummand, DirectSum.summand_def]

/-- The image of an element of `𝕊^μ(kᵐ) ⊗ 𝕊^μ(kⁿ)` lies in the summand of `μ`. -/
theorem cauchyDecomposition_lof_mem_cauchySummand
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (x) :
    cauchyDecomposition k m n d (DirectSum.lof k _ _ μ x) ∈ cauchySummand k m n d μ :=
  mem_cauchySummand_iff.mpr ⟨x, rfl⟩

/-- The projector of `μ` fixes the forms in the summand of `μ`. -/
theorem cauchyProjector_apply_of_mem {μ : {μ : d.Partition // μ.parts.card ≤ min m n}}
    {P : homogeneousSubmodule (Fin m × Fin n) k d} (hP : P ∈ cauchySummand k m n d μ) :
    cauchyProjector k m n d μ P = P := by
  simp [cauchyProjector, internalProjection_apply_of_mem _ _ hP]

/-- The projector of `ν` kills the summand of every other shape `μ`. -/
theorem cauchyProjector_apply_eq_zero_of_mem_cauchySummand
    {μ ν : {μ : d.Partition // μ.parts.card ≤ min m n}} (h : μ ≠ ν)
    {P : homogeneousSubmodule (Fin m × Fin n) k d} (hP : P ∈ cauchySummand k m n d μ) :
    cauchyProjector k m n d ν P = 0 := by
  simp [cauchyProjector, internalProjection_apply_eq_zero_of_mem_of_ne _ _ h hP]

/-- The projector of `μ` keeps the component of shape `μ` of a direct sum element and discards
the others. -/
@[simp]
theorem cauchyProjector_cauchyDecomposition (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (x) : cauchyProjector k m n d μ (cauchyDecomposition k m n d x) =
      cauchyDecomposition k m n d (DirectSum.lof k _ _ μ (DirectSum.component k _ _ μ x)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of ν y =>
    rw [← DirectSum.lof_eq_of k]
    rcases eq_or_ne ν μ with rfl | h
    · rw [DirectSum.component.lof_self,
        cauchyProjector_apply_of_mem (cauchyDecomposition_lof_mem_cauchySummand ν y)]
    · rw [cauchyProjector_apply_eq_zero_of_mem_cauchySummand h
        (cauchyDecomposition_lof_mem_cauchySummand ν y)]
      simp [DirectSum.component.of, h]

/-- Two endomorphisms of the forms agree once they agree on the image of every summand
element. -/
private theorem endomorphism_ext {f g : Module.End k (homogeneousSubmodule (Fin m × Fin n) k d)}
    (h : ∀ x, f (cauchyDecomposition k m n d x) = g (cauchyDecomposition k m n d x)) : f = g :=
  LinearMap.ext fun P ↦ by
    simpa only [Representation.Equiv.apply_symm_apply] using
      h ((cauchyDecomposition k m n d).symm P)

/-- The Cauchy projectors are idempotent. -/
theorem isIdempotentElem_cauchyProjector (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    IsIdempotentElem (cauchyProjector k m n d μ) :=
  LinearMap.ext fun P ↦ by simp [cauchyProjector]

/-- The Cauchy projectors of distinct shapes are orthogonal. -/
@[simp]
theorem cauchyProjector_mul_cauchyProjector_of_ne
    {μ ν : {μ : d.Partition // μ.parts.card ≤ min m n}} (h : μ ≠ ν) :
    cauchyProjector k m n d μ * cauchyProjector k m n d ν = 0 :=
  LinearMap.ext fun P ↦ by simp [cauchyProjector, internalProjection_apply_of_ne _ _ h.symm]

/-- The Cauchy projectors add up to the identity. -/
@[simp]
theorem sum_cauchyProjector :
    ∑ μ, cauchyProjector k m n d μ = 1 :=
  LinearMap.ext fun P ↦ by
    simpa [cauchyProjector] using sum_coe_internalProjection
      isInternal_cauchySummand.submodule_iSupIndep isInternal_cauchySummand.submodule_iSup_eq_top P

/-- The projector of `μ` has range the summand of `μ`. -/
theorem range_cauchyProjector (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    LinearMap.range (cauchyProjector k m n d μ) = cauchySummand k m n d μ := by
  rw [cauchyProjector, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (internalProjection_surjective _ _ μ)), Submodule.range_subtype]

/-- The projector of `μ` takes every form into the summand of `μ`. -/
theorem cauchyProjector_apply_mem_cauchySummand
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (P : homogeneousSubmodule (Fin m × Fin n) k d) :
    cauchyProjector k m n d μ P ∈ cauchySummand k m n d μ :=
  (range_cauchyProjector μ).le (LinearMap.mem_range_self _ P)

/-- Projecting twice onto the summand of `μ` is projecting once. -/
@[simp]
theorem cauchyProjector_cauchyProjector (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (P : homogeneousSubmodule (Fin m × Fin n) k d) :
    cauchyProjector k m n d μ (cauchyProjector k m n d μ P) = cauchyProjector k m n d μ P :=
  cauchyProjector_apply_of_mem (cauchyProjector_apply_mem_cauchySummand μ P)

/-- Projecting onto the summand of `μ` and then onto that of another shape `ν` gives zero. -/
@[simp]
theorem cauchyProjector_cauchyProjector_of_ne
    {μ ν : {μ : d.Partition // μ.parts.card ≤ min m n}} (h : μ ≠ ν)
    (P : homogeneousSubmodule (Fin m × Fin n) k d) :
    cauchyProjector k m n d ν (cauchyProjector k m n d μ P) = 0 :=
  cauchyProjector_apply_eq_zero_of_mem_cauchySummand h
    (cauchyProjector_apply_mem_cauchySummand μ P)

/-- The projector of `μ` has kernel the sum of the summands of the other shapes. -/
theorem ker_cauchyProjector (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    LinearMap.ker (cauchyProjector k m n d μ) = ⨆ ν, ⨆ (_ : ν ≠ μ), cauchySummand k m n d ν := by
  rw [cauchyProjector, LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
    ker_internalProjection]

/-- A form lies in the summand of `μ` exactly when the projector of `μ` fixes it. -/
@[simp]
theorem cauchyProjector_apply_eq_self_iff {μ : {μ : d.Partition // μ.parts.card ≤ min m n}}
    {P : homogeneousSubmodule (Fin m × Fin n) k d} :
    cauchyProjector k m n d μ P = P ↔ P ∈ cauchySummand k m n d μ := by
  rw [← range_cauchyProjector]
  exact (LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem_cauchyProjector μ)).symm

/-- **The Cauchy projectors commute with the action of `GL_m(k) × GL_n(k)`.** -/
theorem cauchyProjector_comp_rectangularHomogeneousMatrixRep
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (g : GL (Fin m) k × GL (Fin n) k) :
    cauchyProjector k m n d μ ∘ₗ rectangularHomogeneousMatrixRep d g =
      rectangularHomogeneousMatrixRep d g ∘ₗ cauchyProjector k m n d μ :=
  endomorphism_ext fun x ↦ by
    have h := (cauchyDecomposition k m n d).toIntertwiningMap.isIntertwining _ _ g
    simp only [Representation.Equiv.coe_toIntertwiningMap] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h, cauchyProjector_cauchyDecomposition,
      cauchyProjector_cauchyDecomposition, ← h]
    congr 1
    simp [Representation.directSum_apply, ← DirectSum.apply_eq_component]

/-- The summands are stable under the action of `GL_m(k) × GL_n(k)`. -/
theorem rectangularHomogeneousMatrixRep_apply_mem_cauchySummand
    {μ : {μ : d.Partition // μ.parts.card ≤ min m n}} (g : GL (Fin m) k × GL (Fin n) k)
    {P : homogeneousSubmodule (Fin m × Fin n) k d} (hP : P ∈ cauchySummand k m n d μ) :
    rectangularHomogeneousMatrixRep d g P ∈ cauchySummand k m n d μ := by
  rw [← cauchyProjector_apply_eq_self_iff] at hP ⊢
  rw [← LinearMap.comp_apply, cauchyProjector_comp_rectangularHomogeneousMatrixRep,
    LinearMap.comp_apply, hP]

end Summand

section HighestMinor

/-- The exponents of the leading minors in the highest minor vector of a partition `μ`. Write
`μ_a` for the `a`-th largest part of `μ`, counting from `0`, with `μ_a = 0` once `a` reaches the
number of parts. The minor on the first `a + 1` rows and columns appears with exponent
`μ_a - μ_{a+1}` when `a + 1 < min m n`, and the last minor, `a + 1 = min m n`, with exponent `μ_a`:
only the first `min m n` parts are recorded. So when `μ` has at most `min m n` parts, as for the
Cauchy summands, the exponents are the differences `μ_a - μ_{a+1}` of consecutive parts. -/
def cauchyLeadingMinorExponent (m n : ℕ) {d : ℕ} (μ : d.Partition) : Fin (min m n) → ℕ :=
  leadingMinorExponent fun a : Fin (min m n) ↦ (YoungDiagram.ofPartition μ).rowLen a

/-- `cauchyLeadingMinorExponent m n μ` is the leading minor exponent of the row lengths of the
first `min m n` rows of the Young diagram of `μ`. -/
theorem cauchyLeadingMinorExponent_def (m n : ℕ) {d : ℕ} (μ : d.Partition) :
    cauchyLeadingMinorExponent m n μ =
      leadingMinorExponent fun a : Fin (min m n) ↦ (YoungDiagram.ofPartition μ).rowLen a :=
  (rfl)

/-- The leading minor product with exponents `cauchyLeadingMinorExponent m n μ` has weight the
parts `μ_a` of `μ`. -/
@[simp]
theorem leadingMinorWeight_cauchyLeadingMinorExponent {m n d : ℕ} (μ : d.Partition) :
    leadingMinorWeight (cauchyLeadingMinorExponent m n μ) =
      fun a : Fin (min m n) ↦ (YoungDiagram.ofPartition μ).rowLen a :=
  leadingMinorWeight_leadingMinorExponent fun _ _ h ↦ (YoungDiagram.ofPartition μ).rowLen_anti _ _ h

/-- When `μ` has at most `min m n` parts, the parts recorded by `cauchyLeadingMinorExponent` add
up to `d`. -/
theorem sum_leadingMinorWeight_cauchyLeadingMinorExponent {m n d : ℕ} {μ : d.Partition}
    (hμ : μ.parts.card ≤ min m n) :
    ∑ a, leadingMinorWeight (cauchyLeadingMinorExponent m n μ) a = d := by
  rw [leadingMinorWeight_cauchyLeadingMinorExponent]
  exact YoungDiagram.sum_fin_rowLen_ofPartition hμ

/-- **The highest minor vector** `Δ_μ = ∏_a Δ_a ^ (μ_a - μ_{a+1})` of a partition `μ` of `d` with
at most `min m n` parts, the product of the leading principal minors `Δ_a` of the generic
`m × n` matrix weighted by the differences of the parts of `μ`, as a degree-`d` form. -/
noncomputable def cauchyHighestMinor (k : Type*) [CommRing k] (m n d : ℕ)
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    homogeneousSubmodule (Fin m × Fin n) k d :=
  ⟨rectangularLeadingMinorProd k (cauchyLeadingMinorExponent m n μ.val), by
    have h := isHomogeneous_rectangularLeadingMinorProd (R := k)
      (cauchyLeadingMinorExponent m n μ.val)
    rwa [sum_leadingMinorWeight_cauchyLeadingMinorExponent μ.property] at h⟩

/-- The highest minor vector is the product of leading minors with the exponents
`cauchyLeadingMinorExponent m n μ`. -/
@[simp]
theorem coe_cauchyHighestMinor (k : Type*) [CommRing k] {m n d : ℕ}
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    (cauchyHighestMinor k m n d μ : MvPolynomial (Fin m × Fin n) k) =
      rectangularLeadingMinorProd k (cauchyLeadingMinorExponent m n μ.val) :=
  (rfl)

/-- The highest minor vector is nonzero. -/
theorem cauchyHighestMinor_ne_zero (k : Type*) [CommRing k] [Nontrivial k] {m n d : ℕ}
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) : cauchyHighestMinor k m n d μ ≠ 0 :=
  fun h ↦ rectangularLeadingMinorProd_ne_zero (R := k) (cauchyLeadingMinorExponent m n μ.val) <| by
    rw [← coe_cauchyHighestMinor, h, ZeroMemClass.coe_zero]

/-- **The Borel subgroups scale the highest minor vector by the weight `μ`**: a pair `(g, h)` of
invertible upper triangular matrices multiplies `Δ_μ` by `∏_a (g_aa h_aa) ^ μ_a`. -/
theorem rectangularHomogeneousMatrixRep_cauchyHighestMinor {k : Type*} [CommRing k] {m n d : ℕ}
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) {g : GL (Fin m) k} {h : GL (Fin n) k}
    (hg : (g : Matrix (Fin m) (Fin m) k).IsUpperTriangular)
    (hh : (h : Matrix (Fin n) (Fin n) k).IsUpperTriangular) :
    rectangularHomogeneousMatrixRep d (g, h) (cauchyHighestMinor k m n d μ) =
      (∏ a : Fin (min m n), ((g : Matrix (Fin m) (Fin m) k) (Fin.castLE (min_le_left m n) a)
          (Fin.castLE (min_le_left m n) a) * (h : Matrix (Fin n) (Fin n) k)
          (Fin.castLE (min_le_right m n) a) (Fin.castLE (min_le_right m n) a)) ^
        (YoungDiagram.ofPartition μ.val).rowLen a) • cauchyHighestMinor k m n d μ :=
  Subtype.ext <| by
    rw [coe_rectangularHomogeneousMatrixRep_apply, polynomialAction_kronecker, SetLike.val_smul,
      coe_cauchyHighestMinor, aeval_rectangularLeadingMinorProd_transpose_mul_mul hg hh,
      leadingMinorWeight_cauchyLeadingMinorExponent]

/-- The value of the weight character of the shape of `μ` on the diagonal of an upper triangular
matrix `b` of size `N ≥ min m n` is the product of the leading diagonal entries `b_aa ^ μ_a`,
`a < min m n`; the diagonal entries further down have exponent `0`. -/
private theorem coe_weightChar_weightOfShape_diag {k : Type*} [CommRing k] {m n d N : ℕ}
    {μ : d.Partition} (hμ : μ.parts.card ≤ min m n) (hN : min m n ≤ N)
    (b : upperTriangularGroup (Fin N) k) :
    ((weightChar k (weightOfShape N (YoungDiagram.ofPartition μ)).val
        (UpperTriangularGroup.diag b) : kˣ) : k) =
      ∏ a : Fin (min m n), ((b : GL (Fin N) k) : Matrix (Fin N) (Fin N) k)
        (Fin.castLE hN a) (Fin.castLE hN a) ^ (YoungDiagram.ofPartition μ).rowLen a := by
  simp only [weightChar_apply, torusCharacter_def, Units.coe_prod, weightOfShape_apply,
    zpow_natCast, Units.val_pow_eq_pow_val, UpperTriangularGroup.diag_apply_val]
  refine (Fintype.prod_of_injective _ (Fin.castLE_injective hN) _ _
    (fun i hi ↦ ?_) fun _ ↦ rfl).symm
  have hle : min m n ≤ (i : ℕ) := not_lt.mp fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
  rw [YoungDiagram.rowLen_eq_zero_iff.mpr
    ((YoungDiagram.colLen_zero_ofPartition μ).trans_le (hμ.trans hle)), pow_zero]

/-- **The highest minor vector spans the joint Borel weight-`μ` line**: a degree-`d` form is a
multiple of `Δ_μ` exactly when every pair `(g, h)` of invertible upper triangular matrices
multiplies it by `∏_a (g_aa h_aa) ^ μ_a`. -/
theorem mem_span_cauchyHighestMinor_iff {k : Type*} [Field k] [Infinite k] {m n d : ℕ}
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    {P : homogeneousSubmodule (Fin m × Fin n) k d} :
    P ∈ Submodule.span k {cauchyHighestMinor k m n d μ} ↔
      ∀ (g : GL (Fin m) k) (h : GL (Fin n) k),
        (g : Matrix (Fin m) (Fin m) k).IsUpperTriangular →
        (h : Matrix (Fin n) (Fin n) k).IsUpperTriangular →
        rectangularHomogeneousMatrixRep d (g, h) P =
          (∏ a : Fin (min m n), ((g : Matrix (Fin m) (Fin m) k) (Fin.castLE (min_le_left m n) a)
              (Fin.castLE (min_le_left m n) a) * (h : Matrix (Fin n) (Fin n) k)
              (Fin.castLE (min_le_right m n) a) (Fin.castLE (min_le_right m n) a)) ^
            (YoungDiagram.ofPartition μ.val).rowLen a) • P := by
  have hspan : P ∈ Submodule.span k {cauchyHighestMinor k m n d μ} ↔
      (P : MvPolynomial (Fin m × Fin n) k) ∈
        Submodule.span k {(cauchyHighestMinor k m n d μ : MvPolynomial (Fin m × Fin n) k)} := by
    simp only [Submodule.mem_span_singleton, ← SetLike.val_smul, SetLike.coe_eq_coe]
  rw [hspan, coe_cauchyHighestMinor, mem_span_rectangularLeadingMinorProd_iff,
    leadingMinorWeight_cauchyLeadingMinorExponent]
  refine forall₂_congr fun g h ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← SetLike.coe_eq_coe, coe_rectangularHomogeneousMatrixRep_apply, polynomialAction_kronecker,
    SetLike.val_smul]

variable {m n d : ℕ}
variable {k : Type*} [Field k] [CharZero k]

/-- **The highest minor vector of `μ` lies in the Cauchy summand of `μ`.** Together with
`TauCeti.mem_span_cauchyHighestMinor_iff`, this says that `k Δ_μ` is the joint highest weight line
of the summand of `μ`. -/
theorem cauchyHighestMinor_mem_cauchySummand
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    cauchyHighestMinor k m n d μ ∈ cauchySummand k m n d μ := by
  set D := YoungDiagram.ofPartition μ.val
  have hD : D.colLen 0 ≤ min m n := by rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.property
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := k) (hD.trans (min_le_left m n)))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := k) (hD.trans (min_le_right m n)))
  set F := cauchyDecomposition k m n d (DirectSum.lof k _ _ μ (v ⊗ₜ w))
  -- `F` is a nonzero form which the two upper triangular groups scale by the weight of `μ`, so it
  -- is a nonzero multiple of `Δ_μ`.
  have hspan : F ∈ Submodule.span k {cauchyHighestMinor k m n d μ} := by
    refine (mem_span_cauchyHighestMinor_iff μ).mpr fun g h hg hh ↦ ?_
    have hgv := apply_eq_weightChar_diag_smul hv
      (fun _ _ hij c ↦ weylRepOfShape_apply_transvectionUnit_eq_self D hij hv c)
      ⟨g, UpperTriangularGroup.mem_iff.mpr hg⟩
    have hhw := apply_eq_weightChar_diag_smul hw
      (fun _ _ hij c ↦ weylRepOfShape_apply_transvectionUnit_eq_self D hij hw c)
      ⟨h, UpperTriangularGroup.mem_iff.mpr hh⟩
    have hint := (cauchyDecomposition k m n d).toIntertwiningMap.isIntertwining _ _ (g, h)
      (DirectSum.lof k _ _ μ (v ⊗ₜ w))
    simp only [Representation.Equiv.coe_toIntertwiningMap, Representation.directSum_apply,
      DirectSum.lmap_lof, Representation.externalTensor_apply_tmul] at hint
    rw [hgv, hhw, TensorProduct.smul_tmul_smul, map_smul, map_smul] at hint
    rw [← hint, coe_weightChar_weightOfShape_diag μ.property (min_le_left m n),
      coe_weightChar_weightOfShape_diag μ.property (min_le_right m n), ← Finset.prod_mul_distrib]
    simp only [mul_pow]
    rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hspan
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact cauchyDecomposition_lof_tmul_ne_zero hv0 hw0 (ha.symm.trans (zero_smul k _))
  have hΔ : cauchyHighestMinor k m n d μ = a⁻¹ • F := by
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  rw [hΔ]
  exact Submodule.smul_mem _ _ (cauchyDecomposition_lof_mem_cauchySummand μ _)

/-- The projector of `μ` fixes the highest minor vector of `μ`. -/
@[simp]
theorem cauchyProjector_cauchyHighestMinor (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    cauchyProjector k m n d μ (cauchyHighestMinor k m n d μ) = cauchyHighestMinor k m n d μ :=
  cauchyProjector_apply_eq_self_iff.mpr (cauchyHighestMinor_mem_cauchySummand μ)

/-- The projectors of the other shapes kill the highest minor vector of `μ`. -/
@[simp]
theorem cauchyProjector_cauchyHighestMinor_of_ne
    {μ ν : {μ : d.Partition // μ.parts.card ≤ min m n}} (h : μ ≠ ν) :
    cauchyProjector k m n d ν (cauchyHighestMinor k m n d μ) = 0 :=
  cauchyProjector_apply_eq_zero_of_mem_cauchySummand h (cauchyHighestMinor_mem_cauchySummand μ)

end HighestMinor

end TauCeti
