/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField

import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Units
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Surjectivity is detected on the completed residue fields

Let `A` be a commutative Banach ring, with Berkovich spectrum `M(A)` and completed residue fields
`ℋ(x)`. An `A`-linear map `f : M → N` with `N` finite is surjective iff its algebraic base change
`ℋ(x) ⊗[A] M → ℋ(x) ⊗[A] N` is surjective for every `x ∈ M(A)`
(`TauCeti.Spectrum.surjective_iff_forall_surjective_baseChange`). Hence a finite module is zero iff
all its fibres `ℋ(x) ⊗[A] N` are zero
(`TauCeti.Spectrum.subsingleton_iff_forall_subsingleton_tensorProduct`), and a subset generates a
finite module iff its image spans every fibre
(`TauCeti.Spectrum.span_eq_top_iff_forall_span_image_eq_top`).

The norm of `A` need not be nonarchimedean, and the modules carry no topology. Completeness of `A`
is used only through the summability of geometric series, so this is what the statements assume.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, Lemma 2.3.12.
-/

public section

open scoped TensorProduct MulRingSeminorm

namespace TauCeti.Spectrum

variable {A M N : Type*} [NormedCommRing A] [HasSummableGeomSeries A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- For every maximal ideal `m` of `A` there is a point `x` of the Berkovich spectrum with
`m • ℋ(x) ≠ ℋ(x)`. -/
private theorem exists_smul_top_residueField_ne_top (m : Ideal A) (hm : m.IsMaximal) :
    ∃ x : Spectrum A, m • (⊤ : Submodule A x.toMulRingSeminorm.ResidueField) ≠ ⊤ := by
  obtain ⟨x, rfl⟩ := exists_ker_toMulRingSeminorm_eq m
  refine ⟨x, Ideal.smul_top_ne_top_of_le_ker_algebraMap fun a ha ↦ ?_⟩
  rw [RingHom.mem_ker, MulRingSeminorm.algebraMap_residueField_apply, ← RingHom.mem_ker,
    MulRingSeminorm.ker_residueMap]
  exact ha

/-- A finite module over a normed commutative ring with summable geometric series, for example a
commutative Banach ring, is zero iff its base change to the completed residue field of every point
of the Berkovich spectrum is zero. -/
theorem subsingleton_iff_forall_subsingleton_tensorProduct [Module.Finite A N] :
    Subsingleton N ↔
      ∀ x : Spectrum A, Subsingleton (x.toMulRingSeminorm.ResidueField ⊗[A] N) :=
  Module.subsingleton_iff_forall_subsingleton_tensorProduct exists_smul_top_residueField_ne_top

/-- **Surjectivity is detected on the completed residue fields.** Let `A` be a normed
commutative ring with summable geometric series, for example a commutative Banach ring. An
`A`-linear map `f : M → N` with `N` finite is surjective iff its base change to the completed
residue field of every point of the Berkovich spectrum is surjective. -/
theorem surjective_iff_forall_surjective_baseChange [Module.Finite A N] (f : M →ₗ[A] N) :
    Function.Surjective f ↔ ∀ x : Spectrum A,
      Function.Surjective (f.baseChange x.toMulRingSeminorm.ResidueField) := by
  simp_rw [LinearMap.baseChange_eq_lTensor]
  exact LinearMap.surjective_iff_forall_surjective_lTensor
    (P := fun x : Spectrum A ↦ x.toMulRingSeminorm.ResidueField)
    exists_smul_top_residueField_ne_top f

/-- A subset `s` of a finite module `N` over a normed commutative ring with summable geometric
series, for example a commutative Banach ring, generates `N` iff, for every point `x` of the
Berkovich spectrum, the elements `1 ⊗ n` with `n ∈ s` span the base change of `N` to the completed
residue field of `x`. -/
theorem span_eq_top_iff_forall_span_image_eq_top [Module.Finite A N] (s : Set N) :
    Submodule.span A s = ⊤ ↔ ∀ x : Spectrum A,
      Submodule.span x.toMulRingSeminorm.ResidueField
        (TensorProduct.mk A x.toMulRingSeminorm.ResidueField N 1 '' s) = ⊤ := by
  simp_rw [← Submodule.baseChange_span, Submodule.baseChange, LinearMap.range_eq_top,
    ← surjective_iff_forall_surjective_baseChange]
  rw [← LinearMap.range_eq_top, Submodule.range_subtype]

end TauCeti.Spectrum
