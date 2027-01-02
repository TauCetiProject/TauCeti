/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
public import TauCeti.Algebra.Lie.Subalgebra.Centralizer
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Extension of scalars of centralizers in Lie algebras

Let `A` be an algebra over a commutative ring `R`, and let `s` be a subset of a Lie algebra `L` over
`R`. Then the extension of scalars of the centralizer of `s` is the centralizer of the elements
`1 ⊗ y`, for `y ∈ s`, in two cases: if `A` is flat and the span of `s` is finitely generated, and if
`A` is projective as a module, for example if `R` is a field. For a single element and flat `A` this
is `LieAlgebra.ExtendScalars.mem_baseChange_ker_toEnd_iff`. For projective `A`,
`Submodule.mem_baseChange_restrictedRootSpace_iff` is the analogue for the joint eigenspaces of a
submodule `𝔞`, of which the centralizer of `𝔞` is the one with eigenvalue zero
(`Submodule.restrictedRootSpace_zero_eq_centralizer`).

## Main results

* `LieSubalgebra.mem_baseChange_centralizer_iff`: the extension of the centralizer of `s` consists
  of the elements that commute with every `1 ⊗ y`, for `y ∈ s`, if `A` is flat and the span of `s`
  is finitely generated.
* `LieSubalgebra.mem_baseChange_centralizer_iff_of_projective`: the same for every `s`, if `A` is
  projective.
* `LieSubalgebra.baseChange_centralizer`, `LieSubalgebra.baseChange_centralizer_of_projective`: the
  same statements as equalities of Lie subalgebras.
-/

public section

open LieAlgebra.ExtendScalars
open scoped TensorProduct

namespace LieSubalgebra

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]

section Flat

variable [Module.Flat R A]

private theorem mem_baseChange_centralizer_finset_iff (t : Finset L) {x : A ⊗[R] L} :
    x ∈ (centralizer R (t : Set L)).baseChange A ↔ ∀ y ∈ t, ⁅(1 : A) ⊗ₜ[R] y, x⁆ = 0 := by
  rw [mem_baseChange_iff, toSubmodule_centralizer_eq_iInf_ker_ad, Submodule.baseChange_iInf_of_flat,
    Submodule.mem_iInf]
  simp only [LieAlgebra.ad_eq_toEnd, mem_baseChange_ker_toEnd_iff, Subtype.forall, Finset.mem_coe]

/-- **The extension of a centralizer, elementwise.** Over a flat coefficient algebra, and for a
subset `s` of `L` whose span is finitely generated, an element of `A ⊗ L` lies in the extension of
the centralizer of `s` exactly when it commutes with every `1 ⊗ y` for `y ∈ s`. -/
theorem mem_baseChange_centralizer_iff {s : Set L} (hs : (Submodule.span R s).FG) {x : A ⊗[R] L} :
    x ∈ (centralizer R s).baseChange A ↔ ∀ y ∈ s, ⁅(1 : A) ⊗ₜ[R] y, x⁆ = 0 := by
  -- The centralizer of `s` is that of a finite subset `t` with the same span.
  obtain ⟨t, hts, hst⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp hs
  have h : centralizer R s = centralizer R (t : Set L) := by
    rw [← centralizer_span, hst, centralizer_span]
  refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
  · refine mem_baseChange_ker_toEnd_iff.mp (Submodule.baseChange_mono A (fun z hz ↦ ?_)
      (mem_baseChange_iff.mp hx))
    exact mem_centralizer_iff.mp hz y hy
  · rw [h, mem_baseChange_centralizer_finset_iff]
    exact fun y hy ↦ hx y (hts hy)

variable (A) in
/-- **The centralizer commutes with flat extension of scalars**, for a subset whose span is finitely
generated. -/
theorem baseChange_centralizer {s : Set L} (hs : (Submodule.span R s).FG) :
    (centralizer R s).baseChange A = centralizer A ((fun y ↦ (1 : A) ⊗ₜ[R] y) '' s) := by
  ext x
  rw [mem_baseChange_centralizer_iff hs, mem_centralizer_iff, Set.forall_mem_image]

end Flat

section Projective

variable [Module.Projective R A]

/-- **The extension of a centralizer, elementwise**, over a coefficient algebra that is projective
as a module, for example over any algebra over a field: for every subset `s` of `L`, an element of
`A ⊗ L` lies in the extension of the centralizer of `s` exactly when it commutes with every `1 ⊗ y`
for `y ∈ s`. -/
theorem mem_baseChange_centralizer_iff_of_projective {s : Set L} {x : A ⊗[R] L} :
    x ∈ (centralizer R s).baseChange A ↔ ∀ y ∈ s, ⁅(1 : A) ⊗ₜ[R] y, x⁆ = 0 := by
  rw [mem_baseChange_iff, toSubmodule_centralizer_eq_iInf_ker_ad,
    Submodule.baseChange_iInf_of_projective, Submodule.mem_iInf]
  simp only [LieAlgebra.ad_eq_toEnd, mem_baseChange_ker_toEnd_iff, Subtype.forall]

variable (A) in
/-- **The centralizer commutes with projective extension of scalars**, for every subset. -/
theorem baseChange_centralizer_of_projective (s : Set L) :
    (centralizer R s).baseChange A = centralizer A ((fun y ↦ (1 : A) ⊗ₜ[R] y) '' s) := by
  ext x
  rw [mem_baseChange_centralizer_iff_of_projective, mem_centralizer_iff, Set.forall_mem_image]

end Projective

end LieSubalgebra
