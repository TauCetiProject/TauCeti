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

/-!
# Extension of scalars of centralizers in Lie algebras

Let `A` be a flat algebra over a commutative ring `R`, and let `s` be a subset of a Lie algebra `L`
over `R` whose span is finitely generated. Then the extension of scalars of the centralizer of `s`
is the centralizer of the elements `1 ⊗ y`, for `y ∈ s`. For a single element this is
`LieAlgebra.ExtendScalars.mem_baseChange_ker_toEnd_iff`.

## Main results

* `LieSubalgebra.mem_baseChange_centralizer_iff`: the extension of the centralizer of `s` consists
  of the elements that commute with every `1 ⊗ y`, for `y ∈ s`.
* `LieSubalgebra.baseChange_centralizer`: the same statement as an equality of Lie subalgebras.
-/

public section

open LieAlgebra.ExtendScalars
open scoped TensorProduct

namespace LieSubalgebra

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]
  [Module.Flat R A]

private theorem mem_baseChange_centralizer_finset_iff (t : Finset L) {x : A ⊗[R] L} :
    x ∈ (centralizer R (t : Set L)).baseChange A ↔ ∀ y ∈ t, ⁅(1 : A) ⊗ₜ[R] y, x⁆ = 0 := by
  classical
  rw [mem_baseChange_iff]
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, centralizer_empty, top_toSubmodule]
    simp
  | insert a t _ ih =>
    have h : (TauCeti.lieAnnihilator R L a).toSubmodule = (LieModule.toEnd R L L a).ker := by
      ext
      exact TauCeti.mem_lieAnnihilator_iff_lie_eq_zero R L
    rw [Finset.coe_insert, centralizer_insert, inf_toSubmodule, h, Submodule.baseChange_inf_of_flat,
      Submodule.mem_inf, mem_baseChange_ker_toEnd_iff, ih, Finset.forall_mem_insert]

/-- **The extension of a centralizer, elementwise.** Over a flat coefficient algebra, and for a
subset `s` of `L` whose span is finitely generated, an element of `A ⊗ L` lies in the extension of
the centralizer of `s` exactly when it commutes with every `1 ⊗ y` for `y ∈ s`. -/
theorem mem_baseChange_centralizer_iff {s : Set L} (hs : (Submodule.span R s).FG) {x : A ⊗[R] L} :
    x ∈ (centralizer R s).baseChange A ↔ ∀ y ∈ s, ⁅(1 : A) ⊗ₜ[R] y, x⁆ = 0 := by
  -- The centralizer of `s` is that of a finite subset `t` with the same span.
  obtain ⟨t, hts, hst⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp hs
  have ht : s ⊆ centralizer R (centralizer R (t : Set L) : Set L) := by
    have h : Submodule.span R s ≤
        (centralizer R (centralizer R (t : Set L) : Set L)).toSubmodule := by
      rw [hst]
      exact Submodule.span_le.mpr (subset_centralizer_comm.mp subset_rfl)
    exact fun y hy ↦ h (Submodule.subset_span hy)
  have h : centralizer R s = centralizer R (t : Set L) :=
    (centralizer_antitone R hts).antisymm (subset_centralizer_comm.mp ht)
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

end LieSubalgebra
