/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion

/-!
# Quotients of extensions of affine groups

Let `1 → N → F → D → 1` be an extension of affine groups over a field, and let `K` be the kernel of
a quotient map `N → V`. If `K` is normal in `F`, then `F ⧸ K` is an extension of `D` by `V`. This
file proves this in coordinates, for any quotient map `F → E` with kernel `K`. No finiteness or
reducedness hypothesis is needed.

## Main declarations

* `TauCeti.CommHopfAlgCat.exists_isShortExact_of_kernelHopfIdeal_eq_comapOfSurjective`: the
  extension `1 → V → F ⧸ K → D → 1`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, exact sequences of algebraic groups.
-/

public section

open CategoryTheory
open _root_.CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- **The quotient of an extension by a subgroup of the kernel is an extension.** Let `p` represent
a homomorphism from `F` onto `Spec D` with kernel `N`, let `X` represent a quotient map from `N` to
a group `V`, and let `j` represent the quotient of `F` by the kernel `K` of `X`. Then `F ⧸ K` is an
extension of `Spec D` by `V`. Its quotient map `p₁` and its inclusion `i` are induced by those of
the given extension: `F → Spec D` is the composite `F → F ⧸ K → Spec D`, and the composites
`N → V → F ⧸ K` and `N → F → F ⧸ K` agree. -/
theorem exists_isShortExact_of_kernelHopfIdeal_eq_comapOfSurjective
    {F D E V : _root_.CommHopfAlgCat.{u} k} {I : HopfIdeal k F}
    (p : D ⟶ F) (hp : Function.Injective p.hom) (hpI : kernelHopfIdeal p = I)
    (X : V ⟶ quotient F I) (hX : X.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (j : E ⟶ F) (hj : j.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hjK : kernelHopfIdeal j =
      (kernelHopfIdeal X).comapOfSurjective (mkQuotient F I).hom (mkQuotient_surjective F I)) :
    ∃ (p₁ : D ⟶ E) (i : E ⟶ V), p₁ ≫ j = p ∧ i ≫ X = j ≫ mkQuotient F I ∧ IsShortExact p₁ i := by
  obtain ⟨p₁, hp₁, -⟩ :=
    (existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat j p hj).mpr (by
      rw [hpI, hjK]
      exact le_comapOfSurjective_mkQuotient _)
  have hjq : kernelHopfIdeal (j ≫ mkQuotient F I) = kernelHopfIdeal X := by
    rw [kernelHopfIdeal_comp, hjK, HopfIdeal.map_comapOfSurjective]
  obtain ⟨i, hi, -⟩ :=
    (existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat X _ hX).mpr hjq.le
  have hp₁inj : Function.Injective p₁.hom := by
    rw [← hp₁, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at hp
    exact hp.of_comp
  refine ⟨p₁, i, hp₁, hi, p₁.faithfullyFlat_of_injective hp₁inj, ?_, ?_⟩
  · rw [_root_.CommHopfAlgCat.Hom.surjective_iff_kernelHopfIdeal_eq_augmentation]
    apply HopfIdeal.map_injective_of_faithfullyFlat X.hom hX
    beta_reduce
    rw [← kernelHopfIdeal_comp, hi, hjq, kernelHopfIdeal_def]
  · ext x
    have h1 : i.hom x = 0 ↔ j.hom x ∈ I := by
      rw [← mkQuotient_eq_zero_iff F I, ← map_eq_zero_iff X.hom hX.injective]
      exact (congrArg (· = 0) congr($(hi).hom x)).to_iff
    have h2 : j.hom x ∈ I ↔ x ∈ kernelHopfIdeal p₁ := by
      rw [← hpI, ← hp₁, kernelHopfIdeal_comp]
      exact HopfIdeal.mem_map_iff_of_faithfullyFlat j.hom hj
    exact h1.trans h2

end TauCeti.CommHopfAlgCat
