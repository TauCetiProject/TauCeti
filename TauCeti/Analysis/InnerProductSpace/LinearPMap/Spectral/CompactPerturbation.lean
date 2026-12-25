/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Compact
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.RelativeCompact
import TauCeti.Analysis.Normed.Operator.LinearPMap.Fredholm
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Weyl's theorem: compact perturbations preserve the essential spectrum

Let `A` and `B` be self-adjoint operators on a complex Hilbert space. **Weyl's theorem** says that
if their resolvents differ by a compact operator at one common point `z` of their resolvent sets,
then `A` and `B` have the same essential spectrum
(`IsSelfAdjoint.essentialSpectrum_eq_of_isCompactOperator_resolvent_sub`).

The proof goes through bounded Fredholm operators. For a self-adjoint `A` with `z` in its resolvent
set, a complex number `w` lies outside the essential spectrum of `A` exactly when the bounded
operator `1 - (z - w) R_A(z)` is Fredholm
(`IsSelfAdjoint.notMem_essentialSpectrum_iff_isFredholm_one_sub_smul_resolvent`): this operator is
the shift `w I - A` composed with the resolvent, and the essential spectrum is where that shift
fails to be Fredholm. If `R_A(z) - R_B(z)` is compact, the operators `1 - (z - w) R_A(z)` and
`1 - (z - w) R_B(z)` differ by a compact operator, so they are Fredholm together.

Two consequences follow. A symmetric `A`-compact perturbation `V` leaves the essential spectrum
unchanged, `σ_ess(A + V) = σ_ess(A)` (`IsSelfAdjoint.essentialSpectrum_add_of_isRelativelyCompact`),
because the resolvents of `A + V` and `A` differ by a compact operator at `i`. In particular so does
a bounded compact self-adjoint perturbation
(`IsSelfAdjoint.essentialSpectrum_vadd_of_isCompactOperator`). Only the essential spectrum is
preserved: the discrete eigenvalues can move.

## Main results

* `IsSelfAdjoint.notMem_essentialSpectrum_iff_isFredholm_one_sub_smul_resolvent`: the essential
  spectrum through a resolvent.
* `IsSelfAdjoint.essentialSpectrum_eq_of_isCompactOperator_resolvent_sub`: Weyl's theorem.
* `IsSelfAdjoint.essentialSpectrum_add_of_isRelativelyCompact`: invariance under symmetric
  relatively compact perturbations.
* `IsSelfAdjoint.essentialSpectrum_vadd_of_isCompactOperator`: invariance under compact
  self-adjoint bounded perturbations.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, §6.4, Theorem 6.19, and §6.5, Lemma 6.23.
* T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer (1976), Theorem IV.5.35.
-/

public section

open LinearPMap

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →ₗ.[ℂ] H} {z : ℂ}

/-- **The essential spectrum through a resolvent.** For a self-adjoint operator `A` and a point `z`
of its resolvent set, a complex number `w` lies outside the essential spectrum of `A` exactly when
the bounded operator `1 - (z - w) R_A(z)` is Fredholm. -/
theorem notMem_essentialSpectrum_iff_isFredholm_one_sub_smul_resolvent (hA : IsSelfAdjoint A)
    (hz : z ∈ A.continuousResolventSet) (w : ℂ) :
    w ∉ A.essentialSpectrum ↔ (1 - (z - w) • A.resolvent z).IsFredholm := by
  rw [hA.notMem_essentialSpectrum_iff, isFredholm_one_sub_smul_resolvent_iff hz]
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
  rw [← range_one_sub_smul_resolvent hz]
  exact ((isFredholm_one_sub_smul_resolvent_iff hz w).2 h).isClosed_range

/-- **Weyl's theorem.** Self-adjoint operators whose resolvents differ by a compact operator at one
common point of their resolvent sets have the same essential spectrum. -/
theorem essentialSpectrum_eq_of_isCompactOperator_resolvent_sub (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hzA : z ∈ A.continuousResolventSet)
    (hzB : z ∈ B.continuousResolventSet)
    (hK : IsCompactOperator (A.resolvent z - B.resolvent z)) :
    A.essentialSpectrum = B.essentialSpectrum := by
  ext w
  rw [← not_iff_not, hA.notMem_essentialSpectrum_iff_isFredholm_one_sub_smul_resolvent hzA,
    hB.notMem_essentialSpectrum_iff_isFredholm_one_sub_smul_resolvent hzB]
  -- The two bounded operators differ by `(z - w) (R_A(z) - R_B(z))`, a compact operator.
  have hdiff : (1 - (z - w) • B.resolvent z) - (1 - (z - w) • A.resolvent z) =
      (z - w) • (A.resolvent z - B.resolvent z) := by
    rw [smul_sub]
    abel
  have hK' : IsCompactOperator ⇑((1 - (z - w) • B.resolvent z) -
      (1 - (z - w) • A.resolvent z)) := by
    rw [hdiff, FunLike.coe_smul]
    exact hK.smul (z - w)
  refine ⟨fun h ↦ h.of_isCompactOperator_sub hK', fun h ↦ h.of_isCompactOperator_sub ?_⟩
  rw [← neg_sub, FunLike.coe_neg]
  exact hK'.neg

/-- **Weyl's theorem for relatively compact perturbations.** If `A` is self-adjoint and `V` is
symmetric and `A`-compact, then `A + V` has the same essential spectrum as `A`. -/
theorem essentialSpectrum_add_of_isRelativelyCompact (hA : IsSelfAdjoint A) {V : H →ₗ.[ℂ] H}
    (hV : V.IsFormalAdjoint V) (hAV : V.IsRelativelyCompact A) :
    (A + V).essentialSpectrum = A.essentialSpectrum := by
  have hI : RCLike.im Complex.I ≠ 0 := by simp
  have hAV' := hA.add_of_isRelativelyCompact hV hAV
  exact hAV'.essentialSpectrum_eq_of_isCompactOperator_resolvent_sub hA
    (hAV'.mem_continuousResolventSet_of_im_ne_zero hI)
    (hA.mem_continuousResolventSet_of_im_ne_zero hI)
    (hA.isCompactOperator_resolvent_add_sub_of_isRelativelyCompact hV hAV hI)

/-- **Weyl's theorem for bounded compact perturbations.** Adding a compact self-adjoint bounded
operator `T` to a self-adjoint operator `A` does not change its essential spectrum. -/
theorem essentialSpectrum_vadd_of_isCompactOperator (hA : IsSelfAdjoint A) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hK : IsCompactOperator T) :
    ((T : H →ₗ[ℂ] H) +ᵥ A).essentialSpectrum = A.essentialSpectrum := by
  rw [vadd_eq_add_toPMap_top]
  exact hA.essentialSpectrum_add_of_isRelativelyCompact
    (isSelfAdjoint_toPMap_top hT).isFormalAdjoint (hK.isRelativelyCompact_toPMap le_top)

end IsSelfAdjoint
