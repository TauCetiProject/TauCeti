/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.PrModule.BaseChange
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.PrModule
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.BaseChange
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Algebra

/-!
# Systems of eigenvalues on Riesz–Coleman summands under extension of scalars

Let `u` be a `(Pr)`-compact operator on a Banach space `M` over a complete ultrametric field `K`,
let `E` be a Riesz–Coleman projection of `u` for a polynomial `Q ≠ 0`, and let a commutative
`K`-algebra `A` act on `M` by continuous operators `ρ a` commuting with `u`, as a Hecke algebra
does on a space of overconvergent forms. The finite-dimensional summand `range E` carries the
systems of eigenvalues of `A`: the `K`-algebra homomorphisms `χ : A →ₐ[K] K` for which some
nonzero vector `v` of `range E` satisfies `ρ a v = χ a • v` for every `a`. Systems of eigenvalues
with values in an extension `L` of `K` live on the summand of the extended operator.

This file compares these systems before and after completed extension of scalars along
`α : L ⊗̂_K M ≃L[L] N`, where `L` is a complete nonarchimedean field over `K`. The summand of the
extended operator is `range (E.completedBaseChange α α)`, the algebra acts through
`(ρ a).completedBaseChange α α`, and:

* a `K`-algebra homomorphism `φ : A →ₐ[K] L` is a system of eigenvalues on the extended summand
  exactly when it vanishes on every `a` with `ρ a = 0` on `range E`, that is on the annihilator of
  `range E` in `A`. The condition involves only the original summand and the kernel of `φ`; in
  particular, whether `φ` occurs does not change when `L` is replaced by a further extension;
* a system of eigenvalues `χ : A →ₐ[K] K` with values in `K` occurs on the extended summand
  exactly when it occurs on the original one.

The comparison holds for any continuous idempotent `E` whose range is finite-dimensional, with
its module topology, and is invariant under the operators `ρ a`; it is stated in that generality
first. It rests on the identification of the extended summand with the algebraic scalar extension
`L ⊗[K] range E`
(`ContinuousLinearMap.IsIdempotentElem.completedBaseChangeRangeEquiv`), and on the occurrence
criterion for characters of a commutative algebra acting on a Noetherian module after base change
(`AlgHom.exists_ne_zero_forall_baseChange_apply_eq_smul_iff_ker_le`).

## Main results

All in the namespace `ContinuousLinearMap`:

* `IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff`,
  `IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_algebraMap_smul_iff`:
  the comparison on the range of a continuous idempotent with finite-dimensional range.
* `IsRieszColemanProjection.exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff`,
  `IsRieszColemanProjection.exists_ne_zero_mem_range_forall_completedBaseChange_eq_algebraMap_smul_iff`:
  the comparison on Riesz–Coleman summands of a `(Pr)`-compact operator.

## References

* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127**
  (1997), 417–479, Appendix A4.
-/

public section

open Polynomial TauCeti.Huber.BanachModule
open scoped TensorProduct

local notation:70 S:71 " ⊗̂[" R "] " M:71 => (TauCeti.Huber.BanachModule.CompletedTensor R S M)

namespace ContinuousLinearMap

section Idempotent

variable {K L : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [Field L] [UniformSpace L] [IsTopologicalRing L] [IsUniformAddGroup L]
  [NonarchimedeanAddGroup L] [Algebra K L] [ContinuousSMul K L] [CompleteSpace L] [T0Space L]
  {M N : Type*} [AddCommGroup M] [Module K M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul K M] [AddCommGroup N] [Module L N] [TopologicalSpace N]
  {E : M →L[K] M} {A : Type*} [CommRing A] [Algebra K A]

omit [TopologicalSpace K] [IsTopologicalRing K] in
private theorem toLinearMapAlgHom_comp_apply_mem_range {ρ : A →ₐ[K] M →L[K] M}
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) :
    ∀ a, ∀ x ∈ E.range, (toLinearMapAlgHom K K M).comp ρ a x ∈ E.range := by
  simpa only [AlgHom.comp_apply, toLinearMapAlgHom_apply, coe_coe] using hρ

/-- The action of `A` on an invariant summand `range E`, by restriction. -/
private noncomputable abbrev rangeAction (ρ : A →ₐ[K] M →L[K] M)
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) : A →ₐ[K] Module.End K E.range :=
  ((toLinearMapAlgHom K K M).comp ρ).restrictEnd E.range (toLinearMapAlgHom_comp_apply_mem_range hρ)

omit [TopologicalSpace K] [IsTopologicalRing K] in
/-- An algebra homomorphism kills the kernel of the action on `range E` exactly when it kills every
`a` with `ρ a = 0` on `range E`. -/
private theorem ker_rangeAction_le_ker_iff {F : Type*} [Semiring F] [Algebra K F]
    (ρ : A →ₐ[K] M →L[K] M) (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) (φ : A →ₐ[K] F) :
    RingHom.ker (rangeAction ρ hρ : A →+* Module.End K E.range) ≤ RingHom.ker (φ : A →+* F) ↔
      ∀ a, (∀ v ∈ E.range, ρ a v = 0) → φ a = 0 := by
  simp only [IsMemLE.le_iff_mem_imp_mem, RingHom.mem_ker, RingHom.coe_coe, LinearMap.ext_iff,
    Subtype.forall, Subtype.ext_iff, AlgHom.coe_restrictEnd_apply, AlgHom.comp_apply,
    toLinearMapAlgHom_apply, coe_coe, LinearMap.zero_apply, ZeroMemClass.coe_zero]

variable [IsModuleTopology K E.range] [FiniteDimensional K E.range]

/-- **Systems of eigenvalues on an idempotent summand under extension of scalars.** Let `E` be a
continuous idempotent whose range is finite-dimensional with its module topology, and let a
commutative `K`-algebra `A` act by continuous operators `ρ a` preserving `range E`. After
completed extension of scalars along `α : L ⊗̂_K M ≃L[L] N`, a `K`-algebra homomorphism
`φ : A →ₐ[K] L` has a nonzero joint eigenvector in `range (E.completedBaseChange α α)` exactly
when `φ a = 0` for every `a` with `ρ a = 0` on `range E`. -/
theorem IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff
    (hE : IsIdempotentElem E) (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M)
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) (φ : A →ₐ[K] L) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = φ a • w) ↔
      ∀ a, (∀ v ∈ E.range, ρ a v = 0) → φ a = 0 := by
  let e := IsIdempotentElem.completedBaseChangeRangeEquiv L hE α
  have hrestrict (a : A) : rangeAction ρ hρ a = (ρ a : M →ₗ[K] M).restrict (hρ a) := by
    ext
    simp
  -- Under `e`, joint eigenvectors in `range (E.completedBaseChange α α)` are joint eigenvectors
  -- of the algebraic base change of the action on `range E`.
  have key (t : L ⊗[K] E.range) (a : A) :
      (ρ a).completedBaseChange α α (e t) = φ a • (e t : N) ↔
        (rangeAction ρ hρ a).baseChange L t = φ a • t := by
    rw [hrestrict, ← IsIdempotentElem.coe_completedBaseChangeRangeEquiv_baseChange_restrict hE α
      (hρ a), ← Submodule.coe_smul, ← map_smul, SetLike.coe_eq_coe, e.injective.eq_iff]
  rw [← ker_rangeAction_le_ker_iff ρ hρ φ,
    ← AlgHom.exists_ne_zero_forall_baseChange_apply_eq_smul_iff_ker_le]
  constructor
  · rintro ⟨w, hw0, hw, hwφ⟩
    obtain ⟨t, ht⟩ := e.surjective ⟨w, hw⟩
    obtain rfl : (e t : N) = w := congr(($ht : N))
    exact ⟨t, by simpa using hw0, fun a ↦ (key t a).1 (hwφ a)⟩
  · rintro ⟨t, ht0, htφ⟩
    exact ⟨e t, by simpa using ht0, (e t).property, fun a ↦ (key t a).2 (htφ a)⟩

/-- **Rational systems of eigenvalues under extension of scalars.** In the setting of
`IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff`, a system of
eigenvalues `χ : A →ₐ[K] K` occurs in `range (E.completedBaseChange α α)`, through the
values `algebraMap K L (χ a)`, exactly when it occurs in `range E`. -/
theorem IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_algebraMap_smul_iff
    (hE : IsIdempotentElem E) (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M)
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) (χ : A →ₐ[K] K) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = algebraMap K L (χ a) • w) ↔
      ∃ v : M, v ≠ 0 ∧ v ∈ E.range ∧ ∀ a, ρ a v = χ a • v := by
  have h := IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff
    hE α ρ hρ ((Algebra.ofId K L).comp χ)
  simp only [AlgHom.comp_apply, Algebra.ofId_apply, map_eq_zero] at h
  rw [h, ← ker_rangeAction_le_ker_iff ρ hρ χ,
    ← AlgHom.exists_ne_zero_forall_apply_eq_smul_iff_ker_le]
  simp only [Subtype.exists, ne_eq, Subtype.ext_iff, AlgHom.coe_restrictEnd_apply,
    AlgHom.comp_apply, toLinearMapAlgHom_apply, coe_coe, Submodule.coe_smul,
    ZeroMemClass.coe_zero, exists_prop, and_left_comm]

end Idempotent

section PrCompact

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [Algebra K L] [ContinuousSMul K L]
  {M N : Type*} [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [AddCommGroup N] [Module L N] [TopologicalSpace N]
  {u E : M →L[K] M} {Q : K[X]} {A : Type*} [CommRing A] [Algebra K A]

namespace IsRieszColemanProjection

/-- A Riesz–Coleman summand of a `(Pr)`-compact operator is finite-dimensional and carries its
module topology. -/
private theorem finiteDimensional_and_isModuleTopology_range
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact) (hQ : Q ≠ 0) :
    FiniteDimensional K E.range ∧ IsModuleTopology K E.range := by
  have := hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ).isUnit hu
  have := hu.hasPr_source.t0Space
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := E.range)
  exact ⟨‹_›, ‹_›⟩

/-- **Systems of eigenvalues on Riesz–Coleman summands under extension of scalars.** Let `E` be
a Riesz–Coleman projection of a `(Pr)`-compact operator `u` for a polynomial `Q ≠ 0`, and let a
commutative `K`-algebra `A` act on `M` by continuous operators `ρ a` commuting with `u`. After
completed extension of scalars along `α : L ⊗̂_K M ≃L[L] N`, a `K`-algebra homomorphism
`φ : A →ₐ[K] L` is a system of eigenvalues on the extended summand
`range (E.completedBaseChange α α)` exactly when `φ a = 0` for every `a` acting by zero on
`range E`. -/
theorem exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact) (hQ : Q ≠ 0)
    (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M) (hρu : ∀ a, Commute (ρ a) u)
    (φ : A →ₐ[K] L) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = φ a • w) ↔
      ∀ a, (∀ v ∈ E.range, ρ a v = 0) → φ a = 0 := by
  obtain ⟨_, _⟩ := hE.finiteDimensional_and_isModuleTopology_range hu hQ
  exact IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff
    hE.toIsSpectralProjection.isIdempotentElem α ρ (fun a ↦ hE.mapsTo_range_of_commute (hρu a)) φ

/-- **Rational systems of eigenvalues on Riesz–Coleman summands under extension of scalars.** In
the setting of
`IsRieszColemanProjection.exists_ne_zero_mem_range_forall_completedBaseChange_eq_smul_iff`, a
system of eigenvalues `χ : A →ₐ[K] K` occurs on the extended summand
`range (E.completedBaseChange α α)` exactly when it occurs on `range E`. -/
theorem exists_ne_zero_mem_range_forall_completedBaseChange_eq_algebraMap_smul_iff
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact) (hQ : Q ≠ 0)
    (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M) (hρu : ∀ a, Commute (ρ a) u)
    (χ : A →ₐ[K] K) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = algebraMap K L (χ a) • w) ↔
      ∃ v : M, v ≠ 0 ∧ v ∈ E.range ∧ ∀ a, ρ a v = χ a • v := by
  obtain ⟨_, _⟩ := hE.finiteDimensional_and_isModuleTopology_range hu hQ
  exact IsIdempotentElem.exists_ne_zero_mem_range_forall_completedBaseChange_eq_algebraMap_smul_iff
    hE.toIsSpectralProjection.isIdempotentElem α ρ (fun a ↦ hE.mapsTo_range_of_commute (hρu a)) χ

end IsRieszColemanProjection

end PrCompact

end ContinuousLinearMap
