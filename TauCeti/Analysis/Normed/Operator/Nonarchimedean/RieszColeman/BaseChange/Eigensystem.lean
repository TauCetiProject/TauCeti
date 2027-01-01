/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.PrModule.BaseChange
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.PrModule
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.BaseChange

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
(`AlgHom.exists_ne_zero_forall_baseChange_eq_smul_of_annihilator_le_of_isNoetherian`).

## Main results

All in the namespace `ContinuousLinearMap`:

* `IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_smul_iff`,
  `IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_algebraMap_smul_iff`: the
  comparison on the range of a continuous idempotent with finite-dimensional range.
* `IsRieszColemanProjection.exists_ne_zero_forall_completedBaseChange_eq_smul_iff`,
  `IsRieszColemanProjection.exists_ne_zero_forall_completedBaseChange_eq_algebraMap_smul_iff`:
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
/-- The action of `A` on an invariant summand `range E`, by restriction. -/
private noncomputable def restrictRange (ρ : A →ₐ[K] M →L[K] M)
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) : A →ₐ[K] Module.End K E.range where
  toFun a := (ρ a : M →ₗ[K] M).restrict (hρ a)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
  commutes' r := by ext; simp [Algebra.algebraMap_eq_smul_one]

omit [TopologicalSpace K] [IsTopologicalRing K] in
private theorem restrictRange_apply (ρ : A →ₐ[K] M →L[K] M)
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) (a : A) :
    restrictRange ρ hρ a = (ρ a : M →ₗ[K] M).restrict (hρ a) :=
  (rfl)

variable [IsModuleTopology K E.range] [FiniteDimensional K E.range]

/-- **Systems of eigenvalues on an idempotent summand under extension of scalars.** Let `E` be a
continuous idempotent whose range is finite-dimensional with its module topology, and let a
commutative `K`-algebra `A` act by continuous operators `ρ a` preserving `range E`. After
completed extension of scalars along `α : L ⊗̂_K M ≃L[L] N`, a `K`-algebra homomorphism
`φ : A →ₐ[K] L` has a nonzero joint eigenvector in `range (E.completedBaseChange α α)` exactly
when `φ a = 0` for every `a` with `ρ a = 0` on `range E`. -/
theorem IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_smul_iff
    (hE : IsIdempotentElem E) (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M)
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) (φ : A →ₐ[K] L) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = φ a • w) ↔
      ∀ a, (∀ v ∈ E.range, ρ a v = 0) → φ a = 0 := by
  -- Make `range E` an `A`-module through the restricted action, so that by definition of
  -- `Module.compHom` the element `a` acts by `restrictRange ρ hρ a`.
  let _ : Module A E.range :=
    Module.compHom E.range (restrictRange ρ hρ : A →+* Module.End K E.range)
  have hsmul (a : A) (v : E.range) : a • v = restrictRange ρ hρ a v := (rfl)
  have : IsScalarTower K A E.range := ⟨fun k a v ↦ by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have hlsmul (a : A) : Algebra.lsmul K K E.range a = (ρ a : M →ₗ[K] M).restrict (hρ a) :=
    (LinearMap.ext (hsmul a)).trans (restrictRange_apply ρ hρ a)
  let e := IsIdempotentElem.completedBaseChangeRangeEquiv L hE α
  -- Under `e`, joint eigenvectors in `range (E.completedBaseChange α α)` are joint eigenvectors
  -- of the algebraic base change of the action on `range E`.
  have key (t : L ⊗[K] E.range) (a : A) :
      (ρ a).completedBaseChange α α (e t) = φ a • (e t : N) ↔
        (Algebra.lsmul K K E.range a).baseChange L t = φ a • t := by
    rw [hlsmul, ← IsIdempotentElem.coe_completedBaseChangeRangeEquiv_baseChange_restrict hE α
      (hρ a), ← Submodule.coe_smul, ← map_smul, SetLike.coe_eq_coe, e.injective.eq_iff]
  have hann : Module.annihilator A E.range ≤ RingHom.ker (φ : A →+* L) ↔
      ∀ a, (∀ v ∈ E.range, ρ a v = 0) → φ a = 0 := by
    refine forall_congr' fun a ↦ imp_congr ?_ Iff.rfl
    simp only [Module.mem_annihilator, Subtype.forall, ← SetLike.coe_eq_coe, ZeroMemClass.coe_zero]
    exact forall₂_congr fun v hv ↦ Iff.rfl
  rw [← hann]
  refine ⟨fun ⟨w, hw0, hw, hwφ⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨t, ht⟩ := e.surjective ⟨w, hw⟩
    refine φ.annihilator_le_ker_of_baseChange_eq_smul (v := t) ?_ fun a ↦ (key t a).1 ?_
    · rintro rfl
      exact hw0 (by simpa using congr(($ht : N)).symm)
    · rw [ht]
      exact hwφ a
  · obtain ⟨t, ht0, htφ⟩ :=
      φ.exists_ne_zero_forall_baseChange_eq_smul_of_annihilator_le_of_isNoetherian h
    exact ⟨e t, by simpa using ht0, (e t).property, fun a ↦ (key t a).2 (htφ a)⟩

/-- **Rational systems of eigenvalues under extension of scalars.** In the setting of
`ContinuousLinearMap.IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_smul_iff`, a
system of eigenvalues `χ : A →ₐ[K] K` occurs in `range (E.completedBaseChange α α)`, through the
values `algebraMap K L (χ a)`, exactly when it occurs in `range E`. -/
theorem IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_algebraMap_smul_iff
    (hE : IsIdempotentElem E) (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M)
    (hρ : ∀ a, ∀ x ∈ E.range, ρ a x ∈ E.range) (χ : A →ₐ[K] K) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = algebraMap K L (χ a) • w) ↔
      ∃ v : M, v ≠ 0 ∧ v ∈ E.range ∧ ∀ a, ρ a v = χ a • v := by
  have h := IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_smul_iff hE α ρ hρ
    ((Algebra.ofId K L).comp χ)
  simp only [AlgHom.comp_apply, Algebra.ofId_apply, map_eq_zero] at h
  rw [h]
  -- Make `range E` an `A`-module through the restricted action, so that by definition of
  -- `Module.compHom` the element `a` acts by `restrictRange ρ hρ a`.
  let _ : Module A E.range :=
    Module.compHom E.range (restrictRange ρ hρ : A →+* Module.End K E.range)
  have hsmul (a : A) (v : E.range) : a • v = restrictRange ρ hρ a v := (rfl)
  have : IsScalarTower K A E.range := ⟨fun k a v ↦ by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have hsmul' (a : A) (v : E.range) : ((a • v : E.range) : M) = ρ a v := by
    rw [hsmul, restrictRange_apply, LinearMap.coe_restrict_apply, coe_coe]
  have hV := χ.exists_ne_zero_forall_smul_eq_smul_iff_annihilator_le (V := E.range)
  simp only [IsMemLE.le_iff_mem_imp_mem, Module.mem_annihilator, RingHom.mem_ker, RingHom.coe_coe,
    Subtype.ext_iff, hsmul', ZeroMemClass.coe_zero, Subtype.forall, Submodule.coe_smul,
    ne_eq] at hV
  rw [← hV]
  constructor
  · rintro ⟨⟨v, hv⟩, hv0, hvχ⟩
    exact ⟨v, hv0, hv, hvχ⟩
  · rintro ⟨v, hv0, hv, hvχ⟩
    exact ⟨⟨v, hv⟩, hv0, hvχ⟩

end Idempotent

section PrCompact

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [Algebra K L] [ContinuousSMul K L]
  {M N : Type*} [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [AddCommGroup N] [Module L N] [TopologicalSpace N]
  {u E : M →L[K] M} {Q : K[X]} {A : Type*} [CommRing A] [Algebra K A]

/-- **Systems of eigenvalues on Riesz–Coleman summands under extension of scalars.** Let `E` be
a Riesz–Coleman projection of a `(Pr)`-compact operator `u` for a polynomial `Q ≠ 0`, and let a
commutative `K`-algebra `A` act on `M` by continuous operators `ρ a` commuting with `u`. After
completed extension of scalars along `α : L ⊗̂_K M ≃L[L] N`, a `K`-algebra homomorphism
`φ : A →ₐ[K] L` is a system of eigenvalues on the extended summand
`range (E.completedBaseChange α α)` exactly when `φ a = 0` for every `a` acting by zero on
`range E`. -/
theorem IsRieszColemanProjection.exists_ne_zero_forall_completedBaseChange_eq_smul_iff
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact) (hQ : Q ≠ 0)
    (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M) (hρu : ∀ a, Commute (ρ a) u)
    (φ : A →ₐ[K] L) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = φ a • w) ↔
      ∀ a, (∀ v ∈ E.range, ρ a v = 0) → φ a = 0 := by
  have := hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ).isUnit hu
  have := hu.hasPr_source.t0Space
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := E.range)
  refine IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_smul_iff
    hE.toIsSpectralProjection.isIdempotentElem α ρ (fun a _ ⟨y, hy⟩ ↦ ?_) φ
  exact hy ▸ ⟨ρ a y, congr($((hE.commute_of_commute (hρu a)).eq) y).symm⟩

/-- **Rational systems of eigenvalues on Riesz–Coleman summands under extension of scalars.** In
the setting of `IsRieszColemanProjection.exists_ne_zero_forall_completedBaseChange_eq_smul_iff`,
a system of eigenvalues `χ : A →ₐ[K] K` occurs on the extended summand
`range (E.completedBaseChange α α)` exactly when it occurs on `range E`. -/
theorem IsRieszColemanProjection.exists_ne_zero_forall_completedBaseChange_eq_algebraMap_smul_iff
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact) (hQ : Q ≠ 0)
    (α : L ⊗̂[K] M ≃L[L] N) (ρ : A →ₐ[K] M →L[K] M) (hρu : ∀ a, Commute (ρ a) u)
    (χ : A →ₐ[K] K) :
    (∃ w : N, w ≠ 0 ∧ w ∈ (E.completedBaseChange α α).range ∧
        ∀ a, (ρ a).completedBaseChange α α w = algebraMap K L (χ a) • w) ↔
      ∃ v : M, v ≠ 0 ∧ v ∈ E.range ∧ ∀ a, ρ a v = χ a • v := by
  have := hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ).isUnit hu
  have := hu.hasPr_source.t0Space
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := E.range)
  refine IsIdempotentElem.exists_ne_zero_forall_completedBaseChange_eq_algebraMap_smul_iff
    hE.toIsSpectralProjection.isIdempotentElem α ρ (fun a _ ⟨y, hy⟩ ↦ ?_) χ
  exact hy ▸ ⟨ρ a y, congr($((hE.commute_of_commute (hρu a)).eq) y).symm⟩

end PrCompact

end ContinuousLinearMap
