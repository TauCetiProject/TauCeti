/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Module.Torsion.Localization

/-!
# Invariants under scalar extension

Let `ρ` be a representation of a group `G` over a commutative ring `R`, and let `A` be a commutative
`R`-algebra that is free as an `R`-module (for instance any field extension of a field `R`). Then
the comparison map `A ⊗_R V^G → (A ⊗_R V)^G` (`Representation.invariantsBaseChangeMap`) is
bijective, with no finiteness assumption on `G` or `V`
(`Representation.invariantsBaseChangeEquivOfFree`). Unlike
`Representation.invariantsBaseChangeMap_bijective`, this does not require `G` to be finitely
generated as a monoid.

Proof: a `R`-basis `(bᵢ)` of `A` writes every `w ∈ A ⊗ V` uniquely as `∑ bᵢ ⊗ vᵢ`, and `G` acts on
the coefficients `vᵢ` (`Representation.equivFinsuppOfBasisLeft_apply_fixed_of_baseChange`), so `w`
is invariant exactly when every `vᵢ` is. Injectivity holds because free modules are flat.

The comparison map is also bijective for every group `G` when `A` is the fraction field of a domain
`R` and `V` is torsion-free, although `A` is then rarely free over `R`. So `V^G` and `(A ⊗_R V)^G`
have the same rank. Proof: a multiple `s • w` of an invariant `w`, with `s ≠ 0` in `R`, is `1 ⊗ v`
for some `v : V`, and `v` is invariant because `V → A ⊗_R V` is injective.

## Main results

* `Representation.mem_baseChange_iff_fixed_of_free`: scalar extension of a submodule
  characterized by fixedness is again characterized by fixedness for free coefficients.
* `Representation.invariantsBaseChangeMap_surjective_of_free`,
  `Representation.invariantsBaseChangeMap_bijective_of_free`: the comparison map is surjective and
  bijective for free coefficients.
* `Representation.invariantsBaseChangeEquivOfFree`: `A ⊗_R V^G ≃ (A ⊗_R V)^G`.
* `Representation.invariantsBaseChangeMap_bijective_of_isFractionRing`: the comparison map is
  bijective for a torsion-free module over a domain and the fraction field of the domain.
* `Representation.finrank_invariants_baseChange_of_isFractionRing`: in that case
  `dim (A ⊗_R V)^G = rank V^G`.
-/

public section

open TensorProduct

namespace Representation

section CommSemiring

variable {G R A V : Type*} [Monoid G] [CommSemiring R] [Semiring A] [Algebra R A]
  [Module.Free R A] [AddCommMonoid V] [Module R V]

/-- Under scalar extension to an algebra free as a module, a fixed vector comes from the tensor
of any submodule containing every fixed vector of the original representation. -/
theorem mem_range_lTensor_subtype_of_fixed_baseChange_of_free (ρ : Representation R G V)
    (P : Submodule R V) (hP : ∀ v, (∀ g, ρ g v = v) → v ∈ P)
    {w : A ⊗[R] V} (hw : ∀ g, baseChange A ρ g w = w) :
    w ∈ LinearMap.range (P.subtype.lTensor A) := by
  classical
  let b := Module.Free.chooseBasis R A
  exact (b.mem_range_lTensor_subtype_iff P w).2 fun i ↦
    hP _ (equivFinsuppOfBasisLeft_apply_fixed_of_baseChange b ρ hw i)

/-- For an algebra free as a module, scalar extension of a submodule of fixed vectors is
the submodule of fixed vectors of the extended monoid action. -/
theorem mem_baseChange_iff_fixed_of_free (ρ : Representation R G V) (P : Submodule R V)
    (hP : ∀ v, v ∈ P ↔ ∀ g, ρ g v = v) {w : A ⊗[R] V} :
    w ∈ P.baseChange A ↔ ∀ g, baseChange A ρ g w = w := by
  rw [Submodule.baseChange, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩ g
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      simp only [LinearMap.baseChange_tmul, Submodule.subtype_apply, baseChange_apply,
        (hP v).1 v.property g]
  · intro hw
    have hw' := ρ.mem_range_lTensor_subtype_of_fixed_baseChange_of_free P
      (fun v ↦ (hP v).2) hw
    simpa only [LinearMap.mem_range, LinearMap.baseChange_eq_lTensor] using hw'

end CommSemiring

variable {G R A V : Type*} [Group G] [CommRing R] [CommRing A] [Algebra R A] [Module.Free R A]
  [AddCommGroup V] [Module R V]

/-- **Free scalar extension: every invariant comes from an invariant.** For `A` free over `R`, the
comparison map `A ⊗_R V^G → (A ⊗_R V)^G` is surjective for every group `G`. -/
theorem invariantsBaseChangeMap_surjective_of_free (ρ : Representation R G V) :
    Function.Surjective (ρ.invariantsBaseChangeMap (A := A)) := by
  rintro ⟨w, hw⟩
  obtain ⟨y, hy⟩ := ρ.mem_range_lTensor_subtype_of_fixed_baseChange_of_free ρ.invariants
    (fun v ↦ (mem_invariants ρ v).2) ((mem_invariants _ w).1 hw)
  exact ⟨y, Subtype.ext ((coe_invariantsBaseChangeMap ρ y).trans hy)⟩

/-- **Free scalar extension commutes with invariants**: for `A` free over `R`, the comparison map
`A ⊗_R V^G → (A ⊗_R V)^G` is bijective for every group `G`. -/
theorem invariantsBaseChangeMap_bijective_of_free (ρ : Representation R G V) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) :=
  ⟨ρ.invariantsBaseChangeMap_injective, ρ.invariantsBaseChangeMap_surjective_of_free⟩

/-- **Invariants of a free scalar extension**: `A ⊗_R V^G ≃ (A ⊗_R V)^G` for `A` free over `R` and
any group `G`, by the comparison map `Representation.invariantsBaseChangeMap`. -/
noncomputable def invariantsBaseChangeEquivOfFree (ρ : Representation R G V) :
    A ⊗[R] ρ.invariants ≃ₗ[A] (baseChange A ρ).invariants :=
  LinearEquiv.ofBijective _ ρ.invariantsBaseChangeMap_bijective_of_free

/-- The free base-change equivalence of invariants is the comparison map. -/
@[simp]
theorem toLinearMap_invariantsBaseChangeEquivOfFree (ρ : Representation R G V) :
    (ρ.invariantsBaseChangeEquivOfFree (A := A)).toLinearMap = ρ.invariantsBaseChangeMap :=
  LinearMap.ext fun _ ↦ LinearEquiv.ofBijective_apply _ _

/-- The free base-change equivalence of invariants is the scalar extension of the inclusion of the
invariant submodule. -/
@[simp]
theorem coe_invariantsBaseChangeEquivOfFree (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    (ρ.invariantsBaseChangeEquivOfFree x : A ⊗[R] V) = ρ.invariants.subtype.lTensor A x := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquivOfFree,
    coe_invariantsBaseChangeMap]

section FractionRing

variable {G R V : Type*} (K : Type*) [Group G] [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]

/-- **Invariants commute with the passage to the fraction field.** For a torsion-free module `V`
over a domain `R` with fraction field `K`, the comparison map `K ⊗_R V^G → (K ⊗_R V)^G` is
bijective for every group `G`. -/
theorem invariantsBaseChangeMap_bijective_of_isFractionRing (ρ : Representation R G V) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := K)) := by
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  refine ⟨ρ.invariantsBaseChangeMap_injective, fun ⟨w, hw⟩ ↦ ?_⟩
  -- a nonzero multiple `s • w` is `1 ⊗ v` with `v : V`
  obtain ⟨⟨v, s⟩, hv⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K V 1) w
  replace hv : (s : R) • w = (1 : K) ⊗ₜ[R] v := hv
  have hs : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property
  have hvG : v ∈ ρ.invariants := (mem_invariants ρ v).2 fun g ↦ by
    refine Module.IsTorsionFree.mk_one_injective_of_isFractionRing (R := R) K ?_
    rw [TensorProduct.mk_apply, TensorProduct.mk_apply, ← LinearMap.baseChange_tmul,
      ← baseChange_apply, ← hv, ← algebraMap_smul K (s : R) w, map_smul,
      (mem_invariants _ w).1 hw g]
  refine ⟨(algebraMap R K s)⁻¹ ⊗ₜ ⟨v, hvG⟩, Subtype.ext ?_⟩
  rw [coe_invariantsBaseChangeMap_tmul, ← mul_one (algebraMap R K s)⁻¹, ← smul_eq_mul,
    ← TensorProduct.smul_tmul', ← hv, ← algebraMap_smul K (s : R) w, inv_smul_smul₀ hs]

/-- For a torsion-free module `V` over a domain `R` with fraction field `K` and every group `G`,
the dimension of `(K ⊗_R V)^G` over `K` is the rank of `V^G` over `R`. -/
theorem finrank_invariants_baseChange_of_isFractionRing (ρ : Representation R G V) :
    Module.finrank K (baseChange K ρ).invariants = Module.finrank R ρ.invariants :=
  (LinearEquiv.ofBijective _
    (ρ.invariantsBaseChangeMap_bijective_of_isFractionRing K)).finrank_eq.symm.trans
      (TensorProduct.isBaseChange R ρ.invariants K).finrank_eq

end FractionRing

end Representation
