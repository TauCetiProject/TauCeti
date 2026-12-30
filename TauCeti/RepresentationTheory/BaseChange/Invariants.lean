/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Localization

/-!
# Invariants under free scalar extension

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

## Main results

* `Representation.IsTrivial.baseChange`: scalar extension preserves trivial representations.
* `Representation.mem_baseChange_iff_fixed_of_free`: scalar extension of a submodule
  characterized by fixedness is again characterized by fixedness for free coefficients.
* `Representation.invariantsBaseChangeMap_surjective_of_free`,
  `Representation.invariantsBaseChangeMap_bijective_of_free`: the comparison map is surjective and
  bijective for free coefficients.
* `Representation.invariantsBaseChangeEquivOfFree`: `A ⊗_R V^G ≃ (A ⊗_R V)^G`.
* `Representation.finrank_invariants_baseChange_of_fg`: for an injective extension of domains and a
  finitely generated group, the ranks of `V^G` and `(A ⊗_R V)^G` agree, without freeness.
-/

public section

open TensorProduct

namespace Representation

/-- Extending scalars preserves trivial representations. -/
instance IsTrivial.baseChange {G R A V : Type*} [Monoid G] [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid V] [Module R V] (ρ : Representation R G V) [ρ.IsTrivial] :
    (ρ.baseChange A).IsTrivial where
  out g := by rw [baseChange_apply, isTrivial_def, LinearMap.baseChange_id]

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

section Domain

variable {G R A V : Type*} [Group G] [Monoid.FG G] [CommRing R] [CommRing A] [Algebra R A]
  [FaithfulSMul R A] [AddCommGroup V] [Module R V]

/-- The rank of the invariants is unchanged by a flat extension of domains. -/
private theorem finrank_invariants_baseChange_of_flat (A : Type*) [CommRing A] [Algebra R A]
    [FaithfulSMul R A] [NoZeroDivisors A] [Module.Flat R A] (ρ : Representation R G V) :
    Module.finrank A (ρ.baseChange A).invariants = Module.finrank R ρ.invariants :=
  (ρ.invariantsBaseChangeEquiv (A := A)).finrank_eq.symm.trans
    (TensorProduct.isBaseChange R ρ.invariants A).finrank_eq

/-- **The rank of the invariants does not depend on the domain of scalars.** For an injective
extension `R → A` of domains and a representation `ρ` of a finitely generated group over `R`, the
invariants of `ρ` and of `A ⊗[R] ρ` have the same rank. Flatness of `A` is not needed, because both
ranks can be computed over the fraction field of `A`, which is flat over that of `R`. -/
theorem finrank_invariants_baseChange_of_fg [IsDomain A] (ρ : Representation R G V) :
    Module.finrank A (ρ.baseChange A).invariants = Module.finrank R ρ.invariants := by
  have : IsDomain R := .of_faithfulSMul R A
  let K := FractionRing R
  let E := FractionRing A
  let _ : Algebra K E := FractionRing.liftAlgebra R E
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have : Module.Flat A E := IsLocalization.flat E (nonZeroDivisors A)
  have : FaithfulSMul R E := .trans R A E
  rw [← finrank_invariants_baseChange_of_flat E (ρ.baseChange A),
    ← finrank_invariants_baseChange_of_flat K ρ,
    ← finrank_invariants_baseChange_of_flat E (ρ.baseChange K),
    (baseChangeTowerEquiv (B := E) (A := A) ρ).invariantsLinearEquiv.finrank_eq,
    (baseChangeTowerEquiv (B := E) (A := K) ρ).invariantsLinearEquiv.finrank_eq]

end Domain

end Representation
