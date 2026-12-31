/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Invariants
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Admissible

/-!
# Unit invariants of a split torus representation

The embeddings of a number field `K` give coordinates on a split torus. If their restrictions
to the integers take values in the coefficient ring `R`, each unit defines an `R`-point.
We restrict a torus representation to these points and compute the invariants under a
subgroup `Γ` of units. For `R` embedded in the complex numbers and the module torsion-free,
the surviving summands are exactly those indexed by `admissibleTypes Γ`.

This describes the projection to admissible weights used in evaluating Eisenstein–Kronecker
classes. For a pure coefficient of weight `ofIndices Φ a β`, the test includes the determinant
shift by one at every embedding in `Φ`. Torsion-freeness matters even over a domain, since a
nontrivial scalar can become trivial on a quotient module.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, arXiv:1912.03657v4, Proposition 1.5 and
  Corollary 1.14. We require torsion-freeness for the unit invariant calculation.
-/

public section

open NumberField TauCeti.NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

open SplitTorus

variable {K R : Type*} [Field K]

section Action

variable [CommSemiring R] (e : (K →+* ℂ) → 𝓞 K →+* R)
variable (V : Type*) [AddCommMonoid V] [Module R V]
  [Comodule R (MonoidAlgebra R (Multiplicative ((K →+* ℂ) →₀ ℤ))) V]

/-- Restrict a representation of the split torus indexed by the complex embeddings to
integer units, using the coordinates `e σ` on the ring of integers. -/
noncomputable def unitTorusRepresentation : Representation R (𝓞 K)ˣ V :=
  (Comodule.basePointsRepresentation V).comp
    ((pointsMulEquiv (R := R) (A := R) (σ := K →+* ℂ)).symm.toMonoidHom.comp
      (MonoidHom.pi fun σ ↦ Units.map (e σ).toMonoidHom))

/-- The unit representation is the pullback of the torus action along the maps on units
induced by the coordinate homomorphisms `e σ`. -/
theorem unitTorusRepresentation_def :
    unitTorusRepresentation e V =
      (Comodule.basePointsRepresentation V).comp
        ((pointsMulEquiv (R := R) (A := R) (σ := K →+* ℂ)).symm.toMonoidHom.comp
          (MonoidHom.pi fun σ ↦ Units.map (e σ).toMonoidHom)) :=
  (rfl)

/-- The action of a unit is the rational point action at its tuple of images. -/
theorem unitTorusRepresentation_apply (u : (𝓞 K)ˣ) :
    unitTorusRepresentation e V u =
      Comodule.basePointsRepresentation V
        (pointsMulEquiv.symm fun σ ↦ Units.map (e σ).toMonoidHom u) := by
  rw [unitTorusRepresentation_def]
  rfl

end Action

variable [CommRing R] (e : (K →+* ℂ) → 𝓞 K →+* R)

section Weights

variable {V : Type*} [AddCommMonoid V] [Module R V]
  [Comodule R (MonoidAlgebra R (Multiplicative ((K →+* ℂ) →₀ ℤ))) V]
variable [Fintype (K →+* ℂ)] {μ : AlgebraicInfinityType K} {v : V}

/-- A unit acts on a weight vector by the weight monomial evaluated at its images under
the coordinate homomorphisms `e σ`. -/
theorem unitTorusRepresentation_apply_of_mem_weightSpace (u : (𝓞 K)ˣ)
    (hv : v ∈ Comodule.weightSpace R _ V (weightCharacter μ)) :
    unitTorusRepresentation e V u v =
      (torusCharacter (fun σ ↦ Units.map (e σ).toMonoidHom u) μ : R) • v := by
  rw [unitTorusRepresentation_apply, basePointsRepresentation_apply_of_mem_weightSpace _ hv]

/-- On the critical component indexed by `(a, β)`, the complementary coordinates contribute
nonnegative powers and the selected coordinates contribute inverse powers, including the
determinant factor. This formula holds in the units of the coefficient ring itself. -/
@[simp]
theorem torusCharacter_ofIndices (Φ : CMType K) [Fintype Φ] [Fintype ↥(star Φ)]
    (a : Φ → ℕ) (β : ↥(star Φ) → ℕ) (s : (K →+* ℂ) → Rˣ) :
    torusCharacter s (ofIndices Φ a β) =
      (∏ σ : ↥(star Φ), s σ ^ β σ) / ∏ σ : Φ, s σ ^ (a σ + 1) := by
  rw [torusCharacter_def, (isCriticalFor_ofIndices Φ a β).prod_zpow, dualIndex_ofIndices]
  simp only [valueIndex_ofIndices]

end Weights

variable [NumberField K] {μ : AlgebraicInfinityType K}
variable (ι : R →+* ℂ) (he : ∀ σ x, ι (e σ x) = σ (x : K))

include he in
/-- The monomial computed in the coefficient ring recovers the complex embedding character. -/
theorem map_torusCharacter_eq_embeddingCharacter (μ : AlgebraicInfinityType K) (u : (𝓞 K)ˣ) :
    Units.map (ι : R →* ℂ) (torusCharacter (fun σ ↦ Units.map (e σ).toMonoidHom u) μ) =
      μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) := by
  rw [map_torusCharacter]
  apply Units.ext
  rw [coe_embeddingCharacter_apply, torusCharacter_def, Units.coe_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp [he]

variable (hι : Function.Injective ι) (Γ : Subgroup (𝓞 K)ˣ)

include he hι in
/-- Admissibility can be checked in the coefficient ring before extending scalars. -/
theorem mem_admissibleTypes_iff_torusCharacter_eq_one :
    μ ∈ admissibleTypes Γ ↔
      ∀ u : Γ, (torusCharacter (fun σ ↦ Units.map (e σ).toMonoidHom u.val) μ : R) = 1 := by
  rw [mem_admissibleTypes_iff, Subtype.forall]
  refine forall_congr' fun u ↦ forall_congr' fun _ ↦ ?_
  rw [← map_torusCharacter_eq_embeddingCharacter e ι he,
    map_eq_one_iff _ (Units.map_injective (f := (ι : R →* ℂ)) hι), Units.val_eq_one]

variable (V : Type*) [AddCommGroup V] [Module R V]
  [Comodule R (MonoidAlgebra R (Multiplicative ((K →+* ℂ) →₀ ℤ))) V]
  [Module.IsTorsionFree R V]

include he hι

/-- **Unit invariants are the sum of the admissible weight spaces.** This sum is direct
by independence of the torus weight spaces. For a finite-index subgroup, Weil's theorem
identifies its indices with the Hecke types trivial on the subgroup. -/
theorem invariants_unitTorusRepresentation :
    Representation.invariants ((unitTorusRepresentation e V).comp Γ.subtype) =
      ⨆ μ : admissibleTypes Γ, Comodule.weightSpace R _ V (weightCharacter μ.val) := by
  let : IsCancelMulZero R := hι.isCancelMulZero ι (map_zero ι) (map_mul ι)
  rw [unitTorusRepresentation_def, MonoidHom.comp_assoc, MonoidHom.comp_assoc,
    invariants_basePointsRepresentation_comp]
  simp only [iSup_subtype, mem_admissibleTypes_iff_torusCharacter_eq_one e ι he hι,
    MonoidHom.comp_apply, Subgroup.subtype_apply, torusCharacter_def, MonoidHom.pi_apply]

variable {V}

/-- A homogeneous vector is fixed precisely when it is zero or its weight is admissible. -/
theorem mem_invariants_unitTorusRepresentation_iff {v : V}
    (hv : v ∈ Comodule.weightSpace R _ V (weightCharacter μ)) :
    v ∈ Representation.invariants ((unitTorusRepresentation e V).comp Γ.subtype) ↔
      v = 0 ∨ μ ∈ admissibleTypes Γ := by
  let : IsCancelMulZero R := hι.isCancelMulZero ι (map_zero ι) (map_mul ι)
  rw [mem_admissibleTypes_iff_torusCharacter_eq_one e ι he hι]
  exact Representation.mem_invariants_iff_of_apply_eq_smul _ fun (u : Γ) ↦
    unitTorusRepresentation_apply_of_mem_weightSpace e u.val hv

/-- For a module of pure weight, admissibility determines whether the entire module
or only zero is fixed by the unit subgroup. -/
theorem invariants_unitTorusRepresentation_of_weightSpace_eq_top
    (hV : Comodule.weightSpace R _ V (weightCharacter μ) = ⊤)
    [Decidable (μ ∈ admissibleTypes Γ)] :
    Representation.invariants ((unitTorusRepresentation e V).comp Γ.subtype) =
      if μ ∈ admissibleTypes Γ then ⊤ else ⊥ := by
  ext v
  have hv : v ∈ Comodule.weightSpace R _ V (weightCharacter μ) := by
    rw [hV]
    exact Submodule.mem_top
  rw [mem_invariants_unitTorusRepresentation_iff e ι he hι Γ hv]
  split <;> simp_all only [Submodule.mem_top, Submodule.mem_bot, or_true, or_false]

/-- For a module of pure weight `β - a - 1`, the fixed submodule is the entire module
for a critical admissible weight and zero otherwise. -/
theorem invariants_unitTorusRepresentation_ofIndices (Φ : CMType K)
    (a : Φ → ℕ) (β : ↥(star Φ) → ℕ)
    (hV : Comodule.weightSpace R _ V (weightCharacter (ofIndices Φ a β)) = ⊤)
    [Decidable (ofIndices Φ a β ∈ criticalTypesFor Γ Φ)] :
    Representation.invariants ((unitTorusRepresentation e V).comp Γ.subtype) =
      if ofIndices Φ a β ∈ criticalTypesFor Γ Φ then ⊤ else ⊥ := by
  classical
  rw [invariants_unitTorusRepresentation_of_weightSpace_eq_top e ι he hι Γ hV]
  simp only [mem_criticalTypesFor_iff, isCriticalFor_ofIndices, and_true]

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
