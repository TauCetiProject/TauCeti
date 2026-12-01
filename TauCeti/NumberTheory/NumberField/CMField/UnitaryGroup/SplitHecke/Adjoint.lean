/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Adjointness of split Hecke operators

Under the split-place embedding, the minuscule coset at the conjugate place is the inverse
coset. Consequently the two Hecke operators are adjoint for any invariant sesquilinear pairing
on spherical vectors. This identifies the adjoints used to prove normality and then simultaneous
diagonalization in unitary representations.

The statements follow `New.heckeSplit_star` and `New.heckeSplit_adjoint` in
`Lib/Weil/Unramified/SplitHecke.lean` of lsernau/grh-lean at `72fead1`. Here the inverse coset
identity is obtained by transporting the operator through the two embeddings, and adjointness
uses the local Gelfand trick (`Subgroup.IsHeckeFunction.heckeOp_adjoint_integralGL`).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup Matrix Matrix.GeneralLinearGroup
open NumberField.IsCMField

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n : ℕ} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  (hw' : w.conjPlace.conjPlace ≠ w.conjPlace)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- On spherical vectors the operator at the conjugate place is the operator of the inverse
minuscule double coset, computed in the local group at `w`. -/
theorem splitHeckeOperator_conjPlace_apply {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (j : ℕ)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w.conjPlace hw' j v =
      doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
        (minusculeDiag π n j)⁻¹ v := by
  let e := adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w)
  let e₀ := e.restrict (w.adicCompletionIntegers E) (w.conjPlace.adicCompletionIntegers E)
    (fun _ ↦ (adicCompletionCongr_mem_adicCompletionIntegers_iff _).symm)
  let π' := Units.map e.toMonoidHom π
  have hϖ' : Irreducible (e₀ ϖ) := hϖ.map e₀
  have hπ' : algebraMap _ (w.conjPlace.adicCompletion E) (e₀ ϖ) = π' := congrArg e hπ
  have hη : proj E (Fin n) w.conjPlace
      (ofSplitPlace E (Fin n) w hw (minusculeDiag π n j)⁻¹) = minusculeDiag π' n j := by
    rw [proj_conjPlace_ofSplitPlace, minusculeDiag_def, minusculeDiag_def, ← map_inv,
      TauCeti.map_diagGL, inverseTranspose_diagGL]
    congr 1
    funext i
    by_cases hi : (i : ℕ) < j <;> simp [π', hi, e]
  have hvw : v ∈ weightSpace (ρ.comp (sphericalSubgroup E (Fin n) w hw).subtype) 1 :=
    mem_weightSpace.2 fun k ↦ by simpa using (mem_splitSphericalVectors_iff hw).1 hv k k.property
  have hvw' : v ∈ weightSpace
      (ρ.comp (sphericalSubgroup E (Fin n) w.conjPlace hw').subtype) 1 :=
    sphericalSubgroup_conjPlace (ι := Fin n) hw hw' ▸ hvw
  rw [sphericalSubgroup_def] at hvw hvw'
  have hker : (ofSplitPlace E (Fin n) w hw).ker = ⊥ :=
    MonoidHom.ker_eq_bot _ (ofSplitPlace_injective hw)
  have hker' : (ofSplitPlace E (Fin n) w.conjPlace hw').ker = ⊥ :=
    MonoidHom.ker_eq_bot _ (ofSplitPlace_injective hw')
  rw [splitHeckeOperator_eq hw' ρ hϖ' hπ', ← doubleCosetOperator_map_apply ρ _
    (hker' ▸ bot_le) _ hvw', ← doubleCosetOperator_map_apply ρ _ (hker ▸ bot_le) _ hvw,
    ← hη, ofSplitPlace_proj_conjPlace_ofSplitPlace, ← sphericalSubgroup_def,
    ← sphericalSubgroup_def, sphericalSubgroup_conjPlace hw hw']

/-- At split places, the minuscule Hecke operators at `w` and at its conjugate are adjoint on
spherical vectors for any sesquilinear pairing invariant under the local action, between
possibly different representations. -/
theorem splitHeckeOperator_adjoint {W' Z : Type*} [AddCommMonoid W'] [Module A W']
    [AddCommMonoid Z] [Module A Z] {σ : A →+* A}
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'}
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) (j : ℕ) {v' : W'}
    (hv : v ∈ ρ.splitSphericalVectors w hw) (hv' : v' ∈ ρ'.splitSphericalVectors w hw)
    (hB : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (ρ (ofSplitPlace E (Fin n) w hw g) x) (ρ' (ofSplitPlace E (Fin n) w hw g) y) = B x y) :
    B (ρ.splitHeckeOperator w hw j v) v' = B v (ρ'.splitHeckeOperator w.conjPlace hw' j v') := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero)
  rw [splitHeckeOperator_eq hw ρ hϖ (π := π) rfl, splitHeckeOperator_conjPlace_apply hw hw' hϖ
    (π := π) rfl j hv']
  let O := (w.adicCompletionIntegers E : ValuationSubring (w.adicCompletion E))
  let K := integralGL O (w.adicCompletion E) (Fin n)
  let η := minusculeDiag π n j
  have : CompactSpace (Valued.v (R := w.adicCompletion E)).valuationSubring :=
    inferInstanceAs (CompactSpace (w.adicCompletionIntegers E))
  have hOpen : IsOpen (K : Set (GL (Fin n) (w.adicCompletion E))) :=
    Valued.isOpen_range_generalLinearGroup_map_valuationSubring _
  have hCompact : IsCompact (K : Set (GL (Fin n) (w.adicCompletion E))) :=
    Valued.isCompact_range_generalLinearGroup_map_valuationSubring _
  have hf := K.isHeckeFunction_indicator_doubleCoset (A := A) η
    (QuotientGroup.finite_support_indicator_doubleCoset hOpen hCompact η)
  have hdual : (fun g ↦ σ ((DoubleCoset.doubleCoset η K K).indicator
      (1 : GL (Fin n) (w.adicCompletion E) → A) g⁻¹)) =
      (DoubleCoset.doubleCoset η⁻¹ K K).indicator 1 := by
    classical
    funext g
    simp only [Set.indicator_apply, Pi.one_apply,
      ← DoubleCoset.inv_mem_doubleCoset_inv_iff (g := η) (x := g⁻¹), inv_inv, apply_ite,
      map_zero, map_one]
    split <;> simp_all
  have hfi := hf.dual_integralGL O σ
  rw [hdual] at hfi
  rw [doubleCosetOperator_def, doubleCosetOperator_def,
    heckeOperator_apply_eq_heckeOp hf.finite_support,
    heckeOperator_apply_eq_heckeOp hfi.finite_support,
    ← hdual]
  exact hf.heckeOp_adjoint_integralGL O B
    (fun k hk ↦ ((mem_splitSphericalVectors_iff hw).mp hv) _
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hk))
    (fun k hk ↦ ((mem_splitSphericalVectors_iff hw).mp hv') _
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hk))
    hB

end Representation
