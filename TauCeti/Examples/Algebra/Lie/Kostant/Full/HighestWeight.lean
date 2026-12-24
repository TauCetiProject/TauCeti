/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.Standard
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.HighestWeight
public import TauCeti.Examples.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.RankOne
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive
import TauCeti.Algebra.Order.Field.HalfInteger

/-!
# The admissible lattice without roots and in the standard module of `SL₂`

These examples evaluate the orbit of a highest-weight vector under the Kostant form of all root
vectors in two cases.

* Without roots, the orbit of a weight vector `v` is `ℤ v`.
* For the root datum of `SL₂` and its standard module, with highest-weight vector `v = (1, 0)`, the
  orbit is `ℤ v ⊕ ℤ F v`, and the divided power `F^(2)` kills `v`. The larger lattice
  `ℤ v ⊕ ℤ (F v / 2)` is not stable, because `E (F v / 2) = v / 2`.
-/

public section

open Module Set RootPairing RootPairing.ChevalleyLieAlgebra TauCeti.Associative
  TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace TauCeti.Examples.KostantFullHighestWeight

attribute [local instance] TauCeti.moduleNNRat

/-! ### No roots -/

/-- Without roots the orbit of a weight vector is the integral line through it. -/
theorem orbitOfRep_kostantForm_eq_span_singleton {ι X Y J : Type*} [IsEmpty ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) (bY : Basis J ℤ Y)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ] Module.End ℚ V}
    {lam : X} {v : V}
    (hv : IsCartanWeightVector (fun y : Y ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c y) ρ (P.toLinearMap lam) v) :
    Subring.orbitOfRep (kostantForm (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
      (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))) ρ {v} = Submodule.span ℤ {v} := by
  rw [orbitOfRep_kostantForm_eq_span_rootMonomial_of_forall_notMem c bY (t := Fin.elim0) hv
    isEmptyElim]
  simp

/-! ### The standard module of `SL₂` -/

section SL2

open DynkinType

/-- Only the first root is positive. -/
private theorem isPos_typeAOneRoots_iff (a : Fin 2) :
    (typeASimplyConnectedBase 1).IsPos (typeAOneRoots a) ↔ a = 0 := by
  rw [typeAOneRoots_apply, isPos_typeAIndexEquiv_iff, finTwoDistinctPairsEquiv_apply_coe]
  revert a; decide

attribute [local instance 100] LieRing.ofAssociativeRing

variable (c : (typeASimplyConnectedRootDatum 1).ChevalleyConstants)

/-- The standard representation of `SL₂` on `ℚ²`, as a representation of the enveloping algebra of
the rational Chevalley Lie algebra of its root datum. -/
noncomputable def standardRep :
    _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ]
      Module.End ℚ (Fin 2 → ℚ) :=
  _root_.UniversalEnvelopingAlgebra.lift ℚ ((c.standardLieHom typeAOneRoots (SlStd.weight 1)
    typeAOne_root typeAOne_coroot).liftBaseChange ℚ)

local notation "x[" i "]" => _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i)

private theorem standardRep_ι (x : ChevalleyLieAlgebra c) :
    standardRep c (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] x)) =
      c.standardLieHom typeAOneRoots (SlStd.weight 1) typeAOne_root typeAOne_coroot x := by
  simp [standardRep]

/-- The cocharacter `y` acts by `diag(y, -y)`. -/
theorem standardRep_cartan (y : Fin 1 → ℤ) (w : Fin 2 → ℚ) :
    standardRep c (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c y)) w =
      ![y 0 * w 0, -(y 0 * w 1)] := by
  rw [standardRep_ι, ChevalleyConstants.standardLieHom_cartan, Matrix.toLinAlgEquiv_apply]
  ext k
  fin_cases k <;> simp [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]

/-- The root vector of `α` sends `(a, b)` to `(b, 0)`. -/
theorem standardRep_root_zero (w : Fin 2 → ℚ) :
    standardRep c x[typeAOneRoots 0] w = ![w 1, 0] := by
  rw [standardRep_ι, ChevalleyConstants.standardLieHom_root_zero, Matrix.toLinAlgEquiv_apply]
  ext k
  fin_cases k <;> simp [Matrix.single_mulVec, Pi.single_apply]

/-- The root vector of `-α` sends `(a, b)` to `(0, a)`. -/
theorem standardRep_root_one (w : Fin 2 → ℚ) :
    standardRep c x[typeAOneRoots 1] w = ![0, w 0] := by
  rw [standardRep_ι, ChevalleyConstants.standardLieHom_root_one, Matrix.toLinAlgEquiv_apply]
  ext k
  fin_cases k <;> simp [Matrix.single_mulVec, Pi.single_apply]

/-- The vector `v = (1, 0)` has the fundamental weight `1 : X = ℤ`. -/
theorem isCartanWeightVector_standardRep :
    IsCartanWeightVector (fun y : Fin 1 → ℤ ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c y) (standardRep c)
      ((typeASimplyConnectedRootDatum 1).toLinearMap (fun _ ↦ 1)) ![1, 0] := by
  rw [isCartanWeightVector_iff]
  intro y
  rw [standardRep_cartan]
  ext k
  fin_cases k <;> simp [dotProduct]

/-- The root vector of the positive root kills `v = (1, 0)`. -/
theorem standardRep_root_apply_eq_zero (i : Fin (1 * (1 + 1)))
    (hi : (typeASimplyConnectedBase 1).IsPos i) : standardRep c x[i] ![1, 0] = 0 := by
  obtain ⟨a, rfl⟩ := typeAOneRoots.surjective i
  obtain rfl := (isPos_typeAOneRoots_iff a).1 hi
  rw [standardRep_root_zero]
  simp

/-- The divided powers of the root vector of `-α` of degree at least two kill the module. -/
theorem standardRep_dividedPower_root_one {n : ℕ} (hn : 2 ≤ n) (w : Fin 2 → ℚ) :
    standardRep c (dividedPower n x[typeAOneRoots 1]) w = 0 := by
  have hsq : standardRep c x[typeAOneRoots 1] ^ 2 = 0 := LinearMap.ext fun u ↦ by
    rw [pow_two, mul_apply_eq_comp, standardRep_root_one, standardRep_root_one]
    simp
  rw [map_dividedPower, dividedPower_def, pow_eq_zero_of_le hn hsq, smul_zero, LinearMap.zero_apply]

variable {J : Type*} (bY : Basis J ℤ (Fin 1 → ℤ))

local notation "UZ" => kostantForm (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
  (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))

/-- The only negative root. -/
private theorem mem_negRoots_iff (i : Fin (1 * (1 + 1))) :
    i ∈ negRoots _ (typeASimplyConnectedBase 1) ↔ i = typeAOneRoots 1 := by
  rw [mem_negRoots]
  obtain ⟨a, rfl⟩ := typeAOneRoots.surjective i
  rw [isPos_typeAOneRoots_iff, typeAOneRoots.injective.eq_iff]
  revert a; decide

/-- The orbit of `v = (1, 0)` in the standard module of `SL₂` is `ℤ v ⊕ ℤ F v`, the lattice of
vectors with integral coordinates. -/
theorem orbitOfRep_standardRep :
    Subring.orbitOfRep UZ (standardRep c) {![1, 0]} =
      Submodule.span ℤ {![1, 0], standardRep c x[typeAOneRoots 1] ![1, 0]} := by
  let e : Fin 1 ≃ negRoots _ (typeASimplyConnectedBase 1) :=
    { toFun := fun _ ↦ ⟨typeAOneRoots 1, (mem_negRoots_iff _).2 rfl⟩
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun i ↦ Subtype.ext ((mem_negRoots_iff _).1 i.property).symm }
  have hmon (a : Fin 1 → ℕ) :
      rootMonomial c (fun k ↦ (e k).val) a = dividedPower (a 0) x[typeAOneRoots 1] := by
    rw [rootMonomial_succ, rootMonomial_empty, mul_one]
    rfl
  rw [orbitOfRep_kostantForm_eq_span_rootMonomial c bY (isCartanWeightVector_standardRep c)
    (standardRep_root_apply_eq_zero c) e]
  simp only [hmon]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, rfl⟩
    dsimp only
    obtain h | h | h : a 0 = 0 ∨ a 0 = 1 ∨ 2 ≤ a 0 := by omega
    · rw [h, dividedPower_zero, map_one (standardRep c)]
      exact Submodule.subset_span (.inl rfl)
    · rw [h, dividedPower_one]
      exact Submodule.subset_span (.inr rfl)
    · rw [standardRep_dividedPower_root_one c h]
      exact zero_mem _
  · rintro _ (rfl | rfl)
    · exact Submodule.subset_span ⟨fun _ ↦ 0, by simp⟩
    · exact Submodule.subset_span ⟨fun _ ↦ 1, by simp only [dividedPower_one]⟩

/-- The lattice `ℤ v ⊕ ℤ (F v / 2)` is not stable under the Kostant form: `E` lies in the form and
sends `F v / 2` to `v / 2`. -/
theorem exists_apply_notMem_span :
    ∃ u ∈ UZ, ∃ w ∈ Submodule.span ℤ
        {![1, 0], (2⁻¹ : ℚ) • standardRep c x[typeAOneRoots 1] ![1, 0]},
      standardRep c u w = (2⁻¹ : ℚ) • ![1, 0] ∧
      standardRep c u w ∉
        Submodule.span ℤ {![1, 0], (2⁻¹ : ℚ) • standardRep c x[typeAOneRoots 1] ![1, 0]} := by
  have h : standardRep c x[typeAOneRoots 0] ((2⁻¹ : ℚ) • standardRep c x[typeAOneRoots 1] ![1, 0]) =
      (2⁻¹ : ℚ) • ![1, 0] := by
    rw [map_smul, standardRep_root_one, standardRep_root_zero]
    simp
  refine ⟨x[typeAOneRoots 0], ?_, _, Submodule.subset_span (.inr rfl), h, fun hmem ↦ ?_⟩
  · exact rootVector_mem_kostantForm _ _ (typeAOneRoots 0)
  · rw [h, standardRep_root_one, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have h0 : (a : ℚ) = 2⁻¹ := by simpa using congrFun hab 0
    exact notMem_range_intCast_of_halfInteger ⟨0, by norm_num⟩ ⟨a, h0⟩

end SL2

end TauCeti.Examples.KostantFullHighestWeight
