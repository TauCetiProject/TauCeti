/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Chevalley.Transport
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.HighestWeight
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.RankOne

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

/-- The positive root `α` of the root datum of `SL₂`. -/
def pos : Fin (1 * (1 + 1)) := typeAIndexEquiv 1 ⟨(0, 1), by decide⟩

/-- The negative root `-α` of the root datum of `SL₂`. -/
def neg : Fin (1 * (1 + 1)) := typeAIndexEquiv 1 ⟨(1, 0), by decide⟩

private theorem eq_pos_or_eq_neg (i : Fin (1 * (1 + 1))) : i = pos ∨ i = neg := by
  obtain ⟨p, rfl⟩ := (typeAIndexEquiv 1).surjective i
  exact (typeAIndex_one_eq_or_eq p).imp (congrArg _) (congrArg _)

private theorem neg_ne_pos : neg ≠ pos :=
  (typeAIndexEquiv 1).injective.ne (by decide)

private theorem root_pos : (typeASimplyConnectedRootDatum 1).root pos = fun _ ↦ 2 := by
  ext k
  rw [pos, root_typeAIndexEquiv]
  revert k; decide

private theorem root_neg : (typeASimplyConnectedRootDatum 1).root neg = fun _ ↦ -2 := by
  ext k
  rw [neg, root_typeAIndexEquiv]
  revert k; decide

private theorem coroot_pos : (typeASimplyConnectedRootDatum 1).coroot pos = fun _ ↦ 1 := by
  ext k
  rw [pos, coroot_typeAIndexEquiv]
  revert k; decide

private theorem coroot_neg : (typeASimplyConnectedRootDatum 1).coroot neg = fun _ ↦ -1 := by
  ext k
  rw [neg, coroot_typeAIndexEquiv]
  revert k; decide

/-- The two roots of `SL₂` take the values `2` and `-2`. -/
private theorem root_apply_eq_or_eq (i : Fin (1 * (1 + 1))) :
    (typeASimplyConnectedRootDatum 1).root i 0 = 2 ∨
      (typeASimplyConnectedRootDatum 1).root i 0 = -2 := by
  rcases eq_pos_or_eq_neg i with rfl | rfl
  · exact .inl (congrFun root_pos 0)
  · exact .inr (congrFun root_neg 0)

private theorem root_pos_add_root_neg :
    (typeASimplyConnectedRootDatum 1).root pos + (typeASimplyConnectedRootDatum 1).root neg =
      0 := by
  rw [root_pos, root_neg]
  ext
  simp

attribute [local instance 100] LieRing.ofAssociativeRing

variable (c : (typeASimplyConnectedRootDatum 1).ChevalleyConstants)

/-- The integral matrices of the standard representation: the cocharacter `y` acts by
`diag(y, -y)`, and the root vectors of `α` and `-α` act by the two elementary matrices. -/
private noncomputable def standardLieHom :
    ChevalleyLieAlgebra c →ₗ⁅ℤ⁆ Matrix (Fin 2) (Fin 2) ℚ :=
  liftLieHom c ((LinearMap.proj 0).smulRight (Matrix.single 0 0 1 - Matrix.single 1 1 1))
    (fun i ↦ if i = pos then Matrix.single 0 1 1 else Matrix.single 1 0 1)
    (fun y z ↦ by simp [-zsmul_eq_mul])
    (fun y i ↦ by
      rw [toLinearMap_typeASimplyConnectedRootDatum]
      rcases eq_pos_or_eq_neg i with rfl | rfl
      · rw [ite_eq_left rfl, root_pos, LinearMap.smulRight_apply, smul_lie,
          (isSl2Triple_matrix_single (0 : Fin 2) 1 zero_ne_one).lie_h_e_nsmul, ← natCast_zsmul,
          smul_smul]
        simp [dotProduct, mul_comm]
      · rw [ite_eq_right neg_ne_pos, root_neg, LinearMap.smulRight_apply, smul_lie,
          (isSl2Triple_matrix_single (0 : Fin 2) 1 zero_ne_one).lie_h_f_nsmul, ← natCast_zsmul,
          ← neg_smul, smul_smul]
        simp [dotProduct, mul_comm])
    (fun {i j} h ↦ by
      have h0 : (typeASimplyConnectedRootDatum 1).root i 0 +
        (typeASimplyConnectedRootDatum 1).root j 0 = 0 := congrFun h 0
      rcases eq_pos_or_eq_neg i with rfl | rfl <;> rcases eq_pos_or_eq_neg j with rfl | rfl
      · rw [root_pos] at h0
        norm_num at h0
      · rw [ite_eq_left rfl, ite_eq_right neg_ne_pos, coroot_pos,
          (isSl2Triple_matrix_single (0 : Fin 2) 1 zero_ne_one).lie_e_f]
        simp
      · rw [ite_eq_left rfl, ite_eq_right neg_ne_pos, coroot_neg, ← lie_skew,
          (isSl2Triple_matrix_single (0 : Fin 2) 1 zero_ne_one).lie_e_f]
        simp
      · rw [root_neg] at h0
        norm_num at h0)
    (fun {i j k} h ↦ by
      -- No sum of two roots is a root.
      have h0 : (typeASimplyConnectedRootDatum 1).root k 0 =
        (typeASimplyConnectedRootDatum 1).root i 0 +
          (typeASimplyConnectedRootDatum 1).root j 0 := congrFun h 0
      have := root_apply_eq_or_eq i
      have := root_apply_eq_or_eq j
      have := root_apply_eq_or_eq k
      omega)
    (fun {i j} _ h ↦ by
      rcases eq_pos_or_eq_neg i with rfl | rfl <;> rcases eq_pos_or_eq_neg j with rfl | rfl
      · exact lie_self _
      · exact absurd root_pos_add_root_neg h
      · exact absurd ((add_comm _ _).trans root_pos_add_root_neg) h
      · exact lie_self _)

private theorem standardLieHom_root_pos : standardLieHom c (root c pos) = Matrix.single 0 1 1 :=
  (liftLieHom_root ..).trans (ite_eq_left rfl)

private theorem standardLieHom_root_neg : standardLieHom c (root c neg) = Matrix.single 1 0 1 :=
  (liftLieHom_root ..).trans (ite_eq_right neg_ne_pos)

/-- The standard representation of `SL₂` on `ℚ²`, as a representation of the enveloping algebra of
the rational Chevalley Lie algebra of its root datum. -/
noncomputable def standardRep :
    _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ]
      Module.End ℚ (Fin 2 → ℚ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom.comp
    (_root_.UniversalEnvelopingAlgebra.lift ℚ ((standardLieHom c).liftBaseChange ℚ))

local notation "x[" i "]" => _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i)

private theorem standardRep_ι (x : ChevalleyLieAlgebra c) (w : Fin 2 → ℚ) :
    standardRep c (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] x)) w =
      (standardLieHom c x).mulVec w := by
  simp [standardRep, Matrix.toLinAlgEquiv'_apply]

/-- The cocharacter `y` acts by `diag(y, -y)`. -/
theorem standardRep_cartan (y : Fin 1 → ℤ) (w : Fin 2 → ℚ) :
    standardRep c (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c y)) w =
      ![y 0 * w 0, -(y 0 * w 1)] := by
  rw [standardRep_ι, standardLieHom, liftLieHom_cartan, LinearMap.smulRight_apply,
    ← Int.cast_smul_eq_zsmul ℚ]
  ext k
  fin_cases k <;> simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.single_mulVec]

/-- The root vector of `α` sends `(a, b)` to `(b, 0)`. -/
theorem standardRep_root_pos (w : Fin 2 → ℚ) : standardRep c x[pos] w = ![w 1, 0] := by
  rw [standardRep_ι, standardLieHom_root_pos]
  ext k
  fin_cases k <;> simp [Matrix.single_mulVec]

/-- The root vector of `-α` sends `(a, b)` to `(0, a)`. -/
theorem standardRep_root_neg (w : Fin 2 → ℚ) : standardRep c x[neg] w = ![0, w 0] := by
  rw [standardRep_ι, standardLieHom_root_neg]
  ext k
  fin_cases k <;> simp [Matrix.single_mulVec]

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
  rcases eq_pos_or_eq_neg i with rfl | rfl
  · rw [standardRep_root_pos]
    simp
  · rw [neg, isPos_typeAIndexEquiv_iff] at hi
    exact absurd hi (by decide)

/-- The divided powers of the root vector of `-α` of degree at least two kill the module. -/
theorem standardRep_dividedPower_root_neg {n : ℕ} (hn : 2 ≤ n) (w : Fin 2 → ℚ) :
    standardRep c (dividedPower n x[neg]) w = 0 := by
  have hsq : standardRep c x[neg] ^ 2 = 0 := LinearMap.ext fun u ↦ by
    rw [pow_two, mul_apply_eq_comp, standardRep_root_neg, standardRep_root_neg]
    simp
  rw [map_dividedPower, dividedPower_def, pow_eq_zero_of_le hn hsq, smul_zero, LinearMap.zero_apply]

variable {J : Type*} (bY : Basis J ℤ (Fin 1 → ℤ))

local notation "UZ" => kostantForm (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
  (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))

/-- The only negative root. -/
private theorem mem_negRoots_iff (i : Fin (1 * (1 + 1))) :
    i ∈ negRoots _ (typeASimplyConnectedBase 1) ↔ i = neg := by
  rw [mem_negRoots]
  rcases eq_pos_or_eq_neg i with rfl | rfl
  · rw [pos, isPos_typeAIndexEquiv_iff]
    exact iff_of_false (by decide) neg_ne_pos.symm
  · rw [neg, isPos_typeAIndexEquiv_iff]
    exact iff_of_true (by decide) rfl

/-- The orbit of `v = (1, 0)` in the standard module of `SL₂` is `ℤ v ⊕ ℤ F v`, the lattice of
vectors with integral coordinates. -/
theorem orbitOfRep_standardRep :
    Subring.orbitOfRep UZ (standardRep c) {![1, 0]} =
      Submodule.span ℤ {![1, 0], standardRep c x[neg] ![1, 0]} := by
  let e : Fin 1 ≃ negRoots _ (typeASimplyConnectedBase 1) :=
    { toFun := fun _ ↦ ⟨neg, (mem_negRoots_iff _).2 rfl⟩
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun i ↦ Subtype.ext ((mem_negRoots_iff _).1 i.property).symm }
  have hmon (a : Fin 1 → ℕ) :
      rootMonomial c (fun k ↦ (e k).val) a = dividedPower (a 0) x[neg] := by
    rw [rootMonomial_succ, rootMonomial_empty, mul_one]
    rfl
  rw [orbitOfRep_kostantForm_eq_span_rootMonomial c bY (isCartanWeightVector_standardRep c)
    (standardRep_root_apply_eq_zero c) e]
  simp only [hmon]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, rfl⟩
    dsimp only
    obtain h | h | h : a 0 = 0 ∨ a 0 = 1 ∨ 2 ≤ a 0 := by omega
    · rw [h, dividedPower_zero, map_one]
      exact Submodule.subset_span (.inl rfl)
    · rw [h, dividedPower_one]
      exact Submodule.subset_span (.inr rfl)
    · rw [standardRep_dividedPower_root_neg c h]
      exact zero_mem _
  · rintro _ (rfl | rfl)
    · exact Submodule.subset_span ⟨fun _ ↦ 0, by simp⟩
    · exact Submodule.subset_span ⟨fun _ ↦ 1, by simp only [dividedPower_one]⟩

/-- The lattice `ℤ v ⊕ ℤ (F v / 2)` is not stable under the Kostant form: `E` lies in the form and
sends `F v / 2` to `v / 2`. -/
theorem exists_apply_notMem_span :
    ∃ u ∈ UZ, ∃ w ∈ Submodule.span ℤ {![1, 0], (2⁻¹ : ℚ) • standardRep c x[neg] ![1, 0]},
      standardRep c u w = (2⁻¹ : ℚ) • ![1, 0] ∧
      standardRep c u w ∉
        Submodule.span ℤ {![1, 0], (2⁻¹ : ℚ) • standardRep c x[neg] ![1, 0]} := by
  have h : standardRep c x[pos] ((2⁻¹ : ℚ) • standardRep c x[neg] ![1, 0]) =
      (2⁻¹ : ℚ) • ![1, 0] := by
    rw [map_smul, standardRep_root_neg, standardRep_root_pos]
    simp
  refine ⟨x[pos], ?_, _, Submodule.subset_span (.inr rfl), h, fun hmem ↦ ?_⟩
  · simpa using dividedPower_mem_kostantForm (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
      (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) pos 1
  · rw [h, standardRep_root_neg, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have h0 : (a : ℚ) = 2⁻¹ := by simpa using congrFun hab 0
    have h1 : ((a * 2 : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [h0]; norm_num
    have := Int.cast_injective h1
    omega

end SL2

end TauCeti.Examples.KostantFullHighestWeight
