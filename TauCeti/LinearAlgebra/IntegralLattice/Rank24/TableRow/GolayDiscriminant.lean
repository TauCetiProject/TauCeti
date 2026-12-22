/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.TableRow.A1TwentyFour.CodeAutomorphism
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.TableRow.A2Twelfth

/-!
# Golay automorphisms on the discriminant groups of the table root lattices

The relevant quotient for a glued lattice is the discriminant group of its root sublattice.
For the rows `A₁²⁴` and `A₂¹²`, we restrict the table automorphisms to this sublattice and
compute their actions on *all* discriminant classes, including classes outside the glue
subgroup. In systematic Golay coordinates these are the original code automorphisms.

The coordinate conventions follow Conway and Sloane, *Sphere Packings, Lattices and Groups*,
3rd ed., Chapter 16 §1, Table 16.1. See also Ebeling, *Lattices and Codes*, Chapters 1 and 3.
-/

public section

namespace TauCeti.RootfulNiemeierType

open DynkinType IntegralLattice

-- Compare both actions in the constant family. The sign is attached to the source.
private theorem exists_root_action (r : RootfulNiemeierType) {n : ℕ} {T : DynkinType}
    (ht : T.IsSimplyLaced) (hv : T.Valid) (p : Fin n ≃ Fin r.components.length)
    (h : ∀ i, r.componentType (p i) = T)
    (c : (∀ i, Fin (r.componentType i).rank → ℚ) → Fin n → Fin T.rank → ℚ)
    (hc : ∀ x i j, c x i j = x (p i) (Fin.cast (congrArg rank (h i)).symm j))
    (g : r.glueModule → ∀ _ : Fin n, T.glueAlphabet ht)
    (hg : ∀ w, piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType p h
      (hs := fun _ ↦ ht) w = g w)
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) (F : Isometry r.lattice r.lattice)
    (hF : ∀ x j, c (F x) j = u (σ.symm j) • c x (σ.symm j)) :
    ∃ f : Isometry r.rootLattice r.rootLattice, (∀ x, f x = F x) ∧
      ∀ w : r.glueModule,
        let d := glueWordIsometry r.componentType
          r.isSimplyLaced_componentType r.valid_componentType
        g (d.symm (f.discriminantGroupEquiv (d w))) =
          fun j ↦ u (σ.symm j) • g w (σ.symm j) := by
  let C : Isometry r.rootLattice (IntegralLattice.pi fun _ : Fin n ↦ T.rootLattice ht) :=
    Isometry.piCongr' p.symm fun i ↦ (r.componentType (p i)).rootLatticeIsometryOfEq
      (r.isSimplyLaced_componentType _) (h i) ht
  let P := (Isometry.pi fun i ↦ Isometry.unitsSMul (u i) (T.rootLattice ht)).trans
    (Isometry.piCongrLeft (fun _ ↦ T.rootLattice ht) σ)
  have hC (x) : C x = c x := by
    ext i j
    unfold C
    rw [hc, Isometry.piCongr'_apply, rootLatticeIsometryOfEq_apply]
    -- The dependent coordinate index p.symm.symm i reduces to p i.
    rfl
  refine ⟨(C.trans P).trans C.symm, fun x ↦ ?_, ?_⟩
  · have hinj : Function.Injective (fun x ↦ C x) := C.injective
    apply hinj
    dsimp only
    rw [Isometry.trans_apply, Isometry.apply_symm_apply, Isometry.trans_apply, hC, hC]
    funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    unfold P
    rw [hF, Equiv.symm_apply_apply, Isometry.trans_apply, Isometry.piCongrLeft_apply_apply,
      Isometry.pi_apply, Isometry.unitsSMul_apply, Units.smul_def]
  let d := glueWordIsometry r.componentType r.isSimplyLaced_componentType r.valid_componentType
  let D := glueWordIsometry (fun _ : Fin n ↦ T) (fun _ ↦ ht) (fun _ ↦ hv)
  have hD (w : r.glueModule) : C.discriminantGroupEquiv (d w) = D (g w) := by
    -- Identify the quadratic module carrier with the underlying discriminant group.
    erw [← hg, ← Isometry.discriminantQuadraticIsometry_apply C (isEven_pi_rootLattice _ _)]
    refine (discriminantQuadraticIsometry_piCongr'_glueWordIsometry _ _ r.valid_componentType
      (s := fun _ ↦ T) (hs := fun _ ↦ ht) (fun _ ↦ hv) p.symm
      (fun i ↦ (r.componentType (p i)).rootLatticeIsometryOfEq
        (r.isSimplyLaced_componentType _) (h i) ht)
      _ (fun i x ↦ glueAlphabetIsometry_ofEq (h i) _ _ _ _ x) w).trans ?_
    exact congrArg D (funext fun i ↦ (piGlueAlphabetCongr_apply _ _ p h
      (hs := fun _ ↦ ht) w i).symm)
  intro w
  apply EquivLike.injective D
  -- The quadratic module carrier reduces to the underlying discriminant group.
  erw [← hD, QuadraticMap.IsometryEquiv.apply_symm_apply]
  erw [Isometry.discriminantGroupEquiv_trans,
    LinearEquiv.trans_apply, Isometry.discriminantGroupEquiv_symm, LinearEquiv.apply_symm_apply,
    Isometry.discriminantGroupEquiv_trans, LinearEquiv.trans_apply, hD]
  erw [← Isometry.discriminantQuadraticIsometry_apply P (isEven_pi_rootLattice _ _)]
  exact discriminantQuadraticIsometry_signedPerm_glueWordIsometry hv u σ (g w)

/-- Every binary Golay permutation restricts from the table lattice to its root lattice.
On the root discriminant group, in Golay coordinates, it moves position `i` to `e i`. -/
theorem exists_a1TwentyFourthRootIsometry_golayAut (e : Equiv.Perm (Fin 24))
    (he : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm ∈ permutationAut BinaryGolay.code) :
    ∃ f : Isometry a1TwentyFourth.rootLattice a1TwentyFourth.rootLattice,
      (∀ x, f x = a1TwentyFourthLatticeGolayAutIsometry e he x) ∧
      ∀ w : a1TwentyFourth.glueModule,
        let d := glueWordIsometry a1TwentyFourth.componentType
          a1TwentyFourth.isSimplyLaced_componentType a1TwentyFourth.valid_componentType
        a1TableToGolayIsometry (a1TwentyFourthGlueIsometry
          (d.symm (f.discriminantGroupEquiv (d w)))) =
          fun j ↦ a1TableToGolayIsometry (a1TwentyFourthGlueIsometry w) (e.symm j) := by
  obtain ⟨f, hf, hd⟩ := exists_root_action a1TwentyFourth (isSimplyLaced_A 1)
    (valid_A.mpr le_rfl) (finCongr length_components_a1TwentyFourth.symm)
    (fun _ ↦ componentType_a1TwentyFourth _) a1TwentyFourthLatticeIsometry
    a1TwentyFourthLatticeIsometry_apply a1TwentyFourthGlueIsometry
    (fun w ↦ by rw [a1TwentyFourthGlueIsometry_def]) 1
    (a1TableToGolayPerm * e * a1TableToGolayPerm⁻¹)
    (a1TwentyFourthLatticeGolayAutIsometry e he) (by
      intro x j
      rw [a1TwentyFourthLatticeIsometry_golayAut_apply, a1TwentyFourthGolayAutIsometry_apply]
      simp only [Pi.one_apply, one_smul]
      exact congrArg (a1TwentyFourthLatticeIsometry x)
        (by simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]))
  refine ⟨f, hf, fun w ↦ ?_⟩
  funext j
  rw [a1TableToGolayIsometry_apply, hd w, a1TableToGolayIsometry_apply]
  simp only [Pi.one_apply, one_smul]
  exact congrArg (fun k ↦ typeA1GlueAlphabetZModStandardIsometry (a1TwentyFourthGlueIsometry w k))
    (by simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def])

/-- For any monomial automorphism of the ternary Golay code, there are integer signs
realizing it such that the corresponding table isometry restricts to the root lattice
and acts on its discriminant group by the given monomial map in Golay coordinates. -/
theorem exists_a2TwelfthRootIsometry_golayAut (u : Fin 12 → (ZMod 3)ˣ)
    (e : Equiv.Perm (Fin 12)) (he : monomialEquiv u e ∈ monomialAut TernaryGolay.code) :
    ∃ (v : Fin 12 → ℤˣ) (hv : monomialEquiv u e = signedEquiv v e)
      (f : Isometry a2Twelfth.rootLattice a2Twelfth.rootLattice),
      (∀ x, f x = a2TwelfthLatticeGolayAutIsometry v e (hv ▸ he) x) ∧
      ∀ w : a2Twelfth.glueModule,
        let d := glueWordIsometry a2Twelfth.componentType a2Twelfth.isSimplyLaced_componentType
          a2Twelfth.valid_componentType
        a2TwelfthGolayIsometry (a2TwelfthGlueModuleIsometry
          (d.symm (f.discriminantGroupEquiv (d w)))) =
          monomialEquiv u e (a2TwelfthGolayIsometry (a2TwelfthGlueModuleIsometry w)) := by
  have signs : ∀ a : (ZMod 3)ˣ, a = 1 ∨ a = -1 := by decide
  obtain ⟨v, hv⟩ := (exists_signed_monomialEquiv_iff u e).mpr fun i ↦ signs (u i)
  have he' : signedEquiv (R := ZMod 3) v e ∈ monomialAut TernaryGolay.code := hv ▸ he
  let p := a2TwelfthDestinationToSource
  obtain ⟨f, hf, hd⟩ := exists_root_action a2Twelfth (isSimplyLaced_A 2)
    (valid_A.mpr one_le_two) (finCongr length_components_a2Twelfth.symm)
    (fun _ ↦ componentType_a2Twelfth _) a2TwelfthLatticeIsometry
    a2TwelfthLatticeIsometry_apply a2TwelfthGlueModuleIsometry
    piGlueAlphabetCongr_eq_a2TwelfthGlueModuleIsometry
    (a2TwelfthGolayAutSign v e) (p * e * p⁻¹) (a2TwelfthLatticeGolayAutIsometry v e he') (by
      intro x j
      rw [a2TwelfthLatticeIsometry_a2TwelfthLatticeGolayAutIsometry_apply,
        a2TwelfthGolayAutIsometry_apply]
      simp only [p, a2TwelfthGolayAutSign_apply, Equiv.Perm.mul_def, Equiv.Perm.inv_def,
        Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply])
  refine ⟨v, hv, f, hf, fun w ↦ ?_⟩
  refine (congrArg a2TwelfthGolayIsometry (hd w)).trans ?_
  rw [hv]
  exact a2TwelfthGolayIsometry_golayAut v e _

end TauCeti.RootfulNiemeierType
