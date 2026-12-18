/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Picard
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

/-!
# Picard lattices of the projective plane and point blow-up towers

On an integral projective scheme `X` of dimension at most two over a field `k` with factorial
local rings whose Picard group `Additive (LineBundleClass X)` is finite and free over `ℤ`, the
surface intersection pairing defines the **Picard lattice** `picardLattice k hdim`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_canonicalBundle_projectivePlane`:
  `K_{ℙ²}² = 9`.
* `TauCeti.AlgebraicGeometry.Chow.picardLattice`,
  `TauCeti.AlgebraicGeometry.Chow.picardLatticeProjectivePlaneIsometry`,
  `TauCeti.AlgebraicGeometry.Chow.isUnimodular_picardLattice_projectivePlane`,
  `TauCeti.AlgebraicGeometry.Chow.signature_picardLattice_projectivePlane`,
  `TauCeti.AlgebraicGeometry.Chow.finrank_picard_add_canonical_self_projectivePlane`:
  `Pic(ℙ²) ≅ ⟨1⟩` and `rank Pic(ℙ²) + K_{ℙ²}² = 10`.
* `TauCeti.AlgebraicGeometry.Chow.picardLatticeBlowupTowerRationalIsometry`,
  `TauCeti.AlgebraicGeometry.Chow.isUnimodular_picardLattice_iff_of_isRegularPointTower`,
  `TauCeti.AlgebraicGeometry.Chow.signature_picardLattice_of_isRegularPointTower`:
  rational point blow-ups yield `Pic(Y) ≅ Pic(X) ⊕ -I_n` and preserve unimodularity. For `rank Pic + K²`
  invariance, see
  `IsRegularPointTower.finrank_picard_add_canonical_self_of_centreResidueDegree_eq_one`).

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Example 1.4.1 and Propositions 3.2 and 3.3.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter I.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.SymmetricAlgebra
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section PicardLattice

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]

/-- The Picard lattice of an integral projective scheme of dimension at most two over a field
with factorial local rings and finite free Picard group. -/
noncomputable def picardLattice (hdim : topologicalKrullDim X ≤ 2) :
    IntegralLattice (ℚ ⊗[ℤ] Additive (LineBundleClass X)) :=
  IntegralLattice.ofIntegralForm (classIntersectionForm k hdim)
    (classIntersectionForm_isSymm k hdim)

/-- The identification between `Additive (LineBundleClass X)` and `picardLattice k hdim`. -/
noncomputable def picardLatticeCarrierEquiv (hdim : topologicalKrullDim X ≤ 2) :
    Additive (LineBundleClass X) ≃ₗ[ℤ] picardLattice k hdim :=
  IntegralLattice.ofIntegralForm.carrierEquiv
    (classIntersectionForm k hdim) (classIntersectionForm_isSymm k hdim)

@[simp]
theorem coe_picardLatticeCarrierEquiv_apply (hdim : topologicalKrullDim X ≤ 2)
    (a : Additive (LineBundleClass X)) :
    (picardLatticeCarrierEquiv k hdim a : ℚ ⊗[ℤ] Additive (LineBundleClass X)) = 1 ⊗ₜ[ℤ] a :=
  IntegralLattice.ofIntegralForm.coe_carrierEquiv_apply _ _ a

@[simp]
theorem integralForm_picardLatticeCarrierEquiv (hdim : topologicalKrullDim X ≤ 2)
    (a b : Additive (LineBundleClass X)) :
    (picardLattice k hdim).integralForm
        (picardLatticeCarrierEquiv k hdim a) (picardLatticeCarrierEquiv k hdim b) =
      classIntersectionNumber k X a.toMul b.toMul :=
  (IntegralLattice.ofIntegralForm.integralForm_carrierEquiv
    (classIntersectionForm k hdim) (classIntersectionForm_isSymm k hdim) a b).trans
      (classIntersectionForm_apply k hdim a b)

@[simp]
theorem finrank_picardLattice (hdim : topologicalKrullDim X ≤ 2) :
    Module.finrank ℤ (picardLattice k hdim) = Module.finrank ℤ (Additive (LineBundleClass X)) :=
  (picardLatticeCarrierEquiv k hdim).symm.finrank_eq

end PicardLattice

section ProjectivePlane

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The finiteness and regularity hypotheses for the Picard lattice of a projective plane. -/
theorem projectivePlane_picard_facts (hV : Module.finrank k V = 3) :
    Module.Finite k V ∧ Nontrivial V ∧ IsRegular (Proj (homogeneousSubmodule k V)) ∧
      Module.Free ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) ∧
      Module.Finite ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) := by
  have := Module.finite_of_finrank_eq_succ hV
  have := Module.nontrivial_of_finrank_eq_succ hV
  exact ⟨inferInstance, inferInstance,
    IsRegular.of_smooth (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)),
    moduleFree_picard_proj (k := k) (V := V) (by omega),
    moduleFinite_picard_proj (k := k) (V := V) (by omega)⟩

/-- The projective plane Picard lattice with its finiteness and regularity instances. -/
noncomputable abbrev picardLatticeProjectivePlane (hV : Module.finrank k V = 3) :
    IntegralLattice (ℚ ⊗[ℤ] Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) := by
  obtain ⟨_, _, _, _, _⟩ := projectivePlane_picard_facts hV
  exact picardLattice k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV)

/-- Unfold the projective plane lattice with the instances supplied by the rank hypothesis. -/
theorem picardLatticeProjectivePlane_eq (hV : Module.finrank k V = 3)
    [Module.Finite k V] [Nontrivial V] [IsRegular (Proj (homogeneousSubmodule k V))]
    [Module.Free ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V))))]
    [Module.Finite ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V))))] :
    picardLatticeProjectivePlane hV =
      picardLattice k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV) := (rfl)

/-- **The Picard lattice of `ℙ²` is `⟨1⟩`.** -/
noncomputable def picardLatticeProjectivePlaneIsometry (hV : Module.finrank k V = 3) :
    (picardLatticeProjectivePlane hV).Isometry
      (IntegralLattice.rankOne 1) := by
  obtain ⟨_, _, _, _, _⟩ := projectivePlane_picard_facts hV
  rw [picardLatticeProjectivePlane_eq hV]
  let hdim := topologicalKrullDim_proj_le_of_finrank_eq_succ hV
  let e : picardLattice k hdim ≃ₗ[ℤ] IntegralLattice.rankOne 1 :=
    (picardLatticeCarrierEquiv k hdim).symm.trans
      ((picardTwistEquiv (by omega)).toIntLinearEquiv.trans
        (IntegralLattice.rankOneCarrierEquiv 1))
  refine IntegralLattice.Isometry.ofCarrierEquiv e fun x y ↦ ?_
  obtain ⟨a, rfl⟩ := (picardLatticeCarrierEquiv k hdim).surjective x
  obtain ⟨b, rfl⟩ := (picardLatticeCarrierEquiv k hdim).surjective y
  simp [e, classIntersectionNumber_projectivePlane hV]

/-- The Picard lattice of `ℙ²` is unimodular. -/
theorem isUnimodular_picardLattice_projectivePlane (hV : Module.finrank k V = 3) :
    (picardLatticeProjectivePlane hV).IsUnimodular :=
  (picardLatticeProjectivePlaneIsometry hV).isUnimodular_iff.mpr
    ((IntegralLattice.isUnimodular_rankOne_iff 1).mpr isUnit_one)

/-- The Picard lattice of `ℙ²` has signature `(1, 0, 0)`. -/
theorem signature_picardLattice_projectivePlane (hV : Module.finrank k V = 3) :
    (picardLatticeProjectivePlane hV).signature = (1, 0, 0) :=
  ((picardLatticeProjectivePlaneIsometry hV).signature_eq).trans
    (IntegralLattice.rankOne_signature_of_pos zero_lt_one)

end ProjectivePlane

section BlowupTower

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X] [IsRegular X]
  {T : BlowupTower X n Y} (hT : BlowupTower.IsRegularPointTower X T)
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]

include hT in
/-- Projectivity, regularity and a finite free Picard group ascend the tower. -/
theorem tower_picard_facts
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))] :
    Y.IsProjectiveOver k ∧ IsIntegral Y ∧ IsRegular Y ∧
      Module.Free ℤ (Additive (LineBundleClass Y)) ∧
      Module.Finite ℤ (Additive (LineBundleClass Y)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  exact ⟨T.isProjectiveOver k, hT.isIntegral, hT.isRegular,
    hT.moduleFree_picard, hT.moduleFinite_picard⟩

/-- The Picard lattice at the top of a regular point tower, with instances from its base. -/
noncomputable abbrev picardLatticeOfTower
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdimY : topologicalKrullDim Y ≤ 2) :
    IntegralLattice (ℚ ⊗[ℤ] Additive (LineBundleClass Y)) := by
  obtain ⟨_, _, _, _, _⟩ := tower_picard_facts (k := k) hT
  exact picardLattice k hdimY

/-- Identify the tower lattice with the Picard lattice of its top scheme. -/
theorem picardLatticeOfTower_eq
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    [Y.IsProjectiveOver k] [IsIntegral Y] [IsRegular Y]
    [Module.Free ℤ (Additive (LineBundleClass Y))] [Module.Finite ℤ (Additive (LineBundleClass Y))]
    (hdimY : topologicalKrullDim Y ≤ 2) :
    picardLatticeOfTower (k := k) hT hdimY = picardLattice k hdimY := (rfl)

/-- **Picard lattice of a rational-centre point blow-up tower.** When every blown-up point has
residue degree one over `k`, the Picard lattice is isometric to `Pic(X) ⊕ -I_n`. -/
noncomputable def picardLatticeBlowupTowerRationalIsometry
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    (picardLatticeOfTower (k := k) hT hdimY).Isometry
      ((picardLattice k hdimX).orthogonalSum (-IntegralLattice.unitLattice (Fin n))) := by
  obtain ⟨_, _, _, _, _⟩ := tower_picard_facts (k := k) hT
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rw [picardLatticeOfTower_eq hT hdimY]
  let eU : (Fin n → ℤ) ≃ₗ[ℤ] ↥(-IntegralLattice.unitLattice (Fin n)) :=
    (IntegralLattice.ofGramMatrixBasisFunEquiv (ι := Fin n) 1 Matrix.isSymm_one).trans <|
      LinearEquiv.ofEq _ (-IntegralLattice.unitLattice (Fin n)).carrier <| by
        rw [IntegralLattice.neg_carrier, IntegralLattice.unitLattice_carrier_eq_span_basisFun,
          IntegralLattice.ofGramMatrix_carrier]
  have hU (f g : Fin n → ℤ) :
      (-IntegralLattice.unitLattice (Fin n)).integralForm (eU f) (eU g) = -∑ i, f i * g i := by
    rw [IntegralLattice.integralForm_neg_apply]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, IntegralLattice.integralForm_cast, IntegralLattice.unitLattice_form_apply]
    simp [eU]
  let eL : picardLattice k hdimY ≃ₗ[ℤ]
      ((picardLattice k hdimX).orthogonalSum (-IntegralLattice.unitLattice (Fin n))) :=
    (picardLatticeCarrierEquiv k hdimY).symm.trans (hT.picardEquiv.symm.toIntLinearEquiv.trans
      (((picardLatticeCarrierEquiv k hdimX).prodCongr eU).trans
        (IntegralLattice.orthogonalSumCarrierEquiv _ _).symm))
  refine IntegralLattice.Isometry.ofCarrierEquiv eL fun x y ↦ ?_
  obtain ⟨u, rfl⟩ := (picardLatticeCarrierEquiv k hdimY).surjective x
  obtain ⟨v, rfl⟩ := (picardLatticeCarrierEquiv k hdimY).surjective y
  obtain ⟨a, rfl⟩ := hT.picardEquiv.surjective u; obtain ⟨b, rfl⟩ := hT.picardEquiv.surjective v
  rw [IntegralLattice.integralForm_orthogonalSum]
  simp only [eL, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    AddEquiv.coe_toIntLinearEquiv, AddEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
    IntegralLattice.orthogonalSumFst_apply, IntegralLattice.orthogonalSumSnd_apply,
    LinearEquiv.apply_symm_apply, integralForm_picardLatticeCarrierEquiv,
    hU]
  simp only [BlowupTower.IsRegularPointTower.coe_picardEquiv,
    hT.classIntersectionNumber_picardHom k, hdeg, Nat.cast_one,
    mul_one, sub_eq_add_neg]

/-- A rational-centre regular point blow-up tower preserves unimodularity of `picardLattice`. -/
theorem isUnimodular_picardLattice_iff_of_isRegularPointTower
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    (picardLatticeOfTower (k := k) hT hdimY).IsUnimodular ↔
      (picardLattice k hdimX).IsUnimodular := by
  obtain ⟨_, _, _, _, _⟩ := tower_picard_facts (k := k) hT
  rw [(picardLatticeBlowupTowerRationalIsometry hT hdimX hdimY hdeg).isUnimodular_iff,
    IntegralLattice.isUnimodular_orthogonalSum_iff, IntegralLattice.isUnimodular_neg_iff]
  exact and_iff_left (IntegralLattice.isUnimodular_unitLattice (Fin n))

/-- A rational-centre regular point tower of length `n` adds `(0, 0, n)` to the signature. -/
theorem signature_picardLattice_of_isRegularPointTower
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    (picardLatticeOfTower (k := k) hT hdimY).signature = ((picardLattice k hdimX).sigPos,
      (picardLattice k hdimX).sigNull, (picardLattice k hdimX).sigNeg + n) := by
  obtain ⟨_, _, _, _, _⟩ := tower_picard_facts (k := k) hT
  have hsig := IntegralLattice.unitLattice_signature (Fin n)
  simp only [IntegralLattice.signature, Fintype.card_fin, Prod.mk.injEq] at hsig
  rw [(picardLatticeBlowupTowerRationalIsometry hT hdimX hdimY hdeg).signature_eq,
    IntegralLattice.signature_orthogonalSum, IntegralLattice.sigPos_neg,
    IntegralLattice.sigNull_neg, IntegralLattice.sigNeg_neg, hsig.2.2, hsig.2.1, hsig.1,
    add_zero, add_zero]

end BlowupTower

end TauCeti.AlgebraicGeometry.Chow
