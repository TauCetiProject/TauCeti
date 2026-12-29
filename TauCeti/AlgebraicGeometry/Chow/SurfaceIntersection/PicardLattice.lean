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

* `TauCeti.AlgebraicGeometry.Chow.picardLattice`,
  `TauCeti.AlgebraicGeometry.Chow.picardLatticeProjectivePlaneIsometry`,
  `TauCeti.AlgebraicGeometry.Chow.isUnimodular_picardLattice_projectivePlane`,
  `TauCeti.AlgebraicGeometry.Chow.signature_picardLattice_projectivePlane`:
  `Pic(ℙ²) ≅ ⟨1⟩`.
* `TauCeti.AlgebraicGeometry.Chow.picardLatticeTowerIsometry`,
  `TauCeti.AlgebraicGeometry.Chow.isUnimodular_picardLatticeTower_iff`,
  `TauCeti.AlgebraicGeometry.Chow.signature_picardLatticeTower`:
  rational point blow-ups yield `Pic(Y) ≅ Pic(X) ⊕ -I_n` and preserve unimodularity.
  For `rank Pic + K²` invariance, see
  `IsRegularPointTower.finrank_picard_add_classIntersectionNumber_canonicalBundle_self_of_centreResidueDegree_eq_one`.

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

-- The lattice and its carrier equivalence unpack the same conjunction below. And-eta
-- identifies it with the tuple of its projections even when the proof is opaque. All
-- three fields are propositions, so proof irrelevance makes the resulting lattice
-- definitionally equal to the one built from the instances in picardLatticeProjectivePlane_eq.
private theorem projectivePlaneInstances (hV : Module.finrank k V = 3) :
    IsRegular (Proj (homogeneousSubmodule k V)) ∧
    Module.Free ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) ∧
    Module.Finite ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) :=
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  haveI := smoothOfRelativeDimension_proj_of_finrank_eq_succ (k := k) (d := 2) hV
  ⟨IsRegular.of_smooth (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)),
    moduleFree_picard_proj (k := k) (V := V) (by omega),
    moduleFinite_picard_proj (k := k) (V := V) (by omega)⟩

/-- Picard lattice of the projective plane on a three-dimensional space. -/
noncomputable def picardLatticeProjectivePlane (hV : Module.finrank k V = 3) :
    IntegralLattice (ℚ ⊗[ℤ] Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) :=
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  let ⟨_, _, _⟩ := projectivePlaneInstances hV
  picardLattice k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV)

/-- Rewrite the plane lattice using any available instances for its Picard group. -/
theorem picardLatticeProjectivePlane_eq (hV : Module.finrank k V = 3)
    [IsRegular (Proj (homogeneousSubmodule k V))]
    [Module.Free ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V))))]
    [Module.Finite ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V))))] :
    have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    picardLatticeProjectivePlane hV =
      picardLattice k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV) := by rfl

/-- Identify line-bundle classes on the plane with its Picard lattice. -/
noncomputable def picardLatticeProjectivePlaneCarrierEquiv (hV : Module.finrank k V = 3) :
    Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))
      ≃ₗ[ℤ] picardLatticeProjectivePlane hV :=
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  let ⟨_, _, _⟩ := projectivePlaneInstances hV
  picardLatticeCarrierEquiv k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV)

@[simp]
theorem coe_picardLatticeProjectivePlaneCarrierEquiv_apply (hV : Module.finrank k V = 3)
    (a : Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) :
    (picardLatticeProjectivePlaneCarrierEquiv hV a :
      ℚ ⊗[ℤ] Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) = 1 ⊗ₜ[ℤ] a :=
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  let ⟨_, _, _⟩ := projectivePlaneInstances hV
  coe_picardLatticeCarrierEquiv_apply k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV) a

@[simp]
theorem integralForm_picardLatticeProjectivePlaneCarrierEquiv (hV : Module.finrank k V = 3)
    (a b : Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) :
    (picardLatticeProjectivePlane hV).integralForm
        (picardLatticeProjectivePlaneCarrierEquiv hV a)
        (picardLatticeProjectivePlaneCarrierEquiv hV b) =
      classIntersectionNumber k (Proj (homogeneousSubmodule k V)) a.toMul b.toMul :=
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  let ⟨_, _, _⟩ := projectivePlaneInstances hV
  integralForm_picardLatticeCarrierEquiv k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV) a b

/-- **The Picard lattice of `ℙ²` is `⟨1⟩`.** -/
noncomputable def picardLatticeProjectivePlaneIsometry (hV : Module.finrank k V = 3) :
    (picardLatticeProjectivePlane hV).Isometry
      (IntegralLattice.rankOne 1) :=
  let e : picardLatticeProjectivePlane hV ≃ₗ[ℤ] IntegralLattice.rankOne 1 :=
    (picardLatticeProjectivePlaneCarrierEquiv hV).symm.trans
      ((picardTwistEquiv (by omega)).toIntLinearEquiv.trans
        (IntegralLattice.rankOneCarrierEquiv 1))
  IntegralLattice.Isometry.ofCarrierEquiv (L := picardLatticeProjectivePlane hV) e fun x y ↦ by
    obtain ⟨a, rfl⟩ := (picardLatticeProjectivePlaneCarrierEquiv hV).surjective x
    obtain ⟨b, rfl⟩ := (picardLatticeProjectivePlaneCarrierEquiv hV).surjective y
    simp [e, classIntersectionNumber_projectivePlane hV]

/-- The projective plane isometry sends a line-bundle class to its twisting degree. -/
@[simp]
theorem picardLatticeProjectivePlaneIsometry_apply (hV : Module.finrank k V = 3)
    (a : Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) :
    (picardLatticeProjectivePlaneIsometry hV).carrierEquiv
      (picardLatticeProjectivePlaneCarrierEquiv hV a) =
      IntegralLattice.rankOneCarrierEquiv 1 (picardTwistEquiv (by omega) a) := by
  simp [picardLatticeProjectivePlaneIsometry]

/-- The projective plane isometry sends `𝒪(m)` to the integer coordinate `m`. -/
theorem picardLatticeProjectivePlaneIsometry_apply_twistingSheaf
    (hV : Module.finrank k V = 3) (m : ℤ) :
    (picardLatticeProjectivePlaneIsometry hV).carrierEquiv
      (picardLatticeProjectivePlaneCarrierEquiv hV
        (Additive.ofMul (LineBundleClass.mk
          ⟨Proj.twistingSheaf (homogeneousSubmodule k V) m, inferInstance⟩))) =
      IntegralLattice.rankOneCarrierEquiv 1 m := by
  rw [picardLatticeProjectivePlaneIsometry_apply, picardTwistEquiv_mk_twistingSheaf]

/-- The Picard lattice of `ℙ²` is unimodular. -/
theorem isUnimodular_picardLattice_projectivePlane (hV : Module.finrank k V = 3) :
    (picardLatticeProjectivePlane hV).IsUnimodular :=
  (picardLatticeProjectivePlaneIsometry hV).isUnimodular_iff.mpr
    ((IntegralLattice.isUnimodular_rankOne_iff 1).mpr isUnit_one)

/-- The Picard lattice of `ℙ²` has signature `(1, 0, 0)`. -/
theorem signature_picardLattice_projectivePlane (hV : Module.finrank k V = 3) :
    (picardLatticeProjectivePlane hV).signature =
      (1, 0, 0) :=
  ((picardLatticeProjectivePlaneIsometry hV).signature_eq).trans
    (IntegralLattice.rankOne_signature_of_pos zero_lt_one)

end ProjectivePlane

section BlowupTower

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X] [IsRegular X]
  {T : BlowupTower X n Y} (hT : BlowupTower.IsRegularPointTower X T)
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]

variable [Module.Free ℤ (Additive (LineBundleClass X))]
  [Module.Finite ℤ (Additive (LineBundleClass X))]

-- As for the plane, And-eta lets both constructions unpack this opaque conjunction.
-- Projectivity, integrality, regularity, freeness and finiteness are all propositions.
-- By proof irrelevance the same carrier and pairing formulas therefore apply with
-- any proofs of these properties, as in picardLatticeTower_eq.
private theorem towerInstances (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hT : BlowupTower.IsRegularPointTower X T) :
    Y.IsProjectiveOver k ∧ IsIntegral Y ∧ IsRegular Y ∧
    Module.Free ℤ (Additive (LineBundleClass Y)) ∧ Module.Finite ℤ (Additive (LineBundleClass Y)) :=
  haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  ⟨T.isProjectiveOver k, hT.isIntegral, hT.isRegular, hT.moduleFree_picard, hT.moduleFinite_picard⟩

/-- Picard lattice on the top surface of a regular point tower. -/
noncomputable def picardLatticeTower (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hT : BlowupTower.IsRegularPointTower X T) (hdimY : topologicalKrullDim Y ≤ 2) :
    IntegralLattice (ℚ ⊗[ℤ] Additive (LineBundleClass Y)) :=
  let ⟨_, _, _, _, _⟩ := towerInstances k hT
  picardLattice k hdimY

/-- Rewrite the tower lattice using any available instances on the top surface. -/
theorem picardLatticeTower_eq (hdimY : topologicalKrullDim Y ≤ 2)
    [Y.IsProjectiveOver k] [IsIntegral Y] [IsRegular Y]
    [Module.Free ℤ (Additive (LineBundleClass Y))]
    [Module.Finite ℤ (Additive (LineBundleClass Y))] :
    picardLatticeTower k hT hdimY = picardLattice k hdimY := by rfl

/-- Identify line-bundle classes on the top surface with its Picard lattice. -/
noncomputable def picardLatticeTowerCarrierEquiv (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hT : BlowupTower.IsRegularPointTower X T) (hdimY : topologicalKrullDim Y ≤ 2) :
    Additive (LineBundleClass Y) ≃ₗ[ℤ] picardLatticeTower k hT hdimY :=
  let ⟨_, _, _, _, _⟩ := towerInstances k hT
  picardLatticeCarrierEquiv k hdimY

@[simp]
theorem coe_picardLatticeTowerCarrierEquiv_apply (hdimY : topologicalKrullDim Y ≤ 2)
    (a : Additive (LineBundleClass Y)) :
    (picardLatticeTowerCarrierEquiv k hT hdimY a :
      ℚ ⊗[ℤ] Additive (LineBundleClass Y)) = 1 ⊗ₜ[ℤ] a :=
  let ⟨_, _, _, _, _⟩ := towerInstances k hT
  coe_picardLatticeCarrierEquiv_apply k hdimY a

@[simp]
theorem integralForm_picardLatticeTowerCarrierEquiv (hdimY : topologicalKrullDim Y ≤ 2)
    (a b : Additive (LineBundleClass Y)) :
    (picardLatticeTower k hT hdimY).integralForm
        (picardLatticeTowerCarrierEquiv k hT hdimY a)
        (picardLatticeTowerCarrierEquiv k hT hdimY b) =
      classIntersectionNumber k Y a.toMul b.toMul :=
  let ⟨_, _, _, _, _⟩ := towerInstances k hT
  integralForm_picardLatticeCarrierEquiv k hdimY a b

/-- **Picard lattice of a rational-centre point blow-up tower.** When every blown-up point has
residue degree one over `k`, the Picard lattice is isometric to `Pic(X) ⊕ -I_n`. -/
noncomputable def picardLatticeTowerIsometry
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    (picardLatticeTower k hT hdimY).Isometry
      ((picardLattice k hdimX).orthogonalSum (-IntegralLattice.unitLattice (Fin n))) :=
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let eL : picardLatticeTower k hT hdimY ≃ₗ[ℤ]
      ((picardLattice k hdimX).orthogonalSum (-IntegralLattice.unitLattice (Fin n))) :=
    (picardLatticeTowerCarrierEquiv k hT hdimY).symm.trans
      (hT.picardEquiv.symm.toIntLinearEquiv.trans
        (((picardLatticeCarrierEquiv k hdimX).prodCongr
          (IntegralLattice.unitLatticeCarrierEquiv _)).trans
          (IntegralLattice.orthogonalSumCarrierEquiv (picardLattice k hdimX)
            (-IntegralLattice.unitLattice (Fin n))).symm))
  IntegralLattice.Isometry.ofCarrierEquiv (L := picardLatticeTower k hT hdimY) eL fun x y ↦ by
    obtain ⟨u, rfl⟩ := (picardLatticeTowerCarrierEquiv k hT hdimY).surjective x
    obtain ⟨v, rfl⟩ := (picardLatticeTowerCarrierEquiv k hT hdimY).surjective y
    obtain ⟨a, rfl⟩ := hT.picardEquiv.surjective u; obtain ⟨b, rfl⟩ := hT.picardEquiv.surjective v
    simp only [eL, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      AddEquiv.coe_toIntLinearEquiv, AddEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
      IntegralLattice.integralForm_orthogonalSumCarrierEquiv_symm,
      integralForm_picardLatticeCarrierEquiv, integralForm_picardLatticeTowerCarrierEquiv,
      IntegralLattice.integralForm_neg_apply, IntegralLattice.integralForm_unitLatticeCarrierEquiv]
    simp only [BlowupTower.IsRegularPointTower.coe_picardEquiv,
      hT.classIntersectionNumber_picardHom k, hdeg, Nat.cast_one, mul_one, sub_eq_add_neg]

/-- The tower isometry separates the pullback class from the exceptional coefficients. -/
@[simp]
theorem picardLatticeTowerIsometry_apply
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1)
    (a : Additive (LineBundleClass X)) (c : Fin n → ℤ) :
    (picardLatticeTowerIsometry hT hdimX hdimY hdeg).carrierEquiv
      (picardLatticeTowerCarrierEquiv k hT hdimY (T.picardHom (a, c))) =
      (IntegralLattice.orthogonalSumCarrierEquiv (picardLattice k hdimX)
        (-IntegralLattice.unitLattice (Fin n))).symm
        (picardLatticeCarrierEquiv k hdimX a, IntegralLattice.unitLatticeCarrierEquiv _ c) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rw [← hT.coe_picardEquiv]
  simp only [picardLatticeTowerIsometry,
    IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, AddEquiv.coe_toIntLinearEquiv, AddEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply]

/-- A rational-centre regular point blow-up tower preserves unimodularity of `picardLattice`. -/
theorem isUnimodular_picardLatticeTower_iff
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    (picardLatticeTower k hT hdimY).IsUnimodular ↔
      (picardLattice k hdimX).IsUnimodular := by
  rw [(picardLatticeTowerIsometry hT hdimX hdimY hdeg).isUnimodular_iff,
    IntegralLattice.isUnimodular_orthogonalSum_iff, IntegralLattice.isUnimodular_neg_iff]
  exact and_iff_left (IntegralLattice.isUnimodular_unitLattice (Fin n))

/-- A rational-centre regular point tower of length `n` adds `(0, 0, n)` to the signature. -/
theorem signature_picardLatticeTower
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    (picardLatticeTower k hT hdimY).signature = ((picardLattice k hdimX).sigPos,
      (picardLattice k hdimX).sigNull, (picardLattice k hdimX).sigNeg + n) := by
  rw [(picardLatticeTowerIsometry hT hdimX hdimY hdeg).signature_eq,
    IntegralLattice.signature_orthogonalSum, IntegralLattice.sigPos_neg,
    IntegralLattice.sigNull_neg, IntegralLattice.sigNeg_neg]
  simp

end BlowupTower

end TauCeti.AlgebraicGeometry.Chow
