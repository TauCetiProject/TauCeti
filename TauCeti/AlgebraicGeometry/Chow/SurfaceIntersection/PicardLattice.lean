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
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace

/-!
# The Picard lattice of a surface and rational surfaces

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
  `TauCeti.AlgebraicGeometry.Chow.finrank_picard_add_canonical_self_of_isRegularPointTower`:
  point blow-ups yield `Pic(Y) ≅ Pic(X) ⊕ -I_n` and preserve `rank Pic + K²`.
* `TauCeti.AlgebraicGeometry.Chow.isUnimodular_picardLattice_of_commonRegularPointTower`,
  `TauCeti.AlgebraicGeometry.Chow.signature_picardLattice_of_commonRegularPointTower`,
  `TauCeti.AlgebraicGeometry.Chow.finrank_picard_add_canonical_self_of_commonRegularPointTower`:
  rational surfaces have unimodular `Pic(Y)` of signature `(1, 0, rank - 1)` and
  `rank Pic(Y) + K_Y² = 10`.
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

section CarrierHelpers

private noncomputable def rankOneCarrierEquiv (a : ℤ) : ℤ ≃ₗ[ℤ] IntegralLattice.rankOne a where
  toFun z := ⟨(z : ℚ), (IntegralLattice.mem_rankOne_carrier_iff a _).mpr ⟨z, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by simp); map_smul' _ _ := Subtype.ext (by simp)
  invFun x := ((IntegralLattice.mem_rankOne_carrier_iff a x.val).mp x.property).choose
  left_inv z := Int.cast_injective (((IntegralLattice.mem_rankOne_carrier_iff a (z : ℚ)).mp
    ((IntegralLattice.mem_rankOne_carrier_iff a _).mpr ⟨z, rfl⟩)).choose_spec)
  right_inv x := Subtype.ext
    (((IntegralLattice.mem_rankOne_carrier_iff a x.val).mp x.property).choose_spec)

private theorem integralForm_rankOneCarrierEquiv (a x y : ℤ) :
    (IntegralLattice.rankOne a).integralForm
      (rankOneCarrierEquiv a x) (rankOneCarrierEquiv a y) = a * x * y :=
  IntegralLattice.integralForm_rankOne_eq _ _ rfl rfl

private noncomputable def negUnitLatticeCarrierEquiv (n : ℕ) :
    (Fin n → ℤ) ≃ₗ[ℤ] ↥(-IntegralLattice.unitLattice (Fin n)) :=
  (IntegralLattice.unitLatticeBasis (Fin n)).equivFun.symm

private theorem integralForm_neg_unitLatticeBasis {n : ℕ} (f g : Fin n → ℤ) :
    (-IntegralLattice.unitLattice (Fin n)).integralForm
        (negUnitLatticeCarrierEquiv n f) (negUnitLatticeCarrierEquiv n g) = -∑ i, f i * g i := by
  have hcoe (c : Fin n → ℤ) : (negUnitLatticeCarrierEquiv n c : Fin n → ℚ) =
      fun i ↦ (c i : ℚ) := funext fun i ↦ by
    simp [negUnitLatticeCarrierEquiv, Module.Basis.equivFun_symm_apply,
      IntegralLattice.coe_unitLatticeBasis_apply, Pi.basisFun_apply, Pi.single_apply]
  rw [IntegralLattice.integralForm_neg_apply]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, IntegralLattice.integralForm_cast, IntegralLattice.unitLattice_form_apply,
    hcoe, hcoe]
  push_cast; rfl

end CarrierHelpers

section ProjectivePlane

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- `Proj (Sym V)` with `dim V = d + 1` is smooth of relative dimension `d` over `Spec k`. -/
theorem smoothOfRelativeDimension_proj_of_finrank_eq_succ {d : ℕ}
    (hV : Module.finrank k V = d + 1) :
    haveI : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
    SmoothOfRelativeDimension d (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)) := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  let b : Module.Basis (Fin (d + 1)) k V := (Module.finBasis k V).reindex (finCongr hV)
  rw [over_eq_projToSpec]; simpa using smoothOfRelativeDimension_projToSpec k b

/-- **Self-intersection of the canonical class on `ℙ²`.** `K_{ℙ²}² = 9`. -/
theorem classIntersectionNumber_canonicalBundle_projectivePlane (hV : Module.finrank k V = 3) :
    haveI : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
    haveI := smoothOfRelativeDimension_proj_of_finrank_eq_succ (k := k) (d := 2) hV
    classIntersectionNumber k (Proj (homogeneousSubmodule k V))
      (LineBundleClass.mk ((Proj (homogeneousSubmodule k V)).canonicalBundle k 2))
      (LineBundleClass.mk ((Proj (homogeneousSubmodule k V)).canonicalBundle k 2)) = 9 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  let b : Module.Basis (Fin 3) k V := (Module.finBasis k V).reindex (finCongr hV)
  have := smoothOfRelativeDimension_proj_of_finrank_eq_succ (k := k) (d := 2) hV
  have hinv := ((Proj (homogeneousSubmodule k V)).canonicalBundle k 2).property
  rw [Scheme.canonicalBundle_obj] at hinv
  have hobj : LineBundleClass.mk ((Proj (homogeneousSubmodule k V)).canonicalBundle k 2) =
      LineBundleClass.mk ⟨_, hinv⟩ :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso ((Proj _).canonicalBundle_obj k 2)⟩
  rw [hobj, b.lineBundleClassMk_differentialForms (n := 2) hinv, classIntersectionNumber_mk_mk]
  have hdeg : -((2 : ℕ) + 1 : ℤ) = -3 := by norm_num
  simp only [hdeg, intersectionNumber_twistingSheaf hV (-3) (-3)]; norm_num

/-- The Picard group of `Proj (Sym V)` is free over `ℤ` when `dim V ≥ 2`. -/
theorem moduleFree_picard_proj (hV : 2 ≤ Module.finrank k V) :
    Module.Free ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) :=
  Module.Free.of_equiv (picardTwistEquiv hV).toIntLinearEquiv.symm

/-- The Picard group of `Proj (Sym V)` is finitely generated over `ℤ` when `dim V ≥ 2`. -/
theorem moduleFinite_picard_proj (hV : 2 ≤ Module.finrank k V) :
    Module.Finite ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) :=
  Module.Finite.equiv (picardTwistEquiv hV).toIntLinearEquiv.symm

/-- The Picard rank of `Proj (Sym V)` is one when `dim V ≥ 2`. -/
@[simp]
theorem finrank_picard_proj (hV : 2 ≤ Module.finrank k V) :
    Module.finrank ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) = 1 := by
  rw [(picardTwistEquiv hV).toIntLinearEquiv.finrank_eq, Module.finrank_self]

private lemma projFacts (hV : Module.finrank k V = 3) :
    Module.Finite k V ∧ Nontrivial V ∧ IsRegular (Proj (homogeneousSubmodule k V)) ∧
      SmoothOfRelativeDimension 2 (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)) ∧
      Module.Free ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) ∧
      Module.Finite ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) := by
  have := Module.finite_of_finrank_eq_succ hV
  exact ⟨this, Module.nontrivial_of_finrank_eq_succ hV,
    IsRegular.of_smooth (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)),
    smoothOfRelativeDimension_proj_of_finrank_eq_succ (d := 2) hV,
    moduleFree_picard_proj (by omega), moduleFinite_picard_proj (by omega)⟩

/-- **The Picard lattice of `ℙ²` is `⟨1⟩`.** -/
noncomputable def picardLatticeProjectivePlaneIsometry (hV : Module.finrank k V = 3) :
    haveI := Module.finite_of_finrank_eq_succ hV; haveI := Module.nontrivial_of_finrank_eq_succ hV
    haveI := IsRegular.of_smooth (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
    haveI := moduleFree_picard_proj (k := k) (V := V) (by omega)
    haveI := moduleFinite_picard_proj (k := k) (V := V) (by omega)
    (picardLattice k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV)).Isometry
      (IntegralLattice.rankOne 1) := by
  obtain ⟨_, _, _, _, _, _⟩ := projFacts (k := k) hV
  let hdim := topologicalKrullDim_proj_le_of_finrank_eq_succ hV
  let e : picardLattice k hdim ≃ₗ[ℤ] IntegralLattice.rankOne 1 :=
    (picardLatticeCarrierEquiv k hdim).symm.trans
      ((picardTwistEquiv (by omega)).toIntLinearEquiv.trans (rankOneCarrierEquiv 1))
  refine IntegralLattice.Isometry.ofCarrierEquiv e fun x y ↦ ?_
  obtain ⟨a, rfl⟩ := (picardLatticeCarrierEquiv k hdim).surjective x
  obtain ⟨b, rfl⟩ := (picardLatticeCarrierEquiv k hdim).surjective y
  simp [e, integralForm_rankOneCarrierEquiv, classIntersectionNumber_projectivePlane hV]

/-- The Picard lattice of `ℙ²` is unimodular. -/
theorem isUnimodular_picardLattice_projectivePlane (hV : Module.finrank k V = 3) :
    haveI := Module.finite_of_finrank_eq_succ hV; haveI := Module.nontrivial_of_finrank_eq_succ hV
    haveI := IsRegular.of_smooth (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
    haveI := moduleFree_picard_proj (k := k) (V := V) (by omega)
    haveI := moduleFinite_picard_proj (k := k) (V := V) (by omega)
    (picardLattice k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV)).IsUnimodular :=
  (picardLatticeProjectivePlaneIsometry hV).isUnimodular_iff.mpr
    ((IntegralLattice.isUnimodular_rankOne_iff 1).mpr isUnit_one)

/-- The Picard lattice of `ℙ²` has signature `(1, 0, 0)`. -/
theorem signature_picardLattice_projectivePlane (hV : Module.finrank k V = 3) :
    haveI := Module.finite_of_finrank_eq_succ hV; haveI := Module.nontrivial_of_finrank_eq_succ hV
    haveI := IsRegular.of_smooth (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
    haveI := moduleFree_picard_proj (k := k) (V := V) (by omega)
    haveI := moduleFinite_picard_proj (k := k) (V := V) (by omega)
    (picardLattice k (topologicalKrullDim_proj_le_of_finrank_eq_succ hV)).signature = (1, 0, 0) :=
  ((picardLatticeProjectivePlaneIsometry hV).signature_eq).trans
    (IntegralLattice.rankOne_signature_of_pos zero_lt_one)

/-- Noether's relation on `ℙ²`: `rank Pic(ℙ²) + K_{ℙ²}² = 10`. -/
theorem finrank_picard_add_canonical_self_projectivePlane (hV : Module.finrank k V = 3) :
    haveI := Module.finite_of_finrank_eq_succ hV
    haveI := smoothOfRelativeDimension_proj_of_finrank_eq_succ (k := k) (d := 2) hV
    (Module.finrank ℤ (Additive (LineBundleClass (Proj (homogeneousSubmodule k V)))) : ℤ) +
      classIntersectionNumber k (Proj (homogeneousSubmodule k V))
        (LineBundleClass.mk ((Proj (homogeneousSubmodule k V)).canonicalBundle k 2))
        (LineBundleClass.mk ((Proj (homogeneousSubmodule k V)).canonicalBundle k 2)) = 10 := by
  obtain ⟨_, _, _, _, _, _⟩ := projFacts (k := k) hV
  rw [finrank_picard_proj (by omega),
    classIntersectionNumber_canonicalBundle_projectivePlane hV]; norm_num

end ProjectivePlane

section BlowupTower

/-- A regular point tower preserves freeness of the Picard group. -/
theorem moduleFree_picard_of_isRegularPointTower {X Y : Scheme.{u}} {n : ℕ} [IsIntegral X]
    [IsNoetherian X] [IsRegular X] {T : BlowupTower X n Y}
    (hT : BlowupTower.IsRegularPointTower X T) [Module.Free ℤ (Additive (LineBundleClass X))] :
    Module.Free ℤ (Additive (LineBundleClass Y)) :=
  Module.Free.of_equiv hT.picardEquiv.toIntLinearEquiv

/-- A regular point tower preserves finite generation of the Picard group. -/
theorem moduleFinite_picard_of_isRegularPointTower {X Y : Scheme.{u}} {n : ℕ} [IsIntegral X]
    [IsNoetherian X] [IsRegular X] {T : BlowupTower X n Y}
    (hT : BlowupTower.IsRegularPointTower X T) [Module.Finite ℤ (Additive (LineBundleClass X))] :
    Module.Finite ℤ (Additive (LineBundleClass Y)) :=
  Module.Finite.equiv hT.picardEquiv.toIntLinearEquiv

/-- A regular point tower of length `n` increases the Picard rank by `n`. -/
theorem finrank_picard_of_isRegularPointTower {X Y : Scheme.{u}} {n : ℕ} [IsIntegral X]
    [IsNoetherian X] [IsRegular X] {T : BlowupTower X n Y}
    (hT : BlowupTower.IsRegularPointTower X T) [Module.Free ℤ (Additive (LineBundleClass X))]
    [Module.Finite ℤ (Additive (LineBundleClass X))] :
    Module.finrank ℤ (Additive (LineBundleClass Y)) =
      Module.finrank ℤ (Additive (LineBundleClass X)) + n := by
  have := moduleFree_picard_of_isRegularPointTower hT
  have := moduleFinite_picard_of_isRegularPointTower hT
  rw [← hT.picardEquiv.toIntLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

private lemma towerFacts {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X] [IsRegular X]
    {T : BlowupTower X n Y} (hT : BlowupTower.IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))] :
    IsLocallyNoetherian X ∧ IsNoetherian X ∧
      Y.IsProjectiveOver k ∧ IsIntegral Y ∧ IsRegular Y := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  exact ⟨this, isNoetherian_of_finiteType (X ↘ Spec (.of k)),
    T.isProjectiveOver k, hT.isIntegral, hT.isRegular⟩

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X] [IsRegular X]
  {T : BlowupTower X n Y} (hT : BlowupTower.IsRegularPointTower X T)
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]

/-- **Picard lattice of a rational-centre point blow-up tower.** When every blown-up point has
residue degree one over `k`, the Picard lattice is isometric to `Pic(X) ⊕ -I_n`. -/
noncomputable def picardLatticeBlowupTowerRationalIsometry
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    haveI := T.isProjectiveOver k; haveI := hT.isIntegral; haveI := hT.isRegular
    haveI := moduleFree_picard_of_isRegularPointTower hT
    haveI := moduleFinite_picard_of_isRegularPointTower hT
    (picardLattice k hdimY).Isometry
      ((picardLattice k hdimX).orthogonalSum (-IntegralLattice.unitLattice (Fin n))) := by
  obtain ⟨_, _, _, _, _⟩ := towerFacts (k := k) hT
  haveI := moduleFree_picard_of_isRegularPointTower hT
  haveI := moduleFinite_picard_of_isRegularPointTower hT
  let eL : picardLattice k hdimY ≃ₗ[ℤ]
      ((picardLattice k hdimX).orthogonalSum (-IntegralLattice.unitLattice (Fin n))) :=
    (picardLatticeCarrierEquiv k hdimY).symm.trans (hT.picardEquiv.symm.toIntLinearEquiv.trans
      (((picardLatticeCarrierEquiv k hdimX).prodCongr (negUnitLatticeCarrierEquiv n)).trans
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
    integralForm_neg_unitLatticeBasis, hT.classIntersectionNumber_picardEquiv k, hdeg, Nat.cast_one,
    mul_one, sub_eq_add_neg]

/-- A rational-centre regular point blow-up tower preserves unimodularity of `picardLattice`. -/
theorem isUnimodular_picardLattice_iff_of_isRegularPointTower
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    haveI := T.isProjectiveOver k; haveI := hT.isIntegral; haveI := hT.isRegular
    haveI := moduleFree_picard_of_isRegularPointTower hT
    haveI := moduleFinite_picard_of_isRegularPointTower hT
    (picardLattice k hdimY).IsUnimodular ↔ (picardLattice k hdimX).IsUnimodular := by
  obtain ⟨_, _, _, _, _⟩ := towerFacts (k := k) hT
  have := moduleFree_picard_of_isRegularPointTower hT
  have := moduleFinite_picard_of_isRegularPointTower hT
  rw [(picardLatticeBlowupTowerRationalIsometry hT hdimX hdimY hdeg).isUnimodular_iff,
    IntegralLattice.isUnimodular_orthogonalSum_iff, IntegralLattice.isUnimodular_neg_iff]
  exact and_iff_left (IntegralLattice.isUnimodular_unitLattice (Fin n))

/-- A rational-centre regular point tower of length `n` adds `(0, 0, n)` to the signature. -/
theorem signature_picardLattice_of_isRegularPointTower
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    haveI := T.isProjectiveOver k; haveI := hT.isIntegral; haveI := hT.isRegular
    haveI := moduleFree_picard_of_isRegularPointTower hT
    haveI := moduleFinite_picard_of_isRegularPointTower hT
    (picardLattice k hdimY).signature = ((picardLattice k hdimX).sigPos,
      (picardLattice k hdimX).sigNull, (picardLattice k hdimX).sigNeg + n) := by
  obtain ⟨_, _, _, _, _⟩ := towerFacts (k := k) hT
  have := moduleFree_picard_of_isRegularPointTower hT
  have := moduleFinite_picard_of_isRegularPointTower hT
  have hsig := IntegralLattice.unitLattice_signature (Fin n)
  simp only [IntegralLattice.signature, Fintype.card_fin, Prod.mk.injEq] at hsig
  rw [(picardLatticeBlowupTowerRationalIsometry hT hdimX hdimY hdeg).signature_eq,
    IntegralLattice.signature_orthogonalSum, IntegralLattice.sigPos_neg,
    IntegralLattice.sigNull_neg, IntegralLattice.sigNeg_neg, hsig.2.2, hsig.2.1, hsig.1,
    add_zero, add_zero]

/-- **Invariance of `rank Pic + K²` under rational-centre point blow-ups.** -/
theorem finrank_picard_add_canonical_self_of_isRegularPointTower
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [Module.Free ℤ (Additive (LineBundleClass X))] [Module.Finite ℤ (Additive (LineBundleClass X))]
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI := T.isProjectiveOver k; haveI := hT.isIntegral; haveI := hT.isRegular
    haveI := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg
    (Module.finrank ℤ (Additive (LineBundleClass Y)) : ℤ) +
        classIntersectionNumber k Y (LineBundleClass.mk (Y.canonicalBundle k 2))
          (LineBundleClass.mk (Y.canonicalBundle k 2)) =
      (Module.finrank ℤ (Additive (LineBundleClass X)) : ℤ) +
        classIntersectionNumber k X (LineBundleClass.mk (X.canonicalBundle k 2))
          (LineBundleClass.mk (X.canonicalBundle k 2)) := by
  obtain ⟨_, _, _, _, _⟩ := towerFacts (k := k) hT
  have := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg
  rw [finrank_picard_of_isRegularPointTower hT, Nat.cast_add,
    hT.classIntersectionNumber_canonicalBundle_self_of_centreResidueDegree_eq_one k hdeg]; ring

end BlowupTower

section CommonResolution

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] (hV : Module.finrank k V = 3)
  {Y Z : Scheme.{u}} {m n : ℕ}
  [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] [IsIntegral Y] [IsRegular Y]
  {TY : BlowupTower Y m Z} (hTY : BlowupTower.IsRegularPointTower Y TY)
  {TP : BlowupTower (Proj (homogeneousSubmodule k V)) n Z}
  (hTP : BlowupTower.IsRegularPointTower (Proj (homogeneousSubmodule k V)) TP)

include hV hTY hTP

/-- A surface with a common regular point-blowup resolution with `ℙ²` has finite `Pic(Y)`. -/
theorem moduleFinite_picard_of_commonRegularPointTower :
    Module.Finite ℤ (Additive (LineBundleClass Y)) := by
  obtain ⟨_, _, _, _, _, _⟩ := projFacts (k := k) hV
  have := isNoetherian_of_finiteType (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
  have := moduleFinite_picard_of_isRegularPointTower hTP
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  let f : Additive (LineBundleClass Z) →ₗ[ℤ] Additive (LineBundleClass Y) :=
    (LinearMap.fst ℤ (Additive (LineBundleClass Y)) (Fin m → ℤ)).comp
      hTY.picardEquiv.symm.toIntLinearEquiv.toLinearMap
  exact Module.Finite.of_surjective f fun y ↦ ⟨hTY.picardEquiv (y, 0), by
    simp only [f, LinearMap.coe_comp, LinearMap.fst_apply, LinearEquiv.coe_toLinearMap,
      AddEquiv.coe_toIntLinearEquiv, Function.comp_apply, AddEquiv.symm_apply_apply]⟩

/-- A surface with a common regular point-blowup resolution with `ℙ²` has free `Pic(Y)`. -/
theorem moduleFree_picard_of_commonRegularPointTower :
    Module.Free ℤ (Additive (LineBundleClass Y)) := by
  obtain ⟨_, _, _, _, _, _⟩ := projFacts (k := k) hV
  have := isNoetherian_of_finiteType (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
  have := moduleFree_picard_of_isRegularPointTower hTP
  have := moduleFinite_picard_of_commonRegularPointTower hV hTY hTP
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  let g : Additive (LineBundleClass Y) →ₗ[ℤ] Additive (LineBundleClass Z) :=
    hTY.picardEquiv.toIntLinearEquiv.toLinearMap.comp
      (LinearMap.inl ℤ (Additive (LineBundleClass Y)) (Fin m → ℤ))
  have hg : Function.Injective g := fun a b hab ↦
    (Prod.ext_iff.mp (hTY.picardEquiv.injective hab)).1
  have : Module.IsTorsionFree ℤ (Additive (LineBundleClass Y)) :=
    ⟨fun {c hc a b hab} ↦ hg (smul_right_injective (Additive (LineBundleClass Z)) hc.ne_zero
      (by simpa only [map_smul] using congrArg g hab))⟩
  exact Module.free_of_finite_type_torsion_free'

private lemma commonFacts : Module.Free ℤ (Additive (LineBundleClass Y)) ∧
    Module.Finite ℤ (Additive (LineBundleClass Y)) :=
  ⟨moduleFree_picard_of_commonRegularPointTower hV hTY hTP,
    moduleFinite_picard_of_commonRegularPointTower hV hTY hTP⟩

variable [Z.Over (Spec (.of k))] [TY.toBase.IsOver (Spec (.of k))] [TP.toBase.IsOver (Spec (.of k))]

/-- **Unimodularity of the Picard lattice of a rational surface.** -/
theorem isUnimodular_picardLattice_of_commonRegularPointTower (hdimY : topologicalKrullDim Y ≤ 2)
    (hdegY : ∀ i, hTY.centreResidueDegree k i = 1)
    (hdegP : ∀ i, hTP.centreResidueDegree k i = 1) :
    haveI := moduleFree_picard_of_commonRegularPointTower hV hTY hTP
    haveI := moduleFinite_picard_of_commonRegularPointTower hV hTY hTP
    (picardLattice k hdimY).IsUnimodular := by
  obtain ⟨_, _, _, _, _, _⟩ := projFacts (k := k) hV; obtain ⟨_, _⟩ := commonFacts hV hTY hTP
  have := hTP.isIntegral
  have := hTP.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdegP
  have hdimZ : topologicalKrullDim Z ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (Z ↘ Spec (.of k))).le
  rw [← isUnimodular_picardLattice_iff_of_isRegularPointTower hTY hdimY hdimZ hdegY,
    isUnimodular_picardLattice_iff_of_isRegularPointTower hTP
      (topologicalKrullDim_proj_le_of_finrank_eq_succ hV) hdimZ hdegP]
  exact isUnimodular_picardLattice_projectivePlane hV

/-- **Hodge-index signature of a rational surface.** Signature is `(1, 0, rank Pic(Y) - 1)`. -/
theorem signature_picardLattice_of_commonRegularPointTower (hdimY : topologicalKrullDim Y ≤ 2)
    (hdegY : ∀ i, hTY.centreResidueDegree k i = 1)
    (hdegP : ∀ i, hTP.centreResidueDegree k i = 1) :
    haveI := moduleFree_picard_of_commonRegularPointTower hV hTY hTP
    haveI := moduleFinite_picard_of_commonRegularPointTower hV hTY hTP
    (picardLattice k hdimY).signature =
      (1, 0, Module.finrank ℤ (Additive (LineBundleClass Y)) - 1) := by
  obtain ⟨_, _, _, _, _, _⟩ := projFacts (k := k) hV; obtain ⟨_, _⟩ := commonFacts hV hTY hTP
  have := hTP.isIntegral
  have := hTP.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdegP
  have hdimZ : topologicalKrullDim Z ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (Z ↘ Spec (.of k))).le
  have hZ1 := signature_picardLattice_of_isRegularPointTower hTY hdimY hdimZ hdegY
  have hZ2 := signature_picardLattice_of_isRegularPointTower hTP
    (topologicalKrullDim_proj_le_of_finrank_eq_succ hV) hdimZ hdegP
  have hP := signature_picardLattice_projectivePlane hV
  have hsum := (picardLattice k hdimY).signature_sum_eq_finrank
  rw [← (picardLattice k hdimY).finrank_carrier, finrank_picardLattice] at hsum
  simp only [IntegralLattice.signature, Prod.mk.injEq] at hZ1 hZ2 hP ⊢; omega

/-- Every surface admitting a common rational-centre regular point-blowup resolution with `ℙ²`
has positive Picard rank. -/
theorem one_le_finrank_picard_of_commonRegularPointTower (hdimY : topologicalKrullDim Y ≤ 2)
    (hdegY : ∀ i, hTY.centreResidueDegree k i = 1)
    (hdegP : ∀ i, hTP.centreResidueDegree k i = 1) :
    1 ≤ Module.finrank ℤ (Additive (LineBundleClass Y)) := by
  obtain ⟨_, _⟩ := commonFacts hV hTY hTP
  have hsig := signature_picardLattice_of_commonRegularPointTower hV hTY hTP hdimY hdegY hdegP
  have hpos : (picardLattice k hdimY).sigPos = 1 := by
    simpa [IntegralLattice.signature] using congrArg Prod.fst hsig
  have hsum := (picardLattice k hdimY).signature_sum_eq_finrank
  rw [← (picardLattice k hdimY).finrank_carrier, finrank_picardLattice, hpos] at hsum; omega

/-- **Noether's formula on a rational surface.** Every smooth surface admitting a common
rational-centre regular point-blowup resolution with `ℙ²` satisfies `rank Pic(Y) + K_Y² = 10`. -/
theorem finrank_picard_add_canonical_self_of_commonRegularPointTower
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
    (hdegY : ∀ i, hTY.centreResidueDegree k i = 1)
    (hdegP : ∀ i, hTP.centreResidueDegree k i = 1) :
    (Module.finrank ℤ (Additive (LineBundleClass Y)) : ℤ) +
      classIntersectionNumber k Y (LineBundleClass.mk (Y.canonicalBundle k 2))
        (LineBundleClass.mk (Y.canonicalBundle k 2)) = 10 := by
  obtain ⟨_, _, _, _, _, _⟩ := projFacts (k := k) hV; obtain ⟨_, _⟩ := commonFacts hV hTY hTP
  have h1 := finrank_picard_add_canonical_self_of_isRegularPointTower hTY hdegY
  have h2 := finrank_picard_add_canonical_self_of_isRegularPointTower hTP hdegP
  have h3 := finrank_picard_add_canonical_self_projectivePlane hV; omega

end CommonResolution

end TauCeti.AlgebraicGeometry.Chow
