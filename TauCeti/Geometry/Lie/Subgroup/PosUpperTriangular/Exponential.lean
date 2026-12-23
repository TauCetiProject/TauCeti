/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.PosUpperTriangular.Basic
public import TauCeti.Geometry.Lie.Subgroup.Units.Inclusion
public import TauCeti.Analysis.Matrix.Exponential.Triangular.Log
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Analysis.RCLike.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Global exponential coordinates for the positive triangular group

The native Lie exponential of the positive upper-triangular group is a global smooth
diffeomorphism. Its inverse is the recursive matrix logarithm, transported through the
differential of the existing subgroup inclusion. The subgroup retains its original subspace
topology and closed-subgroup smooth structure. The construction works over real and complex
scalars, includes empty matrices, and permits repeated diagonal entries.

The Lie algebra is read in matrices through the differential of the inclusion
(`Subgroup.lieInclusion`), whose range is the set of upper-triangular matrices with real diagonal.

The inclusion formulas allow arbitrary finite linearly ordered indices; the recursive global
coordinates use `Fin n`.

## Main results

* `unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_posUpperTriangular_iff` and
  `mem_linearLieSubalgebra_posUpperTriangularGroup_iff`: the Lie algebra of the group consists of
  the upper-triangular matrices with real diagonal.
* `coe_lieExp_posUpperTriangular`: comparison of native and matrix exponentials.
* `posUpperTriangularLog` and `lieInclusion_posUpperTriangularLog`:
  the native logarithm and its matrix coordinates.
* `lieExp_posUpperTriangularLog`, `posUpperTriangularLog_lieExp` and
  `posUpperTriangularLog_one`: the global inverse and identity laws.
* `contMDiff_posUpperTriangularLog` and `posUpperTriangularExpDiffeomorph`: smooth global
  exponential coordinates, with characteristic forward and inverse application lemmas, and
  `coe_posUpperTriangularExpDiffeomorph`, its coercion to the native exponential.
* `lieExp_posUpperTriangular_injective` and `lieExp_posUpperTriangular_bijective`:
  global injectivity and bijectivity.
* `posUpperTriangularContractibleSpace`: contractibility in the existing subgroup topology.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, first edition (1996), Chapter VI,
  Section 4, Example, pp.311–312, for the positive triangular factor.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups* (2012),
  Section 14.4, Theorem 14.4.8, for the general exponential-diffeomorphism context.
-/

public noncomputable section

open Matrix Manifold NormedSpace
open scoped ContDiff Manifold Matrix.Norms.Operator ComplexOrder

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti.Lie

section Inclusion

variable (ι : Type*) [Fintype ι] [LinearOrder ι] {𝕜 : Type*} [RCLike 𝕜]

local notation "Mat" => Matrix ι ι 𝕜
local notation "AN" => posUpperTriangularGroup ι 𝕜
local notation "Model" => LieSubalgebra.toSubmodule
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Mat)) AN)
local notation "Alg" => LeftInvariantDerivation 𝓘(ℝ, Model) AN
local notation "matrixEquiv" => unitsLieAlgebraLieEquiv (R := Mat)

/-- In unit matrix coordinates, the Lie algebra of the positive triangular subgroup consists
exactly of upper-triangular matrices with real diagonal. -/
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_posUpperTriangular_iff (A : Mat) :
    (matrixEquiv).symm A ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Mat)) AN ↔
      A.IsUpperTriangular ∧ ∀ i, RCLike.im (A i i) = 0 := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff]
  constructor
  · intro h
    have hc (t : ℝ) := PosUpperTriangularGroup.mem_iff.mp (h t)
    simp only [expUnit_coe] at hc
    have htri : A ∈ (Matrix.blockTriangularSubalgebra ℝ 𝕜 id).toSubmodule :=
      TauCeti.mem_of_forall_exp_smul_mem (x := A)
        isClosed_setOfPred_blockTriangular (fun t ↦ (hc t).1)
    refine ⟨htri, fun i ↦ ?_⟩
    let f : Mat →L[ℝ] ℝ :=
      (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).comp
        (entryLinearMap ℝ 𝕜 i i).toContinuousLinearMap
    have hf (B : Mat) : f B = RCLike.im (B i i) := by simp [f]
    have hmem := TauCeti.mem_of_forall_exp_smul_mem
      (S := LinearMap.ker f.toLinearMap) (x := A) f.isClosed_ker (fun t ↦ by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hf]
        exact (RCLike.pos_iff.mp ((hc t).2 i)).2)
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hf] using hmem
  · rintro ⟨hA, hreal⟩ t
    apply PosUpperTriangularGroup.mem_iff.mpr
    simp only [expUnit_coe]
    have ht : (t • A).IsUpperTriangular :=
      (blockTriangularSubalgebra ℝ 𝕜 id).smul_mem hA t
    refine ⟨ht.exp, fun i ↦ ht.exp_apply_diag_pos i ?_⟩
    simp only [Matrix.smul_apply, RCLike.smul_im, hreal, mul_zero]

/-- The Lie algebra of the positive triangular group in matrices consists exactly of the
upper-triangular matrices with real diagonal. -/
@[simp]
theorem mem_linearLieSubalgebra_posUpperTriangularGroup_iff (A : Mat) :
    A ∈ Subgroup.linearLieSubalgebra AN ↔ A.IsUpperTriangular ∧ ∀ i, RCLike.im (A i i) = 0 :=
  Subgroup.mem_linearLieSubalgebra.trans
    (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_posUpperTriangular_iff ι A)

/-- The native Lie exponential becomes the ordinary matrix exponential under inclusion. -/
@[simp]
theorem coe_lieExp_posUpperTriangular (X : Alg) :
    (((lieExp X : AN) : GL ι 𝕜) : Mat) = exp (Subgroup.lieInclusion 𝓘(ℝ, Model) AN X) :=
  (Subgroup.exp_lieInclusion X).symm

end Inclusion

section Logarithm

variable (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]

local notation "Mat" => Matrix (Fin n) (Fin n) 𝕜
local notation "AN" => posUpperTriangularGroup (Fin n) 𝕜
local notation "Model" => LieSubalgebra.toSubmodule
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Mat)) AN)
local notation "Alg" => LeftInvariantDerivation 𝓘(ℝ, Model) AN
local notation "dataAN" => posUpperTriangularEmbeddedLieSubgroupData (ι := Fin n) (𝕜 := 𝕜)
local notation "inclusionMap" => Subgroup.lieInclusion 𝓘(ℝ, Model) AN

private local instance finiteDimNativeLie : FiniteDimensional ℝ Alg :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- The global logarithm of the positive triangular group, valued in its native Lie algebra. -/
def posUpperTriangularLog (g : AN) : Alg :=
  (Subgroup.linearLieEquiv 𝓘(ℝ, Model) AN).symm
    ⟨Matrix.triangularLog n ((g : GL (Fin n) 𝕜) : Mat),
      (mem_linearLieSubalgebra_posUpperTriangularGroup_iff (Fin n) _).mpr
        ⟨Matrix.isUpperTriangular_triangularLog n _, Matrix.im_triangularLog_apply_diag n _⟩⟩

/-- The native logarithm has the recursive triangular matrix logarithm as its coordinates. -/
@[simp]
theorem lieInclusion_posUpperTriangularLog (g : AN) :
    inclusionMap (posUpperTriangularLog n g) =
      Matrix.triangularLog n ((g : GL (Fin n) 𝕜) : Mat) :=
  Subgroup.lieInclusion_linearLieEquiv_symm _

/-- The native exponential of the positive triangular group is injective globally. -/
theorem lieExp_posUpperTriangular_injective : Function.Injective (lieExp : Alg → AN) := by
  intro X Y h
  apply Subgroup.lieInclusion_injective
  have he : exp (inclusionMap X) = exp (inclusionMap Y) := by
    rw [← coe_lieExp_posUpperTriangular, ← coe_lieExp_posUpperTriangular, h]
  exact (Matrix.bijOn_exp_upperTriangular_realDiagonal n).injOn
    ((mem_linearLieSubalgebra_posUpperTriangularGroup_iff (Fin n) _).mp
      (Subgroup.lieInclusion_mem_linearLieSubalgebra X))
    ((mem_linearLieSubalgebra_posUpperTriangularGroup_iff (Fin n) _).mp
      (Subgroup.lieInclusion_mem_linearLieSubalgebra Y)) he

/-- Exponentiating the native logarithm recovers every positive triangular matrix. -/
@[simp]
theorem lieExp_posUpperTriangularLog (g : AN) : lieExp (posUpperTriangularLog n g) = g := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_lieExp_posUpperTriangular, lieInclusion_posUpperTriangularLog]
  have hg := PosUpperTriangularGroup.mem_iff.mp g.property
  exact Matrix.exp_triangularLog hg.1 (fun i ↦ (RCLike.pos_iff.mp (hg.2 i)).2)
    (fun i ↦ (RCLike.pos_iff.mp (hg.2 i)).1)

/-- The native logarithm recovers every native Lie-algebra element from its exponential. -/
@[simp]
theorem posUpperTriangularLog_lieExp (X : Alg) :
    posUpperTriangularLog n (lieExp X) = X :=
  lieExp_posUpperTriangular_injective n (lieExp_posUpperTriangularLog n (lieExp X))

/-- The native logarithm of the identity is zero. -/
@[simp]
theorem posUpperTriangularLog_one : posUpperTriangularLog (𝕜 := 𝕜) n 1 = 0 := by
  simpa only [lieExp_zero] using posUpperTriangularLog_lieExp n (0 : Alg)

/-- The global native logarithm of the positive triangular group is smooth. -/
theorem contMDiff_posUpperTriangularLog :
    ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, Alg) ∞ (posUpperTriangularLog (𝕜 := 𝕜) n) := by
  -- A linear left inverse `r` of the inclusion of the Lie algebra in the matrices carries the
  -- matrix logarithm, which is smooth near the group, to the native one.
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (inclusionMap : Alg →ₗ[ℝ] Mat)
    (LinearMap.ker_eq_bot.2 Subgroup.lieInclusion_injective)
  have heq : posUpperTriangularLog (𝕜 := 𝕜) n =
      (r.toContinuousLinearMap ∘ Matrix.triangularLog n) ∘
        fun g : AN ↦ ((g : GL (Fin n) 𝕜) : Mat) := funext fun g ↦ by
    have h := LinearMap.congr_fun hr (posUpperTriangularLog n g)
    rw [LinearMap.comp_apply, LieHom.coe_toLinearMap, lieInclusion_posUpperTriangularLog] at h
    exact h.symm
  rw [heq]
  intro g
  have hg := PosUpperTriangularGroup.mem_iff.mp g.property
  have hlog : ContDiffAt ℝ ∞ (Matrix.triangularLog (𝕜 := 𝕜) n) ((g : GL (Fin n) 𝕜) : Mat) :=
    Matrix.contDiffAt_triangularLog ∞ fun i ↦ ne_of_gt (RCLike.pos_iff.mp (hg.2 i)).1
  exact (r.toContinuousLinearMap.contDiff.contDiffAt.comp _ hlog).contMDiffAt.comp g
    ((Units.contMDiff_val.comp (dataAN).contMDiff_subtypeVal) g)

/-- The native exponential is a global diffeomorphism onto the positive triangular group. -/
def posUpperTriangularExpDiffeomorph : Diffeomorph 𝓘(ℝ, Alg) 𝓘(ℝ, Model) Alg AN ∞ where
  toEquiv :=
    { toFun := lieExp
      invFun := posUpperTriangularLog n
      left_inv := posUpperTriangularLog_lieExp n
      right_inv := lieExp_posUpperTriangularLog n }
  contMDiff_toFun := contMDiff_lieExp
  contMDiff_invFun := contMDiff_posUpperTriangularLog n

/-- The exponential diffeomorphism is the native Lie exponential. -/
@[simp]
theorem posUpperTriangularExpDiffeomorph_apply (X : Alg) :
    posUpperTriangularExpDiffeomorph (𝕜 := 𝕜) n X = lieExp X := by rfl

/-- As a function, the exponential diffeomorphism is the native Lie exponential. -/
theorem coe_posUpperTriangularExpDiffeomorph :
    ⇑(posUpperTriangularExpDiffeomorph (𝕜 := 𝕜) n) = lieExp :=
  funext (posUpperTriangularExpDiffeomorph_apply n)

/-- The inverse exponential diffeomorphism is the native triangular logarithm. -/
@[simp]
theorem posUpperTriangularExpDiffeomorph_symm_apply (g : AN) :
    (posUpperTriangularExpDiffeomorph (𝕜 := 𝕜) n).symm g = posUpperTriangularLog n g := by rfl

/-- The native Lie exponential of the positive triangular group is globally bijective. -/
theorem lieExp_posUpperTriangular_bijective : Function.Bijective (lieExp : Alg → AN) :=
  (posUpperTriangularExpDiffeomorph (𝕜 := 𝕜) n).toEquiv.bijective

/-- The positive triangular group is contractible in its existing subgroup topology. -/
instance posUpperTriangularContractibleSpace : ContractibleSpace AN :=
  (posUpperTriangularExpDiffeomorph (𝕜 := 𝕜) n).toHomeomorph.symm.contractibleSpace

end Logarithm

end TauCeti.Lie
