/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.GL2.Topology
public import TauCeti.Geometry.Shimura.ShimuraData.Hilbert
public import TauCeti.NumberTheory.HilbertModular.Domain
public import Mathlib.Topology.Maps.Strict.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CommonDeterminant

/-!
# Hilbert domains as families of conjugates of the standard homomorphism

Given a real splitting of the coefficient algebra, conjugate the standard homomorphism
`a + bi ↦ !![a, b; -b, a]` in each real factor. The full Hilbert group realizes all tuples of
points of the `GL₂` datum. Restricting the conjugating matrix to the scalar-determinant fibre
product picks out the common-sign domain. Both identifications preserve the orbit
topology when the splitting is a continuous algebra equivalence.

The comparison uses the equivariant homeomorphism `TauCeti.Shimura.PureDatum.gl2.pointHomeomorph`
and the splitting `TauCeti.ShimuraData.hilbertRealPointsMulEquivCommonDeterminant`.
See Milne, *Introduction to Shimura varieties*, Examples 5.6 and 5.24, and Birkbeck, Heuer and
Williams, *Overconvergent Hilbert modular forms via perfectoid modular varieties*, Notation 5.1.
-/

public section

noncomputable section

open Matrix Topology Set
open Matrix.GeneralLinearGroup
open scoped TauCeti.PointTopology

namespace TauCeti.HilbertModular

open Shimura.PureDatum UpperLowerHalfPlane

variable {ι A : Type*} [CommRing A]

/-- Conjugate the standard homomorphism at each coordinate by the matrix obtained
from `g` via the ring homomorphism `e`. -/
def conjugatePoint (e : A →+* (ι → ℝ)) (g : GL (Fin 2) A) : ι → gl2.Point :=
  fun i ↦ gl2.realPointsMulEquiv.symm
    (GeneralLinearGroup.map ((Pi.evalRingHom (fun _ : ι ↦ ℝ) i).comp e) g) • gl2.point

/-- The conjugating matrix at `i` is obtained by applying the `i`-th coordinate of `e` entrywise. -/
theorem conjugatePoint_apply (e : A →+* (ι → ℝ)) (g : GL (Fin 2) A) (i : ι) :
    conjugatePoint e g i = gl2.realPointsMulEquiv.symm
      (GeneralLinearGroup.map ((Pi.evalRingHom (fun _ : ι ↦ ℝ) i).comp e) g) •
        gl2.point :=
  (rfl)

/-- The identity represents the tuple of standard homomorphisms. -/
@[simp]
theorem conjugatePoint_one (e : A →+* (ι → ℝ)) :
    conjugatePoint e 1 = fun _ ↦ gl2.point := by
  funext i
  simp [conjugatePoint_apply]

/-- Left translation acts by conjugation on each factor of the tuple. -/
theorem conjugatePoint_mul (e : A →+* (ι → ℝ)) (g h : GL (Fin 2) A) (i : ι) :
    conjugatePoint e (g * h) i = gl2.realPointsMulEquiv.symm
      (GeneralLinearGroup.map ((Pi.evalRingHom (fun _ : ι ↦ ℝ) i).comp e) g) •
        conjugatePoint e h i := by
  simp only [conjugatePoint_apply, map_mul, mul_smul]

/-- Conjugation in each coordinate corresponds to the raw Möbius action on the tuple at `i`. -/
@[simp]
theorem pointEquiv_conjugatePoint (e : A →+* (ι → ℝ)) (g : GL (Fin 2) A) (i : ι) :
    gl2.pointEquiv (conjugatePoint e g i) =
      GeneralLinearGroup.map ((Pi.evalRingHom (fun _ : ι ↦ ℝ) i).comp e) g • I := by
  rw [conjugatePoint_apply, gl2.pointEquiv_smul, MulEquiv.apply_symm_apply, gl2.pointEquiv_point]

/-- The full group realizes every tuple of conjugates of the standard homomorphism. -/
theorem conjugatePoint_surjective (e : A ≃+* (ι → ℝ)) :
    Function.Surjective (conjugatePoint e.toRingHom) := by
  intro x
  obtain ⟨k, hk⟩ := isQuotientMap_pi_smul_const_I.surjective (fun i ↦ gl2.pointEquiv (x i))
  obtain ⟨g, rfl⟩ :=
    ((mapEquiv (Fin 2) e).trans (piEquiv (fun _ : ι ↦ ℝ))).surjective k
  refine ⟨g, funext fun i ↦ gl2.pointEquiv.injective ?_⟩
  rw [pointEquiv_conjugatePoint]
  simpa only [Pi.smul_apply', MulEquiv.trans_apply, piEquiv_mapEquiv_apply_eq_map] using
    congrFun hk i

variable [Algebra ℝ A]

/-- The range of the star orbit map in the product of conjugacy classes is exactly the
preimage of the common-sign domain under the coordinatewise `GL₂` comparison. -/
theorem range_conjugatePoint_star (e : A ≃ₐ[ℝ] (ι → ℝ)) :
    range (fun p : (GeneralLinearGroup.det.comp (MonoidHom.fst (GL (Fin 2) A) ℝˣ)).eqLocus
      ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL (Fin 2) A) ℝˣ)) ↦
        conjugatePoint e.toRingHom p.val.1) =
      (fun x i ↦ gl2.pointEquiv (x i)) ⁻¹' starDomain ι := by
  rcases isEmpty_or_nonempty ι with h | h
  · ext x
    exact ⟨fun _ ↦ mem_starDomain_iff.mpr (Or.inl isEmptyElim),
      fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  let E := ShimuraData.hilbertRealPointsMulEquivCommonDeterminant e
  have hev (p) (i : ι) :
      (E p • (fun _ : ι ↦ I)) i = gl2.pointEquiv (conjugatePoint e.toRingHom p.val.1 i) := by
    rw [Subgroup.smul_def, Pi.smul_apply', pointEquiv_conjugatePoint]
    exact congrArg (· • I) (detScalarMulEquivCommonDeterminant_apply e p i)
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨E p, funext (hev p)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨p, rfl⟩ := E.surjective k
    exact ⟨p, funext fun i ↦ gl2.pointEquiv.injective ((hev p i).symm.trans (congrFun hk i))⟩

variable [TopologicalSpace A]

omit [Algebra ℝ A] in
/-- For a continuous algebra splitting over any scalar base, the full conjugation map
is a quotient map. -/
theorem isQuotientMap_conjugatePoint {K : Type*} [CommSemiring K] [Algebra K A] [Algebra K ℝ]
    (e : A ≃A[K] (ι → ℝ)) :
    IsQuotientMap (conjugatePoint e.toAlgEquiv.toRingHom) := by
  let E := Homeomorph.piCongrRight fun _ : ι ↦ gl2.pointHomeomorph
  let S := Homeomorph.ofClass (piContinuousMulEquiv (n := Fin 2) e)
  have h : E ∘ conjugatePoint e.toAlgEquiv.toRingHom =
      (fun g : ι → GL (Fin 2) ℝ ↦ g • (fun _ : ι ↦ I)) ∘ S := by
    funext g i
    have he : e.toAlgEquiv.toRingHom = (e : A →+* (ι → ℝ)) := by
      ext x
      simp [ContinuousAlgEquiv.coe_toAlgEquiv]
    simp only [Function.comp_apply, E, Homeomorph.piCongrRight_apply, gl2.coe_pointHomeomorph,
      pointEquiv_conjugatePoint, he, S, Homeomorph.coe_ofClass, Pi.smul_apply',
      piContinuousMulEquiv_apply]
  refine isQuotientMap_iff_isStrictMap_surjective.mpr
    ⟨?_, conjugatePoint_surjective e.toAlgEquiv.toRingEquiv⟩
  rw [← E.comp_isStrictMap_iff, h]
  exact (isQuotientMap_pi_smul_const_I.comp S.isQuotientMap).isStrictMap

/-- The star conjugation map is a quotient map onto its image with the subspace topology
from the product of the `GL₂` conjugacy classes. -/
theorem isStrictMap_conjugatePoint_star (e : A ≃A[ℝ] (ι → ℝ)) :
    IsStrictMap (fun p : (GeneralLinearGroup.det.comp (MonoidHom.fst (GL (Fin 2) A) ℝˣ)).eqLocus
      ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL (Fin 2) A) ℝˣ)) ↦
        conjugatePoint e.toAlgEquiv.toRingHom p.val.1) := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact IsOpenMap.isStrictMap (fun _ _ ↦ isOpen_discrete _)
      (continuous_of_const fun _ _ ↦ Subsingleton.elim _ _)
  let E := Homeomorph.piCongrRight fun _ : ι ↦ gl2.pointHomeomorph
  let S := Homeomorph.ofClass (detScalarContinuousMulEquivCommonDeterminant (n := Fin 2) e)
  rw [← E.comp_isStrictMap_iff]
  have h := isQuotientMap_smul_const_I_starDomain.comp S.isQuotientMap
  refine (congrArg IsStrictMap ?_).mp (IsEmbedding.subtypeVal.isStrictMap_iff.mp h.isStrictMap)
  funext p i
  have he : e.toAlgEquiv.toRingHom = (e : A →+* (ι → ℝ)) := by
    ext x
    simp [ContinuousAlgEquiv.coe_toAlgEquiv]
  simp only [Function.comp_apply, E, Homeomorph.piCongrRight_apply, gl2.coe_pointHomeomorph,
    pointEquiv_conjugatePoint, he, S, Homeomorph.coe_ofClass, Subgroup.smul_def, Pi.smul_apply',
    detScalarContinuousMulEquivCommonDeterminant_apply, piContinuousMulEquiv_apply]

end TauCeti.HilbertModular
