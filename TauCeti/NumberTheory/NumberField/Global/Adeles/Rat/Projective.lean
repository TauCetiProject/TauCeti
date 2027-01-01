/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Projective
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.DoubleCosetGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Integral projective cosets over the rationals

The right cosets of the image of `GLₙ(ℤ)` in `PGLₙ(ℚ)` are in bijection with families
of right cosets of the local integral projective groups that are trivial at almost all finite
places. For surjectivity, lift the finitely many nontrivial local cosets to general linear
matrices and use the finite adelic factorization for `GLₙ`. For injectivity, the local scalar
corrections needed to make a rational representative integral assemble into a finite idele.
Its positive rational factor supplies a single scalar correction at all finite places.

This is the coset bijection used in Bhargava and Shankar, *Binary quartic forms having
bounded invariants, and the boundedness of the average rank of elliptic curves*,
Ann. of Math. 181 (2015), proof of Proposition 3.6.
-/

public section

open Filter Matrix QuotientGroup
open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Place" => HeightOneSpectrum ℤ
local notation "A" => FiniteAdeleRing ℤ ℚ
local notation "O" => integralAdeles ℤ ℚ
local notation "Γ[" ind "]" => MonoidHom.projectiveImage
  (GeneralLinearGroup.map (n := ind) (Int.castRingHom ℚ))
local notation "K[" ind "," v "]" => MonoidHom.projectiveImage (GeneralLinearGroup.map (n := ind)
  (ValuationSubring.subtype (HeightOneSpectrum.adicCompletionIntegers ℚ v)))

/-- A rational projective matrix comes from an integral invertible matrix exactly when its
class at every finite place comes from a locally integral invertible matrix. -/
theorem mem_projectiveImage_int_iff {g : PGL(ι, ℚ)} :
    g ∈ Γ[ι] ↔ ∀ v : Place, map (algebraMap ℚ (v.adicCompletion ℚ)) g ∈ K[ι, v] := by
  obtain ⟨G, rfl⟩ := mk_surjective g
  have hlocal :
      (∀ v : Place, map (algebraMap ℚ (v.adicCompletion ℚ)) (mk G) ∈ K[ι, v]) ↔
        map (algebraMap ℚ A) (mk G) ∈ (integralGL ℚ ι).projectiveImage := by
    rw [mem_projectiveImage_integralGL_iff]
    simp only [map_mk, map_proj_map_algebraMap]
  rw [hlocal, map_mk, MonoidHom.mem_projectiveImage, MonoidHom.mem_projectiveImage]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨GeneralLinearGroup.map (algebraMap ℤ O) B, ?_⟩
    have he : (integralAdeles ℤ ℚ).val.toRingHom.comp (algebraMap ℤ O) =
        (algebraMap ℚ A).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [← map_mk, ← hB, map_mk]
    congr 1
    rw [integralGL_def,
      ← MonoidHom.comp_apply (GeneralLinearGroup.map (integralAdeles ℤ ℚ).val.toRingHom)
        (GeneralLinearGroup.map (algebraMap ℤ O)), ← GeneralLinearGroup.map_comp, he,
      GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  · intro h
    obtain ⟨B, hB⟩ := h
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hB
    obtain ⟨q, hq, ε, hε⟩ := exists_pos_eq_algebraMap_mul_integralAdeles a
    let u : ℚˣ := Units.mk0 q hq.ne'
    have hunit : a = Units.map (integralAdeles ℤ ℚ).val.toRingHom ε *
        Units.map (algebraMap ℚ A) u := Units.ext (hε.trans (mul_comm _ _))
    have hG : GeneralLinearGroup.map (algebraMap ℚ A) (G * GeneralLinearGroup.scalar ι u⁻¹) ∈
        (integralGL ℚ ι).range := by
      refine ⟨B * GeneralLinearGroup.scalar ι ε, ?_⟩
      have hscalar : integralGL ℚ ι (GeneralLinearGroup.scalar ι ε) =
          GeneralLinearGroup.scalar ι (Units.map (integralAdeles ℤ ℚ).val.toRingHom ε) := by
        rw [integralGL_def, GeneralLinearGroup.map_scalar]
      rw [hunit, map_mul, ← mul_assoc, ← hscalar, ← map_mul] at ha
      simp only [map_mul, GeneralLinearGroup.map_scalar, map_inv, ← ha, mul_inv_cancel_right]
    obtain ⟨C, hC⟩ := map_algebraMap_mem_range_integralGL_iff.mp hG
    rw [algebraMap_int_eq] at hC
    exact ⟨C, by rw [hC, map_mul]; simp⟩

/-- A family of local integral-projective right cosets with finite support. Its trivial
coordinates are the cosets of the identity matrices. -/
abbrev RestrictedIntegralRightCosets (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  RestrictedProduct (fun v : Place ↦ Quotient (rightRel K[ι, v]))
    (fun _ ↦ {Quotient.mk'' 1}) cofinite

/-- The diagonal map from rational integral-projective right cosets to restricted local
right cosets. -/
private noncomputable def integralRightCosetsToLocal :
    Quotient (rightRel Γ[ι]) → RestrictedIntegralRightCosets ι :=
  Quotient.lift (fun (g : PGL(ι, ℚ)) ↦ RestrictedProduct.mk
    (fun v : Place ↦ Quotient.mk'' (map (algebraMap ℚ (v.adicCompletion ℚ)) g)) (by
    obtain ⟨G, rfl⟩ := mk_surjective g
    filter_upwards [eventually_map_proj_mem_range (R := ℤ)
      (GeneralLinearGroup.map (algebraMap ℚ A) G)] with v hv
    -- Use the ring homomorphism underlying the continuous adelic projection.
    erw [map_proj_map_algebraMap] at hv
    obtain ⟨B, hB⟩ := hv
    rw [Set.mem_singleton_iff, Quotient.eq'', rightRel_apply, one_mul, inv_mem_iff, map_mk, ← hB]
    exact (GeneralLinearGroup.map _).mk_mem_projectiveImage _)) (by
      intro g h hgh
      apply RestrictedProduct.ext
      intro v
      simp only [RestrictedProduct.mk_apply]
      rw [Quotient.eq'', rightRel_apply, ← map_inv, ← map_mul]
      exact mem_projectiveImage_int_iff.mp (rightRel_apply.mp hgh) v)

/-- The diagonal map acts on representatives by applying the field inclusion at each place. -/
private theorem integralRightCosetsToLocal_mk (g : PGL(ι, ℚ)) (v : Place) :
    (integralRightCosetsToLocal (Quotient.mk'' g)) v =
      Quotient.mk'' (map (algebraMap ℚ (v.adicCompletion ℚ)) g) :=
  (rfl)

private theorem integralRightCosetsToLocal_injective :
    Function.Injective (integralRightCosetsToLocal (ι := ι)) := by
  intro c d h
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective c
  obtain ⟨j, rfl⟩ := Quotient.mk''_surjective d
  rw [Quotient.eq'', rightRel_apply, mem_projectiveImage_int_iff]
  intro v
  have hv := congrArg (fun c : RestrictedIntegralRightCosets ι ↦ c v) h
  simpa only [integralRightCosetsToLocal_mk, Quotient.eq'', rightRel_apply, map_mul, map_inv]
    using hv

private theorem integralRightCosetsToLocal_surjective :
    Function.Surjective (integralRightCosetsToLocal (ι := ι)) := by
  classical
  intro c
  let S : Set Place := {v | c v ≠ Quotient.mk'' 1}
  have hS : S.Finite := by
    exact eventually_cofinite.mp (c.eventually.mono fun _ h ↦ Set.mem_singleton_iff.mp h)
  have hLift (v : S) : ∃ G : GL ι (v.val.adicCompletion ℚ), Quotient.mk'' (mk G) = c v := by
    obtain ⟨g, hg⟩ := Quotient.mk''_surjective (c v)
    obtain ⟨G, rfl⟩ := mk_surjective g
    exact ⟨G, hg⟩
  choose B hB using hLift
  let x := extendByOneGL hS ((GeneralLinearGroup.piEquiv _).symm B)
  obtain ⟨G, U, h⟩ := exists_map_mul_integralGL_eq x⁻¹
  have hx : x = integralGL ℚ ι U⁻¹ * GeneralLinearGroup.map (algebraMap ℚ A) G⁻¹ := by
    simpa [mul_inv_rev] using (congrArg Inv.inv h).symm
  refine ⟨Quotient.mk'' (mk G⁻¹), ?_⟩
  apply RestrictedProduct.ext
  intro v
  have hproj := congrArg (GeneralLinearGroup.map (proj ℚ v : _ →+* v.adicCompletion ℚ)) hx
  simp only [map_mul, ← map_subtype_map_integralProj, map_proj_map_algebraMap] at hproj
  have hc :
      Quotient.mk'' (mk (GeneralLinearGroup.map (proj ℚ v : _ →+* v.adicCompletion ℚ) x)) =
        c v := by
    by_cases hv : v ∈ S
    · dsimp only [x]
      rw [map_proj_extendByOneGL_of_mem hS _ hv]
      rw [← GeneralLinearGroup.piEquiv_apply_eq_map_eval, MulEquiv.apply_symm_apply]
      exact hB ⟨v, hv⟩
    · simpa [x, map_proj_extendByOneGL_of_notMem hS _ hv] using (not_not.mp hv).symm
  rw [integralRightCosetsToLocal_mk, map_mk, ← hc, hproj, Quotient.eq'', rightRel_apply, map_mul,
    mul_inv_cancel_right]
  exact (GeneralLinearGroup.map _).mk_mem_projectiveImage _

/-- Class number one for the projective general linear group over `ℚ`: the diagonal map on
right cosets of the integral group is an equivalence with the restricted family of local
right cosets. -/
noncomputable def integralRightCosetsEquiv :
    Quotient (rightRel Γ[ι]) ≃ RestrictedIntegralRightCosets ι :=
  Equiv.ofBijective integralRightCosetsToLocal
    ⟨integralRightCosetsToLocal_injective, integralRightCosetsToLocal_surjective⟩

/-- The projective coset equivalence sends a rational coset to its local coset at each place. -/
@[simp] theorem integralRightCosetsEquiv_mk (g : PGL(ι, ℚ)) (v : Place) :
    (integralRightCosetsEquiv (Quotient.mk'' g)) v =
      Quotient.mk'' (map (algebraMap ℚ (v.adicCompletion ℚ)) g) :=
  integralRightCosetsToLocal_mk g v

end Matrix.ProjGenLinGroup
