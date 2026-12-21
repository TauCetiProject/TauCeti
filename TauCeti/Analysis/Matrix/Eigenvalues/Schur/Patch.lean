/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import TauCeti.Analysis.Complex.LexChamber
public import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Jacobian
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Schur patches over the lexicographic chamber

The Schur parametrization at the identity frame, restricted to upper triangular coordinates whose
diagonal lies in the lexicographic chamber `TauCeti.lexChamber`, gives patches of complex matrices
with simple spectrum.

* `Matrix.exists_unitary_isUpperTriangular_diag_mem_lexChamber`: a complex matrix with nonzero
  discriminant is unitarily conjugate to an upper triangular matrix whose diagonal lies in the
  chamber.
* `Matrix.IsUpperTriangular.conjStarAlgAut_mem_image_schurMatrix_one_iff`: a unitary conjugate of
  such a triangular matrix lies in the patch over the chamber and a set `B` of angles exactly when
  its frame lies in the torus coset of the Schur frame of an angle in `B`.
* `TauCeti.exists_pos_injOn_schurMatrix_one_and_diagonal_mem_interior_image`: over the chamber and
  a small ball of angles the parametrization is injective, and its image is a neighbourhood of
  `diag(0, 1, …, n - 1)`.

These are the geometric inputs of the Schur integration formula in
`TauCeti.MeasureTheory.Measure.Matrix.Schur.Integration`.
-/

public section

noncomputable section

open Matrix Set Polynomial Matrix.UnitaryGroup
open scoped Topology

namespace TauCeti

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Frames" => unitaryGroup (Fin n) ℂ
local notation "Angles" => FinStrictUpper n → ℂ
local notation "Upper" => {ij : Fin n × Fin n // Prod.fst ij ≤ Prod.snd ij} → ℂ
local notation "conj" => Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)

/-- The triangular matrix with upper triangular entries `a`. -/
local notation "tri" a => schurMatrixEquiv (a, (0 : FinStrictUpper n → ℂ))

/-- The diagonal entries of upper triangular coordinates. -/
private def dg (a : Upper) : Fin n → ℂ := fun i ↦ a ⟨(i, i), le_rfl⟩

private theorem dg_apply (a : Upper) (i : Fin n) : dg a i = a ⟨(i, i), le_rfl⟩ := (rfl)

private theorem isUpperTriangular_tri (a : Upper) : (tri a).IsUpperTriangular :=
  (isUpperTriangular_schurMatrixEquiv_iff (a, 0)).2 rfl

private theorem diag_tri (a : Upper) : (tri a).diag = dg a := by
  funext i
  exact schurMatrixEquiv_apply_of_le _ le_rfl

private theorem charpoly_conj_tri (V : Frames) (a : Upper) :
    (conj V (tri a)).charpoly = ∏ i, (X - C (dg a i)) := by
  simpa only [schurMatrix_zero, dg_apply] using charpoly_schurMatrix V (a, 0)

private theorem schurMatrix_one_apply (x : SchurCoordinates (Fin n) ℂ) :
    schurMatrix 1 x = conj (schurFrame x.2) (tri x.1) := by
  rw [schurMatrix_apply, one_mul]

/-- Two unitary conjugates of triangular matrices with diagonals in the lexicographic chamber
coincide only when the diagonals agree and the unitaries differ by the diagonal torus. -/
private theorem dg_eq_and_inv_mul_mem_unitaryTorus_of_conj_tri_eq {V W : Frames} {a a' : Upper}
    (h : conj V (tri a) = conj W (tri a')) (ha : dg a ∈ lexChamber n)
    (ha' : dg a' ∈ lexChamber n) : dg a = dg a' ∧ V⁻¹ * W ∈ unitaryTorus (Fin n) := by
  have hd : dg a = dg a' := eq_of_mem_lexChamber_of_prod_eq ha ha' (by
    rw [← charpoly_conj_tri V a, ← charpoly_conj_tri W a', h])
  have hV : star (V : Mat) * conj V (tri a) * V = tri a := by
    rw [← Unitary.conjStarAlgAut_symm_apply (S := ℂ)]
    exact (conj V).symm_apply_apply _
  have hW : star (W : Mat) * conj V (tri a) * W = tri a' := by
    rw [h, ← Unitary.conjStarAlgAut_symm_apply (S := ℂ)]
    exact (conj W).symm_apply_apply _
  refine ⟨hd, (conj V (tri a)).inv_mul_mem_unitaryTorus_of_isUpperTriangular
    (by rw [hV]; exact isUpperTriangular_tri a) (by rw [hW]; exact isUpperTriangular_tri a') ?_ ?_⟩
  · rw [hV, hW, diag_tri, diag_tri, hd]
  · rw [hV, diag_tri]
    exact injective_of_mem_lexChamber ha

/-- Conjugating a triangular matrix by the diagonal torus gives a triangular matrix with the same
diagonal. -/
private theorem exists_conj_tri_of_mem_unitaryTorus {D : Frames} (hD : D ∈ unitaryTorus (Fin n))
    (a : Upper) : ∃ a' : Upper, conj D (tri a) = (tri a') ∧ dg a' = dg a := by
  have h := isUpperTriangular_diag_of_inv_mul_mem_unitaryTorus (tri a) (U := 1) (V := D⁻¹)
    (by simp) (by simpa using inv_mem hD)
  have hc : star ((D⁻¹ : Frames) : Mat) * (tri a) * ((D⁻¹ : Frames) : Mat) = conj D (tri a) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star, star_star, Unitary.conjStarAlgAut_apply]
  rw [hc] at h
  refine ⟨(schurMatrixEquiv.symm (conj D (tri a))).1, h.1.schurMatrixEquiv_mk_symm_fst_zero.symm,
    funext fun i ↦ ?_⟩
  have hi := congrFun h.2 i
  simp only [diag_apply, Submonoid.coe_one, star_one, one_mul, mul_one] at hi
  simp only [dg_apply, schurMatrixEquiv_symm_fst, hi]
  exact congrFun (diag_tri a) i

/-- A complex matrix with nonzero discriminant is unitarily conjugate to an upper triangular
matrix whose diagonal lies in the lexicographic chamber. -/
theorem _root_.Matrix.exists_unitary_isUpperTriangular_diag_mem_lexChamber
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.discr ≠ 0) :
    ∃ (V : unitaryGroup (Fin n) ℂ) (T : Matrix (Fin n) (Fin n) ℂ), T.IsUpperTriangular ∧
      T.diag ∈ lexChamber n ∧ Unitary.conjStarAlgAut ℂ _ V T = A := by
  obtain ⟨U, hU⟩ := A.exists_unitary_isUpperTriangular
  let t := (star (U : Mat) * A * (U : Mat)).diag
  have hchar : A.charpoly = ∏ i, (X - C (t i)) :=
    (A.exists_unitary_isUpperTriangular_diag_iff t).1 ⟨U, hU, rfl⟩
  have ht : Function.Injective t := by
    have hsep := Matrix.discr_ne_zero_iff.1 hA
    rw [hchar] at hsep
    exact hsep.injective_of_prod_X_sub_C
  obtain ⟨σ, hσ⟩ := ht.exists_comp_perm_mem_lexChamber
  obtain ⟨V, hV, hVd⟩ := (A.exists_unitary_isUpperTriangular_diag_iff (t ∘ σ)).2 (by
    rw [hchar]
    exact (Equiv.prod_comp σ fun i ↦ X - C (t i)).symm)
  refine ⟨V, star (V : Mat) * A * (V : Mat), hV, by rw [hVd]; exact hσ, ?_⟩
  rw [← Unitary.conjStarAlgAut_symm_apply (S := ℂ)]
  exact (conj V).apply_symm_apply A

/-- A unitary conjugate of an upper triangular matrix whose diagonal lies in the lexicographic
chamber is a Schur matrix at the identity frame with diagonal in the chamber and angles in `B`
exactly when its frame lies in the torus coset of the Schur frame of an angle in `B`. -/
theorem _root_.Matrix.IsUpperTriangular.conjStarAlgAut_mem_image_schurMatrix_one_iff
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) (hd : T.diag ∈ lexChamber n)
    (B : Set (FinStrictUpper n → ℂ)) (U : unitaryGroup (Fin n) ℂ) :
    Unitary.conjStarAlgAut ℂ _ U T ∈ schurMatrix 1 ''
        ({a : Upper | (fun i ↦ a ⟨(i, i), le_rfl⟩) ∈ lexChamber n} ×ˢ B) ↔
      ∃ b ∈ B, (schurFrame b)⁻¹ * U ∈ unitaryTorus (Fin n) := by
  obtain ⟨a, rfl⟩ : ∃ a : Upper, (tri a) = T := ⟨_, hT.schurMatrixEquiv_mk_symm_fst_zero⟩
  have ha : dg a ∈ lexChamber n := diag_tri a ▸ hd
  constructor
  · rintro ⟨⟨a', b⟩, ⟨ha', hb⟩, h⟩
    rw [schurMatrix_one_apply] at h
    exact ⟨b, hb, (dg_eq_and_inv_mul_mem_unitaryTorus_of_conj_tri_eq h ha' ha).2⟩
  · rintro ⟨b, hb, hD⟩
    obtain ⟨a', h, hd⟩ := exists_conj_tri_of_mem_unitaryTorus hD a
    refine ⟨(a', b), ⟨(hd ▸ ha : dg a' ∈ lexChamber n), hb⟩, ?_⟩
    rw [schurMatrix_one_apply, ← h, ← Unitary.conjStarAlgAut_mul_apply, mul_inv_cancel_left]

/-- The diagonal coordinates of `diag(0, 1, …, n - 1)`. -/
private def baseUpper : Upper := (schurMatrixEquiv.symm (diagonal fun i : Fin n ↦ (i : ℂ))).1

private theorem tri_baseUpper : (tri (baseUpper (n := n))) = diagonal fun i : Fin n ↦ (i : ℂ) :=
  IsUpperTriangular.schurMatrixEquiv_mk_symm_fst_zero fun _ _ hij ↦ diagonal_apply_ne _ hij.ne'

private theorem dg_baseUpper : dg (baseUpper (n := n)) = fun i : Fin n ↦ (i : ℂ) := by
  funext i
  simp [baseUpper, dg_apply]

private theorem strictMono_re_dg_baseUpper :
    StrictMono fun i ↦ (dg (baseUpper (n := n)) i).re := by
  intro i j hij
  simpa [dg_baseUpper] using hij

/-- Over the lexicographic chamber and a small ball of angles, the Schur parametrization at the
identity frame is injective, and its image is a neighbourhood of `diag(0, 1, …, n - 1)`. -/
theorem exists_pos_injOn_schurMatrix_one_and_diagonal_mem_interior_image :
    ∃ r > 0, InjOn (schurMatrix 1) ({a : Upper | (fun i ↦ a ⟨(i, i), le_rfl⟩) ∈ lexChamber n} ×ˢ
        Metric.ball (0 : Angles) r) ∧
      (diagonal fun i : Fin n ↦ (i : ℂ)) ∈ interior (schurMatrix 1 ''
        ({a : Upper | (fun i ↦ a ⟨(i, i), le_rfl⟩) ∈ lexChamber n} ×ˢ
          Metric.ball (0 : Angles) r)) := by
  have hinj₀ : Function.Injective (dg (baseUpper (n := n))) :=
    strictMono_re_dg_baseUpper.injective.of_comp
  obtain ⟨e, he, hsource, -⟩ := exists_schurMatrix_openPartialHomeomorph (1 : Frames)
    (baseUpper, 0) hinj₀ (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds hsource)
  rw [← ball_prod_same] at hball
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ h
    simp only [schurMatrix_one_apply] at h
    have hD := (dg_eq_and_inv_mul_mem_unitaryTorus_of_conj_tri_eq h ha ha').2
    -- The torus fixes the base diagonal, so the base Schur matrices agree.
    have hbase : schurMatrix 1 (baseUpper, b) = schurMatrix 1 (baseUpper, b') := by
      rw [schurMatrix_one_apply, schurMatrix_one_apply, tri_baseUpper]
      exact ((conjStarAlgAut_diagonal_eq_conjStarAlgAut_iff (dg_baseUpper ▸ hinj₀)
        (schurFrame b') (schurFrame b)).2 (mem_unitaryTorus_iff.1 hD)).symm
    have hbb : b = b' := by
      have hmem (c : Angles) (hc : c ∈ Metric.ball (0 : Angles) δ) :
          ((baseUpper, c) : SchurCoordinates (Fin n) ℂ) ∈ e.source :=
        hball ⟨Metric.mem_ball_self hδ, hc⟩
      have h' := e.injOn (hmem b hb) (hmem b' hb') (by rw [he]; exact hbase)
      exact congrArg Prod.snd h'
    subst hbb
    have htri : (tri a) = tri a' := (conj (schurFrame b)).injective h
    have h2 : a = a' := congrArg Prod.fst (schurMatrixEquiv.injective htri)
    rw [h2]
  · have he₀ : e (baseUpper, 0) = diagonal fun i : Fin n ↦ (i : ℂ) := by
      rw [he, schurMatrix_one_apply, schurFrame_zero, map_one, StarAlgEquiv.one_apply,
        tri_baseUpper]
    have hS : {a : Upper | dg a ∈ lexChamber n} ∈ 𝓝 baseUpper :=
      (continuous_pi fun _ ↦ continuous_apply _ : Continuous (dg (n := n))).continuousAt
        |>.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.1 strictMono_re_dg_baseUpper.mem_interior_lexChamber_of_re)
    have h := e.image_mem_nhds hsource (prod_mem_nhds hS (Metric.ball_mem_nhds _ hδ))
    rw [he₀, he] at h
    exact mem_interior_iff_mem_nhds.2 h

end TauCeti
