/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Instances.Grassmannian
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Topology.Grassmannian.Plucker

import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Logic.Function.Update
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# The analytic Plücker embedding

The Plücker map of the finite Grassmannian, with its graph atlas, is analytic
in the standard projective atlas. The pivot minor is nonzero on a graph chart,
and the signed ratios of the single-column replacement minors to the pivot minor
recover the entries of the graph matrix. These ratios give an analytic local
left inverse, hence the map is an immersion. Over the real or complex numbers
compactness then gives a closed analytic embedding.

This is the usual graph-chart description of the Plücker embedding (see Buch,
*Notes on Grassmannians*, §1). The manifold structures and the underlying
Plücker point are the existing ones on the frame-quotient Grassmannian and on
`Projectivization`.
-/

public section

open Set Function Topology Manifold Matrix
open scoped ContDiff Manifold

namespace TauCeti.finiteGrassmannian

variable {𝕜 : Type*} {r q N m : ℕ}

section NormedField

variable [NontriviallyNormedField 𝕜]

private theorem reindex_pluckerMap_orderedGraph (e : Fin (r + q) ≃ Fin N)
    (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) (A : Matrix (Fin r) (Fin q) 𝕜) :
    let v := plucker (fun i ↦ (graphFrame A).val i ∘ e.symm) ∘ d.symm
    ∃ hv : v ≠ 0, Projectivization.reindex 𝕜 d (pluckerMap (orderedGraph e A)) =
      Projectivization.mk 𝕜 v hv := by
  have hframe : ⇑(LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm) ∘ (graphFrame A).val =
      fun i ↦ (graphFrame A).val i ∘ e.symm := by
    funext i j
    simp only [Function.comp_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  simp only [orderedGraph_eq_frameSpan, pluckerMap_frameSpan, Projectivization.reindex_mk,
    finiteFullRankFrame.coe_map, LinearEquiv.coe_toLinearMap, hframe]
  have hLI := (finiteFullRankFrame.map (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm).toLinearMap
    (LinearEquiv.injective _) (graphFrame A)).property
  rw [finiteFullRankFrame.coe_map, LinearEquiv.coe_toLinearMap, hframe] at hLI
  exact ⟨fun h ↦ (plucker_ne_zero_iff _).2 hLI (d.symm.surjective.injective_comp_right h),
    trivial⟩

private theorem contDiff_plucker_graphFrame (e : Fin (r + q) ≃ Fin N)
    (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) (n : ℕ∞ω) :
    ContDiff 𝕜 n (fun A : Fin r → Fin q → 𝕜 ↦
      fun j ↦ plucker (fun i ↦ (graphFrame (Matrix.of A)).val i ∘ e.symm) (d.symm j)) := by
  refine contDiff_pi.2 fun j ↦ ?_
  simp only [plucker_apply]
  exact ContDiff.matrix_det fun i k ↦ contDiff_graphFrame_apply i _

/-- In any indexing of the Plücker coordinates by a finite initial segment, the
Plücker map is `C^n` for every `n` in the standard projective atlas. -/
theorem contMDiff_reindex_pluckerMap (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1))
    (n : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) 𝓘(𝕜, Fin m → 𝕜) n
      (Projectivization.reindex 𝕜 d ∘ pluckerMap) := by
  intro V
  obtain ⟨e, he⟩ := exists_mem_orderedGraphChart_source V
  refine Projectivization.contMDiffAt_of_eventually_eq_mk
    ((contDiff_plucker_graphFrame (𝕜 := 𝕜) e d n).contDiffAt.comp_contMDiffAt
      ((contMDiffOn_orderedGraphChart e n).contMDiffAt
        ((orderedGraphChart e).open_source.mem_nhds he))) ?_
  filter_upwards [(orderedGraphChart e).open_source.mem_nhds he] with W hW
  obtain ⟨hv, h⟩ := reindex_pluckerMap_orderedGraph e d (Matrix.of (orderedGraphChart e W))
  rw [← orderedGraphChart_symm_apply, (orderedGraphChart e).left_inv hW] at h
  exact ⟨hv, h⟩

private def pivotEmbedding (e : Fin (r + q) ≃ Fin N) : Fin r ↪ Fin N :=
  (Fin.castAddEmb q).trans e.toEmbedding

private def replacementEmbedding (e : Fin (r + q) ≃ Fin N) (i : Fin r) (j : Fin q) :
    Fin r ↪ Fin N where
  toFun := e ∘ Function.update (Fin.castAdd q) i (Fin.natAdd r j)
  inj' := by
    apply e.injective.comp
    refine Set.injOn_univ.mp (Set.injOn_update_of_injOn_diff
      (Fin.castAddEmb q).injective.injOn fun a _ _ hab ↦ ?_)
    have h := congrArg Fin.val hab
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h
    omega

private theorem det_submatrix_graphFrame_replacement (e : Fin (r + q) ≃ Fin N)
    (A : Matrix (Fin r) (Fin q) 𝕜) (i : Fin r) (j : Fin q) :
    ((Matrix.of (fun k ↦ (graphFrame A).val k ∘ e.symm)).submatrix id
        (replacementEmbedding e i j)).det = A i j := by
  have h : (Matrix.of (fun k ↦ (graphFrame A).val k ∘ e.symm)).submatrix id
      (replacementEmbedding e i j) = Matrix.updateCol 1 i (A.col j) := by
    ext a b
    by_cases hb : b = i
    · subst b
      simp [replacementEmbedding, graphFrame_natAdd]
    · simp [replacementEmbedding, hb, graphFrame_castAdd, Matrix.one_apply,
        Pi.single_apply, eq_comm]
  rw [h, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

-- The signs depend only on the ordering of the columns, so the same linear
-- reading of the normalized coordinates works for every graph in the chart.
private theorem exists_plucker_graphFrame_reading (e : Fin (r + q) ≃ Fin N)
    (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    ∃ (p : Fin (m + 1)) (s : Fin r → Fin q → Fin (m + 1)) (c : Fin r → Fin q → 𝕜),
      ∀ A : Matrix (Fin r) (Fin q) 𝕜,
        let v := plucker (fun i ↦ (graphFrame A).val i ∘ e.symm) ∘ d.symm
        v p ≠ 0 ∧ ∀ i j, c i j * (v (s i j) / v p) = A i j := by
  obtain ⟨σ, hσ⟩ := Matrix.exists_perm_forall_det_submatrix_eq_sign_mul_plucker
    (R := 𝕜) (pivotEmbedding e)
  choose τ hτ using fun i j ↦ Matrix.exists_perm_forall_det_submatrix_eq_sign_mul_plucker
    (R := 𝕜) (replacementEmbedding e i j)
  refine ⟨d (Set.powersetCard.ofFinEmb r (Fin N) (pivotEmbedding e)),
    fun i j ↦ d (Set.powersetCard.ofFinEmb r (Fin N) (replacementEmbedding e i j)),
    fun i j ↦ (τ i j).sign * (σ.sign : 𝕜)⁻¹, fun A ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hbase : (Matrix.of (fun k ↦ (graphFrame A).val k ∘ e.symm)).submatrix id
      (pivotEmbedding e) = 1 := by
    ext a b
    simp [pivotEmbedding, graphFrame_castAdd, Matrix.one_apply, Pi.single_apply, eq_comm]
  have h₀ := hσ (Matrix.of (fun k ↦ (graphFrame A).val k ∘ e.symm))
  rw [hbase, Matrix.det_one, Matrix.row_of] at h₀
  have hp : plucker (fun i ↦ (graphFrame A).val i ∘ e.symm)
      (Set.powersetCard.ofFinEmb r (Fin N) (pivotEmbedding e)) ≠ 0 := by
    intro hp
    rw [hp, mul_zero] at h₀
    exact one_ne_zero h₀
  refine ⟨hp, fun i j ↦ ?_⟩
  rw [← det_submatrix_graphFrame_replacement e A i j, hτ i j]
  simp only [Matrix.row_of, div_eq_mul_inv]
  rw [mul_mul_mul_comm, ← mul_inv, ← h₀, inv_one, mul_one]

private theorem exists_pluckerMap_localLeftInverse
    (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) (V : finiteGrassmannian 𝕜 r N)
    (n : ℕ∞ω) :
    ∃ g : Projectivization 𝕜 (Fin (m + 1) → 𝕜) → finiteGrassmannian 𝕜 r N,
      ContMDiffAt 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) n g
        (Projectivization.reindex 𝕜 d (pluckerMap V)) ∧
      g ∘ Projectivization.reindex 𝕜 d ∘ pluckerMap =ᶠ[𝓝 V] id := by
  obtain ⟨e, he⟩ := exists_mem_orderedGraphChart_source V
  obtain ⟨p, s, c, hread⟩ := exists_plucker_graphFrame_reading (𝕜 := 𝕜) e d
  let read : (Fin (m + 1) → 𝕜) → Fin r → Fin (N - r) → 𝕜 :=
    fun v i j ↦ c i j * v (s i j)
  have hreadSmooth : ContDiff 𝕜 n read := by
    exact contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦
      contDiff_const.mul (contDiff_apply 𝕜 (fun _ ↦ 𝕜) _)
  let normalize := fun x : Projectivization 𝕜 (Fin (m + 1) → 𝕜) ↦
    Fin.insertNth (α := fun _ ↦ 𝕜) p 1 (Projectivization.affineChart p x)
  have hgraph (A : Fin r → Fin (N - r) → 𝕜) :
      let x := Projectivization.reindex 𝕜 d (pluckerMap ((orderedGraphChart e).symm A))
      x ∈ Projectivization.affineOpen p ∧ read (normalize x) = A := by
    obtain ⟨hv, hx⟩ := reindex_pluckerMap_orderedGraph e d (Matrix.of A)
    rw [orderedGraphChart_symm_apply, hx]
    obtain ⟨hp, hA⟩ := hread (Matrix.of A)
    refine ⟨(Projectivization.mk_mem_affineOpen_iff _ _ _).2 hp, ?_⟩
    funext i j
    unfold read normalize
    rw [Projectivization.affineChart_mk, Fin.insertNth_one_div_eq_inv_smul _ _ hp]
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Matrix.of_apply] using hA i j
  have hpV := (hgraph (orderedGraphChart e V)).1
  rw [(orderedGraphChart e).left_inv he] at hpV
  refine ⟨(orderedGraphChart e).symm ∘ read ∘ normalize, ?_, ?_⟩
  · have hn := (Projectivization.contMDiffOn_insertNth_affineChart p n).contMDiffAt
        ((Projectivization.isOpen_affineOpen p).mem_nhds hpV)
    exact (contMDiff_orderedGraphChart_symm e n).contMDiffAt.comp _
      (hreadSmooth.contDiffAt.comp_contMDiffAt hn)
  · filter_upwards [(orderedGraphChart e).open_source.mem_nhds he] with W hW
    have h := (hgraph (orderedGraphChart e W)).2
    rw [(orderedGraphChart e).left_inv hW] at h
    simpa only [Function.comp_apply, id_eq, h] using (orderedGraphChart e).left_inv hW

end NormedField

variable [RCLike 𝕜]

/-- The Plücker map is a `C^n` embedding in the standard projective atlas for
every `n ≥ 1`. In particular it is a holomorphic embedding over `ℂ`. -/
theorem isSmoothEmbedding_reindex_pluckerMap
    (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) {n : ℕ∞ω} (hn : 1 ≤ n) :
    IsSmoothEmbedding 𝓘(𝕜, Fin r → Fin (N - r) → 𝕜) 𝓘(𝕜, Fin m → 𝕜) n
      (Projectivization.reindex 𝕜 d ∘ pluckerMap) := by
  refine ⟨?_, ((contMDiff_reindex_pluckerMap d n).continuous.isClosedEmbedding
    ((Projectivization.reindex 𝕜 d).injective.comp pluckerMap_injective)).isEmbedding⟩
  rw [isImmersion_iff_forall_isImmersionAt]
  intro V
  obtain ⟨g, hg, hgf⟩ := exists_pluckerMap_localLeftInverse d V n
  have hn₀ := ENat.one_le_iff_ne_zero_withTop.mp hn
  exact (contMDiff_reindex_pluckerMap d n).contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id
    isOpen_univ (mem_univ V) hn (hg.mdifferentiableAt hn₀) hgf

/-- The reindexed Plücker map of a complex Grassmannian is smooth over the reals. -/
theorem contMDiff_reindex_pluckerMap_real (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    ContMDiff 𝓘(ℝ, Fin r → Fin (N - r) → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞
      (Projectivization.reindex ℂ d ∘ pluckerMap) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_reindex_pluckerMap (𝕜 := ℂ) d ∞).restrictScalars ℝ

end TauCeti.finiteGrassmannian
