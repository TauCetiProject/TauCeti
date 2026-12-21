/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.BaseChange
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Coefficient extension of shuffle modules

When the generator matrices of two rest modules agree under a coefficient field extension,
their shuffle matrices agree in the corresponding mask bases. Thus every operator has the
same rank before and after extension. In particular, a Young summand of a seminormal shuffle
has the same dimension over the two fields. This permits real Young summand dimensions to be
computed using complex characters, including at parameter one.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, for parabolic induction.
* P. N. Hoefsmit, *Representations of Hecke algebras of finite groups with BN-pairs of classical
  type*, PhD thesis, University of British Columbia (1974), for the seminormal coefficients.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

section Rings

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
  {q : Kˣ} {q' : Lˣ} (h : algebraMap K L q = q') {k l : ℕ}

variable {U V ι : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module L V]
  [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K U) (b' : Module.Basis ι L V)
  (ρ : TypeAHeckeAlgebra K q l →ₐ[K] Module.End K U)
  (ρ' : TypeAHeckeAlgebra L q' l →ₐ[L] Module.End L V)
  (hρ : ∀ i, LinearMap.toMatrix b' b' (ρ' (T q' i)) =
    (LinearMap.toMatrix b b (ρ (T q i))).map (algebraMap K L))

include hρ in
/-- Extending the rest generator matrices extends every shuffle operator matrix, in the
mask bases associated to the chosen rest bases. The proof follows
`toMatrixAlgEquiv'_seminormalRep_map`. -/
theorem toMatrix_shuffleRep_map (x : TypeAHeckeAlgebra K q (k + l)) :
    LinearMap.toMatrix (Pi.basis fun _ : ShuffleMask k l => b')
        (Pi.basis fun _ : ShuffleMask k l => b') (shuffleRep k ρ' (map (k + l) h x)) =
      (LinearMap.toMatrix (Pi.basis fun _ : ShuffleMask k l => b)
        (Pi.basis fun _ : ShuffleMask k l => b) (shuffleRep k ρ x)).map (algebraMap K L) := by
  classical
  have hi : algebraMap K L (↑q⁻¹ : K) = (↑q'⁻¹ : L) := by
    simpa only [zpow_neg_one] using Units.map_val_zpow h (-1)
  have heq :
      (((LinearMap.toMatrixAlgEquiv (Pi.basis fun _ : ShuffleMask k l => b')).toAlgHom.comp
        (shuffleRep k ρ')).restrictScalars K).comp (map (k + l) h) =
      (Algebra.ofId K L).mapMatrix.comp
        ((LinearMap.toMatrixAlgEquiv (Pi.basis fun _ : ShuffleMask k l => b)).toAlgHom.comp
          (shuffleRep k ρ)) := by
    apply hom_ext
    intro i
    ext ⟨S, u⟩ ⟨M, v⟩
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, map_T,
      AlgEquiv.toAlgHom_apply, LinearMap.toMatrixAlgEquiv_apply, AlgHom.mapMatrix_apply,
      Matrix.map_apply, Algebra.ofId_apply, Pi.basis_repr,
      Pi.basis_apply]
    by_cases ha : BraidGroup.strand i ∈ S.val <;>
      by_cases hb : BraidGroup.strandSucc i ∈ S.val
    · simp only [shuffleRep_T_apply_of_mem_of_mem _ ha hb, Pi.single_apply]
      split_ifs <;> by_cases huv : u = v <;> simp [huv, h]
    · simp only [shuffleRep_T_apply_of_mem_of_notMem _ ha hb, Pi.single_apply]
      split_ifs <;> by_cases huv : u = v <;> simp [huv, h, hi]
    · simp only [shuffleRep_T_apply_of_notMem_of_mem _ ha hb, Pi.single_apply]
      split_ifs <;> simp [Finsupp.single_apply]
    · rw [shuffleRep_T_apply_of_notMem_of_notMem _ ha hb,
        shuffleRep_T_apply_of_notMem_of_notMem _ ha hb]
      have hr := congrArg (fun A => A u v) (hρ
        ⟨S.restIndex (BraidGroup.strand i),
          ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb⟩)
      simp only [LinearMap.toMatrix_apply, Matrix.map_apply] at hr
      by_cases hMS : M = S
      · subst M; simpa using hr
      · simp [hMS]
  exact DFunLike.congr_fun heq x

end Rings

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {q : Kˣ} {q' : Lˣ} (h : algebraMap K L q = q') {k l : ℕ}

section Field

variable {U V ι : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module L V]
  [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K U) (b' : Module.Basis ι L V)
  (ρ : TypeAHeckeAlgebra K q l →ₐ[K] Module.End K U)
  (ρ' : TypeAHeckeAlgebra L q' l →ₐ[L] Module.End L V)
  (hρ : ∀ i, LinearMap.toMatrix b' b' (ρ' (T q' i)) =
    (LinearMap.toMatrix b b (ρ (T q i))).map (algebraMap K L))

include b b' hρ in
/-- Coefficient field extension preserves the dimension of the image of every shuffle
operator whose rest generator matrices extend in the chosen bases. -/
theorem finrank_range_shuffleRep_map (x : TypeAHeckeAlgebra K q (k + l)) :
    Module.finrank L (LinearMap.range (shuffleRep k ρ' (map (k + l) h x))) =
      Module.finrank K (LinearMap.range (shuffleRep k ρ x)) := by
  classical
  have hm := congrArg Matrix.rank (toMatrix_shuffleRep_map h b b' ρ ρ' hρ x)
  simpa only [Matrix.rank_map, LinearMap.rank_toMatrix] using hm

end Field

include h in
/-- A Young summand in the shuffle of a seminormal shape has the same dimension after
extending the coefficient field. This includes the parameter-one fibre and zero strands. -/
theorem finrank_range_shuffleRep_seminormalCentralIdempotent_map
    (ν : l.Partition) (Λ : (k + l).Partition)
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : K) ^ 2) d ≠ 0) :
    let hn' : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q' : L) ^ 2) d ≠ 0 :=
      fun d hd hdn => by
        simpa only [map_additiveContent, map_pow, h] using
          (map_ne_zero (algebraMap K L)).mpr (hn d hd hdn)
    let hl := fun d hd hdl => hn d hd (hdl.trans (Nat.le_add_left l k))
    let hl' := fun d hd hdl => hn' d hd (hdl.trans (Nat.le_add_left l k))
    Module.finrank L (LinearMap.range
      (shuffleRep k (seminormalBlockRep hl' ν) (seminormalCentralIdempotent hn' Λ))) =
      Module.finrank K (LinearMap.range
        (shuffleRep k (seminormalBlockRep hl ν) (seminormalCentralIdempotent hn Λ))) := by
  classical
  intro hn' hl hl'
  have hρ : ∀ i, LinearMap.toMatrix (Pi.basisFun L _) (Pi.basisFun L _)
        (seminormalBlockRep hl' ν (T q' i)) =
      (LinearMap.toMatrix (Pi.basisFun K _) (Pi.basisFun K _)
        (seminormalBlockRep hl ν (T q i))).map (algebraMap K L) := by
    intro i
    have hm := seminormalPiEquiv_map h hl hl' (T q i) ν
    rw [map_T] at hm
    ext U V
    simpa [LinearMap.toMatrix_apply, Pi.basisFun_apply] using congrArg (fun A => A U V) hm
  have H := finrank_range_shuffleRep_map (k := k) h (Pi.basisFun K _) (Pi.basisFun L _)
    (seminormalBlockRep hl ν) (seminormalBlockRep hl' ν) hρ
    (seminormalCentralIdempotent hn Λ)
  rw [map_seminormalCentralIdempotent h hn hn'] at H
  exact H

end TauCeti.TypeAHeckeAlgebra
