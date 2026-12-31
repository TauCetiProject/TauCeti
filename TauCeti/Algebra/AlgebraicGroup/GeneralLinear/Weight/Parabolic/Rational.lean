/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Subgroup
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Simple
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
import TauCeti.LinearAlgebra.Matrix.Triangular.Centralizer

/-!
# Parabolic subgroups of `GL_{n+1}` over an arbitrary field

Let `k` be a field. Over an algebraically closed field every parabolic subgroup of `GL_{n+1}` is
conjugate to a standard one. This file proves a rational statement over `k` itself: every proper
parabolic `k`-subgroup of `GL_{n+1}` is contained in the conjugate, by an element of `GL_{n+1}(k)`,
of a maximal standard parabolic subgroup.

A closed subgroup is given by its Hopf ideal, and larger ideals cut out smaller subgroups. So
`I ≠ ⊥` says that the subgroup of `I` is proper, and `J ≤ I` says that it is contained in the
subgroup of `J`. The maximal standard parabolic subgroups are those of the labels `{j}ᶜ`, for
`j : Fin n`; the one of `{j}ᶜ` stabilizes the span of the first `j + 1` basis vectors.

## Main results

* `TauCeti.GeneralLinear.exists_eq_smul_id_of_isParabolic`: the standard representation, restricted
  to a parabolic subgroup, has only scalar endomorphisms.
* `TauCeti.GeneralLinear.exists_stabilizerHopfIdeal_le_of_isParabolic`: a proper parabolic subgroup
  stabilizes a subspace of `k^(n+1)` other than `0` and `k^(n+1)`.
* `TauCeti.GeneralLinear.exists_conjugate_standardWeight_compl_singleton_le`: a proper parabolic
  subgroup is contained in a rational conjugate of a maximal standard parabolic subgroup.

## Implementation notes

The stable subspace is not obtained by descent from the algebraic closure `K`, so no separability
is needed. Over `K` the parabolic subgroup is conjugate to a standard one. Hence the restriction of
the standard representation has only scalar endomorphisms, already over `k`. If it were simple, then
by Burnside's argument its matrix coefficients would be linearly independent over `k`, and so over
`K`. But an entry below the diagonal blocks of a proper standard parabolic subgroup vanishes, which
is a linear relation between these coefficients.

## References

* A. Borel, *Linear Algebraic Groups*, second edition, Graduate Texts in Mathematics 126, Springer,
  1991, §20 (rational conjugacy theorems).
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, Chapter 4 (stabilizers of
  subspaces).
-/

public section

open CategoryTheory Module WithConv
open scoped Matrix TensorProduct

namespace TauCeti.GeneralLinear

universe u

section Generic

variable {K : Type u} [Field K] {n : ℕ} {B : Type*} [CommRing B] [Algebra K B]
  {J : Finset (Fin n)} {P : GL (Fin (n + 1)) K} {ρ : coordinateHopfAlgebra K (n + 1) →ₐ[K] B}
  {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) B}

/-- An algebra map carries the commutator of a matrix over `K` with the generic matrix to its
commutator with the image of the generic matrix. -/
private theorem map_commutator_genericMatrix (S : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (ψ : coordinateHopfAlgebra K (n + 1) →ₐ[K] B) :
    (S.map (algebraMap K (coordinateHopfAlgebra K (n + 1))) * genericMatrix K (n + 1) -
        genericMatrix K (n + 1) * S.map (algebraMap K _)).map ψ =
      S.map (algebraMap K B) * (genericMatrix K (n + 1)).map ψ -
        (genericMatrix K (n + 1)).map ψ * S.map (algebraMap K B) := by
  have hS : (S.map (algebraMap K (coordinateHopfAlgebra K (n + 1)))).map ψ =
      S.map (algebraMap K B) := by
    ext i j
    simp
  rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, hS]

/-- Let `Y` be a matrix whose conjugate by `P` is a point of the standard parabolic `P_J`, generic
in the sense that every equation it satisfies holds on `P_J`. A matrix over the base field commuting
with `Y` is scalar, since its conjugate by `P` commutes with the invertible upper triangular
matrices. -/
private theorem exists_eq_smul_one_of_commute_conjugate [Nontrivial Kˣ]
    (hρ : ∀ x, ρ x = 0 → x ∈ weightParabolicDefiningHopfIdeal K (standardWeight J))
    (hY : (genericMatrix K (n + 1)).map ρ =
      P.val.map (algebraMap K B) * Y * P⁻¹.val.map (algebraMap K B))
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hT : T.map (algebraMap K B) * Y = Y * T.map (algebraMap K B)) : ∃ c : K, T = c • 1 := by
  have hPP : P⁻¹.val.map (algebraMap K B) * P.val.map (algebraMap K B) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) K := P.val * T * P⁻¹.val
  have hS : S.map (algebraMap K B) * (genericMatrix K (n + 1)).map ρ =
      (genericMatrix K (n + 1)).map ρ * S.map (algebraMap K B) := by
    simp only [S, hY, Matrix.map_mul]
    generalize P.val.map (algebraMap K B) = p at *
    generalize P⁻¹.val.map (algebraMap K B) = q at *
    calc p * T.map (algebraMap K B) * q * (p * Y * q)
        = p * T.map (algebraMap K B) * (q * p) * Y * q := by noncomm_ring
      _ = p * (T.map (algebraMap K B) * Y) * q := by rw [hPP]; noncomm_ring
      _ = p * Y * (q * p) * T.map (algebraMap K B) * q := by rw [hPP, hT]; noncomm_ring
      _ = _ := by noncomm_ring
  obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_one_of_forall_commute_blockTriangular (T := S)
    fun M hM hMt ↦ by
      let φ := ((pointsMulEquiv (R := K) (A := K) (n + 1)).symm
        (Matrix.GeneralLinearGroup.mk'' M hM)).ofConv
      have hφX : (genericMatrix K (n + 1)).map φ = M := by
        have h := congrArg Units.val ((pointsMulEquiv (R := K) (A := K) (n + 1)).apply_symm_apply
          (Matrix.GeneralLinearGroup.mk'' M hM))
        rwa [pointsMulEquiv_apply, ← map_genericMatrix_eq_coe_pointToGeneralLinear] at h
      have hφ : (weightParabolicDefiningHopfIdeal K (standardWeight J)).toIdeal ≤
          RingHom.ker (φ : coordinateHopfAlgebra K (n + 1) →+* K) :=
        weightParabolicDefiningHopfIdeal_toIdeal_le_ker K _ _ fun i j hij ↦ by
          rw [← genericMatrix_apply]
          exact (congrFun₂ hφX i j).trans
            (hMt ((standardWeight_antitone J).reflect_lt hij))
      refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
      have h0 := hρ _ ((congrFun₂ (map_commutator_genericMatrix S ρ) i j).trans
        (congrFun₂ (sub_eq_zero.mpr hS) i j))
      have h1 := (congrFun₂ (map_commutator_genericMatrix S φ) i j).symm.trans
        (RingHom.mem_ker.mp (hφ h0))
      rw [hφX] at h1
      simpa using h1
  refine ⟨c, ?_⟩
  have : T = P⁻¹.val * S * P.val := by simp [S, mul_assoc]
  rw [this, hc]
  simp

/-- Let `Y` be a matrix whose conjugate by `P` is a point of a proper standard parabolic. The
entries of `Y` satisfy a linear relation, because the lower left entry of the conjugate
vanishes. -/
private theorem not_linearIndependent_of_conjugate
    (hρ : ∀ x ∈ weightParabolicDefiningHopfIdeal K (standardWeight J), ρ x = 0)
    (hY : (genericMatrix K (n + 1)).map ρ =
      P.val.map (algebraMap K B) * Y * P⁻¹.val.map (algebraMap K B))
    (hJ : J ≠ Finset.univ) : ¬ LinearIndependent K (Function.uncurry Y) := by
  intro hli
  obtain ⟨a, ha⟩ : ∃ a, a ∉ J := by simpa [Finset.eq_univ_iff_forall] using hJ
  have h0 : ρ (genericMatrix K (n + 1) (Fin.last n) 0) = 0 := by
    refine hρ _ ?_
    rw [genericMatrix_apply, ← HopfIdeal.mem_toIdeal, weightParabolicDefiningHopfIdeal_toIdeal]
    exact Ideal.subset_span (X_mem_weightParabolicRelationSet K _
      ((standardWeight_lt_iff J _ _).mpr ⟨a, by simp, by simp, ha⟩))
  have h1 := congrFun₂ hY (Fin.last n) 0
  rw [Matrix.map_apply, h0] at h1
  rw [Fintype.linearIndependent_iff] at hli
  have h2 := hli (fun p ↦ P.val (Fin.last n) p.1 * P⁻¹.val p.2 0) (by
    rw [Fintype.sum_prod_type, h1, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.map_apply, Function.uncurry, Algebra.smul_def, map_mul]
    ring)
  have hrow : ∃ a, P.val (Fin.last n) a ≠ 0 := by
    by_contra! h
    simpa [Matrix.mul_apply, h] using congrFun₂ P.mul_inv (Fin.last n) (Fin.last n)
  have hcol : ∃ b, P⁻¹.val b 0 ≠ 0 := by
    by_contra! h
    have h1 := congrFun₂ P.mul_inv 0 0
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ ↦ by rw [h b, mul_zero]] at h1
    exact zero_ne_one h1
  obtain ⟨a, ha⟩ := hrow
  obtain ⟨b, hb⟩ := hcol
  exact mul_ne_zero ha hb (h2 (a, b))

end Generic

variable {k : Type u} [Field k] {n : ℕ}

/-- Over the algebraic closure, a parabolic subgroup `I` of `GL_{n+1}` becomes a conjugate of a
standard parabolic `P_J`. In coordinates: a conjugate of the generic matrix of the subgroup is a
generic point of `P_J`. The label `J` is full only when the subgroup is the whole group. -/
private theorem exists_algHom_of_isParabolic {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) :
    ∃ (J : Finset (Fin n)) (P : GL (Fin (n + 1)) (AlgebraicClosure k))
      (ρ : coordinateHopfAlgebra (AlgebraicClosure k) (n + 1) →ₐ[AlgebraicClosure k]
        AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I),
      (∀ x, ρ x = 0 ↔
        x ∈ weightParabolicDefiningHopfIdeal (AlgebraicClosure k) (standardWeight J)) ∧
      (J = Finset.univ → I = ⊥) ∧
      (genericMatrix (AlgebraicClosure k) (n + 1)).map ρ =
        P.val.map (algebraMap _ _) *
          ((genericMatrix k (n + 1)).map
            (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom).map
              (Algebra.TensorProduct.includeRight :
                _ →ₐ[k] AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient _ I) *
          P⁻¹.val.map (algebraMap _ _) := by
  let K := AlgebraicClosure k
  let e : FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K (n + 1)) ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := K) (.of k (coordinateHopfAlgebra k (n + 1))) :=
    ObjectProperty.isoMk _ (coordinateHopfAlgebraBaseChangeIso k K (n + 1)).symm
  obtain ⟨J, g, hg⟩ := (isParabolicOverAlgClosed_iff_exists_conjugate_standardWeight_eq _).mp
    (((HopfIdeal.isParabolic_iff_isParabolicOverAlgClosed_baseChange k _ I).mp hI).comapOfIso e)
  obtain ⟨P, rfl⟩ := (pointsMulEquiv (R := K) (A := K) (n + 1)).symm.surjective g
  let π : coordinateHopfAlgebra K (n + 1) →ₐ[K]
      K ⊗[k] CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I :=
    ((coordinateHopfAlgebraBaseChangeIso k K (n + 1)).inv ≫
      CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient _ I)).hom.toAlgHom
  -- Evaluation of the composite defining `π`.
  have hπ_apply (x : coordinateHopfAlgebra K (n + 1)) : π x =
      (CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient _ I)).hom
        ((coordinateHopfAlgebraBaseChangeIso k K (n + 1)).inv.hom x) := rfl
  have hπ (x : coordinateHopfAlgebra K (n + 1)) : π x = 0 ↔
      x ∈ (weightParabolicDefiningHopfIdeal K (standardWeight J)).conjugate
        ((pointsMulEquiv (R := K) (A := K) (n + 1)).symm P) := by
    rw [hπ_apply, hg, HopfIdeal.mem_comapOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff]
    -- The underlying map of `e.inv` is that of the inverse base-change isomorphism.
    exact Iff.rfl
  have hX : (genericMatrix K (n + 1)).map π = ((genericMatrix k (n + 1)).map
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom).map
        (Algebra.TensorProduct.includeRight : _ →ₐ[k] K ⊗[k] CommHopfAlgCat.quotient _ I) := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hπ_apply,
      Algebra.TensorProduct.includeRight_apply, ← CommHopfAlgCat.baseChangeMap_apply_tmul,
      genericMatrix_apply, genericMatrix_apply, ← coordinateHopfAlgebraBaseChangeIso_inv_hom_X]
  refine ⟨J, P⁻¹, π.comp (HopfAlgebra.pointConjugationAlgHom
    ((pointsMulEquiv (R := K) (A := K) (n + 1)).symm P⁻¹)), fun x ↦ ?_, ?_, ?_⟩
  · rw [AlgHom.comp_apply, hπ, map_inv, ← HopfIdeal.mem_conjugate,
      HopfIdeal.conjugate_inv_conjugate]
  · rintro rfl
    refine le_bot_iff.mp fun x hx ↦ ?_
    let y := (coordinateHopfAlgebraBaseChangeIso k K (n + 1)).hom.hom (1 ⊗ₜ[k] x)
    have hinv : (coordinateHopfAlgebraBaseChangeIso k K (n + 1)).inv.hom y = 1 ⊗ₜ[k] x :=
      Iso.hom_inv_id_apply (coordinateHopfAlgebraBaseChangeIso k K (n + 1)) _
    have hy : π y = 0 := by
      have hmem := CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal (K := K) hx
      rw [CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, ← hinv] at hmem
      rwa [hπ_apply]
    rw [hπ, weightParabolicDefiningHopfIdeal_standardWeight_univ, HopfIdeal.conjugate_bot,
      HopfIdeal.mem_bot] at hy
    rw [hy, map_zero] at hinv
    exact HopfIdeal.mem_bot.mpr (Algebra.TensorProduct.includeRight_injective (B := _)
      (algebraMap k K).injective (hinv.symm.trans (map_zero _).symm))
  · rw [map_genericMatrix_comp_pointConjugationAlgHom, hX]
    rfl

/-- The endomorphisms of the standard representation, restricted to a parabolic subgroup of
`GL_{n+1}` over any field, are the scalars. -/
theorem exists_eq_smul_id_of_isParabolic {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) :
    let _ := corestrictStandardComodule k (n + 1)
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom
    ∀ f : Comodule.Hom k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I)
        (Fin (n + 1) → k) (Fin (n + 1) → k), ∃ c : k, f = c • Comodule.Hom.id k _ _ := by
  intro _ f
  let K := AlgebraicClosure k
  obtain ⟨J, P, ρ, hρ, -, hρX⟩ := exists_algHom_of_isParabolic hI
  let b := Pi.basisFun k (Fin (n + 1))
  let T := LinearMap.toMatrix b b f.toLinearMap
  have hT := (b.map_coact_iff_coefficientMatrix b f.toLinearMap).mp f.map_coact
  rw [coefficientMatrix_basisFun_corestrictStandardComodule] at hT
  have hTK := congrArg (fun M ↦ M.map (Algebra.TensorProduct.includeRight :
    _ →ₐ[k] K ⊗[k] CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I)) hT.symm
  have hTm : (T.map (algebraMap k _)).map (Algebra.TensorProduct.includeRight :
        _ →ₐ[k] K ⊗[k] CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I) =
      (T.map (algebraMap k K)).map (algebraMap K _) := by
    ext i j
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  rw [Matrix.map_mul, Matrix.map_mul, hTm] at hTK
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_conjugate (fun x ↦ (hρ x).mp) hρX hTK
  have hTc : T = T 0 0 • 1 := by
    have h0 := congrFun₂ hc 0 0
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
    refine Matrix.map_injective (algebraMap k K).injective (hc.trans ?_)
    ext i j
    simp [← h0, Matrix.one_apply, apply_ite (algebraMap k K)]
  refine ⟨T 0 0, Comodule.Hom.toLinearMap_injective ((LinearMap.toMatrix b b).injective ?_)⟩
  refine hTc.trans ?_
  ext i j
  simp [b, Matrix.one_apply, Pi.single_apply]

/-- **A proper parabolic subgroup of `GL_{n+1}` is reducible over the base field.** Over any field
`k`, a proper parabolic subgroup of `GL_{n+1}` stabilizes a subspace of `k^(n+1)` which is defined
over `k` and is neither `0` nor `k^(n+1)`. -/
theorem exists_stabilizerHopfIdeal_le_of_isParabolic
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) (hne : I ≠ ⊥) :
    let _ := standardComodule k (n + 1)
    ∃ W : Submodule k (Fin (n + 1) → k), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      W.stabilizerHopfIdeal (coordinateHopfAlgebra k (n + 1)) ≤ I := by
  intro _
  by_contra! h
  let _ := corestrictStandardComodule k (n + 1)
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom
  -- Otherwise the standard representation of the parabolic is simple, with scalar endomorphisms,
  -- so its matrix coefficients are linearly independent.
  have := (Comodule.isSimpleOrder_corestrict_mkQuotient_iff (M := Fin (n + 1) → k) I).mpr
    fun W hW ↦ or_iff_not_imp_left.mpr fun h0 ↦ by_contra fun h1 ↦ h W h0 h1 hW
  have hli := Comodule.linearIndependent_coefficientMatrix_of_forall_exists_eq_smul_id
    (exists_eq_smul_id_of_isParabolic hI) (Pi.basisFun k (Fin (n + 1)))
  rw [coefficientMatrix_basisFun_corestrictStandardComodule] at hli
  obtain ⟨J, P, ρ, hρ, hJ, hρX⟩ := exists_algHom_of_isParabolic hI
  exact not_linearIndependent_of_conjugate (fun x ↦ (hρ x).mpr) hρX (mt hJ hne)
    (Module.Flat.linearIndependent_one_tmul (S := AlgebraicClosure k) hli)

/-- **A proper parabolic subgroup of `GL_{n+1}` is contained in a rational conjugate of a maximal
standard parabolic subgroup**, over any field `k`. In terms of Hopf ideals, a conjugate of the ideal
of a maximal standard parabolic subgroup by a `k`-point lies below the ideal `I` of the given
subgroup. -/
theorem exists_conjugate_standardWeight_compl_singleton_le
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) (hne : I ≠ ⊥) :
    ∃ (j : Fin n) (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)),
      (weightParabolicDefiningHopfIdeal k (standardWeight ({j}ᶜ : Finset (Fin n)))).conjugate g ≤
        I := by
  let _ := standardComodule k (n + 1)
  obtain ⟨W, hbot, htop, hW⟩ := exists_stabilizerHopfIdeal_le_of_isParabolic hI hne
  have h0 : 0 < finrank k W := Submodule.one_le_finrank_iff.mpr hbot
  have h1 : finrank k W < n + 1 := by
    simpa using Submodule.finrank_lt htop
  let j : Fin n := ⟨finrank k W - 1, by omega⟩
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.exists_smul_eq_of_finrank_eq
    (W := (Pi.basisFun k (Fin (n + 1))).flag j.succ.castSucc) (W' := W) (by
      rw [Basis.finrank_flag]
      simp [j]
      omega)
  refine ⟨j, (pointsMulEquiv (R := k) (A := k) (n + 1)).symm g, ?_⟩
  rw [weightParabolicDefiningHopfIdeal_standardWeight_compl_singleton,
    ← Submodule.stabilizerHopfIdeal_map_basePointsRepresentation]
  have hgW : ((Pi.basisFun k (Fin (n + 1))).flag j.succ.castSucc).map
      (Comodule.basePointsRepresentation (H := coordinateHopfAlgebra k (n + 1)) (Fin (n + 1) → k)
        ((pointsMulEquiv (R := k) (A := k) (n + 1)).symm g)) = W := by
    rw [← hg, ← Matrix.GeneralLinearGroup.toLin_smul_submodule]
    ext v
    simp only [Submodule.mem_map, Units.smul_def, Submodule.mem_smul_pointwise_iff_exists,
      Module.End.smul_def, Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply,
      basePointsRepresentation_eq_mulVec, ← pointsMulEquiv_apply, MulEquiv.apply_symm_apply]
  rwa [hgW]

end TauCeti.GeneralLinear
