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
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Conjugation
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Matrix.Triangular.Centralizer
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.BaseChange.StableFlag
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Parabolic subgroups of `GL_{n+1}` over an arbitrary field

Let `k` be a field. Over an algebraically closed field every parabolic subgroup of `GL_{n+1}` is
conjugate to a standard one. This file proves the same statement over `k` itself: every parabolic
`k`-subgroup of `GL_{n+1}` is the conjugate of a standard parabolic subgroup by an element of
`GL_{n+1}(k)`. In particular, a proper one is contained in such a conjugate of a maximal standard
parabolic subgroup.

A closed subgroup is given by its Hopf ideal, and larger ideals cut out smaller subgroups. So
`I ≠ ⊥` says that the subgroup of `I` is proper, and `J ≤ I` says that it is contained in the
subgroup of `J`. The maximal standard parabolic subgroups are those of the labels `{j}ᶜ`, for
`j : Fin n`; the one of `{j}ᶜ` stabilizes the span of the first `j + 1` basis vectors.

## Main results

* `TauCeti.GeneralLinear.exists_eq_smul_id_of_isParabolic`: the standard representation, restricted
  to a parabolic subgroup, has only scalar endomorphisms.
* `TauCeti.GeneralLinear.exists_conjugate_standardWeight_eq_of_isParabolic`: a parabolic subgroup is
  a rational conjugate of a standard parabolic subgroup.
* `TauCeti.GeneralLinear.exists_conjugate_standardWeight_compl_singleton_le`: a proper parabolic
  subgroup is contained in a rational conjugate of a maximal standard parabolic subgroup.
* `TauCeti.GeneralLinear.exists_stabilizerHopfIdeal_le_of_isParabolic`: a proper parabolic subgroup
  stabilizes a subspace of `k^(n+1)` other than `0` and `k^(n+1)`.

## Implementation notes

Let `K` be an algebraic closure of `k`. Over `K` the parabolic subgroup `P` is conjugate to a
standard one, so it is the stabilizer of a partial flag of `K^(n+1)`. The descent of this flag to
`k` does not use Galois theory, because `K` need not be separable over `k`. Instead, the group
`P(K)` contains all the invertible matrices that are upper triangular for a suitable basis, and its
elements are `K`-linear combinations of the actions of functionals on the coordinate algebra of `P`,
which are defined over `k`. By `Subrepresentation.exists_basis_forall_flag_baseChange_eq`, the
stable terms of the flag of such a basis are then terms of the flag of a basis over `k`. The two
closed subgroups over `k` have the same `K`-points, and they are equal because they are smooth.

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

/-- Let `Y` be a matrix whose conjugate by `P` is a point of the standard parabolic `P_J`, generic
in the sense that every equation it satisfies holds on `P_J`. A matrix over the base field commuting
with `Y` is scalar, since its conjugate by `P` commutes with the invertible upper triangular
matrices. -/
private theorem exists_eq_smul_one_of_commute_conjugate [Nontrivial Kˣ]
    (hρ : ∀ x, ρ x = 0 → x ∈ weightParabolicDefiningHopfIdeal K (standardWeight J))
    (hY : (genericMatrix K (n + 1)).map ρ =
      Matrix.GeneralLinearGroup.innerAut (Matrix.GeneralLinearGroup.map (algebraMap K B) P) Y)
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hT : Commute (T.map (algebraMap K B)) Y) :
    ∃ c : K, T = c • 1 := by
  -- The points of the centralizer of the conjugate of `T` include `ρ`, hence all points of `P_J`.
  have hS := (centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix
    (Matrix.GeneralLinearGroup.innerAut P T) ρ).mpr (by
      rw [hY, Matrix.GeneralLinearGroup.map_innerAut_apply]
      exact hT.map _)
  obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_one_of_forall_commute_blockTriangular
    (T := Matrix.GeneralLinearGroup.innerAut P T) fun M hM hMt ↦ by
      let φ := (generalLinearToPoint (R := K) (n + 1) (Matrix.GeneralLinearGroup.mk'' M hM)).ofConv
      have hφX : (genericMatrix K (n + 1)).map φ = M :=
        map_genericMatrix_generalLinearToPoint (n + 1) (Matrix.GeneralLinearGroup.mk'' M hM)
      have hφ : (weightParabolicDefiningHopfIdeal K (standardWeight J)).toIdeal ≤
          RingHom.ker (φ : coordinateHopfAlgebra K (n + 1) →+* K) :=
        weightParabolicDefiningHopfIdeal_toIdeal_le_ker K _ _ fun i j hij ↦ by
          rw [← genericMatrix_apply]
          exact (congrFun₂ hφX i j).trans
            (hMt ((standardWeight_antitone J).reflect_lt hij))
      have h := (centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix _ φ).mp fun x hx ↦
        hφ (HopfIdeal.mem_toIdeal.mpr (hρ x (RingHom.mem_ker.mp (hS hx))))
      rwa [hφX, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
  refine ⟨c, (Matrix.GeneralLinearGroup.innerAut P).injective ?_⟩
  rw [hc, map_smul, map_one]

end Generic

section Operators

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ} (P : GL (Fin n) K)

/-- The basis of `K ⊗[k] kⁿ` for which the coordinates of `x` are the entries of `P x`. Its vectors
are the columns of `P⁻¹`. -/
private noncomputable def coordBasis : Basis (Fin n) K (K ⊗[k] (Fin n → k)) :=
  .ofEquivFun ((TensorProduct.piScalarRight k K K (Fin n)).trans
    (LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin P)))

private theorem coordBasis_repr (x : K ⊗[k] (Fin n → k)) (i : Fin n) :
    (coordBasis P).repr x i = (P.val *ᵥ TensorProduct.piScalarRight k K K (Fin n) x) i := by
  rw [← Basis.equivFun_apply, coordBasis, Basis.equivFun_ofEquivFun]
  -- The linear equivalence given by `P` is by definition multiplication by `P`.
  rfl

private theorem piScalarRight_coordBasis (i j : Fin n) :
    TensorProduct.piScalarRight k K K (Fin n) (coordBasis P j) i = P⁻¹.val i j := by
  have h : P.val *ᵥ TensorProduct.piScalarRight k K K (Fin n) (coordBasis P j) = Pi.single j 1 := by
    ext i
    rw [← coordBasis_repr, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  have h' := congrArg (P⁻¹.val *ᵥ ·) h
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
    Matrix.mulVec_single_one] at h'
  exact congrFun h' i

/-- The coordinates of a vector of `K ⊗[k] kⁿ` for the base change of a basis `c` of `kⁿ` are
obtained by multiplication with the matrix of `c`. -/
private theorem baseChange_repr_eq_mulVec (c : Basis (Fin n) k (Fin n → k)) (x : K ⊗[k] (Fin n → k))
    (i : Fin n) : (c.baseChange K).repr x i = ((c.toMatrix (Pi.basisFun k (Fin n))).map
      (algebraMap k K) *ᵥ TensorProduct.piScalarRight k K K (Fin n) x) i := by
  refine congrFun (LinearMap.congr_fun (f := (c.baseChange K).equivFun.toLinearMap)
    (g := Matrix.mulVecLin _ ∘ₗ (TensorProduct.piScalarRight k K K (Fin n)).toLinearMap)
    (((Pi.basisFun k (Fin n)).baseChange K).ext fun j ↦ ?_) x) i
  ext i
  simp [Basis.toMatrix_apply, TensorProduct.piScalarRight_apply, Matrix.mulVec, dotProduct,
    TensorProduct.piScalarRightHom_tmul, Pi.single_apply, Algebra.smul_def]

/-- In the coordinates of `coordBasis P`, an operator with matrix `M` has matrix `P M P⁻¹`. -/
private theorem coordBasis_repr_eq_mulVec {T : End K (K ⊗[k] (Fin n → k))}
    {M : Matrix (Fin n) (Fin n) K}
    (hT : ∀ x, TensorProduct.piScalarRight k K K (Fin n) (T x) =
      M *ᵥ TensorProduct.piScalarRight k K K (Fin n) x) (x : K ⊗[k] (Fin n → k)) (i : Fin n) :
    (coordBasis P).repr (T x) i =
      ((P.val * M * P⁻¹.val) *ᵥ fun j ↦ (coordBasis P).repr x j) i := by
  simp only [coordBasis_repr, hT, Matrix.mulVec_mulVec]
  rw [mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- A functional on a closed subgroup of `GLₙ` acts on `K ⊗[k] kⁿ` by its values at the generic
matrix. -/
private theorem piScalarRight_convolutionAction {H : Type*} [CommRing H] [HopfAlgebra k H]
    (f : coordinateHopfAlgebra k n →ₐc[k] H) (l : WithConv (H →ₗ[k] k)) (x : K ⊗[k] (Fin n → k)) :
    letI := corestrictStandardComodule k n f
    TensorProduct.piScalarRight k K K (Fin n)
        ((Comodule.convolutionAction (R := k) (C := H) (M := Fin n → k) l).baseChange K x) =
      ((genericMatrix k n).map f).map (fun y ↦ algebraMap k K (l.ofConv y)) *ᵥ
        TensorProduct.piScalarRight k K K (Fin n) x := by
  let _ := corestrictStandardComodule k n f
  refine LinearMap.congr_fun (f := (TensorProduct.piScalarRight k K K (Fin n)).toLinearMap ∘ₗ
    (Comodule.convolutionAction (R := k) (C := H) (M := Fin n → k) l).baseChange K)
    (g := (Matrix.mulVecLin _) ∘ₗ (TensorProduct.piScalarRight k K K (Fin n)).toLinearMap)
    (((Pi.basisFun k (Fin n)).baseChange K).ext fun j ↦ ?_) x
  have h : Comodule.convolutionAction (R := k) (C := H) (M := Fin n → k) l (Pi.single j 1) =
      fun i ↦ l.ofConv (f (genericMatrix k n i j)) := by
    rw [Comodule.convolutionAction_apply, corestrictStandardComodule_coact_single, map_sum]
    ext i
    simp [LinearMap.tensorComponent_tmul, Finset.sum_apply, Pi.single_apply]
  ext i
  simp only [LinearMap.comp_apply, Basis.baseChange_apply, LinearMap.baseChange_tmul,
    Pi.basisFun_apply, h]
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, Pi.single_apply,
    Algebra.smul_def, Matrix.mulVec, dotProduct]

/-- If every invertible matrix that is upper triangular after conjugation by `P` is the matrix of a
`K`-point of a closed subgroup, then the operators that are upper triangular for the basis
`coordBasis P` are `K`-linear combinations of the actions of functionals. -/
private theorem smulRight_mem_range_asAlgebraHom [Infinite K] {H : Type*} [CommRing H]
    [HopfAlgebra k H] (f : coordinateHopfAlgebra k n →ₐc[k] H)
    (h : ∀ T : GL (Fin n) K, (P * T * P⁻¹).val.BlockTriangular id →
      ∃ φ : H →ₐ[k] K, pointToGeneralLinear n (toConv (φ.comp f.toAlgHom)) = T)
    {i j : Fin n} (hij : j ≤ i) :
    letI := corestrictStandardComodule k n f
    ((coordBasis P).coord i).smulRight (coordBasis P j) ∈
      (Representation.baseChange K (MonoidHom.ofClass (Comodule.convolutionAction (R := k)
        (C := H) (M := Fin n → k)) : Representation k _ _)).asAlgebraHom.range := by
  let _ := corestrictStandardComodule k n f
  -- `1 + c E` is invertible for a suitable scalar `c ≠ 0`
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset K)
  have hc0 : c ≠ 0 := fun h ↦ hc (by simp [h])
  have hc1 : 1 + c ≠ 0 := fun h ↦ hc (by simp [eq_neg_of_add_eq_zero_right h])
  let N : Matrix (Fin n) (Fin n) K := 1 + c • Matrix.single j i 1
  have hN : N.BlockTriangular id := Matrix.blockTriangular_one.add
    ((Matrix.blockTriangular_single hij 1).smul c)
  have hdet : N.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hN, Finset.prod_ne_zero_iff]
    intro l _
    by_cases hl : j = l ∧ i = l
    · simpa [N, Matrix.single_apply, hl] using hc1
    · simp [N, hl]
  let T : GL (Fin n) K := P⁻¹ * Matrix.GeneralLinearGroup.mkOfDetNeZero N hdet * P
  have hT : P * T * P⁻¹ = Matrix.GeneralLinearGroup.mkOfDetNeZero N hdet := by
    simp [T, mul_assoc]
  obtain ⟨φ, hφ⟩ := h T (by rw [hT]; exact hN)
  have hact (x : K ⊗[k] (Fin n → k)) : Comodule.endOfPoint (Fin n → k) φ x =
      x + c • ((coordBasis P).coord i).smulRight (coordBasis P j) x := by
    refine (coordBasis P).ext_elem fun l ↦ ?_
    have hφx (x : K ⊗[k] (Fin n → k)) :
        TensorProduct.piScalarRight k K K (Fin n) (Comodule.endOfPoint (Fin n → k) φ x) =
          T.val *ᵥ TensorProduct.piScalarRight k K K (Fin n) x :=
      hφ ▸ piScalarRight_endOfPoint_corestrictStandardComodule k n f φ x
    rw [coordBasis_repr_eq_mulVec P hφx, ← Units.val_mul, ← Units.val_mul, hT]
    have hNv (y : Fin n → K) : N *ᵥ y = y + c • Pi.single j (y i) := by
      ext l
      simp [N, Matrix.add_mulVec, Matrix.single_mulVec, Function.update_apply, Pi.single_apply]
    refine (congrFun (hNv _) l).trans ?_
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hmem := Comodule.endOfPoint_mem_span_range_convolutionAction (M := Fin n → k) K φ
  have hE : ((coordBasis P).coord i).smulRight (coordBasis P j) =
      c⁻¹ • (Comodule.endOfPoint (Fin n → k) φ - 1) := LinearMap.ext fun x ↦ by
    rw [LinearMap.smul_apply, LinearMap.sub_apply, hact, one_apply_eq_self, add_sub_cancel_left,
      inv_smul_smul₀ hc0]
  rw [hE]
  refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (?_ : Comodule.endOfPoint (Fin n → k) φ ∈ _)
    (Subalgebra.one_mem _)) _
  rw [← Subalgebra.mem_toSubmodule, Representation.toSubmodule_range_asAlgebraHom]
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨l, rfl⟩
  exact ⟨l, Representation.baseChange_apply ..⟩

end Operators

variable {k : Type u} [Field k] {n : ℕ}

/-- Over the algebraic closure, a parabolic subgroup `I` of `GL_{n+1}` becomes a conjugate of a
standard parabolic `P_J`. In coordinates: a conjugate of the generic matrix of the subgroup is a
generic point of `P_J`, which generates the coordinate algebra of the subgroup. -/
private theorem exists_algHom_of_isParabolic {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) :
    ∃ (J : Finset (Fin n)) (P : GL (Fin (n + 1)) (AlgebraicClosure k))
      (ρ : coordinateHopfAlgebra (AlgebraicClosure k) (n + 1) →ₐ[AlgebraicClosure k]
        AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I),
      (∀ x, ρ x = 0 ↔
        x ∈ weightParabolicDefiningHopfIdeal (AlgebraicClosure k) (standardWeight J)) ∧
      Function.Surjective ρ ∧
      (genericMatrix (AlgebraicClosure k) (n + 1)).map ρ =
        Matrix.GeneralLinearGroup.innerAut (Matrix.GeneralLinearGroup.map (algebraMap _ _) P)
          (((genericMatrix k (n + 1)).map
            (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom).map
              (Algebra.TensorProduct.includeRight :
                _ →ₐ[k] AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient _ I)) := by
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
        ((coordinateHopfAlgebraBaseChangeIso k K (n + 1)).inv.hom x) := by
    simp only [π, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, AlgHom.comp_apply,
      BialgHom.coe_toAlgHom]
  have hπ (x : coordinateHopfAlgebra K (n + 1)) : π x = 0 ↔
      x ∈ (weightParabolicDefiningHopfIdeal K (standardWeight J)).conjugate
        ((pointsMulEquiv (R := K) (A := K) (n + 1)).symm P) := by
    have he : FiniteTypeCommHopfAlgCat.toBialgHom e.hom =
        (coordinateHopfAlgebraBaseChangeIso k K (n + 1)).inv.hom := by
      simp [e, FiniteTypeCommHopfAlgCat.toBialgHom]
    rw [hπ_apply, hg, HopfIdeal.mem_comapOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff,
      he]
  have hX : (genericMatrix K (n + 1)).map π = ((genericMatrix k (n + 1)).map
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom).map
        (Algebra.TensorProduct.includeRight : _ →ₐ[k] K ⊗[k] CommHopfAlgCat.quotient _ I) := by
    ext i j
    simp only [Matrix.map_apply, hπ_apply, genericMatrix_apply,
      Algebra.TensorProduct.includeRight_apply]
    rw [coordinateHopfAlgebraBaseChangeIso_inv_hom_X, CommHopfAlgCat.baseChangeMap_apply_tmul]
  refine ⟨J, P⁻¹, π.comp (HopfAlgebra.pointConjugationAlgHom
    ((pointsMulEquiv (R := K) (A := K) (n + 1)).symm P⁻¹)), fun x ↦ ?_, ?_, ?_⟩
  · rw [AlgHom.comp_apply, hπ, map_inv, ← HopfIdeal.mem_conjugate,
      HopfIdeal.conjugate_inv_conjugate]
  · rw [AlgHom.coe_comp, ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
    refine .comp (fun y ↦ ?_) (HopfAlgebra.pointConjugationBialgEquiv _).surjective
    obtain ⟨y, rfl⟩ := CommHopfAlgCat.baseChangeMap_surjective (K := K)
      (CommHopfAlgCat.mkQuotient _ I) (CommHopfAlgCat.mkQuotient_surjective _ I) y
    exact ⟨(coordinateHopfAlgebraBaseChangeIso k K (n + 1)).hom.hom y, by
      rw [hπ_apply]; simp⟩
  · rw [map_genericMatrix_comp_pointConjugationAlgHom, hX,
      Matrix.GeneralLinearGroup.innerAut_apply]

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

/-- Over the algebraic closure `K`, conjugation by a matrix `P` carries a parabolic subgroup `I` of
`GL_{n+1}` onto a standard parabolic `P_J`: if the conjugate of an invertible matrix by `P` is block
upper triangular, then the matrix is a `K`-point of `I`. Conversely the conjugate by `P` of the
generic matrix of `I` is block upper triangular, and so are its values at all linear
functionals. -/
private theorem exists_forall_exists_point_of_isParabolic
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) :
    ∃ (J : Finset (Fin n)) (P : GL (Fin (n + 1)) (AlgebraicClosure k)),
      (∀ T : GL (Fin (n + 1)) (AlgebraicClosure k),
        P * T * P⁻¹ ∈ weightParabolicPoints k (standardWeight J) (AlgebraicClosure k) →
          ∃ φ : CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I →ₐ[k]
              AlgebraicClosure k,
            pointToGeneralLinear (n + 1)
              (toConv (φ.comp (CommHopfAlgCat.mkQuotient _ I).hom.toAlgHom)) = T) ∧
      ∀ (ψ : CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I →ₗ[k] AlgebraicClosure k)
        (i j : Fin (n + 1)), standardWeight J i < standardWeight J j →
          (P.val * ((genericMatrix k (n + 1)).map (CommHopfAlgCat.mkQuotient _ I).hom).map ψ *
            P⁻¹.val) i j = 0 := by
  obtain ⟨J, P, ρ, hρ, hρs, hX⟩ := exists_algHom_of_isParabolic hI
  let π := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom
  -- the values of the conjugated generic matrix at a functional
  have hψ (ψ : AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I
      →ₗ[AlgebraicClosure k] AlgebraicClosure k) (i j : Fin (n + 1)) :
      ψ (ρ (genericMatrix _ (n + 1) i j)) = (P.val * ((genericMatrix k (n + 1)).map π).map
        (fun x ↦ ψ (1 ⊗ₜ x)) * P⁻¹.val) i j := by
    have h := congrArg ψ (congrFun₂ hX i j)
    rw [Matrix.GeneralLinearGroup.innerAut_apply, ← map_inv] at h
    refine h.trans ?_
    simp only [Matrix.mul_apply, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      Algebra.TensorProduct.includeRight_apply, ← Algebra.smul_def, map_sum, map_smul,
      smul_eq_mul, mul_comm, π]
  refine ⟨J, P, fun T hT ↦ ?_, fun ψ i j hij ↦ ?_⟩
  · -- the point of `P_J` with matrix `P T P⁻¹` factors through `ρ`
    let t := (generalLinearToPoint (R := AlgebraicClosure k) (n + 1) (P * T * P⁻¹)).ofConv
    have ht (x) (hx : ρ x = 0) : t x = 0 := by
      refine weightParabolicDefiningHopfIdeal_toIdeal_le_ker _ _
        (t : coordinateHopfAlgebra (AlgebraicClosure k) (n + 1) →+* AlgebraicClosure k)
        (fun i j hij ↦ ?_)
        (HopfIdeal.mem_toIdeal.mpr ((hρ x).mp hx))
      rw [← genericMatrix_apply]
      exact (congrFun₂ (map_genericMatrix_generalLinearToPoint (n + 1) _) i j).trans
        ((mem_weightParabolicPoints_iff k _ _).mp hT i j hij)
    obtain ⟨τ, hτ⟩ : ∃ τ : AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient _ I
        →ₐ[AlgebraicClosure k] AlgebraicClosure k, ∀ x, τ (ρ x) = t x :=
      ⟨AlgHom.liftOfSurjective ρ hρs t fun x hx ↦ ht x hx, fun x ↦
        AlgHom.liftOfSurjective_apply ..⟩
    refine ⟨(τ.restrictScalars k).comp Algebra.TensorProduct.includeRight, ?_⟩
    have h : P.val * (pointToGeneralLinear (n + 1) (toConv
        (((τ.restrictScalars k).comp Algebra.TensorProduct.includeRight).comp π.toAlgHom))).val *
          P⁻¹.val = (P * T * P⁻¹).val := by
      ext i j
      rw [← map_genericMatrix_generalLinearToPoint (R := AlgebraicClosure k) (n + 1) (P * T * P⁻¹),
        Matrix.map_apply]
      refine Eq.trans ?_ (hτ _)
      refine Eq.trans ?_ (hψ τ.toLinearMap i j).symm
      rw [← map_genericMatrix_eq_coe_pointToGeneralLinear, Matrix.map_map]
      -- The entries of both matrices are values of the same composite of algebra maps.
      rfl
    exact mul_left_cancel (mul_right_cancel (Units.ext h))
  · have h := hψ (ψ.liftBaseChange _) i j
    simp only [LinearMap.liftBaseChange_tmul, one_smul] at h
    refine h.symm.trans ?_
    rw [(hρ _).mpr, map_zero]
    rw [genericMatrix_apply, ← HopfIdeal.mem_toIdeal, weightParabolicDefiningHopfIdeal_toIdeal]
    exact Ideal.subset_span (X_mem_weightParabolicRelationSet _ _ hij)

/-- The conjugating matrix `P` of `exists_forall_exists_point_of_isParabolic` can be replaced by a
matrix `Q` over the base field: the flag in `K^(n+1)` that is stable under the parabolic subgroup is
defined over `k`. -/
private theorem exists_map_mul_inv_mem_weightParabolicPoints
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))} {J : Finset (Fin n)}
    {P : GL (Fin (n + 1)) (AlgebraicClosure k)}
    (hpoint : ∀ T : GL (Fin (n + 1)) (AlgebraicClosure k),
      P * T * P⁻¹ ∈ weightParabolicPoints k (standardWeight J) (AlgebraicClosure k) →
        ∃ φ : CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I →ₐ[k] AlgebraicClosure k,
          pointToGeneralLinear (n + 1)
            (toConv (φ.comp (CommHopfAlgCat.mkQuotient _ I).hom.toAlgHom)) = T)
    (hzero : ∀ (ψ : CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I →ₗ[k]
        AlgebraicClosure k) (i j : Fin (n + 1)), standardWeight J i < standardWeight J j →
      (P.val * ((genericMatrix k (n + 1)).map (CommHopfAlgCat.mkQuotient _ I).hom).map ψ *
        P⁻¹.val) i j = 0) :
    ∃ Q : GL (Fin (n + 1)) k, Matrix.GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k)) Q *
      P⁻¹ ∈ weightParabolicPoints k (standardWeight J) (AlgebraicClosure k) := by
  let π := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom
  let _ := corestrictStandardComodule k (n + 1) π
  let ρ : Representation k _ (Fin (n + 1) → k) := MonoidHom.ofClass
    (Comodule.convolutionAction (R := k) (C := CommHopfAlgCat.quotient _ I) (M := Fin (n + 1) → k))
  obtain ⟨c, hc⟩ := Subrepresentation.exists_basis_forall_flag_baseChange_eq (ρ := ρ)
    (b := coordBasis P) fun i j hij ↦ smulRight_mem_range_asAlgebraHom P π (fun T hT ↦
      hpoint T ((mem_weightParabolicPoints_iff k _ _).mpr fun i j hij ↦
        hT ((standardWeight_antitone J).reflect_lt hij))) hij
  -- the terms of the flag in the degrees outside `J` are stable, so they agree with those of `c`
  have hflag (a : Fin n) (ha : a ∉ J) : (c.baseChange (AlgebraicClosure k)).flag a.succ.castSucc =
      (coordBasis (k := k) P).flag a.succ.castSucc := by
    refine hc ⟨(coordBasis (k := k) P).flag a.succ.castSucc, fun l x hx ↦ ?_⟩ _ rfl
    rw [Basis.mem_flag_iff_repr_eq_zero] at hx ⊢
    intro i hi
    rw [Representation.baseChange_apply]
    refine (coordBasis_repr_eq_mulVec P (piScalarRight_convolutionAction π l) x i).trans ?_
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases le_or_gt a.succ.castSucc j.castSucc with hj | hj
    · rw [hx j hj, mul_zero]
    · refine mul_eq_zero_of_left ?_ _
      rw [Fin.castSucc_le_castSucc_iff, Fin.le_def, Fin.val_succ] at hi
      rw [Fin.castSucc_lt_castSucc_iff, Fin.lt_def, Fin.val_succ] at hj
      exact hzero (Algebra.linearMap k _ ∘ₗ l.ofConv) i j
        ((standardWeight_lt_iff J i j).mpr ⟨a, by omega, by omega, ha⟩)
  let Q : GL (Fin (n + 1)) k := ⟨c.toMatrix (Pi.basisFun k _), (Pi.basisFun k _).toMatrix c,
    c.toMatrix_mul_toMatrix_flip _, (Pi.basisFun k _).toMatrix_mul_toMatrix_flip _⟩
  refine ⟨Q, (mem_weightParabolicPoints_standardWeight_iff k J _).mpr fun i j a hja hai ha ↦ ?_⟩
  have hj := (coordBasis (k := k) P).self_mem_flag (i := j) (k := a.succ.castSucc) (by
    rw [Fin.castSucc_lt_castSucc_iff, Fin.lt_def, Fin.val_succ]; omega)
  rw [← hflag a ha, Basis.mem_flag_iff_repr_eq_zero] at hj
  refine Eq.trans ?_ (hj i (by
    rw [Fin.castSucc_le_castSucc_iff, Fin.le_def, Fin.val_succ]; omega))
  rw [baseChange_repr_eq_mulVec, Units.val_mul, Matrix.mul_apply]
  -- The left-hand side is an entry of a product of matrices, whose first factor is `Q` over `K`.
  exact Finset.sum_congr rfl fun l _ ↦ by rw [piScalarRight_coordBasis]; rfl

/-- **Parabolic subgroups of `GL_{n+1}` are rationally conjugate to standard ones.** Over any field
`k`, every parabolic `k`-subgroup of `GL_{n+1}` is the conjugate of a standard parabolic subgroup
`P_J` by an element of `GL_{n+1}(k)`. The field need not be perfect. -/
theorem exists_conjugate_standardWeight_eq_of_isParabolic
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
    (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) :
    ∃ (J : Finset (Fin n)) (g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k)),
      (weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate g = I := by
  let K := AlgebraicClosure k
  obtain ⟨J, P, hpoint, hzero⟩ := exists_forall_exists_point_of_isParabolic hI
  let π := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1)) I).hom
  obtain ⟨Q, hQ⟩ := exists_map_mul_inv_mem_weightParabolicPoints hpoint hzero
  have hQ_iff (T : GL (Fin (n + 1)) K) : Matrix.GeneralLinearGroup.map (algebraMap k K) Q * T *
      (Matrix.GeneralLinearGroup.map (algebraMap k K) Q)⁻¹ ∈
        weightParabolicPoints k (standardWeight J) K ↔
      P * T * P⁻¹ ∈ weightParabolicPoints k (standardWeight J) K := by
    have h : Matrix.GeneralLinearGroup.map (algebraMap k K) Q * T *
        (Matrix.GeneralLinearGroup.map (algebraMap k K) Q)⁻¹ *
          (Matrix.GeneralLinearGroup.map (algebraMap k K) Q * P⁻¹) =
        Matrix.GeneralLinearGroup.map (algebraMap k K) Q * P⁻¹ * (P * T * P⁻¹) := by group
    rw [← Subgroup.mul_mem_cancel_right _ hQ, h, Subgroup.mul_mem_cancel_left _ hQ]
  refine ⟨J, (pointsMulEquiv (R := k) (A := k) (n + 1)).symm Q⁻¹, ?_⟩
  have hred {I : HopfIdeal k (coordinateHopfAlgebra k (n + 1))}
      (hI : I.IsParabolic k (coordinateHopfAlgebra k (n + 1))) :
      IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k (n + 1)) I) :=
    have := (smoothCommHopfAlgProperty_iff _).mp hI.smooth
    isReduced_of_smooth k _
  have := hred hI
  have := hred ((isParabolic_weightParabolicDefiningHopfIdeal k (standardWeight J)).conjugate
    ((pointsMulEquiv (R := k) (A := k) (n + 1)).symm Q⁻¹))
  refine HopfIdeal.eq_of_quotientPointsSubgroup_eq (K := K) (SetLike.ext fun x ↦ ?_)
  rw [← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate,
    ← pointsMulEquiv_mem_weightParabolicPoints_iff, map_mul, map_mul, map_inv,
    HopfAlgebra.extendPoint_apply, ← AlgHom.mapValue_apply, pointsMulEquiv_mapValue,
    MulEquiv.apply_symm_apply, map_inv, inv_inv]
  refine (hQ_iff _).trans ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- a matrix whose conjugate by `P` is block upper triangular is a point of `I`
    obtain ⟨φ, hφ⟩ := hpoint _ hx
    obtain rfl : toConv (φ.comp π.toAlgHom) = x :=
      (pointsMulEquiv (R := k) (A := K) (n + 1)).injective ((pointsMulEquiv_apply ..).trans hφ)
    refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun y hy ↦ ?_
    have : π y = 0 := (CommHopfAlgCat.mkQuotient_eq_zero_iff ..).mpr hy
    simp [this]
  · -- conversely the matrix of a point of `I` is a value of the generic matrix of `I`
    refine (mem_weightParabolicPoints_iff k _ _).mpr fun i j hij ↦ ?_
    let φ := CommHopfAlgCat.liftQuotientPoint _ I (CommAlgCat.of k K) x
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hx)
    have hφ : (pointsMulEquiv (R := k) (n + 1) x).val =
        ((genericMatrix k (n + 1)).map π).map φ.ofConv := by
      have hx' : x.ofConv = φ.ofConv.comp π.toAlgHom := AlgHom.ext fun y ↦
        (CommHopfAlgCat.liftQuotientPoint_mk ..).symm
      rw [pointsMulEquiv_apply, ← toConv_ofConv x, ← map_genericMatrix_eq_coe_pointToGeneralLinear,
        hx', Matrix.map_map]
      -- The entries on both sides are values of the same composite of algebra maps.
      rfl
    rw [Units.val_mul, Units.val_mul, hφ]
    exact hzero φ.ofConv.toLinearMap i j hij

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
  obtain ⟨J, g, rfl⟩ := exists_conjugate_standardWeight_eq_of_isParabolic hI
  obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
    by_contra! h
    obtain rfl := Finset.eq_univ_iff_forall.mpr h
    exact hne (by rw [weightParabolicDefiningHopfIdeal_standardWeight_univ,
      HopfIdeal.conjugate_bot])
  exact ⟨j, g, HopfIdeal.conjugate_mono g
    (weightParabolicDefiningHopfIdeal_standardWeight_antitone k (by simpa using hj))⟩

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
  obtain ⟨j, g, h⟩ := exists_conjugate_standardWeight_compl_singleton_le hI hne
  let W := (Pi.basisFun k (Fin (n + 1))).flag j.succ.castSucc
  have hW : finrank k W = j + 1 := by
    rw [Basis.finrank_flag, Fin.val_castSucc, Fin.val_succ]
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv
    ((Comodule.basePointsRepresentation (H := coordinateHopfAlgebra k (n + 1))
      (Fin (n + 1) → k)).toHomUnits g)
  have hWe : finrank k (W.map (Comodule.basePointsRepresentation
      (H := coordinateHopfAlgebra k (n + 1)) (Fin (n + 1) → k) g)) = j + 1 :=
    (e.submoduleMap W).finrank_eq.symm.trans hW
  refine ⟨_, fun h0 ↦ ?_, fun h1 ↦ ?_,
    (Submodule.stabilizerHopfIdeal_map_basePointsRepresentation W g).trans_le ?_⟩
  · rw [h0, finrank_bot] at hWe
    omega
  · rw [h1, finrank_top, finrank_fin_fun] at hWe
    omega
  · rwa [← weightParabolicDefiningHopfIdeal_standardWeight_compl_singleton]

end TauCeti.GeneralLinear
