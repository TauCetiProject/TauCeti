/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.MatrixComodule
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Ultrametric
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Neat levels from a congruence at one prime

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`
with a faithful representation `M`, and let `v` be a finite place of `K` above a prime number `p`
that is nonzero in `K`. If every element of a level `U ≤ G(𝔸_{K,f})` acts at `v`, in some basis
of `K_v ⊗ M`, by a matrix in `1 + p ^ e M_n(𝒪_v)`, with `e ≥ 1` when `p ≥ 3` and `e ≥ 2` when
`p = 2`, then `U` is neat: every arithmetic group `G(K) ∩ x U x⁻¹` consists of neat points
(`TauCeti.AdelicPoints.isNeatLevel_of_toMatrix_eq_one_add_smul`). Both conditions on `e` say that
`3 ≤ p ^ e`. The congruence is modulo a power of the rational prime `p`, not of a uniformizer, so
the bound on `e` does not depend on the ramification of `v`.

For the proof, the eigenvalues at `v` lie within `|p| ^ e < |p| ^ (1 / (p - 1))` of one, and the
units of an algebraic closure of `K_v` in this ball form a torsion-free group. For a rational
point `γ` with `x⁻¹ γ x ∈ U`, conjugation by the component of `x` at `v` does not change the
eigenvalues, and neatness of `γ` does not depend on the algebraically closed field in which it is
tested.

For `GLₙ` this is Serre's lemma: the principal level `K(N) ≤ GLₙ(𝔸_{K,f})` with `N ⊆ p ^ e R` is
neat (`TauCeti.AdelicPoints.isNeatLevel_comap_principalLevel`), and it is even adelically neat, in
the common-local-torsion sense of Pink and Lan, on every set of places containing `v`
(`TauCeti.AdelicPoints.isAdelicallyNeatSubgroup_comap_principalLevel`). Here `p` may be zero in
`K`, in which case `K(N)` is trivial. This covers the principal
congruence subgroup of level a natural number `m ≥ 3` on every set of places containing a place
above each prime factor of `m`
(`TauCeti.AdelicPoints.isAdelicallyNeatSubgroup_comap_principalLevel_span_natCast`). Level three is
optimal: a principal level `K(N)` with `2 ∈ N` contains `-1`, so it is not adelically neat when
`n ≥ 1` and `2` is nonzero in `K`
(`TauCeti.AdelicPoints.not_isAdelicallyNeatSubgroup_comap_principalLevel_of_two_mem`).

The matrices congruent to `1` modulo `p ^ e` are a neighbourhood of `1`, so for `G` of finite type
every compact open level contains a neat level, which may be chosen normal and of finite index
(`TauCeti.AdelicPoints.exists_isNeatLevel_le`), and every subgroup of `G(K)` commensurable with
the arithmetic group of a level meets the arithmetic group of a neat level in a subgroup of finite
index (`TauCeti.AdelicPoints.exists_isNeatLevel_le_of_commensurable`).

## Main declarations

* `TauCeti.AdelicPoints.isNeat_pointsAction_closureLocalProjection_of_toMatrix_eq_one_add_smul`,
  `TauCeti.AdelicPoints.isNeat_pointsAction_closureLocalProjection_of_forall_toMatrix_sub_one`: a
  component at `v` in `1 + p ^ e M_n(𝒪_v)` acts neatly.
* `TauCeti.AdelicPoints.isNeatLevel_of_toMatrix_eq_one_add_smul`: the congruence criterion at one
  prime, and `TauCeti.AdelicPoints.isNeatLevel_of_forall_toMatrix_sub_one`, its entrywise form.
* `TauCeti.AdelicPoints.isNeatLevel_of_forall_matrix_sub_one`: the criterion on the entries of a
  multiplicative matrix that generate the coordinate ring together with their antipodes.
* `TauCeti.AdelicPoints.isNeatLevel_of_forall_pointToGeneralLinear_sub_one`,
  `TauCeti.AdelicPoints.isNeatLevel_comap_principalLevel`: the criterion for levels of `GLₙ`, and
  neatness of its principal levels, such as `K(3)` and `K(4)`.
* `TauCeti.AdelicPoints.isNeat_pointsAction_closureLocalProjection_of_mem_comap_principalLevel`:
  Serre's lemma at one place for the principal level `K(N)`, `N ⊆ p ^ e R`.
* `TauCeti.AdelicPoints.isAdelicallyNeatSubgroup_comap_principalLevel`,
  `TauCeti.AdelicPoints.isAdelicallyNeatSubgroup_comap_principalLevel_span_natCast`: principal
  levels are adelically neat.
* `TauCeti.AdelicPoints.finiteDiagonal_neg_one_mem_comap_principalLevel_of_two_mem`: a principal
  level `K(N)` with `2 ∈ N` contains `-1`.
* `TauCeti.AdelicPoints.not_isAdelicallyNeatSubgroup_comap_principalLevel_of_two_mem`: level two
  is not adelically neat.
* `TauCeti.AdelicPoints.exists_isNeatLevel_le_of_mem_asIdeal`,
  `TauCeti.AdelicPoints.exists_isNeatLevel_le`: every compact open level contains a neat compact
  open level that is normal and of finite index in it.
* `TauCeti.AdelicPoints.exists_isNeatLevel_le_of_commensurable_of_mem_asIdeal`,
  `TauCeti.AdelicPoints.exists_isNeatLevel_le_of_commensurable`: the version for arithmetic
  subgroups of `G(K)`.

## References

* A. Borel, *Introduction aux groupes arithmétiques*, §17.1.
* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Definition 1.4.1.8 and Remark 1.4.1.9.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3,
  Proposition 3.5, p. 34 and §5, p. 58.
* R. Pink, *Arithmetical compactification of mixed Shimura varieties*, Bonner Math. Schriften
  209 (1990), §0.6.
* J.-P. Serre, *Rigidité du foncteur de Jacobi d'échelon n ≥ 3*, appendix to Exp. 17 of
  Séminaire Henri Cartan 13 (1960/61).
-/

public section

open IsDedekindDomain LinearMap TauCeti.HopfAlgebra WithConv
open scoped TensorProduct

namespace TauCeti.AdelicPoints

universe u

variable {R : Type*} {K H : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing H] [HopfAlgebra K H]

/-- **Congruence matrices at one place act neatly.** Let `v` be a finite place above a prime `p`
that is nonzero in `K`, and let `3 ≤ p ^ e`. If the component of `g` at `v` acts, in a basis of
`K_v ⊗ M`, by a matrix in `1 + p ^ e M_n(𝒪_v)`, then it acts on `M` by a neat automorphism over the
algebraic closure of `K_v`. -/
theorem isNeat_pointsAction_closureLocalProjection_of_toMatrix_eq_one_add_smul
    {M : FGComoduleCat.{u, u, u} K H} {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime)
    (hpv : (p : R) ∈ v.asIdeal) (hpK : (p : K) ≠ 0) (he : 3 ≤ p ^ e) {n : Type*} [Fintype n]
    [DecidableEq n] (b : Module.Basis n (v.adicCompletion K) (v.adicCompletion K ⊗[K] M))
    {g : FiniteAdelicPoints R K H} {A : Matrix n n (v.adicCompletionIntegers K)}
    (hg : LinearMap.toMatrix b b (Comodule.endOfPoint M (finiteLocalProjection R K H v g).ofConv) =
      (1 + ((p ^ e : ℕ) : v.adicCompletionIntegers K) • A).map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))) :
    GeneralLinearGroup.IsNeat (GeneralLinearGroup.ofLinearEquiv
      (Comodule.pointsAction M (closureLocalProjection R K H v g))) := by
  -- Give `K_v` the norm of its discrete valuation.
  let _ := Valuation.IsRankOneDiscrete.rankOne
    (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))) one_lt_two
  let _ : NontriviallyNormedField (v.adicCompletion K) := Valued.toNontriviallyNormedField _ _
  have hp1 : ‖(p : v.adicCompletion K)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap R (v.adicCompletion K)),
      v.valuedAdicCompletion_eq_valuation, v.valuation_lt_one_iff_mem]
    exact hpv
  have hp0 : 0 < ‖(p : v.adicCompletion K)‖ := by
    rw [norm_pos_iff, ← map_natCast (algebraMap K (v.adicCompletion K))]
    exact (map_ne_zero _).mpr hpK
  have he' : 1 < e * (p - 1) := by
    have := hp.two_le
    rcases e with _ | _ | e
    · simp at he
    · simp only [zero_add, pow_one, one_mul] at he ⊢
      lia
    · nlinarith [Nat.sub_add_cancel hp.one_le]
  have hmat : (1 + ((p ^ e : ℕ) : v.adicCompletionIntegers K) • A).map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) =
      1 + (p : v.adicCompletion K) ^ e •
        A.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    ext i j
    simp
  have key := Matrix.isMulTorsionFree_closure_aroots_charpoly_one_add_smul
    (Ω := AlgebraicClosure (v.adicCompletion K)) hp hp1
    (A := A.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
    (fun i j ↦ Valued.toNormedField.norm_le_one_iff.mpr (A i j).property)
    (c := (p : v.adicCompletion K) ^ e) (by
      rw [norm_pow, ← pow_mul]
      exact pow_lt_self_of_lt_one₀ hp0 hp1 he')
  rw [← hmat, ← hg, LinearMap.charpoly_toMatrix] at key
  rw [GeneralLinearGroup.isNeat_def, eigenvalueSubgroup_ofLinearEquiv_pointsAction]
  refine (congrArg (fun S ↦ IsMulTorsionFree (Subgroup.closure S)) (Set.ext fun z ↦ ?_)).mpr key
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, closureLocalProjection_apply,
    hasEigenvalue_endOfPoint_mapValue_iff, Polynomial.aroots,
    Polynomial.mem_roots ((LinearMap.charpoly_monic _).map _).ne_zero,
    IsScalarTower.coe_toAlgHom]

/-- **A congruence at one prime forces neatness of a level.** Let `M` be a faithful
representation, `v` a finite place above a prime `p` that is nonzero in `K`, and `3 ≤ p ^ e`, that
is, `e ≥ 1` for `p ≥ 3` and `e ≥ 2` for `p = 2`. If, in a basis `b` of `K_v ⊗ M`, every element of
`U` acts at `v` by a matrix in `1 + p ^ e M_n(𝒪_v)`, then `U` is a neat level over every field `L`
over `K`. The bound on `e` is the same for ramified `v`. -/
theorem isNeatLevel_of_toMatrix_eq_one_add_smul (L : Type*) [Field L] [Algebra K L]
    {M : FGComoduleCat.{u, u, u} K H} (hM : Comodule.IsFaithful (k := K) (H := H) (V := M))
    {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (hpK : (p : K) ≠ 0) (he : 3 ≤ p ^ e) {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n (v.adicCompletion K) (v.adicCompletion K ⊗[K] M))
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : ∀ g ∈ U, ∃ A : Matrix n n (v.adicCompletionIntegers K), LinearMap.toMatrix b b
      (Comodule.endOfPoint M (finiteLocalProjection R K H v g).ofConv) =
        (1 + ((p ^ e : ℕ) : v.adicCompletionIntegers K) • A).map
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))) :
    IsNeatLevel L U :=
  isNeatLevel_of_isNeat_closureLocalProjection L hM v fun g hg ↦
    have ⟨_, hA⟩ := hU g hg
    isNeat_pointsAction_closureLocalProjection_of_toMatrix_eq_one_add_smul hp hpv hpK he b hA

/-- **Congruence matrices at one place act neatly**, entry by entry. This is
`TauCeti.AdelicPoints.isNeat_pointsAction_closureLocalProjection_of_toMatrix_eq_one_add_smul` with
the congruence stated for each entry: in the basis `b` of `K_v ⊗ M`, every entry of the matrix of
`g` at `v` differs from that of the identity matrix by an element of `p ^ e 𝒪_v`. -/
theorem isNeat_pointsAction_closureLocalProjection_of_forall_toMatrix_sub_one
    {M : FGComoduleCat.{u, u, u} K H} {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime)
    (hpv : (p : R) ∈ v.asIdeal) (hpK : (p : K) ≠ 0) (he : 3 ≤ p ^ e) {n : Type*} [Fintype n]
    [DecidableEq n] (b : Module.Basis n (v.adicCompletion K) (v.adicCompletion K ⊗[K] M))
    {g : FiniteAdelicPoints R K H}
    (hg : ∀ i j, ∃ a : v.adicCompletionIntegers K, LinearMap.toMatrix b b
      (Comodule.endOfPoint M (finiteLocalProjection R K H v g).ofConv) i j -
        (1 : Matrix n n (v.adicCompletion K)) i j = (p : v.adicCompletion K) ^ e * a) :
    GeneralLinearGroup.IsNeat (GeneralLinearGroup.ofLinearEquiv
      (Comodule.pointsAction M (closureLocalProjection R K H v g))) := by
  choose A hA using hg
  refine isNeat_pointsAction_closureLocalProjection_of_toMatrix_eq_one_add_smul hp hpv hpK he b
    (A := Matrix.of A) ?_
  ext i j : 1
  rw [← sub_add_cancel (LinearMap.toMatrix b b _ i j) ((1 : Matrix n n (v.adicCompletion K)) i j),
    hA i j, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), add_comm]
  simp

/-- **A congruence at one prime forces neatness of a level**, entry by entry. This is
`TauCeti.AdelicPoints.isNeatLevel_of_toMatrix_eq_one_add_smul` with the congruence stated for each
entry: in the basis `b` of `K_v ⊗ M`, every entry of the matrix of `g ∈ U` at `v` differs from
that of the identity matrix by an element of `p ^ e 𝒪_v`. -/
theorem isNeatLevel_of_forall_toMatrix_sub_one (L : Type*) [Field L] [Algebra K L]
    {M : FGComoduleCat.{u, u, u} K H} (hM : Comodule.IsFaithful (k := K) (H := H) (V := M))
    {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (hpK : (p : K) ≠ 0) (he : 3 ≤ p ^ e) {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n (v.adicCompletion K) (v.adicCompletion K ⊗[K] M))
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : ∀ g ∈ U, ∀ i j, ∃ a : v.adicCompletionIntegers K, LinearMap.toMatrix b b
      (Comodule.endOfPoint M (finiteLocalProjection R K H v g).ofConv) i j -
        (1 : Matrix n n (v.adicCompletion K)) i j = (p : v.adicCompletion K) ^ e * a) :
    IsNeatLevel L U :=
  isNeatLevel_of_isNeat_closureLocalProjection L hM v fun g hg ↦
    isNeat_pointsAction_closureLocalProjection_of_forall_toMatrix_sub_one hp hpv hpK he b (hU g hg)

/-- **A congruence at one prime forces neatness of a level**, on the entries of a matrix over the
coordinate ring. Let `Z` be a multiplicative square matrix over `H` whose entries generate `H`
together with their antipodes, so that `Z` defines a closed embedding of `G` in a general linear
group. If `v` is a finite place above a prime `p` that is nonzero in `K`, `3 ≤ p ^ m`, and every
`g ∈ U` takes at `v` the matrix `Z` to a matrix in `1 + p ^ m M_n(𝒪_v)`, then `U` is a neat level
over every field `L` over `K`. -/
theorem isNeatLevel_of_forall_matrix_sub_one (L : Type*)
    [Field L] [Algebra K L] {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι H)
    (hcomul : ∀ i j, Coalgebra.comul (R := K) (Z i j) = ∑ k, Z i k ⊗ₜ[K] Z k j)
    (hcounit : ∀ i j, Coalgebra.counit (R := K) (Z i j) = if i = j then 1 else 0)
    (hgen : Algebra.adjoin K (Set.range (fun q : ι × ι ↦ Z q.1 q.2) ∪
      Set.range (fun q : ι × ι ↦ HopfAlgebra.antipode K (Z q.1 q.2))) = ⊤)
    {v : HeightOneSpectrum R} {p m : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (hpK : (p : K) ≠ 0) (hm : 3 ≤ p ^ m) {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : ∀ g ∈ U, ∀ i j, ∃ y : v.adicCompletionIntegers K,
      finiteLocalProjection R K H v g (Z i j) - (1 : Matrix ι ι (v.adicCompletion K)) i j =
        (p : v.adicCompletion K) ^ m * y) :
    IsNeatLevel L U := by
  have hZ₁ := (Comodule.map_comul_iff K Z).mpr hcomul
  have hZ₂ := Comodule.counit_basisFun_of_map_counit K Z ((Comodule.map_counit_iff K Z).mpr hcounit)
  let _ : Comodule K H (ι → K) := Comodule.matrixComodule K Z hZ₁ hZ₂
  have hfaith : Comodule.IsFaithful (k := K) (H := H) (V := ι → K) :=
    Comodule.isFaithful_matrixComodule Z hZ₁ hZ₂ hgen
  refine isNeatLevel_of_forall_toMatrix_sub_one L (M := FGComoduleCat.of (R := K) (C := H) (ι → K))
    hfaith hp hpv hpK hm ((Pi.basisFun K ι).baseChange (v.adicCompletion K)) fun g hg i j ↦ ?_
  obtain ⟨y, hy⟩ := hU g hg i j
  refine ⟨y, .trans (congrArg (· - _) ?_) hy⟩
  have h := congrFun (congrFun (Comodule.toMatrix_endOfPoint (Pi.basisFun K ι)
    (finiteLocalProjection R K H v g).ofConv) i) j
  rw [Comodule.coefficientMatrix_matrixComodule K Z hZ₁ hZ₂, Matrix.map_apply] at h
  -- The carrier and the coaction of `FGComoduleCat.of (ι → K)` are those of the matrix comodule.
  exact h

/-- **Congruence matrices of `GLₙ` at one place act neatly.** Let `v` be a finite place above a
prime `p` that is nonzero in `K`, and `3 ≤ p ^ e`. If the component at `v` of `g ∈ GLₙ(𝔸_{K,f})` is
a matrix in `1 + p ^ e M_n(𝒪_v)`, then it acts on the standard representation by a neat
automorphism over the algebraic closure of `K_v`. -/
theorem isNeat_pointsAction_closureLocalProjection_of_forall_pointToGeneralLinear_sub_one
    {n : ℕ} {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (hpK : (p : K) ≠ 0) (he : 3 ≤ p ^ e)
    {g : FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hg : ∀ i j, ∃ a : v.adicCompletionIntegers K,
      (GeneralLinear.pointToGeneralLinear n (finiteLocalProjection R K _ v g) :
          Matrix (Fin n) (Fin n) (v.adicCompletion K)) i j -
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) i j =
          (p : v.adicCompletion K) ^ e * a) :
    letI := GeneralLinear.standardComodule K n
    GeneralLinearGroup.IsNeat (GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction
      (FGComoduleCat.of (R := K) (C := GeneralLinear.coordinateHopfAlgebra K n) (Fin n → K))
      (closureLocalProjection R K _ v g))) := by
  let _ := GeneralLinear.standardComodule K n
  refine isNeat_pointsAction_closureLocalProjection_of_forall_toMatrix_sub_one hp hpv hpK he
    ((Pi.basisFun K (Fin n)).baseChange (v.adicCompletion K)) fun i j ↦ ?_
  rw [GeneralLinear.toMatrix_baseChange_basisFun_endOfPoint_standardComodule]
  exact hg i j

/-- **A congruence at one prime forces neatness of a level of `GLₙ`.** Let `v` be a finite place
above a prime `p` that is nonzero in `K`, and `3 ≤ p ^ e`. A level `U ≤ GLₙ(𝔸_{K,f})` all of whose
components at `v` are matrices in `1 + p ^ e M_n(𝒪_v)` is neat over every field `L` over `K`. -/
theorem isNeatLevel_of_forall_pointToGeneralLinear_sub_one (L : Type*) [Field L] [Algebra K L]
    {n : ℕ} {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (hpK : (p : K) ≠ 0) (he : 3 ≤ p ^ e)
    {U : Subgroup (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))}
    (hU : ∀ g ∈ U, ∀ i j, ∃ a : v.adicCompletionIntegers K,
      (GeneralLinear.pointToGeneralLinear n (finiteLocalProjection R K _ v g) :
          Matrix (Fin n) (Fin n) (v.adicCompletion K)) i j -
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) i j =
          (p : v.adicCompletion K) ^ e * a) :
    IsNeatLevel L U :=
  let _ := GeneralLinear.standardComodule K n
  isNeatLevel_of_isNeat_closureLocalProjection L (GeneralLinear.isFaithful_standardComodule K n)
    v fun g hg ↦
      isNeat_pointsAction_closureLocalProjection_of_forall_pointToGeneralLinear_sub_one hp hpv
        hpK he (hU g hg)

/-- **Serre's lemma at one place.** Let `v` be a finite place above a prime `p`, and `3 ≤ p ^ e`.
If the ideal `N` of `R` is contained in `p ^ e R`, then the component at `v` of every element of
the principal level `K(N) ≤ GLₙ(𝔸_{K,f})` acts on the standard representation by a neat
automorphism over the algebraic closure of `K_v`. When `p` is zero in `K`, the level `K(N)` is
trivial. -/
theorem isNeat_pointsAction_closureLocalProjection_of_mem_comap_principalLevel {n : ℕ}
    {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (he : 3 ≤ p ^ e) {N : Ideal R} (hN : N ≤ Ideal.span {(p : R) ^ e})
    {g : FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hg : g ∈ (FiniteAdeleRing.principalLevel K (Fin n) N).comap
      (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom) :
    letI := GeneralLinear.standardComodule K n
    GeneralLinearGroup.IsNeat (GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction
      (FGComoduleCat.of (R := K) (C := GeneralLinear.coordinateHopfAlgebra K n) (Fin n → K))
      (closureLocalProjection R K _ v g))) := by
  rcases eq_or_ne (p : K) 0 with hpK | hpK
  · -- In characteristic `p` the level is trivial, as `N ⊆ p ^ e R = 0`.
    have hpR : (p : R) = 0 := IsFractionRing.injective R K (by simpa using hpK)
    have he0 : e ≠ 0 := by
      rintro rfl
      simp at he
    rw [hpR, zero_pow he0, Ideal.span_singleton_eq_bot.mpr rfl, le_bot_iff] at hN
    rw [hN, Subgroup.mem_comap, FiniteAdeleRing.principalLevel_bot, Subgroup.mem_bot,
      MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff] at hg
    rw [hg, map_one, map_one, GeneralLinearGroup.ofLinearEquiv_one]
    exact GeneralLinearGroup.isNeat_one
  refine isNeat_pointsAction_closureLocalProjection_of_forall_pointToGeneralLinear_sub_one hp hpv
    hpK he fun i j ↦ ?_
  obtain ⟨a, ha⟩ :=
    FiniteAdeleRing.exists_apply_sub_one_eq_mul_of_mem_principalLevel hN hg v i j
  exact ⟨a, by simpa using ha⟩

/-- **Principal levels of `GLₙ` are neat.** Let `v` be a finite place above a prime `p`, and
`3 ≤ p ^ e`. If the ideal `N` of `R` is contained in `p ^ e R`, then the principal level
`K(N) ≤ GLₙ(𝔸_{K,f})` is neat over every field `L` over `K`. For instance `K(3)` and `K(4)` are
neat when `3`, respectively `2`, lies in some prime of `R`. -/
theorem isNeatLevel_comap_principalLevel (L : Type*) [Field L] [Algebra K L] (n : ℕ)
    {v : HeightOneSpectrum R} {p e : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (he : 3 ≤ p ^ e) {N : Ideal R} (hN : N ≤ Ideal.span {(p : R) ^ e}) :
    IsNeatLevel L ((FiniteAdeleRing.principalLevel K (Fin n) N).comap
      (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom) :=
  let _ := GeneralLinear.standardComodule K n
  isNeatLevel_of_isNeat_closureLocalProjection L (GeneralLinear.isFaithful_standardComodule K n)
    v fun _ hg ↦
      isNeat_pointsAction_closureLocalProjection_of_mem_comap_principalLevel hp hpv he hN hg

/-- If `2 ∈ N`, the principal level `K(N) ≤ GLₙ(𝔸_{K,f})` contains the diagonal image of the
scalar `-1 ∈ GLₙ(K)`: this is the points-level form of
`IsDedekindDomain.FiniteAdeleRing.neg_one_mem_principalLevel_of_two_mem`. -/
theorem finiteDiagonal_neg_one_mem_comap_principalLevel_of_two_mem (n : ℕ) {N : Ideal R}
    (h2 : (2 : R) ∈ N) :
    finiteDiagonal R K _ (GeneralLinear.generalLinearToPoint (R := K) n (-1)) ∈
      (FiniteAdeleRing.principalLevel K (Fin n) N).comap
        (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom := by
  rw [Subgroup.mem_comap]
  convert FiniteAdeleRing.neg_one_mem_principalLevel_of_two_mem (K := K) (ι := Fin n) h2
    using 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [finiteDiagonal_def]
  · simp [finiteDiagonal_def, hij]

/-! ### Principal levels are adelically neat -/

section AdelicallyNeat

variable {L : Type*} [Field L] [Algebra K L]
  (ι : ∀ v : HeightOneSpectrum R, L →ₐ[K] AlgebraicClosure (v.adicCompletion K))

/-- **Principal congruence levels are adelically neat** (Serre's lemma). Let `T` be a set of finite
places containing a place `v` above a prime `p`, and let `3 ≤ p ^ e`. If the ideal `N` of `R` is
contained in `p ^ e R`, then the principal level `K(N) ≤ GLₙ(𝔸_{K,f})` is adelically neat on `T`,
in the common-local-torsion sense of Pink and Lan, on the standard representation: the eigenvalues
of the component at `v` of each of its elements already generate a torsion-free group. -/
theorem isAdelicallyNeatSubgroup_comap_principalLevel {T : Set (HeightOneSpectrum R)} (n : ℕ)
    {v : HeightOneSpectrum R} (hvT : v ∈ T) {p e : ℕ} (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal)
    (he : 3 ≤ p ^ e) {N : Ideal R} (hN : N ≤ Ideal.span {(p : R) ^ e}) :
    letI := GeneralLinear.standardComodule K n
    IsAdelicallyNeatSubgroup
      (FGComoduleCat.of (R := K) (C := GeneralLinear.coordinateHopfAlgebra K n) (Fin n → K)) ι T
      ((FiniteAdeleRing.principalLevel K (Fin n) N).comap
        (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom) :=
  isAdelicallyNeatSubgroup_def.mpr fun _ hg ↦ IsAdelicallyNeat.of_isNeat hvT
    (isNeat_pointsAction_closureLocalProjection_of_mem_comap_principalLevel hp hpv he hN hg)

/-- **The principal congruence subgroups of level `m ≥ 3` are adelically neat.** Let `m` be a
natural number and let `T` be a set of finite places of `K` containing a place above every prime
factor of `m`; for `R = ℤ`, this holds for all places away from a finite set of primes not dividing
`m`. Then the principal level `K(m) ≤ GLₙ(𝔸_{K,f})` is adelically neat on `T` on the standard
representation. This is the case `N = m R` of
`TauCeti.AdelicPoints.isAdelicallyNeatSubgroup_comap_principalLevel`. -/
theorem isAdelicallyNeatSubgroup_comap_principalLevel_span_natCast
    {T : Set (HeightOneSpectrum R)} (n : ℕ) {m : ℕ} (hm : 3 ≤ m)
    (hT : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ∃ v ∈ T, (ℓ : R) ∈ v.asIdeal) :
    letI := GeneralLinear.standardComodule K n
    IsAdelicallyNeatSubgroup
      (FGComoduleCat.of (R := K) (C := GeneralLinear.coordinateHopfAlgebra K n) (Fin n → K)) ι T
      ((FiniteAdeleRing.principalLevel K (Fin n) (Ideal.span {(m : R)})).comap
        (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom) := by
  obtain ⟨p, e, hp, he, hdvd⟩ := Nat.exists_prime_pow_dvd_of_three_le hm
  obtain ⟨v, hvT, hv⟩ := hT p hp (Nat.dvd_of_pow_dvd (Nat.pos_of_ne_zero (by
    rintro rfl
    simp at he)) hdvd)
  refine isAdelicallyNeatSubgroup_comap_principalLevel ι n hvT hp hv he ?_
  rw [Ideal.span_singleton_le_span_singleton]
  exact_mod_cast Nat.cast_dvd_cast (α := R) hdvd

/-- **Level two is not adelically neat.** If `2 ∈ N` and `2 ≠ 0` in `L`, the principal level
`K(N) ≤ GLₙ(𝔸_{K,f})`, `n ≥ 1`, is not adelically neat on the standard representation, on any set
of places: it contains the diagonal image of the scalar `-1`. So the bound `3 ≤ p ^ e` in
`TauCeti.AdelicPoints.isAdelicallyNeatSubgroup_comap_principalLevel` cannot be lowered. -/
theorem not_isAdelicallyNeatSubgroup_comap_principalLevel_of_two_mem [NeZero (2 : L)]
    {T : Set (HeightOneSpectrum R)} (n : ℕ) [NeZero n] {N : Ideal R} (h2 : (2 : R) ∈ N) :
    letI := GeneralLinear.standardComodule K n
    ¬IsAdelicallyNeatSubgroup
      (FGComoduleCat.of (R := K) (C := GeneralLinear.coordinateHopfAlgebra K n) (Fin n → K)) ι T
      ((FiniteAdeleRing.principalLevel K (Fin n) N).comap
        (GeneralLinear.pointsMulEquiv (R := K) n).toMonoidHom) := fun hN ↦
  not_isAdelicallyNeat_finiteDiagonal_neg_one (n := n) (isAdelicallyNeatSubgroup_def.mp hN _
    (finiteDiagonal_neg_one_mem_comap_principalLevel_of_two_mem n h2))

end AdelicallyNeat

section Existence

variable [Algebra.FiniteType K H]

/-- **Neat levels exist**, by a congruence at a chosen place. Let `G` be of finite type and let
`v` be a finite place above a prime `p` that is nonzero in `K`. Then every compact open level `U`
contains a compact open level that is normal and of finite index in `U` and is neat over an
algebraic closure of `K`, hence over every field over `K`
(`TauCeti.AdelicPoints.IsNeatLevel.of_isAlgClosed`). -/
theorem exists_isNeatLevel_le_of_mem_asIdeal {v : HeightOneSpectrum R} {p : ℕ} (hp : p.Prime)
    (hpv : (p : R) ∈ v.asIdeal) (hpK : (p : K) ≠ 0) {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    ∃ U' ≤ U, (U'.subgroupOf U).Normal ∧ IsCompact (U' : Set (FiniteAdelicPoints R K H)) ∧
      IsOpen (U' : Set (FiniteAdelicPoints R K H)) ∧ U'.relIndex U ≠ 0 ∧
      IsNeatLevel (AlgebraicClosure K) U' := by
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := K) (H := H)
  let b := Module.finBasis K M
  -- The coefficient of `g` at `v`, minus that of the identity, divided by `p ^ 2`.
  let f (i j : Fin (Module.finrank K M)) (g : FiniteAdelicPoints R K H) : v.adicCompletion K :=
    ((p : v.adicCompletion K) ^ 2)⁻¹ *
      ((finiteLocalProjection R K H v g).ofConv (Comodule.coefficientMatrix b i j) -
        (1 : Matrix _ _ (v.adicCompletion K)) i j)
  have hf (i j) : Continuous (f i j) :=
    continuous_const.mul (((PointTopology.continuous_eval_ofConv _).comp
      (continuous_finiteLocalProjection v)).sub continuous_const)
  have hpv0 : (p : v.adicCompletion K) ^ 2 ≠ 0 := by
    rw [← map_natCast (algebraMap K (v.adicCompletion K))]
    exact pow_ne_zero 2 ((map_ne_zero _).mpr hpK)
  have hf1 (i j) : f i j 1 = 0 := by
    simp only [f, map_one]
    simp [AlgHom.convOne_def, Matrix.one_apply, apply_ite (algebraMap K _)]
  let W : Set (FiniteAdelicPoints R K H) :=
    ⋂ i, ⋂ j, f i j ⁻¹' (v.adicCompletionIntegers K : Set (v.adicCompletion K))
  have hW : W ∈ nhds (1 : FiniteAdelicPoints R K H) := by
    refine Filter.iInter_mem.mpr fun i ↦ Filter.iInter_mem.mpr fun j ↦ ?_
    refine (hf i j).continuousAt.preimage_mem_nhds ?_
    rw [hf1]
    exact (Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _)
  obtain ⟨V, hVc, hVU, hVn, hVW⟩ :=
    OpenSubgroup.exists_isCompact_le_normal_of_mem_nhds_one (U₀ := ⟨U, hUo⟩) hUc hW
  refine ⟨V.toSubgroup, hVU, hVn, hVc, V.isOpen,
    Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact V.isOpen hUc, ?_⟩
  refine isNeatLevel_of_forall_toMatrix_sub_one _ hM hp hpv hpK (e := 2)
    (by nlinarith [hp.two_le]) (b.baseChange (v.adicCompletion K)) fun g hg i j ↦
      ⟨⟨f i j g, Set.mem_iInter.mp (Set.mem_iInter.mp (hVW hg) i) j⟩, ?_⟩
  rw [Comodule.toMatrix_endOfPoint]
  exact (mul_inv_cancel_left₀ hpv0 _).symm

/-- **Neat subgroups of arithmetic subgroups exist**, by a congruence at a chosen place. Let `G`
be of finite type, let `v` be a finite place above a prime `p` that is nonzero in `K`, and let
`Γ ≤ G(K)` be commensurable with the arithmetic group `Γ_{x,U}` of a compact open level `U`. Then
there is a compact open level `U' ≤ U`, neat over an algebraic closure of `K` and hence over every
field over `K`, such that `Γ ∩ Γ_{x,U'}` has finite index in `Γ`. -/
theorem exists_isNeatLevel_le_of_commensurable_of_mem_asIdeal {v : HeightOneSpectrum R} {p : ℕ}
    (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal) (hpK : (p : K) ≠ 0)
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H))) (x : FiniteAdelicPoints R K H)
    {Γ : Subgroup (WithConv (H →ₐ[K] K))} (hΓ : Γ.Commensurable (levelArithmetic x U)) :
    ∃ U' ≤ U, IsCompact (U' : Set (FiniteAdelicPoints R K H)) ∧
      IsOpen (U' : Set (FiniteAdelicPoints R K H)) ∧ (levelArithmetic x U').relIndex Γ ≠ 0 ∧
      IsNeatLevel (AlgebraicClosure K) U' := by
  obtain ⟨U', hU', -, hc, ho, -, hneat⟩ :=
    exists_isNeatLevel_le_of_mem_asIdeal hp hpv hpK hUc hUo
  exact ⟨U', hU', hc, ho,
    (hΓ.trans (commensurable_levelArithmetic x x hUc hUo hc ho)).2.relIndex_ne_zero, hneat⟩

end Existence

section NumberField

open NumberField

variable {F H : Type u} [Field F] [NumberField F] [CommRing H] [HopfAlgebra F H]
  [Algebra.FiniteType F H]

/-- **Neat levels exist.** For an affine group `G` of finite type over a number field `F`, every
compact open level `U ≤ G(𝔸_{F,f})` contains a compact open level that is normal and of finite
index in `U` and is neat over an algebraic closure of `F`, hence over every field over `F`
(`TauCeti.AdelicPoints.IsNeatLevel.of_isAlgClosed`). -/
theorem exists_isNeatLevel_le {U : Subgroup (FiniteAdelicPoints (𝓞 F) F H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints (𝓞 F) F H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F H))) :
    ∃ U' ≤ U, (U'.subgroupOf U).Normal ∧ IsCompact (U' : Set (FiniteAdelicPoints (𝓞 F) F H)) ∧
      IsOpen (U' : Set (FiniteAdelicPoints (𝓞 F) F H)) ∧ U'.relIndex U ≠ 0 ∧
      IsNeatLevel (AlgebraicClosure F) U' := by
  -- Some finite place of `F` lies above `3`.
  have ⟨v, hv⟩ := HeightOneSpectrum.under_surjective ℤ (𝓞 F)
    (.ofPrime (Ideal.prime_span_singleton_iff.mpr Int.prime_three))
  have : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp hv
  have h3 : ((3 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    simpa using (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(3 : ℤ)}) 3).mp
      (Ideal.mem_span_singleton_self _)
  exact exists_isNeatLevel_le_of_mem_asIdeal Nat.prime_three h3 (by simp) hUc hUo

/-- **Arithmetic subgroups contain neat congruence subgroups of finite index.** Let `G` be an
affine group of finite type over a number field `F` and let `Γ ≤ G(F)` be an arithmetic subgroup:
one commensurable with the arithmetic group `Γ_{x,U}` of a compact open level `U`. Then there is a
compact open level `U' ≤ U`, neat over an algebraic closure of `F` and hence over every field over
`F`, such that the subgroup `Γ ∩ Γ_{x,U'}` of `Γ`, cut out by congruence conditions, has finite
index in `Γ`. -/
theorem exists_isNeatLevel_le_of_commensurable {U : Subgroup (FiniteAdelicPoints (𝓞 F) F H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints (𝓞 F) F H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F H)))
    (x : FiniteAdelicPoints (𝓞 F) F H) {Γ : Subgroup (WithConv (H →ₐ[F] F))}
    (hΓ : Γ.Commensurable (levelArithmetic x U)) :
    ∃ U' ≤ U, IsCompact (U' : Set (FiniteAdelicPoints (𝓞 F) F H)) ∧
      IsOpen (U' : Set (FiniteAdelicPoints (𝓞 F) F H)) ∧ (levelArithmetic x U').relIndex Γ ≠ 0 ∧
      IsNeatLevel (AlgebraicClosure F) U' := by
  obtain ⟨U', hU', -, hc, ho, -, hneat⟩ := exists_isNeatLevel_le hUc hUo
  exact ⟨U', hU', hc, ho,
    (hΓ.trans (commensurable_levelArithmetic x x hUc hUo hc ho)).2.relIndex_ne_zero, hneat⟩

end NumberField

end TauCeti.AdelicPoints
