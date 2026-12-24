/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Galois.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Endomorphism
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Imprimitivity
-- Proof-only: anti-self-dual endomorphisms and the self-dual endomorphisms.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
-- Proof-only: the Tate module is free of rank two, and stays finite after base change.
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
import Mathlib.RingTheory.TensorProduct.Finite
-- Proof-only: eigenspaces of a split quadratic and of anticommuting endomorphisms.
import TauCeti.LinearAlgebra.Eigenspace.Anticommute
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
-- Proof-only: a ring embedded in a formally real ring is formally real.
import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# The Tate module of a curve with complex multiplication is induced

Let `W` be an elliptic curve over a field `F` of characteristic zero, `K` a separably closed Galois
extension of `F`, `ℓ` a prime, and `V = L ⊗ T_ℓ (W⁄K)` the Tate module with coefficients extended
to a field `L` of characteristic zero over `ℤ_ℓ`. Let `H ≤ Gal(K / F)` be the subgroup of
automorphisms fixing every endomorphism of `W⁄K`; for a curve with complex multiplication by an
order in `T` this is `Gal(K / FT)`.

Suppose that `H` has index two, as happens when `F` is totally real and `W` has geometric complex
multiplication (`TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two_of_isFormallyReal`). An
anti-self-dual endomorphism `u ≠ 0` satisfies `u² = -deg u`. Suppose also that `L` contains a
square root `μ` of `-deg u`, as it does when `L` is algebraically closed; without one, `T_ℓ u` has
no eigenvector in `V`. Then `T_ℓ u` splits `V` into its eigenspaces for the two square roots `±μ`.
The automorphisms in `H` commute with `T_ℓ u`, so they preserve each eigenspace; an automorphism
outside `H` sends `u` to its dual `-u`, so it anticommutes with `T_ℓ u` and swaps the two
eigenspaces. Hence each eigenspace is a line, and `V` is induced from the character of `H` on
either of them
(`WeierstrassCurve.nonempty_equiv_ind_baseChange_tateModuleGaloisRepresentation`). This is the
Galois side of the statement that the Galois representation of a CM elliptic curve over a totally
real field is induced from a character of the Galois group of the CM extension
(`WeierstrassCurve.exists_nonempty_equiv_ind_of_isTotallyReal`).

## Main results

* `WeierstrassCurve.isCompl_eigenspace_baseChange_tateModuleMap`: if `μ ≠ 0` in `L` is a square
  root of `-deg u`, the `±μ`-eigenspaces of `T_ℓ u` are complementary.
* `WeierstrassCurve.map_eigenspace_baseChange_tateModuleMap_of_mem` and
  `WeierstrassCurve.map_eigenspace_baseChange_tateModuleMap_of_notMem`: the automorphisms in `H`
  preserve each eigenspace, those outside `H` swap them.
* `WeierstrassCurve.nonempty_equiv_ind_baseChange_tateModuleGaloisRepresentation`: when `H` has
  index two and `μ` in `L` is a square root of `-deg u`, `V` is induced from the action of `H` on
  the `μ`-eigenline.
* `WeierstrassCurve.exists_nonempty_equiv_ind_of_isFormallyReal` and
  `WeierstrassCurve.exists_nonempty_equiv_ind_of_isTotallyReal`: over a formally real field, for
  instance a totally real number field, and for `L` algebraically closed, the representation `V` of
  a curve with geometric complex multiplication is induced from a line stable under the index-two
  subgroup `H`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.2.
* J.-P. Serre, *Linear Representations of Finite Groups*, §3.3.
* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  discussion draft, 2026, §5.
-/

public section

noncomputable section

open Module TauCeti TauCeti.Isogeny

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] (W : WeierstrassCurve F)
  [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] {L : Type*} [Field L] [Algebra ℤ_[ℓ] L]

/-- **The eigenspaces of an anti-self-dual endomorphism are complementary**: the operator `T_ℓ u`
of an anti-self-dual endomorphism `u` squares to the scalar `-deg u`, so if a field `L` of
characteristic zero contains a square root `μ ≠ 0` of `-deg u`, the `μ`- and `-μ`-eigenspaces of
`T_ℓ u` on `L ⊗ T_ℓ (W⁄K)` are complementary. -/
theorem isCompl_eigenspace_baseChange_tateModuleMap [CharZero L]
    {u : Hom (W⁄K).toAffine (W⁄K).toAffine} (hu : u.dual = -u) {μ : L}
    (hμ : μ * μ = -(u.degree : L)) (hμ0 : μ ≠ 0) :
    IsCompl (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) μ)
      (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) (-μ)) := by
  refine End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero ?_ ?_
  · have hT : u.tateModuleMap ℓ * u.tateModuleMap ℓ =
        -((u.degree : ℤ) • (1 : End ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point))) := by
      simpa only [Hom.tateModuleRepresentation_apply, _root_.map_mul, _root_.map_neg,
        _root_.map_zsmul, _root_.map_one] using
        congrArg (Hom.tateModuleRepresentation ℓ (W⁄K).toAffine)
          (Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu)
    refine (sub_smul_one_mul_sub_smul_one_eq_zero_iff (R := L)
      (A := End L (TensorProduct ℤ_[ℓ] L (TateModule ℓ (W⁄K).toAffine.Point)))).mpr ?_
    rw [← LinearMap.baseChange_mul, hT]
    ext x
    simp [hμ, Nat.cast_smul_eq_nsmul]
  · rw [sub_neg_eq_add, ← two_mul]
    exact (mul_ne_zero two_ne_zero hμ0).isUnit

/-- **The automorphisms fixing every endomorphism preserve the eigenspaces** of the operator
`T_ℓ f` of an endomorphism `f` on `V = L ⊗ T_ℓ (W⁄K)`. -/
theorem map_eigenspace_baseChange_tateModuleMap_of_mem
    (f : Hom (W⁄K).toAffine (W⁄K).toAffine) (μ : L) {σ : K ≃ₐ[F] K}
    (hσ : σ ∈ (Hom.galoisAction W).ker) :
    (End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ).map
        ((W.tateModuleGaloisRepresentation ℓ).baseChange L σ) ≤
      End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ := by
  have h := Hom.tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation ℓ W f σ
  rw [(Hom.mem_ker_galoisAction W).mp hσ f] at h
  rw [Submodule.map_le_iff_le_comap, Representation.baseChange_apply]
  exact End.mapsTo_genEigenspace_of_comp _
    (by rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp]) μ 1

variable [CharZero F]

/-- On `V = L ⊗ T_ℓ (W⁄K)`, an automorphism moving some endomorphism anticommutes with the operator
`T_ℓ u` of an anti-self-dual endomorphism `u`. -/
private theorem anticommute_baseChange_tateModuleMap {u : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hu : u.dual = -u) {σ : K ≃ₐ[F] K} (hσ : σ ∉ (Hom.galoisAction W).ker) :
    (u.tateModuleMap ℓ).baseChange L * (W.tateModuleGaloisRepresentation ℓ σ).baseChange L +
      (W.tateModuleGaloisRepresentation ℓ σ).baseChange L * (u.tateModuleMap ℓ).baseChange L =
        0 := by
  have h := Hom.tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation ℓ W u σ
  rw [Hom.galoisConj_eq_dual_of_notMem_ker W hσ, hu, ← Hom.tateModuleRepresentation_apply,
    _root_.map_neg, Hom.tateModuleRepresentation_apply, LinearMap.neg_comp, neg_eq_iff_add_eq_zero]
    at h
  rw [End.mul_eq_comp, End.mul_eq_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_add, h, LinearMap.baseChange_zero]

/-- **An automorphism moving some endomorphism swaps the `±μ`-eigenspaces** of the operator
`T_ℓ u` of an anti-self-dual endomorphism `u` on `V = L ⊗ T_ℓ (W⁄K)`. -/
theorem map_eigenspace_baseChange_tateModuleMap_of_notMem
    {u : Hom (W⁄K).toAffine (W⁄K).toAffine} (hu : u.dual = -u) (μ : L) {σ : K ≃ₐ[F] K}
    (hσ : σ ∉ (Hom.galoisAction W).ker) :
    (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) μ).map
        ((W.tateModuleGaloisRepresentation ℓ).baseChange L σ) =
      End.eigenspace ((u.tateModuleMap ℓ).baseChange L) (-μ) := by
  have hσ' : σ⁻¹ ∉ (Hom.galoisAction W).ker := fun h ↦ hσ (by simpa using inv_mem h)
  refine le_antisymm ?_ fun y hy ↦ ⟨(W.tateModuleGaloisRepresentation ℓ).baseChange L σ⁻¹ y, ?_,
    Representation.self_inv_apply _ σ y⟩
  · rw [Submodule.map_le_iff_le_comap, Representation.baseChange_apply]
    exact End.mapsTo_genEigenspace_neg_of_anticommute
      (anticommute_baseChange_tateModuleMap W ℓ hu hσ) μ 1
  · rw [Representation.baseChange_apply]
    simpa using End.mapsTo_genEigenspace_neg_of_anticommute
      (anticommute_baseChange_tateModuleMap W ℓ hu hσ') (-μ) 1 hy

variable [IsSepClosed K]

/-- **The Tate module of a curve with complex multiplication is induced from an eigenline.** Let
`H` be the subgroup of automorphisms fixing every endomorphism of `W⁄K`, and suppose it has index
two. For an anti-self-dual endomorphism `u ≠ 0` and a square root `μ` of `-deg u` in a field `L` of
characteristic zero, the `μ`-eigenspace of `T_ℓ u` on `V = L ⊗ T_ℓ (W⁄K)` is a line stable under
`H`, and `V` is induced from the action of `H` on it. -/
theorem nonempty_equiv_ind_baseChange_tateModuleGaloisRepresentation [CharZero L]
    (hH : (Hom.galoisAction (K := K) W).ker.index = 2) {u : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hu : u.dual = -u) (hu0 : u ≠ 0) {μ : L} (hμ : μ * μ = -(u.degree : L)) :
    ∃ V : Subrepresentation (((W.tateModuleGaloisRepresentation ℓ).baseChange L).comp
        (Hom.galoisAction (K := K) W).ker.subtype),
      V.toSubmodule = End.eigenspace ((u.tateModuleMap ℓ).baseChange L) μ ∧
        finrank L V.toSubmodule = 1 ∧
        Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
          (Representation.ind (A := V.toSubmodule) (Hom.galoisAction (K := K) W).ker.subtype
            V.toRepresentation)) := by
  -- The rank of the Tate module is stated with classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hℓ : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have := (W⁄K).free_tateModule hℓ
  have := (W⁄K).finite_tateModule hℓ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_eq_neg, Nat.cast_eq_zero, Hom.degree_eq_zero_iff] at hμ
    exact hu0 hμ
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ (Hom.galoisAction (K := K) W).ker := by
    by_contra! h
    rw [← Subgroup.eq_top_iff', ← Subgroup.index_eq_one] at h
    omega
  have hcompl := isCompl_eigenspace_baseChange_tateModuleMap W ℓ hu hμ hμ0
  rw [← map_eigenspace_baseChange_tateModuleMap_of_notMem W ℓ hu μ hσ] at hcompl
  let V : Subrepresentation (((W.tateModuleGaloisRepresentation ℓ).baseChange L).comp
      (Hom.galoisAction (K := K) W).ker.subtype) :=
    ⟨_, fun τ _ hv ↦ map_eigenspace_baseChange_tateModuleMap_of_mem W ℓ u μ τ.property ⟨_, hv, rfl⟩⟩
  refine ⟨V, rfl, ?_, Subrepresentation.nonempty_equiv_ind_of_isCompl_map hH V hcompl⟩
  -- the two eigenspaces have the same dimension and together span the plane `L ⊗ T_ℓ (W⁄K)`
  have h2 := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [← (Submodule.equivMapOfInjective _
    (Representation.apply_bijective _ σ).injective _).finrank_eq, finrank_baseChange,
    (W⁄K).finrank_tateModule hℓ] at h2
  -- `V.toSubmodule` is the `μ`-eigenspace by construction
  exact (by omega : finrank L (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) μ) = 1)

/-- **Over a formally real field, the Tate module of a curve with geometric complex multiplication
is induced.** Let `F` be formally real, for instance a totally real number field, `K` a separably
closed Galois extension of `F`, and suppose that some endomorphism of `W⁄K` is not an integer.
Then the automorphisms fixing every endomorphism form a subgroup `H` of index two, and for every
algebraically closed field `L` of characteristic zero over `ℤ_ℓ`, `L ⊗ T_ℓ (W⁄K)` is induced from
a line stable under `H`. -/
theorem exists_nonempty_equiv_ind_of_isFormallyReal [IsGalois F K] [IsFormallyReal F] [CharZero L]
    [IsAlgClosed L] {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom (W⁄K).toAffine (W⁄K).toAffine)) :
    (Hom.galoisAction (K := K) W).ker.index = 2 ∧
      ∃ V : Subrepresentation (((W.tateModuleGaloisRepresentation ℓ).baseChange L).comp
          (Hom.galoisAction (K := K) W).ker.subtype),
        finrank L V.toSubmodule = 1 ∧
          Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
            (Representation.ind (A := V.toSubmodule) (Hom.galoisAction (K := K) W).ker.subtype
            V.toRepresentation)) := by
  have hH := Hom.index_ker_galoisAction_eq_two_of_isFormallyReal W hf
  -- `u = f - f̂` is anti-self-dual and nonzero, and `-deg u` has a square root in `L`
  have hu : (f - f.dual).dual = -(f - f.dual) := by rw [Hom.dual_sub, Hom.dual_dual, neg_sub]
  have hu0 : f - f.dual ≠ 0 := fun h ↦ hf (Hom.dual_eq_self_iff.mp (sub_eq_zero.mp h).symm)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-((f - f.dual).degree : L)) two_pos
  obtain ⟨V, -, hV, e⟩ := nonempty_equiv_ind_baseChange_tateModuleGaloisRepresentation W ℓ hH hu
    hu0 (by rw [← hμ, sq])
  exact ⟨hH, V, hV, e⟩

/-- **The Tate module of a CM elliptic curve over a totally real field is induced** (Galois half
of Le Hung, §5): for an elliptic curve `W` with geometric complex multiplication over a totally
real number field `F`, the automorphisms of the separable closure fixing every geometric
endomorphism form a subgroup `H` of index two, and for every algebraically closed field `L` of
characteristic zero over `ℤ_ℓ`, `L ⊗ T_ℓ W` is induced from a line stable under `H`. -/
theorem exists_nonempty_equiv_ind_of_isTotallyReal [NumberField F] [NumberField.IsTotallyReal F]
    [DecidableEq (SeparableClosure F)] [CharZero L] [IsAlgClosed L] (hW : W.HasGeometricCM) :
    (Hom.galoisAction (K := SeparableClosure F) W).ker.index = 2 ∧
      ∃ V : Subrepresentation
          (((W.tateModuleGaloisRepresentation (K := SeparableClosure F) ℓ).baseChange L).comp
            (Hom.galoisAction (K := SeparableClosure F) W).ker.subtype),
        finrank L V.toSubmodule = 1 ∧
          Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
            (Representation.ind (A := V.toSubmodule)
              (Hom.galoisAction (K := SeparableClosure F) W).ker.subtype V.toRepresentation)) := by
  -- a totally real field embeds into `ℝ`, so it is formally real
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have : IsFormallyReal F := IsFormallyReal.of_injective
    (NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w))
    (RingHom.injective _)
  obtain ⟨f, hf⟩ := hasGeometricCM_iff.mp hW
  exact exists_nonempty_equiv_ind_of_isFormallyReal W ℓ hf

end WeierstrassCurve
