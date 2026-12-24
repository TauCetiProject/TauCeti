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
public import TauCeti.RepresentationTheory.Induction.Imprimitivity
-- Proof-only: the eigenspace of an operator commuting with a representation.
import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace
-- Proof-only: anti-self-dual endomorphisms and the self-dual endomorphisms.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
-- Proof-only: the determinant of `T_ℓ f` is the degree of `f`.
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant
import Mathlib.LinearAlgebra.Charpoly.BaseChange
-- Proof-only: the Tate module is free of rank two, and stays finite after base change.
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
import Mathlib.RingTheory.TensorProduct.Finite
-- Proof-only: eigenspaces of a split quadratic and of anticommuting endomorphisms.
import TauCeti.LinearAlgebra.Eigenspace.Anticommute
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
-- Proof-only: a formally real field has characteristic zero.
import Mathlib.Algebra.Ring.Semireal.Basic
-- Proof-only: a totally real number field is formally real.
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The Tate module of a curve with complex multiplication is induced

Let `W` be an elliptic curve over a field `F` of characteristic zero, `K` a separably closed Galois
extension of `F`, `ℓ` a prime, and `V = L ⊗ T_ℓ (W⁄K)` the Tate module with coefficients extended
to a field `L` of characteristic not two over `ℤ_ℓ`. Let `H ≤ Gal(K / F)` be the subgroup of
automorphisms fixing every endomorphism of `W⁄K`. Informally, for a curve with complex
multiplication by an order in `T` this is `Gal(K / FT)`; that identification is not proved here.

Suppose that `H` has index two, as happens when `F` is totally real and `W` has geometric complex
multiplication (`TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two_of_isFormallyReal`). An
anti-self-dual endomorphism `u` satisfies `u² = -deg u`. Suppose also that `L` contains a square
root `μ ≠ 0` of `-deg u`, as it does when `u ≠ 0` and `L` is algebraically closed of characteristic
zero; without a square root, `T_ℓ u` has no eigenvector in `V`. Then `T_ℓ u` splits `V` into its
eigenspaces for the two square roots `±μ`. The automorphisms in `H` commute with `T_ℓ u`, so they
preserve each eigenspace; an automorphism outside `H` sends `u` to its dual `-u`, so it anticommutes
with `T_ℓ u` and swaps the two eigenspaces. Hence each eigenspace is a line, and `V` is induced from
the action of `H` on either of them
(`WeierstrassCurve.nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation`). In particular, the
Galois representation of a CM elliptic curve over a totally real field is induced from such an
eigenline
(`WeierstrassCurve.HasGeometricCM.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation`).

## Main definitions

* `WeierstrassCurve.tateModuleEigenspaceSubrepresentation`: the `μ`-eigenspace of `T_ℓ f` on `V` as
  a representation of `H`.

## Main results

* `WeierstrassCurve.isCompl_eigenspace_baseChange_tateModuleMap`: if `μ ≠ 0` in `L` is a square
  root of `-deg u`, the `±μ`-eigenspaces of `T_ℓ u` are complementary.
* `WeierstrassCurve.finrank_eigenspace_baseChange_tateModuleMap`: over a separably closed field,
  each of them is a line.
* `WeierstrassCurve.map_eigenspace_baseChange_tateModuleMap_of_notMem`: the automorphisms outside
  `H` swap the two eigenspaces.
* `WeierstrassCurve.nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation`: when `H` has index
  two and `μ ≠ 0` in `L` is a square root of `-deg u`, `V` is induced from the action of `H` on the
  `μ`-eigenspace of `T_ℓ u`.
* Over a formally real field and for `L` algebraically closed of characteristic zero, `V` is induced
  from an eigenline of `T_ℓ (f - f̂)`, for every endomorphism `f` which is not an integer:
`WeierstrassCurve.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal`
* In particular, `V` is induced from such an eigenline for a curve with geometric complex
  multiplication over a totally real number field:
  `WeierstrassCurve.HasGeometricCM.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation`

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

section Eigenspaces

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (ℓ : ℕ)
  [Fact ℓ.Prime] {L : Type*} [Field L] [Algebra ℤ_[ℓ] L]

/-- **The eigenspaces of an anti-self-dual endomorphism are complementary**: for an anti-self-dual
endomorphism `u` and a square root `μ ≠ 0` of `-deg u` in a field `L` of characteristic not two,
the `μ`- and `-μ`-eigenspaces of `T_ℓ u` on `L ⊗ T_ℓ W` are complementary. -/
theorem isCompl_eigenspace_baseChange_tateModuleMap (h2 : (2 : L) ≠ 0)
    {u : Hom W.toAffine W.toAffine} (hu : u.dual = -u) {μ : L}
    (hμ : μ * μ = -(u.degree : L)) (hμ0 : μ ≠ 0) :
    IsCompl (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) μ)
      (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) (-μ)) := by
  refine End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero ?_ ?_
  · have hT : u.tateModuleMap ℓ * u.tateModuleMap ℓ =
        -((u.degree : ℤ) • (1 : End ℤ_[ℓ] (TateModule ℓ W.toAffine.Point))) := by
      have h := congrArg (Hom.tateModuleRepresentation ℓ W.toAffine)
        (Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu)
      simpa only [_root_.map_mul, _root_.map_neg, _root_.map_zsmul, _root_.map_one,
        Hom.tateModuleRepresentation_apply] using h
    refine (sub_smul_one_mul_sub_smul_one_eq_zero_iff (R := L)
      (A := End L (TensorProduct ℤ_[ℓ] L (TateModule ℓ W.toAffine.Point)))).mpr ?_
    rw [← LinearMap.baseChange_mul, hT]
    ext x
    simp [hμ, Nat.cast_smul_eq_nsmul]
  · rw [sub_neg_eq_add, ← two_mul]
    exact (mul_ne_zero h2 hμ0).isUnit

/-- **The eigenspaces of an anti-self-dual endomorphism are lines**: for an anti-self-dual
endomorphism `u` of an elliptic curve `W` over a separably closed field in which `ℓ` is invertible,
and a square root `μ ≠ 0` of `-deg u` in a field `L` of characteristic not two, the `μ`-eigenspace
of `T_ℓ u` on `L ⊗ T_ℓ W` is a line. -/
theorem finrank_eigenspace_baseChange_tateModuleMap [IsSepClosed K] (hℓ : (ℓ : K) ≠ 0)
    (h2 : (2 : L) ≠ 0) {u : Hom W.toAffine W.toAffine} (hu : u.dual = -u) {μ : L}
    (hμ : μ * μ = -(u.degree : L)) (hμ0 : μ ≠ 0) :
    finrank L (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) μ) = 1 := by
  -- The rank of the Tate module is stated with classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have := W.free_tateModule hℓ
  have := W.finite_tateModule hℓ
  have h2V : finrank L (TensorProduct ℤ_[ℓ] L (TateModule ℓ W.toAffine.Point)) = 2 := by
    rw [finrank_baseChange, W.finrank_tateModule hℓ]
  -- `T_ℓ u` is not a scalar `ν` with `ν² = -deg u`, since its determinant is `deg u ≠ -deg u`
  have hne {ν : L} (hν : ν * ν = -(u.degree : L)) :
      End.eigenspace ((u.tateModuleMap ℓ).baseChange L) ν ≠ ⊤ := by
    intro htop
    have hdet : (u.tateModuleMap ℓ).baseChange L = ν • LinearMap.id :=
      LinearMap.ext fun v ↦ End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top)
    replace hdet := congrArg LinearMap.det hdet
    rw [LinearMap.det_baseChange, Hom.det_tateModuleMap hℓ, LinearMap.det_smul, LinearMap.det_id,
      h2V, mul_one, sq, hν, map_natCast, eq_neg_iff_add_eq_zero, ← two_mul] at hdet
    refine hμ0 (mul_self_eq_zero.mp ?_)
    rw [hμ, (mul_eq_zero.mp hdet).resolve_left h2, neg_zero]
  have hcompl := isCompl_eigenspace_baseChange_tateModuleMap W ℓ h2 hu hμ hμ0
  have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
  have h₁ := Submodule.finrank_lt (hne hμ)
  have h₂ := Submodule.finrank_lt (hne ((neg_mul_neg μ μ).trans hμ))
  omega

end Eigenspaces

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] (W : WeierstrassCurve F)
  [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] {L : Type*} [Field L] [Algebra ℤ_[ℓ] L]

/-- On `V = L ⊗ T_ℓ (W⁄K)`, an automorphism fixing every endomorphism commutes with the operator
`T_ℓ f` of an endomorphism `f`. -/
private theorem commute_baseChange_tateModuleMap (f : Hom (W⁄K).toAffine (W⁄K).toAffine)
    {σ : K ≃ₐ[F] K} (hσ : σ ∈ (Hom.galoisAction K W).ker) :
    Commute ((f.tateModuleMap ℓ).baseChange L)
      ((W.tateModuleGaloisRepresentation ℓ).baseChange L σ) := by
  have h := Hom.tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation ℓ W W f σ
  rw [(Hom.mem_ker_galoisAction W).mp hσ f] at h
  rw [commute_iff_eq, Representation.baseChange_apply, End.mul_eq_comp, End.mul_eq_comp,
    ← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp]

/-- **The `μ`-eigenspace of `T_ℓ f` as a subrepresentation**: for an endomorphism `f` of `W⁄K`, the
`μ`-eigenspace of `T_ℓ f` on `V = L ⊗ T_ℓ (W⁄K)`, with the action of the subgroup of automorphisms
fixing every endomorphism of `W⁄K`. -/
def tateModuleEigenspaceSubrepresentation (f : Hom (W⁄K).toAffine (W⁄K).toAffine) (μ : L) :
    Subrepresentation (((W.tateModuleGaloisRepresentation ℓ).baseChange L).comp
      (Hom.galoisAction K W).ker.subtype) :=
  Representation.genEigenspaceSubrepresentation _
    (fun σ ↦ commute_baseChange_tateModuleMap W ℓ f σ.property) μ 1

/-- The submodule underlying the `μ`-eigensubrepresentation of `T_ℓ f` is the `μ`-eigenspace of
`T_ℓ f`. -/
@[simp]
theorem toSubmodule_tateModuleEigenspaceSubrepresentation
    (f : Hom (W⁄K).toAffine (W⁄K).toAffine) (μ : L) :
    (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toSubmodule =
      End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ :=
  Representation.toSubmodule_genEigenspaceSubrepresentation _ _ μ 1

/-- A vector lies in the `μ`-eigensubrepresentation of `T_ℓ f` exactly when `T_ℓ f` multiplies it
by `μ`. -/
@[simp]
theorem mem_tateModuleEigenspaceSubrepresentation {f : Hom (W⁄K).toAffine (W⁄K).toAffine} {μ : L}
    {v : TensorProduct ℤ_[ℓ] L (TateModule ℓ (W⁄K).toAffine.Point)} :
    v ∈ W.tateModuleEigenspaceSubrepresentation ℓ f μ ↔
      (f.tateModuleMap ℓ).baseChange L v = μ • v :=
  Representation.mem_genEigenspaceSubrepresentation.trans End.mem_eigenspace_iff

section CharZero

variable [CharZero F]

/-- On `V = L ⊗ T_ℓ (W⁄K)`, an automorphism moving some endomorphism anticommutes with the operator
`T_ℓ u` of an anti-self-dual endomorphism `u`. -/
private theorem anticommute_baseChange_tateModuleMap {u : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hu : u.dual = -u) {σ : K ≃ₐ[F] K} (hσ : σ ∉ (Hom.galoisAction K W).ker) :
    (u.tateModuleMap ℓ).baseChange L * (W.tateModuleGaloisRepresentation ℓ σ).baseChange L +
      (W.tateModuleGaloisRepresentation ℓ σ).baseChange L * (u.tateModuleMap ℓ).baseChange L =
        0 := by
  have h := Hom.tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation ℓ W W u σ
  rw [Hom.galoisConj_eq_dual_of_notMem_ker W hσ, hu, Hom.tateModuleMap_neg, LinearMap.neg_comp,
    neg_eq_iff_add_eq_zero] at h
  rw [End.mul_eq_comp, End.mul_eq_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_add, h, LinearMap.baseChange_zero]

/-- **An automorphism moving some endomorphism swaps the `±μ`-eigenspaces** of the operator
`T_ℓ u` of an anti-self-dual endomorphism `u` on `V = L ⊗ T_ℓ (W⁄K)`. -/
theorem map_eigenspace_baseChange_tateModuleMap_of_notMem
    {u : Hom (W⁄K).toAffine (W⁄K).toAffine} (hu : u.dual = -u) (μ : L) {σ : K ≃ₐ[F] K}
    (hσ : σ ∉ (Hom.galoisAction K W).ker) :
    (End.eigenspace ((u.tateModuleMap ℓ).baseChange L) μ).map
        ((W.tateModuleGaloisRepresentation ℓ).baseChange L σ) =
      End.eigenspace ((u.tateModuleMap ℓ).baseChange L) (-μ) := by
  have h := anticommute_baseChange_tateModuleMap (L := L) W ℓ hu hσ
  rw [← Representation.baseChange_apply] at h
  exact End.map_genEigenspace_of_anticommute
    (LinearEquiv.ofBijective _ (Representation.apply_bijective _ σ)) h μ 1

/-- **The Tate module of a curve with complex multiplication is induced from an eigenline.** Let
`H` be the subgroup of automorphisms fixing every endomorphism of `W⁄K`, and suppose it has index
two. For an anti-self-dual endomorphism `u` and a square root `μ ≠ 0` of `-deg u` in a field `L` of
characteristic not two, `L ⊗ T_ℓ (W⁄K)` is induced from the action of `H` on the `μ`-eigenspace of
`T_ℓ u`, which is a line when `K` is separably closed
(`WeierstrassCurve.finrank_eigenspace_baseChange_tateModuleMap`). -/
theorem nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation (h2 : (2 : L) ≠ 0)
    (hH : (Hom.galoisAction K W).ker.index = 2) {u : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hu : u.dual = -u) {μ : L} (hμ : μ * μ = -(u.degree : L)) (hμ0 : μ ≠ 0) :
    Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
      (Representation.ind (A := (W.tateModuleEigenspaceSubrepresentation ℓ u μ).toSubmodule)
        (Hom.galoisAction K W).ker.subtype
        (W.tateModuleEigenspaceSubrepresentation ℓ u μ).toRepresentation)) := by
  obtain ⟨σ, hσ⟩ := SetLike.exists_notMem_of_ne_top (Hom.galoisAction K W).ker
    fun h ↦ by simp [h] at hH
  -- `σ` swaps the two complementary eigenspaces
  refine Subrepresentation.nonempty_equiv_ind_of_isCompl_map (g := σ) hH _ ?_
  rw [toSubmodule_tateModuleEigenspaceSubrepresentation,
    map_eigenspace_baseChange_tateModuleMap_of_notMem W ℓ hu μ hσ]
  exact isCompl_eigenspace_baseChange_tateModuleMap (W⁄K) ℓ h2 hu hμ hμ0

end CharZero

/-- **Over a formally real field, the Tate module of a curve with geometric complex multiplication
is induced from an eigenline.** Let `F` be formally real, for instance a totally real number field,
`K` a separably closed Galois extension of `F`, and `f` an endomorphism of `W⁄K` which is not an
integer. Then the automorphisms fixing every endomorphism form a subgroup `H` of index two, and for
every algebraically closed field `L` of characteristic zero over `ℤ_ℓ` there is a square root `μ`
of `-deg (f - f̂)` in `L` such that the `μ`-eigenspace of `T_ℓ (f - f̂)` on `L ⊗ T_ℓ (W⁄K)` is a
line and `L ⊗ T_ℓ (W⁄K)` is induced from the action of `H` on it. -/
theorem exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal
    [IsSepClosed K] [IsGalois F K] [IsFormallyReal F] [CharZero L] [IsAlgClosed L]
    {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom (W⁄K).toAffine (W⁄K).toAffine)) :
    (Hom.galoisAction K W).ker.index = 2 ∧
      ∃ μ : L, μ * μ = -((f - f.dual).degree : L) ∧
        finrank L (W.tateModuleEigenspaceSubrepresentation ℓ (f - f.dual) μ).toSubmodule = 1 ∧
        Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
          (Representation.ind
            (A := (W.tateModuleEigenspaceSubrepresentation ℓ (f - f.dual) μ).toSubmodule)
            (Hom.galoisAction K W).ker.subtype
            (W.tateModuleEigenspaceSubrepresentation ℓ (f - f.dual) μ).toRepresentation)) := by
  have : CharZero F := inferInstance
  have hH := Hom.index_ker_galoisAction_eq_two_of_isFormallyReal W hf
  -- `u = f - f̂` is anti-self-dual and nonzero, and `-deg u` has a square root in `L`, also nonzero
  have hu : (f - f.dual).dual = -(f - f.dual) := by rw [Hom.dual_sub, Hom.dual_dual, neg_sub]
  have hu0 : f - f.dual ≠ 0 := fun h ↦ hf (Hom.dual_eq_self_iff.mp (sub_eq_zero.mp h).symm)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-((f - f.dual).degree : L)) two_pos
  rw [sq] at hμ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_eq_neg, Nat.cast_eq_zero, Hom.degree_eq_zero_iff] at hμ
    exact hu0 hμ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  refine ⟨hH, μ, hμ, ?_,
    nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation W ℓ two_ne_zero hH hu hμ hμ0⟩
  rw [toSubmodule_tateModuleEigenspaceSubrepresentation]
  exact finrank_eigenspace_baseChange_tateModuleMap (W⁄K) ℓ
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) two_ne_zero hu hμ hμ0

variable {W} in
/-- **The Tate module of a CM elliptic curve over a totally real field is induced from an
eigenline.** Let `W` be an elliptic curve with geometric complex multiplication over a totally real
number field `F`, and `L` an algebraically closed field of characteristic zero over `ℤ_ℓ`. The
automorphisms of the separable closure fixing every geometric endomorphism form a subgroup `H` of
index two, and there are a geometric endomorphism `f` which is not an integer and a square root `μ`
of `-deg (f - f̂)` in `L` such that the `μ`-eigenspace of `T_ℓ (f - f̂)` on `L ⊗ T_ℓ W` is a line
and `L ⊗ T_ℓ W` is induced from the action of `H` on it. By
`WeierstrassCurve.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal`
any `f` which is not an integer will do. Compare Le Hung, §5, where the character of `H` on the line
is moreover identified with the realisation of an algebraic Hecke character; that is not proved
here. -/
theorem HasGeometricCM.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation
    [NumberField F] [NumberField.IsTotallyReal F] [DecidableEq (SeparableClosure F)]
    [CharZero L] [IsAlgClosed L] (hW : W.HasGeometricCM) :
    (Hom.galoisAction (SeparableClosure F) W).ker.index = 2 ∧
      ∃ f : W.GeometricEnd, f ∉ Set.range ((↑) : ℤ → W.GeometricEnd) ∧
        ∃ μ : L, μ * μ = -((f - f.dual).degree : L) ∧
          finrank L (W.tateModuleEigenspaceSubrepresentation ℓ (f - f.dual) μ).toSubmodule = 1 ∧
          Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
            (Representation.ind
              (A := (W.tateModuleEigenspaceSubrepresentation ℓ (f - f.dual) μ).toSubmodule)
              (Hom.galoisAction (SeparableClosure F) W).ker.subtype
              (W.tateModuleEigenspaceSubrepresentation ℓ (f - f.dual) μ).toRepresentation)) := by
  obtain ⟨f, hf⟩ := hasGeometricCM_iff.mp hW
  exact (exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal
    (L := L) W ℓ hf).imp_right fun h ↦ ⟨f, hf, h⟩

end WeierstrassCurve
