/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Galois.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Endomorphism
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.Imprimitivity
-- Proof-only: the eigenspace of an operator commuting with a representation.
import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace
-- Proof-only: the characteristic polynomial, and the self-dual endomorphisms.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
-- Proof-only: the determinant of `T_ℓ f` is the degree of `f`.
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant
import Mathlib.LinearAlgebra.Charpoly.BaseChange
-- Proof-only: the commutant of a non-scalar `2 × 2` matrix is commutative.
import TauCeti.LinearAlgebra.Matrix.Commute
-- Proof-only: the Tate module is free of rank two, and stays finite after base change.
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
import Mathlib.RingTheory.TensorProduct.Finite
-- Proof-only: eigenspaces of a split quadratic, and of intertwined endomorphisms.
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Eigenspace.Transport
-- Proof-only: a split quadratic has two roots with the given sum and product.
import TauCeti.Algebra.QuadraticDiscriminant
-- Proof-only: `F` is the fixed field of `Aut(K / F)` for `K` algebraically closed.
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
-- Proof-only: a formally real field has characteristic zero.
import Mathlib.Algebra.Ring.Semireal.Basic

/-!
# The Tate module of a curve with complex multiplication is induced

Let `W` be an elliptic curve over a field `F` of characteristic zero, `K` a separably closed
extension of `F`, `ℓ` a prime, and `V = L ⊗ T_ℓ (W⁄K)` the Tate module with coefficients extended
to a commutative `ℤ_ℓ`-algebra `L`. Let `H ≤ Gal(K / F)` be the subgroup of automorphisms fixing
every endomorphism of `W⁄K`. Informally, for a curve with complex multiplication by an order in `T`
this is `Gal(K / FT)`; that identification is not proved here.

Suppose that `H` has index two, as happens when `F` is formally real, for instance a totally real
number field, and `W` has geometric complex multiplication
(`TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two_of_isFormallyReal`). An endomorphism `f` is a
root of its characteristic polynomial `X² - t X + deg f`, where `t` is its trace, written in Lean as
the degree polarisation of `f` and `1`. Suppose also that this polynomial splits in `L` with roots
`μ` and `ν` whose difference is invertible, as it does when `f` is not an integer and `L` is an
algebraically closed field of characteristic zero; if `L` is a field in which the polynomial has no
root, then `T_ℓ f` has no eigenvector in `V`. Then `T_ℓ f` splits `V` into its eigenspaces for `μ`
and `ν`. Every automorphism `σ` carries the `μ`-eigenspace of `T_ℓ f` onto that of `T_ℓ (f^σ)`. The
automorphisms in `H` fix `f`, so they preserve each eigenspace; an automorphism outside `H` sends
`f` to its dual `t - f`, so it swaps the two eigenspaces. Hence `V` is induced from the action of
`H` on either of them (`WeierstrassCurve.nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation`),
and each of them is a line when `L` is a field, `K` is separably closed and `ℓ` is invertible in `K`
(`WeierstrassCurve.finrank_eigenspace_baseChange_tateModuleMap`). In particular, the Galois
representation of a CM elliptic curve over a formally real field, such as a totally real number
field, is induced from such an eigenline
(`WeierstrassCurve.HasGeometricCM.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation`).

## Main definitions

* `WeierstrassCurve.tateModuleEigenspaceSubrepresentation`: the `μ`-eigenspace of `T_ℓ f` on `V` as
  a representation of `H`.

## Main results

* `WeierstrassCurve.tateModuleMap_mem_range_algebraMap_iff`: over a separably closed field in which
  `ℓ` is invertible, `T_ℓ f` is a scalar exactly when `f` is an integer.
* `WeierstrassCurve.commute_tateModuleGaloisRepresentation_of_galoisConj_eq_self`: the automorphisms
  fixing an endomorphism which is not an integer commute on `T_ℓ (W⁄K)`.
* `WeierstrassCurve.isCompl_eigenspace_baseChange_tateModuleMap`: if `X² - t X + deg f` has roots
  `μ` and `ν` in `L` and `μ - ν` is a unit, the `μ`- and `ν`-eigenspaces of `T_ℓ f` are
  complementary.
* `WeierstrassCurve.finrank_eigenspace_baseChange_tateModuleMap`: if moreover `L` is a field and the
  curve is over a separably closed field in which `ℓ` is invertible, each of them is a line.
* `WeierstrassCurve.map_eigenspace_baseChange_tateModuleMap`: an automorphism `σ` carries the
  `μ`-eigenspace of `T_ℓ f` onto the `μ`-eigenspace of `T_ℓ (f^σ)`.
* `WeierstrassCurve.map_eigenspace_baseChange_tateModuleMap_of_notMem`: the automorphisms outside
  `H` swap the `μ`- and `ν`-eigenspaces of `T_ℓ f`.
* `WeierstrassCurve.nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation`: when `H` has index
  two, `X² - t X + deg f` has roots `μ` and `ν` in `L` and `μ - ν` is a unit, `V` is induced from
  the action of `H` on the `μ`-eigenspace of `T_ℓ f`.
* Over a formally real field and for `L` algebraically closed of characteristic zero, `V` is induced
  from an eigenline of `T_ℓ f`, for every endomorphism `f` which is not an integer:
`WeierstrassCurve.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal`
* In particular, `V` is induced from such an eigenline for a curve with geometric complex
  multiplication over a formally real field, such as a totally real number field:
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
  [Fact ℓ.Prime] {L : Type*}

/-- **The two eigenspaces of an endomorphism are complementary**: if the characteristic polynomial
`X² - t X + deg f` of an endomorphism `f`, with `t` its trace, has roots `μ` and `ν` in a
commutative `ℤ_ℓ`-algebra `L`, in the sense that `μ + ν = t` and `μ * ν = deg f`, and `μ - ν` is a
unit, then the `μ`- and `ν`-eigenspaces of `T_ℓ f` on `L ⊗ T_ℓ W` are complementary. -/
theorem isCompl_eigenspace_baseChange_tateModuleMap [CommRing L] [Algebra ℤ_[ℓ] L]
    (f : Hom W.toAffine W.toAffine) {μ ν : L}
    (hadd : μ + ν =
      (QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1 : ℤ))
    (hmul : μ * ν = f.degree) (hsub : IsUnit (μ - ν)) :
    IsCompl (End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ)
      (End.eigenspace ((f.tateModuleMap ℓ).baseChange L) ν) := by
  refine End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero ?_ hsub
  have hT := congrArg (Hom.tateModuleMapRingHom ℓ W.toAffine)
    (Hom.mul_self_eq_polar_smul_sub_degree f)
  simp only [_root_.map_mul, _root_.map_sub, _root_.map_zsmul, _root_.map_one,
    Hom.tateModuleMapRingHom_apply] at hT
  refine (sub_smul_one_mul_sub_smul_one_eq_zero_iff (R := L)
    (A := End L (TensorProduct ℤ_[ℓ] L (TateModule ℓ W.toAffine.Point)))).mpr ?_
  rw [← LinearMap.baseChange_mul, hT, hadd, hmul]
  ext x
  simp [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]

/-- **If `T_ℓ f` acts by a scalar `c` on `L ⊗ T_ℓ W`, then `2 c` is the trace of `f`**, for an
endomorphism `f` of an elliptic curve `W` over a separably closed field in which `ℓ` is invertible
and a commutative `ℤ_ℓ`-algebra `L`. -/
theorem two_mul_eq_polar_of_baseChange_tateModuleMap_eq_smul [IsSepClosed K] [CommRing L]
    [Algebra ℤ_[ℓ] L] (hℓ : (ℓ : K) ≠ 0) (f : Hom W.toAffine W.toAffine) {c : L}
    (hf : (f.tateModuleMap ℓ).baseChange L = c • LinearMap.id) :
    2 * c = (QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1 : ℤ) := by
  nontriviality L
  -- The rank of the Tate module is stated with classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have := W.free_tateModule hℓ
  have := W.finite_tateModule hℓ
  have h2V : finrank L (TensorProduct ℤ_[ℓ] L (TateModule ℓ W.toAffine.Point)) = 2 := by
    rw [finrank_baseChange, W.finrank_tateModule hℓ]
  -- compare the determinants of `T_ℓ f` and `T_ℓ (f + 1)`
  have hf1 : ((f + 1).tateModuleMap ℓ).baseChange L = (c + 1) • LinearMap.id := by
    rw [Hom.tateModuleMap_add, Hom.one_def, Hom.tateModuleMap_id, LinearMap.baseChange_add, hf,
      LinearMap.baseChange_id, add_smul, one_smul]
  have hdet := congrArg LinearMap.det hf
  have hdet1 := congrArg LinearMap.det hf1
  rw [LinearMap.det_baseChange, Hom.det_tateModuleMap hℓ, LinearMap.det_smul, LinearMap.det_id,
    h2V, map_natCast] at hdet hdet1
  rw [QuadraticMap.polar, Hom.one_def, Hom.degree_id, ← Hom.one_def]
  push_cast
  linear_combination hdet - hdet1

/-- **An endomorphism acts on the Tate module by a scalar exactly when it is an integer**, over a
separably closed field in which `ℓ` is invertible. -/
theorem tateModuleMap_mem_range_algebraMap_iff [IsSepClosed K] (hℓ : (ℓ : K) ≠ 0)
    {f : Hom W.toAffine W.toAffine} :
    f.tateModuleMap ℓ ∈
        Set.range (algebraMap ℤ_[ℓ] (End ℤ_[ℓ] (TateModule ℓ W.toAffine.Point))) ↔
      f ∈ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine) := by
  constructor
  · rintro ⟨c, hc⟩
    have hf : (f.tateModuleMap ℓ).baseChange ℤ_[ℓ] = c • LinearMap.id := by
      rw [← hc, Module.algebraMap_end_eq_smul_id, LinearMap.baseChange_smul,
        LinearMap.baseChange_id]
    have htr := two_mul_eq_polar_of_baseChange_tateModuleMap_eq_smul W ℓ hℓ f hf
    -- the determinant of `T_ℓ f = c` gives `deg f = c²`, so `t² = 4 deg f`
    have hdet : c ^ 2 = f.degree := by
      -- The rank of the Tate module is stated with classical decidable equality on `K`.
      obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) :=
        Subsingleton.elim _ _
      classical
      have := W.free_tateModule hℓ
      have := W.finite_tateModule hℓ
      rw [← Hom.det_tateModuleMap hℓ, ← hc, Module.algebraMap_end_eq_smul_id, LinearMap.det_smul,
        LinearMap.det_id, mul_one, W.finrank_tateModule hℓ]
    refine Hom.sq_polar_degree_eq_four_mul_degree_iff.mp (Int.cast_injective (α := ℤ_[ℓ]) ?_)
    push_cast at htr ⊢
    rw [← hdet, ← htr]
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [← Hom.tateModuleMapRingHom_apply, _root_.map_intCast, _root_.map_intCast]⟩

/-- **The eigenspaces of an endomorphism are lines**: if the characteristic polynomial
`X² - t X + deg f` of an endomorphism `f` of an elliptic curve `W` over a separably closed field in
which `ℓ` is invertible has distinct roots `μ` and `ν` in a field `L` over `ℤ_ℓ`, then the
`μ`-eigenspace of `T_ℓ f` on `L ⊗ T_ℓ W` is a line. -/
theorem finrank_eigenspace_baseChange_tateModuleMap [IsSepClosed K] [Field L] [Algebra ℤ_[ℓ] L]
    (hℓ : (ℓ : K) ≠ 0) (f : Hom W.toAffine W.toAffine) {μ ν : L}
    (hadd : μ + ν =
      (QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1 : ℤ))
    (hmul : μ * ν = f.degree) (hne : μ ≠ ν) :
    finrank L (End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ) = 1 := by
  -- The rank of the Tate module is stated with classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have := W.free_tateModule hℓ
  have := W.finite_tateModule hℓ
  have h2V : finrank L (TensorProduct ℤ_[ℓ] L (TateModule ℓ W.toAffine.Point)) = 2 := by
    rw [finrank_baseChange, W.finrank_tateModule hℓ]
  -- if `T_ℓ f` is a scalar `c`, then `2c = t = μ + ν`
  have hscalar {c : L} (hc : End.eigenspace ((f.tateModuleMap ℓ).baseChange L) c = ⊤) :
      2 * c = μ + ν :=
    hadd ▸ two_mul_eq_polar_of_baseChange_tateModuleMap_eq_smul W ℓ hℓ f
      (LinearMap.ext fun v ↦ by
        rw [LinearMap.smul_apply, LinearMap.id_apply, ← End.mem_eigenspace_iff, hc]
        exact Submodule.mem_top)
  have hadd' := Submodule.finrank_add_eq_of_isCompl
    (isCompl_eigenspace_baseChange_tateModuleMap W ℓ f hadd hmul (sub_ne_zero.mpr hne).isUnit)
  have hμ : End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ ≠ ⊤ := fun h ↦
    hne (by linear_combination hscalar h)
  have hν : End.eigenspace ((f.tateModuleMap ℓ).baseChange L) ν ≠ ⊤ := fun h ↦
    hne (by linear_combination -hscalar h)
  have h₁ := Submodule.finrank_lt hμ
  have h₂ := Submodule.finrank_lt hν
  omega

end Eigenspaces

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] (W : WeierstrassCurve F)
  [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] {L : Type*}

section CommRing

variable [CommRing L] [Algebra ℤ_[ℓ] L]

/-- On `V = L ⊗ T_ℓ (W⁄K)`, an automorphism fixing every endomorphism commutes with the operator
`T_ℓ f` of an endomorphism `f`. -/
private theorem commute_baseChange_tateModuleMap (f : Hom (W⁄K).toAffine (W⁄K).toAffine)
    {σ : K ≃ₐ[F] K} (hσ : σ ∈ (Hom.galoisAction K W).ker) :
    Commute ((f.tateModuleMap ℓ).baseChange L)
      ((W.tateModuleGaloisRepresentation ℓ).baseChange L σ) := by
  have h := Hom.commute_tateModuleMap_tateModuleGaloisRepresentation ℓ W
    ((Hom.mem_ker_galoisAction W).mp hσ f)
  rw [commute_iff_eq, Representation.baseChange_apply, ← LinearMap.baseChange_mul, h.eq,
    LinearMap.baseChange_mul]

end CommRing

/-- **The automorphisms fixing an endomorphism which is not an integer commute on the Tate module**:
if `f^σ = f` and `f^τ = f` for an endomorphism `f` of `W⁄K` which is not an integer, `K` is
separably closed and `ℓ` is invertible in `K`, then `σ` and `τ` commute on `T_ℓ (W⁄K)`. -/
theorem commute_tateModuleGaloisRepresentation_of_galoisConj_eq_self [IsSepClosed K]
    (hℓ : (ℓ : K) ≠ 0) {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom (W⁄K).toAffine (W⁄K).toAffine)) {σ τ : K ≃ₐ[F] K}
    (hσ : f.galoisConj W W σ = f) (hτ : f.galoisConj W W τ = f) :
    Commute (W.tateModuleGaloisRepresentation ℓ σ) (W.tateModuleGaloisRepresentation ℓ τ) := by
  -- The basis of the Tate module is stated with classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  -- both commute with `T_ℓ f`, whose matrix is not a scalar, so its commutant is commutative
  obtain ⟨e⟩ := (W⁄K).nonempty_linearEquiv_tateModule hℓ
  let m := LinearMap.toMatrixAlgEquiv (Basis.ofEquivFun e)
  have hcomm {ρ : K ≃ₐ[F] K} (hρ : f.galoisConj W W ρ = f) :
      Commute (m (f.tateModuleMap ℓ)) (m (W.tateModuleGaloisRepresentation ℓ ρ)) :=
    (Hom.commute_tateModuleMap_tateModuleGaloisRepresentation ℓ W hρ).map m
  refine Commute.of_map m.injective
    (TauCeti.commute_of_commute_fin_two (fun ⟨c, hc⟩ ↦ hf ?_) (hcomm hσ) (hcomm hτ))
  refine (tateModuleMap_mem_range_algebraMap_iff (W⁄K) ℓ hℓ).mp ⟨c, m.injective ?_⟩
  rw [AlgEquiv.commutes, ← hc]
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]

section CommRing

variable [CommRing L] [Algebra ℤ_[ℓ] L]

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

/-- **An automorphism maps the eigenspaces of an endomorphism to those of its conjugate**: on
`V = L ⊗ T_ℓ (W⁄K)`, an automorphism `σ` carries the `μ`-eigenspace of `T_ℓ f` onto the
`μ`-eigenspace of `T_ℓ (f^σ)`. -/
theorem map_eigenspace_baseChange_tateModuleMap (f : Hom (W⁄K).toAffine (W⁄K).toAffine) (μ : L)
    (σ : K ≃ₐ[F] K) :
    (End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ).map
        ((W.tateModuleGaloisRepresentation ℓ).baseChange L σ) =
      End.eigenspace (((f.galoisConj W W σ).tateModuleMap ℓ).baseChange L) μ := by
  have hσ := ((W.tateModuleGaloisRepresentation ℓ).baseChange L).apply_bijective σ
  have h := congrArg (LinearMap.baseChange L)
    (Hom.tateModuleMap_galoisConj_comp_tateModuleGaloisRepresentation ℓ W W f σ)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, ← Representation.baseChange_apply] at h
  rw [map_genEigenspace_eq_of_intertwine
      (g := ((f.galoisConj W W σ).tateModuleMap ℓ).baseChange L) hσ.injective
      (fun x ↦ (LinearMap.congr_fun h x).symm) μ 1,
    LinearMap.range_eq_top.mpr hσ.surjective, top_inf_eq]

section CharZero

variable [CharZero F]

/-- **An automorphism moving some endomorphism swaps the two eigenspaces** of the operator `T_ℓ f`
of an endomorphism `f` on `V = L ⊗ T_ℓ (W⁄K)`, for `F` of characteristic zero: if `μ + ν` is the
trace of `f`, it carries the `μ`-eigenspace onto the `ν`-eigenspace. -/
theorem map_eigenspace_baseChange_tateModuleMap_of_notMem
    (f : Hom (W⁄K).toAffine (W⁄K).toAffine) {μ ν : L}
    (hadd : μ + ν = (QuadraticMap.polar
      (fun h : Hom (W⁄K).toAffine (W⁄K).toAffine ↦ (h.degree : ℤ)) f 1 : ℤ))
    {σ : K ≃ₐ[F] K} (hσ : σ ∉ (Hom.galoisAction K W).ker) :
    (End.eigenspace ((f.tateModuleMap ℓ).baseChange L) μ).map
        ((W.tateModuleGaloisRepresentation ℓ).baseChange L σ) =
      End.eigenspace ((f.tateModuleMap ℓ).baseChange L) ν := by
  -- `f^σ = f̂ = t - f`, and `(t - T_ℓ f) v = μ v` exactly when `T_ℓ f v = (t - μ) v = ν v`
  have hdual : (f.dual.tateModuleMap ℓ).baseChange L =
      (μ + ν) • LinearMap.id - (f.tateModuleMap ℓ).baseChange L := by
    rw [Hom.dual_eq_polar_smul_one_sub, Hom.tateModuleMap_sub, Hom.tateModuleMap_zsmul, hadd]
    ext x
    simp [Int.cast_smul_eq_zsmul, Hom.one_def]
  rw [map_eigenspace_baseChange_tateModuleMap, Hom.galoisConj_eq_dual_of_notMem_ker W hσ, hdual]
  ext v
  simp only [End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  constructor <;> intro h <;> linear_combination (norm := module) -h

/-- **The Tate module of a curve with complex multiplication is induced from an eigenspace.** Let
`F` have characteristic zero, let `H` be the subgroup of automorphisms fixing every endomorphism
of `W⁄K`, and suppose it has index two. If the characteristic polynomial `X² - t X + deg f` of an
endomorphism `f` has roots `μ` and `ν` in a commutative `ℤ_ℓ`-algebra `L`, in the sense that
`μ + ν = t` and `μ * ν = deg f`, and `μ - ν` is a unit, then `L ⊗ T_ℓ (W⁄K)` is induced from the
action of `H` on the `μ`-eigenspace of `T_ℓ f`, which is a line when `L` is a field, `K` is
separably closed and `ℓ` is invertible in `K`
(`WeierstrassCurve.finrank_eigenspace_baseChange_tateModuleMap`). -/
theorem nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation
    (hH : (Hom.galoisAction K W).ker.index = 2) (f : Hom (W⁄K).toAffine (W⁄K).toAffine) {μ ν : L}
    (hadd : μ + ν = (QuadraticMap.polar
      (fun h : Hom (W⁄K).toAffine (W⁄K).toAffine ↦ (h.degree : ℤ)) f 1 : ℤ))
    (hmul : μ * ν = f.degree) (hsub : IsUnit (μ - ν)) :
    Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
      (Representation.ind (A := (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toSubmodule)
        (Hom.galoisAction K W).ker.subtype
        (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toRepresentation)) := by
  obtain ⟨σ, hσ, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hH
  -- `σ` swaps the two complementary eigenspaces
  refine Subrepresentation.nonempty_equiv_ind_of_isCompl_map (g := σ) hH _ ?_
  rw [toSubmodule_tateModuleEigenspaceSubrepresentation,
    map_eigenspace_baseChange_tateModuleMap_of_notMem W ℓ f hadd hσ]
  exact isCompl_eigenspace_baseChange_tateModuleMap (W⁄K) ℓ f hadd hmul hsub

end CharZero

end CommRing

variable [Field L] [Algebra ℤ_[ℓ] L]

/-- **Over a formally real field, the Tate module of a curve with geometric complex multiplication
is induced from an eigenline.** Let `F` be formally real, for instance a totally real number field,
`K` a separably closed extension of `F`, which need not be algebraic, and `f` an endomorphism of
`W⁄K` which is not an integer. Then the automorphisms fixing every endomorphism form a subgroup `H`
of index two, and for every algebraically closed field `L` of characteristic zero over `ℤ_ℓ` the
characteristic polynomial `X² - t X + deg f` of `f` has distinct roots `μ` and `ν` in `L` such that
the `μ`-eigenspace of `T_ℓ f` on `L ⊗ T_ℓ (W⁄K)` is a line and `L ⊗ T_ℓ (W⁄K)` is induced from the
action of `H` on it. -/
theorem exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal
    [IsSepClosed K] [IsFormallyReal F] [CharZero L] [IsAlgClosed L]
    {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom (W⁄K).toAffine (W⁄K).toAffine)) :
    (Hom.galoisAction K W).ker.index = 2 ∧
      ∃ μ ν : L, μ + ν = (QuadraticMap.polar
          (fun h : Hom (W⁄K).toAffine (W⁄K).toAffine ↦ (h.degree : ℤ)) f 1 : ℤ) ∧
        μ * ν = f.degree ∧ μ ≠ ν ∧
        finrank L (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toSubmodule = 1 ∧
        Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
          (Representation.ind
            (A := (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toSubmodule)
            (Hom.galoisAction K W).ker.subtype
            (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toRepresentation)) := by
  have : CharZero F := inferInstance
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  -- `K` is algebraically closed, so `F` is the fixed field of `Aut(K / F)`
  have hH := Hom.index_ker_galoisAction_eq_two_of_isFormallyReal W hf
  obtain ⟨μ, ν, hadd, hmul⟩ := exists_add_eq_and_mul_eq_of_isSquare_discrim
    (IsAlgClosed.isSquare (discrim 1 (-((QuadraticMap.polar
      (fun h : Hom (W⁄K).toAffine (W⁄K).toAffine ↦ (h.degree : ℤ)) f 1 : ℤ) : L)) f.degree))
  -- a double root gives `t² = 4 deg f`, which only holds for the integers
  have hne : μ ≠ ν := by
    rintro rfl
    refine hf (Hom.sq_polar_degree_eq_four_mul_degree_iff.mp (Int.cast_injective (α := L) ?_))
    push_cast
    rw [← hadd, ← hmul]
    ring
  refine ⟨hH, μ, ν, hadd, hmul, hne, ?_,
    nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation W ℓ hH f hadd hmul
      (sub_ne_zero.mpr hne).isUnit⟩
  rw [toSubmodule_tateModuleEigenspaceSubrepresentation]
  exact finrank_eigenspace_baseChange_tateModuleMap (W⁄K) ℓ
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) f hadd hmul hne

variable {W} in
/-- **The Tate module of a CM elliptic curve over a formally real field is induced from an
eigenline.** Let `W` be an elliptic curve with geometric complex multiplication over a formally real
field `F`, for instance a totally real number field (`NumberField.IsTotallyReal.isFormallyReal`),
and `L` an algebraically closed field of characteristic zero over `ℤ_ℓ`. The automorphisms of the
separable closure fixing every geometric endomorphism form a subgroup `H` of index two, and there
are a geometric endomorphism `f` which is not an integer and distinct roots `μ` and `ν` in `L` of
its characteristic polynomial `X² - t X + deg f` such that the `μ`-eigenspace of `T_ℓ f` on
`L ⊗ T_ℓ W` is a line and `L ⊗ T_ℓ W` is induced from the action of `H` on it. By
`WeierstrassCurve.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal`
any `f` which is not an integer will do. Compare Le Hung, §5, where the character of `H` on the line
is moreover identified with the realisation of an algebraic Hecke character; that is not proved
here. -/
theorem HasGeometricCM.exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation
    [IsFormallyReal F] [DecidableEq (SeparableClosure F)] [CharZero L] [IsAlgClosed L]
    (hW : W.HasGeometricCM) :
    (Hom.galoisAction (SeparableClosure F) W).ker.index = 2 ∧
      ∃ f : W.GeometricEnd, f ∉ Set.range ((↑) : ℤ → W.GeometricEnd) ∧
        ∃ μ ν : L, μ + ν =
            (QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 : ℤ) ∧
          μ * ν = f.degree ∧ μ ≠ ν ∧
          finrank L (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toSubmodule = 1 ∧
          Nonempty (((W.tateModuleGaloisRepresentation ℓ).baseChange L).Equiv
            (Representation.ind
              (A := (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toSubmodule)
              (Hom.galoisAction (SeparableClosure F) W).ker.subtype
              (W.tateModuleEigenspaceSubrepresentation ℓ f μ).toRepresentation)) := by
  obtain ⟨f, hf⟩ := hasGeometricCM_iff.mp hW
  exact (exists_nonempty_equiv_ind_tateModuleEigenspaceSubrepresentation_of_isFormallyReal
    (L := L) W ℓ hf).imp_right fun h ↦ ⟨f, hf, h⟩

end WeierstrassCurve
