/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.Splitting
public import TauCeti.Algebra.Quaternion.ReducedCharpoly
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Elliptic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Matching the conjugacy classes of a quaternion algebra and of `GL₂`

Let `D = ℍ[F,c₁,c₂,c₃]` be a quaternion algebra over a field `F`. A quaternion `x ∈ D` and a matrix
`M ∈ M₂(F)` **match** when the reduced characteristic polynomial of `x` is the characteristic
polynomial of `M`, or equivalently when `trd x = tr M` and `nrd x = det M`. This is the relation
between `Dˣ` and `GL₂(F)` along which the local Jacquet–Langlands correspondence compares characters
and orbital integrals.

When `D` is a division algebra, two of its elements are conjugate exactly when they have the same
reduced characteristic polynomial, so a conjugacy class of `GL₂(F)` matches at most one class of
`Dˣ`. If `D` is also central, the noncentral classes of `Dˣ` go injectively to the elliptic classes
of `GL₂(F)`. An elliptic class given by `M` is reached exactly when the quadratic field
`F[X]/(charpoly M)` embeds in `D`, or equivalently when it splits `D`. If this holds for all of
them, as over a local field, the matching is a bijection between the noncentral classes of `Dˣ` and
the elliptic classes of `GL₂(F)`.

Matching elliptic elements have isomorphic centralizers: both are copies of `F[X]/(charpoly M)`, and
the isomorphism takes each element to a matching one. This is what allows the same measure to be put
on the two tori.

## Main definitions

* `QuaternionAlgebra.IsMatching x M`: the quaternion `x` and the `2 × 2` matrix `M` match.
* `QuaternionAlgebra.matchingClass`: the map from the conjugacy classes of `Dˣ` to those of `GL₂(F)`
  taking the class of `x` to the class of the non-scalar elements matching `x`.
* `QuaternionAlgebra.IsMatching.centralizerAlgEquiv`,
  `QuaternionAlgebra.IsMatching.centralizerMulEquiv`: the isomorphism between the centralizers of
  matching elliptic elements, in the algebras and in the unit groups.

## Main results

* `QuaternionAlgebra.isMatching_iff`: matching in terms of the trace and the determinant.
* `QuaternionAlgebra.isMatching_algEquiv_matrix`: when `D` is split by `e : D ≃ₐ M₂(F)`, the
  quaternion `x` matches `e x`.
* `QuaternionAlgebra.isConj_iff_reducedCharpoly_eq`: conjugacy in a division algebra.
* `QuaternionAlgebra.exists_isMatching_iff_nonempty_algHom`,
  `QuaternionAlgebra.exists_isMatching_iff_isSplittingField`: an elliptic `M` is matched exactly
  when `F[X]/(charpoly M)` embeds in `D`, and exactly when it splits `D`.
* `QuaternionAlgebra.exists_isMatching_iff_represents`: outside characteristic two, `M` is matched
  by an element of `ℍ[F,a,b]` exactly when the pure norm form represents `det M - (tr M)² / 4`.
* `QuaternionAlgebra.bijOn_matchingClass`: if every elliptic element is matched, matching is a
  bijection from the noncentral classes of `Dˣ` to the elliptic classes of `GL₂(F)`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §15.
* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Springer (2021), §7.7.
-/

public section

open Matrix Polynomial TauCeti

open scoped Quaternion

namespace QuaternionAlgebra

section CommRing

variable {R : Type*} [CommRing R] {c₁ c₂ c₃ : R}

/-- A quaternion `x` and a `2 × 2` matrix `M` **match** when the reduced characteristic polynomial
of `x` is the characteristic polynomial of `M`. -/
def IsMatching (x : ℍ[R,c₁,c₂,c₃]) (M : Matrix (Fin 2) (Fin 2) R) : Prop :=
  M.charpoly = reducedCharpoly c₁ c₂ c₃ x

variable {x : ℍ[R,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) R}

theorem isMatching_iff_charpoly_eq :
    IsMatching x M ↔ M.charpoly = reducedCharpoly c₁ c₂ c₃ x := .rfl

/-- A quaternion and a matrix match exactly when the reduced trace and the reduced norm of the one
are the trace and the determinant of the other. -/
theorem isMatching_iff :
    IsMatching x M ↔ M.trace = reducedTrace c₁ c₂ c₃ x ∧ M.det = normForm c₁ c₂ c₃ x := by
  rw [isMatching_iff_charpoly_eq]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact iff_of_true (Subsingleton.elim _ _) ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ht, hd⟩ ↦ by rw [charpoly_fin_two, reducedCharpoly_def, ht, hd]⟩
  · simpa [charpoly_fin_two, coeff_X, coeff_C] using congrArg (fun p : R[X] ↦ p.coeff 1) h
  · simpa [charpoly_fin_two] using congrArg (fun p : R[X] ↦ p.coeff 0) h

/-- A scalar quaternion matches the scalar matrix with the same entry. -/
theorem isMatching_coe_scalar (r : R) :
    IsMatching (r : ℍ[R,c₁,c₂,c₃]) (scalar (Fin 2) r) := by
  simp [isMatching_iff, two_mul, sq]

/-- Every quaternion matches some matrix, for instance a companion matrix. -/
theorem exists_isMatching (x : ℍ[R,c₁,c₂,c₃]) : ∃ M, IsMatching x M :=
  ⟨companionFinTwo (reducedTrace c₁ c₂ c₃ x) (normForm c₁ c₂ c₃ x), isMatching_iff.2 (by simp)⟩

/-- When the quaternion algebra is split, a quaternion matches its image under any splitting. -/
theorem isMatching_algEquiv_matrix (e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R)
    (x : ℍ[R,c₁,c₂,c₃]) : IsMatching x (e x) := by
  refine isMatching_iff.2 ⟨trace_apply_eq_reducedTrace_of_algEquiv_matrix e x, ?_⟩
  have h : (e x).det • (1 : Matrix (Fin 2) (Fin 2) R) = normForm c₁ c₂ c₃ x • 1 := by
    rw [← mul_adjugate, ← map_star_eq_adjugate_of_algEquiv_matrix, ← map_mul, self_mul_star,
      ← coe_algebraMap, e.commutes, Algebra.algebraMap_eq_smul_one]
  simpa using congrFun₂ h 0 0

/-- Matching only depends on the conjugacy class of the quaternion. -/
theorem isMatching_congr_left {y : ℍ[R,c₁,c₂,c₃]} (h : IsConj x y) :
    IsMatching x M ↔ IsMatching y M := by
  rw [isMatching_iff_charpoly_eq, isMatching_iff_charpoly_eq, reducedCharpoly_eq_of_isConj h]

/-- Matching only depends on the conjugacy class of the matrix. -/
theorem isMatching_congr_right {N : Matrix (Fin 2) (Fin 2) R} (h : IsConj M N) :
    IsMatching x M ↔ IsMatching x N := by
  rw [isMatching_iff_charpoly_eq, isMatching_iff_charpoly_eq, Matrix.charpoly_eq_of_isConj h]

namespace IsMatching

theorem charpoly_eq (h : IsMatching x M) : M.charpoly = reducedCharpoly c₁ c₂ c₃ x := h

theorem trace_eq (h : IsMatching x M) : M.trace = reducedTrace c₁ c₂ c₃ x := (isMatching_iff.1 h).1

theorem det_eq (h : IsMatching x M) : M.det = normForm c₁ c₂ c₃ x := (isMatching_iff.1 h).2

/-- The conjugate of a quaternion matches the adjugate of a matrix which the quaternion matches. -/
protected theorem star (h : IsMatching x M) : IsMatching (star x) M.adjugate := by
  refine isMatching_iff.2 ⟨?_, by rw [det_adjugate, normForm_star, h.det_eq]; simp⟩
  rw [reducedTrace_star, ← h.trace_eq, adjugate_fin_two, trace_fin_two, trace_fin_two]
  simp [add_comm]

protected theorem smul (h : IsMatching x M) (r : R) : IsMatching (r • x) (r • M) := by
  refine isMatching_iff.2 ⟨by rw [trace_smul, map_smul, h.trace_eq], ?_⟩
  rw [det_smul, QuadraticMap.map_smul, h.det_eq, Fintype.card_fin, sq, smul_eq_mul]

/-- Of two matching elements, one is invertible exactly when the other one is. -/
theorem isUnit_iff (h : IsMatching x M) : IsUnit x ↔ IsUnit M := by
  rw [isUnit_iff_normForm_isUnit, isUnit_iff_isUnit_det, h.det_eq]

variable {u : ℍ[R,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) R}

/-- The reduced norm of an invertible quaternion is the determinant of each matching matrix. So a
twist by a character `χ` of `Rˣ`, through the reduced norm on one side and through the determinant
on the other, takes the same value at matching elements. -/
theorem det_units_eq (h : IsMatching (u : ℍ[R,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) R)) :
    GeneralLinearGroup.det g = Units.map (normFormMonoidHom c₁ c₂ c₃) u :=
  Units.ext (by simpa using h.det_eq)

/-- The inverses of matching invertible elements match. -/
protected theorem inv (h : IsMatching (u : ℍ[R,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) R)) :
    IsMatching (↑u⁻¹ : ℍ[R,c₁,c₂,c₃]) (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R) := by
  rw [← Ring.inverse_unit u, ringInverse_eq_smul_star, coe_units_inv, inv_def, h.det_eq]
  exact h.star.smul _

end IsMatching

end CommRing

section Field

variable {F : Type*} [Field F] {c₁ c₂ c₃ : F}

/-! ### Which matrices are matched -/

section Existence

variable {M : Matrix (Fin 2) (Fin 2) F}

/-- **Matching and embeddings of quadratic fields.** An elliptic matrix `M` is matched by a
quaternion exactly when the quadratic field `F[X]/(charpoly M)` embeds in the quaternion algebra. -/
theorem exists_isMatching_iff_nonempty_algHom (hM : Irreducible M.charpoly) :
    (∃ x : ℍ[F,c₁,c₂,c₃], IsMatching x M) ↔
      Nonempty (AdjoinRoot M.charpoly →ₐ[F] ℍ[F,c₁,c₂,c₃]) := by
  rw [(AdjoinRoot.algHomEquiv ℍ[F,c₁,c₂,c₃] M.charpoly).nonempty_congr, nonempty_subtype]
  refine exists_congr fun x ↦ ⟨fun h ↦ h.charpoly_eq ▸ aeval_reducedCharpoly x, fun h ↦ ?_⟩
  exact (reducedCharpoly_eq_of_irreducible_of_aeval_eq_zero hM M.charpoly_monic
    (by simp [charpoly_natDegree_eq_dim]) h).symm

/-- **Matching and splitting fields.** An elliptic matrix `M` is matched by an element of a central
simple quaternion algebra exactly when the quadratic field `F[X]/(charpoly M)` splits it. -/
theorem exists_isMatching_iff_isSplittingField [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]
    [IsSimpleRing ℍ[F,c₁,c₂,c₃]] [hM : Fact (Irreducible M.charpoly)] :
    (∃ x : ℍ[F,c₁,c₂,c₃], IsMatching x M) ↔
      Algebra.IsSplittingField F ℍ[F,c₁,c₂,c₃] (AdjoinRoot M.charpoly) := by
  rw [exists_isMatching_iff_nonempty_algHom hM.out,
    TauCeti.QuaternionAlgebra.isSplittingField_iff_nonempty_algHom]
  rw [(AdjoinRoot.powerBasis hM.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **Matching and the pure norm form.** In characteristic different from two, a matrix `M` is
matched by an element of `ℍ[F,a,b]` exactly when the pure norm form represents
`det M - (tr M)² / 4`: the quaternion is then `tr M / 2` plus a pure quaternion of that norm. -/
theorem exists_isMatching_iff_represents [NeZero (2 : F)] {a b : F} :
    (∃ x : ℍ[F,a,b], IsMatching x M) ↔
      (pureNormForm a b).Represents (M.det - M.trace ^ 2 / 4) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using h2
  rw [QuadraticMap.represents_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨⟨0, x.imI, x.imJ, x.imK⟩, by simp⟩, ?_⟩
    rw [hx.trace_eq, hx.det_eq, pureNormForm_apply_coordinates, normForm_apply_coordinates,
      reducedTrace_apply]
    field_simp
    ring
  · rintro ⟨y, hy⟩
    refine ⟨⟨M.trace / 2, y.val.imI, y.val.imJ, y.val.imK⟩, isMatching_iff.2 ⟨?_, ?_⟩⟩
    · rw [reducedTrace_apply]
      field_simp
      ring
    · rw [pureNormForm_apply_coordinates] at hy
      rw [normForm_apply_coordinates, ← sub_add_cancel M.det (M.trace ^ 2 / 4), ← hy]
      field_simp
      ring

end Existence

/-! ### Centralizers of matching elements -/

section Centralizer

/-- In a central algebra `A` of dimension four, the centralizer of a root `x` of an irreducible
quadratic polynomial `p` is the quadratic field `F[x]`. Indeed it is a vector space over that field,
so its dimension over `F` is two or four, and it is not four because `x` is not central. -/
private theorem range_algHomEquiv_symm_eq_centralizer {A : Type*} [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] (hA : Module.finrank F A = 4) {p : F[X]} (hp : Irreducible p)
    (hdeg : p.natDegree = 2) {x : A} (hx : aeval x p = 0) :
    ((AdjoinRoot.algHomEquiv A p).symm ⟨x, hx⟩).range = Subalgebra.centralizer F {x} := by
  have := Fact.mk hp
  have : FiniteDimensional F A := .of_finrank_pos (by lia)
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by lia)
  set f := (AdjoinRoot.algHomEquiv A p).symm ⟨x, hx⟩
  have hL : Module.finrank F (AdjoinRoot p) = 2 := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have hle : f.range ≤ Subalgebra.centralizer F {x} := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [Subalgebra.mem_centralizer_singleton_iff]
    simpa [f] using (Commute.all X q).map (aeval x)
  refine Subalgebra.eq_of_le_of_finrank_eq hle ?_
  rw [(AlgEquiv.ofInjective f f.toRingHom.injective).toLinearEquiv.finrank_eq.symm, hL]
  -- the centralizer is a vector space over `F[X]/(p)`, through `f`
  let g : AdjoinRoot p →ₐ[F] Subalgebra.centralizer F {x} :=
    f.codRestrict _ fun z ↦ hle ⟨z, rfl⟩
  let : Module (AdjoinRoot p) (Subalgebra.centralizer F {x}) := .compHom _ g.toRingHom
  have : IsScalarTower F (AdjoinRoot p) (Subalgebra.centralizer F {x}) :=
    ⟨fun r z c ↦ (congrArg (· * c) (map_smul g r z)).trans (smul_mul_assoc r (g z) c)⟩
  have hmul := Module.finrank_mul_finrank F (AdjoinRoot p) (Subalgebra.centralizer F {x})
  have hpos : 0 < Module.finrank F (Subalgebra.centralizer F {x}) := Module.finrank_pos
  have hlt : Module.finrank F (Subalgebra.centralizer F {x}) < 4 := by
    rw [← hA]
    refine Submodule.finrank_lt (s := (Subalgebra.centralizer F {x}).toSubmodule) fun htop ↦ ?_
    have hxc : x ∈ Subalgebra.center F A := Subalgebra.mem_center_iff.2 fun y ↦
      (Subalgebra.mem_centralizer_singleton_iff.1
        ((Subalgebra.mem_toSubmodule _).1 (htop ▸ Submodule.mem_top))).symm.eq
    rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hxc
    obtain ⟨r, rfl⟩ := hxc
    refine hp.not_isRoot_of_natDegree_ne_one (by lia) (x := r) ?_
    rwa [aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (algebraMap F A).injective]
      at hx
  lia

/-- In a central algebra of dimension four, the centralizer of a root of an irreducible quadratic
polynomial `p` is a copy of `F[X]/(p)`. -/
private noncomputable def adjoinRootEquivCentralizer {A : Type*} [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] (hA : Module.finrank F A = 4) {p : F[X]} (hp : Irreducible p)
    (hdeg : p.natDegree = 2) {x : A} (hx : aeval x p = 0) :
    AdjoinRoot p ≃ₐ[F] Subalgebra.centralizer F {x} :=
  have := Fact.mk hp
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by lia)
  let f := (AdjoinRoot.algHomEquiv A p).symm ⟨x, hx⟩
  (AlgEquiv.ofInjective f f.toRingHom.injective).trans
    (Subalgebra.equivOfEq _ _ (range_algHomEquiv_symm_eq_centralizer hA hp hdeg hx))

private theorem coe_adjoinRootEquivCentralizer_mk {A : Type*} [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] (hA : Module.finrank F A = 4) {p : F[X]} (hp : Irreducible p)
    (hdeg : p.natDegree = 2) {x : A} (hx : aeval x p = 0) (q : F[X]) :
    (adjoinRootEquivCentralizer hA hp hdeg hx (AdjoinRoot.mk p q) : A) = aeval x q := by
  simp [adjoinRootEquivCentralizer]

variable [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]

namespace IsMatching

variable {x : ℍ[F,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) F}

/-- **Matching elliptic elements have isomorphic centralizers.** Both centralizers are copies of the
quadratic field `F[X]/(charpoly M)`, and the isomorphism takes `q(x)` to `q(M)` for every polynomial
`q`, by `QuaternionAlgebra.IsMatching.coe_centralizerAlgEquiv_aeval`. -/
noncomputable def centralizerAlgEquiv (h : IsMatching x M) (hM : Irreducible M.charpoly) :
    Subalgebra.centralizer F {x} ≃ₐ[F] Subalgebra.centralizer F {M} :=
  (adjoinRootEquivCentralizer (finrank_eq_four c₁ c₂ c₃) hM (by simp [charpoly_natDegree_eq_dim])
      (h.charpoly_eq ▸ aeval_reducedCharpoly x)).symm.trans
    (adjoinRootEquivCentralizer (by simp [Module.finrank_matrix]) hM
      (by simp [charpoly_natDegree_eq_dim]) M.aeval_self_charpoly)

/-- The isomorphism of centralizers takes `q(x)` to `q(M)`, for every polynomial `q`. -/
theorem coe_centralizerAlgEquiv_aeval (h : IsMatching x M) (hM : Irreducible M.charpoly) (q : F[X])
    (hq : aeval x q ∈ Subalgebra.centralizer F {x}) :
    (h.centralizerAlgEquiv hM ⟨aeval x q, hq⟩ : Matrix (Fin 2) (Fin 2) F) = aeval M q := by
  have hq' : (⟨aeval x q, hq⟩ : Subalgebra.centralizer F {x}) =
      adjoinRootEquivCentralizer (finrank_eq_four c₁ c₂ c₃) hM (by simp [charpoly_natDegree_eq_dim])
        (h.charpoly_eq ▸ aeval_reducedCharpoly x) (AdjoinRoot.mk _ q) :=
    Subtype.ext (coe_adjoinRootEquivCentralizer_mk ..).symm
  simp [hq', centralizerAlgEquiv, coe_adjoinRootEquivCentralizer_mk]

/-- The isomorphism of centralizers takes `x` to `M`. -/
@[simp]
theorem coe_centralizerAlgEquiv_self (h : IsMatching x M) (hM : Irreducible M.charpoly)
    (hx : x ∈ Subalgebra.centralizer F {x}) :
    (h.centralizerAlgEquiv hM ⟨x, hx⟩ : Matrix (Fin 2) (Fin 2) F) = M := by
  simpa using h.coe_centralizerAlgEquiv_aeval hM X (by simpa using hx)

/-- The isomorphism of centralizers takes each element to a matching element. -/
theorem isMatching_centralizerAlgEquiv (h : IsMatching x M) (hM : Irreducible M.charpoly)
    (c : Subalgebra.centralizer F {x}) :
    IsMatching (c : ℍ[F,c₁,c₂,c₃]) (h.centralizerAlgEquiv hM c : Matrix (Fin 2) (Fin 2) F) := by
  set N := (h.centralizerAlgEquiv hM c : Matrix (Fin 2) (Fin 2) F) with hN
  by_cases hc : (c : ℍ[F,c₁,c₂,c₃]) ∈ (algebraMap F ℍ[F,c₁,c₂,c₃]).range
  · obtain ⟨r, hr⟩ := hc
    obtain rfl : c = algebraMap F _ r := Subtype.ext hr.symm
    rw [hN, AlgEquiv.commutes]
    exact isMatching_coe_scalar r
  · -- both characteristic polynomials are the minimal polynomial
    have hmin : reducedCharpoly c₁ c₂ c₃ c = minpoly F N := by
      rw [← minpoly_eq_reducedCharpoly hc, hN]
      exact (minpoly.algHom_eq (Subalgebra.val _) Subtype.val_injective c).trans
        ((minpoly.algEquiv_eq (h.centralizerAlgEquiv hM) c).symm.trans
          (minpoly.algHom_eq (Subalgebra.val _) Subtype.val_injective _).symm)
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_reducedCharpoly _ _ _ _) N.charpoly_monic
      (hmin ▸ minpoly.dvd F N N.aeval_self_charpoly) ?_
    simp [charpoly_natDegree_eq_dim]

/-- **Matching elliptic elements have isomorphic centralizers in `Dˣ` and in `GL₂(F)`.** -/
noncomputable def centralizerMulEquiv {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) :
    Subgroup.centralizer {u} ≃* Subgroup.centralizer {g} :=
  have key {A : Type _} [Ring A] (v : Aˣ) :
      Subgroup.centralizer {v} = (Submonoid.centralizer {(v : A)}).units := by
    ext w
    rw [mem_centralizer_singleton_iff_commute_val, Submonoid.mem_units_centralizer_singleton_iff,
      Commute.symm_iff]
  (MulEquiv.subgroupCongr (key u)).trans <| (Submonoid.unitsEquivUnitsType _).trans <|
    (Units.mapEquiv (h.centralizerAlgEquiv hg).toMulEquiv).trans <|
      (Submonoid.unitsEquivUnitsType _).symm.trans (MulEquiv.subgroupCongr (key g)).symm

/-- The isomorphism of the centralizers in the unit groups is the one of the centralizers in the
algebras. -/
theorem coe_centralizerMulEquiv {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) (w : Subgroup.centralizer {u})
    (hw : ((w : ℍ[F,c₁,c₂,c₃]ˣ) : ℍ[F,c₁,c₂,c₃]) ∈
      Subalgebra.centralizer F {(u : ℍ[F,c₁,c₂,c₃])}) :
    ((h.centralizerMulEquiv hg w : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      h.centralizerAlgEquiv hg ⟨(w : ℍ[F,c₁,c₂,c₃]ˣ), hw⟩ := (rfl)

/-- The isomorphism of the centralizers in the unit groups takes `u` to `g`. -/
@[simp]
theorem coe_centralizerMulEquiv_self {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly)
    (hu : u ∈ Subgroup.centralizer {u}) :
    (h.centralizerMulEquiv hg ⟨u, hu⟩ : GL (Fin 2) F) = g :=
  Units.ext <| (h.coe_centralizerMulEquiv hg _ (by simp [Subalgebra.mem_centralizer_iff])).trans
    (h.coe_centralizerAlgEquiv_self hg _)

/-- The isomorphism of the centralizers in the unit groups takes each element to a matching
element. -/
theorem isMatching_centralizerMulEquiv {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) (w : Subgroup.centralizer {u}) :
    IsMatching ((w : ℍ[F,c₁,c₂,c₃]ˣ) : ℍ[F,c₁,c₂,c₃])
      ((h.centralizerMulEquiv hg w : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) :=
  h.isMatching_centralizerAlgEquiv hg _

end IsMatching

end Centralizer

/-! ### The map on conjugacy classes -/

section Class

/-- The map from the conjugacy classes of `Dˣ` to those of `GL₂(F)` which takes the class of `x` to
the class of the **non-scalar** elements of `GL₂(F)` matching `x`, such as the companion matrix of
the reduced characteristic polynomial. For `x` a scalar `r`, which also matches the scalar matrix
`r`, the image is therefore the class of `r` times a nontrivial unipotent. -/
noncomputable def matchingClass (c₁ c₂ c₃ : F) :
    ConjClasses ℍ[F,c₁,c₂,c₃]ˣ → ConjClasses (GL (Fin 2) F) :=
  Quotient.lift (fun u ↦ ConjClasses.mk (companionGL (reducedTrace c₁ c₂ c₃ u)
    (Units.map (normFormMonoidHom c₁ c₂ c₃) u))) fun u v (huv : IsConj u v) ↦ by
      have h := reducedCharpoly_eq_iff.1 <|
        reducedCharpoly_eq_of_isConj (IsConj.units_val_iff.2 huv)
      rw [h.1, show Units.map (normFormMonoidHom c₁ c₂ c₃) u =
        Units.map (normFormMonoidHom c₁ c₂ c₃) v from Units.ext (by simpa using h.2)]

theorem matchingClass_mk (u : ℍ[F,c₁,c₂,c₃]ˣ) :
    matchingClass c₁ c₂ c₃ (ConjClasses.mk u) =
      ConjClasses.mk (companionGL (reducedTrace c₁ c₂ c₃ u)
        (Units.map (normFormMonoidHom c₁ c₂ c₃) u)) := (rfl)

/-- The class map takes the class of `u` to the class of a non-scalar `g` exactly when `u` and `g`
match. -/
theorem matchingClass_mk_eq_mk_iff {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (hg : (g : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (scalar (Fin 2))) :
    matchingClass c₁ c₂ c₃ (ConjClasses.mk u) = ConjClasses.mk g ↔
      IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F) := by
  rw [matchingClass_mk, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_iff_of_notMem_range_scalar (companionGL_notMem_range_scalar _ _) hg, isMatching_iff]
  simp [eq_comm]

/-- The class of a non-scalar `g` is in the image of the class map exactly when some quaternion
matches `g`. -/
theorem mk_mem_range_matchingClass_iff {g : GL (Fin 2) F}
    (hg : (g : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (scalar (Fin 2))) :
    ConjClasses.mk g ∈ Set.range (matchingClass c₁ c₂ c₃) ↔
      ∃ x : ℍ[F,c₁,c₂,c₃], IsMatching x (g : Matrix (Fin 2) (Fin 2) F) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨u, rfl⟩ := ConjClasses.mk_surjective c
    exact ⟨u, (matchingClass_mk_eq_mk_iff hg).1 hc⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := hx.isUnit_iff.2 g.isUnit
    exact ⟨ConjClasses.mk u, (matchingClass_mk_eq_mk_iff hg).2 hx⟩

end Class

/-! ### Conjugacy classes of a division algebra -/

section Division

variable [IsDomain ℍ[F,c₁,c₂,c₃]]

/-- **Conjugacy in a quaternion division algebra.** Two elements of a quaternion algebra without
zero divisors are conjugate exactly when they have the same reduced characteristic polynomial. In
the split algebra this fails: a unipotent matrix has the characteristic polynomial of the identity.

The algebra need not be central: when it is not, it is a purely inseparable field extension of `F`
in characteristic two, where `x` is determined by its reduced norm `x²`. -/
theorem isConj_iff_reducedCharpoly_eq {x y : ℍ[F,c₁,c₂,c₃]} :
    IsConj x y ↔ reducedCharpoly c₁ c₂ c₃ x = reducedCharpoly c₁ c₂ c₃ y := by
  refine ⟨reducedCharpoly_eq_of_isConj, fun h ↦ ?_⟩
  obtain ⟨ht, hn⟩ := reducedCharpoly_eq_iff.1 h
  have han := (isDomain_iff_anisotropic_normForm c₁ c₂ c₃).1 inferInstance
  by_cases hz : ∃ z, y * z - z * star x ≠ 0
  · -- `u = y z - z (star x)` satisfies `u x = y u`, as `x` and `y` have the same trace and norm
    obtain ⟨z, hz⟩ := hz
    obtain ⟨u, hu⟩ := (anisotropic_normForm_iff c₁ c₂ c₃).1 han _ hz
    refine ⟨u, ?_⟩
    have hyy : y * y = y * (x + star x) - star x * x := by
      rw [← coe_reducedTrace, ht, coe_reducedTrace, star_mul_self, hn, ← self_mul_star]
      noncomm_ring
    have h₁ : (x + star x) * z = z * (x + star x) := by
      rw [← coe_reducedTrace, coe_commutes]
    have h₂ : star x * x * z = z * (star x * x) := by rw [star_mul_self, coe_commutes]
    rw [SemiconjBy, hu, mul_sub, ← mul_assoc y y, hyy, sub_mul _ _ z, mul_assoc y (x + star x), h₁,
      h₂]
    noncomm_ring
  · -- otherwise `y = star x` commutes with `i` and `j`, and this forces `star x = x`
    push Not at hz
    obtain rfl : y = star x := by simpa [sub_eq_zero] using hz 1
    have hc₃ : c₃ ≠ 0 := by
      rintro rfl
      have := han (⟨0, 0, 1, 0⟩ : ℍ[F,c₁,c₂,0]) (by simp [normForm_apply_coordinates])
      simpa using congrArg imJ this
    obtain ⟨-, hJ⟩ : _ ∧ x.imJ - (-x.imJ + -(c₂ * x.imK)) = 0 := by
      simpa [QuaternionAlgebra.ext_iff] using hz ⟨0, 1, 0, 0⟩
    obtain ⟨hK₂, hK, hI₂, hI⟩ : c₂ * x.imK = 0 ∧ -(c₃ * x.imK) - c₃ * x.imK = 0 ∧
        c₂ * x.imI = 0 ∧ -x.imI - x.imI = 0 := by
      simpa [QuaternionAlgebra.ext_iff, hc₃] using hz ⟨0, 0, 1, 0⟩
    have hK' : x.imK = -x.imK := mul_left_cancel₀ hc₃ (by linear_combination -hK)
    have hx : x = star x := by
      ext
      · simp [hI₂]
      · simpa using by linear_combination -hI
      · simpa using by linear_combination hJ - hK₂
      · simpa using hK'
    exact hx ▸ .refl _

/-- In a quaternion division algebra the elements matching a given matrix are conjugate. -/
theorem IsMatching.isConj {x y : ℍ[F,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) F}
    (hx : IsMatching x M) (hy : IsMatching y M) : IsConj x y :=
  isConj_iff_reducedCharpoly_eq.2 (hx.charpoly_eq.symm.trans hy.charpoly_eq)

/-- A matrix matching an element `x` of a quaternion division algebra is elliptic exactly when `x`
is not a scalar. So no matrix with two distinct eigenvalues in `F` is matched. -/
theorem IsMatching.irreducible_charpoly_iff {x : ℍ[F,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) F}
    (h : IsMatching x M) :
    Irreducible M.charpoly ↔ x ∉ (algebraMap F ℍ[F,c₁,c₂,c₃]).range := by
  rw [h.charpoly_eq, irreducible_reducedCharpoly_iff]

/-- **Matching is injective on conjugacy classes** of a quaternion division algebra. -/
theorem matchingClass_injective : Function.Injective (matchingClass c₁ c₂ c₃) := by
  refine ConjClasses.forall_isConj.2 fun u ↦ ConjClasses.forall_isConj.2 fun v h ↦ ?_
  rw [matchingClass_mk v, matchingClass_mk_eq_mk_iff (companionGL_notMem_range_scalar _ _)] at h
  refine ConjClasses.mk_eq_mk_iff_isConj.2 (IsConj.units_val_iff.1 (h.isConj ?_))
  exact isMatching_iff.2 (by simp)

variable [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]

/-- The central elements of the unit group of a quaternion division algebra are the scalars. -/
theorem mem_center_units_iff_mem_range_algebraMap {u : ℍ[F,c₁,c₂,c₃]ˣ} :
    u ∈ Subgroup.center ℍ[F,c₁,c₂,c₃]ˣ ↔
      (u : ℍ[F,c₁,c₂,c₃]) ∈ (algebraMap F ℍ[F,c₁,c₂,c₃]).range := by
  let := divisionRingOfFiniteDimensional F ℍ[F,c₁,c₂,c₃]
  have hu : u ∈ Subgroup.center ℍ[F,c₁,c₂,c₃]ˣ ↔
      (u : ℍ[F,c₁,c₂,c₃]) ∈ Subalgebra.center F ℍ[F,c₁,c₂,c₃] :=
    Set.ext_iff.1 Set.center_units_eq u
  rw [hu, Algebra.IsCentral.center_eq_bot, Algebra.mem_bot, RingHom.mem_range, Set.mem_range]

/-- A class of the unit group of a quaternion division algebra goes to an elliptic class exactly
when it is not the class of a central element. -/
theorem matchingClass_mem_ellipticConjClasses_iff {c : ConjClasses ℍ[F,c₁,c₂,c₃]ˣ} :
    matchingClass c₁ c₂ c₃ c ∈ ellipticConjClasses F ↔
      c ∈ ConjClasses.noncenter ℍ[F,c₁,c₂,c₃]ˣ := by
  obtain ⟨u, rfl⟩ := ConjClasses.mk_surjective c
  have hu : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (companionGL (reducedTrace c₁ c₂ c₃ u)
      (Units.map (normFormMonoidHom c₁ c₂ c₃) u) : Matrix (Fin 2) (Fin 2) F) :=
    isMatching_iff.2 (by simp)
  rw [matchingClass_mk, mk_mem_ellipticConjClasses_iff, hu.irreducible_charpoly_iff,
    ← mem_center_units_iff_mem_range_algebraMap, not_iff_comm]
  have hbij := ConjClasses.mk_bijOn ℍ[F,c₁,c₂,c₃]ˣ
  refine ⟨fun h ↦ ?_, fun h ↦ hbij.mapsTo h⟩
  obtain ⟨z, hz, hzu⟩ := hbij.surjOn h
  exact (ConjClasses.mk_eq_mk_iff_isConj.1 hzu).eq_of_left_mem_center hz ▸ hz

/-- **The bijection between conjugacy classes.** If every elliptic element of `GL₂(F)` is matched by
an element of the central quaternion division algebra `D`, then matching is a bijection from the
noncentral conjugacy classes of `Dˣ` to the elliptic conjugacy classes of `GL₂(F)`. The hypothesis
says that every quadratic extension of `F` generated by an elliptic element embeds in `D`
(`QuaternionAlgebra.exists_isMatching_iff_nonempty_algHom`). It fails for instance over `ℚ`. -/
theorem bijOn_matchingClass
    (h : ∀ g : GL (Fin 2) F, Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly →
      ∃ x : ℍ[F,c₁,c₂,c₃], IsMatching x (g : Matrix (Fin 2) (Fin 2) F)) :
    Set.BijOn (matchingClass c₁ c₂ c₃) (ConjClasses.noncenter ℍ[F,c₁,c₂,c₃]ˣ)
      (ellipticConjClasses F) := by
  refine ⟨fun c hc ↦ matchingClass_mem_ellipticConjClasses_iff.2 hc,
    matchingClass_injective.injOn, fun c hc ↦ ?_⟩
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  have hg := mk_mem_ellipticConjClasses_iff.1 hc
  obtain ⟨d, hd⟩ :=
    (mk_mem_range_matchingClass_iff (notMem_range_scalar_of_irreducible_charpoly hg)).2 (h g hg)
  exact ⟨d, matchingClass_mem_ellipticConjClasses_iff.1 (hd ▸ hc), hd⟩

end Division

end Field

end QuaternionAlgebra
