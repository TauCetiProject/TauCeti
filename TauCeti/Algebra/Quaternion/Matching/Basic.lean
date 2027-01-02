/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.Splitting
public import TauCeti.Algebra.Quaternion.ReducedCharpoly
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Elliptic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.Algebra.CentralSimple.Centralizer.Basic
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.Algebra.CentralSimple.Wedderburn
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Subgroup.Centralizer
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Ring.Subring.Center
import TauCeti.GroupTheory.GroupAction.ConjAct.Conjugators
import TauCeti.GroupTheory.Subgroup.Center
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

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

If `D` is central, matching elliptic elements have isomorphic centralizers: both are copies of
`F[X]/(charpoly M)`, and the isomorphism takes each element to a matching one. This is what allows
the same measure to be put on the two tori.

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
* `QuaternionAlgebra.exists_isMatching_iff_nonempty_algHom`,
  `QuaternionAlgebra.exists_isMatching_iff_isSplittingField`: an elliptic `M` is matched exactly
  when `F[X]/(charpoly M)` embeds in `D`, and, if `D` is central simple, exactly when it splits `D`.
* `QuaternionAlgebra.exists_isMatching_iff_represents`: outside characteristic two, `M` is matched
  by an element of `ℍ[F,a,b]` exactly when the pure norm form represents `det M - (tr M)² / 4`.
* `QuaternionAlgebra.exists_reducedTrace_eq_normForm_eq_iff_represents`: the same criterion for an
  element of `ℍ[F,a,b]` of given reduced trace and reduced norm.
* `QuaternionAlgebra.isConj_iff_reducedCharpoly_eq_of_notMem_range`: if `D` is a simple ring, two
  of its elements that are not scalars are conjugate exactly when they have the same reduced
  characteristic polynomial, whether or not `D` is a division algebra.
* `QuaternionAlgebra.isConj_of_reducedTrace_eq_of_normForm_eq_of_sq_ne`: in particular, elements
  with the same reduced trace and reduced norm are conjugate if their reduced characteristic
  polynomial has nonzero discriminant.
* `QuaternionAlgebra.bijOn_matchingClass`: if `D` is a central division algebra and every elliptic
  element is matched, matching is a bijection from the noncentral classes of `Dˣ` to the elliptic
  classes of `GL₂(F)`.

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

/-- A quaternion matches the companion matrix of its reduced characteristic polynomial. -/
theorem isMatching_companionFinTwo (x : ℍ[R,c₁,c₂,c₃]) :
    IsMatching x (companionFinTwo (reducedTrace c₁ c₂ c₃ x) (normForm c₁ c₂ c₃ x)) := by
  rw [isMatching_iff_charpoly_eq]
  nontriviality R
  rw [charpoly_fin_two, reducedCharpoly_def, trace_companionFinTwo, det_companionFinTwo]

/-- A quaternion and a matrix match exactly when the reduced trace and the reduced norm of the one
are the trace and the determinant of the other. -/
theorem isMatching_iff :
    IsMatching x M ↔ M.trace = reducedTrace c₁ c₂ c₃ x ∧ M.det = normForm c₁ c₂ c₃ x := by
  rw [isMatching_iff_charpoly_eq, ← isMatching_iff_charpoly_eq.1 (isMatching_companionFinTwo x),
    charpoly_eq_charpoly_iff_fin_two, trace_companionFinTwo, det_companionFinTwo]

/-- A scalar quaternion matches the scalar matrix with the same entry. -/
theorem isMatching_coe_scalar (r : R) :
    IsMatching (r : ℍ[R,c₁,c₂,c₃]) (scalar (Fin 2) r) := by
  simp [isMatching_iff, two_mul, sq]

/-- Every quaternion matches some matrix, for instance a companion matrix. -/
theorem exists_matrix_isMatching (x : ℍ[R,c₁,c₂,c₃]) : ∃ M, IsMatching x M :=
  ⟨_, isMatching_companionFinTwo x⟩

/-- When the quaternion algebra is split, a quaternion matches its image under any splitting. -/
theorem isMatching_algEquiv_matrix (e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R)
    (x : ℍ[R,c₁,c₂,c₃]) : IsMatching x (e x) :=
  isMatching_iff.2 ⟨trace_apply_eq_reducedTrace_of_algEquiv_matrix e x,
    det_apply_eq_normForm_of_algEquiv_matrix e x⟩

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

/-- Matching elements still match after a change of coefficients. -/
protected theorem map (h : IsMatching x M) {S : Type*} [CommRing S] {d₁ d₂ d₃ : S} (f : R →+* S)
    (h₁ : f c₁ = d₁) (h₂ : f c₂ = d₂) (h₃ : f c₃ = d₃) :
    IsMatching (TauCeti.QuaternionAlgebra.map c₁ c₂ c₃ f h₁ h₂ h₃ x) (M.map f) := by
  rw [isMatching_iff_charpoly_eq, charpoly_map, h.charpoly_eq, reducedCharpoly_map]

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

/-- In characteristic different from two, `ℍ[F,a,b]` contains an element of reduced trace `t` and
reduced norm `n` exactly when `⟨-a, -b, ab⟩` represents `n - t² / 4`. -/
theorem exists_reducedTrace_eq_normForm_eq_iff_represents [NeZero (2 : F)] (a b t n : F) :
    (∃ x : ℍ[F,a,b], reducedTrace a 0 b x = t ∧ normForm a 0 b x = n) ↔
      (QuadraticMap.weightedSumSquares F ![-a, -b, a * b]).Represents (n - t ^ 2 / 4) := by
  rw [← (pureNormFormIsometryEquivWeightedSumSquares a b).represents_iff]
  have := exists_isMatching_iff_represents (a := a) (b := b) (M := companionFinTwo t n)
  simpa [isMatching_iff, eq_comm] using this

end Existence

/-! ### Centralizers of matching elements -/

section Centralizer

variable [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]

namespace IsMatching

variable {x : ℍ[F,c₁,c₂,c₃]} {M : Matrix (Fin 2) (Fin 2) F}

/-- **Matching elliptic elements have isomorphic centralizers**, when the quaternion algebra is
central. Both centralizers are copies of the
quadratic field `F[X]/(charpoly M)`, and the isomorphism takes `q(x)` to `q(M)` for every polynomial
`q`, by `QuaternionAlgebra.IsMatching.coe_centralizerAlgEquiv_aeval`. -/
noncomputable def centralizerAlgEquiv (h : IsMatching x M) (hM : Irreducible M.charpoly) :
    Subalgebra.centralizer F {x} ≃ₐ[F] Subalgebra.centralizer F {M} :=
  (AdjoinRoot.equivCentralizer (finrank_eq_four c₁ c₂ c₃) hM (by simp [charpoly_natDegree_eq_dim])
      (h.charpoly_eq ▸ aeval_reducedCharpoly x)).symm.trans
    (AdjoinRoot.equivCentralizer (by simp [Module.finrank_matrix]) hM
      (by simp [charpoly_natDegree_eq_dim]) M.aeval_self_charpoly)

/-- The isomorphism of centralizers takes `q(x)` to `q(M)`, for every polynomial `q`. -/
@[simp]
theorem coe_centralizerAlgEquiv_aeval (h : IsMatching x M) (hM : Irreducible M.charpoly) (q : F[X])
    (hq : aeval x q ∈ Subalgebra.centralizer F {x}) :
    (h.centralizerAlgEquiv hM ⟨aeval x q, hq⟩ : Matrix (Fin 2) (Fin 2) F) = aeval M q := by
  simp [centralizerAlgEquiv]

/-- The isomorphism of centralizers takes `x` to `M`. -/
@[simp]
theorem coe_centralizerAlgEquiv_self (h : IsMatching x M) (hM : Irreducible M.charpoly)
    (hx : x ∈ Subalgebra.centralizer F {x}) :
    (h.centralizerAlgEquiv hM ⟨x, hx⟩ : Matrix (Fin 2) (Fin 2) F) = M := by
  simp [centralizerAlgEquiv]

/-- The inverse isomorphism of centralizers takes `q(M)` to `q(x)`, for every polynomial `q`. -/
@[simp]
theorem coe_centralizerAlgEquiv_symm_aeval (h : IsMatching x M) (hM : Irreducible M.charpoly)
    (q : F[X]) (hq : aeval M q ∈ Subalgebra.centralizer F {M}) :
    ((h.centralizerAlgEquiv hM).symm ⟨aeval M q, hq⟩ : ℍ[F,c₁,c₂,c₃]) = aeval x q := by
  simp [centralizerAlgEquiv]

/-- The inverse isomorphism of centralizers takes `M` to `x`. -/
@[simp]
theorem coe_centralizerAlgEquiv_symm_self (h : IsMatching x M) (hM : Irreducible M.charpoly)
    (hM' : M ∈ Subalgebra.centralizer F {M}) :
    ((h.centralizerAlgEquiv hM).symm ⟨M, hM'⟩ : ℍ[F,c₁,c₂,c₃]) = x := by
  simp [centralizerAlgEquiv]

/-- The isomorphism of centralizers takes each element to a matching element. -/
theorem isMatching_centralizerAlgEquiv (h : IsMatching x M) (hM : Irreducible M.charpoly)
    (c : Subalgebra.centralizer F {x}) :
    IsMatching (c : ℍ[F,c₁,c₂,c₃]) (h.centralizerAlgEquiv hM c : Matrix (Fin 2) (Fin 2) F) := by
  set N := (h.centralizerAlgEquiv hM c : Matrix (Fin 2) (Fin 2) F) with hN
  by_cases hc : (c : ℍ[F,c₁,c₂,c₃]) ∈ (algebraMap F ℍ[F,c₁,c₂,c₃]).range
  · obtain ⟨r, hr⟩ := hc
    obtain rfl : c = algebraMap F _ r := Subtype.ext hr.symm
    exact isMatching_iff.2 (by simp [hN, two_mul, sq, algebraMap_eq_diagonal])
  · -- both characteristic polynomials are the minimal polynomial
    have hmin : reducedCharpoly c₁ c₂ c₃ c = minpoly F N := by
      rw [← minpoly_eq_reducedCharpoly hc, hN]
      exact (minpoly.algHom_eq (Subalgebra.val _) Subtype.val_injective c).trans
        ((minpoly.algEquiv_eq (h.centralizerAlgEquiv hM) c).symm.trans
          (minpoly.algHom_eq (Subalgebra.val _) Subtype.val_injective _).symm)
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_reducedCharpoly _ _ _ _) N.charpoly_monic
      (hmin ▸ minpoly.dvd F N N.aeval_self_charpoly) ?_
    simp [charpoly_natDegree_eq_dim]

/-- **Matching elliptic elements have isomorphic centralizers in `Dˣ` and in `GL₂(F)`**, when `D` is
central. -/
noncomputable def centralizerMulEquiv {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) :
    Subgroup.centralizer {u} ≃* Subgroup.centralizer {g} :=
  -- `Submonoid.centralizer s` is by definition the submonoid underlying
  -- `Subalgebra.centralizer F s`, so the maps compose, although their types name them differently
  (centralizerEquivStabilizer u).trans <| (unitsCentralizerEquiv _ u).symm.trans <|
    (Units.mapEquiv (h.centralizerAlgEquiv hg).toMulEquiv).trans <|
      (unitsCentralizerEquiv _ g).trans (centralizerEquivStabilizer g).symm

/-- The centralizer in `Dˣ` of an element matching an elliptic element of `GL₂(F)` is commutative,
when `D` is central. -/
theorem isMulCommutative_centralizer {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) :
    IsMulCommutative (Subgroup.centralizer {u}) :=
  (h.centralizerMulEquiv hg).isMulCommutative.2 <|
    isMulCommutative_centralizer_of_notMem_range_scalar <|
      notMem_range_scalar_of_irreducible_charpoly hg

/-- The isomorphism of the centralizers in the unit groups is the one of the centralizers in the
algebras. -/
theorem coe_centralizerMulEquiv {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) (w : Subgroup.centralizer {u})
    (hw : ((w : ℍ[F,c₁,c₂,c₃]ˣ) : ℍ[F,c₁,c₂,c₃]) ∈
      Subalgebra.centralizer F {(u : ℍ[F,c₁,c₂,c₃])}) :
    ((h.centralizerMulEquiv hg w : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      h.centralizerAlgEquiv hg ⟨(w : ℍ[F,c₁,c₂,c₃]ˣ), hw⟩ := by
  have hv : (((unitsCentralizerEquiv _ u).symm (centralizerEquivStabilizer u w)).val :
      ℍ[F,c₁,c₂,c₃]) = (w : ℍ[F,c₁,c₂,c₃]ˣ) := by simp
  -- by definition, the maps in the middle of `centralizerMulEquiv` act on the underlying elements
  -- of the algebras by `centralizerAlgEquiv`
  exact (congrArg Units.val (coe_centralizerEquivStabilizer_symm_apply g _)).trans <|
    congrArg (fun c ↦ (h.centralizerAlgEquiv hg c : Matrix (Fin 2) (Fin 2) F)) (Subtype.ext hv)

/-- The inverse isomorphism of the centralizers in the unit groups is the one of the centralizers in
the algebras. -/
theorem coe_centralizerMulEquiv_symm {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) (w : Subgroup.centralizer {g})
    (hw : ((w : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈
      Subalgebra.centralizer F {(g : Matrix (Fin 2) (Fin 2) F)}) :
    (((h.centralizerMulEquiv hg).symm w : ℍ[F,c₁,c₂,c₃]ˣ) : ℍ[F,c₁,c₂,c₃]) =
      (h.centralizerAlgEquiv hg).symm ⟨(w : GL (Fin 2) F), hw⟩ := by
  obtain ⟨v, rfl⟩ := (h.centralizerMulEquiv hg).surjective w
  have hv : ((v : ℍ[F,c₁,c₂,c₃]ˣ) : ℍ[F,c₁,c₂,c₃]) ∈
      Subalgebra.centralizer F {(u : ℍ[F,c₁,c₂,c₃])} :=
    Subalgebra.mem_centralizer_singleton_iff.2
      (mem_centralizer_singleton_iff_commute_val.1 v.property)
  have key : ⟨_, hw⟩ = h.centralizerAlgEquiv hg ⟨_, hv⟩ :=
    Subtype.ext (h.coe_centralizerMulEquiv hg v hv)
  rw [MulEquiv.symm_apply_apply, key, AlgEquiv.symm_apply_apply]

/-- The isomorphism of the centralizers in the unit groups takes `u` to `g`. -/
@[simp]
theorem coe_centralizerMulEquiv_self {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly)
    (hu : u ∈ Subgroup.centralizer {u}) :
    (h.centralizerMulEquiv hg ⟨u, hu⟩ : GL (Fin 2) F) = g :=
  Units.ext <| (h.coe_centralizerMulEquiv hg _ (by simp [Subalgebra.mem_centralizer_iff])).trans
    (h.coe_centralizerAlgEquiv_self hg _)

/-- The inverse isomorphism of the centralizers in the unit groups takes `g` to `u`. -/
@[simp]
theorem coe_centralizerMulEquiv_symm_self {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly)
    (hg' : g ∈ Subgroup.centralizer {g}) :
    ((h.centralizerMulEquiv hg).symm ⟨g, hg'⟩ : ℍ[F,c₁,c₂,c₃]ˣ) = u := by
  have hu : u ∈ Subgroup.centralizer {u} := Subgroup.mem_centralizer_singleton_iff.2 rfl
  rw [(MulEquiv.symm_apply_eq _).2 (Subtype.ext (h.coe_centralizerMulEquiv_self hg hu)).symm]

/-- The isomorphism of centralizers takes the scalar `z` to the scalar matrix `z`. -/
@[simp]
theorem coe_centralizerMulEquiv_algebraMap {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) (z : Fˣ)
    (hz : Units.map (algebraMap F ℍ[F,c₁,c₂,c₃] : F →* ℍ[F,c₁,c₂,c₃]) z ∈
      Subgroup.centralizer {u}) :
    (h.centralizerMulEquiv hg ⟨_, hz⟩ : GL (Fin 2) F) = GeneralLinearGroup.scalar (Fin 2) z := by
  have hz' : ((Units.map (algebraMap F ℍ[F,c₁,c₂,c₃] : F →* ℍ[F,c₁,c₂,c₃]) z : ℍ[F,c₁,c₂,c₃]ˣ) :
      ℍ[F,c₁,c₂,c₃]) ∈ Subalgebra.centralizer F {(u : ℍ[F,c₁,c₂,c₃])} := by
    simpa using (Subalgebra.centralizer F {(u : ℍ[F,c₁,c₂,c₃])}).algebraMap_mem (z : F)
  have key : (⟨_, hz'⟩ : Subalgebra.centralizer F {(u : ℍ[F,c₁,c₂,c₃])}) = algebraMap F _ (z : F) :=
    Subtype.ext (by simp)
  refine Units.ext ?_
  rw [h.coe_centralizerMulEquiv hg _ hz', key, AlgEquiv.commutes]
  exact (GeneralLinearGroup.scalar_val_eq_algebraMap (Fin 2) z).symm

/-- The inverse isomorphism of centralizers takes the scalar matrix `z` to the scalar `z`. -/
@[simp]
theorem coe_centralizerMulEquiv_symm_scalar {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) (z : Fˣ)
    (hz : GeneralLinearGroup.scalar (Fin 2) z ∈ Subgroup.centralizer {g}) :
    ((h.centralizerMulEquiv hg).symm ⟨_, hz⟩ : ℍ[F,c₁,c₂,c₃]ˣ) =
      Units.map (algebraMap F ℍ[F,c₁,c₂,c₃] : F →* ℍ[F,c₁,c₂,c₃]) z := by
  have hz' := Subgroup.center_le_centralizer {u}
    (Subgroup.range_unitsMap_algebraMap_le_center F ℍ[F,c₁,c₂,c₃] ⟨z, rfl⟩)
  rw [(MulEquiv.symm_apply_eq _).2
    (Subtype.ext (h.coe_centralizerMulEquiv_algebraMap hg z hz')).symm]

/-- The isomorphism of the centralizers in the unit groups takes each element to a matching
element. -/
theorem isMatching_centralizerMulEquiv {u : ℍ[F,c₁,c₂,c₃]ˣ} {g : GL (Fin 2) F}
    (h : IsMatching (u : ℍ[F,c₁,c₂,c₃]) (g : Matrix (Fin 2) (Fin 2) F))
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) (w : Subgroup.centralizer {u}) :
    IsMatching ((w : ℍ[F,c₁,c₂,c₃]ˣ) : ℍ[F,c₁,c₂,c₃])
      ((h.centralizerMulEquiv hg w : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
  rw [h.coe_centralizerMulEquiv hg w (Subalgebra.mem_centralizer_singleton_iff.2
    (mem_centralizer_singleton_iff_commute_val.1 w.property))]
  exact h.isMatching_centralizerAlgEquiv hg _

end IsMatching

end Centralizer

/-! ### The map on conjugacy classes -/

section Class

/-- **Conjugacy in a simple quaternion algebra.** Two elements that are not scalars are
conjugate exactly when they have the same reduced characteristic polynomial. For a division algebra
this is `QuaternionAlgebra.isConj_iff_reducedCharpoly_eq`, where scalars are allowed; in the split
algebra a unipotent and the identity show that they must be excluded. -/
theorem isConj_iff_reducedCharpoly_eq_of_notMem_range [IsSimpleRing ℍ[F,c₁,c₂,c₃]]
    {x y : ℍ[F,c₁,c₂,c₃]}
    (hx : x ∉ (algebraMap F ℍ[F,c₁,c₂,c₃]).range) (hy : y ∉ (algebraMap F ℍ[F,c₁,c₂,c₃]).range) :
    IsConj x y ↔ reducedCharpoly c₁ c₂ c₃ x = reducedCharpoly c₁ c₂ c₃ y := by
  refine ⟨reducedCharpoly_eq_of_isConj, fun h ↦ ?_⟩
  rcases IsSimpleRing.isDomain_or_nonempty_algEquiv_matrix (K := F) (A := ℍ[F,c₁,c₂,c₃])
    Nat.prime_two (finrank_eq_four c₁ c₂ c₃) with hD | ⟨⟨e⟩⟩
  · exact isConj_iff_reducedCharpoly_eq.2 h
  · -- both images are conjugate to the companion matrix of the reduced characteristic polynomial
    have key {z : ℍ[F,c₁,c₂,c₃]} (hz : z ∉ (algebraMap F ℍ[F,c₁,c₂,c₃]).range) :
        IsConj (e z) (companionFinTwo (reducedTrace c₁ c₂ c₃ z) (normForm c₁ c₂ c₃ z)) := by
      have h := isMatching_algEquiv_matrix e z
      rw [← h.trace_eq, ← h.det_eq]
      refine isConj_companionFinTwo ?_
      rintro ⟨r, hr⟩
      exact hz ⟨r, e.injective (by rw [e.commutes, ← hr, algebraMap_eq_diagonal]; simp)⟩
    obtain ⟨ht, hn⟩ := reducedCharpoly_eq_iff.1 h
    have hxy := key hx
    rw [ht, hn] at hxy
    simpa using (e.symm : _ →* ℍ[F,c₁,c₂,c₃]).map_isConj (hxy.trans (key hy).symm)

/-- Two elements of a simple quaternion algebra with the same reduced trace `t` and the same
reduced norm `n` are conjugate if the discriminant `t² - 4 n` of their reduced characteristic
polynomial is not zero. -/
theorem isConj_of_reducedTrace_eq_of_normForm_eq_of_sq_ne [IsSimpleRing ℍ[F,c₁,c₂,c₃]]
    {x y : ℍ[F,c₁,c₂,c₃]}
    (ht : reducedTrace c₁ c₂ c₃ x = reducedTrace c₁ c₂ c₃ y)
    (hn : normForm c₁ c₂ c₃ x = normForm c₁ c₂ c₃ y)
    (h4 : reducedTrace c₁ c₂ c₃ x ^ 2 ≠ 4 * normForm c₁ c₂ c₃ x) : IsConj x y := by
  have key {z : ℍ[F,c₁,c₂,c₃]} (hz : reducedTrace c₁ c₂ c₃ z ^ 2 ≠ 4 * normForm c₁ c₂ c₃ z) :
      z ∉ (algebraMap F ℍ[F,c₁,c₂,c₃]).range := by
    rintro ⟨r, rfl⟩
    rw [coe_algebraMap, normForm_coe, reducedTrace_coe] at hz
    exact hz (by ring)
  exact (isConj_iff_reducedCharpoly_eq_of_notMem_range (key h4) (key (ht ▸ hn ▸ h4))).2
    (reducedCharpoly_eq_iff.2 ⟨ht, hn⟩)

/-- An invertible quaternion matches the companion element of `GL₂(F)` which has its reduced trace
as trace and its reduced norm as determinant. -/
theorem isMatching_companionGL (u : ℍ[F,c₁,c₂,c₃]ˣ) :
    IsMatching (u : ℍ[F,c₁,c₂,c₃]) (companionGL (reducedTrace c₁ c₂ c₃ u)
      (Units.map (normFormMonoidHom c₁ c₂ c₃) u) : Matrix (Fin 2) (Fin 2) F) := by
  simpa using isMatching_companionFinTwo (u : ℍ[F,c₁,c₂,c₃])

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

@[simp]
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
  exact ConjClasses.mk_eq_mk_iff_isConj.2
    (IsConj.units_val_iff.1 (h.isConj (isMatching_companionGL v)))

variable [Algebra.IsCentral F ℍ[F,c₁,c₂,c₃]]

/-- A class of the unit group of a central quaternion division algebra goes to an elliptic class
exactly when it is not the class of a central element. -/
theorem matchingClass_mem_ellipticConjClasses_iff {c : ConjClasses ℍ[F,c₁,c₂,c₃]ˣ} :
    matchingClass c₁ c₂ c₃ c ∈ ellipticConjClasses F ↔
      c ∈ ConjClasses.noncenter ℍ[F,c₁,c₂,c₃]ˣ := by
  obtain ⟨u, rfl⟩ := ConjClasses.mk_surjective c
  rw [matchingClass_mk, mk_mem_ellipticConjClasses_iff,
    (isMatching_companionGL u).irreducible_charpoly_iff, ConjClasses.mk_mem_noncenter_iff,
    not_iff_not]
  let := divisionRingOfFiniteDimensional F ℍ[F,c₁,c₂,c₃]
  exact (Units.mem_center_iff_mem_range_algebraMap F).symm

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
