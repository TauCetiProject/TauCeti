/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ext.EulerAdmissible
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.PowerSeries
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.ProjectiveCoordinates
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Betti Poincaré series of graded modules

Let `A` be a graded `k`-algebra with grading `𝒜 : ℤ → Submodule k A`, and let `P` be a graded
projective resolution of a graded module `M` by finitely generated `A`-modules. Given a Laurent
basis `[Pᵢ]` of the graded Grothendieck group `K₀^gr(proj A)` of finite graded projectives, write
`[Pₙ] = ∑ᵢ βⁿᵢ(q) [Pᵢ]`. When `Pₙ ≅ ⨁_{i,d} Pᵢ{d}^{βⁿ_{i,d}}`, the coordinate `βⁿᵢ(q)` is
`∑_d βⁿ_{i,d} qᵈ` because `[Pᵢ{d}] = qᵈ [Pᵢ]`. The **Betti Poincaré series** of `P` at `[Pᵢ]` is
the formal power series `∑ₙ βⁿᵢ(q) tⁿ`, recording both the homological degree `t` and the internal
degree `q`. For an indexed family of resolved modules, the series form the **Betti Poincaré
matrix**, with rows indexed by the projective basis and columns by the family.

Without assuming a field, `Ext`, or finite-dimensionality of `A`:

* shifting a resolution from `M` to `M{d}` (`GradedProjectiveResolution.shiftObj`) multiplies every
  Betti Poincaré series by `qᵈ` (`bettiPoincarePowerSeries_shiftObj`);
* when `𝒜` decomposes `A`, termwise uniqueness of minimal graded projective resolutions
  (`GradedProjectiveResolution.IsMinimal.termObjIso`) makes the Betti Poincaré series and matrix
  independent of the chosen minimal resolutions whenever the resolution terms have gradings bounded
  below — in particular automatically over a nonnegatively graded algebra or when terms are finite
  over `k` (`IsMinimal.bettiPoincarePowerSeries_eq`,
  `IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg`,
  `IsMinimal.bettiPoincarePowerSeries_eq_of_finite`).

Over a field `k` (with `A` possibly infinite-dimensional over `k`, such as `k[x]`), let `[Pᵢ]` be
the basis of degree-zero idempotent projectives `[A eᵢ]`. For a single index `i` and a single
finite-dimensional degree-zero target `N` satisfying `gdim(eⱼ • N) = 0` for every `j ≠ i`, the
diagonal value `gdim(eᵢ • N) = dim_k(eᵢ • N₀)` is a constant Laurent polynomial, and:

* for a linear resolution with finitely generated terms (without minimality or `HasExt`), all
  off-diagonal coefficients of the Betti Poincaré series at `Pᵢ` vanish whenever
  `gdim(eᵢ • N) ≠ 0` (`IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne`);
* when `P` is minimal, differentials vanish on graded maps into `N{j}`, so `Extⁿ(M, N{j})` is
  isomorphic to `Pₙ ⟶ N{j}`, whose `k`-dimension is the coefficient of `qʲ` in
  `gdim(eᵢ • N) · βⁿᵢ(q)`. Consequently `gdim(eᵢ • N)` times the Betti Poincaré series at `Pᵢ` is
  the bigraded Ext Poincaré power series of `M` against `N`
  (`IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries`);
* when `gdim(eᵢ • N) ≠ 0`, every resolution has nonnegative Betti coefficients at `Pᵢ`. For a
  minimal resolution with bounded-below terms, vanishing of `M` below degree `c` forces vanishing
  strictly below `j = c + n`, giving `Bigraded.HasEulerPowerSeries` when `c = 0`.

For the matrix and linearity criteria, take an indexed family `S` of finite-dimensional
degree-zero targets satisfying `gdim(eᵢ • Sⱼ) = 0` for `i ≠ j`:

* when `gdim(eᵢ • Sᵢ) = 1` for all `i`, the transposed Betti Poincaré matrix of minimal
  resolutions of `S` equals `bigradedExtPoincarePowerSeriesMatrix`;
* over a nonnegatively graded algebra whose degree-zero piece `𝒜 0` is finite-dimensional over `k`,
  if `gdim(eᵢ • Sᵢ) ≠ 0` for every `i`, a resolution with finitely generated terms
  is linear if and only if its Betti Poincaré series are supported on the diagonal `j = n`
  (`isLinear_iff_diagonal_bettiPoincarePowerSeries`).

The resolution may be infinite. Each coefficient depends on a single term. Only statements
that mention Ext require an explicit `HasExt` instance, in any universe.

## Main definitions

* `TauCeti.GradedProjectiveResolution.bettiPoincarePowerSeries`: the Betti Poincaré series of a
  resolution at a projective basis vector.
* `TauCeti.bettiPoincarePowerSeriesMatrix`: the Betti Poincaré series of a family of resolutions,
  as a matrix.

## Main results

In the namespace `TauCeti.GradedProjectiveResolution`:

* `coeff_bettiPoincarePowerSeries_eq_zero_of_subsingleton`, `trunc_bettiPoincarePowerSeries`, and
  `eval_trunc_bettiPoincarePowerSeries`: vanishing terms, polynomial truncation for finite
  resolutions, and evaluation at `t = -1`.
* `of_finiteProjectiveTerm_shiftObj` and `bettiPoincarePowerSeries_shiftObj`: regrading `M` to
  `M{d}` multiplies each term class and Betti Poincaré series by `qᵈ`.
* `IsMinimal.finiteProjectiveTermIso`, `IsMinimal.bettiPoincarePowerSeries_eq`,
  `IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg`, and
  `IsMinimal.bettiPoincarePowerSeries_shiftObj_eq`: independence for bounded-below terms
  and shift laws via uniqueness of minimal resolutions.
* `IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne`: Ext-free off-diagonal vanishing
  for a linear resolution with finitely generated terms against a single isolated target `N`.
* `IsMinimal.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries`,
  `IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries`, and
  `IsMinimal.C_finrank_mul_eulerPowerSeries`: scalar Betti–Ext comparisons against a single
  isolated target `N` without assuming `A` is finite-dimensional over `k`.
* `coeff_coeff_bettiPoincarePowerSeries_nonneg`,
  `IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow`, and
  `IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow`: nonnegativity,
  lower-triangular vanishing, and `Bigraded.HasEulerPowerSeries` at `Pᵢ` detected by a target `N`
  with `gdim(eᵢ • N) ≠ 0`.
* `isLinear_iff_diagonal_bettiPoincarePowerSeries`: diagonal-support characterization of
  linear resolutions without assuming minimality or simplicity of the targets.

In the namespace `TauCeti`:

* `bettiPoincarePowerSeriesMatrix_eq` and `bettiPoincarePowerSeriesMatrix_eq_of_nonneg`:
  independence of the Betti Poincaré matrix from the chosen minimal resolutions.
* `bettiPoincarePowerSeriesMatrix_transpose_eq_bigradedExtPoincarePowerSeriesMatrix`: transposed
  Betti–Ext matrix identity for a family `S` with `gdim(eᵢ • Sᵢ) = 1`.
* `forall_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix` and
  `forall_exists_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix`: diagonal-support
  characterizations of linear resolutions for families.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Sections 1.2 and 2.11, for minimal and linear resolutions and their Poincaré series.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Section 20, for
  uniqueness of minimal projective resolutions.
* P. Webb, *A Course in Finite Group Representation Theory*, Proposition 7.4.1, for the factor
  `dim_k End_A(Sᵢ)` in the pairing of projective covers with simples over a general field.

The scalar Betti–Ext comparison and Ext-free linear off-diagonal vanishing go directly through the
Hom-coordinate API in `TauCeti.Algebra.Category.GradedModuleCat.CartanMap.HomCoordinate`
(`TauCeti.coeff_invert_smulGradedDimension_mul_repr` and
`TauCeti.smulGradedDimension_mul_repr_of_isGeneratedInDegree`), where a single isolated target `N`
suffices. The converse uses the Hom coordinate of the universal degree quotient of each term
and graded Nakayama, independently of the differentials and the family of detecting targets.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian LaurentPolynomial
open scoped Matrix Pointwise

universe uk uA uI uJ w

/-! ### Definition, truncation, and internal shifts -/

section Definition

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {I : Type uI}

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}

section Series

variable (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
  [∀ n, Module.Finite A (r.X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- The **Betti Poincaré series** of a graded projective resolution `P` by finitely generated
terms at the `i`th vector of a Laurent basis `bP` of graded projective `K₀`: the power series whose
coefficient of `tⁿ` is the `i`th coordinate of `[Pₙ]`. For the basis of indecomposable graded
projectives `Pᵢ` and `Pₙ ≅ ⨁_{i,d} Pᵢ{d}^{βⁿ_{i,d}}`, this is `∑_{n,d} βⁿ_{i,d} qᵈ tⁿ`. The
series is defined for any such resolution; for minimal resolutions with bounded-below terms over a
decomposed grading it depends only on the resolved module
(`TauCeti.GradedProjectiveResolution.IsMinimal.bettiPoincarePowerSeries_eq`). -/
def bettiPoincarePowerSeries (i : I) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n ↦ bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i

/-- The coefficient of `tⁿ` in the Betti Poincaré series is the `i`th coordinate of `[Pₙ]`. -/
@[simp]
theorem coeff_bettiPoincarePowerSeries (i : I) (n : ℕ) :
    PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) =
      bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i := by
  simp [bettiPoincarePowerSeries]

/-- The constant term (`n = 0`) of `r.bettiPoincarePowerSeries bP i` is the `i`th coordinate of
`[P₀]`. -/
@[simp]
theorem constantCoeff_bettiPoincarePowerSeries (i : I) :
    PowerSeries.constantCoeff (r.bettiPoincarePowerSeries bP i) =
      bP.repr (LaurentK0.of.{uA} _ (r.finiteProjectiveTerm 0)) i := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bettiPoincarePowerSeries]

/-- A vanishing term of a resolution contributes nothing to its Betti Poincaré series. -/
theorem coeff_bettiPoincarePowerSeries_eq_zero_of_subsingleton (i : I) {n : ℕ}
    (hn : Subsingleton (r.X n)) :
    PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) = 0 := by
  have hZ : Limits.IsZero (r.finiteProjectiveTerm n) :=
    Limits.IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      (by simpa using GradedModuleCat.isZero_of_subsingleton (r.termObj n))
  rw [coeff_bettiPoincarePowerSeries, ← LaurentK0.ofExactK0_exactK0_of.{uA},
    ExactK0.of_eq_zero_of_isZero.{uA} hZ, map_zero, map_zero, Finsupp.zero_apply]

/-- **The Betti Poincaré series of a finite resolution is a polynomial.** If the terms of the
resolution vanish above homological degree `N`, its Betti Poincaré series agrees with its
truncation below `t^(N + 1)`. -/
theorem trunc_bettiPoincarePowerSeries (i : I) {N : ℕ}
    (hN : ∀ n, N < n → Subsingleton (r.X n)) :
    (PowerSeries.trunc (N + 1) (r.bettiPoincarePowerSeries bP i) : PowerSeries _) =
      r.bettiPoincarePowerSeries bP i := by
  ext n : 1
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · exact (r.coeff_bettiPoincarePowerSeries_eq_zero_of_subsingleton bP i (hN n (by omega))).symm

/-- The Betti Poincaré series truncated below `t^(N + 1)` and evaluated at `t = -1` is the
coordinate of the alternating class `∑_{n ≤ N} (-1)ⁿ [P_n]` of the terms. -/
theorem eval_trunc_bettiPoincarePowerSeries (i : I) (N : ℕ) :
    (PowerSeries.trunc (N + 1) (r.bettiPoincarePowerSeries bP i)).eval (-1) =
      bP.repr (∑ n ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ n • LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n)) i := by
  rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range, map_sum,
    Finset.sum_apply']
  exact Finset.sum_congr rfl fun n _ ↦ by simp [coeff_bettiPoincarePowerSeries, mul_comm]

end Series

/-- Over a finite index type, the `tⁿ` coefficients of `r.bettiPoincarePowerSeries bP` reconstruct
the class `[Pₙ]` in `K₀^gr(proj A)`. -/
theorem of_finiteProjectiveTerm_eq_sum_bettiPoincarePowerSeries [Fintype I]
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading) [∀ n, Module.Finite A (r.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜))) (n : ℕ) :
    LaurentK0.of.{uA} _ (r.finiteProjectiveTerm n) =
      ∑ i, PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) • bP i := by
  simp only [coeff_bettiPoincarePowerSeries, bP.sum_repr]

/-! ### Internal shifts -/

/-- If `Pₙ` is graded-isomorphic to an internal shift `P{d}` of a projective representing `bP j`,
the `n`th Betti coefficient at `i` is `qᵈ` for `i = j` and `0` otherwise. -/
theorem coeff_bettiPoincarePowerSeries_of_iso_shiftObj [DecidableEq I]
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading) [∀ n, Module.Finite A (r.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    {n : ℕ} {P : (gradedFiniteProjectiveModules 𝒜).FullSubcategory} {j : I}
    (hbP : bP j = LaurentK0.of.{uA} _ P) {d : ℤ} (e : r.termObj n ≅ P.obj.shiftObj d) (i : I) :
    PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i) =
      if i = j then T d else 0 := by
  have hiso : r.finiteProjectiveTerm n ≅
      ⟨P.obj.shiftObj d, gradedFiniteProjectiveModules_shiftObj P.property d⟩ :=
    (gradedFiniteProjectiveModules 𝒜).fullyFaithfulι.preimageIso
      (eqToIso (r.finiteProjectiveTerm_obj n) ≪≫ e)
  rw [coeff_bettiPoincarePowerSeries, LaurentK0.of_congr.{uA} _ hiso,
    laurentK0_projective_of_shiftObj P d, ← hbP, map_smul, bP.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  simp [eq_comm]

variable (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)

/-- Shifting a resolution to `M{d}` multiplies the class of each resolution term by `qᵈ`. -/
@[simp]
theorem of_finiteProjectiveTerm_shiftObj (d : ℤ) (n : ℕ) [Module.Finite A (r.X n)] :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        ((r.shiftObj d).finiteProjectiveTerm n) =
      (T d : LaurentPolynomial ℤ) •
        LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (r.finiteProjectiveTerm n) := by
  have hterm : (r.shiftObj d).finiteProjectiveTerm n =
      ⟨(r.finiteProjectiveTerm n).obj.shiftObj d,
        gradedFiniteProjectiveModules_shiftObj (r.finiteProjectiveTerm n).property d⟩ :=
    ObjectProperty.FullSubcategory.ext (by simp)
  rw [hterm]
  exact laurentK0_projective_of_shiftObj (r.finiteProjectiveTerm n) d

/-- **Internal-shift law for Betti Poincaré series**: shifting a resolution of `M` to `M{d}`
multiplies each Betti Poincaré power series by `qᵈ`. -/
@[simp]
theorem bettiPoincarePowerSeries_shiftObj [∀ n, Module.Finite A (r.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜))) (d : ℤ) (i : I) :
    (r.shiftObj d).bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r.bettiPoincarePowerSeries bP i := by
  ext n : 1
  rw [coeff_bettiPoincarePowerSeries, of_finiteProjectiveTerm_shiftObj, map_smul,
    Finsupp.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, coeff_bettiPoincarePowerSeries]

end GradedProjectiveResolution

/-! ### Families of resolutions -/

variable {J : Type uJ} {M : J → GradedModuleCat.{uA} 𝒜}
  (r : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading)
  [∀ j n, Module.Finite A ((r j).X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- The **Betti Poincaré matrix** of a family of graded projective resolutions by finitely
generated terms: the `(i, j)` entry is the Betti Poincaré series of the `j`th resolution at the
`i`th projective basis vector. Rows are indexed by the projective basis, columns by the family. -/
def bettiPoincarePowerSeriesMatrix : Matrix I J (PowerSeries (LaurentPolynomial ℤ)) :=
  fun i j ↦ (r j).bettiPoincarePowerSeries bP i

/-- An entry of the Betti Poincaré matrix is a Betti Poincaré series. -/
@[simp]
theorem bettiPoincarePowerSeriesMatrix_apply (i : I) (j : J) :
    bettiPoincarePowerSeriesMatrix r bP i j = (r j).bettiPoincarePowerSeries bP i :=
  (rfl)

/-- Shifting each resolved module `M j` by `d j` multiplies the `j`th column of the Betti Poincaré
matrix by `q^{d j}`. -/
theorem bettiPoincarePowerSeriesMatrix_shiftObj (d : J → ℤ) (i : I) (j : J) :
    bettiPoincarePowerSeriesMatrix (fun j ↦ (r j).shiftObj (d j)) bP i j =
      PowerSeries.C (T (d j)) * bettiPoincarePowerSeriesMatrix r bP i j :=
  (r j).bettiPoincarePowerSeries_shiftObj bP (d j) i

end Definition

/-! ### Minimal-resolution independence and shift laws -/

section MinimalUniqueness

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [DirectSum.Decomposition 𝒜]
  {I : Type uI}

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  {r₁ r₂ : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}

section TermIso

variable (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal)
  (hb₁ : ∀ m, ∃ b : ℤ, ∀ p < b, (r₁.grading m).piece p = ⊥)
  (hb₂ : ∀ m, ∃ b : ℤ, ∀ p < b, (r₂.grading m).piece p = ⊥) (n : ℕ)
  [Module.Finite A (r₁.X n)] [Module.Finite A (r₂.X n)]

include hr₁ hr₂ hb₁ hb₂

/-- Any two minimal graded projective resolutions of `M` with bounded-below terms have isomorphic
finite-projective terms in any homological degree `n` where both `n`th terms are finitely
generated. -/
def IsMinimal.finiteProjectiveTermIso :
    r₁.finiteProjectiveTerm n ≅ r₂.finiteProjectiveTerm n :=
  (gradedFiniteProjectiveModules 𝒜).fullyFaithfulι.preimageIso <|
    eqToIso (r₁.finiteProjectiveTerm_obj n) ≪≫
      hr₁.termObjIso hr₂ hb₁ hb₂ n ≪≫
      eqToIso (r₂.finiteProjectiveTerm_obj n).symm

/-- The underlying morphism of `(finiteProjectiveTermIso ...).hom` is `(termObjIso ...).hom`
conjugated by `eqToHom` along `finiteProjectiveTerm_obj`. -/
@[simp]
theorem IsMinimal.finiteProjectiveTermIso_hom_hom :
    (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n).hom.hom =
      eqToHom (r₁.finiteProjectiveTerm_obj n) ≫
        (hr₁.termObjIso hr₂ hb₁ hb₂ n).hom ≫
        eqToHom (r₂.finiteProjectiveTerm_obj n).symm := by
  rw [← ObjectProperty.ι_map]
  exact ((gradedFiniteProjectiveModules 𝒜).fullyFaithfulι.map_preimage _).trans
    (by simp only [Iso.trans_hom, eqToIso.hom])

/-- Including `finiteProjectiveTermIso` into `GradedModuleCat 𝒜` recovers `termObjIso`
conjugated by `eqToIso` along `finiteProjectiveTerm_obj`. -/
@[simp]
theorem IsMinimal.mapIso_finiteProjectiveTermIso :
    (gradedFiniteProjectiveModules 𝒜).ι.mapIso
        (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n) =
      eqToIso (r₁.finiteProjectiveTerm_obj n) ≪≫
        hr₁.termObjIso hr₂ hb₁ hb₂ n ≪≫
        eqToIso (r₂.finiteProjectiveTerm_obj n).symm :=
  Iso.ext <| by
    rw [Functor.mapIso_hom, ObjectProperty.ι_map, finiteProjectiveTermIso_hom_hom]
    simp only [Iso.trans_hom, eqToIso.hom]

/-- The underlying morphism of `(finiteProjectiveTermIso ...).inv` is `(termObjIso ...).inv`
conjugated by `eqToHom` along `finiteProjectiveTerm_obj`. -/
@[simp]
theorem IsMinimal.finiteProjectiveTermIso_inv_hom :
    (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n).inv.hom =
      eqToHom (r₂.finiteProjectiveTerm_obj n) ≫
        (hr₁.termObjIso hr₂ hb₁ hb₂ n).inv ≫
        eqToHom (r₁.finiteProjectiveTerm_obj n).symm := by
  rw [← ObjectProperty.ι_map]
  exact (congrArg Iso.inv (hr₁.mapIso_finiteProjectiveTermIso hr₂ hb₁ hb₂ n)).trans
    (by simp only [Iso.trans_inv, eqToIso.inv, Category.assoc])

/-- Any two minimal graded projective resolutions of `M` with bounded-below terms have equal term
classes in `K₀^gr(proj A)` in any homological degree `n` where both `n`th terms are finitely
generated. -/
theorem IsMinimal.of_finiteProjectiveTerm_eq :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₁.finiteProjectiveTerm n) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₂.finiteProjectiveTerm n) :=
  LaurentK0.of_congr.{uA} _ (hr₁.finiteProjectiveTermIso hr₂ hb₁ hb₂ n)

end TermIso

section Nonnegative

variable [∀ n, Module.Finite A (r₁.X n)] [∀ n, Module.Finite A (r₂.X n)]

/-- Over a nonnegatively graded algebra, any two minimal graded projective resolutions of `M` with
finitely generated terms have isomorphic finite-projective terms in every homological degree. -/
def IsMinimal.finiteProjectiveTermIsoOfNonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    r₁.finiteProjectiveTerm n ≅ r₂.finiteProjectiveTerm n :=
  hr₁.finiteProjectiveTermIso hr₂
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) n

/-- `finiteProjectiveTermIsoOfNonneg` specializes `finiteProjectiveTermIso` using the automatic
lower bounds on finitely generated modules over a nonnegatively graded algebra. -/
@[simp]
theorem IsMinimal.finiteProjectiveTermIsoOfNonneg_eq_finiteProjectiveTermIso
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    hr₁.finiteProjectiveTermIsoOfNonneg hneg hr₂ n =
      hr₁.finiteProjectiveTermIso hr₂
        (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
        (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) n :=
  (rfl)

/-- Over a nonnegatively graded algebra, any two minimal graded projective resolutions of `M` with
finitely generated terms have equal term classes in `K₀^gr(proj A)` in every homological degree. -/
theorem IsMinimal.of_finiteProjectiveTerm_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₁.finiteProjectiveTerm n) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (r₂.finiteProjectiveTerm n) :=
  LaurentK0.of_congr.{uA} _ (hr₁.finiteProjectiveTermIsoOfNonneg hneg hr₂ n)

end Nonnegative

section Independence

variable [∀ n, Module.Finite A (r₁.X n)] [∀ n, Module.Finite A (r₂.X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- **The Betti Poincaré series does not depend on the minimal resolution**: any two minimal graded
projective resolutions of `M` with finitely generated bounded-below terms define the same Betti
Poincaré series at every basis vector. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq
    (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₁.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) (i : I) :
    r₁.bettiPoincarePowerSeries bP i = r₂.bettiPoincarePowerSeries bP i := by
  ext n : 1
  simp only [coeff_bettiPoincarePowerSeries, hr₁.of_finiteProjectiveTerm_eq hr₂ hb₁ hb₂ n]

/-- **Minimal-resolution independence over a nonnegatively graded algebra**: any two minimal graded
projective resolutions of `M` with finitely generated terms define the same Betti Poincaré
series. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (i : I) :
    r₁.bettiPoincarePowerSeries bP i = r₂.bettiPoincarePowerSeries bP i :=
  hr₁.bettiPoincarePowerSeries_eq bP hr₂
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) i

end Independence

section Shift

variable [∀ n, Module.Finite A (r₁.X n)] {d : ℤ}
  {r' : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M.shiftObj d).grading}
  [∀ n, Module.Finite A (r'.X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- **The Betti Poincaré series of `M{d}` is `qᵈ` times that of `M`**, for any minimal resolutions
`r'` of `M{d}` and `r₁` of `M` with finitely generated bounded-below terms. -/
theorem IsMinimal.bettiPoincarePowerSeries_shiftObj_eq
    (hr' : r'.IsMinimal) (hr₁ : r₁.IsMinimal)
    (hb' : ∀ n, ∃ b : ℤ, ∀ p < b, (r'.grading n).piece p = ⊥)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₁.grading n).piece p = ⊥) (i : I) :
    r'.bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r₁.bettiPoincarePowerSeries bP i := by
  have hb₁' : ∀ n, ∃ b : ℤ, ∀ p < b, ((r₁.shiftObj d).grading n).piece p = ⊥ := fun n ↦ by
    obtain ⟨b, hbn⟩ := hb₁ n
    refine ⟨b + d, fun p hp ↦ ?_⟩
    simpa [sub_eq_add_neg] using hbn (p - d) (by omega)
  exact (hr'.bettiPoincarePowerSeries_eq bP ((r₁.isMinimal_shiftObj_iff d).mpr hr₁)
    hb' hb₁' i).trans (r₁.bettiPoincarePowerSeries_shiftObj bP d i)

/-- Over a nonnegatively graded algebra, the Betti Poincaré series of any minimal resolution `r'`
of `M{d}` with finitely generated terms is `qᵈ` times that of any minimal resolution `r₁` of `M`
with finitely generated terms. -/
theorem IsMinimal.bettiPoincarePowerSeries_shiftObj_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr' : r'.IsMinimal) (hr₁ : r₁.IsMinimal) (i : I) :
    r'.bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r₁.bettiPoincarePowerSeries bP i :=
  hr'.bettiPoincarePowerSeries_shiftObj_eq bP hr₁
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg)
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) i

end Shift

/-! ### Resolutions with terms finite over the base ring -/

/-- **Minimal-resolution independence for `k`-finite resolution terms**, without assuming the
algebra grading is nonnegative. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq_of_finite
    [∀ n, Module.Finite k (r₁.X n)] [∀ n, Module.Finite k (r₂.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (i : I) :
    let _ : ∀ n, Module.Finite A (r₁.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    let _ : ∀ n, Module.Finite A (r₂.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    r₁.bettiPoincarePowerSeries bP i = r₂.bettiPoincarePowerSeries bP i := by
  intro h₁ h₂
  exact hr₁.bettiPoincarePowerSeries_eq bP hr₂
    (fun n ↦ (r₁.grading n).exists_piece_eq_bot_of_lt_of_finite)
    (fun n ↦ (r₂.grading n).exists_piece_eq_bot_of_lt_of_finite) i

/-- For minimal resolutions of `M{d}` and `M` with `k`-finite terms, the Betti Poincaré series of
`M{d}` is `qᵈ` times that of `M`, without assuming the algebra grading is nonnegative. -/
theorem IsMinimal.bettiPoincarePowerSeries_shiftObj_eq_of_finite {d : ℤ}
    {r' : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M.shiftObj d).grading}
    [∀ n, Module.Finite k (r'.X n)] [∀ n, Module.Finite k (r₁.X n)]
    (bP : Module.Basis I (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
    (hr' : r'.IsMinimal) (hr₁ : r₁.IsMinimal) (i : I) :
    let _ : ∀ n, Module.Finite A (r'.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    let _ : ∀ n, Module.Finite A (r₁.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    r'.bettiPoincarePowerSeries bP i =
      PowerSeries.C (T d) * r₁.bettiPoincarePowerSeries bP i := by
  intro h₁ h₂
  exact hr'.bettiPoincarePowerSeries_shiftObj_eq bP hr₁
    (fun n ↦ (r'.grading n).exists_piece_eq_bot_of_lt_of_finite)
    (fun n ↦ (r₁.grading n).exists_piece_eq_bot_of_lt_of_finite) i

end GradedProjectiveResolution

variable {J : Type uJ} {M : J → GradedModuleCat.{uA} 𝒜}
  {r₁ r₂ : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading}
  [∀ j n, Module.Finite A ((r₁ j).X n)] [∀ j n, Module.Finite A ((r₂ j).X n)]
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))

/-- Any two families of minimal graded projective resolutions with finitely generated bounded-below
terms define the same Betti Poincaré matrix. -/
theorem bettiPoincarePowerSeriesMatrix_eq
    (hr₁ : ∀ j, (r₁ j).IsMinimal) (hr₂ : ∀ j, (r₂ j).IsMinimal)
    (hb₁ : ∀ j n, ∃ b : ℤ, ∀ p < b, ((r₁ j).grading n).piece p = ⊥)
    (hb₂ : ∀ j n, ∃ b : ℤ, ∀ p < b, ((r₂ j).grading n).piece p = ⊥) :
    bettiPoincarePowerSeriesMatrix r₁ bP = bettiPoincarePowerSeriesMatrix r₂ bP :=
  Matrix.ext fun i j ↦ (hr₁ j).bettiPoincarePowerSeries_eq bP (hr₂ j) (hb₁ j) (hb₂ j) i

/-- Over a nonnegatively graded algebra, any two families of minimal graded projective resolutions
with finitely generated terms define the same Betti Poincaré matrix. -/
theorem bettiPoincarePowerSeriesMatrix_eq_of_nonneg
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hr₁ : ∀ j, (r₁ j).IsMinimal) (hr₂ : ∀ j, (r₂ j).IsMinimal) :
    bettiPoincarePowerSeriesMatrix r₁ bP = bettiPoincarePowerSeriesMatrix r₂ bP :=
  Matrix.ext fun i j ↦ (hr₁ j).bettiPoincarePowerSeries_eq_of_nonneg bP hneg (hr₂ j) i

end MinimalUniqueness

/-! ### Nonnegativity and off-diagonal vanishing for linear resolutions -/

section IdempotentBasis

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  [HasExt.{w} (GradedModuleCat.{uA} 𝒜)]
  {I : Type uI} {e : I → A}
  (he : ∀ i, IsIdempotentElem (e i)) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
  (hbP : ∀ i, bP i = LaurentK0.of.{uA} _
    (gradedIdempotentProjective (he i) (he₀ i)))

include hbP

namespace GradedProjectiveResolution

omit [HasExt.{w} (GradedModuleCat.{uA} 𝒜)]

/-- The coefficients of the Betti Poincaré series of a graded projective resolution at `Pᵢ` with
`gdim(eᵢ • N) ≠ 0` and `gdim(eⱼ • N) = 0` for `j ≠ i` are nonnegative. -/
theorem coeff_coeff_bettiPoincarePowerSeries_nonneg {M : GradedModuleCat.{uA} 𝒜}
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
    [∀ n, Module.Finite A (r.X n)]
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) (n : ℕ) (j : ℤ) :
    0 ≤ (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j := by
  rw [coeff_bettiPoincarePowerSeries]
  exact coeff_repr_projective_nonneg he he₀ bP hbP (r.finiteProjectiveTerm n) N hconc i hne hself j

/-- For a linear resolution `r` with finitely generated terms (without assuming minimality,
`HasExt`, finite-dimensionality of `A`, or a nonnegative algebra grading), all off-diagonal
coefficients of `r.bettiPoincarePowerSeries bP i` vanish when there is a finite-dimensional
degree-zero target `N` with `gdim(eⱼ • N) = 0` for `j ≠ i` and `gdim(eᵢ • N) ≠ 0`. -/
theorem IsLinear.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne
    {M : GradedModuleCat.{uA} 𝒜}
    {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}
    [∀ n, Module.Finite A (r.X n)] (hr : r.IsLinear)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0)
    (n : ℕ) (p : ℤ) (hnp : (n : ℤ) ≠ p) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff p = 0 := by
  have hd0 : (Module.finrank k ↥(e i • N.grading.piece 0) : ℤ) ≠ 0 :=
    ne_of_gt <| Int.natCast_pos.mpr
      (N.finrank_smul_piece_zero_pos_of_concentrated (e i) hconc hself)
  have hgen : (r.finiteProjectiveTerm n).obj.grading.IsGeneratedInDegree A (n : ℤ) := by
    rw [finiteProjectiveTerm_obj]
    exact (isLinear_iff.mp hr) n
  have hmul := congrArg (fun f : LaurentPolynomial ℤ ↦ f.coeff p)
    (smulGradedDimension_mul_repr_of_isGeneratedInDegree he he₀ bP hbP
      (r.finiteProjectiveTerm n) hgen N hconc i hne)
  rw [GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hconc, coeff_C_mul,
    ← coeff_bettiPoincarePowerSeries, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ite_eq_right hnp] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hd0

end GradedProjectiveResolution

/-! ### Comparison with bigraded Ext -/

section BettiExtComparison

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}
  [∀ n, Module.Finite A (r.X n)]

/-- **Betti numbers are Ext dimensions.** For a minimal resolution of `M` and a finite-dimensional
degree-zero target `N` with `gdim(eⱼ • N) = 0` for every `j ≠ i`, the coefficient of `qʲ tⁿ` in
`gdim(eᵢ • N)` times the Betti Poincaré series at `Pᵢ` is `dim_k Extⁿ(M, N{j})`. Neither
finite-dimensionality of `A` nor a nonnegative grading is assumed. -/
theorem IsMinimal.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0) (n : ℕ) (j : ℤ) :
    (N.smulGradedDimension (e i) *
        PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j =
      Module.finrank k (Ext.{w} M (N.shiftObj j) n) := by
  have hN := GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated hconc j
  rw [coeff_bettiPoincarePowerSeries,
    ← GradedModuleCat.invert_smulGradedDimension_of_concentrated (e i) N hconc,
    coeff_invert_smulGradedDimension_mul_repr he he₀ bP hbP _ N i hne, finiteProjectiveTerm_obj]
  exact congrArg _ (hr.extLinearEquiv
    ((N.shiftObj j).positive_smul_top_eq_bot_of_concentrated _ hN) n).finrank_eq

/-- With normalized diagonal dimension `gdim(eᵢ • N) = 1` and `gdim(eⱼ • N) = 0` for `j ≠ i`, the
coefficient of `qʲ tⁿ` in the Betti Poincaré series of a minimal resolution at `Pᵢ` is
`dim_k Extⁿ(M, N{j})`. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) = 1) (n : ℕ) (j : ℤ) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j =
      Module.finrank k (Ext.{w} M (N.shiftObj j) n) := by
  simpa only [hself, one_mul] using
    hr.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne
      n j

/-- **The Betti series computes the Ext Poincaré series against `N`.** For a minimal resolution of
`M` and a finite-dimensional degree-zero target `N` with `gdim(eⱼ • N) = 0` for every `j ≠ i`, the
constant `gdim(eᵢ • N)` times the Betti Poincaré series at `Pᵢ` is the bigraded Ext Poincaré series
of `M` against `N`, without assuming `A` is finite-dimensional over `k`. -/
theorem IsMinimal.C_smulGradedDimension_mul_bettiPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (h : IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) M N :=
      hr.isGradedExtInternallyFinite hconc) :
    PowerSeries.C (N.smulGradedDimension (e i)) * r.bettiPoincarePowerSeries bP i =
      bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h := by
  ext n j
  rw [PowerSeries.coeff_C_mul,
    hr.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne,
    coeff_coeff_bigradedExtPoincarePowerSeries]
  exact congrArg _ (extLinearEquivOfIso k (Iso.refl M)
    ((GradedModuleCat.shiftPowIso 𝒜 j).app N) n).finrank_eq.symm

/-- With normalized diagonal dimension `gdim(eᵢ • N) = 1` and `gdim(eⱼ • N) = 0` for `j ≠ i`, the
Betti Poincaré series of a minimal resolution at `Pᵢ` is the bigraded Ext Poincaré series of `M`
against `N`. -/
theorem IsMinimal.bettiPoincarePowerSeries_eq_bigradedExtPoincarePowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) = 1)
    (h : IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) M N :=
      hr.isGradedExtInternallyFinite hconc) :
    r.bettiPoincarePowerSeries bP i =
      bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h := by
  simpa only [hself, map_one, one_mul] using
    hr.C_smulGradedDimension_mul_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne h

/-- A coefficient of the Betti Poincaré series of a minimal resolution at `Pᵢ` with
`gdim(eᵢ • N) ≠ 0` and `gdim(eⱼ • N) = 0` for `j ≠ i` vanishes exactly when the corresponding Ext
group into the shifted target vanishes. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_iff (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) (n : ℕ) (j : ℤ) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 ↔
      Subsingleton (Ext.{w} M (N.shiftObj j) n) := by
  let hfin := hr.isGradedExtInternallyFinite hconc
  have : FiniteDimensional k (Ext.{w} M (N.shiftObj j) n) :=
    ((hfin.isExtFinite j).of_iso (Iso.refl M)
      ((GradedModuleCat.shiftPowIso 𝒜 j).app N)).finiteDimensional n
  have hcoeff := hr.coeff_smulGradedDimension_mul_coeff_bettiPoincarePowerSeries he he₀ bP hbP N
    hconc i hne n j
  rw [GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hconc, coeff_C_mul] at hcoeff
  have hc := Int.natCast_pos.mpr
    (N.finrank_smul_piece_zero_pos_of_concentrated (e i) hconc hself)
  rw [← Module.finrank_zero_iff (R := k), ← Int.natCast_eq_zero, ← hcoeff, mul_eq_zero,
    or_iff_right hc.ne']

/-- At `t = -1`, `dim_k(eᵢ • N₀)` times the Alexander-graded Euler power series of
`r.bettiPoincarePowerSeries bP i` equals the Alexander-graded Euler power series of
`bigradedExtPoincarePowerSeries`, with the Ext Euler witness supplied by default. -/
theorem IsMinimal.C_finrank_mul_eulerPowerSeries (hr : r.IsMinimal)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hB : Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i))
    (h : IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) M N :=
      hr.isGradedExtInternallyFinite hconc)
    (hE : Bigraded.HasEulerPowerSeries
      (bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h) := (by
        rw [← hr.C_smulGradedDimension_mul_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne h,
          GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hconc]
        exact hB.C_mul _)) :
    PowerSeries.C (Module.finrank k ↥(e i • N.grading.piece 0) : ℤ) *
        Bigraded.eulerPowerSeries hB =
      Bigraded.eulerPowerSeries hE := by
  have hEq : PowerSeries.C (C (Module.finrank k ↥(e i • N.grading.piece 0) : ℤ)) *
      r.bettiPoincarePowerSeries bP i =
        bigradedExtPoincarePowerSeries k (GradedModuleCat.shift 𝒜) h := by
    rw [← GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hconc]
    exact hr.C_smulGradedDimension_mul_bettiPoincarePowerSeries he he₀ bP hbP N hconc i hne h
  rw [← Bigraded.eulerPowerSeries_C_mul hB _ (hB.C_mul _)]
  exact Bigraded.eulerPowerSeries_congr _ _ hEq

end GradedProjectiveResolution

/-- **Matrix Betti–Ext comparison**: when `gdim(eᵢ • Sᵢ) = 1` for all `i`, the transpose of the
Betti Poincaré matrix of minimal resolutions `rⱼ` of finite-dimensional degree-zero `Sⱼ` equals
`bigradedExtPoincarePowerSeriesMatrix`. -/
theorem bettiPoincarePowerSeriesMatrix_transpose_eq_bigradedExtPoincarePowerSeriesMatrix
    (S : I → GradedModuleCat.{uA} 𝒜) [∀ i, Module.Finite k (S i)]
    (hne : Pairwise fun i j => (S j).smulGradedDimension (e i) = 0)
    (hconc : ∀ i p, p ≠ 0 → (S i).grading.piece p = ⊥)
    (hself : ∀ i, (S i).smulGradedDimension (e i) = 1)
    (r : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (S j).grading)
    [∀ j n, Module.Finite A ((r j).X n)] (hr : ∀ j, (r j).IsMinimal)
    (h : ∀ i j, IsGradedExtInternallyFinite.{w} k (GradedModuleCat.shift 𝒜) (S i) (S j) :=
      fun i j ↦ (hr i).isGradedExtInternallyFinite (hconc j)) :
    (bettiPoincarePowerSeriesMatrix r bP)ᵀ =
      bigradedExtPoincarePowerSeriesMatrix S h :=
  Matrix.ext fun j i ↦ by
    rw [Matrix.transpose_apply, bettiPoincarePowerSeriesMatrix_apply,
      bigradedExtPoincarePowerSeriesMatrix_apply]
    exact (hr j).bettiPoincarePowerSeries_eq_bigradedExtPoincarePowerSeries
      he he₀ bP hbP (S i) (hconc i) i (fun _ hli => hne hli) (hself i) (h j i)

end BettiExtComparison

omit [HasExt.{w} (GradedModuleCat.{uA} 𝒜)]

/-! ### Lower-triangularity and Euler power series -/

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading}

section FiniteTerms

variable [∀ n, Module.Finite A (r.X n)]

/-- **The Betti Poincaré series of a bounded-below minimal resolution vanishes below a shifted
diagonal.** If `M` vanishes in internal degrees below `c` and the terms of `r` have gradings bounded
below, then at every `Pᵢ` detected by a degree-zero target `N` with `gdim(eⱼ • N) = 0` for `j ≠ i`
and `gdim(eᵢ • N) ≠ 0`, the coefficient of `qʲ tⁿ` vanishes whenever `j < c + n`. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow (hr : r.IsMinimal)
    {c : ℤ} (hM : ∀ p < c, M.grading.piece p = ⊥)
    (hb : ∀ m, ∃ b : ℤ, ∀ p < b, (r.grading m).piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) {n : ℕ} {j : ℤ} (hjn : j < c + n) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 := by
  let := HasExt.standard (GradedModuleCat.{uA} 𝒜)
  rw [hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_iff he he₀ bP hbP N hconc i hne hself]
  exact GradedModuleCat.subsingleton_gradedExt_iff_subsingleton_ext_shiftObj.mp
    (hr.subsingleton_gradedExt_of_lt_of_bddBelow hM hb hconc hjn)

/-- Over a nonnegatively graded algebra, if `M` vanishes in internal degrees below `c`, then at
every `Pᵢ` detected by a degree-zero target `N` with `gdim(eⱼ • N) = 0` for `j ≠ i` and
`gdim(eᵢ • N) ≠ 0`, the coefficient of `qʲ tⁿ` in the Betti Poincaré series of `r` vanishes
whenever `j < c + n`, without assuming `A` is finite-dimensional over `k`. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_nonneg (hr : r.IsMinimal)
    (hneg : ∀ p < 0, 𝒜 p = ⊥) {c : ℤ} (hM : ∀ p < c, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) {n : ℕ} {j : ℤ} (hjn : j < c + n) :
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 :=
  hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow he he₀ bP hbP hM
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) N hconc i hne
    hself hjn

/-- For a bounded-below minimal resolution of a module vanishing in negative internal degrees, the
Betti Poincaré series at every `Pᵢ` detected by a degree-zero target `N` with `gdim(eⱼ • N) = 0`
for `j ≠ i` and `gdim(eᵢ • N) ≠ 0` satisfies `Bigraded.HasEulerPowerSeries`. -/
theorem IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow (hr : r.IsMinimal)
    (hM : ∀ p < 0, M.grading.piece p = ⊥)
    (hb : ∀ m, ∃ b : ℤ, ∀ p < b, (r.grading m).piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) :
    Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i) :=
  Bigraded.HasEulerPowerSeries.of_lowerTriangular fun _ _ han ↦
    hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow he he₀ bP hbP hM hb N hconc
      i hne hself (by omega)

/-- Over a nonnegatively graded algebra, the Betti Poincaré series of a minimal resolution of a
module vanishing in negative internal degrees satisfies `Bigraded.HasEulerPowerSeries` at every
`Pᵢ` detected by a degree-zero target `N` with `gdim(eⱼ • N) = 0` for `j ≠ i` and
`gdim(eᵢ • N) ≠ 0`, without assuming `A` is finite-dimensional over `k`. -/
theorem IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries_of_nonneg (hr : r.IsMinimal)
    (hneg : ∀ p < 0, 𝒜 p = ⊥) (hM : ∀ p < 0, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) :
    Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i) :=
  hr.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow he he₀ bP hbP hM
    (fun _ ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg) N hconc i hne hself

end FiniteTerms

/-- **The Betti Poincaré series of a minimal resolution with `k`-finite terms vanishes below a
shifted diagonal**, without assuming the algebra grading is nonnegative. -/
theorem IsMinimal.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt
    [∀ n, Module.Finite k (r.X n)] (hr : r.IsMinimal) {c : ℤ}
    (hM : ∀ p < c, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) {n : ℕ} {j : ℤ} (hjn : j < c + n) :
    let _ : ∀ n, Module.Finite A (r.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 := by
  intro hfin
  exact hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_lt_of_bddBelow he he₀ bP hbP hM
    (fun n ↦ (r.grading n).exists_piece_eq_bot_of_lt_of_finite) N hconc i hne hself hjn

/-- The Betti Poincaré series of a minimal resolution with `k`-finite terms of a module vanishing in
negative internal degrees, at every `Pᵢ` detected by a degree-zero target `N` with
`gdim(eⱼ • N) = 0` for `j ≠ i` and `gdim(eᵢ • N) ≠ 0`, has an Alexander-graded Euler power series:
its value at `t = -1` is defined coefficientwise in `q`. -/
theorem IsMinimal.hasEulerPowerSeries_bettiPoincarePowerSeries
    [∀ n, Module.Finite k (r.X n)] (hr : r.IsMinimal)
    (hM : ∀ p < 0, M.grading.piece p = ⊥)
    (N : GradedModuleCat.{uA} 𝒜) [Module.Finite k N]
    (hconc : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (i : I)
    (hne : ∀ j, j ≠ i → N.smulGradedDimension (e j) = 0)
    (hself : N.smulGradedDimension (e i) ≠ 0) :
    let _ : ∀ n, Module.Finite A (r.X n) := fun n ↦ Module.Finite.of_restrictScalars_finite k A _
    Bigraded.HasEulerPowerSeries (r.bettiPoincarePowerSeries bP i) := by
  intro hfin
  exact hr.hasEulerPowerSeries_bettiPoincarePowerSeries_of_bddBelow he he₀ bP hbP hM
    (fun n ↦ (r.grading n).exists_piece_eq_bot_of_lt_of_finite) N hconc i hne hself

end GradedProjectiveResolution

end IdempotentBasis

/-! ### Diagonal-support characterizations of linear resolutions -/

section Linearity

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] [Module.Finite k (𝒜 0)]
  {I : Type uI}
  {e : I → A} (he : ∀ i, IsIdempotentElem (e i)) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (bP : Module.Basis I (LaurentPolynomial ℤ)
    (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)))
  (hbP : ∀ i, bP i = LaurentK0.of.{uA} _
    (gradedIdempotentProjective (he i) (he₀ i)))

include hbP

namespace GradedProjectiveResolution

variable {M : GradedModuleCat.{uA} 𝒜}
  (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
  [∀ n, Module.Finite A (r.X n)]

/-- Diagonal Betti support forces linearity. Testing the universal degree quotient of each
term suffices, without any choice of simple modules or minimality of the differentials. -/
theorem isLinear_of_diagonal_bettiPoincarePowerSeries
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    (hdiag : ∀ i (n : ℕ) (j : ℤ), (n : ℤ) ≠ j →
      (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0) : r.IsLinear := by
  apply (isLinear_iff_piece_le_positive_smul_top_of_moduleFinite hneg).mpr
  intro n p hpn
  let P := r.finiteProjectiveTerm n
  apply (r.termObj n).piece_le_positive_smul_top_of_subsingleton_hom hneg p
  rw [← finiteProjectiveTerm_obj]
  let Q := P.obj.degreeQuotient p
  have : Module.Finite A Q := Module.Finite.of_surjective (P.obj.degreeQuotientπ p).hom
    (P.obj.degreeQuotientπ_surjective p)
  let N := Q.shiftObj (-p)
  have hN (q : ℤ) (hq : q ≠ 0) : N.grading.piece q = ⊥ := by
    simpa [N, Q, sub_eq_add_neg] using
      P.obj.degreeQuotient_piece_eq_bot (p := p) (q := q + p) (by omega)
  have : Module.Finite k N := GradedModuleCat.finite_of_concentrated hN
  -- At degree p the Hom coordinate is a sum of multiples of the vanishing Betti coefficients.
  have hsub : Subsingleton (P.obj ⟶ N.shiftObj p) := by
    let hfin := GradedModuleCat.hasFiniteLaurentSupport_hom_shiftObj P.obj N
    have := hfin.finiteDimensional p
    rw [← Module.finrank_zero_iff (R := k), ← Int.natCast_eq_zero,
      ← coeff_gradedDimension hfin, ← gradedHomShiftCoordinate_of,
      ← bP.linearCombination_repr (LaurentK0.of.{uA} _ P), Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hbP i, gradedHomShiftCoordinate_gradedIdempotentProjective,
      GradedModuleCat.smulGradedDimension_eq_C_of_concentrated _ _ hN, invert_C,
      mul_comm, coeff_C_mul, ← coeff_bettiPoincarePowerSeries, hdiag i n p hpn.symm, mul_zero]
  let e₁ : N.shiftObj p ≅ Q.shiftObj 0 := by
    simpa using (GradedModuleCat.shiftFunctorAddIso 𝒜 (-p) p).app Q
  exact (Iso.homCongr (Iso.refl P.obj)
    (e₁ ≪≫ (GradedModuleCat.shiftFunctorZeroIso 𝒜).app Q)).symm.subsingleton

end GradedProjectiveResolution

variable (S : I → (gradedFiniteModules 𝒜).FullSubcategory)
  (hconc : ∀ i p, p ≠ 0 → (S i).obj.grading.piece p = ⊥)
  (hne : Pairwise fun i j =>
    letI := GradedModuleCat.finite_of_concentrated (hconc j)
    (S j).obj.smulGradedDimension (e i) = 0)
  (hself : ∀ i,
    letI := GradedModuleCat.finite_of_concentrated (hconc i)
    (S i).obj.smulGradedDimension (e i) ≠ 0)

include hne hself

/-- **Linearity is diagonal Betti support.** Each basis index needs a degree-zero target
detected by its idempotent alone. The targets need not be simple or exhaustive. -/
theorem GradedProjectiveResolution.isLinear_iff_diagonal_bettiPoincarePowerSeries
    {M : GradedModuleCat.{uA} 𝒜}
    (r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 M.grading)
    [∀ n, Module.Finite A (r.X n)] (hneg : ∀ p < 0, 𝒜 p = ⊥) :
    r.IsLinear ↔ ∀ i (n : ℕ) (j : ℤ), (n : ℤ) ≠ j →
      (PowerSeries.coeff n (r.bettiPoincarePowerSeries bP i)).coeff j = 0 := by
  refine ⟨fun hr i ↦ ?_, r.isLinear_of_diagonal_bettiPoincarePowerSeries he he₀ bP hbP hneg⟩
  have := GradedModuleCat.finite_of_concentrated (hconc i)
  exact hr.coeff_coeff_bettiPoincarePowerSeries_eq_zero_of_ne he he₀ bP hbP (S i).obj
    (hconc i) i (fun _ hji ↦ hne hji) (hself i)

variable {J : Type uJ} {M : J → GradedModuleCat.{uA} 𝒜}
  (r : ∀ j, GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading)
  [∀ j n, Module.Finite A ((r j).X n)]

/-- A family of resolutions with finitely generated terms is linear exactly when every entry
of its Betti Poincaré matrix has diagonal support. -/
theorem forall_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix
    (hneg : ∀ p < 0, 𝒜 p = ⊥) :
    (∀ j, (r j).IsLinear) ↔ ∀ i j (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
      (PowerSeries.coeff n (bettiPoincarePowerSeriesMatrix r bP i j)).coeff p = 0 := by
  simp only [bettiPoincarePowerSeriesMatrix_apply]
  rw [forall_comm]
  exact forall_congr' fun j ↦
    (r j).isLinear_iff_diagonal_bettiPoincarePowerSeries he he₀ bP hbP S hconc hne hself hneg

/-- For a family of modules with chosen minimal resolutions by finitely generated terms,
existence of linear resolutions is equivalent to diagonal support of the chosen Betti matrix.
The family of modules can be independent of the family of detecting targets. -/
theorem forall_exists_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix
    (hr : ∀ j, (r j).IsMinimal) (hneg : ∀ p < 0, 𝒜 p = ⊥) :
    (∀ j, ∃ r' : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (M j).grading, r'.IsLinear) ↔
      ∀ i j (n : ℕ) (p : ℤ), (n : ℤ) ≠ p →
        (PowerSeries.coeff n (bettiPoincarePowerSeriesMatrix r bP i j)).coeff p = 0 := by
  rw [← forall_isLinear_iff_diagonal_bettiPoincarePowerSeriesMatrix
    he he₀ bP hbP S hconc hne hself r hneg]
  refine ⟨fun hlin j ↦ ?_, fun hlin j ↦ ⟨r j, hlin j⟩⟩
  let := HasExt.standard (GradedModuleCat.{uA} 𝒜)
  apply ((hr j).isLinear_iff_subsingleton_ext_shiftObj_simple_of_moduleFinite hneg).mpr
  intro N _ _ hNzero n p hnp
  obtain ⟨r', hr'⟩ := hlin j
  exact hr'.subsingleton_ext_shiftObj_of_ne hNzero n p hnp

end Linearity

end TauCeti
