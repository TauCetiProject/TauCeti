/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Stabilizer

import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.Determinant.OffsetSign
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# The Hecke pair `(GL_n(K), GL_n(R))` for the fraction field `K` of `R`

Let `R` be a domain with fraction field `K`. The integral points `GL_ι(R)` form a subgroup of
`GL_ι(K)` (`HeckeRing.GLn.integralGL R K ι`), the image of `Matrix.GeneralLinearGroup.map`.
When every quotient of `R` by a nonzero ideal is finite (`Ring.HasFiniteQuotients R`), as for the
valuation ring of a nonarchimedean local field, **every element of `GL_ι(K)` commensurates
`GL_ι(R)`** (`HeckeRing.GLn.commensurator_integralGL_eq_top`), so `(⊤, GL_ι(R))` is a Hecke pair
and `𝕋 ⊤ (integralGL R K ι) S` is the local Hecke ring `H(GL_ι(K), GL_ι(R))` over any coefficient
semiring `S`. For a nonarchimedean local field `L` with valuation ring `O_L` this is the spherical
Hecke ring `H(GL_n(L), GL_n(O_L))`. The cases `ℤ ⊂ ℚ` and `ℤ_p ⊂ ℚ_p`,
`HeckeRing.GLn.commensurator_GLnZ_eq_top` and `HeckeRing.GLn.commensurator_glPadicInt_eq_top`,
are derived from this one.

The proof is the usual congruence argument. For `g ∈ GL_ι(K)` clear denominators, `b g = A` and
`c g⁻¹ = B` with `A`, `B` integral and `b, c ∈ R` nonzero. If `γ ∈ GL_ι(R)` is congruent to `1`
modulo `b c`, say `γ = 1 + b c C`, then `g⁻¹ γ g = 1 + B C A` is integral with unit determinant,
so it lies in `GL_ι(R)`. The congruence subgroup of level `b c` is the kernel of reduction to the
finite group `GL_ι(R ⧸ (b c))`, so it has finite index in `GL_ι(R)`, and it lies in
`g GL_ι(R) g⁻¹`. By `Subgroup.Commensurable.commensurator_eq_top_iff` this suffices.

## Main definitions

* `HeckeRing.GLn.integralGL R K ι`: the subgroup `GL_ι(R)` of `GL_ι(K)`.
* `HeckeRing.GLn.integralGLResidue R K ι`: for a local ring `R` with residue field `k` and
  injective `algebraMap R K`, the reduction `GL_ι(R) → GL_ι(k)` on `integralGL R K ι`, which is
  surjective (`HeckeRing.GLn.integralGLResidue_surjective`) and natural in `R ⊆ K`
  (`HeckeRing.GLn.integralGLResidue_map_of_comp`).

## Main results

* `HeckeRing.GLn.mem_integralGL_iff`: `g ∈ GL_ι(R)` exactly when `g` is the image of an integral
  matrix with unit determinant.
* `HeckeRing.GLn.permutationGL_mem_integralGL`, `HeckeRing.GLn.diagonal_unitsMap_mem_integralGL`
  and `HeckeRing.GLn.transvectionUnit_algebraMap_mem_integralGL`: the permutation matrices, the
  diagonal matrices with entries in `Rˣ` and the transvections over `R` lie in `GL_ι(R)`.
* `HeckeRing.GLn.leftCornerGL_mem_integralGL`: so do the matrices `[[g, x], [0, 1]]` with
  `g ∈ GL_n(R)` and `x` integral.
* `HeckeRing.GLn.relIndex_conjAct_inv_integralGL_eq`: for an invertible diagonal matrix `d`, the
  double cosets of `d` and `d⁻¹` have the same degree.
* `HeckeRing.GLn.diag_mem_range_unitsMap_of_mem_integralGL`: the diagonal entries of an upper
  triangular matrix in `GL_ι(R)` are units of `R`, if `R → K` is injective.
* `HeckeRing.GLn.map_det_integralGL`: `det GL_ι(R) = Rˣ` for nonempty `ι`, so that a character
  `μ ∘ det` is trivial on `GL_ι(R)` exactly when `μ` is trivial on `Rˣ`
  (`HeckeRing.GLn.integralGL_le_ker_comp_det_iff`).
* `HeckeRing.GLn.mk_diagonal_comp_perm`: the double coset of a diagonal matrix does not depend on
  the order of its entries.
* `HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`: transposition swaps left and
  right cosets of `GL_ι(R)`, `gᵀ GL_ι(R) = hᵀ GL_ι(R)` exactly when `GL_ι(R) g = GL_ι(R) h`.
* `HeckeRing.GLn.inv_mul_map_mul_mem_integralGL_of_map_eq`: a conjugate `g⁻¹ γ g` of
  `γ ∈ GL_ι(R)` with integral entries lies in `GL_ι(R)`, since its determinant is that of `γ`
  (`HeckeRing.GLn.det_inv_mul_map_mul`).
* `HeckeRing.GLn.diagGL_zpow_inv_mul_map_mul_mem_integralGL`: for `ϖ ∈ R` with image a unit `π` of
  `K`, the conjugate `diag(π ^ λ)⁻¹ γ diag(π ^ λ)` is integral when `ϖ ^ (λ_a - λ_b)` divides
  `γ_{ab}` for all `a`, `b` with `λ_b < λ_a`, that is for `γ` in
  `TauCeti.diagonalLatticeStabilizer λ ϖ`.
* `HeckeRing.GLn.diagGL_inv_mul_map_mul_mem_integralGL`: for `d` equal to `π` on a set of indices
  and to `1` off it, `diag(d)⁻¹ γ diag(d)` is integral when `ϖ` divides the entries `γ_{ab}` with
  `a` in the set and `b` outside it.
* `HeckeRing.GLn.toConjAct_diagGL_zpow_add_const_smul_integralGL`: the conjugate of `GL_ι(R)` by
  `π ^ b` does not change when the same integer is added to all the entries of `b`.
* `HeckeRing.GLn.inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul`: the conjugation step of the
  congruence argument: if `b g` and `c g⁻¹` are integral, the conjugate of `γ = 1 + b c C` is the
  integral matrix `g⁻¹ γ g = 1 + (c g⁻¹) C (b g)`, so it lies in `GL_ι(R)`.
* `HeckeRing.GLn.commensurator_integralGL_eq_top`: the commensurator of `GL_ι(R)` in `GL_ι(K)` is
  the whole group.
* the `IsHeckeTriple` instance for `(⊤, GL_ι(R))`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
* I. G. Macdonald, *Spherical Functions on a Group of p-adic Type*, Ramanujan Institute (1971),
  Chapter V.
-/

public section

open Matrix Subgroup Subgroup.Commensurable
open scoped Pointwise

namespace HeckeRing.GLn

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-- The integral points `GL_ι(R)` inside `GL_ι(K)`: the image of the entrywise map
`GL_ι(R) → GL_ι(K)`. For the valuation ring `R` of a nonarchimedean local field `K` this is the
maximal compact subgroup `GL_ι(O_K)` that defines the spherical Hecke ring. It is the subgroup
used by the Cartan decomposition `TauCeti.existsUnique_monotone_mem_doubleCoset_diagGL_zpow`. -/
abbrev integralGL : Subgroup (GL ι K) :=
  (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range

variable {R K ι}

/-- An invertible matrix over `K` lies in `GL_ι(R)` exactly when it is the image of a matrix over
`R` whose determinant is a unit of `R`. -/
theorem mem_integralGL_iff {g : GL ι K} :
    g ∈ integralGL R K ι ↔
      ∃ A : Matrix ι ι R, IsUnit A.det ∧ A.map (algebraMap R K) = g := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, isUnits_det_units k, rfl⟩
  · rintro ⟨A, hA, hAg⟩
    exact ⟨GeneralLinearGroup.mk'' A hA, Units.ext hAg⟩

/-- The permutation matrices lie in `GL_ι(R)`. -/
theorem permutationGL_mem_integralGL (σ : Equiv.Perm ι) :
    TauCeti.permutationGL (k := K) σ ∈ integralGL R K ι :=
  ⟨TauCeti.permutationGL σ, TauCeti.map_permutationGL _ σ⟩

/-- **The double coset of a diagonal matrix does not depend on the order of its entries.** -/
theorem mk_diagonal_comp_perm {Δ : Submonoid (GL ι K)} {t : ι → Kˣ} {σ : Equiv.Perm ι}
    (hσ : GeneralLinearGroup.diagonal (t ∘ σ) ∈ Δ) (ht : GeneralLinearGroup.diagonal t ∈ Δ) :
    HeckeCoset.mk (integralGL R K ι) (integralGL R K ι) ⟨GeneralLinearGroup.diagonal (t ∘ σ), hσ⟩ =
      HeckeCoset.mk (integralGL R K ι) (integralGL R K ι) ⟨GeneralLinearGroup.diagonal t, ht⟩ :=
  HeckeCoset.mk_eq_mk_of_mem <| TauCeti.doubleCoset_diagGL_comp_perm (algebraMap R K) t σ ▸
    DoubleCoset.mem_doubleCoset_self _ _ _

/-- The diagonal matrices with entries in `Rˣ` lie in `GL_ι(R)`. -/
theorem diagonal_unitsMap_mem_integralGL (u : ι → Rˣ) :
    GeneralLinearGroup.diagonal (fun i ↦ Units.map (algebraMap R K : R →* K) (u i)) ∈
      integralGL R K ι :=
  ⟨GeneralLinearGroup.diagonal u, TauCeti.map_diagGL _ u⟩

/-- The transvections `x_{ij}(c)` with `c ∈ R` lie in `GL_ι(R)`. -/
theorem transvectionUnit_algebraMap_mem_integralGL {i j : ι} (hij : i ≠ j) (c : R) :
    TauCeti.transvectionUnit hij (algebraMap R K c) ∈ integralGL R K ι :=
  ⟨TauCeti.transvectionUnit hij c, TauCeti.map_transvectionUnit _ hij c⟩

/-- If `g ∈ GL_n(R)` and `x` has entries in `R`, then `[[g, x], [0, 1]]` lies in `GL_{n + 1}(R)`. -/
theorem leftCornerGL_mem_integralGL {n : ℕ} {g : GL (Fin n) K} (hg : g ∈ integralGL R K (Fin n))
    (x : Fin n → R) :
    TauCeti.leftCornerGL g (algebraMap R K ∘ x) ∈ integralGL R K (Fin (n + 1)) := by
  obtain ⟨g, rfl⟩ := hg
  exact ⟨TauCeti.leftCornerGL g x, TauCeti.generalLinearGroupMap_leftCornerGL _ g x⟩

/-- Inverse transpose preserves `GL_ι(R)`. Not tagged `@[simp]` because `integralGL` is an `abbrev`
for `MonoidHom.range`, so `MonoidHom.mem_range` already simplifies the left-hand side (`simpNF`). -/
theorem inverseTranspose_mem_integralGL_iff {g : GL ι K} :
    GeneralLinearGroup.inverseTranspose g ∈ integralGL R K ι ↔ g ∈ integralGL R K ι := by
  have hmap (u : GL ι R) :
      GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.inverseTranspose u) =
        GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (algebraMap R K) u) :=
    Matrix.GeneralLinearGroup.map_inverseTranspose (algebraMap R K) u
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨GeneralLinearGroup.inverseTranspose u, by
      rw [hmap, hu, GeneralLinearGroup.inverseTranspose_inverseTranspose]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨GeneralLinearGroup.inverseTranspose u, hmap u⟩

/-- Inverse transpose maps `GL_ι(R)` onto itself. -/
theorem image_inverseTranspose_integralGL :
    GeneralLinearGroup.inverseTranspose '' (integralGL R K ι : Set (GL ι K)) =
      (integralGL R K ι : Set (GL ι K)) := by
  rw [Set.image_eq_preimage_of_inverse GeneralLinearGroup.inverseTranspose_inverseTranspose
    GeneralLinearGroup.inverseTranspose_inverseTranspose]
  exact Set.ext fun _ ↦ inverseTranspose_mem_integralGL_iff

open scoped Pointwise in
/-- **`K₀ d K₀` and `K₀ d⁻¹ K₀` have the same degree** for every invertible diagonal matrix `d`,
where `K₀ = GL_ι(R)`: `[K₀ : K₀ ∩ d⁻¹ K₀ d] = [K₀ : K₀ ∩ d K₀ d⁻¹]`, as inverse transpose preserves
`K₀` and inverts `d`. -/
theorem relIndex_conjAct_inv_integralGL_eq (d : ι → Kˣ) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal d)⁻¹ • integralGL R K ι).relIndex
        (integralGL R K ι) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal d) • integralGL R K ι).relIndex
        (integralGL R K ι) := by
  have hσ : (integralGL R K ι).map
      (GeneralLinearGroup.inverseTranspose : GL ι K ≃* GL ι K).toMonoidHom = integralGL R K ι :=
    Subgroup.map_inverseTranspose_eq_self fun _ ↦ inverseTranspose_mem_integralGL_iff.2
  simpa only [hσ] using TauCeti.relIndex_conjAct_inv_diagonal_map_inverseTranspose d
    (integralGL R K ι) (integralGL R K ι)

/-- Membership in an `integralGL` double coset is preserved by `inverseTranspose`. -/
theorem inverseTranspose_mem_doubleCoset_integralGL_iff {g h : GL ι K} :
    GeneralLinearGroup.inverseTranspose h ∈
        DoubleCoset.doubleCoset (GeneralLinearGroup.inverseTranspose g)
          (integralGL R K ι) (integralGL R K ι) ↔
      h ∈ DoubleCoset.doubleCoset g (integralGL R K ι) (integralGL R K ι) := by
  simpa only [image_inverseTranspose_integralGL] using
    DoubleCoset.mem_doubleCoset_image_iff GeneralLinearGroup.inverseTranspose.injective
      g (integralGL R K ι : Set (GL ι K)) (integralGL R K ι : Set (GL ι K)) h

/-- Transposition preserves `GL_ι(R)`. -/
theorem transposeMulEquiv_mem_integralGL {g : GL ι K} (hg : g ∈ integralGL R K ι) :
    (GeneralLinearGroup.transposeMulEquiv ι g).unop ∈ integralGL R K ι := by
  rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    inverseTranspose_mem_integralGL_iff]
  exact Subgroup.inv_mem _ hg

/-- **Transposition swaps left and right cosets of `GL_ι(R)`**: `gᵀ GL_ι(R) = hᵀ GL_ι(R)` exactly
when `GL_ι(R) g = GL_ι(R) h`. -/
theorem transpose_inv_mul_transpose_mem_integralGL_iff (g h : GL ι K) :
    ((GeneralLinearGroup.transposeMulEquiv ι g).unop)⁻¹ *
        (GeneralLinearGroup.transposeMulEquiv ι h).unop ∈ integralGL R K ι ↔
      h * g⁻¹ ∈ integralGL R K ι := by
  simp only [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, ← map_inv,
    ← map_mul, inverseTranspose_mem_integralGL_iff, ← inv_mem_iff (x := h * g⁻¹),
    _root_.mul_inv_rev, inv_inv]

/-- When `R → K` is injective, an invertible matrix over `K` whose determinant is the image of a
unit of `R` lies in `GL_ι(R)` as soon as its entries lie in `R`. -/
theorem mem_integralGL_of_map_eq (hinj : Function.Injective (algebraMap R K)) {g : GL ι K}
    {A : Matrix ι ι R} (hA : A.map (algebraMap R K) = g) {u : Rˣ}
    (hdet : (g : Matrix ι ι K).det = algebraMap R K u) : g ∈ integralGL R K ι := by
  refine mem_integralGL_iff.mpr ⟨A, ?_, hA⟩
  have h : algebraMap R K A.det = algebraMap R K u := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, hdet]
  rw [hinj h]
  exact u.isUnit

/-- **`det GL_ι(R) = Rˣ`** for nonempty `ι`: the determinants of the integral points are the images
of the units of `R`. -/
theorem map_det_integralGL [Nonempty ι] :
    (integralGL R K ι).map GeneralLinearGroup.det =
      (Units.map (algebraMap R K : R →* K)).range := by
  have h : (GeneralLinearGroup.det (n := ι)).comp (GeneralLinearGroup.map (algebraMap R K)) =
      (Units.map (algebraMap R K : R →* K)).comp GeneralLinearGroup.det :=
    MonoidHom.ext fun g ↦ GeneralLinearGroup.map_det _ g
  rw [integralGL, ← MonoidHom.range_comp, h, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 GeneralLinearGroup.det_surjective, ← MonoidHom.range_eq_map]

/-- For nonempty `ι`, a homomorphism `μ` on `Kˣ` composed with the determinant is trivial on
`GL_ι(R)` exactly when `μ` is trivial on the units of `R`. -/
theorem integralGL_le_ker_comp_det_iff [Nonempty ι] {M : Type*} [MulOneClass M] {μ : Kˣ →* M} :
    integralGL R K ι ≤ (μ.comp GeneralLinearGroup.det).ker ↔
      (Units.map (algebraMap R K : R →* K)).range ≤ μ.ker := by
  rw [← map_det_integralGL (ι := ι), Subgroup.map_le_iff_le_comap, MonoidHom.comap_ker]

/-- The determinant of an element of `GL_ι(R)` is the image of a unit of `R`. -/
theorem exists_det_eq_algebraMap_of_mem_integralGL {g : GL ι K} (hg : g ∈ integralGL R K ι) :
    ∃ u : Rˣ, (g : Matrix ι ι K).det = algebraMap R K u := by
  obtain ⟨k, rfl⟩ := hg
  refine ⟨GeneralLinearGroup.det k, ?_⟩
  rw [GeneralLinearGroup.val_det_apply, RingHom.map_det, GeneralLinearGroup.val_map_apply,
    RingHom.mapMatrix_apply]

/-- When `R → K` is injective, the diagonal entries of an upper triangular matrix in `GL_m(R)` are
units of `R`. -/
theorem diag_mem_range_unitsMap_of_mem_integralGL [FaithfulSMul R K] {m : Type*} [Fintype m]
    [LinearOrder m] {b : TauCeti.upperTriangularGroup m K} (hb : (b : GL m K) ∈ integralGL R K m)
    (i : m) :
    TauCeti.UpperTriangularGroup.diag b i ∈ (Units.map (algebraMap R K : R →* K)).range := by
  obtain ⟨a, ha⟩ := hb
  have hij (i j : m) : algebraMap R K (a i j) = (b : GL m K) i j := by
    rw [← ha, GeneralLinearGroup.map_apply]
  have hau : a ∈ TauCeti.upperTriangularGroup m R :=
    TauCeti.UpperTriangularGroup.mem_iff.2 fun i j h ↦ FaithfulSMul.algebraMap_injective R K <| by
      rw [hij, map_zero, TauCeti.UpperTriangularGroup.isUpperTriangular b h]
  exact ⟨TauCeti.UpperTriangularGroup.diag ⟨a, hau⟩ i, Units.ext <| by simp [hij]⟩

/-- The determinant of a conjugate `g⁻¹ γ g` of an element `γ` of `GL_ι(R)` by `g ∈ GL_ι(K)` is
the image of the determinant of `γ`. -/
theorem det_inv_mul_map_mul (g : GL ι K) (γ : GL ι R) :
    ((g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g : GL ι K) : Matrix ι ι K).det =
      algebraMap R K (GeneralLinearGroup.det γ : R) := by
  rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, mul_right_comm, map_inv,
    inv_mul_cancel, one_mul, GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_map_apply,
    GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply]

/-- When `R → K` is injective, a conjugate `g⁻¹ γ g` of an element `γ` of `GL_ι(R)` lies in
`GL_ι(R)` as soon as its entries lie in `R`. -/
theorem inv_mul_map_mul_mem_integralGL_of_map_eq (hinj : Function.Injective (algebraMap R K))
    {g : GL ι K} {γ : GL ι R} {A : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = ↑(g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g)) :
    g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g ∈ integralGL R K ι :=
  mem_integralGL_of_map_eq hinj hA (det_inv_mul_map_mul g γ)

/-- The conjugate of `GL_ι(R)` by `π ^ b` does not change when the same integer is added to all the
entries of `b`. -/
theorem toConjAct_diagGL_zpow_add_const_smul_integralGL {π : Kˣ} (b : ι → ℤ) (c : ℤ) :
    ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ (b i + c)) • integralGL R K ι =
      ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) • integralGL R K ι := by
  have hz := TauCeti.scalar_mem_center (ι := ι) (π ^ c)
  rw [TauCeti.diagGL_zpow_add_const, ← mem_center_iff.1 hz]
  exact conjAct_smul_mul_right_of_mem_normalizer _ _ (center_le_normalizer _ hz)

/-- **Integral conjugates by a diagonal matrix of powers.** Conjugation by `π ^ λ` keeps an element
`γ` of `GL_ι(R)` integral if `ϖ ^ (λ_a - λ_b)` divides the entry `γ_{ab}` whenever `λ_b < λ_a`. The
map `R → K` need not be injective. -/
theorem diagGL_zpow_inv_mul_map_mul_mem_integralGL {ϖ : R} {π : Kˣ} (hπ : algebraMap R K ϖ = π)
    {lam : ι → ℤ} {γ : GL ι R} (hγ : γ ∈ TauCeti.diagonalLatticeStabilizer lam ϖ) :
    (GeneralLinearGroup.diagonal fun a ↦ π ^ lam a)⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ *
      GeneralLinearGroup.diagonal (fun a ↦ π ^ lam a) ∈ integralGL R K ι := by
  choose c hc using
    TauCeti.mem_diagonalLatticeSubalgebra.1 (TauCeti.mem_diagonalLatticeStabilizer.1 hγ)
  have hδ (a b : ι) : 0 ≤ -lam a + lam b + ((lam a - lam b).toNat : ℤ) := by omega
  refine mem_integralGL_iff.2
    ⟨of fun a b ↦ ϖ ^ (-lam a + lam b + ((lam a - lam b).toNat : ℤ)).toNat * of c a b, ?_, ?_⟩
  · -- the exponents change by `λ_b - λ_a`, so the determinant is that of `γ`
    have hγc : (of fun a b ↦ ϖ ^ (lam a - lam b).toNat * of c a b) = (γ : Matrix ι ι R) := by
      ext a b
      simp only [of_apply, hc]
    rw [det_pow_add_toNat_mul _ (fun a ↦ -lam a) lam _ (fun a b h ↦ absurd h (hδ a b).not_gt)
      (by simp), hγc]
    simp
  · ext a b
    have hpow := TauCeti.map_pow_toNat_eq_val_zpow (algebraMap R K) hπ (hδ a b)
    simp only [map_apply, of_apply, TauCeti.diagGL_inv_mul_mul_apply,
      GeneralLinearGroup.map_apply, hc, map_mul, hpow]
    simp only [map_pow, hπ, _root_.zpow_add, _root_.zpow_neg, zpow_natCast]
    push_cast
    ring

/-- **Integral conjugates by a diagonal matrix.** Let `ϖ ∈ R` have the unit `π` of `K` as its image,
and let `d` be `π` at the indices satisfying `p` and `1` at the others. Conjugation
`γ ↦ diag(d)⁻¹ γ diag(d)` divides the entries `γ_{ab}` with `p a` and `¬ p b` by `π`, multiplies
those with `¬ p a` and `p b` by `π` and fixes the others, so for `γ ∈ GL_ι(R)` whose entries of the
first kind are divisible by `ϖ` it lands in `GL_ι(R)`. -/
theorem diagGL_inv_mul_map_mul_mem_integralGL {ϖ : R} {π : Kˣ} (hπ : algebraMap R K ϖ = π)
    (p : ι → Prop) [DecidablePred p] {γ : GL ι R}
    (h : ∀ a b, p a → ¬ p b → ϖ ∣ (γ : Matrix ι ι R) a b) :
    (GeneralLinearGroup.diagonal fun a ↦ if p a then π else 1)⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) γ *
          GeneralLinearGroup.diagonal (fun a ↦ if p a then π else 1) ∈ integralGL R K ι := by
  have key := diagGL_zpow_inv_mul_map_mul_mem_integralGL (lam := fun a ↦ if p a then 1 else 0)
    (γ := γ) hπ <| TauCeti.mem_diagonalLatticeStabilizer.2 <|
      TauCeti.mem_diagonalLatticeSubalgebra_iff_forall_lt.2 fun a b hab ↦ by
        obtain ⟨ha, hb⟩ : p a ∧ ¬ p b := by grind
        simpa [ha, hb] using h a b ha hb
  have hlam (a : ι) : π ^ (if p a then 1 else 0 : ℤ) = if p a then π else 1 := by split <;> simp
  simpa only [hlam] using key

/-- **The conjugation step of the congruence argument.** Let `algebraMap R K` be injective. If
`b g = A` and `c g⁻¹ = B` are integral and `γ = 1 + b c C` for a matrix `C` over `R`, then the
conjugate `g⁻¹ γ g`, which is the integral matrix `1 + B C A`, lies in `GL_ι(R)`. -/
theorem inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul
    (hinj : Function.Injective (algebraMap R K)) {g : GL ι K} {b c : R} {A B C : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = b • (g : Matrix ι ι K))
    (hB : B.map (algebraMap R K) = c • (↑g⁻¹ : Matrix ι ι K)) {γ : GL ι R}
    (hγ : (γ : Matrix ι ι R) = 1 + (b * c) • C) :
    g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g ∈ integralGL R K ι := by
  refine inv_mul_map_mul_mem_integralGL_of_map_eq hinj (A := 1 + B * C * A) ?_
  rw [Matrix.map_one_add_mul_mul_eq hA hB g.inv_mul, Units.val_mul, Units.val_mul,
    GeneralLinearGroup.val_map_apply, hγ]

section Residue

variable [IsLocalRing R] [FaithfulSMul R K]

variable (R K ι) in
/-- The **reduction** `GL_ι(R) → GL_ι(k)` on the integral points `GL_ι(R)` of `GL_ι(K)`, for a
local ring `R` with residue field `k` and injective `algebraMap R K`. -/
noncomputable def integralGLResidue : integralGL R K ι →* GL ι (IsLocalRing.ResidueField R) :=
  (GeneralLinearGroup.map (IsLocalRing.residue R)).comp
    (MonoidHom.ofInjective (GeneralLinearGroup.map_injective (n := ι)
      (FaithfulSMul.algebraMap_injective R K))).symm.toMonoidHom

/-- The reduction of the image of `k ∈ GL_ι(R)` in `GL_ι(K)` is the reduction of `k`. -/
@[simp]
theorem integralGLResidue_map (k : GL ι R) :
    integralGLResidue R K ι ⟨GeneralLinearGroup.map (algebraMap R K) k, k, rfl⟩ =
      GeneralLinearGroup.map (IsLocalRing.residue R) k := by
  rw [integralGLResidue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext (MonoidHom.ofInjective_apply _).symm)]

variable (R K ι) in
/-- The reduction `GL_ι(R) → GL_ι(k)` is surjective. -/
theorem integralGLResidue_surjective : Function.Surjective (integralGLResidue R K ι) :=
  (GeneralLinearGroup.map_surjective _ IsLocalRing.residue_surjective).comp
    (MulEquiv.surjective _)

end Residue

section Map

variable {R' K' : Type*} [CommRing R'] [CommRing K'] [Algebra R' K'] {φ : R →+* R'}
  {ψ : K →+* K'} (h : ψ.comp (algebraMap R K) = (algebraMap R' K').comp φ)
include h

/-- For a ring homomorphism `ψ : K →+* K'` restricting to `φ : R →+* R'`, the image under `ψ` of
the image of `k ∈ GL_ι(R)` in `GL_ι(K)` is the image in `GL_ι(K')` of `φ(k) ∈ GL_ι(R')`. -/
theorem map_map_algebraMap_of_comp (k : GL ι R) :
    GeneralLinearGroup.map ψ (GeneralLinearGroup.map (algebraMap R K) k) =
      GeneralLinearGroup.map (algebraMap R' K') (GeneralLinearGroup.map φ k) := by
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, h,
    GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply]

/-- A ring homomorphism `ψ : K →+* K'` restricting to `φ : R →+* R'` maps `GL_ι(R)` into
`GL_ι(R')`. -/
theorem map_mem_integralGL {g : GL ι K} (hg : g ∈ integralGL R K ι) :
    GeneralLinearGroup.map ψ g ∈ integralGL R' K' ι := by
  obtain ⟨k, rfl⟩ := hg
  exact ⟨GeneralLinearGroup.map φ k, (map_map_algebraMap_of_comp h k).symm⟩

/-- **Naturality of the reduction.** For a local homomorphism `φ : R →+* R'` of local rings and
`ψ : K →+* K'` restricting to it, the reduction in `GL_ι(k')` of the image under `ψ` of
`g ∈ GL_ι(R)` is the image of the reduction of `g` under the residue map `k → k'`. -/
theorem integralGLResidue_map_of_comp [IsLocalRing R] [FaithfulSMul R K] [IsLocalRing R']
    [FaithfulSMul R' K'] [IsLocalHom φ] (g : integralGL R K ι) :
    integralGLResidue R' K' ι ⟨GeneralLinearGroup.map ψ g, map_mem_integralGL h g.property⟩ =
      GeneralLinearGroup.map (IsLocalRing.ResidueField.map φ) (integralGLResidue R K ι g) := by
  obtain ⟨_, k, rfl⟩ := g
  have hk : (⟨GeneralLinearGroup.map ψ (GeneralLinearGroup.map (algebraMap R K) k),
      map_mem_integralGL h ⟨k, rfl⟩⟩ : integralGL R' K' ι) =
      ⟨GeneralLinearGroup.map (algebraMap R' K') (GeneralLinearGroup.map φ k), _, rfl⟩ :=
    Subtype.ext (map_map_algebraMap_of_comp h k)
  rw [hk, integralGLResidue_map, integralGLResidue_map, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, ← IsLocalRing.ResidueField.map_comp_residue φ,
    GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply]

end Map

section Commensurator

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The conjugation step for the congruence subgroup: if `b g` and `c g⁻¹` are integral and
`γ ∈ GL_ι(R)` is congruent to `1` modulo `b c`, then `g⁻¹ γ g` lies in `GL_ι(R)`. -/
private theorem inv_mul_map_mul_mem_integralGL {g : GL ι K} {b c : R} {A B : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = b • (g : Matrix ι ι K))
    (hB : B.map (algebraMap R K) = c • (↑g⁻¹ : Matrix ι ι K)) {γ : GL ι R}
    (hγ : γ ∈ (GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (Ideal.span {b * c}))).ker) :
    g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g ∈ integralGL R K ι := by
  -- the entries of `γ - 1` are multiples of `b c`
  have hent (i j : ι) : ∃ x : R, (γ : Matrix ι ι R) i j = (1 : Matrix ι ι R) i j + b * c * x := by
    have h := congrArg (fun x : GL ι (R ⧸ Ideal.span {b * c}) ↦
      (x : Matrix ι ι (R ⧸ Ideal.span {b * c})) i j) (MonoidHom.mem_ker.mp hγ)
    simp only [GeneralLinearGroup.val_map_apply, map_apply, Units.val_one] at h
    have h1 : (1 : Matrix ι ι (R ⧸ Ideal.span {b * c})) i j =
        Ideal.Quotient.mk _ ((1 : Matrix ι ι R) i j) := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Ideal.Quotient.eq] at h
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨x, by linear_combination hx.symm⟩
  choose C hC using hent
  have hγC : (γ : Matrix ι ι R) = 1 + (b * c) • Matrix.of C := by
    ext i j
    simp [hC]
  exact inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul (IsFractionRing.injective R K) hA hB hγC

variable [Ring.HasFiniteQuotients R]

/-- **Every element of `GL_ι(K)` commensurates `GL_ι(R)`.** For `g ∈ GL_ι(K)`, a congruence
subgroup of `GL_ι(R)`, of finite index since `R` has finite quotients, lies in `g GL_ι(R) g⁻¹`. -/
theorem commensurator_integralGL_eq_top : commensurator (integralGL R K ι) = ⊤ := by
  have : IsDomain R := Function.Injective.isDomain _ (IsFractionRing.injective R K)
  refine commensurator_eq_top_iff.mpr fun g ↦ ?_
  obtain ⟨⟨b, hb⟩, A, hA⟩ :=
    TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors R) (g : Matrix ι ι K)
  obtain ⟨⟨c, hc⟩, B, hB⟩ :=
    TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors R) (↑g⁻¹ : Matrix ι ι K)
  set φ := GeneralLinearGroup.map (n := ι) (algebraMap R K)
  set N := (GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (Ideal.span {b * c}))).ker
  have hφ : Function.Injective φ :=
    GeneralLinearGroup.map_injective (IsFractionRing.injective R K)
  -- the congruence subgroup of level `b c` has finite index in `GL_ι(R)`
  have : Finite (R ⧸ Ideal.span {b * c}) := Ring.HasFiniteQuotients.finiteQuotient (by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hc))
  have hN : (N.map φ).IsFiniteRelIndex (integralGL R K ι) := by
    rw [isFiniteRelIndex_iff_relIndex_ne_zero, integralGL, MonoidHom.range_eq_map,
      relIndex_map_map_of_injective _ _ hφ, relIndex_top_right]
    exact (finiteIndex_ker _).index_ne_zero
  refine isFiniteRelIndex_of_le_left (integralGL R K ι) (H := N.map φ) ?_
  -- and it lies in `g GL_ι(R) g⁻¹`
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  exact inv_mul_map_mul_mem_integralGL hA hB hγ

/-- The local Hecke pair `(GL_ι(K), GL_ι(R))`. -/
instance instIsHeckeTripleTopIntegralGL :
    IsHeckeTriple (⊤ : Submonoid (GL ι K)) (integralGL R K ι) (integralGL R K ι) :=
  IsHeckeTriple.of_diagonal le_top (by rw [commensurator_integralGL_eq_top]; exact le_top)

end Commensurator

end HeckeRing.GLn
