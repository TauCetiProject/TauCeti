/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Action
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Orthogonal
public import TauCeti.LinearAlgebra.Matrix.Lagrangian
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.SkewHermitian
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Existence
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.WittOrbit
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The Lagrangians of complete splittings

Let `A` be a hermitian matrix on `n`, the Gram matrix of the form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. The
span of the frame `k` of a complete splitting of `A` (`Matrix.CompleteSplitting A p`) is a
Lagrangian of `A` (`Matrix.IsLagrangian`), the *Lagrangian* of the splitting.

Conversely, for `A` invertible and hermitian over a nontrivial commutative ring with involution in
which `2` is invertible, a left-invertible frame `k` whose span is a Lagrangian is the frame `k` of
a complete splitting. Over a field every Lagrangian `L` has such a frame, so `L` is the Lagrangian
of a complete splitting into `dim L` hyperbolic planes, and one such splitting is chosen for each
Lagrangian. These are the complete splittings and Lagrangians along which the zero terms of theta
functions are taken in the Siegel–Weil formula.

The other Lagrangians are described relative to a complete splitting `(k, l)`: for a
skew-hermitian `X` (`Xᴴ = -X`) the span of `l + k X`, the image of the span of `l` under the shear
by `X`, is a Lagrangian (and only for such `X`, as the form of `A` on `l + k X` is `Xᴴ + X`), and it
determines `X`. Over a field in which `2` is invertible these are
exactly the Lagrangians that meet the span of `k` only in `0`. For a splitting along one line, of a
hyperbolic plane, every isotropic line is therefore the line of `k` or the line of `l + k s` for a
skew-hermitian scalar `s`.

An element `g` of the unitary group of `A` moves a complete splitting `P` to `g • P`
(`TauCeti.IsotropicSplitting.smul_def`), whose Lagrangian is `g • P.lagrangian`. Over a field
whose involution is not the identity every Lagrangian arises in this way, by Witt's theorem. For a
splitting `D` of `A` over a core `A₀`, with isotropic frame `k` and core embedding `ι`, the
Lagrangians of `A` containing the span of `k` correspond to the Lagrangians of the core: `L₀` goes
to the span of `k` and `ι L₀`, and `L` goes back to its preimage under `ι`.

The hypothesis on `2` is needed: over `𝔽₂` with the trivial involution the line spanned by `(1, 1)`
is a Lagrangian of the identity matrix on `𝔽₂²`, but no isotropic vector is dual to `(1, 1)`.

## Main definitions

* `Matrix.CompleteSplitting.lagrangian`: the Lagrangian of a complete splitting, the span of `k`.
* `Matrix.IsLagrangian.chosenSplitting`: for an invertible hermitian `A` over a field in which `2`
  is invertible, a complete splitting whose Lagrangian is a given Lagrangian.
* `TauCeti.IsotropicSplitting.lagrangianEquiv`: Lagrangians of the core correspond to Lagrangians
  of `A` containing the span of `k`.

## Main results

* `Matrix.CompleteSplitting.isLagrangian_lagrangian`: the Lagrangian of a complete splitting is a
  Lagrangian.
* `Matrix.IsLagrangian.exists_completeSplitting_k_eq`: a left-invertible frame spanning a Lagrangian
  is the frame `k` of a complete splitting, for an invertible hermitian `A` over a nontrivial
  commutative ring in which `2` is invertible.
* `Matrix.IsLagrangian.exists_completeSplitting_lagrangian_eq`: for an invertible hermitian `A` over
  a field in which `2` is invertible, every Lagrangian is the Lagrangian of a complete splitting.
* `Matrix.CompleteSplitting.conjTranspose_l_add_k_mul_mul_mul`: the form of `A` on the frame
  `l + k X` is `Xᴴ + X`.
* `Matrix.CompleteSplitting.mem_range_l_add_k_mul_iff`: a vector lies in the span of `l + k X`
  exactly when its coordinates along `k` are `X` applied to its coordinates along `l`.
* `Matrix.CompleteSplitting.isLagrangian_range_l_add_k_mul`: for a skew-hermitian `X`, the span of
  `l + k X` is a Lagrangian; `Matrix.CompleteSplitting.isLagrangian_range_l_add_k_mul_iff`: it is a
  Lagrangian exactly when `X` is skew-hermitian; `Matrix.CompleteSplitting.range_l_add_k_mul_inj`:
  it determines `X`;
  `Matrix.CompleteSplitting.disjoint_range_l_add_k_mul_lagrangian`: it meets the span of `k` only
  in `0`.
* `Matrix.CompleteSplitting.exists_range_l_add_k_mul_eq_iff`: over a field in which `2` is
  invertible, a Lagrangian is the span of `l + k X` for a skew-hermitian `X` exactly when it meets
  the Lagrangian of the splitting only in `0`.
* `Matrix.CompleteSplitting.eq_lagrangian_or_exists_range_l_add_k_mul_eq`: for a splitting along
  one line, every Lagrangian is the line of `k` or the line of `l + k s`, `s` skew-hermitian.
* `Matrix.CompleteSplitting.isLagrangian_range_l_add_smul_k`: for a skew scalar `c`, the span of
  `l + c k` is a Lagrangian; `Matrix.CompleteSplitting.range_l_add_smul_k_inj`: it determines `c`.
* `Matrix.CompleteSplitting.eq_lagrangian_or_exists_range_l_add_smul_k_eq`: for a splitting along
  one line and a nonzero skew `j`, every Lagrangian is the line of `k` or the line of
  `l + j⁻¹ β k` for a self-adjoint `β`.
* `Matrix.CompleteSplitting.lagrangian_smul`: the Lagrangian of `g • P` is `g • P.lagrangian`.
* `Matrix.CompleteSplitting.exists_lagrangian_smul_eq`: over a field whose involution is not the
  identity, every Lagrangian is the Lagrangian of `g • P` for an isometry `g`.
* `TauCeti.IsotropicSplitting.isLagrangian_comap` and
  `TauCeti.IsotropicSplitting.isLagrangian_sup_map`: the two directions of the correspondence.
* `TauCeti.IsotropicSplitting.lagrangian_comp`: the Lagrangian of the composite of `D` with a
  complete splitting of the core.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.CompleteSplitting`, `New.SiegelWeil.Lagrangian`,
`New.SiegelWeil.CompleteSplitting.lagrangian`, `New.SiegelWeil.Lagrangian.exists_completeSplitting`,
`New.SiegelWeil.Lagrangian.completeSplitting` and `New.SiegelWeil.Lagrangian.chosenSplitting`.
There they are stated for adelically framed hermitian spaces over a CM field, with the number of
planes chosen with the splitting; here they are stated for a hermitian matrix over a commutative
ring with involution, and the planes are indexed by `Fin (dim L)`.

The Lagrangians transversal to the span of `k` are ported from `New.SiegelWeil.shearSplitting` and
`New.SiegelWeil.eq_lagrangian_of_notMem_range_shear` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There they are stated for the hyperbolic plane
over a CM field, with the lines of `l + j⁻¹ a k` for `a` in the maximal real subfield and `j` the
purely imaginary element of the Weil data; here the Lagrangian of `l + k X`, its transversality
and its injectivity are stated for complete splittings of any rank over a commutative ring with
involution, and the characterisation over a field in which `2` is invertible, with a
skew-hermitian `X` in place of `j⁻¹ a`; along one line, the lines of `l + j⁻¹ β k` for a
self-adjoint `β` are those of `eq_lagrangian_of_notMem_range_shear`.

The Lagrangians under isometries and through the frame `k` are adapted from
`New.SiegelWeil.isometrySplitting`, `New.SiegelWeil.mem_comap_iff_forall_dot_eq_zero` and
`New.SiegelWeil.exists_lagrangian_equiv_containing` in the same file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`. There Lagrangians and splittings are
bundled over a hermitian space; here they are stated for a matrix `A` and any core `A₀`.
-/

public section

noncomputable section

open Matrix

variable {R : Type*} [CommRing R] [StarRing R] {n p : Type*} [Fintype n] [Fintype p]
  [DecidableEq p] {A : Matrix n n R}

namespace Matrix.CompleteSplitting

variable (P : CompleteSplitting A p)

/-- The **Lagrangian** of a complete splitting: the span of its frame `k`. -/
def lagrangian : Submodule R (n → R) :=
  LinearMap.range P.k.mulVecLin

theorem lagrangian_def : P.lagrangian = LinearMap.range P.k.mulVecLin :=
  (rfl)

/-- The Lagrangian of a complete splitting is a Lagrangian of `A`. -/
theorem isLagrangian_lagrangian : A.IsLagrangian P.lagrangian := by
  classical
  -- A vector orthogonal to `k` has no component along `l`, and there is no core.
  rw [isLagrangian_def, lagrangian_def]
  refine (orthogonalBilin_range_mulVecLin A P.k).trans (le_antisymm (fun y hy ↦ ?_) ?_)
  · have hl : P.lCoord *ᵥ y = 0 := by
      rw [P.lCoord_def, ← mulVecLin_apply, ← LinearMap.mem_ker]
      exact hy
    refine ⟨P.kCoord *ᵥ y, ?_⟩
    simpa [add_mulVec, ← mulVec_mulVec, hl] using congrArg (· *ᵥ y) P.k_mul_kCoord_add_l_mul_lCoord
  · rw [← mul_eq_zero_iff_range_mulVecLin_le_ker, P.gram_kk]

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

/-- **A frame spanning a Lagrangian extends to a complete splitting.** For an invertible hermitian
matrix `A` over a nontrivial commutative ring in which `2` is invertible, a left-invertible frame
`k` whose span is a Lagrangian of `A` is the frame `k` of a complete splitting of `A`. -/
theorem exists_completeSplitting_k_eq [Nontrivial R] [Invertible (2 : R)] [DecidableEq n]
    {k : Matrix n p R} (hL : A.IsLagrangian (LinearMap.range k.mulVecLin)) (hA : A.IsHermitian)
    (huA : IsUnit A) (hk : ∃ k' : Matrix p n R, k' * k = 1) :
    ∃ P : Matrix.CompleteSplitting A p, P.k = k := by
  -- The orthogonal of `k`, the kernel of `kᴴ A`, is the span of `k`.
  have hker := (orthogonalBilin_range_mulVecLin A k).symm.trans (isLagrangian_def.1 hL)
  obtain ⟨P, hPk, -⟩ := TauCeti.IsotropicSplitting.exists_of_perp_eq (A₀ := 1)
    (ι := (0 : Matrix n Empty R)) hA huA isUnit_one hk
    (mul_eq_zero_iff_range_mulVecLin_le_ker.2 hker.ge) (Subsingleton.elim _ _) fun y ↦ by
      rw [← mulVecLin_apply, ← LinearMap.mem_ker, hker]
      simp [eq_comm]
  exact ⟨P, hPk⟩

variable {K : Type*} [Field K] [StarRing K] [DecidableEq n] [Invertible (2 : K)]
  {A : Matrix n n K} {L : Submodule K (n → K)}

/-- **Every Lagrangian is the Lagrangian of a complete splitting.** For an invertible hermitian
matrix `A` over a field in which `2` is invertible, a Lagrangian `L` of `A` is the Lagrangian of a
complete splitting of `A` into `dim L` hyperbolic planes. -/
theorem exists_completeSplitting_lagrangian_eq (hL : A.IsLagrangian L) (hA : A.IsHermitian)
    (huA : IsUnit A) :
    ∃ P : Matrix.CompleteSplitting A (Fin (Module.finrank K L)), P.lagrangian = L := by
  -- Take a left-invertible basis `k` of `L` and extend it.
  obtain ⟨k, k', hk'k, hrange⟩ := L.exists_matrix_mul_eq_one_range_mulVecLin_eq
  obtain ⟨P, rfl⟩ :=
    exists_completeSplitting_k_eq (by rw [hrange]; exact hL) hA huA ⟨k', hk'k⟩
  exact ⟨P, hrange⟩

/-- For an invertible hermitian matrix `A` over a field in which `2` is invertible, a complete
splitting of `A` into `dim L` hyperbolic planes whose Lagrangian is the Lagrangian `L`, chosen
once. -/
def chosenSplitting (hL : A.IsLagrangian L) (hA : A.IsHermitian) (huA : IsUnit A) :
    Matrix.CompleteSplitting A (Fin (Module.finrank K L)) :=
  (hL.exists_completeSplitting_lagrangian_eq hA huA).choose

/-- The Lagrangian of the chosen splitting is the given Lagrangian. -/
@[simp]
theorem lagrangian_chosenSplitting (hL : A.IsLagrangian L) (hA : A.IsHermitian)
    (huA : IsUnit A) : (hL.chosenSplitting hA huA).lagrangian = L :=
  (hL.exists_completeSplitting_lagrangian_eq hA huA).choose_spec

end Matrix.IsLagrangian

/-! ### The Lagrangians transversal to the span of `k` -/

namespace Matrix.CompleteSplitting

section CommRing

variable (P : CompleteSplitting A p)

/-- The form of `A` on the frame `l + k X` is `Xᴴ + X`. -/
theorem conjTranspose_l_add_k_mul_mul_mul (X : Matrix p p R) :
    (P.l + P.k * X)ᴴ * A * (P.l + P.k * X) = Xᴴ + X := by
  simp [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

/-- A vector `v` lies in the span of the frame `l + k X` of a complete splitting exactly when its
coordinates along `k` are `X` applied to its coordinates along `l`. -/
theorem mem_range_l_add_k_mul_iff (X : Matrix p p R) {v : n → R} :
    v ∈ LinearMap.range (P.l + P.k * X).mulVecLin ↔ P.kCoord *ᵥ v = X *ᵥ (P.lCoord *ᵥ v) := by
  classical
  rw [LinearMap.mem_range]
  refine ⟨?_, fun hv ↦ ⟨P.lCoord *ᵥ v, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, ← Matrix.mul_assoc, P.kCoord_mul_l,
      P.kCoord_mul_k, P.lCoord_mul_l, P.lCoord_mul_k, Matrix.zero_mul, zero_add, add_zero,
      Matrix.one_mul, Matrix.mul_one]
  · -- `v = k (kCoord v) + l (lCoord v)`, and `kCoord v = X (lCoord v)`.
    rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← hv, add_comm]
    exact P.k_mulVec_kCoord_mulVec_add_l_mulVec_lCoord_mulVec v

/-- For a skew-hermitian `X` (`Xᴴ = -X`), the span of the frame `l + k X` of a complete splitting
is a Lagrangian: the image of the span of `l` under the shear by `X`. -/
theorem isLagrangian_range_l_add_k_mul {X : Matrix p p R} (hX : Xᴴ = -X) :
    A.IsLagrangian (LinearMap.range (P.l + P.k * X).mulVecLin) := by
  have hM : (P.l + P.k * X)ᴴ * A = P.kCoord - X * P.lCoord := by
    simp [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_assoc, hX,
      sub_eq_add_neg]
  rw [isLagrangian_def, orthogonalBilin_range_mulVecLin, hM]
  ext y
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero, ← mulVec_mulVec,
    mem_range_l_add_k_mul_iff]

/-- **The span of `l + k X` is a Lagrangian exactly when `X` is skew-hermitian**: the form of `A`
on the frame `l + k X` is `Xᴴ + X`, and it vanishes on the columns of a frame of a Lagrangian. -/
theorem isLagrangian_range_l_add_k_mul_iff {X : Matrix p p R} :
    A.IsLagrangian (LinearMap.range (P.l + P.k * X).mulVecLin) ↔ Xᴴ = -X := by
  refine ⟨fun h ↦ ?_, P.isLagrangian_range_l_add_k_mul⟩
  rw [isLagrangian_def, orthogonalBilin_range_mulVecLin] at h
  -- The span of `l + k X` lies in the kernel of `(l + k X)ᴴ A`.
  have h₀ := mul_eq_zero_iff_range_mulVecLin_le_ker.2 h.ge
  rw [conjTranspose_l_add_k_mul_mul_mul] at h₀
  exact eq_neg_of_add_eq_zero_left h₀

/-- The span of `l + k X` meets the Lagrangian of the splitting, the span of `k`, only in `0`. -/
theorem disjoint_range_l_add_k_mul_lagrangian (X : Matrix p p R) :
    Disjoint (LinearMap.range (P.l + P.k * X).mulVecLin) P.lagrangian := by
  refine Submodule.disjoint_def.2 fun v hv hv' ↦ ?_
  rw [lagrangian_def] at hv'
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, hb⟩ := hv'
  -- The coordinate along `l` of `(l + k X) a = k b` is `a = 0`.
  have := congrArg (P.lCoord *ᵥ ·) hb
  simp only [mulVecLin_apply, mulVec_mulVec, P.lCoord_mul_k, zero_mulVec, Matrix.mul_add,
    ← Matrix.mul_assoc, P.lCoord_mul_l, Matrix.zero_mul, add_zero, one_mulVec] at this
  simp [← this]

variable {P} in
/-- **The span of `l + k X` determines `X`.** -/
theorem range_l_add_k_mul_inj {X X' : Matrix p p R} :
    LinearMap.range (P.l + P.k * X).mulVecLin = LinearMap.range (P.l + P.k * X').mulVecLin ↔
      X = X' := by
  refine ⟨fun h ↦ ext_of_mulVec_single fun i ↦ ?_, fun h ↦ by rw [h]⟩
  -- The column `(l + k X) eᵢ` is `(l + k X') c`; the coordinates along `l` give `c = eᵢ`.
  obtain ⟨c, hc⟩ : (P.l + P.k * X) *ᵥ Pi.single i 1 ∈
      LinearMap.range (P.l + P.k * X').mulVecLin := h ▸ ⟨Pi.single i 1, rfl⟩
  rw [mulVecLin_apply] at hc
  have hl := congrArg (P.lCoord *ᵥ ·) hc
  have hk := congrArg (P.kCoord *ᵥ ·) hc
  simp only [mulVec_mulVec, Matrix.mul_add, ← Matrix.mul_assoc, P.lCoord_mul_l, P.lCoord_mul_k,
    P.kCoord_mul_l, P.kCoord_mul_k, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
    one_mulVec] at hl hk
  rw [← hk, hl]

/-- The frame `l + c k` is `l + k (c 1)`. -/
private theorem smul_k_eq_k_mul (c : R) : c • P.k = P.k * (c • 1 : Matrix p p R) := by
  rw [Matrix.mul_smul, Matrix.mul_one]

/-- For a skew scalar `c` (`star c = -c`), the span of `l + c k` is a Lagrangian. -/
theorem isLagrangian_range_l_add_smul_k {c : R} (hc : star c = -c) :
    A.IsLagrangian (LinearMap.range (P.l + c • P.k).mulVecLin) := by
  rw [smul_k_eq_k_mul]
  exact P.isLagrangian_range_l_add_k_mul (by rw [conjTranspose_smul, conjTranspose_one, hc,
    neg_smul])

variable {P} in
/-- **The span of `l + c k` determines the scalar `c`**, as soon as `p` is nonempty. -/
theorem range_l_add_smul_k_inj [Nonempty p] {c c' : R} :
    LinearMap.range (P.l + c • P.k).mulVecLin = LinearMap.range (P.l + c' • P.k).mulVecLin ↔
      c = c' := by
  -- This is the injectivity of `X ↦ span (l + k X)` at `X = c 1`.
  rw [smul_k_eq_k_mul, smul_k_eq_k_mul, range_l_add_k_mul_inj]
  refine ⟨fun hc ↦ ?_, fun hc ↦ by rw [hc]⟩
  obtain ⟨i⟩ := ‹Nonempty p›
  simpa using congrFun₂ hc i i

end CommRing

section Field

variable {K : Type*} [Field K] [StarRing K] [Invertible (2 : K)] {A : Matrix n n K}
  (P : CompleteSplitting A p) {L : Submodule K (n → K)}

/-- **The Lagrangians transversal to the Lagrangian of a splitting.** Over a field in which `2`
is invertible, let `P` be a complete splitting of `A` and `L` a Lagrangian of `A`. Then `L` meets
the Lagrangian of `P`, the span of `k`, only in `0` exactly when `L` is the span of `l + k X` for a
skew-hermitian `X`. -/
theorem exists_range_l_add_k_mul_eq_iff (hL : A.IsLagrangian L) :
    (∃ X : Matrix p p K, Xᴴ = -X ∧ LinearMap.range (P.l + P.k * X).mulVecLin = L) ↔
      Disjoint L P.lagrangian := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨X, -, rfl⟩
    exact P.disjoint_range_l_add_k_mul_lagrangian X
  -- Take a complete splitting `Q` with Lagrangian `L`; its frame has coordinate
  -- `K₂ = lCoord (Q.k)` along `l`.
  obtain ⟨Q, hQ⟩ := hL.exists_completeSplitting_lagrangian_eq P.isHermitian P.isUnit
  set K₂ := P.lCoord * Q.k with hK₂
  -- `K₂` is injective: `K₂ c = 0` puts `Q.k c` in the span of `k`, and `Q.k` has a left inverse.
  have hinj : Function.Injective K₂.mulVec := by
    rw [← coe_mulVecLin]
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    rw [mulVecLin_apply, ← mulVec_mulVec] at hc
    have h₀ : Q.k *ᵥ c = 0 := by
      refine Submodule.disjoint_def.1 h _ (hQ.le (by rw [lagrangian_def]; exact ⟨c, rfl⟩)) ?_
      rw [lagrangian_def]
      refine ⟨P.kCoord *ᵥ (Q.k *ᵥ c), ?_⟩
      have := P.k_mulVec_kCoord_mulVec_add_l_mulVec_lCoord_mulVec (Q.k *ᵥ c)
      rwa [hc, mulVec_zero, add_zero] at this
    calc c = Q.kCoord *ᵥ (Q.k *ᵥ c) := by rw [mulVec_mulVec, Q.kCoord_mul_k, one_mulVec]
      _ = 0 := by rw [h₀, mulVec_zero]
  have hcard : Fintype.card (Fin (Module.finrank K L)) = Fintype.card p := by
    have h₁ := P.card_eq
    have h₂ := Q.card_eq
    simp only [Fintype.card_of_isEmpty] at h₁ h₂
    omega
  -- So `K₂` is invertible, with inverse `B`, and `Q.k B = l + k X` for `X = kCoord (Q.k B)`.
  obtain ⟨B, hB, hB'⟩ := mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one.1
    ((mulVec_injective_iff_bijective_of_card_eq hcard.symm).1 hinj)
  set X := P.kCoord * (Q.k * B)
  have hQB : Q.k * B = P.l + P.k * X := by
    have := P.k_mul_kCoord_mul_add_l_mul_lCoord_mul (Q.k * B)
    rw [← Matrix.mul_assoc P.lCoord, ← hK₂, hB, Matrix.mul_one] at this
    rw [← this, add_comm]
  -- `X` is skew-hermitian, as `Q.k B` is isotropic.
  have hX : Xᴴ = -X := by
    have h₀ : (Q.k * B)ᴴ * A * (Q.k * B) = 0 := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q.kᴴ, ← Matrix.mul_assoc (Q.kᴴ * A), Q.gram_kk, Matrix.zero_mul,
        Matrix.mul_zero]
    rw [hQB, conjTranspose_l_add_k_mul_mul_mul] at h₀
    exact eq_neg_iff_add_eq_zero.2 h₀
  -- `L` lies in the span of `l + k X`, a Lagrangian, so they are equal.
  refine ⟨X, hX, (hL.eq_of_le (P.isLagrangian_range_l_add_k_mul hX) fun v hv ↦ ?_).symm⟩
  rw [← hQ, lagrangian_def] at hv
  obtain ⟨c, rfl⟩ := hv
  refine ⟨K₂ *ᵥ c, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, ← hQB, mulVec_mulVec, Matrix.mul_assoc, hB',
    Matrix.mul_one]

/-- **The Lagrangians of a splitting along one line.** Over a field in which `2` is invertible,
let `P` be a complete splitting of `A` along one line, so that `A` is a hyperbolic plane. Then
every Lagrangian of `A` (an isotropic line) is the line of `k` or the line of `l + k X` for a
skew-hermitian `X`. -/
theorem eq_lagrangian_or_exists_range_l_add_k_mul_eq [Unique p] (hL : A.IsLagrangian L) :
    L = P.lagrangian ∨
      ∃ X : Matrix p p K, Xᴴ = -X ∧ LinearMap.range (P.l + P.k * X).mulVecLin = L := by
  rw [P.exists_range_l_add_k_mul_eq_iff hL, or_iff_not_imp_right, Submodule.disjoint_def]
  push Not
  rintro ⟨v, hv, hvk, hne⟩
  rw [lagrangian_def] at hvk
  obtain ⟨c, rfl⟩ := hvk
  -- The nonzero vector `k c` of `L` spans the line of `k`.
  have hc₀ : c default ≠ 0 := by
    intro h0
    apply hne
    have : c = 0 := funext fun i ↦ by rw [Unique.eq_default i, h0, Pi.zero_apply]
    rw [this, map_zero]
  refine (P.isLagrangian_lagrangian.eq_of_le hL fun w hw ↦ ?_).symm
  rw [lagrangian_def] at hw
  obtain ⟨c', rfl⟩ := hw
  have hc' : c' = (c' default / c default) • c := funext fun i ↦ by
    rw [Unique.eq_default i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc₀]
  rw [hc', map_smul]
  exact L.smul_mem _ hv

/-- **The isotropic lines of a hyperbolic plane.** Over a field in which `2` is invertible, let `P`
be a complete splitting of `A` along one line and `j` a nonzero skew element (`star j = -j`).
Then every Lagrangian of `A` is the line of `k` or the line of `l + j⁻¹ β k` for a self-adjoint
`β`. -/
theorem eq_lagrangian_or_exists_range_l_add_smul_k_eq [Unique p] {j : K} (hj : star j = -j)
    (hj₀ : j ≠ 0) (hL : A.IsLagrangian L) :
    L = P.lagrangian ∨
      ∃ β : K, star β = β ∧ LinearMap.range (P.l + (j⁻¹ * β) • P.k).mulVecLin = L := by
  refine (P.eq_lagrangian_or_exists_range_l_add_k_mul_eq hL).imp_right ?_
  rintro ⟨X, hX, rfl⟩
  obtain ⟨β, hβ, rfl⟩ := (conjTranspose_eq_neg_iff_exists_eq_smul_one hj hj₀).1 hX
  exact ⟨β, hβ, by rw [Matrix.mul_smul, Matrix.mul_one]⟩

end Field

end Matrix.CompleteSplitting

/-! ### Lagrangians under isometries -/

namespace Matrix.CompleteSplitting

open Pointwise

variable [DecidableEq n] (g : unitaryGroupOf A)

/-- The Lagrangian of the moved complete splitting `g • P` is the image under `g` of the Lagrangian
of `P`. -/
@[simp]
theorem lagrangian_smul (P : CompleteSplitting A p) :
    CompleteSplitting.lagrangian (g • P) = g • P.lagrangian := by
  rw [CompleteSplitting.lagrangian_def, CompleteSplitting.lagrangian_def,
    TauCeti.IsotropicSplitting.smul_k, Subgroup.smul_def, GeneralLinearGroup.smul_range_mulVecLin]

/-- **The Lagrangians form one orbit.** Over a field whose involution is not the identity, every
Lagrangian `L` of `A` is the Lagrangian of `g • P` for some `g` in the unitary group of `A`, where
`P` is any complete splitting of `A`. -/
theorem exists_lagrangian_smul_eq {K : Type*} [Field K] [StarRing K] {A : Matrix n n K}
    (hσ : ∃ z : K, star z ≠ z) (P : CompleteSplitting A p) {L : Submodule K (n → K)}
    (hL : A.IsLagrangian L) :
    ∃ g : unitaryGroupOf A, CompleteSplitting.lagrangian (g • P) = L := by
  -- A left-invertible basis `X` of `L` is an isotropic frame; some `g k` is orthogonal to it.
  obtain ⟨X, X', hX'X, hX⟩ := L.exists_matrix_mul_eq_one_range_mulVecLin_eq
  have hXL (v : Fin (Module.finrank K L) → K) : X *ᵥ v ∈ L := by
    have h := LinearMap.mem_range_self X.mulVecLin v
    rwa [hX] at h
  have hXX : Xᴴ * A * X = 0 := by
    ext i j
    have h := hL.dotProduct_eq_zero (hXL (Pi.single i 1)) (hXL (Pi.single j 1))
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec] at h
    simpa [mulVec_single_one, dotProduct_comm] using h
  obtain ⟨g, hg⟩ := P.exists_conjTranspose_mul_mul_mul_k_eq_zero hσ
    (mulVec_injective_of_mul_eq_one hX'X) hXX
  -- The columns of `g k` are orthogonal to `L`, so they lie in `L`; both are Lagrangians.
  refine ⟨g, (isLagrangian_lagrangian (g • P)).eq_of_le hL fun y hy ↦ ?_⟩
  rw [lagrangian_def] at hy
  obtain ⟨v, rfl⟩ := hy
  refine hL.mem_iff.2 fun x hx ↦ ?_
  have hx' : x ∈ LinearMap.range X.mulVecLin := by rwa [hX]
  obtain ⟨w, rfl⟩ := hx'
  rw [mulVecLin_apply, TauCeti.IsotropicSplitting.smul_k, mulVecLin_apply,
    ← star_dotProduct_conjTranspose_mul_mul_mulVec, hg, zero_mulVec, dotProduct_zero]

end Matrix.CompleteSplitting

/-! ### Lagrangians through the frame `k` -/

namespace TauCeti.IsotropicSplitting

variable {n₀ q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype q] [DecidableEq q]
  {A₀ : Matrix n₀ n₀ R}

variable {D : IsotropicSplitting A A₀ p}

variable {L : Submodule R (n → R)} {L₀ : Submodule R (n₀ → R)}

/-- **The trace of a Lagrangian on the core.** If a Lagrangian `L` of `A` contains the span of
`k`, its preimage under `ι` is a Lagrangian of the core `A₀`. -/
theorem isLagrangian_comap (hL : A.IsLagrangian L) (hk : LinearMap.range D.k.mulVecLin ≤ L) :
    A₀.IsLagrangian (L.comap D.ι.mulVecLin) := by
  refine isLagrangian_iff.2 fun y ↦ ⟨fun hy x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← D.star_ι_mulVec_dotProduct_mulVec_ι_mulVec]
    exact hL.dotProduct_eq_zero hx hy
  -- A vector `v` of `L` is `k a + ι w` with `ι w` in `L`.
  rw [Submodule.mem_comap, mulVecLin_apply]
  refine hL.mem_iff.2 fun v hv ↦ ?_
  have hv' := D.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_of_orthogonal fun a ↦
    hL.dotProduct_eq_zero (hk ⟨a, rfl⟩) hv
  have hw : D.ι *ᵥ (D.ιCoord *ᵥ v) ∈ L := by
    rw [← add_mem_cancel_left (hk ⟨D.kCoord *ᵥ v, rfl⟩), mulVecLin_apply, hv']
    exact hv
  rw [← hv', star_add, add_dotProduct, star_k_mulVec_dotProduct_mulVec_ι_mulVec, zero_add,
    star_ι_mulVec_dotProduct_mulVec_ι_mulVec]
  exact h _ hw

/-- **The Lagrangian through `k` of a Lagrangian of the core.** For a Lagrangian `L₀` of the core
`A₀`, the span of `k` and `ι L₀` is a Lagrangian of `A`. -/
theorem isLagrangian_sup_map (hL₀ : A₀.IsLagrangian L₀) :
    A.IsLagrangian (LinearMap.range D.k.mulVecLin ⊔ L₀.map D.ι.mulVecLin) := by
  have mem (y : n → R) : y ∈ LinearMap.range D.k.mulVecLin ⊔ L₀.map D.ι.mulVecLin ↔
      ∃ a, ∃ w ∈ L₀, D.k *ᵥ a + D.ι *ᵥ w = y := by
    simp [Submodule.mem_sup]
  refine isLagrangian_iff.2 fun y ↦ ⟨fun hy x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, w, hw, rfl⟩ := (mem y).1 hy
    obtain ⟨a', w', hw', rfl⟩ := (mem x).1 hx
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add,
      star_k_mulVec_dotProduct_mulVec_k_mulVec, star_k_mulVec_dotProduct_mulVec_ι_mulVec,
      star_ι_mulVec_dotProduct_mulVec_k_mulVec, star_ι_mulVec_dotProduct_mulVec_ι_mulVec,
      hL₀.dotProduct_eq_zero hw' hw, add_zero]
  -- `y` is orthogonal to `k`, so `y = k a + ι w`, and `w` is orthogonal to `L₀`.
  have hy := D.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_of_orthogonal fun a ↦
    h (D.k *ᵥ a) ((mem _).2 ⟨a, 0, zero_mem _, by simp⟩)
  refine (mem y).2 ⟨_, _, hL₀.mem_iff.2 fun w hw ↦ ?_, hy⟩
  have h' := h (D.ι *ᵥ w) ((mem _).2 ⟨0, w, hw, by simp⟩)
  rw [← hy, mulVec_add, dotProduct_add, star_ι_mulVec_dotProduct_mulVec_k_mulVec, zero_add,
    star_ι_mulVec_dotProduct_mulVec_ι_mulVec] at h'
  exact h'

variable (D) in
/-- **Lagrangians through the frame `k`.** For a splitting `D` of `A` over the core `A₀`, the
Lagrangians of `A₀` correspond to the Lagrangians of `A` that contain the span of `k`: `L₀` goes to
the span of `k` and `ι L₀`, and `L` goes back to its preimage under `ι`. -/
def lagrangianEquiv : {L₀ : Submodule R (n₀ → R) // A₀.IsLagrangian L₀} ≃
    {L : Submodule R (n → R) // A.IsLagrangian L ∧ LinearMap.range D.k.mulVecLin ≤ L} where
  toFun L₀ := ⟨LinearMap.range D.k.mulVecLin ⊔ L₀.val.map D.ι.mulVecLin,
    isLagrangian_sup_map L₀.property, le_sup_left⟩
  invFun L := ⟨L.val.comap D.ι.mulVecLin, isLagrangian_comap L.property.1 L.property.2⟩
  left_inv L₀ := Subtype.ext <| (L₀.property.eq_of_le
    (isLagrangian_comap (isLagrangian_sup_map L₀.property) le_sup_left)
      fun _ hw ↦ Submodule.mem_sup_right (Submodule.mem_map_of_mem hw)).symm
  right_inv L := Subtype.ext <|
    (isLagrangian_sup_map (isLagrangian_comap L.property.1 L.property.2)).eq_of_le
      L.property.1 (sup_le L.property.2 (Submodule.map_comap_le _ _))

variable (D)

@[simp]
theorem coe_lagrangianEquiv_apply (L₀ : {L₀ : Submodule R (n₀ → R) // A₀.IsLagrangian L₀}) :
    (D.lagrangianEquiv L₀ : Submodule R (n → R)) =
      LinearMap.range D.k.mulVecLin ⊔ L₀.val.map D.ι.mulVecLin :=
  (rfl)

@[simp]
theorem coe_lagrangianEquiv_symm_apply
    (L : {L : Submodule R (n → R) // A.IsLagrangian L ∧ LinearMap.range D.k.mulVecLin ≤ L}) :
    (D.lagrangianEquiv.symm L : Submodule R (n₀ → R)) = L.val.comap D.ι.mulVecLin :=
  (rfl)

/-- The Lagrangian of the composite of `D` with a complete splitting `P₀` of the core is the span
of `k` and the image under `ι` of the Lagrangian of `P₀`. -/
theorem lagrangian_comp (P₀ : CompleteSplitting A₀ q) :
    CompleteSplitting.lagrangian (D.comp P₀) =
      LinearMap.range D.k.mulVecLin ⊔ P₀.lagrangian.map D.ι.mulVecLin := by
  rw [CompleteSplitting.lagrangian_def, CompleteSplitting.lagrangian_def, comp_k,
    range_mulVecLin_fromCols, mulVecLin_mul, LinearMap.range_comp]

end TauCeti.IsotropicSplitting
