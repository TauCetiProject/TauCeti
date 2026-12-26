/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Isotropic splittings of a hermitian form, and the Levi and unipotent elements

Let `R` be a commutative ring with an involution and `A` a hermitian matrix on `n`, the Gram matrix
of the form `⟨y, z⟩ = yᴴ A z` on `R^n`. An **isotropic splitting** of `A` over a Gram matrix `A₀`
on `n₀` along `p` (`TauCeti.IsotropicSplitting A A₀ p`) is a Witt decomposition
`R^n = l R^p ⊕ ι R^{n₀} ⊕ k R^p` given by matrices `k, l : Matrix n p R` and `ι : Matrix n n₀ R`
with

```text
kᴴ A k = 0,   lᴴ A l = 0,   lᴴ A k = 1,   ιᴴ A ι = A₀,   ιᴴ A k = 0,   ιᴴ A l = 0,
```

`A₀` invertible and `|n| = |n₀| + 2 |p|`. The columns of `k` and of `l` span dual isotropic
subspaces and `ι` embeds the form `A₀` into their orthogonal complement. Every vector `y` is then
uniquely `y = l a + ι w + k b`, with coordinates `a = kᴴ A y`, `w = A₀⁻¹ ιᴴ A y` and `b = lᴴ A y`
(`TauCeti.IsotropicSplitting.lCoord`, `ιCoord`, `kCoord`).

The stabilizer of the isotropic subspace `k R^p` in the unitary group `Matrix.unitaryGroupOf A` is
the parabolic subgroup attached to the splitting. This file constructs its two kinds of elements.

* The **Levi element** `m(a, g₀)` (`TauCeti.IsotropicSplitting.levi`), for `a ∈ GL_p(R)` and
  `g₀` in the unitary group of `A₀`, acts by `a` on the frame `k`, by `g₀` on the core `ι` and by
  `(a⁻¹)ᴴ` on the frame `l`; `levi` is an injective group homomorphism.
* The **unipotent element** `n(c, b)` (`TauCeti.IsotropicSplitting.unipotent`), for
  `c : Matrix n₀ p R` and `b : Matrix p p R`, fixes `k`, sends `ι` to `ι + k cᴴ A₀` and `l` to
  `l - ι c - k ⅟2 (j⁻¹ (b + bᴴ) + cᴴ A₀ c)`. Here `j` is a fixed unit with `star j = -j` (for
  instance a purely imaginary element of a CM field) and `2` is invertible in `R`; only the
  hermitian part of `b` matters (`TauCeti.IsotropicSplitting.unipotent_eq_unipotent_iff`).

The main results are the laws of these elements:

* `TauCeti.IsotropicSplitting.unipotent_mul_unipotent`:
  `n(c, b) n(c', b') = n(c + c', b + j cᴴ A₀ c' + b')`;
* `TauCeti.IsotropicSplitting.levi_mul_unipotent_mul_inv_levi`:
  `m(a, g₀) n(c, b) m(a, g₀)⁻¹ = n(g₀ c aᴴ, a b aᴴ)`;
* `TauCeti.IsotropicSplitting.shear_fromBlocks`: if columns `u` of the core form the frame `ι u` of
  a second splitting, a shear along the frame `(ι u, k)` is the product of a shear along `k`, the
  element `n(u b, 0)` and a shear along `ι u`;
* the **Levi decomposition** `TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`: an element
  `g` of the unitary group with `g k = k a` is `n(c, b) m(a, g₀)`, where `g₀ = A₀⁻¹ ιᴴ A g ι` is its
  block on the core;
* `TauCeti.IsotropicSplitting.levi_mul_eq_of_mul`: if `K` lies in the core and `G K = k β + K γ`,
  the Levi element with the core block of `G` sends `K` to `K γ`;
* `TauCeti.IsotropicSplitting.exists_eq_unipotent_iff`: the unipotent elements are exactly the
  elements fixing `k` pointwise with core block `1`, the unipotent radical of the parabolic;
  `TauCeti.IsotropicSplitting.exists_eq_unipotent_iff_mulVec` states this on vectors;
* `TauCeti.IsotropicSplitting.det_eq_of_mul_k`: an element with `g k = k t` has determinant
  `det t · det (ιCoord g ι) · conj (det t⁻¹)`, so `det m(a, g₀) = det a · det g₀ · conj (det a⁻¹)`
  (`TauCeti.IsotropicSplitting.det_levi`) and `det n(c, b) = 1`
  (`TauCeti.IsotropicSplitting.det_unipotent`).

For `Z + Zᴴ = cᴴ A₀ c`, the unipotent element `n(c, j Z)` has prescribed corner `Z`: it sends `l`
to `l - ι c - k Z` (`TauCeti.IsotropicSplitting.unipotent_smul_mul_l`).

Along the way, an invertible `g` with `g k = k a` acts on the frame by a unit `a`
(`TauCeti.IsotropicSplitting.isUnit_of_mul_k`), `g⁻¹` then acts by `a⁻¹`
(`TauCeti.IsotropicSplitting.inv_mul_k_of_mul_k`), and for `g` in the unitary group and `a = t` a
unit the coordinate `lCoord = kᴴ A` satisfies `lCoord g = (t⁻¹)ᴴ lCoord`
(`TauCeti.IsotropicSplitting.lCoord_mul_of_mul_k`) and `lCoord g⁻¹ = tᴴ lCoord`
(`TauCeti.IsotropicSplitting.lCoord_mul_inv_of_mul_k`); if moreover `g ι = ι g₀ + k B` with `g₀` in
the unitary group of `A₀`, then `ιCoord g⁻¹ = g₀⁻¹ ιCoord + A₀⁻¹ Bᴴ lCoord`
(`TauCeti.IsotropicSplitting.ιCoord_mul_inv_of_mul_ι`).

The parabolic subgroup itself is `TauCeti.IsotropicSplitting.parabolic`, the elements `g` with
`g k = k a` for some `a ∈ GL_p(R)`; its elements are exactly the products `n(c, b) m(a, g₀)`
(`TauCeti.IsotropicSplitting.mem_parabolic_iff_exists_unipotent_mul_levi`). Exchanging the frames
`k` and `l` gives the splitting `TauCeti.IsotropicSplitting.swap`, whose parabolic subgroup is the
opposite parabolic. The **shear** `TauCeti.IsotropicSplitting.shear` by a skew-hermitian
`X : Matrix p p R` is the element `1 + k X lCoord`; it fixes `k` and `ι`, sends `l` to `l + k X`,
and needs no inverse of `2`. The shears form a group, lie in the parabolic subgroup, and are the
unipotent elements `n(0, -j X)` when `2` is invertible
(`TauCeti.IsotropicSplitting.shear_eq_unipotent`). An element `g` of the unitary group with
`g k = k a` conjugates the shear by `X` into the shear by `a X aᴴ`
(`TauCeti.IsotropicSplitting.mul_shear_of_mul_k`).

The Siegel parabolic of a doubled space, the case of a frame without core in polarization
coordinates, is treated in module form in
`TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Parabolic`, and the stabilizer of an
isotropic subspace of a symplectic form in a fixed basis in `TauCeti.IsotropicParabolic`.

These are the algebraic laws of the parabolic subgroups of unitary groups used in the mixed models
of the Weil representation along a Witt decomposition. They are stated over any commutative ring
with involution (in which `2` is invertible, for the unipotent elements), so the same statements
apply to a hermitian space over a CM field and, in standard coordinates given by an adelic frame,
to its adelic points.

## Provenance

The definitions of the splitting, of its coordinates and of the Levi and unipotent elements, the
group law and the Levi decomposition follow `New.Space.Splitting`,
`New.Space.Splitting.levi`, `New.Space.Splitting.radicalElement`,
`New.Space.Splitting.radicalElement_mul`, `New.Space.Splitting.levi_conj_radicalElement`,
`New.Space.Splitting.exists_eq_radicalElement_mul_levi` and
`New.Space.Splitting.exists_eq_radicalElement_iff` (file
`grh/src/Lib/Weil/MixedModel/IsotropicSplitting.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where they are
stated for adelic frames over a CM field with Weil data. Here they are stated for an arbitrary
hermitian Gram matrix over a commutative ring with involution. The vector form
`TauCeti.IsotropicSplitting.exists_eq_unipotent_iff_mulVec` is ported from the same lemma in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).

The determinant identity `TauCeti.IsotropicSplitting.det_eq_of_mul_k` is
`New.Space.Splitting.det_eq_divStar_mul` (file `src/Lib/Weil/DualPair/MixedModel.lean`) of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis,
commit `bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean), where it is
stated for adelic frames; here it is stated over a commutative ring with involution.

The conjugation law `TauCeti.IsotropicSplitting.mul_shear_of_mul_k` is the algebraic step of
`New.Space.Splitting.centreCoeff_rat_mul` (file
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean`) of the same repository and commit, and
`TauCeti.IsotropicSplitting.shear_fromBlocks` that of
`New.Space.Splitting.radicalCentre_comp_fromBlocks` in the same file.

## References

* M.-A. Knus, *Quadratic and Hermitian forms over rings* (1991), the Witt decomposition of a
  hermitian space.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n₀] [DecidableEq p]

/-- An **isotropic splitting** of the hermitian Gram matrix `A` on `n` over the invertible Gram
matrix `A₀` on `n₀`, along `p`: frames `k, l : Matrix n p R` spanning dual isotropic subspaces
(`kᴴ A k = 0`, `lᴴ A l = 0`, `lᴴ A k = 1`) and a matrix `ι : Matrix n n₀ R` embedding `A₀`
(`ιᴴ A ι = A₀`) orthogonally to both, with `|n| = |n₀| + 2 |p|`, so that
`R^n = l R^p ⊕ ι R^{n₀} ⊕ k R^p`. -/
structure IsotropicSplitting (A : Matrix n n R) (A₀ : Matrix n₀ n₀ R) (p : Type*) [Fintype p]
    [DecidableEq p] where
  /-- The isotropic frame `k`. -/
  k : Matrix n p R
  /-- The isotropic frame `l`, dual to `k`. -/
  l : Matrix n p R
  /-- The embedding of the core `A₀`. -/
  ι : Matrix n n₀ R
  /-- The ambient Gram matrix is hermitian. -/
  isHermitian : A.IsHermitian
  /-- The Gram matrix of the core is invertible. -/
  isUnit_core : IsUnit A₀
  /-- `k` is isotropic. -/
  gram_kk : kᴴ * A * k = 0
  /-- `l` is isotropic. -/
  gram_ll : lᴴ * A * l = 0
  /-- `l` and `k` are dual. -/
  gram_lk : lᴴ * A * k = 1
  /-- `ι` embeds the form `A₀`. -/
  gram_ιι : ιᴴ * A * ι = A₀
  /-- The core is orthogonal to `k`. -/
  gram_ιk : ιᴴ * A * k = 0
  /-- The core is orthogonal to `l`. -/
  gram_ιl : ιᴴ * A * l = 0
  /-- The rank of the ambient space is the rank of the core plus twice the size of the frames. -/
  card_eq : Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p

/-- A **complete splitting** of the hermitian matrix `A` into `p` hyperbolic planes: an isotropic
splitting of `A` along `p` with empty core, that is dual isotropic frames `k, l : Matrix n p R`
with `R^n = l R^p ⊕ k R^p` and `Fintype.card n = 2 * Fintype.card p`. -/
abbrev _root_.Matrix.CompleteSplitting (A : Matrix n n R) (p : Type*) [Fintype p] [DecidableEq p] :
    Type _ :=
  IsotropicSplitting A (1 : Matrix Empty Empty R) p

namespace IsotropicSplitting

variable {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

/-- Two splittings with the same frames and the same core embedding are equal. -/
@[ext]
theorem ext {D D' : IsotropicSplitting A A₀ p} (hk : D.k = D'.k) (hl : D.l = D'.l)
    (hι : D.ι = D'.ι) : D = D' := by
  cases D
  cases D'
  simp_all

/-! ### Replacing the Gram matrices by equal ones -/

section Copy

variable {A' : Matrix n n R} {A₀' : Matrix n₀ n₀ R} (hA : A' = A) (hA₀ : A₀' = A₀)

/-- The splitting `D` of `A` over `A₀` viewed as a splitting of Gram matrices `A'` and `A₀'` equal
to them, with the same frames and core embedding. This lets a splitting built for explicit Gram
matrices be used where they appear only propositionally, as the Gram matrices of spaces. -/
def copy : IsotropicSplitting A' A₀' p where
  k := D.k
  l := D.l
  ι := D.ι
  isHermitian := hA ▸ D.isHermitian
  isUnit_core := hA₀ ▸ D.isUnit_core
  gram_kk := by rw [hA, D.gram_kk]
  gram_ll := by rw [hA, D.gram_ll]
  gram_lk := by rw [hA, D.gram_lk]
  gram_ιι := by rw [hA, hA₀, D.gram_ιι]
  gram_ιk := by rw [hA, D.gram_ιk]
  gram_ιl := by rw [hA, D.gram_ιl]
  card_eq := D.card_eq

@[simp] theorem copy_k : (D.copy hA hA₀).k = D.k := (rfl)

@[simp] theorem copy_l : (D.copy hA hA₀).l = D.l := (rfl)

@[simp] theorem copy_ι : (D.copy hA hA₀).ι = D.ι := (rfl)

end Copy

/-! ### Gram relations and coordinates -/

/-- `k` and `l` are dual. -/
theorem gram_kl : D.kᴴ * A * D.l = 1 :=
  D.isHermitian.conjTranspose_mul_mul_eq_one_of_eq_one D.gram_lk

/-- `k` is orthogonal to the core. -/
theorem gram_kι : D.kᴴ * A * D.ι = 0 :=
  D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero D.gram_ιk

/-- `l` is orthogonal to the core. -/
theorem gram_lι : D.lᴴ * A * D.ι = 0 :=
  D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero D.gram_ιl

include D in
/-- The Gram matrix of the core is hermitian. -/
theorem isHermitian_core : A₀.IsHermitian := by
  rw [IsHermitian, ← D.gram_ιι]
  simp [Matrix.mul_assoc, D.isHermitian.eq]

/-- The coordinate along `k`, `kCoord = lᴴ A`: it sends `l a + ι w + k b` to `b`. -/
def kCoord : Matrix p n R := D.lᴴ * A

/-- The coordinate along `l`, `lCoord = kᴴ A`: it sends `l a + ι w + k b` to `a`. -/
def lCoord : Matrix p n R := D.kᴴ * A

/-- The coordinate along the core, `ιCoord = A₀⁻¹ ιᴴ A`: it sends `l a + ι w + k b` to `w`. -/
def ιCoord : Matrix n₀ n R := A₀⁻¹ * D.ιᴴ * A

theorem kCoord_def : D.kCoord = D.lᴴ * A := (rfl)

theorem lCoord_def : D.lCoord = D.kᴴ * A := (rfl)

theorem ιCoord_def : D.ιCoord = A₀⁻¹ * D.ιᴴ * A := (rfl)

section CopyCoord

variable {A' : Matrix n n R} {A₀' : Matrix n₀ n₀ R} (hA : A' = A) (hA₀ : A₀' = A₀)

@[simp] theorem copy_kCoord : (D.copy hA hA₀).kCoord = D.kCoord := by
  subst hA hA₀
  rfl

@[simp] theorem copy_lCoord : (D.copy hA hA₀).lCoord = D.lCoord := by
  subst hA hA₀
  rfl

@[simp] theorem copy_ιCoord : (D.copy hA hA₀).ιCoord = D.ιCoord := by
  subst hA hA₀
  rfl

end CopyCoord

@[simp]
theorem conjTranspose_l_mul : D.lᴴ * A = D.kCoord := (rfl)

@[simp]
theorem conjTranspose_k_mul : D.kᴴ * A = D.lCoord := (rfl)

section FrameCoordinates

variable {m : Type*}

@[simp]
theorem conjTranspose_l_mul_mul (X : Matrix n m R) :
    D.lᴴ * (A * X) = D.kCoord * X := by
  rw [← Matrix.mul_assoc, conjTranspose_l_mul]

@[simp]
theorem conjTranspose_k_mul_mul (X : Matrix n m R) :
    D.kᴴ * (A * X) = D.lCoord * X := by
  rw [← Matrix.mul_assoc, conjTranspose_k_mul]

/-- `ιᴴ A = A₀ ιCoord`. -/
@[simp]
theorem conjTranspose_ι_mul : D.ιᴴ * A = A₀ * D.ιCoord := by
  rw [ιCoord_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det A₀).mp D.isUnit_core), Matrix.one_mul]

@[simp]
theorem conjTranspose_ι_mul_mul (X : Matrix n m R) :
    D.ιᴴ * (A * X) = A₀ * (D.ιCoord * X) := by
  rw [← Matrix.mul_assoc, conjTranspose_ι_mul, Matrix.mul_assoc]

/-! The coordinates are dual to the frames. -/

@[simp] theorem kCoord_mul_k : D.kCoord * D.k = 1 := D.gram_lk

@[simp] theorem kCoord_mul_l : D.kCoord * D.l = 0 := D.gram_ll

@[simp] theorem kCoord_mul_ι : D.kCoord * D.ι = 0 := D.gram_lι

@[simp] theorem lCoord_mul_k : D.lCoord * D.k = 0 := D.gram_kk

@[simp] theorem lCoord_mul_l : D.lCoord * D.l = 1 := D.gram_kl

@[simp] theorem lCoord_mul_ι : D.lCoord * D.ι = 0 := D.gram_kι

/-- The coordinate along the core of a matrix `X` is `A₀⁻¹` times its pairing `ιᴴ A X` with the
core. -/
theorem ιCoord_mul (X : Matrix n m R) : D.ιCoord * X = A₀⁻¹ * (D.ιᴴ * A * X) := by
  simp only [ιCoord_def, Matrix.mul_assoc]

@[simp]
theorem ιCoord_mul_k : D.ιCoord * D.k = 0 := by
  rw [ιCoord_mul, D.gram_ιk, Matrix.mul_zero]

@[simp]
theorem ιCoord_mul_l : D.ιCoord * D.l = 0 := by
  rw [ιCoord_mul, D.gram_ιl, Matrix.mul_zero]

@[simp]
theorem ιCoord_mul_ι : D.ιCoord * D.ι = 1 := by
  rw [ιCoord_mul, D.gram_ιι, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A₀).mp D.isUnit_core)]

@[simp] theorem kCoord_mul_k_mul (X : Matrix p m R) : D.kCoord * (D.k * X) = X := by
  rw [← Matrix.mul_assoc, kCoord_mul_k, Matrix.one_mul]

@[simp] theorem kCoord_mul_l_mul (X : Matrix p m R) : D.kCoord * (D.l * X) = 0 := by
  rw [← Matrix.mul_assoc, kCoord_mul_l, Matrix.zero_mul]

@[simp] theorem kCoord_mul_ι_mul (X : Matrix n₀ m R) :
    D.kCoord * (D.ι * X) = 0 := by
  rw [← Matrix.mul_assoc, kCoord_mul_ι, Matrix.zero_mul]

@[simp] theorem lCoord_mul_k_mul (X : Matrix p m R) : D.lCoord * (D.k * X) = 0 := by
  rw [← Matrix.mul_assoc, lCoord_mul_k, Matrix.zero_mul]

@[simp] theorem lCoord_mul_l_mul (X : Matrix p m R) : D.lCoord * (D.l * X) = X := by
  rw [← Matrix.mul_assoc, lCoord_mul_l, Matrix.one_mul]

@[simp] theorem lCoord_mul_ι_mul (X : Matrix n₀ m R) :
    D.lCoord * (D.ι * X) = 0 := by
  rw [← Matrix.mul_assoc, lCoord_mul_ι, Matrix.zero_mul]

@[simp] theorem ιCoord_mul_k_mul (X : Matrix p m R) : D.ιCoord * (D.k * X) = 0 := by
  rw [← Matrix.mul_assoc, ιCoord_mul_k, Matrix.zero_mul]

@[simp] theorem ιCoord_mul_l_mul (X : Matrix p m R) : D.ιCoord * (D.l * X) = 0 := by
  rw [← Matrix.mul_assoc, ιCoord_mul_l, Matrix.zero_mul]

@[simp] theorem ιCoord_mul_ι_mul (X : Matrix n₀ m R) :
    D.ιCoord * (D.ι * X) = X := by
  rw [← Matrix.mul_assoc, ιCoord_mul_ι, Matrix.one_mul]

end FrameCoordinates

/-! ### Splittings whose frame lies in the core of another -/

section FrameInCore

variable {n₁ q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {A₁ : Matrix n₁ n₁ R} {D₁ : IsotropicSplitting A A₁ q} {u : Matrix n₀ q R}

/-- If the frame of a splitting `D₁` of the same form is `ι u`, with columns in the core of `D`,
then it is orthogonal to the frame `k` of `D`. -/
theorem lCoord_mul_k_of_k_eq (h : D₁.k = D.ι * u) : D₁.lCoord * D.k = 0 := by
  rw [lCoord_def, h, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ D.k, D.gram_ιk, Matrix.mul_zero]

/-- If `ι u` is the frame of a splitting `D₁` of the same form, then the columns `u` of the core are
isotropic. -/
theorem conjTranspose_mul_core_mul_eq_zero_of_k_eq (h : D₁.k = D.ι * u) : uᴴ * A₀ * u = 0 := by
  have hk := D₁.gram_kk
  rw [h, conjTranspose_mul] at hk
  simpa only [Matrix.mul_assoc, ← D.gram_ιι] using hk

/-- If `ι u` and `ι v` are the frame and the dual frame of a splitting `D₁` of the same form, then
`u* A₀ v = 1`. -/
theorem conjTranspose_mul_core_mul_eq_one_of_k_eq_of_l_eq {v : Matrix n₀ q R}
    (hk : D₁.k = D.ι * u) (hl : D₁.l = D.ι * v) : uᴴ * A₀ * v = 1 := by
  have h := D₁.gram_kl
  rw [hk, hl, conjTranspose_mul] at h
  simpa only [Matrix.mul_assoc, ← D.gram_ιι] using h

/-- If `ι u` is the frame of a splitting `D₁` of the same form, then the frame `(ι u, k)` has a left
inverse. -/
theorem exists_mul_fromCols_eq_one_of_k_eq (h : D₁.k = D.ι * u) :
    ∃ L : Matrix (q ⊕ p) n R, L * fromCols (D.ι * u) D.k = 1 := by
  have hk : D₁.kCoord * (D.ι * u) = 1 := h ▸ D₁.kCoord_mul_k
  -- correct the coordinate along `ι u` so that it vanishes on `k`
  refine ⟨fromRows (D₁.kCoord - D₁.kCoord * D.k * D.kCoord) D.kCoord, ?_⟩
  rw [fromRows_mul_fromCols, ← fromBlocks_one]
  congr 1 <;> simp [Matrix.sub_mul, Matrix.mul_assoc, hk]

/-- If `ι u` is the frame of a splitting `D₁` of the same form, then the frame `(ι u, k)` is
isotropic. -/
theorem conjTranspose_fromCols_mul_mul_eq_zero_of_k_eq (h : D₁.k = D.ι * u) :
    (fromCols (D.ι * u) D.k)ᴴ * A * fromCols (D.ι * u) D.k = 0 := by
  have h₁ : (D.ι * u)ᴴ * A * (D.ι * u) = 0 := h ▸ D₁.gram_kk
  have h₂ : (D.ι * u)ᴴ * A * D.k = 0 := by
    simpa only [lCoord_def, h] using D.lCoord_mul_k_of_k_eq h
  have h₃ : D.kᴴ * A * (D.ι * u) = 0 := by rw [← Matrix.mul_assoc, D.gram_kι, Matrix.zero_mul]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols, h₁, h₂,
    h₃, D.gram_kk, fromBlocks_zero]

end FrameInCore

/-! ### Exchanging the frames -/

/-- The splitting obtained by **exchanging the frames** `k` and `l`, with the same core
embedding `ι`. Its parabolic subgroup (`TauCeti.IsotropicSplitting.parabolic`) stabilizes the
span of `l`: it is the parabolic subgroup opposite to that of the original splitting. -/
def swap : IsotropicSplitting A A₀ p where
  k := D.l
  l := D.k
  ι := D.ι
  isHermitian := D.isHermitian
  isUnit_core := D.isUnit_core
  gram_kk := D.gram_ll
  gram_ll := D.gram_kk
  gram_lk := D.gram_kl
  gram_ιι := D.gram_ιι
  gram_ιk := D.gram_ιl
  gram_ιl := D.gram_ιk
  card_eq := D.card_eq

@[simp] theorem swap_k : D.swap.k = D.l := (rfl)

@[simp] theorem swap_l : D.swap.l = D.k := (rfl)

@[simp] theorem swap_ι : D.swap.ι = D.ι := (rfl)

@[simp] theorem swap_kCoord : D.swap.kCoord = D.lCoord := (rfl)

@[simp] theorem swap_lCoord : D.swap.lCoord = D.kCoord := (rfl)

@[simp] theorem swap_ιCoord : D.swap.ιCoord = D.ιCoord := (rfl)

@[simp] theorem swap_swap : D.swap.swap = D := (rfl)

/-- If the dual frame of a splitting `D₁` of the same form is `ι u`, with columns in the core of
`D`, then the coordinate `kCoord` of `D₁` vanishes on the frame `k` of `D`. -/
theorem kCoord_mul_k_of_l_eq {n₁ q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype q]
    [DecidableEq q] {A₁ : Matrix n₁ n₁ R} {D₁ : IsotropicSplitting A A₁ q} {u : Matrix n₀ q R}
    (h : D₁.l = D.ι * u) : D₁.kCoord * D.k = 0 := by
  simpa using D.lCoord_mul_k_of_k_eq (D₁ := D₁.swap) (by simpa using h)

/-! ### Spanning and extensionality -/

/-- The coordinates `(kCoord, ιCoord, lCoord)`, stacked as rows, are a left inverse of the frames
`(k, ι, l)`, stacked as columns. -/
theorem fromRows_coord_mul_fromCols_frame :
    fromRows D.kCoord (fromRows D.ιCoord D.lCoord) * fromCols D.k (fromCols D.ι D.l) = 1 := by
  rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul, mul_fromCols]
  simp

/-- **The frames span**: `k kCoord + ι ιCoord + l lCoord = 1`, that is every vector is
`y = l a + ι w + k b` with `a = lCoord y`, `w = ιCoord y`, `b = kCoord y`. -/
theorem k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord [DecidableEq n] :
    D.k * D.kCoord + D.ι * D.ιCoord + D.l * D.lCoord = 1 := by
  -- The coordinates, stacked as rows, are a left inverse of the frames, stacked as columns; both
  -- are square by `card_eq`, so they are also a right inverse.
  have h_card : Fintype.card (p ⊕ n₀ ⊕ p) = Fintype.card n := by
    simp only [Fintype.card_sum, D.card_eq]
    ring
  have h := D.fromRows_coord_mul_fromCols_frame
  rwa [mul_eq_one_comm_of_card_eq _ _ _ h_card, fromCols_mul_fromRows, fromCols_mul_fromRows,
    ← add_assoc] at h

/-- Every matrix `M` with `n` rows is `k (kCoord M) + ι (ιCoord M) + l (lCoord M)`. -/
theorem k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul {m : Type*}
    (M : Matrix n m R) :
    D.k * (D.kCoord * M) + D.ι * (D.ιCoord * M) + D.l * (D.lCoord * M) = M := by
  classical
  simp only [← Matrix.mul_assoc, ← Matrix.add_mul, k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord,
    Matrix.one_mul]

/-- **The frames span, after a change of frame**: for a ring map `φ : R →+* S` and invertible `x`
on `n` and `x₀` on `n₀` over `S`, every matrix `Y` with `n` columns over `S` is
`(Y x⁻¹ k)(kCoord x) + (Y x⁻¹ ι x₀)(x₀⁻¹ ιCoord x) + (Y x⁻¹ l)(lCoord x)`, the frames and
coordinates mapped by `φ`. -/
theorem eq_mul_k_mul_kCoord_add_mul_ι_mul_ιCoord_add_mul_l_mul_lCoord [DecidableEq n]
    {S : Type*} [CommRing S] (φ : R →+* S) (x : GL n S) (x₀ : GL n₀ S)
    {m : Type*} (Y : Matrix m n S) :
    Y = Y * ((x : Matrix n n S)⁻¹ * D.k.map φ) * (D.kCoord.map φ * (x : Matrix n n S)) +
      Y * ((x : Matrix n n S)⁻¹ * (D.ι.map φ * (x₀ : Matrix n₀ n₀ S))) *
        ((x₀ : Matrix n₀ n₀ S)⁻¹ * D.ιCoord.map φ * (x : Matrix n n S)) +
      Y * ((x : Matrix n n S)⁻¹ * D.l.map φ) * (D.lCoord.map φ * (x : Matrix n n S)) := by
  have h_sum : D.k.map φ * D.kCoord.map φ + D.ι.map φ * D.ιCoord.map φ +
      D.l.map φ * D.lCoord.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ),
      ← Matrix.map_add _ (map_add φ), D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  -- Factor the right side as `Y x⁻¹ (k kCoord + ι ιCoord + l lCoord) x`.
  calc Y = Y * ((x : Matrix n n S)⁻¹ * ((D.k.map φ * D.kCoord.map φ +
        D.ι.map φ * D.ιCoord.map φ + D.l.map φ * D.lCoord.map φ) * (x : Matrix n n S))) := by
        rw [h_sum, Matrix.one_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp x.isUnit),
          Matrix.mul_one]
    _ = _ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
          mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp x₀.isUnit)]

/-- Every vector `y` is `k (kCoord y) + ι (ιCoord y) + l (lCoord y)`. -/
theorem k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec
    (y : n → R) : D.k *ᵥ (D.kCoord *ᵥ y) + D.ι *ᵥ (D.ιCoord *ᵥ y) + D.l *ᵥ (D.lCoord *ᵥ y) = y := by
  classical
  simp only [mulVec_mulVec, ← add_mulVec, k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord,
    one_mulVec]

/-- If a second splitting `D'` of `A` over `A₀` along `q` has the same core embedding `ι` as `D`
and a frame `k'` orthogonal to `k` (`kᴴ A k' = 0`), then `k'` lies in the span of `k`:
`k' = k (kCoord k')`. -/
theorem k_mul_kCoord_mul_eq_of_ι_eq {q : Type*} [Fintype q] [DecidableEq q]
    {D' : IsotropicSplitting A A₀ q} (hι : D'.ι = D.ι) (hk : D.kᴴ * A * D'.k = 0) :
    D.k * (D.kCoord * D'.k) = D'.k := by
  have hι_k : D.ιCoord * D'.k = 0 := by
    rw [ιCoord_mul, ← hι, D'.gram_ιk, Matrix.mul_zero]
  have hl_k : D.lCoord * D'.k = 0 := by rw [lCoord_def, hk]
  simpa [hι_k, hl_k] using D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul D'.k

/-- **The frames span when the core is trivial**: for an empty `n₀`, `k kCoord + l lCoord = 1`,
that is every vector is `y = l a + k b` with `a = lCoord y` and `b = kCoord y`. -/
theorem k_mul_kCoord_add_l_mul_lCoord [DecidableEq n] [IsEmpty n₀] :
    D.k * D.kCoord + D.l * D.lCoord = 1 := by
  -- A product through the empty index type `n₀` vanishes.
  have h : D.ι * D.ιCoord = 0 := by
    ext
    simp [Matrix.mul_apply]
  simpa [h] using D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord

/-- For an empty `n₀`, every matrix `M` with `n` rows is `k (kCoord M) + l (lCoord M)`. -/
theorem k_mul_kCoord_mul_add_l_mul_lCoord_mul [IsEmpty n₀] {m : Type*} (M : Matrix n m R) :
    D.k * (D.kCoord * M) + D.l * (D.lCoord * M) = M := by
  classical
  simp only [← Matrix.mul_assoc, ← Matrix.add_mul, k_mul_kCoord_add_l_mul_lCoord, Matrix.one_mul]

/-- For an empty `n₀`, every vector `y` is `k (kCoord y) + l (lCoord y)`. -/
theorem k_mulVec_kCoord_mulVec_add_l_mulVec_lCoord_mulVec [IsEmpty n₀] (y : n → R) :
    D.k *ᵥ (D.kCoord *ᵥ y) + D.l *ᵥ (D.lCoord *ᵥ y) = y := by
  classical
  simp only [mulVec_mulVec, ← add_mulVec, k_mul_kCoord_add_l_mul_lCoord, one_mulVec]

include D in
/-- The ambient Gram matrix of a splitting is invertible. -/
theorem isUnit [DecidableEq n] : IsUnit A := by
  refine IsUnit.of_mul_eq_one_right (D.k * D.lᴴ + D.ι * (A₀⁻¹ * D.ιᴴ) + D.l * D.kᴴ) ?_
  rw [← D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
  simp only [Matrix.add_mul, Matrix.mul_assoc, kCoord_def, ιCoord_def, lCoord_def]

/-- Two matrices are equal when they agree on the frames `k`, `ι` and `l`. -/
theorem ext_mul {m : Type*} {M N : Matrix m n R} (hk : M * D.k = N * D.k)
    (hι : M * D.ι = N * D.ι) (hl : M * D.l = N * D.l) : M = N := by
  classical
  rw [← M.mul_one, ← N.mul_one, ← D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hk, hι, hl]

/-- Two matrices are equal when they agree after multiplication on the left by `kᴴ`, `ιᴴ` and
`lᴴ`. -/
theorem ext_conjTranspose_mul {m : Type*} {M N : Matrix n m R} (hk : D.kᴴ * M = D.kᴴ * N)
    (hι : D.ιᴴ * M = D.ιᴴ * N) (hl : D.lᴴ * M = D.lᴴ * N) : M = N := by
  rw [← conjTranspose_conjTranspose M, ← conjTranspose_conjTranspose N]
  congr 1
  refine D.ext_mul ?_ ?_ ?_
  · simpa using congrArg conjTranspose hk
  · simpa using congrArg conjTranspose hι
  · simpa using congrArg conjTranspose hl

/-- A matrix `X` preserves the form `A` as soon as the images `X k`, `X ι`, `X l` of the frames
satisfy the relations of a splitting. -/
theorem conjTranspose_mul_mul_eq_of_frames {X : Matrix n n R}
    (hkk : (X * D.k)ᴴ * A * (X * D.k) = 0) (hll : (X * D.l)ᴴ * A * (X * D.l) = 0)
    (hlk : (X * D.l)ᴴ * A * (X * D.k) = 1) (hιι : (X * D.ι)ᴴ * A * (X * D.ι) = A₀)
    (hιk : (X * D.ι)ᴴ * A * (X * D.k) = 0) (hιl : (X * D.ι)ᴴ * A * (X * D.l) = 0) :
    Xᴴ * A * X = A := by
  have hkl := D.isHermitian.conjTranspose_mul_mul_eq_one_of_eq_one hlk
  have hkι := D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero hιk
  have hlι := D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero hιl
  simp only [conjTranspose_mul, Matrix.mul_assoc] at hkk hll hlk hιι hιk hιl hkl hkι hlι
  -- Test both sides on the frames, on the right and (after conjugate transposition) on the left.
  refine D.ext_mul ?_ ?_ ?_ <;> refine D.ext_conjTranspose_mul ?_ ?_ ?_ <;>
    simp only [Matrix.mul_assoc, hkk, hll, hlk, hιι, hιk, hιl, hkl, hkι, hlι] <;> simp

/-! ### Levi elements -/

/-- The matrix of the Levi element of `(a, g₀)`: `k a kCoord + ι g₀ ιCoord + l (a⁻¹)ᴴ lCoord`. -/
private def leviMatrix (a : GL p R) (g₀ : Matrix n₀ n₀ R) : Matrix n n R :=
  D.k * (a : Matrix p p R) * D.kCoord + D.ι * g₀ * D.ιCoord +
    D.l * (a : Matrix p p R)⁻¹ᴴ * D.lCoord

private theorem leviMatrix_mul_k (a : GL p R) (g₀ : Matrix n₀ n₀ R) :
    D.leviMatrix a g₀ * D.k = D.k * (a : Matrix p p R) := by
  simp [leviMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem leviMatrix_mul_ι (a : GL p R) (g₀ : Matrix n₀ n₀ R) :
    D.leviMatrix a g₀ * D.ι = D.ι * g₀ := by
  simp [leviMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem leviMatrix_mul_l (a : GL p R) (g₀ : Matrix n₀ n₀ R) :
    D.leviMatrix a g₀ * D.l = D.l * (a : Matrix p p R)⁻¹ᴴ := by
  simp [leviMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem leviMatrix_mem (a : GL p R) (g₀ : unitaryGroupOf A₀) :
    star (D.leviMatrix a (g₀ : GL n₀ R)) * A * D.leviMatrix a (g₀ : GL n₀ R) = A := by
  rw [star_eq_conjTranspose]
  refine D.conjTranspose_mul_mul_eq_of_frames ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [leviMatrix_mul_k, leviMatrix_mul_ι, leviMatrix_mul_l, Matrix.mul_assoc,
      unitaryGroupOf.conjTranspose_mul_mul_cancel]

variable [DecidableEq n]

/-- The **Levi homomorphism** `m : GL_p(R) × U(A₀) →* U(A)` of a splitting: `m(a, g₀)` acts by `a`
on the frame `k`, by `g₀` on the core `ι` and by `(a⁻¹)ᴴ` on the frame `l`. -/
def levi : GL p R × unitaryGroupOf A₀ →* unitaryGroupOf A :=
  MonoidHom.mk' (fun x ↦ unitaryGroupOf.ofMatrix D.isUnit (D.leviMatrix x.1 (x.2 : GL n₀ R))
    (D.leviMatrix_mem x.1 x.2)) fun x y ↦ by
    refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;>
      simp only [Subgroup.coe_mul, Units.val_mul, Prod.fst_mul, Prod.snd_mul,
        unitaryGroupOf.val_ofMatrix, Matrix.mul_assoc, leviMatrix_mul_k, leviMatrix_mul_ι,
        leviMatrix_mul_l, Matrix.mul_inv_rev, conjTranspose_mul] <;>
      simp only [← Matrix.mul_assoc, leviMatrix_mul_k, leviMatrix_mul_ι, leviMatrix_mul_l]

section LeviAction

variable (x : GL p R × unitaryGroupOf A₀)

private theorem val_levi_eq_leviMatrix :
    ((D.levi x : GL n R) : Matrix n n R) = D.leviMatrix x.1 (x.2 : GL n₀ R) :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The matrix of the Levi element of `(a, g₀)` is `k a kCoord + ι g₀ ιCoord + l (a⁻¹)ᴴ lCoord`. -/
theorem val_levi :
    ((D.levi x : GL n R) : Matrix n n R) =
      D.k * (x.1 : Matrix p p R) * D.kCoord + D.ι * ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) * D.ιCoord +
        D.l * (x.1 : Matrix p p R)⁻¹ᴴ * D.lCoord := by
  rw [val_levi_eq_leviMatrix, leviMatrix]

/-- The Levi element of `(a, g₀)` acts on the frame `k` by `a`. -/
@[simp]
theorem levi_mul_k :
    ((D.levi x : GL n R) : Matrix n n R) * D.k = D.k * (x.1 : Matrix p p R) :=
  D.val_levi_eq_leviMatrix x ▸ D.leviMatrix_mul_k x.1 _

/-- The Levi element of `(a, g₀)` acts on the core by `g₀`. -/
@[simp]
theorem levi_mul_ι :
    ((D.levi x : GL n R) : Matrix n n R) * D.ι = D.ι * ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) :=
  D.val_levi_eq_leviMatrix x ▸ D.leviMatrix_mul_ι x.1 _

/-- The Levi element of `(a, g₀)` acts on the frame `l` by `(a⁻¹)ᴴ`. -/
@[simp]
theorem levi_mul_l :
    ((D.levi x : GL n R) : Matrix n n R) * D.l = D.l * (x.1 : Matrix p p R)⁻¹ᴴ :=
  D.val_levi_eq_leviMatrix x ▸ D.leviMatrix_mul_l x.1 _

/-- The Levi element of `(a, g₀)` acts on the coordinate along `k` by `a`:
`kCoord m(a, g₀) = a kCoord`. -/
@[simp]
theorem kCoord_mul_levi :
    D.kCoord * ((D.levi x : GL n R) : Matrix n n R) = (x.1 : Matrix p p R) * D.kCoord := by
  simp [val_levi, Matrix.mul_add, ← Matrix.mul_assoc]

/-- Let `K` lie in the core of `D` (`kCoord K = 0` and `lCoord K = 0`), and let a matrix `G` send
`K` to `k β + K γ`. If the core block of `m(a, g₀)` is the block `ιCoord G ι` of `G`, then
`m(a, g₀)` sends `K` to `K γ`. -/
theorem levi_mul_eq_of_mul {q : Type*} [Fintype q] {K : Matrix n q R} (hk : D.kCoord * K = 0)
    (hl : D.lCoord * K = 0) {G : Matrix n n R} {β : Matrix p q R} {γ : Matrix q q R}
    (hG : G * K = D.k * β + K * γ)
    (hx : ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) = D.ιCoord * G * D.ι) :
    ((D.levi x : GL n R) : Matrix n n R) * K = K * γ := by
  -- `K` lies in the core, so `K = ι ιCoord K`
  have hK : K = D.ι * (D.ιCoord * K) := by
    simpa [hk, hl] using (D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul K).symm
  conv_lhs => rw [hK, ← Matrix.mul_assoc, levi_mul_ι, hx]
  simp only [Matrix.mul_assoc]
  rw [← hK, hG, Matrix.mul_add, ← Matrix.mul_assoc D.ιCoord D.k, ιCoord_mul_k, Matrix.zero_mul,
    zero_add, ← Matrix.mul_assoc D.ιCoord K, ← Matrix.mul_assoc D.ι, ← hK]

end LeviAction

/-- The Levi homomorphism is injective. -/
theorem levi_injective : Function.Injective D.levi := by
  intro x y h
  have h' := congrArg (fun g : unitaryGroupOf A ↦ ((g : GL n R) : Matrix n n R)) h
  have hk := congrArg (fun M ↦ D.kCoord * (M * D.k)) h'
  have hι := congrArg (fun M ↦ D.ιCoord * (M * D.ι)) h'
  simp only [levi_mul_k, levi_mul_ι, kCoord_mul_k_mul, ιCoord_mul_ι_mul] at hk hι
  exact Prod.ext (Units.ext hk) (unitaryGroupOf.ext hι)

/-! ### Shears along the frame `k` -/

/-- The matrix `1 + k X lCoord` of the shear along `k` by `X`. -/
private def shearMatrix (X : Matrix p p R) : Matrix n n R := 1 + D.k * X * D.lCoord

private theorem shearMatrix_mul_k (X : Matrix p p R) : D.shearMatrix X * D.k = D.k := by
  simp [shearMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem shearMatrix_mul_ι (X : Matrix p p R) : D.shearMatrix X * D.ι = D.ι := by
  simp [shearMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem shearMatrix_mul_l (X : Matrix p p R) :
    D.shearMatrix X * D.l = D.l + D.k * X := by
  simp [shearMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem shearMatrix_mem {X : Matrix p p R} (hX : Xᴴ = -X) :
    star (D.shearMatrix X) * A * D.shearMatrix X = A := by
  rw [star_eq_conjTranspose]
  refine D.conjTranspose_mul_mul_eq_of_frames ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [shearMatrix_mul_k, shearMatrix_mul_ι, shearMatrix_mul_l, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, hX]

section ShearAction

variable (X : Matrix p p R) (hX : Xᴴ = -X)

/-- The **shear** along the frame `k` by a skew-hermitian `X` (`Xᴴ = -X`): the element
`1 + k X lCoord` of the unitary group of `A`. It fixes the frame `k` and the core `ι` and sends the
frame `l` to `l + k X`. Unlike the unipotent elements `n(c, b)`, it needs no inverse of `2`; when
`2` is invertible it is `n(0, -j X)` (`TauCeti.IsotropicSplitting.shear_eq_unipotent`). -/
def shear : unitaryGroupOf A :=
  unitaryGroupOf.ofMatrix D.isUnit (D.shearMatrix X) (D.shearMatrix_mem hX)

private theorem val_shear_eq_shearMatrix :
    ((D.shear X hX : GL n R) : Matrix n n R) = D.shearMatrix X :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The matrix of the shear by `X` is `1 + k X lCoord`. -/
theorem val_shear :
    ((D.shear X hX : GL n R) : Matrix n n R) = 1 + D.k * X * D.lCoord := by
  rw [val_shear_eq_shearMatrix, shearMatrix]

/-- The shear by `X` fixes the frame `k`. -/
@[simp]
theorem shear_mul_k :
    ((D.shear X hX : GL n R) : Matrix n n R) * D.k = D.k := by
  rw [val_shear_eq_shearMatrix, shearMatrix_mul_k]

/-- The shear by `X` fixes the core `ι`. -/
@[simp]
theorem shear_mul_ι :
    ((D.shear X hX : GL n R) : Matrix n n R) * D.ι = D.ι := by
  rw [val_shear_eq_shearMatrix, shearMatrix_mul_ι]

/-- The shear by `X` sends the frame `l` to `l + k X`. -/
@[simp]
theorem shear_mul_l :
    ((D.shear X hX : GL n R) : Matrix n n R) * D.l = D.l + D.k * X := by
  rw [val_shear_eq_shearMatrix, shearMatrix_mul_l]

/-- The shear by `X` changes the coordinate along `k` by `X` times the coordinate along `l`. -/
@[simp]
theorem kCoord_mul_shear :
    D.kCoord * ((D.shear X hX : GL n R) : Matrix n n R) = D.kCoord + X * D.lCoord := by
  simp [val_shear, Matrix.mul_add, Matrix.mul_assoc]

/-- The shear by `X` preserves the coordinate along `l`. -/
@[simp]
theorem lCoord_mul_shear :
    D.lCoord * ((D.shear X hX : GL n R) : Matrix n n R) = D.lCoord := by
  simp [val_shear, Matrix.mul_add, Matrix.mul_assoc]

/-- The shear by `X` preserves the coordinate along the core. -/
@[simp]
theorem ιCoord_mul_shear :
    D.ιCoord * ((D.shear X hX : GL n R) : Matrix n n R) = D.ιCoord := by
  simp [val_shear, Matrix.mul_add, Matrix.mul_assoc]

/-- The shear by `X` fixes every matrix `M` with `lCoord M = 0`, that is, with columns orthogonal to
the frame `k`. -/
theorem shear_mul_of_lCoord_mul_eq_zero {m : Type*} {M : Matrix n m R} (h : D.lCoord * M = 0) :
    ((D.shear X hX : GL n R) : Matrix n n R) * M = M := by
  rw [val_shear, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_zero, add_zero]

end ShearAction

/-- The shear by `0` is the identity. -/
@[simp]
theorem shear_zero (h : (0 : Matrix p p R)ᴴ = -0) : D.shear 0 h = 1 :=
  unitaryGroupOf.ext (by simp [val_shear])

/-- **The shears form a group**: the shear by `X` followed by the shear by `Y` is the shear by
`X + Y`. -/
theorem shear_mul_shear {X Y : Matrix p p R} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    D.shear X hX * D.shear Y hY =
      D.shear (X + Y) (by rw [conjTranspose_add, hX, hY, neg_add]) := by
  -- `(1 + k X lCoord) (1 + k Y lCoord) = 1 + k (X + Y) lCoord`, as `lCoord k = 0`.
  refine unitaryGroupOf.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, val_shear]
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]

/-- The inverse of the shear by `X` is the shear by `-X`. -/
@[simp]
theorem shear_inv {X : Matrix p p R} (hX : Xᴴ = -X) :
    (D.shear X hX)⁻¹ = D.shear (-X) (by rw [conjTranspose_neg, hX]) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [shear_mul_shear]
  exact unitaryGroupOf.ext (by simp)

/-! The shears of the swapped splitting are the shears along the frame `l`. -/

section OppositeShear

variable (Y : Matrix p p R) (hY : Yᴴ = -Y)

/-- A shear along the frame `l` (a shear of the swapped splitting) fixes `l`. -/
@[simp]
theorem swap_shear_mul_l :
    ((D.swap.shear Y hY : GL n R) : Matrix n n R) * D.l = D.l := by
  simpa using D.swap.shear_mul_k Y hY

/-- A shear along the frame `l` by `Y` sends `k` to `k + l Y`. -/
@[simp]
theorem swap_shear_mul_k :
    ((D.swap.shear Y hY : GL n R) : Matrix n n R) * D.k = D.k + D.l * Y := by
  simpa using D.swap.shear_mul_l Y hY

/-- A shear along the frame `l` preserves the coordinate along `k`. -/
@[simp]
theorem kCoord_mul_swap_shear :
    D.kCoord * ((D.swap.shear Y hY : GL n R) : Matrix n n R) = D.kCoord := by
  simpa using D.swap.lCoord_mul_shear Y hY

/-- A shear along the frame `l` by `Y` changes the coordinate along `l` by `Y` times the
coordinate along `k`. -/
@[simp]
theorem lCoord_mul_swap_shear :
    D.lCoord * ((D.swap.shear Y hY : GL n R) : Matrix n n R) = D.lCoord + Y * D.kCoord := by
  simpa using D.swap.kCoord_mul_shear Y hY

end OppositeShear

/-! ### The parabolic subgroup -/

/-- If an invertible `g` acts on the frame `k` by `a ∈ GL_p(R)`, that is `g k = k a`, then `g⁻¹`
acts on it by `a⁻¹`. -/
theorem inv_mul_k_of_mul_k {g : GL n R} {a : GL p R}
    (h : (g : Matrix n n R) * D.k = D.k * (a : Matrix p p R)) :
    ((g⁻¹ : GL n R) : Matrix n n R) * D.k = D.k * ((a⁻¹ : GL p R) : Matrix p p R) :=
  calc ((g⁻¹ : GL n R) : Matrix n n R) * D.k
      = ((g⁻¹ : GL n R) : Matrix n n R) * (D.k * (a : Matrix p p R)) *
          ((a⁻¹ : GL p R) : Matrix p p R) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = D.k * ((a⁻¹ : GL p R) : Matrix p p R) := by
        rw [← h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The **parabolic subgroup** of the splitting: the elements `g` of the unitary group of `A`
stabilizing the isotropic subspace spanned by the frame `k`, that is `g k = k a` for some
`a ∈ GL_p(R)`. For an empty core it is a Siegel parabolic subgroup. -/
def parabolic : Subgroup (unitaryGroupOf A) where
  carrier := {g | ∃ a : GL p R, ((g : GL n R) : Matrix n n R) * D.k = D.k * (a : Matrix p p R)}
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hb]
    rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro g ⟨a, ha⟩
    exact ⟨a⁻¹, by rw [Subgroup.coe_inv]; exact D.inv_mul_k_of_mul_k ha⟩

/-- Membership in the parabolic subgroup: `g k = k a` for some `a ∈ GL_p(R)`. -/
theorem mem_parabolic_iff {g : unitaryGroupOf A} :
    g ∈ D.parabolic ↔
      ∃ a : GL p R, ((g : GL n R) : Matrix n n R) * D.k = D.k * (a : Matrix p p R) :=
  Iff.rfl

/-- The Levi elements lie in the parabolic subgroup. -/
@[simp]
theorem levi_mem_parabolic (x : GL p R × unitaryGroupOf A₀) : D.levi x ∈ D.parabolic :=
  ⟨x.1, D.levi_mul_k x⟩

/-- The shears lie in the parabolic subgroup. -/
@[simp]
theorem shear_mem_parabolic (X : Matrix p p R) (hX : Xᴴ = -X) : D.shear X hX ∈ D.parabolic :=
  ⟨1, by simp⟩

/-- An invertible matrix `g` acting on the frame `k` by a matrix `a` (`g k = k a`) acts by a unit:
`kCoord g⁻¹ k` is a left inverse of `a`. -/
theorem isUnit_of_mul_k {g : GL n R} {a : Matrix p p R}
    (hk : (g : Matrix n n R) * D.k = D.k * a) : IsUnit a := by
  refine IsUnit.of_mul_eq_one_right (D.kCoord * ((g⁻¹ : GL n R) : Matrix n n R) * D.k) ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hk, ← Matrix.mul_assoc _ (g : Matrix n n R),
    Units.inv_mul, Matrix.one_mul, kCoord_mul_k]

section ParabolicAction

variable (g : unitaryGroupOf A) (t : GL p R)
  (hk : ((g : GL n R) : Matrix n n R) * D.k = D.k * (t : Matrix p p R))

include hk

/-- An element of the unitary group acting on the frame `k` by `t` acts on the coordinate along
`l` by `(t⁻¹)ᴴ`. -/
theorem lCoord_mul_of_mul_k :
    D.lCoord * ((g : GL n R) : Matrix n n R) = (t : Matrix p p R)⁻¹ᴴ * D.lCoord := by
  set G := ((g : GL n R) : Matrix n n R)
  -- `k = G k t⁻¹`, so `kᴴ A G = (t⁻¹)ᴴ (G k)ᴴ A G = (t⁻¹)ᴴ kᴴ A`.
  have hk' : D.k = G * D.k * (t : Matrix p p R)⁻¹ := by
    rw [hk, Matrix.mul_assoc, mul_nonsing_inv _ (isUnits_det_units t), Matrix.mul_one]
  calc D.lCoord * G = (G * D.k * (t : Matrix p p R)⁻¹)ᴴ * A * (G * 1) := by
        rw [← hk', lCoord_def, Matrix.mul_one]
    _ = (t : Matrix p p R)⁻¹ᴴ * ((G * D.k)ᴴ * A * (G * 1)) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (t : Matrix p p R)⁻¹ᴴ * D.lCoord := by
      rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := R)
          (mem_unitaryGroupOf_iff.mp g.property),
        Matrix.mul_one, conjTranspose_k_mul]

/-- An element of the unitary group acting on the frame `k` by `t` has inverse acting on the
coordinate along `l` by `tᴴ`: `lCoord g⁻¹ = tᴴ lCoord`. -/
theorem lCoord_mul_inv_of_mul_k :
    D.lCoord * (((g : GL n R)⁻¹ : GL n R) : Matrix n n R) = (t : Matrix p p R)ᴴ * D.lCoord := by
  -- `lCoord g⁻¹ = kᴴ A g⁻¹ = kᴴ gᴴ A = (g k)ᴴ A`.
  rw [lCoord_def, Matrix.mul_assoc, mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property,
    ← Matrix.mul_assoc, star_eq_conjTranspose, ← conjTranspose_mul, hk, conjTranspose_mul,
    Matrix.mul_assoc]

omit hk in
/-- **Conjugating a shear.** If `g` in the unitary group acts on the frame `k` by `a`, that is
`g k = k a`, then `g (1 + k X k* A) g⁻¹` is the shear by `a X a*`. -/
theorem mul_shear_of_mul_k {g : unitaryGroupOf A} {a : Matrix p p R}
    (hk : ((g : GL n R) : Matrix n n R) * D.k = D.k * a) {X : Matrix p p R} (hX : Xᴴ = -X) :
    g * D.shear X hX =
      D.shear (a * X * aᴴ) (by simp [conjTranspose_mul, hX, Matrix.mul_assoc]) * g := by
  obtain ⟨t, rfl⟩ := D.isUnit_of_mul_k hk
  refine unitaryGroupOf.ext ?_
  have hl := D.lCoord_mul_of_mul_k g t hk
  have ht (Y : Matrix p n R) : (t : Matrix p p R)ᴴ * ((t : Matrix p p R)⁻¹ᴴ * Y) = Y := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, nonsing_inv_mul _ (isUnits_det_units t),
      conjTranspose_one, Matrix.one_mul]
  simp only [Subgroup.coe_mul, Units.val_mul, val_shear, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, hk]
  simp only [Matrix.mul_assoc, hl, ht]

omit hk in
/-- A frame-preserving unitary element sends the core into the sum of the frame and the core. -/
theorem mul_ι_of_mul_k {a : Matrix p p R}
    (hframe : ((g : GL n R) : Matrix n n R) * D.k = D.k * a) :
    ((g : GL n R) : Matrix n n R) * D.ι =
      D.k * (D.kCoord * ((g : GL n R) : Matrix n n R) * D.ι) +
      D.ι * (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι) := by
  obtain ⟨t, rfl⟩ := D.isUnit_of_mul_k (g := g) hframe
  have hl : D.lCoord * (((g : GL n R) : Matrix n n R) * D.ι) = 0 := by
    rw [← Matrix.mul_assoc, D.lCoord_mul_of_mul_k g t hframe]
    simp [Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc, hl, Matrix.mul_zero, add_zero] using
    (D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul
      (((g : GL n R) : Matrix n n R) * D.ι)).symm

omit hk in
/-- The block on the core of an element of the unitary group that maps the span of `k` to itself
lies in the unitary group of `A₀`. -/
theorem core_mem_of_mul_k {a : Matrix p p R}
    (hframe : ((g : GL n R) : Matrix n n R) * D.k = D.k * a) :
    star (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι) * A₀ *
      (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι) = A₀ := by
  set G := ((g : GL n R) : Matrix n n R)
  have hGι := D.mul_ι_of_mul_k g hframe
  -- `G` preserves the Gram matrix `ιᴴ A ι = A₀` of the core.
  have h := conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := R)
    (mem_unitaryGroupOf_iff.mp g.property) D.ι D.ι
  rw [hGι, D.gram_ιι] at h
  generalize D.kCoord * G * D.ι = X at h
  generalize D.ιCoord * G * D.ι = Y at h ⊢
  rw [star_eq_conjTranspose]
  conv_rhs => rw [← h]
  simp [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

/-- **The determinant of an element of the parabolic subgroup**: if `g` in the unitary group of `A`
acts on the frame `k` by a unit `t` (`g k = k t`), then
`det g = det t · det (ιCoord g ι) · conj (det t⁻¹)`. -/
theorem det_eq_of_mul_k :
    ((g : GL n R) : Matrix n n R).det =
      (t : Matrix p p R).det * (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι).det *
        star ((t⁻¹ : GL p R) : Matrix p p R).det := by
  set G := ((g : GL n R) : Matrix n n R)
  -- The coordinates `(kCoord, ιCoord, lCoord)`, stacked as rows, invert the frames `(k, ι, l)`,
  -- stacked as columns.
  have hQP := D.fromRows_coord_mul_fromCols_frame
  have hPQ : fromCols D.k (fromCols D.ι D.l) * fromRows D.kCoord (fromRows D.ιCoord D.lCoord) =
      1 := by
    simp [fromCols_mul_fromRows, ← add_assoc, D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
  have hl : D.lCoord * G = (t : Matrix p p R)⁻¹ᴴ * D.lCoord := D.lCoord_mul_of_mul_k g t hk
  rw [← det_conj_of_mul_eq_one hQP hPQ, fromRows_mul D.kCoord (fromRows D.ιCoord D.lCoord) G,
    fromRows_mul D.ιCoord D.lCoord G, fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul,
    mul_fromCols]
  -- In the frames `(k, ι, l)` the matrix of `g` is block upper triangular with diagonal blocks
  -- `t`, `ιCoord g ι` and `(t⁻¹)ᴴ`.
  simp [Matrix.mul_assoc, hk, hl, mul_assoc]

end ParabolicAction

/-- An element `g` of the unitary group mapping the core `ι` to `ι g₀ + k B`, with `g₀` in the
unitary group of `A₀`, has inverse acting on the coordinate along the core by
`ιCoord g⁻¹ = g₀⁻¹ ιCoord + A₀⁻¹ Bᴴ lCoord`. -/
theorem ιCoord_mul_inv_of_mul_ι (g : unitaryGroupOf A) (g₀ : unitaryGroupOf A₀)
    (B : Matrix p n₀ R)
    (hι : ((g : GL n R) : Matrix n n R) * D.ι =
      D.ι * ((g₀ : GL n₀ R) : Matrix n₀ n₀ R) + D.k * B) :
    D.ιCoord * (((g : GL n R)⁻¹ : GL n R) : Matrix n n R) =
      (((g₀ : GL n₀ R)⁻¹ : GL n₀ R) : Matrix n₀ n₀ R) * D.ιCoord + A₀⁻¹ * Bᴴ * D.lCoord := by
  -- `g₀⁻¹ = A₀⁻¹ g₀ᴴ A₀`, as `g₀` preserves `A₀`.
  have h₀ : A₀⁻¹ * (((g₀ : GL n₀ R) : Matrix n₀ n₀ R)ᴴ * A₀) =
      (((g₀ : GL n₀ R)⁻¹ : GL n₀ R) : Matrix n₀ n₀ R) := by
    rw [← star_eq_conjTranspose, ← mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g₀.property,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det A₀).mp D.isUnit_core)]
  -- `ιCoord g⁻¹ = A₀⁻¹ (g ι)ᴴ A`, as `g` preserves `A`.
  rw [ιCoord_mul, Matrix.mul_assoc _ A, mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property,
    ← Matrix.mul_assoc D.ιᴴ, star_eq_conjTranspose, ← conjTranspose_mul, hι, ← h₀]
  simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, conjTranspose_ι_mul, conjTranspose_k_mul]

/-! ### The corner of a unipotent element -/

section Unipotent

variable [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

section Corner

omit [DecidableEq n] [DecidableEq p]

variable (j) in
/-- The corner `⅟2 (j⁻¹ (b + bᴴ) + cᴴ A₀ c)` of the unipotent element `n(c, b)`: its image of `l`
has component `-unipotentCorner j c b` along `k`. -/
private def unipotentCorner (c : Matrix n₀ p R) (b : Matrix p p R) : Matrix p p R :=
  ⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c)

/-- The corners transform under the Levi elements by congruence. -/
private theorem unipotentCorner_conj (a : Matrix p p R) (g₀ : unitaryGroupOf A₀)
    (c : Matrix n₀ p R) (b : Matrix p p R) :
    unipotentCorner (A₀ := A₀) j (((g₀ : GL n₀ R) : Matrix n₀ n₀ R) * c * aᴴ) (a * b * aᴴ) =
      a * unipotentCorner (A₀ := A₀) j c b * aᴴ := by
  simp only [unipotentCorner, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    unitaryGroupOf.conjTranspose_mul_mul_mul_cancel, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul]

omit [Fintype p] [DecidableEq n₀]
include hj

/-- The hermitian part of the corner is `cᴴ A₀ c / 2`, the condition for `n(c, b)` to preserve
the form. -/
private theorem unipotentCorner_add_conjTranspose (h₀ : A₀.IsHermitian)
    (c : Matrix n₀ p R) (b : Matrix p p R) :
    unipotentCorner (A₀ := A₀) j c b + (unipotentCorner (A₀ := A₀) j c b)ᴴ = cᴴ * A₀ * c := by
  -- The inverse of the skew-adjoint unit `j` is skew-adjoint: `star j⁻¹ = -j⁻¹`.
  have hj' : star (↑j⁻¹ : R) = -↑j⁻¹ :=
    skewAdjoint.mem_iff.mp (Units.inv_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hj))
  simp only [unipotentCorner, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, h₀.eq, star_invOf, star_ofNat, hj',
    Matrix.mul_assoc]
  rw [← smul_add, neg_smul, add_comm (bᴴ) b]
  rw [show ∀ x y : Matrix p p R, x + y + (-x + y) = (2 : R) • y by intro x y; module,
    smul_smul, invOf_mul_self, one_smul]

/-- The corners multiply as in a Heisenberg group. -/
private theorem unipotentCorner_add (h₀ : A₀.IsHermitian) (c c' : Matrix n₀ p R)
    (b b' : Matrix p p R) :
    unipotentCorner (A₀ := A₀) j c b + cᴴ * A₀ * c' + unipotentCorner (A₀ := A₀) j c' b' =
      unipotentCorner (A₀ := A₀) j (c + c') (b + (j : R) • (cᴴ * A₀ * c') + b') := by
  have hjj : (↑j⁻¹ : R) * j = 1 := Units.inv_mul j
  simp only [unipotentCorner, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, h₀.eq, hj, Matrix.add_mul, Matrix.mul_add, smul_add, neg_smul,
    smul_neg, smul_smul, hjj, one_smul, Matrix.mul_assoc]
  rw [← sub_eq_zero]
  have h2 : (⅟2 : R) + ⅟2 = 1 := invOf_two_add_invOf_two
  linear_combination (norm := module) -(h2 • (cᴴ * (A₀ * c') : Matrix p p R))

/-- **The corner of `n(c, j Z)` is `Z`** when `Z + Zᴴ = cᴴ A₀ c`: the term `j⁻¹ (j Z + (j Z)ᴴ)`
of the corner is `Z - Zᴴ`, as `star j = -j`. -/
private theorem unipotentCorner_smul {c : Matrix n₀ p R} {Z : Matrix p p R}
    (h : Z + Zᴴ = cᴴ * A₀ * c) : unipotentCorner (A₀ := A₀) j c ((j : R) • Z) = Z := by
  have hjj : (↑j⁻¹ : R) * j = 1 := Units.inv_mul j
  simp only [unipotentCorner, conjTranspose_smul, hj, ← h, neg_smul, smul_add, smul_neg,
    smul_smul, hjj, one_smul]
  have h2 : (⅟2 : R) + ⅟2 = 1 := invOf_two_add_invOf_two
  linear_combination (norm := module) h2 • Z

end Corner

/-! ### Unipotent elements -/

section UnipotentAction

variable (c : Matrix n₀ p R) (b : Matrix p p R)

variable (j) in
/-- The matrix of the unipotent element `n(c, b)`. -/
private def unipotentMatrix : Matrix n n R :=
  1 - D.ι * c * D.lCoord + D.k * (cᴴ * A₀) * D.ιCoord -
    D.k * unipotentCorner (A₀ := A₀) j c b * D.lCoord

private theorem unipotentMatrix_mul_k :
    D.unipotentMatrix j c b * D.k = D.k := by
  simp [unipotentMatrix, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

private theorem unipotentMatrix_mul_ι :
    D.unipotentMatrix j c b * D.ι = D.ι + D.k * (cᴴ * A₀) := by
  simp [unipotentMatrix, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

private theorem unipotentMatrix_mul_l :
    D.unipotentMatrix j c b * D.l = D.l - D.ι * c - D.k * unipotentCorner (A₀ := A₀) j c b := by
  simp [unipotentMatrix, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

include hj in
private theorem unipotentMatrix_mem :
    star (D.unipotentMatrix j c b) * A * D.unipotentMatrix j c b = A := by
  have h₀ : A₀ᴴ = A₀ := D.isHermitian_core.eq
  -- The hermitian part of the corner, the condition for the isotropy of the image of `l`.
  have hZ :
      (unipotentCorner (A₀ := A₀) j c b)ᴴ = cᴴ * (A₀ * c) - unipotentCorner (A₀ := A₀) j c b := by
    rw [← Matrix.mul_assoc, ← unipotentCorner_add_conjTranspose hj D.isHermitian_core c b,
      add_sub_cancel_left]
  rw [star_eq_conjTranspose]
  refine D.conjTranspose_mul_mul_eq_of_frames ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [unipotentMatrix_mul_k, unipotentMatrix_mul_ι, unipotentMatrix_mul_l, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h₀, hZ]

/-- The **unipotent element** `n(c, b)` of a splitting, for `c : Matrix n₀ p R` and
`b : Matrix p p R`: it fixes the frame `k`, sends the core `ι` to `ι + k cᴴ A₀` and the frame `l` to
`l - ι c - k ⅟2 (j⁻¹ (b + bᴴ) + cᴴ A₀ c)`. Here `j` is a unit with `star j = -j`. -/
def unipotent : unitaryGroupOf A :=
  unitaryGroupOf.ofMatrix D.isUnit (D.unipotentMatrix j c b) (D.unipotentMatrix_mem hj c b)

private theorem val_unipotent_eq_unipotentMatrix :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) = D.unipotentMatrix j c b :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The matrix of the unipotent element `n(c, b)`. -/
theorem val_unipotent :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) =
      1 - D.ι * c * D.lCoord + D.k * (cᴴ * A₀) * D.ιCoord -
        D.k * (⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c)) * D.lCoord := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix, unipotentCorner]

/-- The unipotent element `n(c, b)` fixes the frame `k`. -/
@[simp]
theorem unipotent_mul_k :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) * D.k = D.k := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_k]

/-- The unipotent element `n(c, b)` sends the core `ι` to `ι + k cᴴ A₀`. -/
@[simp]
theorem unipotent_mul_ι :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) * D.ι = D.ι + D.k * (cᴴ * A₀) := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_ι]

/-- The unipotent element `n(c, b)` sends the frame `l` to
`l - ι c - k ⅟2 (j⁻¹ (b + bᴴ) + cᴴ A₀ c)`. -/
@[simp]
theorem unipotent_mul_l :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) * D.l =
      D.l - D.ι * c - D.k * (⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c)) := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_l, unipotentCorner]

/-- The unipotent elements lie in the parabolic subgroup. -/
@[simp]
theorem unipotent_mem_parabolic : D.unipotent hj c b ∈ D.parabolic :=
  ⟨1, by simp⟩

end UnipotentAction

/-- **Unipotent elements with a prescribed corner.** If `Z + Zᴴ = cᴴ A₀ c`, the unipotent element
`n(c, j Z)` sends the frame `l` to `l - ι c - k Z`. -/
theorem unipotent_smul_mul_l {c : Matrix n₀ p R} {Z : Matrix p p R} (hZ : Z + Zᴴ = cᴴ * A₀ * c) :
    ((D.unipotent hj c ((j : R) • Z) : GL n R) : Matrix n n R) * D.l =
      D.l - D.ι * c - D.k * Z := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_l, unipotentCorner_smul hj hZ]

/-- **Only the hermitian part of `b` matters**: `n(c, b) = n(c', b')` exactly when `c = c'` and
`b + bᴴ = b' + b'ᴴ`. -/
theorem unipotent_eq_unipotent_iff {c c' : Matrix n₀ p R} {b b' : Matrix p p R} :
    D.unipotent hj c b = D.unipotent hj c' b' ↔ c = c' ∧ b + bᴴ = b' + b'ᴴ := by
  constructor
  · intro h
    have hl := congrArg (fun g : unitaryGroupOf A ↦ ((g : GL n R) : Matrix n n R) * D.l) h
    simp only [unipotent_mul_l] at hl
    have hc : c = c' := by
      simpa [Matrix.mul_sub] using congrArg (D.ιCoord * ·) hl
    subst hc
    -- Read off the `k`-coordinate of the image of `l` and cancel the two unit scalars.
    refine ⟨rfl, ?_⟩
    simpa only [Matrix.mul_sub, kCoord_mul_l, kCoord_mul_ι_mul, kCoord_mul_k_mul, zero_sub,
      neg_zero, neg_inj, add_left_inj, (isUnit_of_invertible (⅟(2 : R))).smul_left_cancel,
      (j⁻¹).isUnit.smul_left_cancel] using congrArg (D.kCoord * ·) hl
  · rintro ⟨rfl, h⟩
    refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;> simp [h]

/-- The unipotent element `n(0, 0)` is the identity. -/
@[simp]
theorem unipotent_zero_zero : D.unipotent hj 0 0 = 1 :=
  unitaryGroupOf.ext (D.ext_mul (by simp) (by simp) (by simp))

/-! ### The laws of the unipotent and Levi elements -/

/-- **The group law of the unipotent elements**:
`n(c, b) n(c', b') = n(c + c', b + j cᴴ A₀ c' + b')`. -/
theorem unipotent_mul_unipotent (c c' : Matrix n₀ p R) (b b' : Matrix p p R) :
    D.unipotent hj c b * D.unipotent hj c' b' =
      D.unipotent hj (c + c') (b + (j : R) • (cᴴ * A₀ * c') + b') := by
  refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;>
    simp only [Subgroup.coe_mul, Units.val_mul, val_unipotent_eq_unipotentMatrix, Matrix.mul_assoc,
      unipotentMatrix_mul_k, unipotentMatrix_mul_ι, unipotentMatrix_mul_l, Matrix.mul_add,
      Matrix.mul_sub]
  · simp only [← Matrix.mul_assoc, unipotentMatrix_mul_k, conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add]
    abel
  · simp only [← Matrix.mul_assoc, unipotentMatrix_mul_k, unipotentMatrix_mul_ι]
    rw [← unipotentCorner_add hj D.isHermitian_core]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel

/-- The inverse of the unipotent element `n(c, b)` is `n(-c, -b)`. -/
theorem unipotent_inv (c : Matrix n₀ p R) (b : Matrix p p R) :
    (D.unipotent hj c b)⁻¹ = D.unipotent hj (-c) (-b) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [unipotent_mul_unipotent, ← D.unipotent_zero_zero hj, unipotent_eq_unipotent_iff]
  have h₀ : A₀ᴴ = A₀ := D.isHermitian_core.eq
  refine ⟨add_neg_cancel c, ?_⟩
  simp [conjTranspose_smul, hj, h₀, Matrix.mul_assoc]

/-- When `2` is invertible, the shear by a skew-hermitian `X` is the unipotent element
`n(0, -j X)`. -/
theorem shear_eq_unipotent {X : Matrix p p R} (hX : Xᴴ = -X) :
    D.shear X hX = D.unipotent hj 0 (-((j : R) • X)) := by
  refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_)
  · simp
  · simp
  · rw [shear_mul_l, ← smul_neg, unipotent_smul_mul_l _ _ (by simp [hX])]
    simp

open scoped commutatorElement in
/-- The commutator of two unipotents of a splitting is a shear along its isotropic frame.
The shear parameter depends only on the two core displacements, not on their corners. -/
theorem commutatorElement_unipotent (c d : Matrix n₀ p R) (b e : Matrix p p R) :
    ⁅D.unipotent hj c b, D.unipotent hj d e⁆ =
      D.shear (dᴴ * A₀ * c - cᴴ * A₀ * d) (by
        simp [conjTranspose_mul, D.isHermitian_core.eq, Matrix.mul_assoc, neg_sub]) := by
  rw [commutatorElement_def, mul_assoc (_ * _) _ _, ← _root_.mul_inv_rev,
    mul_inv_eq_iff_eq_mul, D.shear_eq_unipotent hj]
  simp only [unipotent_mul_unipotent, zero_add, add_zero, conjTranspose_zero,
    Matrix.zero_mul, smul_zero, unipotent_eq_unipotent_iff]
  refine ⟨add_comm c d, ?_⟩
  apply congrArg (fun X : Matrix p p R ↦ X + Xᴴ)
  rw [smul_sub, neg_sub]
  abel

variable {q n₁ n₂ : Type*} [Fintype q] [DecidableEq q] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂] {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} in
/-- **Shears along a frame with two blocks.** Let `u` be columns of the core of `D`, and let `D₁`
and `C` be splittings with frames `ι u` and `(ι u, k)`. The shear of `C` by the skew-hermitian
matrix with blocks `x`, `-b`, `b*`, `y` is the product of the shear of `D` by `y`, the unipotent
element `n(u b, 0)` of `D` and the shear of `D₁` by `x`. -/
theorem shear_fromBlocks {u : Matrix n₀ q R} {D₁ : IsotropicSplitting A A₁ q}
    {C : IsotropicSplitting A A₂ (q ⊕ p)} (h₁ : D₁.k = D.ι * u)
    (hC : C.k = fromCols (D.ι * u) D.k) {x : Matrix q q R} (hx : xᴴ = -x) (b : Matrix q p R)
    {y : Matrix p p R} (hy : yᴴ = -y) :
    C.shear (fromBlocks x (-b) bᴴ y) (by simp [fromBlocks_conjTranspose, fromBlocks_neg, hx, hy]) =
      D.shear y hy * D.unipotent hj (u * b) 0 * D₁.shear x hx := by
  have hu : uᴴ * (A₀ * u) = 0 := by
    simpa only [Matrix.mul_assoc] using D.conjTranspose_mul_core_mul_eq_zero_of_k_eq h₁
  have hu' (Y : Matrix q n R) : uᴴ * (A₀ * (u * Y)) = 0 := by
    simpa [Matrix.mul_assoc] using congrArg (· * Y) hu
  have hub : uᴴ * (A₀ * (u * b)) = 0 := by
    simpa [Matrix.mul_assoc] using congrArg (· * b) hu
  have hl₁ : D₁.lCoord = uᴴ * (A₀ * D.ιCoord) := by
    rw [lCoord_def, h₁, conjTranspose_mul, Matrix.mul_assoc, conjTranspose_ι_mul]
  have hlC : C.lCoord = fromRows (uᴴ * (A₀ * D.ιCoord)) D.lCoord := by
    rw [lCoord_def, hC, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
      conjTranspose_mul, Matrix.mul_assoc, conjTranspose_ι_mul, conjTranspose_k_mul]
  refine unitaryGroupOf.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, val_shear, val_unipotent, h₁, hC, hl₁, hlC,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, conjTranspose_mul, conjTranspose_zero, add_zero,
    smul_zero, Matrix.zero_mul, Matrix.mul_assoc, hu', hub, Matrix.mul_zero, sub_zero,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    lCoord_mul_k_mul, lCoord_mul_ι_mul, ιCoord_mul_ι_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  abel

variable {q n₁ : Type*} [Fintype q] [DecidableEq q] [Fintype n₁] [DecidableEq n₁]
  {A₁ : Matrix n₁ n₁ R} in
/-- If `ι u` is the frame of a splitting `D₁` of the same form, then the unipotent element `n(c, b)`
of `D₁` acts on the frame `(ι u, k)` by a block unipotent matrix: it fixes `ι u` and sends `k` to
`k + ι u (cᴴ A₁ ιCoord k)`, with the coordinate `ιCoord` of `D₁`. -/
theorem unipotent_mul_fromCols_of_k_eq {u : Matrix n₀ q R} {D₁ : IsotropicSplitting A A₁ q}
    (h : D₁.k = D.ι * u) (c : Matrix n₁ q R) (b : Matrix q q R) :
    ((D₁.unipotent hj c b : GL n R) : Matrix n n R) * fromCols (D.ι * u) D.k =
      fromCols (D.ι * u) D.k * fromBlocks 1 (cᴴ * A₁ * (D₁.ιCoord * D.k)) 0 1 := by
  have hl := D.lCoord_mul_k_of_k_eq h
  rw [← h, mul_fromCols, unipotent_mul_k, fromCols_mul_fromBlocks]
  congr 1
  · simp
  · simp [val_unipotent, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hl, add_comm]

/-- **The Levi elements normalize the unipotent elements**:
`m(a, g₀) n(c, b) = n(g₀ c aᴴ, a b aᴴ) m(a, g₀)`. -/
theorem levi_mul_unipotent (x : GL p R × unitaryGroupOf A₀) (c : Matrix n₀ p R)
    (b : Matrix p p R) :
    D.levi x * D.unipotent hj c b =
      D.unipotent hj (((x.2 : GL n₀ R) : Matrix n₀ n₀ R) * c * (x.1 : Matrix p p R)ᴴ)
          ((x.1 : Matrix p p R) * b * (x.1 : Matrix p p R)ᴴ) * D.levi x := by
  refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;>
    simp only [Subgroup.coe_mul, Units.val_mul, val_unipotent_eq_unipotentMatrix,
      val_levi_eq_leviMatrix, Matrix.mul_assoc, unipotentMatrix_mul_k, unipotentMatrix_mul_ι,
      unipotentMatrix_mul_l, leviMatrix_mul_k, leviMatrix_mul_ι, leviMatrix_mul_l, Matrix.mul_add,
      Matrix.mul_sub] <;>
    simp only [← Matrix.mul_assoc, unipotentMatrix_mul_k, unipotentMatrix_mul_ι,
      unipotentMatrix_mul_l, leviMatrix_mul_k, leviMatrix_mul_ι]
  · simp only [Matrix.add_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      unitaryGroupOf.conjTranspose_mul_mul_cancel]
  · have ha : (x.1 : Matrix p p R)ᴴ * (x.1 : Matrix p p R)⁻¹ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul _ (isUnits_det_units x.1), conjTranspose_one]
    rw [unipotentCorner_conj]
    simp only [Matrix.sub_mul, Matrix.mul_assoc, ha, Matrix.mul_one]

/-- **Conjugation of a unipotent element by a Levi element**:
`m(a, g₀) n(c, b) m(a, g₀)⁻¹ = n(g₀ c aᴴ, a b aᴴ)`. -/
theorem levi_mul_unipotent_mul_inv_levi (x : GL p R × unitaryGroupOf A₀) (c : Matrix n₀ p R)
    (b : Matrix p p R) :
    D.levi x * D.unipotent hj c b * (D.levi x)⁻¹ =
      D.unipotent hj (((x.2 : GL n₀ R) : Matrix n₀ n₀ R) * c * (x.1 : Matrix p p R)ᴴ)
        ((x.1 : Matrix p p R) * b * (x.1 : Matrix p p R)ᴴ) := by
  rw [levi_mul_unipotent, mul_inv_cancel_right]

/-! ### The Levi decomposition -/

/-- **The unipotent elements form the unipotent radical of the parabolic**: an element `g` of the
unitary group of `A` is a unipotent element `n(c, b)` exactly when it fixes the frame `k` pointwise
and has core block `ιCoord g ι = 1`. -/
theorem exists_eq_unipotent_iff (g : unitaryGroupOf A) :
    (∃ (c : Matrix n₀ p R) (b : Matrix p p R), g = D.unipotent hj c b) ↔
      ((g : GL n R) : Matrix n n R) * D.k = D.k ∧
        D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι = 1 := by
  constructor
  · rintro ⟨c, b, rfl⟩
    refine ⟨D.unipotent_mul_k hj c b, ?_⟩
    rw [Matrix.mul_assoc, unipotent_mul_ι]
    simp [Matrix.mul_add]
  rintro ⟨hk, hι⟩
  set G := ((g : GL n R) : Matrix n n R)
  have hk' : G * D.k = D.k * ((1 : GL p R) : Matrix p p R) := by simpa using hk
  have hlG : D.lCoord * G = D.lCoord := by simpa using D.lCoord_mul_of_mul_k g 1 hk'
  have hGι : G * D.ι = D.k * (D.kCoord * G * D.ι) + D.ι := by
    rw [D.mul_ι_of_mul_k g hk', hι, Matrix.mul_one]
  have hGl : G * D.l = D.k * (D.kCoord * G * D.l) + D.ι * (D.ιCoord * G * D.l) + D.l := by
    conv_lhs => rw [← D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul G, hlG]
    simp [Matrix.add_mul, Matrix.mul_assoc]
  -- `G` preserves the pairings of `l` with `ι` and with itself.
  have hg := mem_unitaryGroupOf_iff.mp g.property
  have h1 := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.l D.ι
  have h2 := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.l D.l
  -- Name the blocks of `G` that occur.
  generalize D.kCoord * G * D.ι = Xι at hGι
  generalize D.kCoord * G * D.l = Xl at hGl
  generalize D.ιCoord * G * D.l = Yl at hGl
  rw [hGι, hGl] at h1
  rw [hGl] at h2
  have hXι : Xι + Ylᴴ * A₀ = 0 := by
    simpa [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] using h1
  have hXl : Xl + Ylᴴ * (A₀ * Yl) + Xlᴴ = 0 := by
    simpa [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] using h2
  -- The corner of `n(-Yl, j (-Xl))` is `-Xl`.
  have hZ : -Xl + (-Xl)ᴴ = (-Yl)ᴴ * A₀ * -Yl := by
    simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← sub_eq_zero, ← neg_eq_zero, ← hXl]
    abel
  refine ⟨-Yl, (j : R) • -Xl, unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_)⟩
  · rw [hk, unipotent_mul_k]
  · rw [hGι, unipotent_mul_ι, eq_neg_of_add_eq_zero_left hXι]
    simp [add_comm]
  · rw [hGl, unipotent_smul_mul_l _ _ hZ]
    simp only [Matrix.mul_neg, sub_neg_eq_add]
    abel

/-- **The unipotent elements, on vectors**: an element `g` of the unitary group of `A` is a
unipotent element `n(c, b)` exactly when it fixes every vector `k v` and moves every core vector
`ι w` by a vector `k b`. -/
theorem exists_eq_unipotent_iff_mulVec (g : unitaryGroupOf A) :
    (∃ (c : Matrix n₀ p R) (b : Matrix p p R), g = D.unipotent hj c b) ↔
      (∀ v, ((g : GL n R) : Matrix n n R) *ᵥ (D.k *ᵥ v) = D.k *ᵥ v) ∧
        ∀ w, ∃ b, ((g : GL n R) : Matrix n n R) *ᵥ (D.ι *ᵥ w) = D.ι *ᵥ w + D.k *ᵥ b := by
  refine ⟨?_, fun ⟨hk, hι⟩ ↦ (D.exists_eq_unipotent_iff hj g).2 ⟨?_, ?_⟩⟩
  · rintro ⟨c, b, rfl⟩
    refine ⟨fun v ↦ by rw [mulVec_mulVec, unipotent_mul_k], fun w ↦ ⟨(cᴴ * A₀) *ᵥ w, ?_⟩⟩
    rw [mulVec_mulVec, unipotent_mul_ι, add_mulVec, mulVec_mulVec]
  · exact mulVec_injective (funext fun v ↦ by rw [← mulVec_mulVec, hk])
  · refine mulVec_injective (funext fun w ↦ ?_)
    obtain ⟨b, hb⟩ := hι w
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb]
    simp [mulVec_add, mulVec_mulVec, ιCoord_mul_ι, ιCoord_mul_k]

/-- **The Levi decomposition**: an element `g` of the unitary group of `A` that acts on the frame
`k` by a matrix `a` (`g k = k a`) is a product `n(c, b) m(a, g₀)` of a unipotent element and a Levi
element, where `g₀ = ιCoord g ι` is the block of `g` on the core. -/
theorem exists_eq_unipotent_mul_levi (g : unitaryGroupOf A) {a : Matrix p p R}
    (hk : ((g : GL n R) : Matrix n n R) * D.k = D.k * a) :
    ∃ (c : Matrix n₀ p R) (b : Matrix p p R) (x : GL p R × unitaryGroupOf A₀),
      g = D.unipotent hj c b * D.levi x ∧ (x.1 : Matrix p p R) = a ∧
        ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) = D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι := by
  set G := ((g : GL n R) : Matrix n n R)
  obtain ⟨t, rfl⟩ := D.isUnit_of_mul_k (g := g) hk
  let g₀ : unitaryGroupOf A₀ :=
    unitaryGroupOf.ofMatrix D.isUnit_core _ (D.core_mem_of_mul_k g hk)
  have hg₀ : ((g₀ : GL n₀ R) : Matrix n₀ n₀ R) = D.ιCoord * G * D.ι :=
    unitaryGroupOf.val_ofMatrix _ _ _
  -- `g m(t, g₀)⁻¹` fixes `k` and has core block `1`, so it is a unipotent element.
  obtain ⟨c, b, hcb⟩ := (D.exists_eq_unipotent_iff hj (g * (D.levi (t, g₀))⁻¹)).mpr <| by
    rw [← map_inv]
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, levi_mul_k, levi_mul_ι,
      Prod.fst_inv, Prod.snd_inv, Subgroup.coe_inv]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mul_assoc, hk, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    · rw [← Matrix.mul_assoc D.ιCoord G, ← Matrix.mul_assoc, ← hg₀, Units.mul_inv]
  exact ⟨c, b, (t, g₀), mul_inv_eq_iff_eq_mul.mp hcb, rfl, hg₀⟩

/-- **The Levi decomposition of the parabolic subgroup**: its elements are exactly the products
`n(c, b) m(x)` of a unipotent element and a Levi element. -/
theorem mem_parabolic_iff_exists_unipotent_mul_levi {g : unitaryGroupOf A} :
    g ∈ D.parabolic ↔
      ∃ (c : Matrix n₀ p R) (b : Matrix p p R) (x : GL p R × unitaryGroupOf A₀),
        g = D.unipotent hj c b * D.levi x := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, b, x, hg, -⟩ := D.exists_eq_unipotent_mul_levi hj g ha
    exact ⟨c, b, x, hg⟩
  · rintro ⟨c, b, x, rfl⟩
    exact mul_mem (D.unipotent_mem_parabolic hj c b) (D.levi_mem_parabolic x)

end Unipotent

/-! ### Determinants of Levi and unipotent elements -/

section Determinant

/-- **The determinant of a Levi element**: `det m(a, g₀) = det a · det g₀ · conj (det a⁻¹)`. -/
theorem det_levi (x : GL p R × unitaryGroupOf A₀) :
    ((D.levi x : GL n R) : Matrix n n R).det = (x.1 : Matrix p p R).det *
      ((x.2 : GL n₀ R) : Matrix n₀ n₀ R).det * star ((x.1⁻¹ : GL p R) : Matrix p p R).det := by
  rw [D.det_eq_of_mul_k _ x.1 (D.levi_mul_k x), Matrix.mul_assoc, levi_mul_ι, ← Matrix.mul_assoc,
    ιCoord_mul_ι, Matrix.one_mul]

variable [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- **The unipotent elements have determinant one**: `det n(c, b) = 1`. -/
@[simp]
theorem det_unipotent (c : Matrix n₀ p R) (b : Matrix p p R) :
    ((D.unipotent hj c b : GL n R) : Matrix n n R).det = 1 := by
  rw [D.det_eq_of_mul_k _ 1 (by rw [unipotent_mul_k, Units.val_one, Matrix.mul_one]),
    Matrix.mul_assoc, unipotent_mul_ι]
  simp [Matrix.mul_add, ιCoord_mul_ι, ← Matrix.mul_assoc, ιCoord_mul_k]

end Determinant

end IsotropicSplitting

end TauCeti
