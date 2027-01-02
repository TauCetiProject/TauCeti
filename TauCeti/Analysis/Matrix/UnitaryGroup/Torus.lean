/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.Normal
public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Algebra.Group.Subgroup.Centralizer
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The diagonal torus of the unitary group

The diagonal unitary matrices form a subgroup `TauCeti.unitaryTorus n` of the unitary group
`U(n) = Matrix.unitaryGroup n ℂ`. A diagonal matrix is unitary exactly when its diagonal entries
have modulus one (`Matrix.diagonal_mem_unitary`, `Pi.mem_unitary_iff`), so this subgroup is the
image of the injective homomorphism `TauCeti.unitaryTorusHom n : (n → Circle) →* U(n)`,
`z ↦ diag (z₁, …, zₙ)`: a product of `card n` circles.

The main result is that **every element of `U(n)` is conjugate into this torus**
(`TauCeti.exists_conj_mem_unitaryTorus`). A unitary matrix is normal, so by the spectral theorem
for normal matrices (`Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal`) it is diagonalized
by a unitary change of basis, and the resulting diagonal matrix is again unitary. Read through the
parametrization, every unitary matrix is conjugate in `U(n)` to `diag (z₁, …, zₙ)` for some points
`zᵢ` of the circle, namely its eigenvalues (`TauCeti.exists_isConj_unitaryTorusHom`).

The diagonal torus is commutative and is its own centralizer in `U(n)`
(`TauCeti.centralizer_unitaryTorus`): a unitary matrix commuting with every diagonal unitary
matrix is diagonal. Hence it is a maximal commutative subgroup of `U(n)`
(`TauCeti.eq_unitaryTorus_of_isMulCommutative`), and in particular a maximal torus. Together with
the conjugacy result this is the `U(n)` case of the theorem that a compact connected Lie group is
the union of the conjugates of a maximal torus; for `SU(2)` the same statement is
`TauCeti.SU2.exists_conj_mem_torus`. The Weyl group of this torus is computed in
`TauCeti.Analysis.Matrix.UnitaryGroup.Weyl`.

## Main definitions

* `TauCeti.unitaryTorusHom`: the homomorphism `(n → Circle) →* U(n)` onto the diagonal matrices.
* `TauCeti.unitaryTorus`: the diagonal torus of `U(n)`, its range.
* `Matrix.UnitaryGroup.detCircleEquivOfUnique`: for a one-element index type, the determinant is
  an isomorphism of topological groups `U(1) ≃ₜ* Circle`, whose inverse is
  `TauCeti.unitaryTorusHom`, sending `z` to the `1 × 1` matrix `(z)`.

## Main results

* `TauCeti.mem_unitaryTorus_iff`: the diagonal torus consists of the diagonal unitary matrices.
* `TauCeti.comap_toUnits_upperTriangularGroup_eq_unitaryTorus`: the diagonal torus consists of the
  upper triangular unitary matrices.
* `TauCeti.instCompactSpaceUnitaryTorus`: the diagonal torus is compact.
* `TauCeti.centralizer_unitaryTorus`: the diagonal torus is its own centralizer.
* `TauCeti.eq_unitaryTorus_of_isMulCommutative`: the diagonal torus is a maximal commutative
  subgroup of `U(n)`.
* `TauCeti.exists_conj_mem_unitaryTorus`: every element of `U(n)` is conjugate into the diagonal
  torus.
* `TauCeti.exists_isConj_unitaryTorusHom`: every element of `U(n)` is conjugate to
  `diag (z₁, …, zₙ)` for some points `zᵢ` of the circle.
* `Matrix.UnitaryGroup.isSquare`: every element of `U(n)` is a square.
* `Matrix.UnitaryGroup.isConj_iff_charpoly_eq`: two elements of `U(n)` are conjugate in `U(n)`
  exactly when they have the same characteristic polynomial.
* `Matrix.UnitaryGroup.exists_conj_eq_of_charpoly_eq`: two continuous homomorphisms `U(1) → U(n)`
  with the same characteristic polynomials pointwise are conjugate by one unitary matrix.
* `Matrix.UnitaryGroup.detCircle_unitaryTorusHom`: the determinant of `diag (z₁, …, zₙ)` is
  `∏ i, zᵢ`.
* `Matrix.UnitaryGroup.detCircle_surjective`: for a nonempty index type the determinant of `U(n)`
  is onto the circle, already on the diagonal matrices `diag (1, …, ζ, …, 1)`.

## References

* T. Bröcker, T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter IV, §1.
-/

public section

namespace TauCeti

open Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The homomorphism `(n → Circle) →* U(n)` sending `z` to the diagonal matrix with diagonal
entries `z i`. Its range is the diagonal torus `TauCeti.unitaryTorus n`. -/
noncomputable def unitaryTorusHom : (n → Circle) →* unitaryGroup n ℂ where
  toFun z := ⟨diagonal fun i => (z i : ℂ),
    diagonal_mem_unitary.mpr <| Pi.mem_unitary_iff.mpr fun i => (z i).coe_mem_unitary⟩
  map_one' := Subtype.ext <| by simp
  map_mul' z w := Subtype.ext <| by simp [diagonal_mul_diagonal]

variable {n}

/-- As a matrix, `TauCeti.unitaryTorusHom n z` is the diagonal matrix with diagonal entries
`z i`. -/
@[simp]
theorem coe_unitaryTorusHom (z : n → Circle) :
    (unitaryTorusHom n z : Matrix n n ℂ) = diagonal fun i => (z i : ℂ) :=
  (rfl)

/-- The diagonal unitary matrix with all diagonal entries equal to `a` is the scalar matrix
`a • 1`, so it lies in the centre of `U(n)`. -/
theorem coe_unitaryTorusHom_const (a : Circle) :
    (unitaryTorusHom n (fun _ ↦ a) : Matrix n n ℂ) = (a : ℂ) • 1 := by
  rw [coe_unitaryTorusHom, smul_one_eq_diagonal]

/-- As an invertible matrix, the diagonal unitary matrix with entries `z i` is the diagonal element
of the general linear group with the entries `z i` viewed as units of `ℂ`. -/
@[simp]
theorem toUnits_unitaryTorusHom (z : n → Circle) :
    Unitary.toUnits (unitaryTorusHom n z) = GeneralLinearGroup.diagonal fun i =>
        Circle.toUnits (z i) :=
  Units.ext <| by simp

/-- The parametrization `TauCeti.unitaryTorusHom n` of the diagonal torus by `card n` circles is
injective: distinct tuples of circle points give distinct diagonal matrices. -/
theorem unitaryTorusHom_injective : Function.Injective (unitaryTorusHom n) := fun z w h => by
  funext i
  have := congr_fun₂ (congrArg Subtype.val h) i i
  simpa only [coe_unitaryTorusHom, diagonal_apply_eq, Circle.coe_inj] using this

/-- The diagonal parametrization of the unitary torus is continuous. -/
@[fun_prop]
theorem continuous_unitaryTorusHom : Continuous (unitaryTorusHom n) := by
  apply continuous_induced_rng.2
  simp only [Function.comp_def, coe_unitaryTorusHom]
  fun_prop

variable (n) in
/-- The **diagonal torus** of the unitary group `U(n)`: the subgroup of diagonal unitary matrices,
the image of `(n → Circle)` under `TauCeti.unitaryTorusHom n`. -/
noncomputable def unitaryTorus : Subgroup (unitaryGroup n ℂ) :=
  (unitaryTorusHom n).range

/-- An element of `U(n)` lies in the diagonal torus exactly when it is `TauCeti.unitaryTorusHom n z`
for some tuple `z` of circle points. -/
theorem mem_unitaryTorus_iff_exists_unitaryTorusHom {g : unitaryGroup n ℂ} :
    g ∈ unitaryTorus n ↔ ∃ z : n → Circle, unitaryTorusHom n z = g :=
  MonoidHom.mem_range

/-- The diagonal matrix `TauCeti.unitaryTorusHom n z` lies in the diagonal torus. -/
theorem unitaryTorusHom_mem_unitaryTorus (z : n → Circle) :
    unitaryTorusHom n z ∈ unitaryTorus n :=
  ⟨z, rfl⟩

/-- The diagonal torus of `U(n)` consists of exactly the unitary matrices that are diagonal. -/
theorem mem_unitaryTorus_iff {g : unitaryGroup n ℂ} :
    g ∈ unitaryTorus n ↔ (g : Matrix n n ℂ).IsDiag := by
  refine ⟨fun ⟨z, hz⟩ => hz ▸ isDiag_diagonal _, fun hg => ?_⟩
  -- The diagonal entries of a diagonal unitary matrix are unitary, so lie on the circle.
  have hunit :=
    Pi.mem_unitary_iff.mp <| diagonal_mem_unitary.mp (hg.diagonal_diag.symm ▸ g.property)
  refine ⟨fun i => ⟨(g : Matrix n n ℂ) i i,
    mem_sphere_zero_iff_norm.mpr (CStarRing.norm_of_mem_unitary (hunit i))⟩, Subtype.ext ?_⟩
  exact hg.diagonal_diag

/-- **The unitary upper triangular matrices are the diagonal torus** of `U(n)`: a unitary matrix
is upper triangular exactly when it is diagonal. Here `TauCeti.upperTriangularGroup` is taken with
respect to a linear order on the index type. -/
theorem comap_toUnits_upperTriangularGroup_eq_unitaryTorus (ι : Type*) [Fintype ι]
    [LinearOrder ι] : (upperTriangularGroup ι ℂ).comap Unitary.toUnits = unitaryTorus ι := by
  ext U
  rw [mem_comap_toUnits_upperTriangularGroup_iff, mem_unitaryTorus_iff]

/-- The diagonal torus of `U(n)` is compact, as the continuous image of a product of circles. -/
instance instCompactSpaceUnitaryTorus : CompactSpace (unitaryTorus n) :=
  isCompact_iff_compactSpace.1
    (MonoidHom.coe_range (unitaryTorusHom n) ▸ isCompact_range continuous_unitaryTorusHom)

/-- The diagonal torus of `U(n)` is commutative: diagonal matrices commute. -/
instance : IsMulCommutative (unitaryTorus n) :=
  Subgroup.range_isMulCommutative _

/-- **A matrix commuting with every diagonal unitary matrix is diagonal.** It suffices to test
against `diag(1, …, -1, …, 1)`, with `-1` in a single position. -/
theorem isDiag_of_forall_commute_unitaryTorusHom {M : Matrix n n ℂ}
    (h : ∀ z, (unitaryTorusHom n z : Matrix n n ℂ) * M = M * unitaryTorusHom n z) : M.IsDiag :=
  fun i j hij => by
    let z : n → Circle := Pi.mulSingle i (Circle.exp Real.pi)
    have hcomm : Commute (diagonal fun k => (z k : ℂ)) M := by
      rw [← coe_unitaryTorusHom]
      exact h z
    exact apply_eq_zero_of_commute_diagonal hcomm fun h => Circle.exp_pi_ne_one <| by
      simpa [z, Pi.mulSingle_eq_of_ne hij.symm] using Circle.coe_inj.mp h

/-- **The diagonal torus of `U(n)` is its own centralizer**: a unitary matrix commuting with every
diagonal unitary matrix is diagonal. -/
theorem centralizer_unitaryTorus :
    Subgroup.centralizer (unitaryTorus n : Set (unitaryGroup n ℂ)) = unitaryTorus n :=
  le_antisymm (fun _ hg => mem_unitaryTorus_iff.mpr <| isDiag_of_forall_commute_unitaryTorusHom
      fun z => congrArg Subtype.val
        (Subgroup.mem_centralizer_iff.mp hg _ (unitaryTorusHom_mem_unitaryTorus z)))
    (Subgroup.le_centralizer _)

/-- **The diagonal torus is a maximal commutative subgroup of `U(n)`**: a commutative subgroup
containing it is equal to it. In particular the diagonal torus is a maximal torus of `U(n)`. -/
theorem eq_unitaryTorus_of_isMulCommutative {H : Subgroup (unitaryGroup n ℂ)} [IsMulCommutative H]
    (hH : unitaryTorus n ≤ H) : H = unitaryTorus n :=
  Subgroup.eq_of_centralizer_eq_self_of_le_of_isMulCommutative centralizer_unitaryTorus hH

/-- **Every element of `U(n)` is conjugate into the diagonal torus.** A unitary matrix is normal,
so a unitary change of basis diagonalizes it. -/
theorem exists_conj_mem_unitaryTorus (g : unitaryGroup n ℂ) :
    ∃ u : unitaryGroup n ℂ, u * g * u⁻¹ ∈ unitaryTorus n := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (g : Matrix n n ℂ)
  refine ⟨(⟨U, hU⟩ : unitaryGroup n ℂ)⁻¹, mem_unitaryTorus_iff.mpr ?_⟩
  -- Inversion in `U(n)` is `star`, which commutes with the coercion to matrices.
  have hcoe : (((⟨U, hU⟩ : unitaryGroup n ℂ)⁻¹ * g * ((⟨U, hU⟩ : unitaryGroup n ℂ)⁻¹)⁻¹ :
      unitaryGroup n ℂ) : Matrix n n ℂ) = star U * g * U := by
    rw [inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  rw [hcoe, hd]
  exact isDiag_diagonal d

/-- Every element of `U(n)` is conjugate to `diag (z₁, …, zₙ)` for some points `zᵢ` of the circle:
`TauCeti.exists_conj_mem_unitaryTorus` read through the parametrization
`TauCeti.unitaryTorusHom` of the diagonal torus. -/
theorem exists_isConj_unitaryTorusHom (g : unitaryGroup n ℂ) :
    ∃ z : n → Circle, IsConj g (unitaryTorusHom n z) := by
  obtain ⟨u, hu⟩ := exists_conj_mem_unitaryTorus g
  obtain ⟨z, hz⟩ := mem_unitaryTorus_iff_exists_unitaryTorusHom.mp hu
  exact ⟨z, isConj_iff.mpr ⟨u, hz.symm⟩⟩

end TauCeti

namespace Matrix.UnitaryGroup

open TauCeti

section isSquare

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Every element of `U(n)` is a square**: conjugate it into the diagonal torus and take a square
root on the circle of each diagonal entry. -/
theorem isSquare (g : unitaryGroup n ℂ) : IsSquare g := by
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom g
  obtain ⟨c, rfl⟩ := isConj_iff.mp hz.symm
  choose y hy using fun i => Circle.isSquare (z i)
  exact (IsSquare.map (unitaryTorusHom n) ⟨y, funext hy⟩).map (MulAut.conj c)

end isSquare

section charpoly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Permuting the diagonal entries of a diagonal unitary matrix gives a conjugate matrix:
`Matrix.permutationUnitary σ`, the permutation matrix of `σ⁻¹`, conjugates `diag (z ∘ σ)` to
`diag z`. -/
theorem isConj_unitaryTorusHom_comp_perm (z : n → Circle) (σ : Equiv.Perm n) :
    IsConj (unitaryTorusHom n (z ∘ σ)) (unitaryTorusHom n z) := by
  refine isConj_iff.2 ⟨permutationUnitary σ, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
  simp only [Submonoid.coe_mul, coe_permutationUnitary, coe_unitaryTorusHom]
  rw [diagonal_mul_permMatrix, Equiv.Perm.inv_def, Equiv.symm_symm]
  rfl

/-- **Conjugacy in `U(n)` is detected by the characteristic polynomial.** Two unitary matrices are
conjugate by a unitary matrix exactly when they have the same characteristic polynomial.

This is the `U(n)` analogue of `TauCeti.SatoTate.isConj_USp_iff_charpolyRev_eq` for `USp(2g)`. -/
theorem isConj_iff_charpoly_eq {x y : unitaryGroup n ℂ} :
    IsConj x y ↔ (x : Matrix n n ℂ).charpoly = (y : Matrix n n ℂ).charpoly := by
  have hconj {a b : unitaryGroup n ℂ} (h : IsConj a b) :
      (a : Matrix n n ℂ).charpoly = (b : Matrix n n ℂ).charpoly := by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact (charpoly_mul_mul_inv c a).symm
  refine ⟨hconj, fun h ↦ ?_⟩
  -- Diagonalise both elements; the diagonal entries are then their eigenvalues, which agree up to
  -- a permutation.
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom x
  obtain ⟨w, hw⟩ := exists_isConj_unitaryTorusHom y
  obtain ⟨σ, hσ⟩ := Polynomial.exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C
    (y := fun i ↦ (w i : ℂ)) (y' := fun i ↦ (z i : ℂ)) <| by
      simpa only [coe_unitaryTorusHom, charpoly_diagonal] using
        (hconj hw).symm.trans (h.symm.trans (hconj hz))
  obtain rfl : z = w ∘ σ := funext fun i ↦ Circle.ext (hσ i)
  exact hz.trans ((isConj_unitaryTorusHom_comp_perm w σ).trans hw.symm)

/-- **Circles in `U(n)` with the same characteristic polynomials are conjugate.** Two continuous
homomorphisms `U(1) → U(n)` whose values have the same characteristic polynomial at every point
are conjugate by a single unitary matrix. -/
theorem exists_conj_eq_of_charpoly_eq {φ ψ : Circle →ₜ* unitaryGroup n ℂ}
    (h : ∀ u, (φ u : Matrix n n ℂ).charpoly = (ψ u : Matrix n n ℂ).charpoly) :
    ∃ P : unitaryGroup n ℂ, ∀ u, P * φ u * P⁻¹ = ψ u := by
  obtain ⟨c, hc⟩ := Circle.exists_not_isOfFinOrder
  -- The values at a point `c` of infinite order are conjugate in `U(n)`.
  obtain ⟨P, hP⟩ := isConj_iff.1 (isConj_iff_charpoly_eq.2 (h c))
  -- Both sides are continuous homomorphisms of `u` agreeing on the dense powers of `c`.
  refine ⟨P, congrFun <| Continuous.ext_on (Circle.denseRange_zpow_of_not_isOfFinOrder hc)
    (f := fun u ↦ P * φ u * P⁻¹) (g := fun u ↦ ψ u) (by fun_prop) (by fun_prop) ?_⟩
  rintro _ ⟨k, rfl⟩
  simp only [map_zpow]
  rw [← hP]
  exact conj_zpow.symm

end charpoly

section detCircle

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of the diagonal unitary matrix `diag (z₁, …, zₙ)` is `∏ i, zᵢ`. -/
@[simp]
theorem detCircle_unitaryTorusHom (z : n → Circle) :
    detCircle (unitaryTorusHom n z) = ∏ i, z i :=
  Circle.ext <| by simp [det_diagonal]

end detCircle

variable (n : Type*) [Fintype n] [DecidableEq n] [Unique n]

/-- For a one-element index type, the determinant is an isomorphism of topological groups from
the unitary group `U(1)` onto the unit circle. Its inverse is `TauCeti.unitaryTorusHom`, sending
`z` to the `1 × 1` matrix `(z)` (`Matrix.UnitaryGroup.coe_detCircleEquivOfUnique_symm_apply`). -/
noncomputable def detCircleEquivOfUnique : unitaryGroup n ℂ ≃ₜ* Circle where
  toFun := detCircle
  invFun z := TauCeti.unitaryTorusHom n fun _ ↦ z
  left_inv U := Subtype.ext <| by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default, TauCeti.coe_unitaryTorusHom,
      diagonal_apply_eq, coe_detCircle, det_unique]
  right_inv z := Circle.ext (by simp)
  map_mul' := map_mul detCircle
  continuous_toFun := continuous_detCircle
  continuous_invFun := by fun_prop

variable {n}

@[simp]
theorem detCircleEquivOfUnique_apply (U : unitaryGroup n ℂ) :
    detCircleEquivOfUnique n U = detCircle U :=
  (rfl)

/-- The inverse of `Matrix.UnitaryGroup.detCircleEquivOfUnique` sends `z` to the diagonal
`1 × 1` matrix `(z)`. -/
@[simp]
theorem coe_detCircleEquivOfUnique_symm_apply (z : Circle) :
    (((detCircleEquivOfUnique n).symm z : unitaryGroup n ℂ) : Matrix n n ℂ) =
      diagonal fun _ ↦ (z : ℂ) :=
  TauCeti.coe_unitaryTorusHom _

/-! ### Surjectivity of the determinant -/

section Determinant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal unitary matrix `diag (1, …, ζ, …, 1)`, with `ζ` in position `i`, has
determinant `ζ`. Not `@[simp]`: `detCircle_unitaryTorusHom` rewrites its left-hand side. -/
theorem detCircle_unitaryTorusHom_update_one (i : n) (ζ : Circle) :
    detCircle (TauCeti.unitaryTorusHom n (Function.update 1 i ζ)) = ζ := by
  rw [detCircle_unitaryTorusHom, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

/-- **The determinant of `U(n)` is onto the circle** for a nonempty index type. -/
theorem detCircle_surjective [Nonempty n] :
    Function.Surjective (detCircle : unitaryGroup n ℂ → Circle) := fun ζ ↦
  ⟨_, detCircle_unitaryTorusHom_update_one (Classical.arbitrary n) ζ⟩

end Determinant

end Matrix.UnitaryGroup
