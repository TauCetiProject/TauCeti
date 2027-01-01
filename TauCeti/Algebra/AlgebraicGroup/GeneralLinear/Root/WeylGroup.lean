/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.WeylGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# The Weyl group of the diagonal torus in the general linear group

For a commutative semiring `k` with cancellation by nonzero elements and a nontrivial unit
group, the normalizer quotient of the diagonal torus in `GL_n(k)` is the permutation group of
the coordinate lines. Independently, the Weyl group of the diagonal coordinate root datum is the
permutation group of its universe-lifted coordinates. This file identifies those two groups and
proves that the identification gives the same actions on the character lattice and on the roots.
In dimensions zero and one, both groups are trivial over any semiring, with no assumptions on
cancellation or the unit group.

Concretely, the class of a normalizing matrix `g` maps to the root-datum automorphism attached to
`diagonalNormalizerPerm g`. The class of a permutation matrix for the transposition `(i j)` maps
to reflection in the root `e_i - e_j`. Thus the group-of-points normalizer computation and the
coordinate root datum describe the same Weyl group of the standard split torus in `GL_n`.

The normalizer of the group `T(k)` of rational diagonal matrices can be too large: over the
field with two elements `T(k)` is trivial and every matrix normalizes it. The last two sections
therefore make the same comparison for the closed subgroup scheme `T` of diagonal matrices, over
every ring `R` with connected spectrum. The scheme-theoretic Weyl group
`BialgHom.weylGroup`, the automorphisms of the character lattice induced by inverse conjugation
by rational points normalizing `T`, is identified with the Weyl group of `diagonalRootDatum`,
compatibly with the two actions on the character lattice. Since `T` is its own scheme-theoretic
centralizer, this group is the quotient `N(R) / T(R)` of the rational points of the scheme
normalizer by the rational points of the torus, which is thereby the Weyl group of the root
datum; it has `N!` elements, also over the field with two elements. The class of a monomial
matrix `Matrix.GeneralLinearGroup.diagonal d * permutationGL σ` corresponds to the root-datum
automorphism attached to `σ`,
as for `diagonalNormalizerPerm`, and transposition matrices correspond to root reflections.

## Main declarations

* `TauCeti.GeneralLinear.diagonalNormalizerQuotientMulEquivWeylGroup`: the canonical equivalence
  from the diagonal normalizer quotient to the Weyl group of `diagonalRootDatum`.
* `TauCeti.GeneralLinear.diagonalNormalizerQuotientMulEquivWeylGroup_smul_apply`: its action on
  the character lattice.
* `TauCeti.GeneralLinear.diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_swap`: a transposition of
  coordinates corresponds to the reflection in the root of its two indices.
* `TauCeti.GeneralLinear.comp_perm_mem_orbit`: permuting the entries of a coweight of `GLₙ` does not
  leave its orbit under the Weyl group.
* `TauCeti.GeneralLinear.diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL_swap`: a
  transposition matrix maps to the corresponding root reflection.
* `TauCeti.GeneralLinear.diagonalTorusWeylGroupMulEquivWeylGroup`: over a connected base, the
  equivalence from the scheme-theoretic Weyl group of the diagonal torus to the Weyl group of
  `diagonalRootDatum`, with `TauCeti.GeneralLinear.diagonalTorusWeylGroupMulEquivWeylGroup_smul`,
  the compatibility of the two actions on the character lattice.
* `TauCeti.GeneralLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup`: over a connected
  base, the equivalence from the quotient `N(R) / T(R)` of rational points to the Weyl group of
  `diagonalRootDatum`.
* `TauCeti.GeneralLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_smul`: the class
  of a normalizing point acts on characters through inverse conjugation.
* `TauCeti.GeneralLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_of_pointsMulEquiv_eq`
  and `TauCeti.GeneralLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup_symm_ofIdx`: the
  class of a monomial matrix is the Weyl element of its permutation, and root reflections are
  the classes of transposition matrices.
* `TauCeti.GeneralLinear.natCard_diagonalNormalizerPointsQuotient`: the quotient `N(R) / T(R)`
  has `N!` elements.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 19.7 and Section 21.1.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), Sections 16.1 and 26.3.
-/

public section

namespace TauCeti.GeneralLinear

universe u v

noncomputable section

variable {k : Type v} [CommSemiring k] [IsCancelMulZero k] [Nontrivial kˣ] {n : ℕ}

/-- Transport Weyl groups along an equality of root data. -/
private noncomputable def weylGroupMulEquivOfEq
    (D E : RootDatum (DiagonalRootIndex n) (ULift.{u} (Fin n) →₀ ℤ)
      (ULift.{u} (Fin n) → ℤ)) (h : D = E) : D.weylGroup ≃* E.weylGroup := by
  subst E
  exact MulEquiv.refl _

private theorem weylGroupMulEquivOfEq_symm_smul_apply
    (D E : RootDatum (DiagonalRootIndex n) (ULift.{u} (Fin n) →₀ ℤ)
      (ULift.{u} (Fin n) → ℤ)) (h : D = E) (w : E.weylGroup)
    (x : ULift.{u} (Fin n) →₀ ℤ) (a : ULift.{u} (Fin n)) :
    ((weylGroupMulEquivOfEq D E h).symm w • x) a = (w • x) a := by
  subst E
  rfl

private theorem weylGroupMulEquivOfEq_symm_weightMap_apply
    (D E : RootDatum (DiagonalRootIndex n) (ULift.{u} (Fin n) →₀ ℤ)
      (ULift.{u} (Fin n) → ℤ)) (h : D = E) (w : E.weylGroup)
    (x : ULift.{u} (Fin n) →₀ ℤ) :
    ((weylGroupMulEquivOfEq D E h).symm w).val.weightMap x = w.val.weightMap x := by
  subst E
  rfl

private theorem weylGroupMulEquivOfEq_symm_coweightMap_apply
    (D E : RootDatum (DiagonalRootIndex n) (ULift.{u} (Fin n) →₀ ℤ)
      (ULift.{u} (Fin n) → ℤ)) (h : D = E) (w : E.weylGroup)
    (x : ULift.{u} (Fin n) → ℤ) (a : ULift.{u} (Fin n)) :
    ((weylGroupMulEquivOfEq D E h).symm w).val.coweightMap x a = w.val.coweightMap x a := by
  subst E
  rfl

private theorem weylGroupMulEquivOfEq_symm_indexEquiv_apply
    (D E : RootDatum (DiagonalRootIndex n) (ULift.{u} (Fin n) →₀ ℤ)
      (ULift.{u} (Fin n) → ℤ)) (h : D = E) (w : E.weylGroup)
    (p : DiagonalRootIndex n) :
    ((weylGroupMulEquivOfEq D E h).symm w).val.indexEquiv p = w.val.indexEquiv p := by
  subst E
  rfl

private theorem weylGroupMulEquivOfEq_symm_ofIdx
    (D E : RootDatum (DiagonalRootIndex n) (ULift.{u} (Fin n) →₀ ℤ)
      (ULift.{u} (Fin n) → ℤ)) (h : D = E) (p : DiagonalRootIndex n) :
    (weylGroupMulEquivOfEq D E h).symm (RootPairing.weylGroup.ofIdx E p) =
      RootPairing.weylGroup.ofIdx D p := by
  subst E
  rfl

/-- Transport between the Weyl groups across the opaque `diagonalRootDatum` wrapper. -/
noncomputable def diagonalWeylGroupMulEquivCoordinateWeylGroup (n : ℕ) :
    (diagonalRootDatum.{u} n).weylGroup ≃*
      (SplitTorus.coordinateRootDatum (ULift.{u} (Fin n))).weylGroup :=
  weylGroupMulEquivOfEq _ _ (diagonalRootDatum_eq_coordinateRootDatum n)

/-- Transport from coordinate Weyl elements to diagonal Weyl elements preserves their action on
characters. -/
@[simp]
theorem diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_smul_apply
    (w : (SplitTorus.coordinateRootDatum (ULift.{u} (Fin n))).weylGroup)
    (x : ULift.{u} (Fin n) →₀ ℤ) (a : ULift.{u} (Fin n)) :
    ((diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm w • x) a =
      (w • x) a :=
  weylGroupMulEquivOfEq_symm_smul_apply _ _ _ w x a

private theorem diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_weightMap_apply
    (w : (SplitTorus.coordinateRootDatum (ULift.{u} (Fin n))).weylGroup)
    (x : ULift.{u} (Fin n) →₀ ℤ) :
    ((diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm w).val.weightMap x =
      w.val.weightMap x :=
  weylGroupMulEquivOfEq_symm_weightMap_apply _ _ _ w x

/-- Transport from coordinate Weyl elements to diagonal Weyl elements preserves their action on
cocharacters. -/
@[simp]
theorem diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_coweightMap_apply
    (w : (SplitTorus.coordinateRootDatum (ULift.{u} (Fin n))).weylGroup)
    (x : ULift.{u} (Fin n) → ℤ) (a : ULift.{u} (Fin n)) :
    ((diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm w).val.coweightMap x a =
      w.val.coweightMap x a :=
  weylGroupMulEquivOfEq_symm_coweightMap_apply _ _ _ w x a

/-- Permuting the entries of a coweight of `GLₙ` does not leave its orbit under the Weyl group. -/
theorem comp_perm_mem_orbit (x : ULift.{u} (Fin n) → ℤ)
    (σ : Equiv.Perm (ULift.{u} (Fin n))) :
    x ∘ σ ∈ MulAction.orbit (diagonalRootDatum.{u} n).flip.weylGroup x := by
  obtain ⟨w, hw⟩ := (diagonalRootDatum.{u} n).exists_flip_weylGroup_smul_eq_coweightEquiv
    ((diagonalWeylGroupMulEquivCoordinateWeylGroup n).symm
      (SplitTorus.coordinatePermMulEquivWeylGroup σ))
  exact ⟨w, (hw x).trans (funext fun a ↦ by simp)⟩

private theorem diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_indexEquiv_apply
    (w : (SplitTorus.coordinateRootDatum (ULift.{u} (Fin n))).weylGroup)
    (p : DiagonalRootIndex n) :
    ((diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm w).val.indexEquiv p =
      w.val.indexEquiv p :=
  weylGroupMulEquivOfEq_symm_indexEquiv_apply _ _ _ w p

private theorem diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_ofIdx
    (p : DiagonalRootIndex n) :
    (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm
        (RootPairing.weylGroup.ofIdx
          (SplitTorus.coordinateRootDatum (ULift.{u} (Fin n))) p) =
      RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} n) p :=
  weylGroupMulEquivOfEq_symm_ofIdx _ _ _ p

/-- In dimensions zero and one, the diagonal normalizer quotient agrees with the Weyl group
over any semiring: both groups are trivial. -/
noncomputable def diagonalNormalizerQuotientMulEquivWeylGroupOfSubsingleton
    (k : Type v) [Semiring k] (n : ℕ) [Subsingleton (Fin n)] :
    Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n) ≃*
      (diagonalRootDatum.{u} n).weylGroup := by
  let _ : Unique (Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n)) :=
    uniqueOfSubsingleton 1
  exact ((MulEquiv.ofUnique :
    Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n) ≃* Equiv.Perm (Fin n)).trans <|
      Equiv.ulift.symm.permCongrHom.trans SplitTorus.coordinatePermMulEquivWeylGroup).trans <|
        (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm

/-- Every normalizer class maps to the identity Weyl element in dimensions zero and one. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroupOfSubsingleton_apply
    (k : Type v) [Semiring k] (n : ℕ) [Subsingleton (Fin n)]
    (q : Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n)) :
    diagonalNormalizerQuotientMulEquivWeylGroupOfSubsingleton.{u} k n q = 1 := by
  rw [Subsingleton.elim q 1, map_one]

/-- **The normalizer quotient of the diagonal torus is the Weyl group of its coordinate root
datum.** The intermediate permutation is transported from `Fin n` to the universe-lifted
coordinate type used by `diagonalRootDatum`. -/
noncomputable def diagonalNormalizerQuotientMulEquivWeylGroup (k : Type v) [CommSemiring k]
    [IsCancelMulZero k] [Nontrivial kˣ] (n : ℕ) :
    Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n) ≃*
      (diagonalRootDatum.{u} n).weylGroup := by
  classical
  by_cases hn : Subsingleton (Fin n)
  · let _ := hn
    exact diagonalNormalizerQuotientMulEquivWeylGroupOfSubsingleton k n
  · exact ((diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n)).trans <|
      Equiv.ulift.symm.permCongrHom.trans SplitTorus.coordinatePermMulEquivWeylGroup).trans <|
        (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm

private theorem diagonalNormalizerQuotientMulEquivWeylGroup_eq :
    diagonalNormalizerQuotientMulEquivWeylGroup.{u} k n =
      ((diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n)).trans <|
        Equiv.ulift.symm.permCongrHom.trans SplitTorus.coordinatePermMulEquivWeylGroup).trans
          (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm := by
  classical
  rw [diagonalNormalizerQuotientMulEquivWeylGroup]
  split
  · rename_i hn
    let _ := hn
    exact MulEquiv.toMonoidHom_injective (Subsingleton.elim _ _)
  · rfl

/-- On a normalizer representative, the Weyl-group equivalence is the root-datum automorphism
induced by its coordinate permutation. -/
theorem diagonalNormalizerQuotientMulEquivWeylGroup_mk
    (g : Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k))) :
    diagonalNormalizerQuotientMulEquivWeylGroup k n
        (g : Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n)) =
      (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm
        (SplitTorus.coordinatePermMulEquivWeylGroup
          (Equiv.ulift.symm.permCongrHom
            (diagonalNormalizerPerm (k := k) (n := n) g))) := by
  simp only [diagonalNormalizerQuotientMulEquivWeylGroup_eq, MulEquiv.trans_apply,
    Equiv.permCongrHom_coe, diagonalNormalizerQuotientMulEquivPerm_mk]

/-- A permutation matrix represents the Weyl element induced by the same coordinate
permutation, transported to the universe-lifted root coordinates. -/
@[simp low]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL
    (e : Equiv.Perm (Fin n)) :
    diagonalNormalizerQuotientMulEquivWeylGroup k n
        (⟨permutationGL (k := k) e, permutationGL_mem_normalizer e⟩ :
          Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k))) =
      (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm
        (SplitTorus.coordinatePermMulEquivWeylGroup
          (Equiv.ulift.symm.permCongrHom e)) := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup_mk,
    diagonalNormalizerPerm_permutationGL]

/-- The Weyl element represented by a normalizer class acts on the character lattice by moving
each coordinate through its associated permutation; equivalently, its value at a coordinate is
the original value at the inverse image of that coordinate. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_smul_apply
    (q : Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n))
    (x : ULift.{u} (Fin n) →₀ ℤ) (a : ULift.{u} (Fin n)) :
    (diagonalNormalizerQuotientMulEquivWeylGroup k n q • x) a =
      x (ULift.up
        ((diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n) q).symm a.down)) := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup_eq]
  simp only [MulEquiv.trans_apply, Equiv.permCongrHom_coe,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_smul_apply,
    SplitTorus.coordinatePermMulEquivWeylGroup_smul_apply]
  apply congrArg x
  rw [Equiv.symm_apply_eq, Equiv.permCongr_apply]
  simp only [Equiv.symm_symm, Equiv.ulift_apply, Equiv.ulift_symm_apply,
    Equiv.apply_symm_apply, ULift.up_down]

/-- The underlying root-datum automorphism moves character coordinates by the associated
permutation. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_weightMap_apply
    (q : Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n))
    (x : ULift.{u} (Fin n) →₀ ℤ) :
    (diagonalNormalizerQuotientMulEquivWeylGroup k n q).val.weightMap x =
      Finsupp.domLCongr (R := ℤ)
        (Equiv.ulift.symm.permCongrHom
          (diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n) q)) x := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup_eq]
  rw [MulEquiv.trans_apply,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_weightMap_apply]
  exact SplitTorus.coordinatePermMulEquivWeylGroup_weightMap_apply _ _

/-- The underlying root-datum automorphism acts contravariantly on cocharacters through the
associated coordinate permutation. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_coweightMap_apply
    (q : Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n))
    (x : ULift.{u} (Fin n) → ℤ) (a : ULift.{u} (Fin n)) :
    (diagonalNormalizerQuotientMulEquivWeylGroup k n q).val.coweightMap x a =
      x (ULift.up
        (diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n) q a.down)) := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup_eq]
  simp only [MulEquiv.trans_apply, Equiv.permCongrHom_coe,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_coweightMap_apply,
    SplitTorus.coordinatePermMulEquivWeylGroup_coweightMap_apply,
    Equiv.permCongr_apply, Equiv.symm_symm, Equiv.ulift_apply, Equiv.ulift_symm_apply]

/-- The Weyl element represented by a normalizer class applies the associated coordinate
permutation simultaneously to both entries of a root index. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_indexEquiv_apply
    (q : Subgroup.normalizerQuotient (TauCeti.diagonalTorus k n))
    (p : DiagonalRootIndex n) :
    (diagonalNormalizerQuotientMulEquivWeylGroup k n q).val.indexEquiv p =
      SplitTorus.coordinatePermRootIndex
        (Equiv.ulift.symm.permCongrHom
          (diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n) q)) p := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup_eq]
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  rw [diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_indexEquiv_apply]
  exact SplitTorus.coordinatePermMulEquivWeylGroup_indexEquiv_apply _ _

/-- The root-datum automorphism attached to a transposition of coordinates is the reflection in
the corresponding diagonal root. -/
theorem diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_swap
    (i j : Fin n) (hij : i ≠ j) :
    (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm
        (SplitTorus.coordinatePermMulEquivWeylGroup
          (Equiv.ulift.symm.permCongrHom (Equiv.swap i j))) =
      RootPairing.weylGroup.ofIdx
        (diagonalRootDatum.{u} n)
        (⟨(ULift.up i, ULift.up j), fun h ↦ hij (congrArg ULift.down h)⟩ :
          DiagonalRootIndex n) := by
  have hijLift : (ULift.up i : ULift.{u} (Fin n)) ≠ ULift.up j :=
    fun h ↦ hij (congrArg ULift.down h)
  have hlift :
      (Equiv.ulift.{u, 0}.symm : Fin n ≃ ULift.{u} (Fin n)).permCongr
          (Equiv.swap i j) =
        Equiv.swap (ULift.up i) (ULift.up j) := by
    rw [Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
    simp
  calc
    (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm
          (SplitTorus.coordinatePermMulEquivWeylGroup
            (Equiv.ulift.symm.permCongrHom (Equiv.swap i j))) =
        (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm
          (SplitTorus.coordinatePermMulEquivWeylGroup
            (Equiv.swap (ULift.up i) (ULift.up j))) :=
      congrArg ((diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm ∘
        SplitTorus.coordinatePermMulEquivWeylGroup) hlift
    _ = (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} n).symm
        (RootPairing.weylGroup.ofIdx
          (SplitTorus.coordinateRootDatum (ULift.{u} (Fin n)))
          (⟨(ULift.up i, ULift.up j), hijLift⟩ : DiagonalRootIndex n)) := by
      congr 1
      exact SplitTorus.coordinatePermMulEquivWeylGroup_swap _ _ _
    _ = _ := diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_ofIdx _

/-- A transposition matrix maps to reflection in the corresponding diagonal root. -/
@[simp high]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL_swap
    (i j : Fin n) (hij : i ≠ j) :
    diagonalNormalizerQuotientMulEquivWeylGroup k n
        (⟨permutationGL (k := k) (Equiv.swap i j),
          permutationGL_mem_normalizer (Equiv.swap i j)⟩ :
          Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k))) =
      RootPairing.weylGroup.ofIdx
        (diagonalRootDatum.{u} n)
        (⟨(ULift.up i, ULift.up j), fun h ↦ hij (congrArg ULift.down h)⟩ :
          DiagonalRootIndex n) := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_swap i j hij]

/-- Conversely, a diagonal-root reflection corresponds to the normalizer class of the
transposition matrix swapping its two coordinate lines. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_symm_ofIdx
    (p : DiagonalRootIndex n) :
    (diagonalNormalizerQuotientMulEquivWeylGroup k n).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} n) p) =
      (⟨permutationGL (k := k) (Equiv.swap p.val.1.down p.val.2.down),
        permutationGL_mem_normalizer (Equiv.swap p.val.1.down p.val.2.down)⟩ :
        Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k))) := by
  rcases p with ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩
  have hij' : i ≠ j := fun h ↦ hij (congrArg ULift.up h)
  apply (diagonalNormalizerQuotientMulEquivWeylGroup k n).injective
  rw [MulEquiv.apply_symm_apply,
    diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL_swap i j hij']

/-! ### The scheme-theoretic Weyl group -/

section Scheme

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {N : ℕ}

/-- **The scheme-theoretic Weyl group of the diagonal torus of `GL_N` is the Weyl group of its root
datum**, over every connected base: the group `BialgHom.weylGroup` of automorphisms of the character
lattice induced by the rational points of the scheme normalizer is identified with the Weyl group of
`diagonalRootDatum`, through the coordinate permutations. -/
noncomputable def diagonalTorusWeylGroupMulEquivWeylGroup :
    BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (diagonalTorusCoordinateMap_surjective R N) ≃* (diagonalRootDatum.{u} N).weylGroup :=
  (permMulEquivDiagonalTorusWeylGroup (R := R) (N := N)).symm.trans <|
    (Equiv.ulift.symm.permCongrHom.trans SplitTorus.coordinatePermMulEquivWeylGroup).trans
      (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} N).symm

/-- The Weyl element induced by the permutation matrix of `σ` corresponds to the root-datum
automorphism attached to `σ`, transported to the universe-lifted root coordinates. -/
theorem diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup
    (σ : Equiv.Perm (Fin N)) :
    diagonalTorusWeylGroupMulEquivWeylGroup (permToDiagonalTorusWeylGroup (R := R) σ) =
      (diagonalWeylGroupMulEquivCoordinateWeylGroup.{u} N).symm
        (SplitTorus.coordinatePermMulEquivWeylGroup (Equiv.ulift.symm.permCongrHom σ)) := by
  rw [← permMulEquivDiagonalTorusWeylGroup_apply, diagonalTorusWeylGroupMulEquivWeylGroup,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply, MulEquiv.trans_apply]

/-- **The identification intertwines the two actions on the character lattice**: the root-datum
Weyl element attached to `w` acts on a character as `w` does. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_smul
    (w : BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
      (diagonalTorusCoordinateMap_surjective R N)) (x : ULift.{u} (Fin N) →₀ ℤ) :
    diagonalTorusWeylGroupMulEquivWeylGroup w • x =
      Multiplicative.toAdd
        ((w : MulAut (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) (Multiplicative.ofAdd x)) := by
  obtain ⟨σ, rfl⟩ := (permMulEquivDiagonalTorusWeylGroup (R := R) (N := N)).surjective w
  ext a
  simp [diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_smul_apply]

/-- The underlying root-datum automorphism acts on a character as `w` does. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_weightMap_apply
    (w : BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
      (diagonalTorusCoordinateMap_surjective R N)) (x : ULift.{u} (Fin N) →₀ ℤ) :
    (diagonalTorusWeylGroupMulEquivWeylGroup w).val.weightMap x =
      Multiplicative.toAdd
        ((w : MulAut (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) (Multiplicative.ofAdd x)) := by
  obtain ⟨σ, rfl⟩ := (permMulEquivDiagonalTorusWeylGroup (R := R) (N := N)).surjective w
  simp [diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_weightMap_apply]

/-- The root-datum automorphism attached to the permutation matrix of `σ` acts contravariantly
on cocharacters through `σ`. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup_coweightMap_apply
    (σ : Equiv.Perm (Fin N)) (y : ULift.{u} (Fin N) → ℤ) (a : ULift.{u} (Fin N)) :
    (diagonalTorusWeylGroupMulEquivWeylGroup
        (permToDiagonalTorusWeylGroup (R := R) σ)).val.coweightMap y a =
      y (ULift.up (σ a.down)) := by
  simp [diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup]

/-- The root-datum automorphism attached to the permutation matrix of `σ` applies `σ`
simultaneously to both entries of a root index. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup_indexEquiv_apply
    (σ : Equiv.Perm (Fin N)) (p : DiagonalRootIndex N) :
    (diagonalTorusWeylGroupMulEquivWeylGroup
        (permToDiagonalTorusWeylGroup (R := R) σ)).val.indexEquiv p =
      SplitTorus.coordinatePermRootIndex (Equiv.ulift.symm.permCongrHom σ) p := by
  rw [diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_indexEquiv_apply]
  exact SplitTorus.coordinatePermMulEquivWeylGroup_indexEquiv_apply _ _

/-- The Weyl element induced by a transposition matrix corresponds to the reflection in the
corresponding diagonal root. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup_swap
    (i j : Fin N) (hij : i ≠ j) :
    diagonalTorusWeylGroupMulEquivWeylGroup
        (permToDiagonalTorusWeylGroup (R := R) (Equiv.swap i j)) =
      RootPairing.weylGroup.ofIdx
        (diagonalRootDatum.{u} N)
        (⟨(ULift.up i, ULift.up j), fun h ↦ hij (congrArg ULift.down h)⟩ :
          DiagonalRootIndex N) := by
  rw [diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup,
    diagonalWeylGroupMulEquivCoordinateWeylGroup_symm_swap i j hij]

/-- Conversely, a diagonal-root reflection corresponds to the Weyl element induced by the
transposition matrix swapping its two coordinate lines. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_symm_ofIdx (p : DiagonalRootIndex N) :
    (diagonalTorusWeylGroupMulEquivWeylGroup (R := R)).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} N) p) =
      permToDiagonalTorusWeylGroup (Equiv.swap p.val.1.down p.val.2.down) := by
  rcases p with ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩
  have hij' : i ≠ j := fun h ↦ hij (congrArg ULift.up h)
  rw [MulEquiv.symm_apply_eq,
    diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup_swap i j hij']

end Scheme

/-! ### The Weyl quotient of the scheme normalizer -/

section NormalizerQuotient

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {N : ℕ}

/-- **The Weyl quotient `N(R) / T(R)` of `GL_N` is the Weyl group of its root datum**, over every
ring `R` with connected spectrum. Here `N(R)` is the group of rational points normalizing the closed
subgroup scheme `T` of diagonal matrices, and `T(R)` is the group of rational points of `T`. Over a
field with two elements `T(R)` is trivial and `N(R)` is the group of permutation matrices, whereas
the normalizer of `T(R)` in `GL_N(R)` is the whole group. -/
noncomputable def diagonalNormalizerPointsQuotientMulEquivWeylGroup :
    BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := R) (N := N)).hom
          (diagonalTorusCoordinateMap_surjective R N) ⧸
        (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R N)
          (diagonalTorusDefiningIdeal R N) (CommAlgCat.of R R)).subgroupOf
          (BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := R) (N := N)).hom
            (diagonalTorusCoordinateMap_surjective R N)) ≃*
      (diagonalRootDatum.{u} N).weylGroup :=
  (QuotientGroup.quotientMulEquivOfEq
    (by rw [centralizerPointsSubgroup_diagonalTorusCoordinateMap])).trans <|
    (BialgHom.normalizerQuotientCentralizerEquiv _ _).trans
      diagonalTorusWeylGroupMulEquivWeylGroup

/-- **The Weyl quotient acts on characters as the root-datum Weyl group does**: the root-datum
Weyl element attached to the class of a normalizing rational point `g` acts on a character as
inverse conjugation by `g` does on the characters of the diagonal torus. -/
@[simp]
theorem diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_smul
    (g : BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := R) (N := N)).hom
      (diagonalTorusCoordinateMap_surjective R N)) (x : ULift.{u} (Fin N) →₀ ℤ) :
    diagonalNormalizerPointsQuotientMulEquivWeylGroup (QuotientGroup.mk g) • x =
      Multiplicative.toAdd
        (BialgHom.normalizerCharacterHom (diagonalTorusCoordinateMap (R := R) (N := N)).hom
          (diagonalTorusCoordinateMap_surjective R N) g (Multiplicative.ofAdd x)) := by
  rw [diagonalNormalizerPointsQuotientMulEquivWeylGroup, MulEquiv.trans_apply,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    diagonalTorusWeylGroupMulEquivWeylGroup_smul,
    BialgHom.coe_normalizerQuotientCentralizerEquiv_mk]

/-- The class of the permutation matrix of `σ` corresponds to the root-datum Weyl element
attached to the coordinate relabelling along `σ`. -/
@[simp]
theorem diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_permutationGL
    (σ : Equiv.Perm (Fin N)) :
    diagonalNormalizerPointsQuotientMulEquivWeylGroup (R := R) (QuotientGroup.mk
        ⟨_, generalLinearToPoint_permutationGL_mem_normalizerPoints σ⟩) =
      diagonalTorusWeylGroupMulEquivWeylGroup (permToDiagonalTorusWeylGroup (R := R) σ) := by
  rw [diagonalNormalizerPointsQuotientMulEquivWeylGroup, MulEquiv.trans_apply,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  congr 1
  apply Subtype.ext
  rw [BialgHom.coe_normalizerQuotientCentralizerEquiv_mk,
    normalizerCharacterHom_generalLinearToPoint_permutationGL,
    coe_permToDiagonalTorusWeylGroup_apply]

/-- **The Weyl element of a monomial matrix is that of its permutation.** If the matrix of a
normalizing rational point `g` is the product of a diagonal matrix and the permutation matrix of
`σ`, its class corresponds to the root-datum Weyl element attached to the coordinate relabelling
along `σ`. Over a field every normalizing rational point has such a matrix
(`TauCeti.GeneralLinear.map_normalizerPoints_diagonalTorusCoordinateMap`). -/
theorem diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_of_pointsMulEquiv_eq
    (g : BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := R) (N := N)).hom
      (diagonalTorusCoordinateMap_surjective R N)) (d : Fin N → Rˣ) (σ : Equiv.Perm (Fin N))
    (hg : pointsMulEquiv N (g : WithConv (coordinateHopfAlgebra R N →ₐ[R] R)) =
      Matrix.GeneralLinearGroup.diagonal d * permutationGL σ) :
    diagonalNormalizerPointsQuotientMulEquivWeylGroup (QuotientGroup.mk g) =
      diagonalTorusWeylGroupMulEquivWeylGroup (permToDiagonalTorusWeylGroup (R := R) σ) := by
  rw [← diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_permutationGL]
  congr 1
  -- The two representatives differ by the diagonal matrix `Matrix.GeneralLinearGroup.diagonal d`, a
  -- point of the torus.
  rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_subgroupOf,
    mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_iff, Subgroup.coe_div, map_div, hg,
    pointsMulEquiv_apply, pointToGeneralLinear_generalLinearToPoint, mul_div_cancel_right]
  exact TauCeti.mem_diagonalTorus_iff.mp
    (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩)

/-- A diagonal-root reflection corresponds to the class of the transposition matrix swapping its
two coordinate lines. -/
@[simp]
theorem diagonalNormalizerPointsQuotientMulEquivWeylGroup_symm_ofIdx (p : DiagonalRootIndex N) :
    (diagonalNormalizerPointsQuotientMulEquivWeylGroup (R := R)).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} N) p) =
      QuotientGroup.mk ⟨_, generalLinearToPoint_permutationGL_mem_normalizerPoints
        (Equiv.swap p.val.1.down p.val.2.down)⟩ := by
  rw [MulEquiv.symm_apply_eq, diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_permutationGL,
    ← MulEquiv.symm_apply_eq, diagonalTorusWeylGroupMulEquivWeylGroup_symm_ofIdx]

/-- **The Weyl quotient `N(R) / T(R)` of `GL_N` has `N!` elements**, over every connected base; in
particular over the field with two elements, where the group of rational diagonal matrices is
trivial. -/
theorem natCard_diagonalNormalizerPointsQuotient :
    Nat.card (BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := R) (N := N)).hom
          (diagonalTorusCoordinateMap_surjective R N) ⧸
        (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R N)
          (diagonalTorusDefiningIdeal R N) (CommAlgCat.of R R)).subgroupOf
          (BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := R) (N := N)).hom
            (diagonalTorusCoordinateMap_surjective R N))) = N.factorial := by
  rw [Nat.card_congr (diagonalNormalizerPointsQuotientMulEquivWeylGroup.trans <|
      diagonalTorusWeylGroupMulEquivWeylGroup.symm.trans
        (permMulEquivDiagonalTorusWeylGroup (R := R) (N := N)).symm).toEquiv,
    Nat.card_perm, Nat.card_fin]

end NormalizerQuotient

end

end TauCeti.GeneralLinear
