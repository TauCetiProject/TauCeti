/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Basis.SmulTower
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Artinian.EquivPi
import TauCeti.RingTheory.Norm.Quotient

/-!
# The torsion of the restriction of scalars of a based complex

Let `L` be a finite extension of a field `F`, with an ordered `F`-basis `β a`, `a : Fin m`, and let
`C` be a `ℤ`-graded chain complex of `L`-vector spaces with an ordered basis `c i` of each
`C.X i`. Viewed as `F`-vector spaces, the terms of `C` have the bases `β a • c i k`
(`Module.Basis.smulTower'`), ordered first by `k` and then by `a` (`finProdFinEquiv`). In these
bases the matrix of a differential is the block matrix obtained from its matrix over `L` by
replacing each entry `x` by the matrix `Algebra.leftMulMatrix β x` of multiplication by `x`
(`LinearMap.toMatrix_restrictScalars`).

This file proves that the torsion of the resulting based complex over `F` is the norm of the
torsion of `C` (`HomologicalComplex.norm_reidemeisterTorsion`): if `D` is a complex of
`F`-vector spaces with bases `e i` in which the matrices of the differentials are these block
matrices, then

`τ(D, e) = N_{L/F} (τ(C, c))`,

with no sign. This holds for every complex: `D` is acyclic exactly when `C` is
(`HomologicalComplex.acyclic_iff_of_toMatrix_eq_leftMulMatrix`), and both sides vanish otherwise.
To compare the brackets, the boundaries of `D` are given the bases
`β a • bⱼ k` built from bases `bⱼ` of the boundaries of `C`, and the lifts `β a • sⱼ k` built
from lifts `sⱼ`; the bracket of `D` in each degree is then the determinant of a family of the
form `β a • v k` in the basis `β a • c i k`, which is the norm of the determinant of `v` in the
basis `c i` (`Module.Basis.det_smulTower'`). Listing the vectors `β a • v k` with `k` as the
outer index keeps the boundary vectors before the lifts, so no reordering sign appears.

This comparison of brackets is made one degree at a time, for complexes of any shape, so it applies
equally to two-periodic complexes, graded by `ZMod 2`: the torsion of the restriction of scalars
of a based two-periodic complex is the norm of its torsion
(`HomologicalComplex.norm_parityTorsion`). Both brackets of the quotient
`τ(C) = [b₁ s₁ / c₁] · [b₀ s₀ / c₀]⁻¹` are carried to their norms, so again no sign appears.

Torsions of finite covers are compared with norms of torsions in this way: over the Novikov
series on `H`, restricting scalars to a finite-index subgroup `K` in the basis of coset monomials
produces differentials of the same block form. Their torsions live in total rings of fractions,
finite products of fields, and are taken componentwise
(`HomologicalComplex.componentwiseReidemeisterTorsion`). For a finite free algebra `B` over `A`
and reduced Artinian rings `QA` and `QB` over them, with `QB` free over `QA` on the image of a
basis of `B`, the componentwise torsion of the restriction of scalars in `QA` is the norm of the
componentwise torsion in `QB`, provided distinct primes of `QB` lie over distinct primes of `QA`
(`HomologicalComplex.norm_componentwiseReidemeisterTorsion`). Then every residue field of `QA` has
a single residue field of `QB` above it, finite over it, and the formula is the statement over
fields in each component. The same holds for the componentwise torsion of two-periodic complexes
(`HomologicalComplex.norm_componentwiseParityTorsion`), the torsion of Floer–Novikov complexes of
symplectomorphisms, whose finite cyclic covers are compared with the base in this way.

## Main results

* `HomologicalComplex.norm_reidemeisterTorsion`: the torsion of the restriction of scalars of a
  based complex along a finite field extension is the norm of its torsion.
* `HomologicalComplex.norm_componentwiseReidemeisterTorsion`: the componentwise torsion of the
  restriction of scalars is the norm of the componentwise torsion, when each residue field of `QA`
  has a single residue field of `QB` above it.
* `HomologicalComplex.norm_parityTorsion`,
  `HomologicalComplex.norm_componentwiseParityTorsion`: the same two statements for based
  two-periodic complexes.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 3 (norms of torsion under finite cyclic covers, Proposition 3.6).
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, Chapter I.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped ModuleCat.Algebra

namespace HomologicalComplex

section Matrix

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ} {β : Basis (Fin m) A B}
  {ι : Type*} {cs : ComplexShape ι} {C : HomologicalComplex (ModuleCat B) cs} {n : ι → ℕ}
  {c : ∀ i, Basis (Fin (n i)) B (C.X i)} {D : HomologicalComplex (ModuleCat A) cs}
  {e : ∀ i, Basis (Fin (n i * m)) A (D.X i)}

/-- If the block form of the matrices holds for the differentials allowed by the shape, it holds
for all pairs of degrees, both differentials vanishing otherwise. -/
private theorem toMatrix_d_eq_leftMulMatrix
    (hd : ∀ i j, cs.Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ A
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))))
    (i j : ι) :
    LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ A
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))) := by
  by_cases hij : cs.Rel i j
  · exact hd i j hij
  · rw [D.shape i j hij, C.shape i j hij]
    ext x y
    simp [Matrix.comp_apply]

end Matrix

section Field

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {m : ℕ} (β : Basis (Fin m) F L)
  {ι : Type*} {cs : ComplexShape ι} {C : HomologicalComplex (ModuleCat L) cs} {n : ι → ℕ}
  (c : ∀ i, Basis (Fin (n i)) L (C.X i))

/-- The `F`-basis `β a • c i k` of `C.X i`, indexed by `Fin (n i * m)`. -/
private def towerBasis (i : ι) : Basis (Fin (n i * m)) F (C.X i) :=
  (β.smulTower' (c i)).reindex finProdFinEquiv

/-- The matrix of a differential of `C`, viewed over `F`, in the tower bases. -/
private theorem toMatrix_towerBasis (i j : ι) :
    LinearMap.toMatrix (towerBasis β c i) (towerBasis β c j)
        ((C.d i j).hom.restrictScalars F) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ F
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))) := by
  rw [← LinearMap.toMatrix_restrictScalars]
  ext k l
  simp [LinearMap.toMatrix_apply, towerBasis]

variable {β c} {D : HomologicalComplex (ModuleCat F) cs}
  {e : ∀ i, Basis (Fin (n i * m)) F (D.X i)}
  (hd : ∀ i j, cs.Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ F
      ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))))

variable (β c e) in
/-- The `F`-linear isomorphism `C.X i → D.X i` sending the tower basis to the basis `e i`. -/
private def towerEquiv (i : ι) : C.X i ≃ₗ[F] D.X i :=
  (towerBasis β c i).equiv (e i) (Equiv.refl _)

private theorem semilinearMap_towerBasis (i : ι) :
    ((towerBasis β c i).semilinearMap (RingHom.id F) (e i) : C.X i →ₗ[F] D.X i) =
      (towerEquiv β c e i).toLinearMap :=
  (towerBasis β c i).ext fun k ↦ by simp [towerEquiv]

include hd in
/-- The isomorphisms `towerEquiv` commute with the differentials. -/
private theorem d_towerEquiv (k j : ι) (x : C.X k) :
    (D.d k j).hom (towerEquiv β c e k x) = towerEquiv β c e j ((C.d k j).hom x) := by
  have h := Basis.semilinearMap_comp_apply_of_toMatrix_eq (σ := RingHom.id F)
    (f := (C.d k j).hom.restrictScalars F) (g := (D.d k j).hom)
    (b := towerBasis β c k) (b' := e k) (c := towerBasis β c j) (c' := e j)
    (by rw [toMatrix_d_eq_leftMulMatrix hd, toMatrix_towerBasis, RingHom.coe_id, Matrix.map_id]) x
  simpa [semilinearMap_towerBasis] using h

variable (β c e) in
/-- The vectors `β a • u k` of `C.X i`, transported to `D.X i` and indexed by `Fin (p * m)`. -/
private def towerVec (i : ι) {p : ℕ} (u : Fin p → C.X i) (x : Fin (p * m)) : D.X i :=
  towerEquiv β c e i (β (finProdFinEquiv.symm x).2 • u (finProdFinEquiv.symm x).1)

include hd in
private theorem d_towerVec (k j : ι) {p : ℕ} (u : Fin p → C.X k) (x : Fin (p * m)) :
    (D.d k j).hom (towerVec β c e k u x) = towerVec β c e j (fun l ↦ (C.d k j).hom (u l)) x := by
  rw [towerVec, d_towerEquiv hd, towerVec, map_smul]

include hd in
/-- The transported lifts are lifts of the transported boundary vectors. -/
private theorem d_towerVec_chosenBoundaryLift (k j : ι) (x) :
    (D.d k j).hom (towerVec β c e k (chosenBoundaryLift C c k j) x) =
      towerVec β c e j (fun l ↦ (chosenBoundaryBasis C c k j l : C.X j)) x := by
  rw [d_towerVec hd]
  simp_rw [chosenBoundaryLift_spec]

include hd in
private theorem towerVec_mem_range (k j : ι) (x) :
    towerVec β c e j (fun l ↦ (chosenBoundaryBasis C c k j l : C.X j)) x ∈
      LinearMap.range (D.d k j).hom :=
  ⟨_, d_towerVec_chosenBoundaryLift hd k j x⟩

private theorem linearIndependent_towerVec (k j : ι) :
    LinearIndependent F
      (towerVec β c e j fun l ↦ (chosenBoundaryBasis C c k j l : C.X j)) := by
  have hb := (β.smulTower' (chosenBoundaryBasis C c k j)).linearIndependent.map'
    ((LinearMap.range (C.d k j).hom).subtype.restrictScalars F)
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := (hb.comp _ finProdFinEquiv.symm.injective).map' (towerEquiv β c e j).toLinearMap
    (LinearEquiv.ker _)
  convert this using 1
  ext x
  simp [towerVec, Basis.smulTower'_apply]

include hd in
/-- The basis of the boundaries of `D` in degree `j`, the image of the differential from degree
`k`, made of the transported vectors `β a • b l`, for the chosen basis `b` of the corresponding
boundaries of `C`. -/
private def towerBoundaryBasis (k j : ι) :
    Basis (Fin (finrank L (LinearMap.range (C.d k j).hom) * m)) F
      (LinearMap.range (D.d k j).hom) :=
  have : Module.Finite F (D.X k) := .of_basis (e k)
  basisOfLinearIndependentOfCardEqFinrank' (fun x ↦ ⟨_, towerVec_mem_range hd k j x⟩)
    (LinearIndependent.of_comp (LinearMap.range (D.d k j).hom).subtype
      (linearIndependent_towerVec k j))
    (by rw [Fintype.card_fin, finrank_range_d_eq_mul_of_toMatrix_eq_leftMulMatrix β
      (toMatrix_d_eq_leftMulMatrix hd k j)])

private theorem coe_towerBoundaryBasis (k j : ι) (x) :
    (towerBoundaryBasis hd k j x : D.X j) =
      towerVec β c e j (fun l ↦ (chosenBoundaryBasis C c k j l : C.X j)) x := by
  simp [towerBoundaryBasis]

/-- Appending two families of transported vectors, in the order of `finProdFinEquiv`. -/
private theorem append_towerVec (j : ι) {p q N : ℕ} (hN : N = p + q) (hNm : N * m = p * m + q * m)
    (u : Fin p → C.X j) (w : Fin q → C.X j) (k : Fin N) (a : Fin m) :
    Fin.append (towerVec β c e j u) (towerVec β c e j w)
        (Fin.cast hNm (finProdFinEquiv (k, a))) =
      towerEquiv β c e j (β a • Fin.append u w (Fin.cast hN k)) := by
  subst hN
  induction k using Fin.addCases with
  | left k =>
    have : Fin.cast hNm (finProdFinEquiv (Fin.castAdd q k, a)) =
        Fin.castAdd (q * m) (finProdFinEquiv (k, a)) := Fin.ext (by simp)
    simp [this, towerVec]
  | right k =>
    have : Fin.cast hNm (finProdFinEquiv (Fin.natAdd p k, a)) =
        Fin.natAdd (p * m) (finProdFinEquiv (k, a)) := Fin.ext (by simp; ring)
    simp [this, towerVec]

include hd in
/-- The bracket of `D` in degree `j` for the transported boundary bases and lifts is the norm of
the bracket of `C` for the chosen boundary bases and lifts. -/
private theorem torsionBracket_towerBoundaryBasis {i j k : ι} (hi : cs.prev j = i)
    (hk : cs.next j = k) (h : C.ExactAt j) (hD : D.ExactAt j) :
    torsionBracket e hi hk hD (towerBoundaryBasis hd i j) (towerBoundaryBasis hd j k)
        (towerVec β c e j (chosenBoundaryLift C c j k))
        (fun x ↦ by rw [d_towerVec_chosenBoundaryLift hd, coe_towerBoundaryBasis]) =
      Algebra.norm F (torsionBracket c hi hk h (chosenBoundaryBasis C c i j)
        (chosenBoundaryBasis C c j k) (chosenBoundaryLift C c j k)
        (chosenBoundaryLift_spec C c j k)) := by
  have hn := eq_add_of_exactAt c hi hk h (chosenBoundaryBasis C c i j) (chosenBoundaryBasis C c j k)
  have hnm : n j * m = finrank L (LinearMap.range (C.d i j).hom) * m +
      finrank L (LinearMap.range (C.d j k).hom) * m := by rw [hn, add_mul]
  set V := Fin.append (fun l ↦ (chosenBoundaryBasis C c i j l : C.X j))
    (chosenBoundaryLift C c j k) ∘ Fin.cast hn
  have hfam : Fin.append (fun x ↦ (towerBoundaryBasis hd i j x : D.X j))
      (towerVec β c e j (chosenBoundaryLift C c j k)) ∘ Fin.cast hnm =
      (towerBasis β c j).semilinearMap (RingHom.id F) (e j) ∘
        fun x ↦ β (finProdFinEquiv.symm x).2 • V (finProdFinEquiv.symm x).1 := by
    funext x
    obtain ⟨⟨l, a⟩, rfl⟩ := finProdFinEquiv.surjective x
    have hb : (fun x ↦ (towerBoundaryBasis hd i j x : D.X j)) =
        towerVec β c e j fun l ↦ (chosenBoundaryBasis C c i j l : C.X j) :=
      funext (coe_towerBoundaryBasis hd i j)
    simp only [Function.comp_apply, hb, append_towerVec j hn hnm,
      semilinearMap_towerBasis, LinearEquiv.coe_coe, Equiv.symm_apply_apply, V]
  rw [torsionBracket_eq_det_append e _ _ _ _ _ _ _ hnm,
    torsionBracket_eq_det_append c _ _ _ _ _ _ _ hn,
    hfam, Basis.det_comp_semilinearMap, RingHom.id_apply, towerBasis, Basis.det_reindex,
    ← Basis.det_smulTower' β]
  congr 1
  funext x
  simp only [Function.comp_apply, Equiv.symm_apply_apply, V]

end Field

section Graded

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {m : ℕ} {β : Basis (Fin m) F L}
  {C : ChainComplex (ModuleCat L) ℤ} {n : ℤ → ℕ} {c : ∀ i, Basis (Fin (n i)) L (C.X i)}
  {D : ChainComplex (ModuleCat F) ℤ} {e : ∀ i, Basis (Fin (n i * m)) F (D.X i)}

/-- **Restriction of scalars of the torsion.** Let `L` be a field extension of `F` with an ordered
basis `β a`, `a : Fin m`, and let `D` be a complex of vector spaces over `F` with bases `e i` in
which the matrix of each differential is obtained from the matrix of the corresponding differential
of `C` in the bases `c i` by replacing each entry `x` with the matrix of multiplication by `x` in
the basis `β`, the indices `(k, a)` being ordered by `finProdFinEquiv`; that is, `(D, e)` is the
restriction of scalars of `(C, c)` to `F`, based by the vectors `β a • c i k`. Then the torsion of
`D` is the norm of the torsion of `C`. This holds for every complex: `D` is acyclic exactly when
`C` is, and both torsions are `0` otherwise. -/
theorem norm_reidemeisterTorsion
    (hd : ∀ i, LinearMap.toMatrix (e (i + 1)) (e i) (D.d (i + 1) i).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ F
        ((LinearMap.toMatrix (c (i + 1)) (c i) (C.d (i + 1) i).hom).map
          (Algebra.leftMulMatrix β)))) :
    Algebra.norm F (C.reidemeisterTorsion c) = D.reidemeisterTorsion e := by
  symm
  have hd' : ∀ i j, (ComplexShape.down ℤ).Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ F
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))) :=
    fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      exact hd j
  have : Module.Finite F L := .of_basis β
  have hm : m ≠ 0 := (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  have hnD : {i | n i * m ≠ 0} = {i | n i ≠ 0} := by
    ext i
    simp [hm]
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · rw [reidemeisterTorsion_of_not_finite _ _ hn,
      reidemeisterTorsion_of_not_finite _ _ (hnD ▸ hn), Algebra.norm_zero]
  have hDC : D.Acyclic ↔ C.Acyclic := acyclic_iff_of_toMatrix_eq_leftMulMatrix β hd'
  by_cases h : C.Acyclic
  swap
  · rw [reidemeisterTorsion_of_not_acyclic C c h,
      reidemeisterTorsion_of_not_acyclic D e (mt hDC.1 h), Algebra.norm_zero]
  have hD := hDC.2 h
  -- The norm as a homomorphism of monoids with zero, to commute with integer powers.
  let N : L →*₀ F := { Algebra.norm F with map_zero' := Algebra.norm_zero }
  let b (j : ℤ) := chosenBoundaryBasis C c (j + 1) j
  let s (j : ℤ) := chosenBoundaryLift C c (j + 1) j
  have hs (j : ℤ) := chosenBoundaryLift_spec C c (j + 1) j
  rw [reidemeisterTorsion_eq_finprod hn h b s hs,
    reidemeisterTorsion_eq_finprod (hnD ▸ hn) hD (fun j ↦ towerBoundaryBasis hd' (j + 1) j)
      (fun j ↦ towerVec β c e (j + 1) (chosenBoundaryLift C c (j + 1) j))
      (fun j x ↦ by rw [d_towerVec_chosenBoundaryLift hd', coe_towerBoundaryBasis])]
  refine Eq.trans (finprod_congr fun j ↦ ?_) (MonoidHom.map_finprod (N : L →* F)
    (hasFiniteMulSupport_torsionBracket hn h b s hs)).symm
  rw [torsionBracket_towerBoundaryBasis hd' _ _ (h (j + 1)) (hD (j + 1))]
  exact (map_zpow₀ N _ _).symm

end Graded

section Periodic

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {m : ℕ} {β : Basis (Fin m) F L}
  {C : HomologicalComplex (ModuleCat L) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
  {c : ∀ i, Basis (Fin (n i)) L (C.X i)}
  {D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
  {e : ∀ i, Basis (Fin (n i * m)) F (D.X i)}

/-- **Restriction of scalars of the torsion of a two-periodic complex.** Let `L` be a field
extension of `F` with an ordered basis `β a`, `a : Fin m`, and let `(D, e)` be a based two-periodic
complex over `F` in which the matrices of the differentials are obtained from those of the based
two-periodic complex `(C, c)` over `L` by replacing each entry `x` with the matrix of multiplication
by `x` in the basis `β`, the indices `(k, a)` being ordered by `finProdFinEquiv`; that is, `(D, e)`
is the restriction of scalars of `(C, c)` to `F`, based by the vectors `β a • c i k`. Then the
torsion of `D` is the norm of the torsion of `C`, with no sign. This holds for every complex: `D` is
acyclic exactly when `C` is, and both torsions are `0` otherwise. -/
theorem norm_parityTorsion
    (hd : ∀ i j, LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ F
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β)))) :
    Algebra.norm F (C.parityTorsion c) = D.parityTorsion e := by
  have hd' : ∀ i j, (ComplexShape.up (ZMod 2)).Rel i j → _ := fun i j _ ↦ hd i j
  have : Module.Finite F L := .of_basis β
  have hDC : D.Acyclic ↔ C.Acyclic := acyclic_iff_of_toMatrix_eq_leftMulMatrix β hd'
  by_cases h : C.Acyclic
  swap
  · rw [parityTorsion_of_not_acyclic C c h, parityTorsion_of_not_acyclic D e (mt hDC.1 h),
      Algebra.norm_zero]
  have hD := hDC.2 h
  -- Compute the torsion of `D` with the transported chosen boundary bases and lifts of `C`; each
  -- bracket of `D` is then the norm of the corresponding bracket of `C`.
  rw [parityTorsion_eq h (chosenBoundaryBasis C c 1 0) (chosenBoundaryBasis C c 0 1) _
      (chosenBoundaryLift_spec C c 0 1) _ (chosenBoundaryLift_spec C c 1 0),
    parityTorsion_eq hD (towerBoundaryBasis hd' 1 0) (towerBoundaryBasis hd' 0 1)
      (towerVec β c e 0 (chosenBoundaryLift C c 0 1))
      (fun x ↦ by rw [d_towerVec_chosenBoundaryLift hd', coe_towerBoundaryBasis])
      (towerVec β c e 1 (chosenBoundaryLift C c 1 0))
      (fun x ↦ by rw [d_towerVec_chosenBoundaryLift hd', coe_towerBoundaryBasis]),
    torsionBracket_towerBoundaryBasis hd' _ _ (h 1) (hD 1),
    torsionBracket_towerBoundaryBasis hd' _ _ (h 0) (hD 0)]
  let N : L →*₀ F := { Algebra.norm F with map_zero' := Algebra.norm_zero }
  exact (map_mul N _ _).trans (congrArg _ (map_inv₀ N _))

end Periodic

section Componentwise

/-! ### Componentwise torsion -/

attribute [local instance] Ideal.Quotient.field

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ} {β : Basis (Fin m) A B}
  {QA QB : Type*} [CommRing QA] [CommRing QB] [Algebra A QA] [Algebra B QB] [Algebra QA QB]
  [Algebra A QB] [IsScalarTower A QA QB] [IsScalarTower A B QB] {β' : Basis (Fin m) QA QB}

variable {ι : Type*} {cs : ComplexShape ι} {C : HomologicalComplex (ModuleCat B) cs}
  {n : ι → ℕ} {c : ∀ i, Basis (Fin (n i)) B (C.X i)} {D : HomologicalComplex (ModuleCat A) cs}
  {e : ∀ i, Basis (Fin (n i * m)) A (D.X i)}

/-- If `(D, e)` is the restriction of scalars of `(C, c)` along `β`, then for every ideal `p` of
`QA` the coordinate base change of `D` to `QA ⧸ p` is the restriction of scalars, along the
reduction of `β'`, of the coordinate base change of `C` to `QB ⧸ p QB`. -/
private theorem toMatrix_matrixBaseChange_quotient (hβ' : ∀ a, β' a = algebraMap B QB (β a))
    (p : Ideal QA) {i j : ι}
    (hd : LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ A
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β)))) :
    LinearMap.toMatrix (D.matrixBaseChangeBasis e ((Ideal.Quotient.mk p).comp (algebraMap A QA)) i)
        (D.matrixBaseChangeBasis e ((Ideal.Quotient.mk p).comp (algebraMap A QA)) j)
        ((D.matrixBaseChange e ((Ideal.Quotient.mk p).comp (algebraMap A QA))).d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ (QA ⧸ p)
        ((LinearMap.toMatrix
          (C.matrixBaseChangeBasis c
            ((Ideal.Quotient.mk (p.map (algebraMap QA QB))).comp (algebraMap B QB)) i)
          (C.matrixBaseChangeBasis c
            ((Ideal.Quotient.mk (p.map (algebraMap QA QB))).comp (algebraMap B QB)) j)
          ((C.matrixBaseChange c
            ((Ideal.Quotient.mk (p.map (algebraMap QA QB))).comp (algebraMap B QB))).d i j).hom).map
          (Algebra.leftMulMatrix (β'.quotient p)))) := by
  rw [toMatrix_matrixBaseChange_d, toMatrix_matrixBaseChange_d, hd]
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.comp_apply, Matrix.map_apply,
    RingHom.comp_apply,
    Algebra.leftMulMatrix_map β' (β'.quotient p) (Ideal.Quotient.mk _) (Ideal.Quotient.mk _)
      (fun r ↦ (Ideal.Quotient.algebraMap_quotient_map_quotient r).symm)
      (Basis.quotient_apply β' _),
    Algebra.leftMulMatrix_map β β' (algebraMap A QA) (algebraMap B QB)
      (fun r ↦ by rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A QA QB])
      hβ']

variable [IsArtinianRing QB] [IsReduced QB]

/-- For `m > 0`, if distinct primes of `QB` lie over distinct primes of `QA` and `QB` is free over
`QA` on `β'`, then the extension of a maximal ideal `p` of `QA` to `QB` is a maximal ideal, the
unique prime of `QB` over `p`: it is proper, since `QB ⧸ p QB` has the basis `β'.quotient p` of
size `m`. -/
private theorem isMaximal_map_of_injective_comap (β' : Basis (Fin m) QA QB) (hm : 0 < m)
    (hQ : Function.Injective (PrimeSpectrum.comap (algebraMap QA QB))) (p : MaximalSpectrum QA) :
    (p.asIdeal.map (algebraMap QA QB)).IsMaximal :=
  IsArtinianRing.isMaximal_map_of_injective_comap _ hQ fun h ↦
    (β'.quotient p.asIdeal).ne_zero ⟨0, hm⟩ <| by
      rw [Basis.quotient_apply, Ideal.Quotient.eq_zero_iff_mem, h]
      trivial

variable [IsArtinianRing QA] [IsReduced QA]

variable {C : ChainComplex (ModuleCat B) ℤ} {n : ℤ → ℕ} {c : ∀ i, Basis (Fin (n i)) B (C.X i)}
  {D : ChainComplex (ModuleCat A) ℤ} {e : ∀ i, Basis (Fin (n i * m)) A (D.X i)}

/-- **Restriction of scalars of the componentwise torsion.** Let `B` be an `A`-algebra with an
ordered basis `β a`, `a : Fin m`, and let `(D, e)` be the restriction of scalars of a based complex
`(C, c)` over `B` to `A`, based by the vectors `β a • c i k` as in
`HomologicalComplex.norm_reidemeisterTorsion`. Let `QA` and `QB` be reduced Artinian algebras over
`A` and `B`, such as total rings of fractions, with `QB` a `QA`-algebra that is free on the image
`β'` of `β`. If distinct primes of `QB` lie over distinct primes of `QA`, then the componentwise
torsion of `D` in `QA` is the norm of the componentwise torsion of `C` in `QB`.

Under this hypothesis, over each residue field `QA ⧸ p` the ring `QB ⧸ p QB` is a single residue
field of `QB`, finite over `QA ⧸ p`, and in that component the formula is
`HomologicalComplex.norm_reidemeisterTorsion`. In particular a component of the torsion of `D`
vanishes exactly when the component of the torsion of `C` above it does. -/
theorem norm_componentwiseReidemeisterTorsion
    (hd : ∀ i, LinearMap.toMatrix (e (i + 1)) (e i) (D.d (i + 1) i).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ A
        ((LinearMap.toMatrix (c (i + 1)) (c i) (C.d (i + 1) i).hom).map
          (Algebra.leftMulMatrix β))))
    (hβ' : ∀ a, β' a = algebraMap B QB (β a))
    (hQ : Function.Injective (PrimeSpectrum.comap (algebraMap QA QB))) :
    Algebra.norm QA (C.componentwiseReidemeisterTorsion c (algebraMap B QB)) =
      D.componentwiseReidemeisterTorsion e (algebraMap A QA) := by
  refine eq_componentwiseReidemeisterTorsion_iff.2 fun p ↦ ?_
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · -- For `m = 0` the ring `QB` and all terms of `D` are zero, and both sides are `1`.
    rw [reidemeisterTorsion_eq_one fun i ↦ mul_zero (n i), Algebra.norm_eq_matrix_det β',
      Matrix.det_isEmpty, map_one]
  have : Module.Free QA QB := .of_basis β'
  have hJ := isMaximal_map_of_injective_comap β' hm hQ p
  rw [← TauCeti.Algebra.norm_quotient_mk,
    mk_componentwiseReidemeisterTorsion C c _ ⟨_, hJ⟩]
  -- In the component over `p`, `D` is the restriction of scalars of the component of `C` over
  -- `p QB`, based by the reduction of `β`.
  exact norm_reidemeisterTorsion fun i ↦ toMatrix_matrixBaseChange_quotient hβ' p.asIdeal (hd i)

variable {C : HomologicalComplex (ModuleCat B) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
  {c : ∀ i, Basis (Fin (n i)) B (C.X i)}
  {D : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {e : ∀ i, Basis (Fin (n i * m)) A (D.X i)}

/-- **Restriction of scalars of the componentwise torsion of a two-periodic complex.** Let `B` be
an `A`-algebra with an ordered basis `β a`, `a : Fin m`, and let `(D, e)` be the restriction of
scalars of a based two-periodic complex `(C, c)` over `B` to `A`, based by the vectors
`β a • c i k` as in `HomologicalComplex.norm_parityTorsion`. Let `QA` and `QB` be reduced Artinian
algebras over `A` and `B`, such as total rings of fractions, with `QB` a `QA`-algebra that is free
on the image `β'` of `β`. If distinct primes of `QB` lie over distinct primes of `QA`, then the
componentwise torsion of `D` in `QA` is the norm of the componentwise torsion of `C` in `QB`.

In each residue field `QA ⧸ p` the formula is `HomologicalComplex.norm_parityTorsion` for the
single residue field `QB ⧸ p QB` of `QB` above it. In particular a component of the torsion of `D`
vanishes exactly when the component of the torsion of `C` above it does. -/
theorem norm_componentwiseParityTorsion
    (hd : ∀ i j, LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ A
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))))
    (hβ' : ∀ a, β' a = algebraMap B QB (β a))
    (hQ : Function.Injective (PrimeSpectrum.comap (algebraMap QA QB))) :
    Algebra.norm QA (C.componentwiseParityTorsion c (algebraMap B QB)) =
      D.componentwiseParityTorsion e (algebraMap A QA) := by
  refine eq_componentwiseParityTorsion_iff.2 fun p ↦ ?_
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · -- For `m = 0` the ring `QB` and all terms of `D` are zero, and both sides are `1`.
    rw [parityTorsion_eq_one (mul_zero (n 0)) (mul_zero (n 1)), Algebra.norm_eq_matrix_det β',
      Matrix.det_isEmpty, map_one]
  have : Module.Free QA QB := .of_basis β'
  have hJ := isMaximal_map_of_injective_comap β' hm hQ p
  rw [← TauCeti.Algebra.norm_quotient_mk, mk_componentwiseParityTorsion C c _ ⟨_, hJ⟩]
  exact norm_parityTorsion fun i j ↦ toMatrix_matrixBaseChange_quotient hβ' p.asIdeal (hd i j)

end Componentwise

end HomologicalComplex
