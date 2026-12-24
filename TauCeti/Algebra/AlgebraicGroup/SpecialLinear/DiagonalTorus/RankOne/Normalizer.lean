/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Smooth.Pi
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# The scheme normalizer of the diagonal torus of `SL₂`

Let `T` be the diagonal torus of `SL₂` over a field `k`, and let `N(T)` be its normalizer, a closed
subgroup scheme. This file computes the points of `N(T)` with values in every `k`-algebra `A`: they
are the matrices `[[a, b], [c, d]]` with `a b = 0` and `c d = 0`. These equations come from
conjugating the generic diagonal matrix `diag(X, X⁻¹)` over the Laurent polynomials `A[X;X⁻¹]`.

For such a matrix `a d` is an idempotent. Where it equals `1` the matrix is diagonal, and where it
vanishes the matrix is the product of a diagonal matrix and `w⁻¹`, for the Weyl point
`w = [[0, -1], [1, 0]]`. So a function on `SL₂` that vanishes on `T` and on `T w⁻¹` vanishes on
`N(T)`, and the coordinate ring of `N(T)` embeds into two copies of the coordinate ring of `T`.
Hence `N(T)` is smooth over every field, including fields of characteristic two. Since `a d` is `1`
at the identity and `0` at `w`, `N(T)` is not connected.

The rational points of the normalizer in `SLₙ` are computed for all `n` in
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Normalizer`. Smoothness is a statement
about the equations of `N(T)` and does not follow from the rational points.

## Main declarations

* `TauCeti.SpecialLinear.mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff`:
  the points of `N(T)` with values in a `k`-algebra.
* `TauCeti.SpecialLinear.smoothCommHopfAlgProperty_normalizer_diagonalTorusDefiningIdeal_one`:
  `N(T)` is smooth.
* `TauCeti.SpecialLinear.not_connectedSpace_quotient_normalizer_diagonalTorusDefiningIdeal_one`:
  `N(T)` is not connected.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.j for the normalizer functor.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §24.1 and §26.3.
-/

public section

open CategoryTheory WithConv Matrix
open scoped MatrixGroups

namespace TauCeti.SpecialLinear

universe u w

variable {k : Type u} [Field k]

/-- Extending scalars maps the matrix entries of a point of `SL₂`. -/
private theorem pointsMulEquiv_mapValue_apply {A B : Type*} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A))
    (i j : Fin 2) :
    pointsMulEquiv (R := k) (A := B) 2 (AlgHom.mapValue φ g) i j =
      φ (pointsMulEquiv (R := k) (A := A) 2 g i j) := by
  rw [pointsMulEquiv_mapValue, SpecialLinearGroup.map_apply_coe, map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

/-- The difference `X - X⁻¹` in `A[X;X⁻¹]` kills no nonzero constant. -/
private theorem eq_zero_of_C_mul_T_sub_T_eq_zero {A : Type*} [CommRing A] {a : A}
    (ha : LaurentPolynomial.C a * (.T 1 - .T (-1)) = 0) : a = 0 := by
  rw [mul_sub, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T] at ha
  have hcoeff := congrArg (fun p : LaurentPolynomial A ↦ p.coeff 1) ha
  simpa [-LaurentPolynomial.single_eq_C_mul_T] using hcoeff

/-- Conjugation by a point of `SL₂` with matrix `[[a, b], [c, d]]` sends a point of the diagonal
torus with matrix `diag(t, s)` into the torus exactly when `a b (s - t) = 0` and
`c d (t - s) = 0`. -/
private theorem conj_mem_diagonalTorus_iff {A C : Type w} [CommRing A] [Algebra k A] [CommRing C]
    [Algebra k C] (φ : A →ₐ[k] C)
    (g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A))
    {h : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k C)}
    (hh : h ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k) (CommAlgCat.of k C)) :
    HopfAlgebra.mapPoints (CommAlgCat.ofHom φ) g * h *
        (HopfAlgebra.mapPoints (CommAlgCat.ofHom φ) g)⁻¹ ∈
          CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
            (diagonalTorusDefiningIdeal 1 k) (CommAlgCat.of k C) ↔
      φ (pointsMulEquiv (R := k) (A := A) 2 g 0 0 * pointsMulEquiv (R := k) (A := A) 2 g 0 1) *
          (pointsMulEquiv (R := k) (A := C) 2 h 1 1 -
            pointsMulEquiv (R := k) (A := C) 2 h 0 0) = 0 ∧
        φ (pointsMulEquiv (R := k) (A := A) 2 g 1 0 * pointsMulEquiv (R := k) (A := A) 2 g 1 1) *
          (pointsMulEquiv (R := k) (A := C) 2 h 0 0 -
            pointsMulEquiv (R := k) (A := C) 2 h 1 1) = 0 := by
  rw [mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff] at hh ⊢
  have hφ : pointsMulEquiv (R := k) (A := C) 2 (HopfAlgebra.mapPoints (CommAlgCat.ofHom φ) g) =
      SpecialLinearGroup.map φ.toRingHom (pointsMulEquiv (R := k) (A := A) 2 g) := by
    rw [HopfAlgebra.mapPoints_apply, ← AlgHom.mapValue_apply]
    exact pointsMulEquiv_mapValue k 2 φ g
  rw [map_mul, map_mul, map_inv, hφ]
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_) <;>
    simp [Matrix.mul_apply, SpecialLinearGroup.SL2_inv_expl, hh.1, hh.2] <;> ring

/-- **The points of the normalizer of the diagonal torus of `SL₂`.** Over every `k`-algebra `A`, a
matrix `[[a, b], [c, d]]` normalizes the diagonal torus exactly when `a b = 0` and `c d = 0`. Over
a domain these are the diagonal and the antidiagonal matrices; in general `a d` is an idempotent
of `A` that decomposes the matrix into a diagonal and an antidiagonal part. -/
theorem mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff
    {A : Type (max u w)} [CommRing A] [Algebra k A]
    (g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
        (diagonalTorusDefiningIdeal 1 k).normalizer (CommAlgCat.of k A) ↔
      pointsMulEquiv (R := k) (A := A) 2 g 0 0 * pointsMulEquiv (R := k) (A := A) 2 g 0 1 = 0 ∧
        pointsMulEquiv (R := k) (A := A) 2 g 1 0 * pointsMulEquiv (R := k) (A := A) 2 g 1 1 =
          0 := by
  let M := pointsMulEquiv (R := k) (A := A) 2 g
  constructor
  · intro hg
    -- Conjugate the diagonal matrix `diag(X, X⁻¹)` over the Laurent polynomials `A[X;X⁻¹]`.
    let φ : A →ₐ[k] LaurentPolynomial A := (Algebra.ofId A (LaurentPolynomial A)).restrictScalars k
    let t : (LaurentPolynomial A)ˣ := ⟨.T 1, .T (-1),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
    let h := (pointsMulEquiv (R := k) (A := LaurentPolynomial A) 2).symm
      (SpecialLinearGroup.diag2nUnit (zero_ne_one' (Fin 2)) t)
    have hh : h ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
        (diagonalTorusDefiningIdeal 1 k) (CommAlgCat.of k (LaurentPolynomial A)) := by
      rw [mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff, MulEquiv.apply_symm_apply]
      simp
    have hconj := (conj_mem_diagonalTorus_iff φ g hh).mp
      (((HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff.{u, u, w}
        (diagonalTorusDefiningIdeal 1 k) (CommAlgCat.of k A) g).mp hg _ _ h).mp hh)
    rw [MulEquiv.apply_symm_apply] at hconj
    have hφ (a : A) : φ a = LaurentPolynomial.C a := by
      simp [φ, Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]
    simp only [SpecialLinearGroup.diag2nUnit_coe, diagonal_apply] at hconj
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, hφ, t, Units.inv_mk] at hconj
    exact ⟨eq_zero_of_C_mul_T_sub_T_eq_zero (by linear_combination -hconj.1),
      eq_zero_of_C_mul_T_sub_T_eq_zero hconj.2⟩
  · intro h
    have hdet := M.det_coe
    rw [det_fin_two] at hdet
    refine HopfIdeal.mem_quotientPointsSubgroup_normalizer_of_conj_mem.{u, u, w} _ _ _ ?_ ?_
    · rintro ⟨C⟩ φ x hx
      exact (conj_mem_diagonalTorus_iff φ.hom g hx).mpr (by simp [h])
    · rintro ⟨C⟩ φ x hx
      -- The inverse matrix `[[d, -b], [-c, a]]` satisfies the same two equations.
      have h₁ : M 1 1 * M 0 1 = 0 := by
        linear_combination (-(M 0 1 * M 1 1)) * hdet + M 1 1 ^ 2 * h.1 - M 0 1 ^ 2 * h.2
      have h₂ : M 1 0 * M 0 0 = 0 := by
        linear_combination (-(M 0 0 * M 1 0)) * hdet - M 1 0 ^ 2 * h.1 + M 0 0 ^ 2 * h.2
      have hinv := (conj_mem_diagonalTorus_iff φ.hom g⁻¹ hx).mpr (by
        rw [map_inv, SpecialLinearGroup.SL2_inv_expl]
        simp [-map_mul, M, h₁, h₂])
      rwa [map_inv, inv_inv] at hinv

/-- The generic point of the closed subgroup of `SL₂` cut out by a Hopf ideal, with values in its
coordinate ring. -/
private noncomputable def genericPoint (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2)
      (CommAlgCat.of k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I)) :=
  toConv ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k 2) I).hom : _ →ₐ[k] _)

/-- The functions vanishing at the generic point are those in the Hopf ideal. -/
private theorem genericPoint_apply_eq_zero_iff {I : HopfIdeal k (coordinateHopfAlgebra k 2)}
    {x : coordinateHopfAlgebra k 2} : (genericPoint I).ofConv x = 0 ↔ x ∈ I :=
  CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ x

/-- The generic point of a closed subgroup belongs to that subgroup. -/
private theorem genericPoint_mem (I : HopfIdeal k (coordinateHopfAlgebra k 2)) :
    genericPoint I ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2) I
      (CommAlgCat.of k _) :=
  (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun _ ↦
    genericPoint_apply_eq_zero_iff.mpr

/-- Every point of a closed subgroup of `SL₂` is a specialization of its generic point. -/
private theorem exists_mapValue_genericPoint_eq {I : HopfIdeal k (coordinateHopfAlgebra k 2)}
    {A : Type w} [CommRing A] [Algebra k A]
    {g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2) I
      (CommAlgCat.of k A)) :
    ∃ r : CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I →ₐ[k] A,
      AlgHom.mapValue r (genericPoint I) = g := by
  obtain ⟨r, rfl⟩ := hg
  exact ⟨r.ofConv, (AlgHom.mapValue_apply _ _).trans
    (CommHopfAlgCat.quotientPointsHom_apply _ _ _ r).symm⟩

/-- The Weyl point of `SL₂`, viewed as a point with values in a `k`-algebra. -/
private noncomputable abbrev weylPointOf (k : Type u) [Field k] (A : Type w) [CommRing A]
    [Algebra k A] :
    HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A) :=
  AlgHom.mapValue (H := coordinateHopfAlgebra k 2) (Algebra.ofId k A) (weylPoint k)

/-- Extending scalars preserves the Weyl point. -/
private theorem mapValue_weylPointOf {A : Type*} [CommRing A] [Algebra k A] {B : Type*}
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    AlgHom.mapValue φ (weylPointOf k A) = weylPointOf k B := by
  rw [weylPointOf, weylPointOf, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
    AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc,
    Subsingleton.elim (φ.comp (Algebra.ofId k A))]

/-- Multiplying a diagonal point of `SL₂` by `w⁻¹` gives a point of the normalizer of the diagonal
torus. -/
private theorem genericPoint_mul_mem_normalizer :
    genericPoint (diagonalTorusDefiningIdeal 1 k) * (weylPointOf k _)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
        (diagonalTorusDefiningIdeal 1 k).normalizer (CommAlgCat.of k _) := by
  have h := (mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff k _).mp
    (genericPoint_mem (diagonalTorusDefiningIdeal 1 k))
  rw [mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff.{u, u}, map_mul,
    map_inv, pointsMulEquiv_mapValue_weylPoint]
  simp [Matrix.mul_apply, SpecialLinearGroup.SL2_inv_expl, h.1, h.2]

/-- A function vanishing on `T w⁻¹` vanishes at every antidiagonal point of `SL₂`. -/
private theorem apply_eq_zero_of_apply_diag_eq_zero {x : coordinateHopfAlgebra k 2}
    (hx : (genericPoint (diagonalTorusDefiningIdeal 1 k) * (weylPointOf k _)⁻¹).ofConv x = 0)
    {A : Type w} [CommRing A] [Algebra k A]
    {g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A)}
    (h00 : pointsMulEquiv (R := k) (A := A) 2 g 0 0 = 0)
    (h11 : pointsMulEquiv (R := k) (A := A) 2 g 1 1 = 0) : g.ofConv x = 0 := by
  -- The point `g w` is diagonal, so `g` is a specialization of `t w⁻¹`.
  have hT : g * weylPointOf k _ ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k) (CommAlgCat.of k _) := by
    rw [mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff, map_mul,
      pointsMulEquiv_mapValue_weylPoint]
    simp [Matrix.mul_apply, h00, h11]
  obtain ⟨r, hr⟩ := exists_mapValue_genericPoint_eq hT
  have hgr : AlgHom.mapValue r (genericPoint _ * (weylPointOf k _)⁻¹) = g := by
    rw [map_mul, map_inv, hr, mapValue_weylPointOf, mul_inv_cancel_right]
  rw [← hgr, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hx, map_zero]

/-- A function on `SL₂` vanishes on the normalizer of the diagonal torus `T` as soon as it vanishes
on `T` and on `T w⁻¹`: a point of the normalizer splits, according to the idempotent `a d`, into a
point of `T` and a point of `T w⁻¹`. -/
private theorem apply_eq_zero_of_mem_normalizer {x : coordinateHopfAlgebra k 2}
    (hx : (genericPoint (diagonalTorusDefiningIdeal 1 k)).ofConv x = 0)
    (hx' : (genericPoint (diagonalTorusDefiningIdeal 1 k) * (weylPointOf k _)⁻¹).ofConv x = 0)
    {A : Type u} [CommRing A] [Algebra k A]
    {g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k 2) (CommAlgCat.of k A)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k).normalizer (CommAlgCat.of k A)) :
    g.ofConv x = 0 := by
  let M := pointsMulEquiv (R := k) (A := A) 2 g
  obtain ⟨hab, hcd⟩ :=
    (mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff.{u, u} g).mp hg
  have hdet := M.det_coe
  rw [det_fin_two] at hdet
  -- The value `g x` lies in `(e)` when the point `g` modulo `e` kills `x`.
  have hmem {e : A} (h : (AlgHom.mapValue (Ideal.Quotient.mkₐ k (.span {e})) g).ofConv x = 0) :
      e ∣ g.ofConv x := by
    rwa [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_dvd] at h
  have hentry {e : A} {i j : Fin 2} (h : e ∣ M i j) :
      pointsMulEquiv (R := k) (A := A ⧸ Ideal.span {e}) 2
        (AlgHom.mapValue (Ideal.Quotient.mkₐ k (.span {e})) g) i j = 0 := by
    rwa [pointsMulEquiv_mapValue_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_dvd]
  -- Modulo `1 - a d` the point `g` is diagonal, and modulo `a d` it is antidiagonal.
  obtain ⟨y, hy⟩ := hmem (e := 1 - M 0 0 * M 1 1) <|
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp
      ((mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff k _).mpr
        ⟨hentry ⟨M 0 1, by linear_combination M 1 1 * hab⟩,
          hentry ⟨M 1 0, by linear_combination M 0 0 * hcd⟩⟩)
      x (genericPoint_apply_eq_zero_iff.mp hx)
  obtain ⟨z, hz⟩ := hmem (e := M 0 0 * M 1 1) <| apply_eq_zero_of_apply_diag_eq_zero hx'
    (hentry ⟨M 0 0, by linear_combination (-(M 0 0)) * hdet - M 1 0 * hab⟩)
    (hentry ⟨M 1 1, by linear_combination (-(M 1 1)) * hdet - M 0 1 * hcd⟩)
  linear_combination (M 0 0 * M 1 1) * hy + (1 - M 0 0 * M 1 1) * hz +
    (-((y + z) * M 0 0 * M 1 1)) * hdet - (y + z) * M 1 1 * M 1 0 * hab

/-- **The normalizer of the diagonal torus of `SL₂` is smooth**, over every field. -/
theorem smoothCommHopfAlgProperty_normalizer_diagonalTorusDefiningIdeal_one
    (k : Type u) [Field k] :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k).normalizer) := by
  let H := coordinateHopfAlgebra k 2
  let D : HopfIdeal k H := diagonalTorusDefiningIdeal 1 k
  have : Algebra.Smooth k (CommHopfAlgCat.quotient H D) := (smoothCommHopfAlgProperty_iff _).mp
    (torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal 1 k).smooth
  -- Restriction to `T` and to `T w⁻¹` embeds the coordinate ring of the normalizer into the
  -- product of two copies of the coordinate ring of `T`.
  have hmem {g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k _)}
      (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H D.normalizer
        (CommAlgCat.of k (CommHopfAlgCat.quotient H D))) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hg
  have hT := hmem (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H D.normalizer_le _
    (genericPoint_mem D))
  have hTw := hmem genericPoint_mul_mem_normalizer
  have : Algebra.Smooth k (Fin 2 → CommHopfAlgCat.quotient H D) := ⟨inferInstance, inferInstance⟩
  let f : CommHopfAlgCat.quotient H D.normalizer →ₐ[k] (Fin 2 → CommHopfAlgCat.quotient H D) :=
    AlgHom.pi ![(CommHopfAlgCat.liftQuotientPoint H D.normalizer _ _ hT).ofConv,
      (CommHopfAlgCat.liftQuotientPoint H D.normalizer _ _ hTw).ofConv]
  refine AlgHom.smoothCommHopfAlgProperty_of_injective f
    ((injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_)
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H D.normalizer y
  have hlift {g : HopfAlgebra.points (R := k) (H := H)
      (CommAlgCat.of k (CommHopfAlgCat.quotient H D))} (hg : ∀ x ∈ D.normalizer, g.ofConv x = 0)
      (h : (CommHopfAlgCat.liftQuotientPoint H D.normalizer _ g hg).ofConv
        ((CommHopfAlgCat.mkQuotient H D.normalizer).hom x) = 0) : g.ofConv x = 0 :=
    (CommHopfAlgCat.liftQuotientPoint_mk H D.normalizer _ g hg x).symm.trans h
  exact apply_eq_zero_of_mem_normalizer (hlift hT (congrFun hy 0)) (hlift hTw (congrFun hy 1))
    (genericPoint_mem D.normalizer)

/-- **The normalizer of the diagonal torus of `SL₂` is not connected**, over every field. -/
theorem not_connectedSpace_quotient_normalizer_diagonalTorusDefiningIdeal_one
    (k : Type u) [Field k] :
    ¬ ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2)
      (diagonalTorusDefiningIdeal 1 k).normalizer)) := by
  let N : HopfIdeal k (coordinateHopfAlgebra k 2) := (diagonalTorusDefiningIdeal 1 k).normalizer
  let M := pointsMulEquiv (R := k)
    (A := CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) N) 2 (genericPoint N)
  intro hconn
  have := PrimeSpectrum.nonempty_iff_nontrivial.mp hconn.toNonempty
  have hab := ((mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff.{u, u}
    (genericPoint N)).mp (genericPoint_mem N)).1
  have hdet := M.det_coe
  rw [det_fin_two] at hdet
  have he : IsIdempotentElem (M 0 0 * M 1 1) := by
    rw [IsIdempotentElem]
    linear_combination (M 0 0 * M 1 1) * hdet + M 1 1 * M 1 0 * hab
  -- The idempotent `a d` takes the value `1` at the identity and `0` at the Weyl point.
  have heval (g : Matrix.SpecialLinearGroup (Fin 2) k) (h01 : g 0 0 * g 0 1 = 0)
      (h10 : g 1 0 * g 1 1 = 0) :
      ∃ r : CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) N →ₐ[k] k,
        r (M 0 0 * M 1 1) = g 0 0 * g 1 1 := by
    obtain ⟨r, hr⟩ := exists_mapValue_genericPoint_eq (I := N)
      (g := (pointsMulEquiv (R := k) (A := k) 2).symm g)
      ((mem_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal_one_iff.{u, u} _).mpr
        (by rw [MulEquiv.apply_symm_apply]; exact ⟨h01, h10⟩))
    exact ⟨r, by rw [map_mul, ← pointsMulEquiv_mapValue_apply, ← pointsMulEquiv_mapValue_apply, hr,
      MulEquiv.apply_symm_apply]⟩
  rcases connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp hconn _ he with h | h
  · obtain ⟨r, hr⟩ := heval 1 (by simp) (by simp)
    simp [h] at hr
  · obtain ⟨r, hr⟩ := heval ((ModularGroup.S : SL(2, ℤ)) : SL(2, k)) (by simp) (by simp)
    simp [h] at hr

end TauCeti.SpecialLinear
