/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.FinitePresentation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Basic
public import TauCeti.Data.ZMod.RingHoms
public import TauCeti.RingTheory.Localization.Away.Quotient
public import TauCeti.RingTheory.Perfect.Colimit
public import TauCeti.RingTheory.WittVector.Truncated.MvPolynomial
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# The finite jet spaces of the Witt vector affine Grassmannian as perfections of affine schemes

Let `N < h`. On perfect rings `R` of characteristic `p`, the lattices in `W(R)[1/p]^ι` of
determinant `p ^ N` with a trivialization of their reduction over the truncated Witt vectors
`W_h(R)` are the pairs `(A, γ)` of a matrix `A` over `W_h(R)` in the determinant locus `V_{N,h}` and
`γ ∈ GL ι (W_h(R))` with `A * γ = A`
(`TauCeti.AffineGrassmannian.RigidifiedWittLattice.stabilizerEquiv`). This file shows that both
`V_{N,h}` and the space of these pairs are perfections of affine schemes of finite type over `𝔽_p`.

A matrix over `W_h(R)` is the family of the Witt coordinates of its entries, so matrices over `W_h`
are the points of an affine space, with a generic matrix over its coordinate ring. The Witt
coordinates `det₀, …, det_{h-1}` of the determinant and those of `A * γ - A` are polynomials in
these coordinates. The equations `det₀ = ⋯ = det_{N-1} = 0`, the invertibility of `det_N`, and for
pairs the equation `A * γ = A` and the invertibility of the determinant of `γ`, define finitely
presented algebras over any base ring `k`. On perfect algebras of characteristic `p` their points
are the determinant locus and the pairs `(A, γ)`. For `k = 𝔽_p`, maps to a perfect ring factor
uniquely through the perfection. On rings that are not perfect the models need not describe the
locus of matrices with determinant `p ^ N` times a unit.

## Main definitions

* `TauCeti.AffineGrassmannian.genericMatrix`: matrices over `W_h` with independent Witt coordinates.
* `TauCeti.AffineGrassmannian.DetLocusModel`, `TauCeti.AffineGrassmannian.StabilizerModel`: the
  coordinate algebras over `k` of the two loci, which are finitely presented.
* `TauCeti.AffineGrassmannian.detLocusModelEquiv`,
  `TauCeti.AffineGrassmannian.stabilizerModelEquiv`: their points in perfect `k`-algebras of
  characteristic `p`.
* `TauCeti.AffineGrassmannian.DetLocusPerfection`,
  `TauCeti.AffineGrassmannian.StabilizerPerfection`: the perfections of the two algebras over
  `ZMod p`.
* `TauCeti.AffineGrassmannian.detLocusPerfectionEquiv`,
  `TauCeti.AffineGrassmannian.stabilizerPerfectionEquiv`: their points in perfect rings of
  characteristic `p`.

## Main results

* `TauCeti.AffineGrassmannian.coe_detLocusPerfectionEquiv_comp`,
  `TauCeti.AffineGrassmannian.coe_stabilizerPerfectionEquiv_comp`: these descriptions are natural in
  the perfect ring.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Matrix MvPolynomial
open scoped TruncatedWittVector

namespace TauCeti.AffineGrassmannian

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] {N h : ℕ}

/-- The Witt coordinates of the determinant of the image of a matrix under `f` are the images of
those of its determinant. -/
private theorem coeff_det_map {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix ι ι (TruncatedWittVector p h R)) (m : Fin h) :
    (M.map (TruncatedWittVector.map h f)).det.coeff m = f (M.det.coeff m) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, TruncatedWittVector.map_coeff]

section Generic

variable {κ : Type*} (ι : Type*) (c : ι × ι → κ)

/-- The *generic matrix* over the truncated Witt vectors `W_h` of the polynomial ring on `κ × Fin h`
attached to `c : ι × ι → κ`: the `m`-th Witt coordinate of its `(i, j)` entry is the variable
`X (c (i, j), m)`. -/
noncomputable def genericMatrix (h : ℕ) :
    Matrix ι ι (TruncatedWittVector p h (MvPolynomial (κ × Fin h) k)) :=
  .of fun i j ↦ TruncatedWittVector.generic p h k (c (i, j))

variable {ι}

/-- The entries of a generic matrix are members of the generic family of truncated Witt vectors. -/
@[simp]
theorem genericMatrix_apply (i j : ι) :
    genericMatrix p k ι c h i j = TruncatedWittVector.generic p h k (c (i, j)) :=
  (rfl)

variable {c} {S : Type*} [CommRing S] [Algebra k S]

/-- A `k`-algebra map `f` sends the generic matrix to the matrix of the family attached to `f`. -/
theorem genericMatrix_map (f : MvPolynomial (κ × Fin h) k →ₐ[k] S) :
    (genericMatrix p k ι c h).map (TruncatedWittVector.map h (f : _ →+* S)) =
      .of fun i j ↦ TruncatedWittVector.piAlgHomEquiv p h k κ f (c (i, j)) :=
  Matrix.ext fun i j ↦ by
    rw [map_apply, genericMatrix_apply, TruncatedWittVector.map_generic, of_apply]

end Generic

section DetLocus

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The equations `det₀ = ⋯ = det_{N-1} = 0` in the Witt coordinates of the determinant of the
generic `ι × ι` matrix over `W_h`. -/
noncomputable def detLocusIdeal (N h : ℕ) : Ideal (MvPolynomial ((ι × ι) × Fin h) k) :=
  Ideal.span ((genericMatrix p k ι id h).det.coeff '' {m | (m : ℕ) < N})

/-- The ideal `detLocusIdeal` is generated by the first `N` Witt coordinates of the determinant of
the generic matrix. -/
theorem detLocusIdeal_def : detLocusIdeal p k ι N h =
    Ideal.span ((genericMatrix p k ι id h).det.coeff '' {m | (m : ℕ) < N}) :=
  (rfl)

/-- The ideal `detLocusIdeal` is finitely generated. -/
theorem fg_detLocusIdeal : (detLocusIdeal p k ι N h).FG :=
  Submodule.fg_span ((Set.toFinite _).image _)

/-- The coordinate algebra over `k` of the truncated determinant locus: the polynomial ring in the
Witt coordinates of an `ι × ι` matrix over `W_h`, modulo the coordinates `det₀, …, det_{N-1}` of its
determinant and with `det_N` inverted. -/
abbrev DetLocusModel (hNh : N < h) : Type _ :=
  Localization.Away (Ideal.Quotient.mk (detLocusIdeal p k ι N h)
    ((genericMatrix p k ι id h).det.coeff ⟨N, hNh⟩))

variable (hNh : N < h)

/-- The coordinate algebra of the truncated determinant locus is finitely presented. -/
instance finitePresentation_detLocusModel :
    Algebra.FinitePresentation k (DetLocusModel p k ι hNh) :=
  have := Algebra.FinitePresentation.quotient (R := k) (fg_detLocusIdeal p k ι (N := N) (h := h))
  inferInstance

variable (S : Type*) [CommRing S] [Algebra k S] [CharP S p] [PerfectRing S p]

/-- Algebra maps out of the polynomial ring in the Witt coordinates of an `ι × ι` matrix are
matrices over `W_h`. -/
private noncomputable def matrixEquiv :
    (MvPolynomial ((ι × ι) × Fin h) k →ₐ[k] S) ≃ Matrix ι ι (TruncatedWittVector p h S) :=
  (TruncatedWittVector.piAlgHomEquiv p h k (ι × ι)).trans <| (Equiv.curry _ _ _).trans Matrix.of

omit [Fintype ι] [DecidableEq ι] [CharP S p] [PerfectRing S p] in
private theorem matrixEquiv_apply (f : MvPolynomial ((ι × ι) × Fin h) k →ₐ[k] S) :
    matrixEquiv p k ι S f =
      (genericMatrix p k ι id h).map
        (TruncatedWittVector.map h (f : MvPolynomial ((ι × ι) × Fin h) k →+* S)) :=
  (genericMatrix_map p k (c := id) f).symm

/-- **Points of the truncated determinant locus.** For a perfect `k`-algebra `S` of characteristic
`p`, the `k`-algebra maps `DetLocusModel p k ι hNh → S` are the matrices over `W_h(S)` in the
determinant locus `V_{N,h}`. -/
noncomputable def detLocusModelEquiv :
    (DetLocusModel p k ι hNh →ₐ[k] S) ≃ detLocus ι (p : TruncatedWittVector p h S) N :=
  (IsLocalization.Away.quotientAlgHomEquiv (detLocusIdeal p k ι N h)
    ((genericMatrix p k ι id h).det.coeff ⟨N, hNh⟩)).trans <|
    (matrixEquiv p k ι S).subtypeEquiv fun f ↦ by
      rw [mem_detLocus_truncatedWittVector_iff hNh, matrixEquiv_apply, detLocusIdeal,
        Ideal.span_le, Set.image_subset_iff]
      simp [coeff_det_map, Set.subset_def, RingHom.mem_ker]

variable {S} in
/-- The Witt coordinates of the matrix of a point `g` of the truncated determinant locus are the
values of `g` at the variables. -/
@[simp]
theorem coeff_detLocusModelEquiv (g : DetLocusModel p k ι hNh →ₐ[k] S) (i j : ι) (m : Fin h) :
    ((detLocusModelEquiv p k ι hNh S g).val i j).coeff m =
      g (algebraMap (_ ⧸ detLocusIdeal p k ι N h) _ (Ideal.Quotient.mk _ (X ((i, j), m)))) :=
  (TruncatedWittVector.coeff_piAlgHomEquiv p h k (IsLocalization.Away.quotientAlgHomEquiv
    (detLocusIdeal p k ι N h) ((genericMatrix p k ι id h).det.coeff ⟨N, hNh⟩) g).val (i, j) m).trans
    (IsLocalization.Away.coe_quotientAlgHomEquiv_apply g _)

variable {S} {S' : Type*} [CommRing S'] [Algebra k S'] [CharP S' p] [PerfectRing S' p]

/-- The description of the points of the truncated determinant locus is natural in the perfect
`k`-algebra. -/
theorem coe_detLocusModelEquiv_comp (f : S →ₐ[k] S') (g : DetLocusModel p k ι hNh →ₐ[k] S) :
    (detLocusModelEquiv p k ι hNh S' (f.comp g)).val =
      (detLocusModelEquiv p k ι hNh S g).val.map (TruncatedWittVector.map h (f : S →+* S')) := by
  ext i j m
  simp

end DetLocus

section Stabilizer

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The equations `det₀ = ⋯ = det_{N-1} = 0` and `A * γ = A` in the Witt coordinates of a pair
`(A, γ)` of generic `ι × ι` matrices over `W_h`. -/
noncomputable def stabilizerIdeal (N h : ℕ) :
    Ideal (MvPolynomial ((ι × ι ⊕ ι × ι) × Fin h) k) :=
  Ideal.span ((genericMatrix p k ι Sum.inl h).det.coeff '' {m | (m : ℕ) < N} ∪
    Set.range fun q : (ι × ι) × Fin h ↦
      ((genericMatrix p k ι Sum.inl h * genericMatrix p k ι Sum.inr h :
        Matrix ι ι (TruncatedWittVector p h _)) q.1.1 q.1.2).coeff q.2 -
        (genericMatrix p k ι Sum.inl h q.1.1 q.1.2).coeff q.2)

/-- The generators of the ideal `stabilizerIdeal`: the first `N` Witt coordinates of the determinant
of the first generic matrix `A`, and the differences of the Witt coordinates of `A * γ` and `A`. -/
theorem stabilizerIdeal_def : stabilizerIdeal p k ι N h =
    Ideal.span ((genericMatrix p k ι Sum.inl h).det.coeff '' {m | (m : ℕ) < N} ∪
      Set.range fun q : (ι × ι) × Fin h ↦
        ((genericMatrix p k ι Sum.inl h * genericMatrix p k ι Sum.inr h :
          Matrix ι ι (TruncatedWittVector p h _)) q.1.1 q.1.2).coeff q.2 -
          (genericMatrix p k ι Sum.inl h q.1.1 q.1.2).coeff q.2) :=
  (rfl)

/-- The ideal `stabilizerIdeal` is finitely generated. -/
theorem fg_stabilizerIdeal : (stabilizerIdeal p k ι N h).FG :=
  Submodule.fg_span (((Set.toFinite _).image _).union (Set.finite_range _))

/-- The coordinate algebra over `k` of the stabilizer over the truncated determinant locus: the
polynomial ring in the Witt coordinates of two `ι × ι` matrices `A` and `γ` over `W_h`, modulo the
coordinates `det₀, …, det_{N-1}` of the determinant of `A` and the equations `A * γ = A`, and with
`det_N` of `A` and the zeroth Witt coordinate of the determinant of `γ` inverted. -/
abbrev StabilizerModel (hNh : N < h) : Type _ :=
  Localization.Away (Ideal.Quotient.mk (stabilizerIdeal p k ι N h)
    ((genericMatrix p k ι Sum.inl h).det.coeff ⟨N, hNh⟩ *
      (genericMatrix p k ι Sum.inr h).det.coeff ⟨0, N.zero_le.trans_lt hNh⟩))

variable (hNh : N < h)

/-- The coordinate algebra of the stabilizer over the truncated determinant locus is finitely
presented. -/
instance finitePresentation_stabilizerModel :
    Algebra.FinitePresentation k (StabilizerModel p k ι hNh) :=
  have := Algebra.FinitePresentation.quotient (R := k) (fg_stabilizerIdeal p k ι (N := N) (h := h))
  inferInstance

/-- The pairs `(A, γ)` of the stabilizer over the determinant locus, with `γ` a matrix of invertible
determinant instead of an element of `GL`. -/
private noncomputable def detLocusStabilizerEquiv {B : Type*} [CommRing B] (π : B) (N : ℕ) :
    {q : Matrix ι ι B × Matrix ι ι B //
      q.1 ∈ detLocus ι π N ∧ q.1 * q.2 = q.1 ∧ IsUnit q.2.det} ≃ detLocusStabilizer ι π N where
  toFun q := ⟨(q.val.1, GeneralLinearGroup.mk'' q.val.2 q.property.2.2),
    mem_detLocusStabilizer_iff.mpr ⟨q.property.1, by simpa using q.property.2.1⟩⟩
  invFun q := ⟨(q.val.1, q.val.2), (mem_detLocusStabilizer_iff.mp q.property).1,
    (mem_detLocusStabilizer_iff.mp q.property).2, isUnit_det_of_invertible _⟩
  left_inv q := Subtype.ext <| Prod.ext rfl <| GeneralLinearGroup.val_mk'' _ q.property.2.2
  right_inv q := Subtype.ext <| Prod.ext rfl <| Units.ext <|
    GeneralLinearGroup.val_mk'' _ (isUnit_det_of_invertible _)

variable (S : Type*) [CommRing S] [Algebra k S]

/-- Algebra maps out of the polynomial ring in the Witt coordinates of two `ι × ι` matrices are
pairs of matrices over `W_h`. -/
private noncomputable def matrixPairEquiv :
    (MvPolynomial ((ι × ι ⊕ ι × ι) × Fin h) k →ₐ[k] S) ≃
      Matrix ι ι (TruncatedWittVector p h S) × Matrix ι ι (TruncatedWittVector p h S) :=
  (TruncatedWittVector.piAlgHomEquiv p h k _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
    Equiv.prodCongr ((Equiv.curry _ _ _).trans Matrix.of) ((Equiv.curry _ _ _).trans Matrix.of)

variable {S}

omit [Fintype ι] [DecidableEq ι] in
private theorem matrixPairEquiv_fst (f : MvPolynomial ((ι × ι ⊕ ι × ι) × Fin h) k →ₐ[k] S) :
    (matrixPairEquiv p k ι S f).1 =
      (genericMatrix p k ι Sum.inl h).map
        (TruncatedWittVector.map h (f : MvPolynomial ((ι × ι ⊕ ι × ι) × Fin h) k →+* S)) :=
  (genericMatrix_map p k f).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem matrixPairEquiv_snd (f : MvPolynomial ((ι × ι ⊕ ι × ι) × Fin h) k →ₐ[k] S) :
    (matrixPairEquiv p k ι S f).2 =
      (genericMatrix p k ι Sum.inr h).map
        (TruncatedWittVector.map h (f : MvPolynomial ((ι × ι ⊕ ι × ι) × Fin h) k →+* S)) :=
  (genericMatrix_map p k f).symm

/-- An algebra map kills `stabilizerIdeal` exactly when the determinant of the first matrix `A` of
the corresponding pair has vanishing first `N` Witt coordinates and `A * γ = A` for the second
matrix `γ`. -/
private theorem stabilizerIdeal_le_ker_iff
    (f : MvPolynomial ((ι × ι ⊕ ι × ι) × Fin h) k →ₐ[k] S) :
    stabilizerIdeal p k ι N h ≤ RingHom.ker (f : _ →+* S) ↔
      (∀ m : Fin h, (m : ℕ) < N → (matrixPairEquiv p k ι S f).1.det.coeff m = 0) ∧
        (matrixPairEquiv p k ι S f).1 * (matrixPairEquiv p k ι S f).2 =
          (matrixPairEquiv p k ι S f).1 := by
  rw [stabilizerIdeal, Ideal.span_le, Set.union_subset_iff, Set.image_subset_iff,
    Set.range_subset_iff, matrixPairEquiv_fst, matrixPairEquiv_snd, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, ← Matrix.ext_iff]
  simp [Set.subset_def, RingHom.mem_ker, sub_eq_zero, TruncatedWittVector.ext_iff]

variable (S) [CharP S p] [PerfectRing S p]

/-- **Points of the stabilizer over the truncated determinant locus.** For a perfect `k`-algebra `S`
of characteristic `p`, the `k`-algebra maps `StabilizerModel p k ι hNh → S` are the pairs `(A, γ)`
of a matrix `A` over `W_h(S)` in the determinant locus `V_{N,h}` and `γ ∈ GL ι (W_h(S))` with
`A * γ = A`. -/
noncomputable def stabilizerModelEquiv :
    (StabilizerModel p k ι hNh →ₐ[k] S) ≃
      detLocusStabilizer ι (p : TruncatedWittVector p h S) N :=
  ((IsLocalization.Away.quotientAlgHomEquiv (stabilizerIdeal p k ι N h)
    ((genericMatrix p k ι Sum.inl h).det.coeff ⟨N, hNh⟩ *
      (genericMatrix p k ι Sum.inr h).det.coeff ⟨0, N.zero_le.trans_lt hNh⟩)).trans <|
    (matrixPairEquiv p k ι S).subtypeEquiv fun f ↦ by
      have : NeZero h := ⟨(N.zero_le.trans_lt hNh).ne'⟩
      rw [mem_detLocus_truncatedWittVector_iff hNh, stabilizerIdeal_le_ker_iff, map_mul,
        IsUnit.mul_iff, TruncatedWittVector.isUnit_iff_isUnit_coeff_zero, matrixPairEquiv_fst,
        matrixPairEquiv_snd, coeff_det_map, coeff_det_map]
      exact and_and_and_comm).trans <|
  detLocusStabilizerEquiv ι _ N

variable {S}

/-- The Witt coordinates of the matrix `A` of a point `g` of the stabilizer over the truncated
determinant locus are the values of `g` at the first family of variables. -/
@[simp]
theorem coeff_stabilizerModelEquiv_fst (g : StabilizerModel p k ι hNh →ₐ[k] S) (i j : ι)
    (m : Fin h) : ((stabilizerModelEquiv p k ι hNh S g).val.1 i j).coeff m =
      g (algebraMap (_ ⧸ stabilizerIdeal p k ι N h) _
        (Ideal.Quotient.mk _ (X (Sum.inl (i, j), m)))) :=
  (TruncatedWittVector.coeff_piAlgHomEquiv p h k (IsLocalization.Away.quotientAlgHomEquiv
    (stabilizerIdeal p k ι N h) ((genericMatrix p k ι Sum.inl h).det.coeff ⟨N, hNh⟩ *
      (genericMatrix p k ι Sum.inr h).det.coeff ⟨0, N.zero_le.trans_lt hNh⟩) g).val
    (Sum.inl (i, j)) m).trans (IsLocalization.Away.coe_quotientAlgHomEquiv_apply g _)

/-- The Witt coordinates of the matrix `γ` of a point `g` of the stabilizer over the truncated
determinant locus are the values of `g` at the second family of variables. -/
@[simp]
theorem coeff_stabilizerModelEquiv_snd (g : StabilizerModel p k ι hNh →ₐ[k] S) (i j : ι)
    (m : Fin h) : ((stabilizerModelEquiv p k ι hNh S g).val.2 i j).coeff m =
      g (algebraMap (_ ⧸ stabilizerIdeal p k ι N h) _
        (Ideal.Quotient.mk _ (X (Sum.inr (i, j), m)))) :=
  (TruncatedWittVector.coeff_piAlgHomEquiv p h k (IsLocalization.Away.quotientAlgHomEquiv
    (stabilizerIdeal p k ι N h) ((genericMatrix p k ι Sum.inl h).det.coeff ⟨N, hNh⟩ *
      (genericMatrix p k ι Sum.inr h).det.coeff ⟨0, N.zero_le.trans_lt hNh⟩) g).val
    (Sum.inr (i, j)) m).trans (IsLocalization.Away.coe_quotientAlgHomEquiv_apply g _)

variable {S' : Type*} [CommRing S'] [Algebra k S'] [CharP S' p] [PerfectRing S' p]

/-- The description of the points of the stabilizer over the truncated determinant locus is natural
in the perfect `k`-algebra. -/
theorem coe_stabilizerModelEquiv_comp (f : S →ₐ[k] S') (g : StabilizerModel p k ι hNh →ₐ[k] S) :
    (stabilizerModelEquiv p k ι hNh S' (f.comp g)).val =
      ((stabilizerModelEquiv p k ι hNh S g).val.1.map (TruncatedWittVector.map h (f : S →+* S')),
        GeneralLinearGroup.map (TruncatedWittVector.map h (f : S →+* S'))
          (stabilizerModelEquiv p k ι hNh S g).val.2) := by
  ext i j m <;> simp

end Stabilizer

section Perfection

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (hNh : N < h)

/-- The coordinate ring of the determinant locus `V_{N,h}` on perfect rings: the perfection of a
finitely presented `ZMod p`-algebra. -/
abbrev DetLocusPerfection : Type _ :=
  ColimitPerfection (DetLocusModel p (ZMod p) ι hNh) p (ZMod.natCast_eq_zero_of_algebra p _)

/-- The coordinate ring of the stabilizer over the determinant locus `V_{N,h}` on perfect rings: the
perfection of a finitely presented `ZMod p`-algebra. -/
abbrev StabilizerPerfection : Type _ :=
  ColimitPerfection (StabilizerModel p (ZMod p) ι hNh) p (ZMod.natCast_eq_zero_of_algebra p _)

variable (R : Type*) [CommRing R] [CharP R p] [PerfectRing R p]

/-- **The determinant locus is the perfection of a scheme of finite type.** For a perfect ring `R`
of characteristic `p`, the ring homomorphisms `DetLocusPerfection p ι hNh → R` are the matrices over
`W_h(R)` in the determinant locus `V_{N,h}`. -/
noncomputable def detLocusPerfectionEquiv :
    (DetLocusPerfection p ι hNh →+* R) ≃ detLocus ι (p : TruncatedWittVector p h R) N :=
  letI := ZMod.algebra R p
  (ColimitPerfection.lift _).symm.trans <| (RingHom.equivZModAlgHom p _ R).trans <|
    detLocusModelEquiv p (ZMod p) ι hNh R

/-- **The stabilizer over the determinant locus is the perfection of a scheme of finite type.** For
a perfect ring `R` of characteristic `p`, the ring homomorphisms `StabilizerPerfection p ι hNh → R`
are the pairs `(A, γ)` of a matrix `A` over `W_h(R)` in the determinant locus `V_{N,h}` and
`γ ∈ GL ι (W_h(R))` with `A * γ = A`. -/
noncomputable def stabilizerPerfectionEquiv :
    (StabilizerPerfection p ι hNh →+* R) ≃
      detLocusStabilizer ι (p : TruncatedWittVector p h R) N :=
  letI := ZMod.algebra R p
  (ColimitPerfection.lift _).symm.trans <| (RingHom.equivZModAlgHom p _ R).trans <|
    stabilizerModelEquiv p (ZMod p) ι hNh R

variable {R}

/-- The Witt coordinates of the matrix corresponding to `g : DetLocusPerfection p ι hNh →+* R` are
the values of `g` at the variables. -/
@[simp]
theorem coeff_detLocusPerfectionEquiv (g : DetLocusPerfection p ι hNh →+* R) (i j : ι)
    (m : Fin h) : ((detLocusPerfectionEquiv p ι hNh R g).val i j).coeff m =
      g (ColimitPerfection.of _ p _ (algebraMap (_ ⧸ detLocusIdeal p (ZMod p) ι N h) _
        (Ideal.Quotient.mk _ (X ((i, j), m))))) := by
  let := ZMod.algebra R p
  rw [detLocusPerfectionEquiv]
  simp

/-- The Witt coordinates of the matrix `A` of the pair corresponding to
`g : StabilizerPerfection p ι hNh →+* R` are the values of `g` at the first family of variables. -/
@[simp]
theorem coeff_stabilizerPerfectionEquiv_fst (g : StabilizerPerfection p ι hNh →+* R) (i j : ι)
    (m : Fin h) : ((stabilizerPerfectionEquiv p ι hNh R g).val.1 i j).coeff m =
      g (ColimitPerfection.of _ p _ (algebraMap (_ ⧸ stabilizerIdeal p (ZMod p) ι N h) _
        (Ideal.Quotient.mk _ (X (Sum.inl (i, j), m))))) := by
  let := ZMod.algebra R p
  rw [stabilizerPerfectionEquiv]
  simp

/-- The Witt coordinates of the matrix `γ` of the pair corresponding to
`g : StabilizerPerfection p ι hNh →+* R` are the values of `g` at the second family of
variables. -/
@[simp]
theorem coeff_stabilizerPerfectionEquiv_snd (g : StabilizerPerfection p ι hNh →+* R) (i j : ι)
    (m : Fin h) : ((stabilizerPerfectionEquiv p ι hNh R g).val.2 i j).coeff m =
      g (ColimitPerfection.of _ p _ (algebraMap (_ ⧸ stabilizerIdeal p (ZMod p) ι N h) _
        (Ideal.Quotient.mk _ (X (Sum.inr (i, j), m))))) := by
  let := ZMod.algebra R p
  rw [stabilizerPerfectionEquiv]
  simp

variable {R' : Type*} [CommRing R'] [CharP R' p] [PerfectRing R' p]

/-- The description of the points of the determinant locus is natural in the perfect ring. -/
theorem coe_detLocusPerfectionEquiv_comp (f : R →+* R') (g : DetLocusPerfection p ι hNh →+* R) :
    (detLocusPerfectionEquiv p ι hNh R' (f.comp g)).val =
      (detLocusPerfectionEquiv p ι hNh R g).val.map (TruncatedWittVector.map h f) := by
  ext i j m
  simp

/-- The description of the points of the stabilizer over the determinant locus is natural in the
perfect ring. -/
theorem coe_stabilizerPerfectionEquiv_comp (f : R →+* R')
    (g : StabilizerPerfection p ι hNh →+* R) :
    (stabilizerPerfectionEquiv p ι hNh R' (f.comp g)).val =
      ((stabilizerPerfectionEquiv p ι hNh R g).val.1.map (TruncatedWittVector.map h f),
        GeneralLinearGroup.map (TruncatedWittVector.map h f)
          (stabilizerPerfectionEquiv p ι hNh R g).val.2) := by
  ext i j m <;> simp

end Perfection

end TauCeti.AffineGrassmannian
