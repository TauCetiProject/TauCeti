/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.StableRange
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Transvection
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Extend
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# The class maps of principal congruence subgroups into relative `K₁`

Let `I` be an ideal of a commutative ring `A`, and write `GLₙ(A, I)` and `SLₙ(A, I)` for the
principal congruence subgroups of level `I`: the kernels of `GLₙ(A) → GLₙ(A ⧸ I)` and of
`SLₙ(A) → SLₙ(A ⧸ I)`. A matrix of `GLₙ(A, I)` has a class in `K₁(A, I) = GL_∞(A, I) / E_∞(A, I)`,
whose relative determinant is its determinant, and so a matrix of `SLₙ(A, I)` has a class in
`SK₁(A, I)`. This file packages these classes as homomorphisms

  `GLₙ(A, I) →* K₁(A, I)` and `SLₙ(A, I) →* SK₁(A, I)`.

They do not change under conjugation by matrices of `GLₙ(A)` and of `SLₙ(A)`, are compatible with
stabilization and natural in the pair `(A, I)`, and the second one kills the transvections
`eᵢⱼ(t)` with `t ∈ I`. If `A` has Bass stable range at most `s`, both are surjective for `n ≥ s`:
this is surjective stability for relative `K₁`
(`TauCeti.idealAlgebraicK1.exists_mk_of_eq_of_hasStableRangeLE`).

## Main definitions

* `TauCeti.idealAlgebraicK1.mkGL`: the class map `GLₙ(A, I) →* K₁(A, I)`.
* `TauCeti.specialIdealAlgebraicK1.mkSL`: the class map `SLₙ(A, I) →* SK₁(A, I)`.

## Main results

* `TauCeti.idealAlgebraicK1.coe_det_mkGL`: the relative determinant of the class of a matrix.
* `TauCeti.idealAlgebraicK1.mkGL_eq_one_iff`, `TauCeti.specialIdealAlgebraicK1.mkSL_eq_one_iff`:
  a class is trivial exactly when the matrix is stably relative elementary.
* `TauCeti.specialIdealAlgebraicK1.mkSL_conjNormal`,
  `TauCeti.specialIdealAlgebraicK1.mkSL_extendSLKer_castLEEmb`,
  `TauCeti.specialIdealAlgebraicK1.mkSL_transvectionKer`: the class map on `SLₙ(A, I)` is
  invariant under conjugation by `SLₙ(A)` and under stabilization, and kills transvections.
* `TauCeti.idealAlgebraicK1.mkGL_surjective`, `TauCeti.specialIdealAlgebraicK1.mkSL_surjective`:
  the class maps are surjective in size at least the stable range.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §5 and §7.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §2.
-/

public section

noncomputable section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped MatrixGroups

namespace TauCeti

open StableGeneralLinearGroup

variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### The class map on `GLₙ(A, I)` -/

namespace idealAlgebraicK1

variable (n : ℕ) (I : Ideal A)

/-- **The class map** `GLₙ(A, I) →* K₁(A, I)` of the principal congruence subgroup of level `I`. -/
def mkGL : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →*
    idealAlgebraicK1 I.toTwoSided :=
  (mk I.toTwoSided).comp <| ((of A n).comp (Subgroup.subtype _)).codRestrict _ fun g ↦
    of_mem_congruenceSubgroup_toTwoSided_iff.2 g.property

variable {n I}

/-- The class of `g ∈ GLₙ(A, I)` is the class of its image in `GL_∞(A, I)`. -/
theorem mkGL_apply (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    mkGL n I g = mk I.toTwoSided
      ⟨of A n g, of_mem_congruenceSubgroup_toTwoSided_iff.2 g.property⟩ :=
  (rfl)

/-- A matrix of `GLₙ(A, I)` has trivial class exactly when it is stably relative elementary. -/
theorem mkGL_eq_one_iff {g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mkGL n I g = 1 ↔ of A n g ∈ relativeElementarySubgroup I.toTwoSided := by
  rw [mkGL_apply, mk_eq_one_iff]

/-- The class of a matrix of `GLₙ(A, I)` in `K₁(A, I)` goes to its class in `K₁(A)`. -/
@[simp]
theorem toAlgebraicK1_mkGL (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    toAlgebraicK1 I.toTwoSided (mkGL n I g) = AlgebraicK1.mk A n g := by
  rw [mkGL_apply, toAlgebraicK1_mk, AlgebraicK1.mk_apply]

/-- The relative determinant of the class of a matrix of `GLₙ(A, I)` is its determinant. -/
@[simp]
theorem coe_det_mkGL (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (det I.toTwoSided (mkGL n I g) : Aˣ) = GeneralLinearGroup.det (g : GL (Fin n) A) := by
  rw [mkGL_apply, coe_det_mk_of]

/-- Conjugation by a matrix of `GLₙ(A)` does not change the class of a matrix of `GLₙ(A, I)`. -/
@[simp]
theorem mkGL_conjNormal (x : GL (Fin n) A)
    (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    mkGL n I (MulAut.conjNormal x g) = mkGL n I g := by
  rw [mkGL_apply, mkGL_apply]
  exact (congrArg _ (Subtype.ext (by simp))).trans (mk_mul_mul_inv _ (of A n x))

/-- **Compatibility with stabilization**: a matrix of `GLₘ(A, I)` and its stabilization in
`GLₙ(A, I)` have the same class. -/
theorem mkGL_eq_of_coe_eq_stabilizeGL {m n : ℕ} (hmn : m ≤ n)
    {g : (GeneralLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker}
    {g' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker}
    (h : (g' : GL (Fin n) A) = stabilizeGL A hmn g) : mkGL n I g' = mkGL m I g := by
  simp only [mkGL_apply, h, of_stabilizeGL]

/-- **Naturality of the class map**: for a ring homomorphism `f : A →+* B` carrying `I` into `J`,
the class of the image of `x ∈ GLₙ(A, I)` in `GLₙ(B, J)` is the image of the class of `x`. -/
theorem map_mkGL_of_coe_eq_map {J : Ideal B} (f : A →+* B)
    (h : I.toTwoSided ≤ J.toTwoSided.comap f)
    {x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker}
    {y : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker}
    (hxy : (y : GL (Fin n) B) = GeneralLinearGroup.map f x) :
    map f h (mkGL n I x) = mkGL n J y := by
  rw [mkGL_apply, mkGL_apply, map_mk]
  refine congrArg _ (Subtype.ext ?_)
  simp only [hxy, map_of, GeneralLinearGroup.map_eq_unitsMap, RingHom.toMonoidHom_eq_coe]

/-- **Surjective stability**: if `A` has Bass stable range at most `s` and `s ≤ n`, the class map
`GLₙ(A, I) →* K₁(A, I)` is surjective. -/
theorem mkGL_surjective {s : ℕ} (hA : HasStableRangeLE A s) (hs : s ≤ n) :
    Function.Surjective (mkGL n I) := fun x ↦
  have ⟨u, hu, hx⟩ := exists_mk_of_eq_of_hasStableRangeLE hA hs x
  ⟨⟨u, of_mem_congruenceSubgroup_toTwoSided_iff.1 hu⟩, by rw [mkGL_apply, hx]⟩

end idealAlgebraicK1

/-! ### The class map on `SLₙ(A, I)` -/

namespace specialIdealAlgebraicK1

variable (n : ℕ) (I : Ideal A)

/-- **The class map** `SLₙ(A, I) →* SK₁(A, I)` of the principal congruence subgroup of level `I`,
the restriction of `TauCeti.idealAlgebraicK1.mkGL`. -/
def mkSL : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →*
    specialIdealAlgebraicK1 I.toTwoSided :=
  ((idealAlgebraicK1.mkGL n I).comp (SpecialLinearGroup.kerMapToGL _)).codRestrict _ fun g ↦
    mem_specialIdealAlgebraicK1_iff.2 <| Subtype.ext <| by simp

variable {n I}

/-- The class of a matrix of `SLₙ(A, I)` in `K₁(A, I)` is its class as a matrix of
`GLₙ(A, I)`. -/
@[simp]
theorem coe_mkSL (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (mkSL n I g : idealAlgebraicK1 I.toTwoSided) =
      idealAlgebraicK1.mkGL n I (SpecialLinearGroup.kerMapToGL _ g) :=
  (rfl)

/-- A matrix of `SLₙ(A, I)` has trivial class exactly when it is stably relative elementary. -/
theorem mkSL_eq_one_iff {g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mkSL n I g = 1 ↔ of A n (SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin n) A)) ∈
      relativeElementarySubgroup I.toTwoSided := by
  rw [← OneMemClass.coe_eq_one, coe_mkSL, idealAlgebraicK1.mkGL_eq_one_iff,
    SpecialLinearGroup.coe_kerMapToGL]

/-- Conjugation by a matrix of `SLₙ(A)` does not change the class of a matrix of `SLₙ(A, I)`. -/
@[simp]
theorem mkSL_conjNormal (x : SpecialLinearGroup (Fin n) A)
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    mkSL n I (MulAut.conjNormal x g) = mkSL n I g := by
  refine Subtype.ext ?_
  rw [coe_mkSL, coe_mkSL]
  exact (congrArg _ (Subtype.ext (by simp))).trans
    (idealAlgebraicK1.mkGL_conjNormal (SpecialLinearGroup.toGL x) _)

/-- **Compatibility with stabilization**: a matrix of `SLₘ(A, I)` and its extension by the identity
in `SLₙ(A, I)` have the same class. -/
@[simp]
theorem mkSL_extendSLKer_castLEEmb {m n : ℕ} (hmn : m ≤ n)
    (g : (SpecialLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker) :
    mkSL n I ((Fin.castLEEmb hmn).extendSLKer (Ideal.Quotient.mk I) g) = mkSL m I g :=
  Subtype.ext <| idealAlgebraicK1.mkGL_eq_of_coe_eq_stabilizeGL hmn <| by
    rw [SpecialLinearGroup.coe_kerMapToGL, SpecialLinearGroup.coe_kerMapToGL,
      Function.Embedding.coe_extendSLKer, Function.Embedding.toGL_extendSL,
      Function.Embedding.extendGL_castLEEmb]

/-- The class map kills the transvections `eᵢⱼ(t)` with `t ∈ I`. -/
@[simp]
theorem mkSL_transvectionKer {i j : Fin n} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    mkSL n I (SpecialLinearGroup.transvectionKer hij ht) = 1 := by
  rw [mkSL_eq_one_iff, SpecialLinearGroup.coe_transvectionKer,
    toGL_transvection_eq_transvectionUnit]
  exact of_transvectionUnit_mem_relativeElementarySubgroup hij (Ideal.mem_toTwoSided.2 ht)

/-- **Naturality of the class map**: for a ring homomorphism `f : A →+* B` carrying `I` into `J`,
the class of the image of `x ∈ SLₙ(A, I)` in `SLₙ(B, J)` is the image of the class of `x`. -/
theorem map_mkSL_of_coe_eq_map {J : Ideal B} (f : A →+* B)
    (h : I.toTwoSided ≤ J.toTwoSided.comap f)
    {x : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker}
    {y : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker}
    (hxy : (y : SpecialLinearGroup (Fin n) B) = SpecialLinearGroup.map f x) :
    map f h (mkSL n I x) = mkSL n J y := by
  refine Subtype.ext ?_
  rw [coe_map, coe_mkSL, coe_mkSL]
  refine idealAlgebraicK1.map_mkGL_of_coe_eq_map f h ?_
  rw [SpecialLinearGroup.coe_kerMapToGL, SpecialLinearGroup.coe_kerMapToGL, hxy,
    SpecialLinearGroup.toGL_map]

/-- **Surjective stability for `SK₁`**: if `A` has Bass stable range at most `s` and `s ≤ n`, the
class map `SLₙ(A, I) →* SK₁(A, I)` is surjective. -/
theorem mkSL_surjective {s : ℕ} (hA : HasStableRangeLE A s) (hs : s ≤ n) :
    Function.Surjective (mkSL n I) := by
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := idealAlgebraicK1.mkGL_surjective hA hs x
  have hdet : GeneralLinearGroup.det (g : GL (Fin n) A) = 1 := by
    rw [← idealAlgebraicK1.coe_det_mkGL, mem_specialIdealAlgebraicK1_iff.1 hx, OneMemClass.coe_one]
  obtain ⟨u, hu⟩ : (g : GL (Fin n) A) ∈ SpecialLinearGroup.toGL.range := by
    rwa [SpecialLinearGroup.range_toGL_eq_ker_det]
  exact ⟨⟨u, SpecialLinearGroup.toGL_mem_ker_map_iff.1 (hu ▸ g.property)⟩,
    Subtype.ext <| (coe_mkSL _).trans <| congrArg _ <| Subtype.ext <|
      (SpecialLinearGroup.coe_kerMapToGL _ _).trans hu⟩

end specialIdealAlgebraicK1

end TauCeti
