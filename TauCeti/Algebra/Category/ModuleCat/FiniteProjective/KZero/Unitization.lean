/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unitization
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Prod

/-!
# Relative projective `K₀` of a nonunital algebra

Let `A` be a possibly nonunital algebra over a commutative ring `R`, and `A⁺ = Unitization R A`
its forced unitization, used even when `A` already has a unit. The augmentation
`ε : A⁺ → R`, `(r, a) ↦ r`, induces a homomorphism `K₀(A⁺) → K₀(R)` of projective `K₀`-groups
(`TauCeti.KZero.map`), and the **relative `K₀`** of `A` is its kernel. For `R = ℤ` this is the
reduced `K₀` of the nonunital ring `A`, computed on its Dorroh unitization.

The scalar inclusion `s : R → A⁺` is a ring homomorphism with `ε ∘ s = id`, so `K₀(s)` splits
`K₀(ε)`: every class of `A⁺` is the sum of its relative part and the class `K₀(s ∘ ε)(x)` coming
from the scalars, and `K₀(A⁺)` is the product of relative `K₀` and `K₀(R)`. A homomorphism of
nonunital algebras induces a homomorphism of relative `K₀` through the induced map of forced
unitizations, which preserves the augmentation, and so does a change of the scalar ring
`R → S`. The zero algebra has trivial relative `K₀`, since its unitization is `R` itself.

On the idempotent model of `K₀` (`TauCeti.IdempotentMonoid.kZeroEquiv`), the relative classes
are exactly the differences `[e] - [s(ε(e))]`, where `e` is an idempotent matrix over `A⁺` and
`s(ε(e))` is its scalar part, an idempotent matrix over `R`, included into `A⁺`. They are also the
differences `[f] - [1ₙ]` with `f` congruent to `0 ⊕ 1ₙ` modulo `A`.

Relative `K₀` does not depend on the scalar ring: for an algebra `R → S` and an `S`-algebra `A`,
the change of scalars is an isomorphism. The forced unitization over `R` is the fibre product of
`R` and the forced unitization over `S` over `S`, so a matrix over `A⁺_S` whose scalar part comes
from `R` lifts, uniquely given its scalar part. Through the two descriptions of relative classes,
this gives surjectivity, and injectivity once an equivalence of idempotents over `S` is chosen with
scalar parts coming from `R`. For `R = ℤ` and `S = ℂ`, the reduced `K₀` of a nonunital complex
algebra, computed on its Dorroh unitization, is its relative `K₀` over `ℂ`.

For a unital algebra `B` the forced unitization is the product ring `B × R`
(`Unitization.prodAlgEquiv`), with the augmentation as second projection. Since `K₀` turns
finite products of rings into products of groups (`TauCeti.KZero.prodEquiv`), the map induced by
`Unitization R B → B`, `(r, b) ↦ r • 1 + b`, identifies the relative `K₀` of `B` with `K₀(B)`.

This is the `K₀` counterpart of the relative `K₁` and `K₂` of
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.RelativeK1` and
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.RelativeK2`. The scalar ring and the
algebra share one universe, as the maps of `TauCeti.KZero` require.

## Main definitions

* `TauCeti.relativeKZero`: the kernel of `K₀(A⁺) → K₀(R)`.
* `TauCeti.relativeKZero.projection`: the projection of `K₀(A⁺)` onto relative `K₀` along the
  classes coming from the scalars.
* `TauCeti.relativeKZero.unitizationEquiv`: the splitting
  `K₀(A⁺) ≃+ relativeKZero R A × K₀(R)`.
* `TauCeti.relativeKZero.map`: the homomorphism induced by a homomorphism of nonunital algebras.
* `TauCeti.relativeKZero.mapScalars`: change of the scalar ring along an algebra `R → S`.
* `TauCeti.relativeKZero.mapScalarsEquiv`: change of the scalar ring as an isomorphism.
* `TauCeti.relativeKZero.equivKZero`: for a unital algebra `B`, the isomorphism of its relative
  `K₀` with `K₀(B)`.

## Main results

* `TauCeti.relativeKZero_eq_bot`: the zero algebra has trivial relative `K₀`.
* `TauCeti.kZeroEquiv_sub_kZeroEquiv_mem_relativeKZero`,
  `TauCeti.relativeKZero.exists_kZeroEquiv_sub_kZeroEquiv_eq`: the relative classes are exactly
  the differences `[e] - [s(ε(e))]` of an idempotent matrix `e` over `A⁺` and its scalar part.
* `TauCeti.relativeKZero.exists_kZeroEquiv_sub_kZeroEquiv_one_eq`: every relative class is
  `[f] - [1ₙ]` for an idempotent matrix `f` over `A⁺` with scalar part `0 ⊕ 1ₙ`.
* `TauCeti.relativeKZero.coe_projection_add_map_algebraMap`: every class of `A⁺` is its relative
  part plus the class coming from the scalars.
* `TauCeti.relativeKZero.map_projection`, `TauCeti.relativeKZero.map_id`,
  `TauCeti.relativeKZero.map_comp`: naturality of the projection and functoriality.
* `TauCeti.relativeKZero.mapScalars_map`: change of scalars is natural.
* `TauCeti.relativeKZero.mapScalars_injective`, `TauCeti.relativeKZero.mapScalars_surjective`,
  `TauCeti.relativeKZero.mapScalars_bijective`: change of scalars is bijective.
* `TauCeti.relativeKZero.equivKZero_mapScalars`: for a unital algebra, the identifications of both
  relative `K₀`-groups with `K₀(B)` commute with the change of scalars.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter II, Exercises 2.3 and 2.4, for `K₀` of a nonunital ring as the
  kernel of `K₀(I⁺) → K₀(ℤ)` on its unitization, its independence of the unital ring acting on
  it, and the comparison with `K₀` of a unital ring.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, GTM 147 (1994), Chapter 1, for `K₀`
  of nonunital rings through their unitization.
-/

public section

noncomputable section

namespace TauCeti

open Unitization _root_.Algebra

universe u

variable (R A : Type u) [CommRing R] [NonUnitalRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- The **relative projective `K₀`** of a possibly nonunital algebra `A`: the kernel of the
homomorphism `K₀(A⁺) → K₀(R)` induced by the augmentation of the forced unitization
`A⁺ = Unitization R A`. For `R = ℤ` it is the reduced `K₀` of the nonunital ring `A`. -/
def relativeKZero : AddSubgroup (KZero (Unitization R A)) :=
  (KZero.map (fstHom R A : Unitization R A →+* R)).ker

variable {R A}

/-- A class of `A⁺` is relative exactly when the augmentation sends it to zero. -/
@[simp]
theorem mem_relativeKZero_iff {x : KZero (Unitization R A)} :
    x ∈ relativeKZero R A ↔ KZero.map (fstHom R A : Unitization R A →+* R) x = 0 :=
  AddMonoidHom.mem_ker

/-- The augmentation is a left inverse of the scalar inclusion on projective `K₀`. -/
theorem KZero.map_fstHom_map_algebraMap (x : KZero R) :
    KZero.map (fstHom R A : Unitization R A →+* R)
      (KZero.map (algebraMap R (Unitization R A)) x) = x := by
  simp

/-- The augmentation is a left inverse of the scalar inclusion on matrices: the scalar part of a
matrix over `R`, included into `A⁺`, is the matrix itself. -/
@[simp]
theorem _root_.Matrix.map_fstHom_map_algebraMap {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {m n : Type*}
    (M : Matrix m n R) :
    (M.map (algebraMap R (Unitization R A))).map (fstHom R A : Unitization R A →+* R) = M :=
  Matrix.ext fun _ _ ↦ by simp

/-- The zero algebra has trivial relative `K₀`: its forced unitization is `R`, through the
augmentation. -/
theorem relativeKZero_eq_bot [Subsingleton A] : relativeKZero R A = ⊥ := by
  refine (AddMonoidHom.ker_eq_bot_iff _).2 (Function.LeftInverse.injective
    (g := KZero.map (algebraMap R (Unitization R A))) fun x ↦ ?_)
  have h : (algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R) =
      RingHom.id _ :=
    RingHom.ext fun u ↦ Unitization.ext (by simp) (Subsingleton.elim _ _)
  rw [KZero.map_map, h, KZero.map_id, AddMonoidHom.id_apply]

/-- For an idempotent matrix `e` over `A⁺`, the class `[e] - [s(ε(e))]` is relative, where
`s(ε(e))` is the scalar part of `e`, an idempotent matrix over `R`, included into `A⁺`. -/
theorem kZeroEquiv_sub_kZeroEquiv_mem_relativeKZero {n : ℕ}
    {e : Matrix (Fin n) (Fin n) (Unitization R A)} (he : IsIdempotentElem e) :
    IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of (IdempotentMonoid.mk e he)) -
        IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of (IdempotentMonoid.mk
          (e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R)))
          (he.matrix_map _))) ∈ relativeKZero R A := by
  rw [← KZero.map_kZeroEquiv_of_mk _ he, ← KZero.map_map, mem_relativeKZero_iff, map_sub,
    KZero.map_fstHom_map_algebraMap, sub_self]

namespace relativeKZero

variable (R A) in
/-- The projection of `K₀(A⁺)` onto relative `K₀` along the classes coming from the scalars,
`x ↦ x - s(ε(x))`, where `ε` is induced by the augmentation and `s` by the scalar inclusion. -/
def projection : KZero (Unitization R A) →+ relativeKZero R A :=
  (AddMonoidHom.id _ - (KZero.map (algebraMap R (Unitization R A))).comp
    (KZero.map (fstHom R A : Unitization R A →+* R))).codRestrict _
    fun x ↦ by
      rw [mem_relativeKZero_iff, AddMonoidHom.sub_apply, map_sub, AddMonoidHom.comp_apply,
        KZero.map_fstHom_map_algebraMap, AddMonoidHom.id_apply, sub_self]

/-- The relative part of a class `x` of `A⁺` is `x - s(ε(x))`. -/
theorem coe_projection_apply (x : KZero (Unitization R A)) :
    (projection R A x : KZero (Unitization R A)) =
      x - KZero.map (algebraMap R (Unitization R A))
        (KZero.map (fstHom R A : Unitization R A →+* R) x) := by
  simp [projection]

/-- The projection is the identity on relative classes. -/
@[simp]
theorem projection_coe (x : relativeKZero R A) : projection R A x = x := by
  ext
  simp [coe_projection_apply, mem_relativeKZero_iff.1 x.property]

/-- The projection kills the classes coming from the scalars. -/
@[simp]
theorem projection_map_algebraMap (y : KZero R) :
    projection R A (KZero.map (algebraMap R (Unitization R A)) y) = 0 := by
  ext
  simp [coe_projection_apply]

/-- Every class of `A⁺` is the sum of its relative part and the class coming from the scalars,
the image of `x` under the map induced by `s ∘ ε`. -/
@[simp]
theorem coe_projection_add_map_algebraMap (x : KZero (Unitization R A)) :
    (projection R A x : KZero (Unitization R A)) +
        KZero.map ((algebraMap R (Unitization R A)).comp
          (fstHom R A : Unitization R A →+* R)) x = x := by
  rw [← KZero.map_map, coe_projection_apply, sub_add_cancel]

/-- **Idempotent representatives of relative `K₀`.** Every relative class is `[e] - [s(ε(e))]`
for an idempotent matrix `e` over `A⁺`, where `s(ε(e))` is the scalar part of `e`, an idempotent
matrix over `R`, included into `A⁺`. -/
theorem exists_kZeroEquiv_sub_kZeroEquiv_eq {x : KZero (Unitization R A)}
    (hx : x ∈ relativeKZero R A) :
    ∃ (n : ℕ) (e : Matrix (Fin n) (Fin n) (Unitization R A)) (he : IsIdempotentElem e),
      IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of (IdempotentMonoid.mk e he)) -
        IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of (IdempotentMonoid.mk
          (e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R)))
          (he.matrix_map _))) = x := by
  obtain ⟨n, e, he, m, rfl⟩ := IdempotentMonoid.exists_kZeroEquiv_sub_nsmul_eq x
  refine ⟨n, e, he, ?_⟩
  -- The scalar part of `x = [e] - m [A⁺]` vanishes, so `[s(ε(e))] = m [A⁺]`.
  have h : KZero.map ((algebraMap R (Unitization R A)).comp
      (fstHom R A : Unitization R A →+* R)) (IdempotentMonoid.kZeroEquiv _
        (GrothendieckAddGroup.of (IdempotentMonoid.mk e he)) -
          m • SplitK0.of.{u} (finiteProjectiveModulesRegular (Unitization R A)ᵐᵒᵖ)) = 0 := by
    rw [← KZero.map_map, mem_relativeKZero_iff.1 hx, map_zero]
  rw [map_sub, map_nsmul, KZero.map_kZeroEquiv_of_mk, KZero.map_of_finiteProjectiveModulesRegular,
    sub_eq_zero] at h
  rw [h]

/-- **Relative classes with a standard scalar part.** Every relative class is `[f] - [1ₙ]` for an
idempotent matrix `f` over `A⁺` whose scalar part is the block matrix `0 ⊕ 1ₙ`, so that `f` is
congruent to `0 ⊕ 1ₙ` modulo `A`. -/
theorem exists_kZeroEquiv_sub_kZeroEquiv_one_eq {x : KZero (Unitization R A)}
    (hx : x ∈ relativeKZero R A) :
    ∃ (m n : ℕ) (f : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) (Unitization R A))
      (hf : IsIdempotentElem f),
      f.map (fstHom R A : Unitization R A →+* R) = Matrix.fromBlocks 0 0 0 1 ∧
        IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of (IdempotentMonoid.mk f hf)) -
          IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of
            (IdempotentMonoid.mk (1 : Matrix (Fin n) (Fin n) (Unitization R A)) .one)) = x := by
  obtain ⟨n, e, he, rfl⟩ := exists_kZeroEquiv_sub_kZeroEquiv_eq hx
  -- Write the class as `[e] - [s(ε(e))]` and let `p = ε(e)`. The block `p ⊕ (1 - p)` is equivalent
  -- to `1ₙ`, so an invertible scalar matrix conjugates `(e ⊕ s(1 - p)) ⊕ 0ₙ` to an idempotent with
  -- scalar part `0 ⊕ 1ₙ`.
  set ε := (fstHom R A : Unitization R A →+* R)
  set s := algebraMap R (Unitization R A)
  have hεs {m k : Type} (M : Matrix m k R) : (M.map s).map ε = M :=
    Matrix.map_fstHom_map_algebraMap M
  obtain ⟨p, hpe⟩ : ∃ p, e.map ε = p := ⟨_, rfl⟩
  have hp : IsIdempotentElem p := hpe ▸ he.matrix_map ε
  let σ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm
  obtain ⟨u, hu⟩ := ((Matrix.idempotentEquivalent_submatrix
    (hp.fromBlocks_zero₁₂_zero₂₁ hp.one_sub) σ).symm.trans
      (Matrix.idempotentEquivalent_fromBlocks_one_sub hp)).exists_units_conj_fromBlocks_zero
  have he₁ := Matrix.idempotentEquivalent_submatrix
    (he.fromBlocks_zero₁₂_zero₂₁ (hp.one_sub.matrix_map s)) σ
  have hF := he₁.isIdempotentElem_right.fromBlocks_zero₁₂_zero₂₁
    (IsIdempotentElem.zero : IsIdempotentElem (0 : Matrix (Fin n) (Fin n) (Unitization R A)))
  let U := Units.map (s.mapMatrix : Matrix (Fin (n + n) ⊕ Fin n) (Fin (n + n) ⊕ Fin n) R →+*
    Matrix (Fin (n + n) ⊕ Fin n) (Fin (n + n) ⊕ Fin n) (Unitization R A)).toMonoidHom u
  refine ⟨n + n, n, _, (Matrix.idempotentEquivalent_conj hF U).isIdempotentElem_right, ?_, ?_⟩
  · rw [Matrix.map_mul, Matrix.map_mul, ← hu]
    simp only [U, Units.coe_map, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, RingHom.mapMatrix_apply, hεs, Matrix.fromBlocks_map,
      ← Matrix.submatrix_map, hpe, Matrix.map_zero, map_zero]
  · have h₁ : IdempotentMonoid.mk _ (Matrix.idempotentEquivalent_conj hF U).isIdempotentElem_right =
        IdempotentMonoid.mk e he +
          IdempotentMonoid.mk ((1 - p).map s) (hp.one_sub.matrix_map s) := by
      rw [IdempotentMonoid.mk_conj_units _ hF U,
        IdempotentMonoid.mk_fromBlocks_zero_right _ he₁.isIdempotentElem_right,
        IdempotentMonoid.mk_submatrix_equiv _
          (he.fromBlocks_zero₁₂_zero₂₁ (hp.one_sub.matrix_map s)),
        IdempotentMonoid.mk_add_mk]
    have h₂ : IdempotentMonoid.mk (1 : Matrix (Fin n) (Fin n) (Unitization R A)) .one =
        IdempotentMonoid.mk (e.map (s.comp ε)) (he.matrix_map _) +
          IdempotentMonoid.mk ((1 - p).map s) (hp.one_sub.matrix_map s) := by
      rw [← IdempotentMonoid.mk_add_mk_one_sub (hp.matrix_map s)]
      congr 1
      · exact IdempotentMonoid.mk_congr_matrix _ _ (by rw [← hpe, Matrix.map_map, RingHom.coe_comp])
      · refine IdempotentMonoid.mk_congr_matrix _ _ ?_
        rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
    rw [IdempotentMonoid.kZeroEquiv_of, IdempotentMonoid.kZeroEquiv_of,
      IdempotentMonoid.kZeroEquiv_of, IdempotentMonoid.kZeroEquiv_of, h₁, h₂, map_add, map_add]
    abel

/-- An equivalence of an idempotent matrix `e` over `A⁺` with its scalar part `s(ε(e))`, included
into `A⁺`, can be chosen with scalar parts `ε(e)`: if `x * y = e` and `y * x = s(ε(e))`, then
`x * s(ε(y))` and `s(ε(x)) * y` satisfy the same relations. -/
private theorem exists_idempotentEquivalent_map_fst_eq {ι : Type*} [Fintype ι]
    {e : Matrix ι ι (Unitization R A)}
    (h : Matrix.IdempotentEquivalent e
      (e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R)))) :
    ∃ x y : Matrix ι ι (Unitization R A),
      x.map (fstHom R A : Unitization R A →+* R) = e.map (fstHom R A : Unitization R A →+* R) ∧
      y.map (fstHom R A : Unitization R A →+* R) = e.map (fstHom R A : Unitization R A →+* R) ∧
      x * y = e ∧
      y * x = e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R)) ∧
      e * x = x ∧
      x * e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R)) = x ∧
      e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R)) * y = y ∧
      y * e = y := by
  set ε := (fstHom R A : Unitization R A →+* R)
  set s := algebraMap R (Unitization R A)
  have hεs (M : Matrix ι ι R) : (M.map s).map ε = M := Matrix.map_fstHom_map_algebraMap M
  obtain ⟨p, hpe⟩ : ∃ p, e.map ε = p := ⟨_, rfl⟩
  have hf : e.map (s.comp ε) = p.map s := by rw [← hpe, Matrix.map_map, RingHom.coe_comp]
  rw [hf] at h ⊢
  rw [hpe]
  obtain ⟨x, y, hxy, hyx, hex, hxf, -, hye⟩ := Matrix.idempotentEquivalent_iff.1 h
  -- The scalar parts of `x` and `y` satisfy the relations of `x` and `y`.
  have h₁ : x.map ε * y.map ε = p := by rw [← Matrix.map_mul, hxy, hpe]
  have h₂ : y.map ε * x.map ε = p := by rw [← Matrix.map_mul, hyx, hεs]
  have h₃ : p * x.map ε = x.map ε := by rw [← hpe, ← Matrix.map_mul, hex]
  have h₄ : x.map ε * p = x.map ε := by rw [← hεs p, ← Matrix.map_mul, hxf]
  have h₆ : y.map ε * p = y.map ε := by rw [← hpe, ← Matrix.map_mul, hye]
  refine ⟨x * (y.map ε).map s, (x.map ε).map s * y, by rw [Matrix.map_mul, hεs, h₁],
    by rw [Matrix.map_mul, hεs, h₁], ?_, ?_, by rw [← Matrix.mul_assoc, hex], ?_, ?_,
    by rw [Matrix.mul_assoc, hye]⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((y.map ε).map s), ← Matrix.map_mul, h₂,
      ← Matrix.mul_assoc, hxf, hxy]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc y, hyx, ← Matrix.mul_assoc, ← Matrix.map_mul,
      ← Matrix.map_mul, h₄, h₁]
  · rw [Matrix.mul_assoc, ← Matrix.map_mul, h₆]
  · rw [← Matrix.mul_assoc, ← Matrix.map_mul, h₃]

variable (R A) in
/-- The augmentation splitting of projective `K₀` of a forced unitization: `K₀(A⁺)` is the
product of the relative `K₀` of `A` and `K₀(R)`, through the projection and the augmentation, with
inverse `(y, z) ↦ y + s(z)`. -/
def unitizationEquiv : KZero (Unitization R A) ≃+ relativeKZero R A × KZero R :=
  AddMonoidHom.toAddEquiv
    ((projection R A).prod (KZero.map (fstHom R A : Unitization R A →+* R)))
    ((relativeKZero R A).subtype.coprod (KZero.map (algebraMap R (Unitization R A))))
    (AddMonoidHom.ext fun x ↦ by simp [coe_projection_apply])
    (by ext ⟨y, z⟩ <;> simp [mem_relativeKZero_iff.1 y.property])

/-- The splitting sends a class to its relative part and its augmentation. -/
@[simp]
theorem unitizationEquiv_apply (x : KZero (Unitization R A)) :
    unitizationEquiv R A x =
      (projection R A x, KZero.map (fstHom R A : Unitization R A →+* R) x) :=
  (rfl)

/-- The inverse of the splitting adds to a relative class the image of a class of `R` under the
scalar inclusion. -/
@[simp]
theorem unitizationEquiv_symm_apply (y : relativeKZero R A) (z : KZero R) :
    (unitizationEquiv R A).symm (y, z) =
      (y : KZero (Unitization R A)) + KZero.map (algebraMap R (Unitization R A)) z :=
  (rfl)

section Map

variable {B C : Type u} [NonUnitalRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B] [NonUnitalRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]

/-- The homomorphism of relative `K₀` induced by a homomorphism of nonunital algebras, through the
induced map of forced unitizations. -/
def map (f : A →ₙₐ[R] B) : relativeKZero R A →+ relativeKZero R B :=
  ((KZero.map (Unitization.map f : Unitization R A →+* Unitization R B)).comp
    (relativeKZero R A).subtype).codRestrict _ fun x ↦ by
      rw [mem_relativeKZero_iff, AddMonoidHom.comp_apply, KZero.map_map,
        ← AlgHom.comp_toRingHom, fstHom_comp_map]
      exact mem_relativeKZero_iff.1 x.property

/-- The induced homomorphism of relative `K₀` is the induced homomorphism of `K₀(A⁺)`. -/
@[simp]
theorem coe_map_apply (f : A →ₙₐ[R] B) (x : relativeKZero R A) :
    (map f x : KZero (Unitization R B)) =
      KZero.map (Unitization.map f : Unitization R A →+* Unitization R B) x :=
  (rfl)

/-- The projection onto relative `K₀` is natural for homomorphisms of nonunital algebras. -/
theorem map_projection (f : A →ₙₐ[R] B) (x : KZero (Unitization R A)) :
    map f (projection R A x) =
      projection R B (KZero.map (Unitization.map f : Unitization R A →+* Unitization R B) x) := by
  ext
  simp only [coe_map_apply, coe_projection_apply, map_sub]
  congr 1
  simp only [KZero.map_map, ← AlgHom.comp_toRingHom, fstHom_comp_map]
  rw [← RingHom.comp_assoc, AlgHom.comp_algebraMap]

/-- The identity homomorphism induces the identity of relative `K₀`. -/
@[simp]
theorem map_id : map (NonUnitalAlgHom.id R A) = AddMonoidHom.id (relativeKZero R A) := by
  ext x
  simp [Unitization.map_id]

/-- Relative `K₀` is functorial. -/
theorem map_comp (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] C) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x
  simp only [coe_map_apply, AddMonoidHom.comp_apply, Unitization.map_comp, AlgHom.comp_toRingHom,
    KZero.map_comp]

end Map

section ChangeOfScalars

variable {S : Type u} [CommRing S] [Algebra R S] [Module S A] [IsScalarTower S A A]
  [SMulCommClass S A A] [IsScalarTower R S A]

variable (S) in
/-- Change of the scalar ring of relative `K₀`: for an algebra `R → S` and an `S`-algebra `A`,
the homomorphism `K₀(A⁺_R) → K₀(A⁺_S)` induced by the change of scalars of forced unitizations
`Unitization.mapScalars`, `(r, a) ↦ (algebraMap R S r, a)`, restricted to relative classes. -/
def mapScalars : relativeKZero R A →+ relativeKZero S A :=
  ((KZero.map (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A)).comp
      (relativeKZero R A).subtype).codRestrict _
    fun x ↦ by
      simp [← KZero.map_map _ (algebraMap R S), mem_relativeKZero_iff.1 x.property]

/-- The change of scalars of relative `K₀` is the homomorphism of `K₀` induced by the map of
forced unitizations. -/
@[simp]
theorem coe_mapScalars_apply (x : relativeKZero R A) :
    (mapScalars S x : KZero (Unitization S A)) =
      KZero.map (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A) x :=
  (rfl)

/-- The change of scalars of relative `K₀` is natural for homomorphisms of nonunital
`S`-algebras. -/
theorem mapScalars_map {B : Type u} [NonUnitalRing B] [Module S B] [IsScalarTower S B B]
    [SMulCommClass S B B] [Module R B] [IsScalarTower R S B] [IsScalarTower R B B]
    [SMulCommClass R B B] (f : A →ₙₐ[S] B) (x : relativeKZero R A) :
    mapScalars S (map (f.restrictScalars R) x) = map f (mapScalars S x) := by
  have h : (Unitization.mapScalars R S B : Unitization R B →+* Unitization S B).comp
        (Unitization.map (f.restrictScalars R) : Unitization R A →+* Unitization R B) =
      (Unitization.map f : Unitization S A →+* Unitization S B).comp
        (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A) :=
    RingHom.ext (Unitization.mapScalars_map f)
  apply Subtype.ext
  simp only [coe_mapScalars_apply, coe_map_apply, KZero.map_map, h]

/-- Matrices over the forced unitization over `R` are determined by their scalar parts and their
change of scalars to `S` (`Unitization.eq_of_fst_eq_of_mapScalars_eq`, entrywise). -/
private theorem matrix_eq_of_map_fst_eq_of_map_mapScalars_eq {ι κ : Type*}
    {U V : Matrix ι κ (Unitization R A)}
    (h₁ : U.map (fstHom R A : Unitization R A →+* R) = V.map (fstHom R A : Unitization R A →+* R))
    (h₂ : U.map (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A) =
      V.map (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A)) : U = V :=
  Matrix.ext fun i j ↦ eq_of_fst_eq_of_mapScalars_eq (S := S)
    (by simpa using congr_fun₂ h₁ i j) (by simpa using congr_fun₂ h₂ i j)

/-- A matrix over the forced unitization over `S` whose scalar part comes from a matrix `P` over
`R` is the change of scalars of a matrix with scalar part `P`
(`Unitization.exists_fst_eq_and_mapScalars_eq`, entrywise). -/
private theorem exists_map_fst_eq_and_map_mapScalars_eq {ι κ : Type*}
    {M : Matrix ι κ (Unitization S A)} {P : Matrix ι κ R}
    (h : M.map (fstHom S A : Unitization S A →+* S) = P.map (algebraMap R S)) :
    ∃ M' : Matrix ι κ (Unitization R A), M'.map (fstHom R A : Unitization R A →+* R) = P ∧
      M'.map (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A) = M := by
  choose y hy₁ hy₂ using fun i j ↦
    exists_fst_eq_and_mapScalars_eq (A := A) (x := M i j) (r := P i j)
      (by simpa using congr_fun₂ h i j)
  exact ⟨Matrix.of y, Matrix.ext fun i j ↦ by simpa using hy₁ i j,
    Matrix.ext fun i j ↦ by simpa using hy₂ i j⟩

/-- An idempotent matrix `e` over `A⁺` and its scalar part `s(ε(e))`, included into `A⁺`, are
equivalent if they become equivalent after the change of scalars to `S`. -/
private theorem idempotentEquivalent_of_map_mapScalars {ι : Type*} [Fintype ι]
    {e : Matrix ι ι (Unitization R A)} (he : IsIdempotentElem e)
    (h : Matrix.IdempotentEquivalent
      (e.map (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A))
      ((e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R))).map
        (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A))) :
    Matrix.IdempotentEquivalent e
      (e.map ((algebraMap R (Unitization R A)).comp (fstHom R A : Unitization R A →+* R))) := by
  set ε := (fstHom R A : Unitization R A →+* R) with hε
  set s := algebraMap R (Unitization R A)
  set ψ := (Unitization.mapScalars R S A : Unitization R A →+* Unitization S A) with hψ
  have hS : (e.map ψ).map ((algebraMap S (Unitization S A)).comp
      (fstHom S A : Unitization S A →+* S)) = (e.map (s.comp ε)).map ψ := by
    simp only [Matrix.map_map]
    exact Matrix.ext fun i j ↦ Unitization.ext (by simp [ε, s, ψ]) (by simp [ε, s, ψ])
  have hεS :
      (e.map ψ).map (fstHom S A : Unitization S A →+* S) = (e.map ε).map (algebraMap R S) := by
    rw [Matrix.map_map, ← RingHom.coe_comp, fstHom_comp_mapScalars, RingHom.coe_comp,
      ← Matrix.map_map]
  rw [← hS] at h
  -- The equivalence over `S` can be chosen with scalar parts coming from `R`, and then it lifts.
  obtain ⟨x, y, hx, hy, hxy, hyx, hex, hxf, hfy, hye⟩ :=
    exists_idempotentEquivalent_map_fst_eq h
  rw [hS] at hyx hxf hfy
  obtain ⟨X, hX₁, hX₂⟩ := exists_map_fst_eq_and_map_mapScalars_eq (R := R) (hx.trans hεS)
  obtain ⟨Y, hY₁, hY₂⟩ := exists_map_fst_eq_and_map_mapScalars_eq (R := R) (hy.trans hεS)
  rw [← hε] at hX₁ hY₁
  rw [← hψ] at hX₂ hY₂
  have hsε : (e.map (s.comp ε)).map ε = e.map ε := by
    rw [RingHom.coe_comp, ← Matrix.map_map]
    exact Matrix.map_fstHom_map_algebraMap _
  refine Matrix.idempotentEquivalent_iff.2 ⟨X, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine matrix_eq_of_map_fst_eq_of_map_mapScalars_eq (S := S) ?_ ?_ <;>
    simp only [← hε, ← hψ, Matrix.map_mul, hX₁, hX₂, hY₁, hY₂, hsε, (he.matrix_map ε).eq, hxy,
      hyx, hex, hxf, hfy, hye]

/-- **Relative `K₀` does not depend on the scalar ring: injectivity.** For an algebra `R → S`
and an `S`-algebra `A`, the change of scalars `relativeKZero R A → relativeKZero S A` is
injective. -/
theorem mapScalars_injective :
    Function.Injective (mapScalars S : relativeKZero R A →+ relativeKZero S A) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨n, e, he, hxe⟩ := exists_kZeroEquiv_sub_kZeroEquiv_eq x.property
  -- After the change of scalars, `e ⊕ 1ₖ` and `s(ε(e)) ⊕ 1ₖ` are equivalent for some `k`.
  have h0 := congrArg Subtype.val hx
  rw [coe_mapScalars_apply, ← hxe, map_sub, KZero.map_kZeroEquiv_of_mk,
    KZero.map_kZeroEquiv_of_mk, ZeroMemClass.coe_zero,
    IdempotentMonoid.kZeroEquiv_sub_kZeroEquiv_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  -- That equivalence descends to `R`.
  have key := idempotentEquivalent_of_map_mapScalars (S := S)
    (he.fromBlocks_zero₁₂_zero₂₁
      (.one : IsIdempotentElem (1 : Matrix (Fin k) (Fin k) (Unitization R A))))
  simp only [Matrix.fromBlocks_map, Matrix.map_zero, Matrix.map_one, map_zero, map_one] at key
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, ← hxe, IdempotentMonoid.kZeroEquiv_sub_kZeroEquiv_eq_zero_iff]
  exact ⟨k, key hk⟩

/-- **Relative `K₀` does not depend on the scalar ring: surjectivity.** For an algebra `R → S`
and an `S`-algebra `A`, every relative class over `S` is the change of scalars of a relative class
over `R`. -/
theorem mapScalars_surjective :
    Function.Surjective (mapScalars S : relativeKZero R A →+ relativeKZero S A) := by
  rintro ⟨y, hy⟩
  -- Write the class as `[f] - [1ₙ]` with scalar part `0 ⊕ 1ₙ`. That scalar part comes from `R`, so
  -- `f` is the change of scalars of an idempotent matrix over the forced unitization over `R`.
  obtain ⟨m, n, f, hf, hfε, rfl⟩ := exists_kZeroEquiv_sub_kZeroEquiv_one_eq hy
  have hE : IsIdempotentElem
      (Matrix.fromBlocks 0 0 0 1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :=
    IsIdempotentElem.zero.fromBlocks_zero₁₂_zero₂₁ .one
  obtain ⟨F, hF₁, hF₂⟩ := exists_map_fst_eq_and_map_mapScalars_eq (R := R)
    (P := Matrix.fromBlocks 0 0 0 1) (by
      rw [hfε]
      simp only [Matrix.fromBlocks_map, Matrix.map_zero, Matrix.map_one, map_zero, map_one])
  have hF : IsIdempotentElem F := matrix_eq_of_map_fst_eq_of_map_mapScalars_eq (S := S)
    (by rw [Matrix.map_mul, hF₁, hE.eq]) (by rw [Matrix.map_mul, hF₂, hf.eq])
  refine ⟨⟨IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of (IdempotentMonoid.mk F hF)) -
    IdempotentMonoid.kZeroEquiv _ (GrothendieckAddGroup.of
      (IdempotentMonoid.mk (1 : Matrix (Fin n) (Fin n) (Unitization R A)) .one)), ?_⟩,
    Subtype.ext ?_⟩
  · rw [mem_relativeKZero_iff, map_sub, KZero.map_kZeroEquiv_of_mk, KZero.map_kZeroEquiv_of_mk,
      sub_eq_zero, IdempotentMonoid.mk_congr_matrix _ hE hF₁,
      IdempotentMonoid.mk_fromBlocks_zero_left (1 : Matrix (Fin n) (Fin n) R) .one,
      IdempotentMonoid.mk_congr_matrix _ .one (Matrix.map_one _ (map_zero _) (map_one _))]
  · rw [coe_mapScalars_apply, map_sub, KZero.map_kZeroEquiv_of_mk, KZero.map_kZeroEquiv_of_mk,
      IdempotentMonoid.mk_congr_matrix _ hf hF₂,
      IdempotentMonoid.mk_congr_matrix _ .one (Matrix.map_one _ (map_zero _) (map_one _))]

/-- **Relative `K₀` does not depend on the scalar ring.** For an algebra `R → S` and an `S`-algebra
`A`, the change of scalars from the relative `K₀` of `A` computed on its forced unitization over
`R` to the one computed over `S` is bijective. -/
theorem mapScalars_bijective :
    Function.Bijective (mapScalars S : relativeKZero R A →+ relativeKZero S A) :=
  ⟨mapScalars_injective, mapScalars_surjective⟩

variable (S) in
/-- The change of scalars of relative `K₀` as an isomorphism (`relativeKZero.mapScalars_bijective`).
For `R = ℤ` and `S = ℂ` it identifies the reduced `K₀` of a nonunital complex algebra, computed on
its integral unitization, with its relative `K₀` over `ℂ`. -/
def mapScalarsEquiv : relativeKZero R A ≃+ relativeKZero S A :=
  AddEquiv.ofBijective (mapScalars S) mapScalars_bijective

/-- `relativeKZero.mapScalarsEquiv` is the change of scalars `relativeKZero.mapScalars`. -/
@[simp]
theorem mapScalarsEquiv_apply (x : relativeKZero R A) : mapScalarsEquiv S x = mapScalars S x :=
  (rfl)

end ChangeOfScalars

section Unital

variable {B : Type u} [Ring B] [Algebra R B]

variable (R B) in
/-- The inverse of `relativeKZero.equivKZero`: a class `z` of `B` goes to the class over
`Unitization R B ≃ B × R` with components `z` and `0`. -/
private def ofKZero : KZero B →+ relativeKZero R B :=
  ((KZero.map ((prodAlgEquiv R B).symm : B × R →+* Unitization R B)).comp
      ((KZero.prodEquiv B R).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))).codRestrict _
    fun z ↦ by
      rw [mem_relativeKZero_iff, AddMonoidHom.comp_apply, KZero.map_map,
        fstHom_comp_prodAlgEquiv_symm, ← KZero.prodEquiv_apply_snd]
      simp

private theorem coe_ofKZero_apply (z : KZero B) :
    (ofKZero R B z : KZero (Unitization R B)) =
      KZero.map ((prodAlgEquiv R B).symm : B × R →+* Unitization R B)
        ((KZero.prodEquiv B R).symm (z, 0)) :=
  (rfl)

variable (R B) in
/-- **Relative `K₀` of a unital algebra is its `K₀`.** For a unital `R`-algebra `B`, the
homomorphism induced by `Unitization R B → B`, `(r, b) ↦ r • 1 + b`, restricts to an
isomorphism from the relative `K₀` of `B`, computed on its forced unitization, onto `K₀(B)`. The
inverse sends a class `z` to the class over `Unitization R B ≃ B × R` with components `z` and
`0`. -/
def equivKZero : relativeKZero R B ≃+ KZero B :=
  AddMonoidHom.toAddEquiv
    ((KZero.map (lift (NonUnitalAlgHom.id R B) : Unitization R B →+* B)).comp
      (relativeKZero R B).subtype)
    (ofKZero R B)
    (by
      ext ⟨x, hx⟩
      -- Through `Unitization R B ≃ B × R`, the components of `x` are its image in `K₀(B)` and
      -- its augmentation, which vanishes.
      have h : (KZero.map (lift (NonUnitalAlgHom.id R B) : Unitization R B →+* B) x,
          (0 : KZero R)) =
          KZero.prodEquiv B R (KZero.map (prodAlgEquiv R B : Unitization R B →+* B × R) x) := by
        refine Prod.ext ?_ ?_
        · rw [KZero.prodEquiv_apply_fst, KZero.map_map, fst_comp_prodAlgEquiv]
        · rw [KZero.prodEquiv_apply_snd, KZero.map_map, snd_comp_prodAlgEquiv,
            mem_relativeKZero_iff.1 hx]
      simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, AddMonoidHom.id_apply,
        coe_ofKZero_apply, h, AddEquiv.symm_apply_apply]
      have hψφ : ((prodAlgEquiv R B).symm : B × R →+* Unitization R B).comp
          (prodAlgEquiv R B : Unitization R B →+* B × R) = RingHom.id _ :=
        RingHom.ext (prodAlgEquiv R B).symm_apply_apply
      rw [KZero.map_map, hψφ, KZero.map_id, AddMonoidHom.id_apply])
    (by
      ext z
      simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, coe_ofKZero_apply,
        KZero.map_map, lift_comp_prodAlgEquiv_symm, ← KZero.prodEquiv_apply_fst,
        AddEquiv.apply_symm_apply, AddMonoidHom.id_apply])

/-- `relativeKZero.equivKZero` is induced by `Unitization R B → B`, `(r, b) ↦ r • 1 + b`. -/
@[simp]
theorem equivKZero_apply (x : relativeKZero R B) :
    equivKZero R B x =
      KZero.map (lift (NonUnitalAlgHom.id R B) : Unitization R B →+* B) x :=
  (rfl)

/-- The inverse of `relativeKZero.equivKZero` sends a class `z` of `B` to the class over
`Unitization R B ≃ B × R` with components `z` and `0`. -/
@[simp]
theorem coe_equivKZero_symm_apply (z : KZero B) :
    ((equivKZero R B).symm z : KZero (Unitization R B)) =
      KZero.map ((prodAlgEquiv R B).symm : B × R →+* Unitization R B)
        ((KZero.prodEquiv B R).symm (z, 0)) :=
  (rfl)

/-- The identifications of relative `K₀` with `K₀(B)` commute with the change of scalars: for an
algebra `R → S` and a unital `S`-algebra `B`, a relative class over `R` and its change of scalars
to `S` have the same image in `K₀(B)`. -/
theorem equivKZero_mapScalars {S : Type u} [CommRing S] [Algebra R S] [Algebra S B]
    [IsScalarTower R S B] (x : relativeKZero R B) :
    equivKZero S B (mapScalars S x) = equivKZero R B x := by
  -- `(r, b) ↦ r • 1 + b` on `Unitization S B` restricts to the same map on `Unitization R B`.
  have h : (lift (NonUnitalAlgHom.id S B) : Unitization S B →+* B).comp
      (Unitization.mapScalars R S B : Unitization R B →+* Unitization S B) =
      (lift (NonUnitalAlgHom.id R B) : Unitization R B →+* B) :=
    RingHom.ext fun y ↦ by simp [← IsScalarTower.algebraMap_apply]
  rw [equivKZero_apply, equivKZero_apply, coe_mapScalars_apply, KZero.map_map, h]

end Unital

end relativeKZero

end TauCeti
