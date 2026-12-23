/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.Algebra.Group.Hom.CompatibleRoots
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# The slope protorus

The slope protorus over a commutative semiring `R` is the diagonalizable group `D = D(ℚ)` whose
character group is the additive group of rational numbers. Its coordinate ring is the group algebra
`R[ℚ]`, for the multiplicative presentation `Multiplicative ℚ` of `ℚ`. It is not of finite type: it
is the limit of copies of the multiplicative group `𝔾ₘ` under the power maps, so a point of `D` is
a unit together with a compatible system of roots of it.

A homomorphism `D → G` to an affine group with coordinate ring `H` is a morphism of bialgebras
`H →ₐc[R] R[ℚ]`. It is a rational analogue of a cocharacter `𝔾ₘ → G`, and it is the form taken by
the Newton (or slope) homomorphism of an isocrystal with additional structure. This file treats the
protorus itself and the homomorphisms `D → 𝔾ₘ`, which are the slopes.

## Main definitions

* `TauCeti.SlopeProtorus.CoordinateRing R`: the coordinate ring `R[ℚ]` of `D`.
* `TauCeti.SlopeProtorus.scale R r`: multiplication by `r : ℚ` on `D`, given by `[q] ↦ [q r]`. A
  homomorphism `ν : D → G` precomposed with it is `r ν`.
* `TauCeti.SlopeProtorus.character R q`: the character `D → 𝔾ₘ` of slope `q`, given by
  `Tⁿ ↦ [n q]`.
* `TauCeti.SlopeProtorus.characterAddEquiv R`: over a base with connected spectrum, the characters
  of `D` are the rational numbers.
* `TauCeti.SlopeProtorus.pointsMulEquiv R A`: the `A`-points of `D` are the compatible systems of
  roots in `Aˣ`.

## Main results

* `TauCeti.SlopeProtorus.scale_bijective`: `D` is uniquely divisible, that is, multiplication by
  `r ≠ 0` is an automorphism.
* `TauCeti.SlopeProtorus.character_injective`: characters of different slopes are different.
* `TauCeti.SlopeProtorus.val_pointsMulEquiv_apply_eq_character`: the `n`-th root in the system of a
  point is its value under the character of slope `1 / n`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.1.
* R. Kottwitz, *Isocrystals with additional structure*, §§2–4.
-/

public section

open Multiplicative WithConv
open scoped LaurentPolynomial

namespace TauCeti.SlopeProtorus

/-- The coordinate ring of the slope protorus: the group algebra of the additive group `ℚ`, in its
multiplicative presentation. -/
abbrev CoordinateRing (R : Type*) [CommSemiring R] : Type _ :=
  MonoidAlgebra R (Multiplicative ℚ)

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-! ### Multiplication by a rational number -/

/-- Multiplication by the rational number `r` on the slope protorus, on coordinate rings. It sends
the character `[q]` to `[q * r]`. -/
noncomputable def scale (r : ℚ) : CoordinateRing R →ₐc[R] CoordinateRing R :=
  MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight r))

/-- Multiplication by `r` is the map of group algebras induced by multiplication by `r` on `ℚ`. -/
theorem scale_def (r : ℚ) : scale R r =
    MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight r)) :=
  (rfl)

/-- Multiplication by `r` sends the character `[q]` to `[q * r]`. -/
@[simp]
theorem scale_single (r : ℚ) (q : Multiplicative ℚ) (a : R) :
    scale R r (MonoidAlgebra.single q a) = MonoidAlgebra.single (ofAdd (q.toAdd * r)) a :=
  MonoidAlgebra.mapDomainBialgHom_single _ q a

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem scale_one : scale R 1 = BialgHom.id R (CoordinateRing R) := by
  rw [scale_def, ← MonoidAlgebra.mapDomainBialgHom_id]
  exact congrArg _ (MonoidHom.ext fun q ↦ toAdd.injective (mul_one q.toAdd))

/-- Multiplication by `0` is the trivial endomorphism. -/
@[simp]
theorem scale_zero : scale R 0 =
    (Bialgebra.unitBialgHom R (CoordinateRing R)).comp
      (Bialgebra.counitBialgHom R (CoordinateRing R)) := by
  refine MonoidAlgebra.bialgHom_ext (fun q ↦ ?_) (Subsingleton.elim _ _)
  simp [MonoidAlgebra.one_def]

/-- Multiplications compose by multiplying the rational numbers. -/
@[simp]
theorem scale_comp_scale (r s : ℚ) : (scale R r).comp (scale R s) = scale R (s * r) := by
  refine MonoidAlgebra.bialgHom_ext (fun q ↦ ?_) (Subsingleton.elim _ _)
  simp [mul_assoc]

/-- The slope protorus is uniquely divisible: multiplication by a nonzero rational number is an
automorphism of it. -/
theorem scale_bijective {r : ℚ} (hr : r ≠ 0) : Function.Bijective (scale R r) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨scale R r⁻¹, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    rw [← BialgHom.comp_apply, scale_comp_scale] <;> simp [hr]

/-! ### Characters -/

/-- The character `D → 𝔾ₘ` of slope `q` of the slope protorus, on coordinate rings. It sends `Tⁿ`
to `[n * q]`. -/
noncomputable def character (q : ℚ) : R[T;T⁻¹] →ₐc[R] CoordinateRing R :=
  (MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative (zmultiplesHom ℚ q))).comp
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom

/-- The character of slope `q` is the map of group algebras induced by `n ↦ n q`, after the
identification of Laurent polynomials with the group algebra of `Multiplicative ℤ`. -/
theorem character_def (q : ℚ) : character R q =
    (MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative (zmultiplesHom ℚ q))).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom :=
  (rfl)

/-- The character of slope `q` sends the monomial `a Tⁿ` to `a [n q]`. -/
-- Not `@[simp]`: Mathlib's simp lemma `LaurentPolynomial.single_eq_C_mul_T` rewrites the monomial.
theorem character_single (q : ℚ) (n : ℤ) (a : R) :
    character R q (AddMonoidAlgebra.single n a) = MonoidAlgebra.single (ofAdd (n * q)) a := by
  rw [character_def, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
    AddMonoidAlgebra.toMultiplicativeBialgEquiv_single, MonoidAlgebra.mapDomainBialgHom_single]
  simp

/-- The character of slope `q` sends `Tⁿ` to `[n q]`. -/
@[simp]
theorem character_T (q : ℚ) (n : ℤ) :
    character R q (LaurentPolynomial.T n) = MonoidAlgebra.single (ofAdd (n * q)) 1 :=
  character_single R q n 1

/-- The character of slope `0` is the trivial homomorphism. -/
@[simp]
theorem character_zero : character R 0 =
    (Bialgebra.unitBialgHom R (CoordinateRing R)).comp
      (Bialgebra.counitBialgHom R R[T;T⁻¹]) := by
  refine AddMonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  simp [MonoidAlgebra.one_def]

/-- Multiplication by `r` on the slope protorus multiplies the slope of a character by `r`. -/
@[simp]
theorem scale_comp_character (r q : ℚ) :
    (scale R r).comp (character R q) = character R (q * r) := by
  refine AddMonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  simp [mul_assoc]

/-- The coordinate map of a character of nonzero slope is injective. -/
theorem character_apply_injective {q : ℚ} (hq : q ≠ 0) : Function.Injective (character R q) := by
  have hinj : Function.Injective (AddMonoidHom.toMultiplicative (zmultiplesHom ℚ q)) :=
    fun m n h ↦ toAdd.injective (by simpa [hq] using h)
  exact (MonoidAlgebra.mapDomain_injective hinj).comp
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective

/-- Characters of different slopes are different. In particular a character whose slope is not an
integer differs from every character of integral slope. -/
theorem character_injective [Nontrivial R] : Function.Injective (character R) := fun q r h ↦ by
  have h1 := DFunLike.congr_fun h (LaurentPolynomial.T 1)
  rw [character_T, character_T] at h1
  simpa using MonoidAlgebra.single_left_injective one_ne_zero h1

/-- Two characters are equal exactly when their slopes are. -/
@[simp]
theorem character_inj [Nontrivial R] {q r : ℚ} : character R q = character R r ↔ q = r :=
  (character_injective R).eq_iff

/-- Characters multiply by adding their slopes. -/
theorem toConv_character_add (q r : ℚ) :
    toConv (character R (q + r)) = toConv (character R q) * toConv (character R r) := by
  refine ofConv_injective (AddMonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _))
  simp only [AddMonoidAlgebra.convMul_bialgHom_single_one, character_single,
    MonoidAlgebra.single_mul_single, one_mul, mul_add, ofAdd_add]

end CommSemiring

section Connected

variable (R : Type*) [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

/-- Over a base with connected spectrum, every homomorphism `D → 𝔾ₘ` is a character of rational
slope. -/
theorem character_surjective : Function.Surjective (character R) := fun f ↦ by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  obtain ⟨φ, hφ⟩ := MonoidAlgebra.mapDomainBialgHom_surjective R (f.comp e.symm.toBialgHom)
  refine ⟨(φ (ofAdd 1)).toAdd,
    AddMonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)⟩
  have hn := DFunLike.congr_fun hφ (MonoidAlgebra.single (ofAdd n) 1)
  rw [MonoidAlgebra.mapDomainBialgHom_single, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
    AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single, toAdd_ofAdd] at hn
  rw [← hn, character_single, MonoidHom.apply_mint _ φ (ofAdd n), toAdd_ofAdd, ← zsmul_eq_mul,
    ofAdd_zsmul, ofAdd_toAdd]

/-- **The characters of the slope protorus are the rational numbers**: over a base with connected
spectrum, `q ↦ character R q` identifies the additive group `ℚ` with the group of homomorphisms
`D → 𝔾ₘ`. -/
noncomputable def characterAddEquiv :
    ℚ ≃+ Additive (WithConv (R[T;T⁻¹] →ₐc[R] CoordinateRing R)) :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  { (Equiv.ofBijective (character R) ⟨character_injective R, character_surjective R⟩).trans
      ((WithConv.equiv _).symm.trans Additive.ofMul) with
    map_add' := fun q r ↦ congrArg Additive.ofMul (toConv_character_add R q r) }

/-- The rational number `q` corresponds to the character of slope `q`. -/
@[simp]
theorem characterAddEquiv_apply (q : ℚ) :
    characterAddEquiv R q = Additive.ofMul (toConv (character R q)) :=
  (rfl)

end Connected

/-! ### Points -/

section Points

variable (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **The points of the slope protorus are compatible systems of roots of units.** The `A`-points
of `D` are the families `(uₙ)` of units of `A`, indexed by the positive integers, with
`u_{mn} ^ m = uₙ`. This presents `D` as the limit of copies of `𝔾ₘ` under the power maps. -/
noncomputable def pointsMulEquiv :
    WithConv (CoordinateRing R →ₐ[R] A) ≃* compatibleRoots Aˣ :=
  (DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).trans (ratHomEquivCompatibleRoots Aˣ)

variable {R A}

/-- The `n`-th root in the system of a point of `D` is the value of the point at `[1 / n]`. -/
@[simp]
theorem val_pointsMulEquiv_apply (f : WithConv (CoordinateRing R →ₐ[R] A)) (n : ℕ+) :
    ((pointsMulEquiv R A f : ℕ+ → Aˣ) n : A) =
      f.ofConv (MonoidAlgebra.single (ofAdd ((n : ℕ) : ℚ)⁻¹) 1) := by
  simp [pointsMulEquiv]

/-- The `n`-th root in the system of a point of `D` is the value at the coordinate of `𝔾ₘ` of the
image of the point under the character of slope `1 / n`. -/
theorem val_pointsMulEquiv_apply_eq_character (f : WithConv (CoordinateRing R →ₐ[R] A)) (n : ℕ+) :
    ((pointsMulEquiv R A f : ℕ+ → Aˣ) n : A) =
      f.ofConv (character R ((n : ℕ) : ℚ)⁻¹ (LaurentPolynomial.T 1)) := by
  simp

/-- The point of `D` of a compatible system of roots `u` takes the value `uₙ ^ k` at `[k / n]`. -/
@[simp]
theorem ofConv_pointsMulEquiv_symm_single (u : compatibleRoots Aˣ) (n : ℕ+) (k : ℤ) :
    ((pointsMulEquiv R A).symm u).ofConv (MonoidAlgebra.single (ofAdd ((k : ℚ) / (n : ℕ))) 1) =
      ((u : ℕ+ → Aˣ) n ^ k : Aˣ) := by
  simp [pointsMulEquiv]

/-- The system of roots of a point is natural in the value algebra. -/
theorem val_pointsMulEquiv_mapValue {B : Type*} [CommSemiring B] [Algebra R B] (φ : A →ₐ[R] B)
    (f : WithConv (CoordinateRing R →ₐ[R] A)) (n : ℕ+) :
    ((pointsMulEquiv R B (AlgHom.mapValue φ f) : ℕ+ → Bˣ) n : B) =
      φ ((pointsMulEquiv R A f : ℕ+ → Aˣ) n : A) := by
  simp

end Points

end TauCeti.SlopeProtorus
