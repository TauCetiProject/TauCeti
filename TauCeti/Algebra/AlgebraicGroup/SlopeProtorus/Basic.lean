/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Character
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.Algebra.Group.Hom.CompatibleRoots
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Group.TypeTags.Hom

/-!
# The slope protorus

The slope protorus over a commutative semiring `R` is the diagonalizable group `D = D(ℚ)` attached
to the additive group of rational numbers. Its coordinate ring is the group algebra `R[ℚ]`, for the
multiplicative presentation `Multiplicative ℚ` of `ℚ`. Over a commutative ring with connected
spectrum its characters are the rational numbers; over a nonzero commutative ring with disconnected
spectrum there are more. Over a nonzero base it is not of finite type: it is the limit of copies of
the multiplicative group `𝔾ₘ` under the power maps, so a point of `D` is a unit together with a
compatible system of roots of it.

A homomorphism `D → G` to an affine group with coordinate ring `H` is a morphism of bialgebras
`H →ₐc[R] R[ℚ]`. The statements below only ask that `H` be a bialgebra, so `G` may be a monoid, and
they allow `D(M)` for an additive commutative monoid `M`. Such a homomorphism is a rational analogue
of a cocharacter `𝔾ₘ → G`, and it is the form taken by
the Newton (or slope) homomorphism of an isocrystal with additional structure. This file treats the
protorus itself, the homomorphism `D → D(M)` attached to an additive map `M → ℚ`, and the
homomorphisms `D → 𝔾ₘ`, which are the slopes.

## Main definitions

* `TauCeti.SlopeProtorus.CoordinateRing R`: the coordinate ring `R[ℚ]` of `D`.
* `TauCeti.SlopeProtorus.toDiagonalizable R ν`: the coordinate map of the homomorphism `D → D(M)`
  attached to `ν : M →+ ℚ`.
* `TauCeti.SlopeProtorus.scale R r`: multiplication by `r : ℚ` on `D`, given by `[q] ↦ [q r]`. A
  homomorphism `ν : D → G` precomposed with it is `r ν`.
* `TauCeti.SlopeProtorus.character R q`: the character `D → 𝔾ₘ` of slope `q`, given by
  `Tⁿ ↦ [n q]`.
* `TauCeti.SlopeProtorus.characterAddEquiv R`: over a commutative ring with connected spectrum,
  the characters of `D` are the rational numbers.
* `TauCeti.SlopeProtorus.pointsMulEquiv R A`: the `A`-points of `D` are the compatible systems of
  roots in `Aˣ`.

## Main results

* `TauCeti.SlopeProtorus.toDiagonalizable_comp`: functoriality in the diagonalizable group.
* `TauCeti.SlopeProtorus.toConv_scale_natCast_comp`: for a natural number `n`, the homomorphism
  `n ν` is the `n`-th convolution power of `ν`; `TauCeti.SlopeProtorus.mapDomain_scale_natCast` is
  the version for a point of `D`.
* `TauCeti.SlopeProtorus.scale_apply_bijective`: `D` is uniquely divisible, that is, multiplication
  by `r ≠ 0` is an automorphism. So `ν` is determined by `r ν`
  (`TauCeti.SlopeProtorus.scale_comp_injective`).
* `TauCeti.SlopeProtorus.coeff_character_mem`: the coefficients of the image of a Laurent polynomial
  `p` under a character lie in every additive submonoid that contains the coefficients of `p`.
* `TauCeti.SlopeProtorus.character_injective`: over a nonzero base, characters of different slopes
  are different.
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

/-! ### Homomorphisms to diagonalizable groups -/

section ToDiagonalizable

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- The coordinate map `R[M] → R[ℚ]` of the homomorphism `D → D(M)` from the slope protorus
attached to an additive map `ν : M → ℚ`. Here `M` is an additive commutative monoid, and `D(M)` is
the affine monoid scheme with coordinate bialgebra `R[M]`, a diagonalizable group when `M` is a
group. -/
noncomputable def toDiagonalizable (ν : M →+ ℚ) :
    MonoidAlgebra R (Multiplicative M) →ₐc[R] CoordinateRing R :=
  MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative ν)

/-- The coordinate map attached to `ν` is the map of group algebras induced by `ν`. -/
theorem toDiagonalizable_def (ν : M →+ ℚ) : toDiagonalizable R ν =
    MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative ν) :=
  (rfl)

/-- The coordinate map attached to `ν` sends the character `[m]` to `[ν m]`. -/
@[simp]
theorem toDiagonalizable_single (ν : M →+ ℚ) (m : Multiplicative M) (a : R) :
    toDiagonalizable R ν (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (ofAdd (ν m.toAdd)) a :=
  MonoidAlgebra.mapDomainBialgHom_single _ m a

/-- Functoriality in the diagonalizable group: the composite of the homomorphism attached to
`ν : N → ℚ` with the homomorphism `D(N) → D(M)` induced by `f : M → N` is the one attached to
`ν ∘ f`. -/
theorem toDiagonalizable_comp (ν : N →+ ℚ) (f : M →+ N) :
    toDiagonalizable R (ν.comp f) = (toDiagonalizable R ν).comp
      (MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative f)) :=
  MonoidAlgebra.mapDomainBialgHom_comp (AddMonoidHom.toMultiplicative ν)
    (AddMonoidHom.toMultiplicative f)

/-- The homomorphism attached to the zero map is trivial. -/
@[simp]
theorem toDiagonalizable_zero : toDiagonalizable R (0 : M →+ ℚ) =
    (Bialgebra.unitBialgHom R (CoordinateRing R)).comp
      (Bialgebra.counitBialgHom R (MonoidAlgebra R (Multiplicative M))) := by
  rw [toDiagonalizable_def, show AddMonoidHom.toMultiplicative (0 : M →+ ℚ) = 1 by ext; simp]
  exact toConv_injective (TauCeti.MonoidAlgebra.toConv_mapDomainBialgHom_one R)

/-- Homomorphisms attached to additive maps multiply by adding the maps. -/
@[simp]
theorem toConv_toDiagonalizable_add (ν ν' : M →+ ℚ) :
    toConv (toDiagonalizable R (ν + ν')) =
      toConv (toDiagonalizable R ν) * toConv (toDiagonalizable R ν') := by
  rw [toDiagonalizable_def, AddMonoidHom.toMultiplicative_add,
    TauCeti.MonoidAlgebra.toConv_mapDomainBialgHom_mul, toDiagonalizable_def, toDiagonalizable_def]

end ToDiagonalizable

/-! ### Multiplication by a rational number -/

/-- Multiplication by the rational number `r` on the slope protorus, on coordinate rings. It sends
the character `[q]` to `[q * r]`. -/
noncomputable def scale (r : ℚ) : CoordinateRing R →ₐc[R] CoordinateRing R :=
  toDiagonalizable R (AddMonoidHom.mulRight r)

/-- Multiplication by `r` is the endomorphism attached to multiplication by `r` on `ℚ`. -/
theorem scale_def (r : ℚ) : scale R r = toDiagonalizable R (AddMonoidHom.mulRight r) :=
  (rfl)

/-- Multiplication by `r` sends the character `[q]` to `[q * r]`. -/
@[simp]
theorem scale_single (r : ℚ) (q : Multiplicative ℚ) (a : R) :
    scale R r (MonoidAlgebra.single q a) = MonoidAlgebra.single (ofAdd (q.toAdd * r)) a :=
  toDiagonalizable_single R _ q a

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem scale_one : scale R 1 = BialgHom.id R (CoordinateRing R) := by
  refine MonoidAlgebra.bialgHom_ext (fun q ↦ ?_) (Subsingleton.elim _ _)
  simp

/-- Multiplication by `0` is the trivial endomorphism. -/
@[simp]
theorem scale_zero : scale R 0 =
    (Bialgebra.unitBialgHom R (CoordinateRing R)).comp
      (Bialgebra.counitBialgHom R (CoordinateRing R)) := by
  rw [scale_def, show AddMonoidHom.mulRight (0 : ℚ) = 0 by ext; simp, toDiagonalizable_zero]

/-- Multiplications compose by multiplying the rational numbers. -/
@[simp]
theorem scale_comp_scale (r s : ℚ) : (scale R r).comp (scale R s) = scale R (s * r) := by
  refine MonoidAlgebra.bialgHom_ext (fun q ↦ ?_) (Subsingleton.elim _ _)
  simp [mul_assoc]

/-- The multiple by `r` of the multiple by `s` of a homomorphism `ν : D → G` is `(s r) ν`. -/
@[simp]
theorem scale_comp_scale_comp {H : Type*} [Semiring H] [Bialgebra R H] (r s : ℚ)
    (ν : H →ₐc[R] CoordinateRing R) :
    (scale R r).comp ((scale R s).comp ν) = (scale R (s * r)).comp ν := by
  rw [← BialgHom.comp_assoc, scale_comp_scale]

/-- Multiplication by a sum is the product of the multiplications, for the convolution product. -/
@[simp]
theorem toConv_scale_add (r s : ℚ) :
    toConv (scale R (r + s)) = toConv (scale R r) * toConv (scale R s) := by
  rw [scale_def, scale_def, scale_def, ← toConv_toDiagonalizable_add,
    show AddMonoidHom.mulRight (r + s) = .mulRight r + .mulRight s by ext; simp [mul_add]]

/-- Multiplication by a natural number `n` is induced by the `n`-th power of the identity of the
character group. -/
private theorem scale_natCast (n : ℕ) :
    scale R n = MonoidAlgebra.mapDomainBialgHom R (MonoidHom.id (Multiplicative ℚ) ^ n) := by
  refine MonoidAlgebra.bialgHom_ext (fun q ↦ ?_) (Subsingleton.elim _ _)
  rw [scale_single, MonoidAlgebra.mapDomainBialgHom_single, pow_apply, MonoidHom.id_apply,
    mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd]

/-- Multiplication by a natural number `n` is the `n`-th power of the identity, for the convolution
product. -/
theorem toConv_scale_natCast (n : ℕ) :
    toConv (scale R n) = toConv (BialgHom.id R (CoordinateRing R)) ^ n := by
  rw [scale_natCast, TauCeti.MonoidAlgebra.toConv_mapDomainBialgHom_pow,
    MonoidAlgebra.mapDomainBialgHom_id]

/-- For a natural number `n`, the multiple `n ν` of a homomorphism `ν : D → G` is its `n`-th power
for the convolution product of algebra maps `H → R[ℚ]`, the product of the points of `G` with values
in the coordinate ring of `D`. Here `G` need not be commutative, and it may be a monoid. -/
theorem toConv_scale_natCast_comp {H : Type*} [Semiring H] [Bialgebra R H]
    (ν : H →ₐc[R] CoordinateRing R) (n : ℕ) :
    toConv ((scale R n).comp ν : H →ₐ[R] CoordinateRing R) =
      toConv (ν : H →ₐ[R] CoordinateRing R) ^ n := by
  rw [scale_natCast, DiagonalizableGroup.toConv_mapDomainBialgHom_pow_comp,
    MonoidAlgebra.mapDomainBialgHom_id, BialgHom.id_comp]

/-- The multiple `n z` of a point `z` of the slope protorus by a natural number `n` is the `n`-th
power of `z` in the group of points. -/
theorem mapDomain_scale_natCast {A : Type*} [CommSemiring A] [Algebra R A] (n : ℕ)
    (z : WithConv (CoordinateRing R →ₐ[R] A)) :
    BialgHom.mapDomain (scale R n) z = z ^ n := by
  rw [← BialgHom.mapDomain_id_pow, ← toConv_scale_natCast, ofConv_toConv]

/-- The slope protorus is uniquely divisible: multiplication by a nonzero rational number is an
automorphism of it. -/
theorem scale_apply_bijective {r : ℚ} (hr : r ≠ 0) : Function.Bijective (scale R r) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨scale R r⁻¹, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    rw [← BialgHom.comp_apply, scale_comp_scale] <;> simp [hr]

/-- A homomorphism `ν` from the slope protorus is determined by its multiple `r ν` with `r ≠ 0`. -/
theorem scale_comp_injective {r : ℚ} (hr : r ≠ 0) {H : Type*} [Semiring H] [Bialgebra R H] :
    Function.Injective fun ν : H →ₐc[R] CoordinateRing R ↦ (scale R r).comp ν := fun _ _ h ↦
  BialgHom.ext fun x ↦ (scale_apply_bijective R hr).1 (DFunLike.congr_fun h x)

/-- For `r ≠ 0`, a homomorphism `ν` from the slope protorus is trivial exactly when `r ν` is. -/
@[simp]
theorem scale_comp_eq_unitBialgHom_comp_counitBialgHom_iff {r : ℚ} (hr : r ≠ 0) {H : Type*}
    [Semiring H] [Bialgebra R H] {ν : H →ₐc[R] CoordinateRing R} :
    (scale R r).comp ν =
        (Bialgebra.unitBialgHom R (CoordinateRing R)).comp (Bialgebra.counitBialgHom R H) ↔
      ν = (Bialgebra.unitBialgHom R (CoordinateRing R)).comp (Bialgebra.counitBialgHom R H) :=
  (scale_comp_injective R hr).eq_iff' (BialgHom.comp_unitBialgHom_comp_counitBialgHom _)

/-! ### Characters -/

/-- The character `D → 𝔾ₘ` of slope `q` of the slope protorus, on coordinate rings. It sends `Tⁿ`
to `[n * q]`. -/
noncomputable def character (q : ℚ) : R[T;T⁻¹] →ₐc[R] CoordinateRing R :=
  (toDiagonalizable R (zmultiplesHom ℚ q)).comp
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom

/-- The character of slope `q` is the homomorphism attached to `n ↦ n q`, after the identification
of Laurent polynomials with the group algebra of `Multiplicative ℤ`. -/
theorem character_def (q : ℚ) : character R q =
    (toDiagonalizable R (zmultiplesHom ℚ q)).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom :=
  (rfl)

/-- The character of slope `q` sends the monomial `a Tⁿ` to `a [n q]`. -/
-- Not `@[simp]`: Mathlib's simp lemma `LaurentPolynomial.single_eq_C_mul_T` rewrites the monomial.
theorem character_single (q : ℚ) (n : ℤ) (a : R) :
    character R q (AddMonoidAlgebra.single n a) = MonoidAlgebra.single (ofAdd (n * q)) a := by
  rw [character_def, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
    AddMonoidAlgebra.toMultiplicativeBialgEquiv_single, toDiagonalizable_single]
  simp

/-- The character of slope `q` sends `Tⁿ` to `[n q]`. -/
@[simp]
theorem character_T (q : ℚ) (n : ℤ) :
    character R q (LaurentPolynomial.T n) = MonoidAlgebra.single (ofAdd (n * q)) 1 :=
  character_single R q n 1

variable {R} in
/-- If the coefficients of a Laurent polynomial `p` lie in an additive submonoid `s` of `R`, so do
those of its image under the character of slope `q`. -/
theorem coeff_character_mem {S : Type*} [SetLike S R] [AddSubmonoidClass S R] {s : S}
    {p : R[T;T⁻¹]} (hp : ∀ n, p.coeff n ∈ s) (q : ℚ) (x : Multiplicative ℚ) :
    (character R q p).coeff x ∈ s := by
  rw [← AddMonoidAlgebra.sum_coeff_single p, Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum,
    sum_apply]
  refine sum_mem fun n _ ↦ ?_
  rw [character_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  exacts [hp n, zero_mem s]

/-- The character of slope `0` is the trivial homomorphism. -/
@[simp]
theorem character_zero : character R 0 =
    (Bialgebra.unitBialgHom R (CoordinateRing R)).comp
      (Bialgebra.counitBialgHom R R[T;T⁻¹]) := by
  refine AddMonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  simp

/-- Multiplication by `r` on the slope protorus multiplies the slope of a character by `r`. -/
@[simp]
theorem scale_comp_character (r q : ℚ) :
    (scale R r).comp (character R q) = character R (q * r) := by
  refine AddMonoidAlgebra.bialgHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  simp [mul_assoc]

/-- For a cocharacter `l` of `G`, the multiple by `r` of the homomorphism `D → 𝔾ₘ → G` through the
character of slope `q` is the one through the character of slope `q r`. -/
@[simp]
theorem scale_comp_character_comp {H : Type*} [Semiring H] [Bialgebra R H] (r q : ℚ)
    (l : H →ₐc[R] R[T;T⁻¹]) :
    (scale R r).comp ((character R q).comp l) = (character R (q * r)).comp l := by
  rw [← BialgHom.comp_assoc, scale_comp_character]

/-- The coordinate map of a character of nonzero slope is injective. -/
theorem character_apply_injective {q : ℚ} (hq : q ≠ 0) : Function.Injective (character R q) := by
  rw [character_def, toDiagonalizable_def, BialgHom.coe_comp, BialgEquiv.coe_toBialgHom]
  exact (TauCeti.MonoidAlgebra.mapDomainBialgHom_injective_of_injective R
    ((AddMonoidHom.toMultiplicative_injective_iff _).mpr (smul_left_injective ℤ hq))).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective

/-- A cocharacter `l` of `G` is determined by the homomorphism `D → 𝔾ₘ → G` through the character of
a nonzero slope. -/
theorem character_comp_injective {q : ℚ} (hq : q ≠ 0) {H : Type*} [Semiring H] [Bialgebra R H] :
    Function.Injective fun l : H →ₐc[R] R[T;T⁻¹] ↦ (character R q).comp l := fun _ _ h ↦
  BialgHom.ext fun x ↦ character_apply_injective R hq (DFunLike.congr_fun h x)

/-- The coordinate map of a character of nonzero slope has a linear left inverse. -/
theorem exists_comp_character_eq_id {q : ℚ} (hq : q ≠ 0) :
    ∃ ρ : CoordinateRing R →ₗ[R] R[T;T⁻¹],
      ρ ∘ₗ (character R q : R[T;T⁻¹] →ₐ[R] CoordinateRing R).toLinearMap = .id := by
  have hinj := (AddMonoidHom.toMultiplicative_injective_iff (zmultiplesHom ℚ q)).mpr
    (smul_left_injective ℤ hq)
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  refine ⟨(e.symm : _ ≃ₐ[R] _).toLinearMap ∘ₗ MonoidAlgebra.comapDomainLinearMap _ hinj,
    LinearMap.ext fun x ↦ ?_⟩
  have h := LinearMap.congr_fun
    (TauCeti.MonoidAlgebra.comapDomainLinearMap_comp_mapDomainBialgHom _ hinj) (e x)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom,
    LinearMap.id_apply] at h
  simp [character_def, toDiagonalizable_def, e, h]

/-- Over a nonzero base, characters of different slopes are different. In particular a character
whose slope is not an integer differs from every character of integral slope. -/
theorem character_injective [Nontrivial R] : Function.Injective (character R) := fun q r h ↦ by
  have h1 := DFunLike.congr_fun h (LaurentPolynomial.T 1)
  rw [character_T, character_T] at h1
  simpa using MonoidAlgebra.single_left_injective one_ne_zero h1

/-- Over a nonzero base, two characters are equal exactly when their slopes are. -/
@[simp]
theorem character_inj [Nontrivial R] {q r : ℚ} : character R q = character R r ↔ q = r :=
  (character_injective R).eq_iff

/-- Over a nonzero base, multiplications by different rational numbers are different. -/
theorem scale_injective [Nontrivial R] : Function.Injective (scale R) := fun r s h ↦ by
  simpa using congrArg (fun F ↦ F.comp (character R 1)) h

/-- Over a nonzero base, two multiplications are equal exactly when the rational numbers are. -/
@[simp]
theorem scale_inj [Nontrivial R] {r s : ℚ} : scale R r = scale R s ↔ r = s :=
  (scale_injective R).eq_iff

/-- The character of slope `q` is the one attached to the group-like element `[q]` of `R[ℚ]`. -/
theorem toConv_character (q : ℚ) : toConv (character R q) =
    MultiplicativeGroup.groupLikeMulEquivBialgHom
      (TauCeti.MonoidAlgebra.groupLikeOf R (Multiplicative ℚ) (ofAdd q)) := by
  rw [← MulEquiv.symm_apply_eq, MultiplicativeGroup.groupLikeMulEquivBialgHom_symm_apply]
  exact GroupLike.val_injective (by simp)

/-- Characters multiply by adding their slopes. -/
@[simp]
theorem toConv_character_add (q r : ℚ) :
    toConv (character R (q + r)) = toConv (character R q) * toConv (character R r) := by
  simp only [toConv_character, ofAdd_add, map_mul]

end CommSemiring

section Connected

variable (R : Type*) [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

/-- **The characters of the slope protorus are the rational numbers**: over a base with connected
spectrum, `q ↦ character R q` identifies the additive group `ℚ` with the group of homomorphisms
`D → 𝔾ₘ`. -/
noncomputable def characterAddEquiv :
    ℚ ≃+ Additive (WithConv (R[T;T⁻¹] →ₐc[R] CoordinateRing R)) :=
  (MulEquiv.toAdditiveLeft
    ((MultiplicativeGroup.groupLikeMulEquivBialgHom (R := R) (H := CoordinateRing R)).symm.trans
      (TauCeti.MonoidAlgebra.groupLikeEquiv R))).symm

/-- Over a commutative ring with connected spectrum, the rational number `q` corresponds to the
character of slope `q`. -/
@[simp]
theorem characterAddEquiv_apply (q : ℚ) :
    characterAddEquiv R q = Additive.ofMul (toConv (character R q)) := by
  rw [characterAddEquiv, AddEquiv.symm_apply_eq, toConv_character]
  simp

/-- Over a commutative ring with connected spectrum, the rational number corresponding to the
character of slope `q` is `q`. -/
@[simp]
theorem characterAddEquiv_symm_character (q : ℚ) :
    (characterAddEquiv R).symm (.ofMul (toConv (character R q))) = q := by
  rw [AddEquiv.symm_apply_eq, characterAddEquiv_apply]

/-- Over a commutative ring with connected spectrum, a homomorphism `D → 𝔾ₘ` is the character whose
slope is the rational number corresponding to it. -/
@[simp]
theorem character_characterAddEquiv_symm
    (F : Additive (WithConv (R[T;T⁻¹] →ₐc[R] CoordinateRing R))) :
    character R ((characterAddEquiv R).symm F) = F.toMul.ofConv := by
  rw [← ofConv_toConv (character R _), ← toMul_ofMul (toConv (character R _)),
    ← characterAddEquiv_apply, AddEquiv.apply_symm_apply]

/-- Over a commutative ring with connected spectrum, every homomorphism `D → 𝔾ₘ` is a character of
rational slope. -/
theorem character_surjective : Function.Surjective (character R) := fun f ↦
  ⟨_, character_characterAddEquiv_symm R (.ofMul (toConv f))⟩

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

/-- The character of slope `q` sends a point `z` of `D` to the unit `z([q])`. -/
theorem multiplicativeGroupPointsMulEquiv_mapDomain_character (q : ℚ)
    (z : WithConv (CoordinateRing R →ₐ[R] A)) :
    MultiplicativeGroup.pointsMulEquiv (BialgHom.mapDomain (character R q) z) =
      DiagonalizableGroup.pointsMulEquiv (R := R) z (ofAdd q) := by
  refine Units.ext ?_
  rw [← MultiplicativeGroup.ofConv_T_one, BialgHom.mapDomain_apply_apply]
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

variable (R) in
/-- If the units of `A` form a divisible group, then the values of `[1]` and `[1 / n]`
at an `A`-point can be prescribed precisely when the latter is a unit whose `n`-th power
is the former. -/
theorem exists_algHom_apply_single_inv_natCast_iff
    [IsRootableBy Aˣ ℕ] (n : ℕ+) (q a : A) :
    (∃ f : CoordinateRing R →ₐ[R] A, f (MonoidAlgebra.single (ofAdd 1) 1) = q ∧
      f (MonoidAlgebra.single (ofAdd ((n : ℕ) : ℚ)⁻¹) 1) = a) ↔
      IsUnit a ∧ a ^ (n : ℕ) = q := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    let s := pointsMulEquiv R A (toConv f)
    exact ⟨by simpa [s] using (s.val n).isUnit,
      by simpa [s] using compatibleRoots.coe_val_pow_eq_val_one s n⟩
  · rintro ⟨ha, rfl⟩
    obtain ⟨s, hs⟩ := compatibleRoots.surjective_eval n ha.unit
    let F := (pointsMulEquiv R A).symm s
    have hF (i : ℕ+) :
        F.ofConv (MonoidAlgebra.single (ofAdd ((i : ℕ) : ℚ)⁻¹) 1) = (s.val i : A) := by
      rw [← val_pointsMulEquiv_apply, MulEquiv.apply_symm_apply]
    have hsn : (s.val n : A) = a := (congrArg Units.val hs).trans ha.unit_spec
    refine ⟨F.ofConv, ?_, (hF n).trans hsn⟩
    rw [← hsn, compatibleRoots.coe_val_pow_eq_val_one]
    simpa using hF 1

end Points

end TauCeti.SlopeProtorus
