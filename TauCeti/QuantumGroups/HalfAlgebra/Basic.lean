/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.QuantumGroups.HalfAlgebra.Pairing
public import TauCeti.QuantumGroups.HalfAlgebra.Quotient.SkewCommutator

import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.OreExtension.Nilpotent
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# The half quantum algebra

For a symmetric matrix `χ` over a commutative ring, `Half χ hχ` is the free algebra on the
simple generators modulo the radical of `freePairing χ`. Its pairing is symmetric and
nondegenerate, and its left and right skew derivatives descend from the free algebra.
The construction works over arbitrary commutative coefficient rings and symmetric parameter
matrices.

The normalization is that of `freePairing`: the simple generators have pairing one with
themselves. The symmetry proof is a parameter of the quotient so that its two-sided ideal
instance is available to callers. The caller's `DecidableEq I` is retained throughout.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §1.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras*, Journal of Algebra 323 (2010), 2130–2182, for skew derivatives.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

section Ideal

variable {R I : Type*} [CommSemiring R] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- The radical of the free pairing as an ideal. The symmetry parameter supplies right stability
when constructing the algebra quotient. -/
def halfIdeal (_hχ : ∀ i j, χ i j = χ j i) : Ideal (FreeAlgebra R I) where
  carrier := halfRadical χ
  zero_mem' := (halfRadical χ).zero_mem
  add_mem' := (halfRadical χ).add_mem
  smul_mem' x _ hy := mul_mem_halfRadical_left x hy

/-- Membership in the ideal is membership in the radical of the free pairing. -/
@[simp]
theorem mem_halfIdeal {x : FreeAlgebra R I} :
    x ∈ halfIdeal χ hχ ↔ x ∈ halfRadical χ := Iff.rfl

instance : (halfIdeal χ hχ).IsTwoSided where
  mul_mem_of_left y hx := mul_mem_halfRadical_right hχ hx y

end Ideal

variable {R I : Type*} [CommRing R] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- The radical ideal is stable under diagonal scalings of the generators. -/
theorem diagScale_mem_halfIdeal (c : I → R) {x : FreeAlgebra R I} (hx : x ∈ halfIdeal χ hχ) :
    diagScale c x ∈ halfIdeal χ hχ :=
  diagScale_mem_halfRadical c hx

/-- The radical ideal is stable under the right skew derivatives. -/
theorem freeRemoveRight_mem_halfIdeal {i : I} {x : FreeAlgebra R I} (hx : x ∈ halfIdeal χ hχ) :
    freeRemoveRight χ i x ∈ halfIdeal χ hχ :=
  freeRemoveRight_mem_halfRadical hx

/-- The radical ideal is stable under word reversal. -/
theorem star_mem_halfIdeal {x : FreeAlgebra R I} (hx : x ∈ halfIdeal χ hχ) :
    star x ∈ halfIdeal χ hχ :=
  (star_mem_halfRadical_iff hχ).2 hx

/-- The half quantum algebra, the free algebra modulo the radical of its pairing.
The quotient presentation exposes the native algebra and module instances. -/
abbrev Half := FreeAlgebra R I ⧸ halfIdeal χ hχ

/-- The canonical algebra map to the half quantum algebra. -/
def halfMk : FreeAlgebra R I →ₐ[R] Half χ hχ :=
  Ideal.Quotient.mkₐ R (halfIdeal χ hχ)

/-- The map to Lusztig's half is the algebra quotient map for the radical ideal. -/
theorem halfMk_def : halfMk χ hχ = Ideal.Quotient.mkₐ R (halfIdeal χ hχ) := (rfl)

/-- A simple generator of the half quantum algebra. -/
def halfGenerator (i : I) : Half χ hχ := halfMk χ hχ (ι R i)

/-- A simple generator is the class of the free generator. -/
theorem halfGenerator_def (i : I) :
    halfGenerator χ hχ i = Ideal.Quotient.mk (halfIdeal χ hχ) (ι R i) := (rfl)

/-- The quotient map sends a free generator to the corresponding simple generator. -/
@[simp]
theorem halfMk_ι (i : I) : halfMk χ hχ (ι R i) = halfGenerator χ hχ i := by rfl

/-- Every element of the half algebra has a free-algebra representative. -/
theorem halfMk_surjective : Function.Surjective (halfMk χ hχ) :=
  Ideal.Quotient.mkₐ_surjective R (halfIdeal χ hχ)

/-- The simple generators generate the half algebra. -/
theorem adjoin_range_halfGenerator : Algebra.adjoin R (Set.range (halfGenerator χ hχ)) = ⊤ := by
  have hlift : FreeAlgebra.lift R (halfGenerator χ hχ) = halfMk χ hχ :=
    FreeAlgebra.hom_ext (funext fun i => by simp)
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift, hlift,
    (halfMk χ hχ).range_eq_top.mpr (halfMk_surjective χ hχ)]

/-- If there are no indices besides `i` and `j`, then `θᵢ` and `θⱼ` generate the half algebra. -/
theorem adjoin_pair_halfGenerator_eq_top {i j : I} (hI : ∀ k, k = i ∨ k = j) :
    Algebra.adjoin R {halfGenerator χ hχ i, halfGenerator χ hχ j} = ⊤ := by
  have h : (Set.univ : Set I) = {i, j} := (Set.eq_univ_of_forall hI).symm
  rw [← Set.image_pair, ← h, Set.image_univ, adjoin_range_halfGenerator]

/-- **Induction on the half algebra**: a property that holds for scalars and for the simple
generators and is stable under sums and products holds for all elements. -/
@[elab_as_elim]
theorem half_induction {P : Half χ hχ → Prop} (algebraMap : ∀ r, P (algebraMap R _ r))
    (generator : ∀ i, P (halfGenerator χ hχ i)) (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x y, P x → P y → P (x * y)) (x : Half χ hχ) : P x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 i => rw [halfMk_ι]; exact generator i
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy

/-- The quotient map sends a free word to the corresponding word in the simple generators. -/
theorem halfMk_list_prod_map_ι (w : List I) :
    halfMk χ hχ (w.map (ι R)).prod = (w.map (halfGenerator χ hχ)).prod := by
  simp [map_list_prod, List.map_map, Function.comp_def]

/-- A representative vanishes precisely when it is in the radical. -/
@[simp]
theorem halfMk_eq_zero_iff (x : FreeAlgebra R I) :
    halfMk χ hχ x = 0 ↔ x ∈ halfRadical χ :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The kernel of the half-algebra quotient map is the radical of the free pairing. -/
@[simp]
theorem ker_halfMk : LinearMap.ker (halfMk χ hχ).toLinearMap = halfRadical χ := by
  ext x
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, halfMk_eq_zero_iff]

/-- Two representatives agree precisely when their difference is in the radical. -/
theorem halfMk_eq_halfMk_iff (x y : FreeAlgebra R I) :
    halfMk χ hχ x = halfMk χ hχ y ↔ x - y ∈ halfRadical χ :=
  Ideal.Quotient.mk_eq_mk_iff_sub_mem x y

/-- The algebra universal property: algebra maps annihilating the radical descend. -/
def halfLift {A : Type*} [Semiring A] [Algebra R A] (f : FreeAlgebra R I →ₐ[R] A)
    (hf : ∀ x ∈ halfRadical χ, f x = 0) : Half χ hχ →ₐ[R] A :=
  Ideal.Quotient.liftₐ (halfIdeal χ hχ) f hf

/-- The descended algebra map has the prescribed value on representatives. -/
@[simp]
theorem halfLift_halfMk {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R I →ₐ[R] A) (hf : ∀ x ∈ halfRadical χ, f x = 0)
    (x : FreeAlgebra R I) : halfLift χ hχ f hf (halfMk χ hχ x) = f x :=
  Ideal.Quotient.lift_mk _ _ _

/-- A descended algebra map acts on the simple generators by the original free-algebra map. -/
@[simp]
theorem halfLift_generator {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R I →ₐ[R] A) (hf : ∀ x ∈ halfRadical χ, f x = 0) (i : I) :
    halfLift χ hχ f hf (halfGenerator χ hχ i) = f (ι R i) :=
  halfLift_halfMk χ hχ f hf (ι R i)

/-- Algebra maps out of the half algebra are determined by their free representatives. -/
theorem half_algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : Half χ hχ →ₐ[R] A} (h : f.comp (halfMk χ hχ) = g.comp (halfMk χ hχ)) :
    f = g := Ideal.Quotient.algHom_ext R h

variable {χ hχ} in
/-- Two linear maps out of the half algebra agree if they agree on the products of generators. -/
theorem half_linearMap_ext_prod {M : Type*} [AddCommMonoid M] [Module R M]
    {g h : Half χ hχ →ₗ[R] M}
    (H : ∀ l : List I, g (l.map (halfGenerator χ hχ)).prod = h (l.map (halfGenerator χ hχ)).prod) :
    g = h := by
  have key : g ∘ₗ (halfMk χ hχ).toLinearMap = h ∘ₗ (halfMk χ hχ).toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid R I).ext fun w => ?_
    simpa [basisFreeMonoid_apply, map_list_prod, Function.comp_def] using H w.toList
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  exact LinearMap.congr_fun key a

/-- Algebra maps out of the half algebra are determined by their values on simple generators. -/
@[ext]
theorem half_algHom_ext_generators {A : Type*} [Semiring A] [Algebra R A]
    {f g : Half χ hχ →ₐ[R] A}
    (h : ∀ i, f (halfGenerator χ hχ i) = g (halfGenerator χ hχ i)) : f = g := by
  apply half_algHom_ext χ hχ
  exact FreeAlgebra.hom_ext (funext h)

/-- Ring homomorphisms out of the half algebra are determined by their values on scalars and on
simple generators. -/
theorem half_ringHom_ext {A : Type*} [Semiring A] {f g : Half χ hχ →+* A}
    (h : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hg : ∀ i, f (halfGenerator χ hχ i) = g (halfGenerator χ hχ i)) : f = g := by
  refine RingHom.ext fun x ↦ ?_
  induction x using half_induction with
  | algebraMap r => exact h r
  | generator i => exact hg i
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

/-- Constant term descends to the half algebra. -/
def halfAugmentation : Half χ hχ →ₐ[R] R :=
  halfLift χ hχ algebraMapInv fun _ hx => algebraMapInv_eq_zero_of_mem_halfRadical hx

/-- Over a nontrivial base ring, the augmentation shows that the half algebra is nontrivial. -/
instance [Nontrivial R] : Nontrivial (Half χ hχ) :=
  (halfAugmentation χ hχ).toRingHom.domain_nontrivial

/-- The augmentation of a representative is its constant term. -/
@[simp]
theorem halfAugmentation_halfMk (x : FreeAlgebra R I) :
    halfAugmentation χ hχ (halfMk χ hχ x) = algebraMapInv x := by
  simp [halfAugmentation]

/-- The augmentation vanishes on the simple generators. -/
@[simp]
theorem halfAugmentation_generator (i : I) :
    halfAugmentation χ hχ (halfGenerator χ hχ i) = 0 := by
  rw [halfGenerator, halfAugmentation_halfMk, algebraMapInv_ι]

/-- The symmetric pairing descended from the free pairing.
Both arguments use the scalar restriction of the algebra ideal, giving the native
algebra-quotient module over the coefficient ring. -/
def halfPairing : LinearMap.BilinForm R (Half χ hχ) :=
  (isSymm_freePairing χ hχ).isRefl.liftQ₂ (freePairing χ)
    ((halfIdeal χ hχ).restrictScalars R)
    (fun _ hx => LinearMap.ext fun y => mem_halfRadical.mp hx y)

/-- The descended pairing agrees with the free pairing on representatives. -/
@[simp↓]
theorem halfPairing_halfMk (x y : FreeAlgebra R I) :
    halfPairing χ hχ (halfMk χ hχ x) (halfMk χ hχ y) = freePairing χ x y := by rfl

/-- Pulling the descended pairing back along the quotient map recovers the free pairing. -/
@[simp]
theorem halfPairing_compl₁₂_halfMk :
    (halfPairing χ hχ).compl₁₂ (halfMk χ hχ).toLinearMap (halfMk χ hχ).toLinearMap =
      freePairing χ := by
  refine LinearMap.ext₂ fun x y => ?_
  simpa only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply] using halfPairing_halfMk χ hχ x y

/-- The pairing of two words in the simple generators is the free pairing of those words. -/
theorem halfPairing_list_prod_map_halfGenerator (u v : List I) :
    halfPairing χ hχ (u.map (halfGenerator χ hχ)).prod (v.map (halfGenerator χ hχ)).prod =
      freePairing χ (u.map (ι R)).prod (v.map (ι R)).prod := by
  rw [← halfMk_list_prod_map_ι, ← halfMk_list_prod_map_ι, halfPairing_halfMk]

/-- The descended pairing is symmetric. -/
theorem isSymm_halfPairing : (halfPairing χ hχ).IsSymm := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  exact (isSymm_freePairing χ hχ).eq x y

/-- Quotienting by the radical makes the pairing nondegenerate on both sides. -/
theorem halfPairing_nondegenerate : (halfPairing χ hχ).Nondegenerate := by
  apply (isSymm_halfPairing χ hχ).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  exact (halfMk_eq_zero_iff χ hχ x).mpr
    (mem_halfRadical.mpr fun y => hx (halfMk χ hχ y))

/-- Two elements of the half algebra are equal if they have the same pairing with every element. -/
theorem half_ext_halfPairing {x y : Half χ hχ}
    (h : ∀ z, halfPairing χ hχ z x = halfPairing χ hχ z y) : x = y :=
  (halfPairing_nondegenerate χ hχ).2.flip_injective (LinearMap.ext h)

/-- A coefficient that is not a zero divisor acts injectively on the half algebra, since the
pairing is nondegenerate. -/
theorem _root_.IsLeftRegular.isSMulRegular_half {c : R} (hc : IsLeftRegular c) :
    IsSMulRegular (Half χ hχ) c := by
  refine .of_right_eq_zero_of_smul fun x hx => ?_
  refine (halfPairing_nondegenerate χ hχ).1 x fun y => hc ?_
  simpa using congrArg (fun z => halfPairing χ hχ z y) hx

/-- Pairing against one computes the augmentation. -/
@[simp]
theorem halfPairing_one_left (x : Half χ hχ) :
    halfPairing χ hχ 1 x = halfAugmentation χ hχ x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  simpa only [map_one, freePairing_one_left, halfAugmentation_halfMk]
    using halfPairing_halfMk χ hχ 1 x

/-- Pairing with one computes the augmentation. -/
@[simp]
theorem halfPairing_one_right (x : Half χ hχ) :
    halfPairing χ hχ x 1 = halfAugmentation χ hχ x := by
  rw [(isSymm_halfPairing χ hχ).eq, halfPairing_one_left]

/-- The simple generators remain orthonormal in the quotient. -/
@[simp]
theorem halfPairing_generator_generator (i j : I) :
    halfPairing χ hχ (halfGenerator χ hχ i) (halfGenerator χ hχ j) =
      if i = j then 1 else 0 := by
  simpa only [halfGenerator, halfPairing_halfMk] using freePairing_ι_ι χ i j

/-- Over a nontrivial ring, the generators of the half algebra are nonzero, since they have norm
`1` for Lusztig's form. -/
@[simp]
theorem halfGenerator_ne_zero [Nontrivial R] (i : I) : halfGenerator χ hχ i ≠ 0 := by
  intro h
  simpa [h] using halfPairing_generator_generator χ hχ i i

/-- The quotient preserves the coefficient ring faithfully. -/
theorem half_algebraMap_injective : Function.Injective (algebraMap R (Half χ hχ)) := by
  have h : Function.LeftInverse (halfAugmentation χ hχ) (algebraMap R (Half χ hχ)) :=
    (halfAugmentation χ hχ).commutes
  exact h.injective

/-- Every diagonal scaling of the generators descends to an algebra endomorphism. -/
def halfScale (c : I → R) : Half χ hχ →ₐ[R] Half χ hχ :=
  HalfQuotient.scale (halfIdeal χ hχ) (fun c _ hx => diagScale_mem_halfIdeal χ hχ c hx) c

/-- The scaling of the half algebra is that of `TauCeti.HalfQuotient` for the radical ideal. -/
theorem halfScale_def (c : I → R) : halfScale χ hχ c =
    HalfQuotient.scale (halfIdeal χ hχ) (fun c _ hx => diagScale_mem_halfIdeal χ hχ c hx) c := (rfl)

/-- Diagonal scaling on a free representative. -/
@[simp]
theorem halfScale_halfMk (c : I → R) (x : FreeAlgebra R I) :
    halfScale χ hχ c (halfMk χ hχ x) = halfMk χ hχ (diagScale c x) :=
  HalfQuotient.scale_mk _ _ c x

/-- Diagonal scaling multiplies each generator by its chosen coefficient. -/
@[simp]
theorem halfScale_generator (c : I → R) (i : I) :
    halfScale χ hχ c (halfGenerator χ hχ i) = c i • halfGenerator χ hχ i := by
  simp only [halfGenerator, halfScale_halfMk, diagScale_ι, map_smul]

/-- Scaling by one is the identity algebra endomorphism. -/
@[simp]
theorem halfScale_one : halfScale χ hχ (1 : I → R) = AlgHom.id R (Half χ hχ) :=
  HalfQuotient.scale_one _ _

/-- Composition of diagonal scalings is pointwise multiplication of their coefficients. -/
theorem halfScale_comp_halfScale (c d : I → R) :
    (halfScale χ hχ c).comp (halfScale χ hχ d) = halfScale χ hχ (c * d) :=
  HalfQuotient.scale_comp_scale _ _ c d

variable {χ hχ} in
/-- Diagonal scaling by units is undone by scaling with their inverses. -/
theorem halfScale_inverse_halfScale {c : I → R} (hc : ∀ j, IsUnit (c j)) (x : Half χ hχ) :
    halfScale χ hχ (fun j => Ring.inverse (c j)) (halfScale χ hχ c x) = x := by
  have h : (fun j => Ring.inverse (c j)) * c = 1 :=
    funext fun j => Ring.inverse_mul_cancel _ (hc j)
  rw [← AlgHom.comp_apply, halfScale_comp_halfScale, h, halfScale_one, AlgHom.id_apply]

/-- The skew commutator with `θᵢ`, `x ↦ θᵢ x - σᵢ(x) θᵢ`, where `σᵢ` is the diagonal scaling
`θⱼ ↦ χᵢⱼ θⱼ`. It is a skew derivation for `σᵢ`. For the algebra defined by the quantum Serre
relations this is `halfSerreAd`. -/
def halfAd (i : I) : SigmaDerivation (halfScale χ hχ (χ i)) :=
  HalfQuotient.ad (halfIdeal χ hχ) _ (χ i) i

variable {χ hχ} in
theorem halfAd_apply {i : I} (x : Half χ hχ) :
    halfAd χ hχ i x =
      halfGenerator χ hχ i * x - halfScale χ hχ (χ i) x * halfGenerator χ hχ i :=
  HalfQuotient.ad_apply _ _ _ i x

/-- The skew commutator of the half algebra is that of `TauCeti.HalfQuotient` for the radical
ideal. -/
theorem halfAd_eq_ad (i : I) (x : Half χ hχ) : halfAd χ hχ i x =
    HalfQuotient.ad (halfIdeal χ hχ) (fun c _ hx => diagScale_mem_halfIdeal χ hχ c hx) (χ i) i x :=
  (rfl)

variable {χ hχ} in
/-- The diagonal scaling `θⱼ ↦ cⱼ θⱼ` commutes with the skew commutator with `θᵢ` up to the factor
`cᵢ`. For the algebra defined by the quantum Serre relations this is
`halfSerreScale_halfSerreAd`. -/
theorem halfScale_halfAd {i : I} (c : I → R) (x : Half χ hχ) :
    halfScale χ hχ c (halfAd χ hχ i x) = c i • halfAd χ hχ i (halfScale χ hχ c x) := by
  simp only [halfAd_eq_ad, halfScale_def, HalfQuotient.scale_ad]

variable {χ hχ} in
/-- The diagonal scaling `θⱼ ↦ cⱼ θⱼ` multiplies the `n`th iterate of the skew commutator with `θᵢ`
on `θⱼ` by `cᵢⁿ cⱼ`. -/
theorem halfScale_iterate_halfAd_generator {i : I} (c : I → R) (j : I) (n : ℕ) :
    halfScale χ hχ c ((halfAd χ hχ i)^[n] (halfGenerator χ hχ j)) =
      (c i ^ n * c j) • (halfAd χ hχ i)^[n] (halfGenerator χ hχ j) := by
  have h := LinearMap.congr_fun (mul_pow_of_mul_eq_smul_mul (R := R)
    (x := (halfScale χ hχ c).toLinearMap) (u := (halfAd χ hχ i).toLinearMap) (c := c i)
    (LinearMap.ext (halfScale_halfAd c)) n) (halfGenerator χ hχ j)
  simpa [pow_apply_eq_iterate, smul_smul] using h

/-- Diagonal scaling preserves the augmentation. -/
@[simp]
theorem halfAugmentation_halfScale (c : I → R) (x : Half χ hχ) :
    halfAugmentation χ hχ (halfScale χ hχ c x) = halfAugmentation χ hχ x := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  simp

/-- The left skew derivative descended to the radical quotient. -/
def halfRemove (i : I) : SigmaDerivation (halfScale χ hχ (χ i)) :=
  HalfQuotient.remove (halfIdeal χ hχ) _ χ i fun _ hx => freeRemove_mem_halfRadical (hχ i) hx

/-- The left skew derivative of the half algebra is that of `TauCeti.HalfQuotient` for the radical
ideal. -/
theorem halfRemove_eq_remove (i : I) (x : Half χ hχ) : halfRemove χ hχ i x =
    HalfQuotient.remove (halfIdeal χ hχ) (fun c _ hx => diagScale_mem_halfIdeal χ hχ c hx) χ i
      (fun _ hx => (mem_halfIdeal χ hχ).2
        (freeRemove_mem_halfRadical (hχ i) ((mem_halfIdeal χ hχ).1 hx))) x :=
  (rfl)

/-- The right skew derivative descended to the radical quotient. -/
def halfRemoveRight (i : I) : Half χ hχ →ₗ[R] Half χ hχ :=
  HalfQuotient.removeRight (halfIdeal χ hχ) χ i fun _ hx => freeRemoveRight_mem_halfIdeal χ hχ hx

/-- The right skew derivative of the half algebra is that of `TauCeti.HalfQuotient` for the radical
ideal. -/
theorem halfRemoveRight_def (i : I) : halfRemoveRight χ hχ i =
    HalfQuotient.removeRight (halfIdeal χ hχ) χ i
      fun _ hx => freeRemoveRight_mem_halfIdeal χ hχ hx :=
  (rfl)

/-- The left skew derivative is computed on any free representative. -/
@[simp]
theorem halfRemove_halfMk (i : I) (x : FreeAlgebra R I) :
    halfRemove χ hχ i (halfMk χ hχ x) = halfMk χ hχ (freeRemove χ i x) :=
  HalfQuotient.remove_mk _ _ _ x

/-- The right skew derivative is computed on any free representative. -/
@[simp]
theorem halfRemoveRight_halfMk (i : I) (x : FreeAlgebra R I) :
    halfRemoveRight χ hχ i (halfMk χ hχ x) = halfMk χ hχ (freeRemoveRight χ i x) :=
  HalfQuotient.removeRight_mk _ _ x

/-- The right skew derivative annihilates the unit. -/
@[simp]
theorem halfRemoveRight_one (i : I) : halfRemoveRight χ hχ i 1 = 0 :=
  HalfQuotient.removeRight_one _ _

/-- The left skew derivative takes its expected value on generators. -/
@[simp]
theorem halfRemove_generator (i j : I) :
    halfRemove χ hχ i (halfGenerator χ hχ j) = if i = j then 1 else 0 :=
  HalfQuotient.remove_ι _ _ _ j

/-- The right skew derivative takes its expected value on generators. -/
@[simp]
theorem halfRemoveRight_generator (i j : I) :
    halfRemoveRight χ hχ i (halfGenerator χ hχ j) = if i = j then 1 else 0 :=
  HalfQuotient.removeRight_ι _ _ j

/-- **The boson relation** `Lᵢ (θⱼ x) = δᵢⱼ x + χ i j θⱼ Lᵢ x` of the left skew derivative. -/
theorem halfRemove_generator_mul (i j : I) (x : Half χ hχ) :
    halfRemove χ hχ i (halfGenerator χ hχ j * x) =
      (if i = j then x else 0) + χ i j • (halfGenerator χ hχ j * halfRemove χ hχ i x) := by
  rw [SigmaDerivation.leibniz, halfRemove_generator, halfScale_generator, smul_mul_assoc, add_comm]
  split_ifs <;> simp

/-- The left skew derivative at `i` sends `θᵢⁿ⁺¹` to `(1 + χᵢᵢ + ⋯ + χᵢᵢⁿ) θᵢⁿ`. -/
theorem halfRemove_generator_pow_succ (i : I) (n : ℕ) :
    halfRemove χ hχ i (halfGenerator χ hχ i ^ (n + 1)) =
      (∑ m ∈ Finset.range (n + 1), χ i i ^ m) • halfGenerator χ hχ i ^ n := by
  rw [← halfMk_ι, ← map_pow, halfRemove_halfMk, freeRemove_ι_pow_succ, map_smul, map_pow]

/-- Left multiplication by a generator is adjoint to the left skew derivative. -/
theorem halfPairing_generator_mul_left (i : I) (x y : Half χ hχ) :
    halfPairing χ hχ (halfGenerator χ hχ i * x) y =
      halfPairing χ hχ x (halfRemove χ hχ i y) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  simp only [halfGenerator, ← map_mul, halfPairing_halfMk, halfRemove_halfMk,
    freePairing_ι_mul_left]

/-- Right multiplication by a generator is adjoint to the right skew derivative. -/
theorem halfPairing_mul_generator_left (i : I) (x y : Half χ hχ) :
    halfPairing χ hχ (x * halfGenerator χ hχ i) y =
      halfPairing χ hχ x (halfRemoveRight χ hχ i y) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  simpa only [halfGenerator, ← map_mul, halfPairing_halfMk, halfRemoveRight_halfMk]
    using freePairing_mul_ι_left χ (hχ i) x y

/-- The form on two products of two generators. For words of any length on the free algebra see
`TauCeti.freePairing_prod_ofFn_prod_ofFn`. -/
@[simp]
theorem halfPairing_generator_mul_generator (i j k l : I) :
    halfPairing χ hχ (halfGenerator χ hχ i * halfGenerator χ hχ j)
        (halfGenerator χ hχ k * halfGenerator χ hχ l) =
      (if i = k then if j = l then 1 else 0 else 0) +
        if i = l then if j = k then χ i k else 0 else 0 := by
  rw [halfPairing_generator_mul_left, SigmaDerivation.leibniz, halfScale_generator,
    halfRemove_generator, halfRemove_generator]
  split_ifs <;> simp_all [add_comm]

/-- For `i ≠ j` the norm of `α θᵢ θⱼ + β θⱼ θᵢ` is `α² + β² + 2 α β χ i j`. -/
theorem halfPairing_smul_add_smul_self {i j : I} (h : i ≠ j) (α β : R) :
    halfPairing χ hχ
        (α • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
          β • (halfGenerator χ hχ j * halfGenerator χ hχ i))
        (α • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
          β • (halfGenerator χ hχ j * halfGenerator χ hχ i)) =
      α ^ 2 + β ^ 2 + 2 * α * β * χ i j := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    halfPairing_generator_mul_generator, h, h.symm, hχ j i, ite_true, ite_false]
  ring

/-- Let `i ≠ j` and `α² + β² = c²`. If `2 α β² ≠ 0`, which over a domain means `2 α β ≠ 0`, then
`α θᵢ θⱼ + β θⱼ θᵢ` is not `c θᵢ θⱼ`. -/
theorem smul_halfGenerator_mul_add_smul_ne_smul {i j : I} (h : i ≠ j) {α β c : R}
    (hc : α ^ 2 + β ^ 2 = c ^ 2) (h0 : 2 * α * β ^ 2 ≠ 0) :
    α • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
        β • (halfGenerator χ hχ j * halfGenerator χ hχ i) ≠
      c • (halfGenerator χ hχ i * halfGenerator χ hχ j) := by
  intro e
  -- Compare the norms, and the pairings with `θⱼ θᵢ`.
  have h1 : c ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β * χ i j := by
    rw [← halfPairing_smul_add_smul_self χ hχ h α β, e]
    simp [h, sq]
  have h2 : α * χ i j + β = c * χ i j := by
    simpa [h, h.symm] using
      congrArg (halfPairing χ hχ · (halfGenerator χ hχ j * halfGenerator χ hχ i)) e
  exact h0 (by linear_combination 2 * α * β * h2 - (c - α) * (h1 + hc))

/-- Left and right skew derivatives commute. -/
theorem halfRemove_halfRemoveRight (i j : I) (x : Half χ hχ) :
    halfRemove χ hχ i (halfRemoveRight χ hχ j x) =
      halfRemoveRight χ hχ j (halfRemove χ hχ i x) :=
  HalfQuotient.remove_removeRight _ _ (hχ i j) _ _ x

/-- The common kernel of the left skew derivatives consists exactly of scalars. -/
theorem forall_halfRemove_eq_zero_iff (x : Half χ hχ) :
    (∀ i, halfRemove χ hχ i x = 0) ↔
      x = algebraMap R (Half χ hχ) (halfAugmentation χ hχ x) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  simp only [halfRemove_halfMk, halfMk_eq_zero_iff, halfAugmentation_halfMk]
  rw [forall_freeRemove_mem_halfRadical_iff hχ, ← halfMk_eq_zero_iff χ hχ,
    map_sub, AlgHom.commutes, sub_eq_zero]

/-- The common kernel of the right skew derivatives consists exactly of scalars. -/
theorem forall_halfRemoveRight_eq_zero_iff (x : Half χ hχ) :
    (∀ i, halfRemoveRight χ hχ i x = 0) ↔
      x = algebraMap R (Half χ hχ) (halfAugmentation χ hχ x) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  simp only [halfRemoveRight_halfMk, halfMk_eq_zero_iff, halfAugmentation_halfMk]
  have haug : algebraMapInv (star x) = algebraMapInv x := by
    simpa only [star_one, freePairing_one_left] using freePairing_star_star χ hχ 1 x
  have hkernel := forall_freeRemove_mem_halfRadical_iff hχ (x := star x)
  rw [haug, ← star_algebraMap (algebraMapInv x), ← star_sub,
    star_mem_halfRadical_iff hχ] at hkernel
  simp only [freeRemove_star, star_mem_halfRadical_iff hχ] at hkernel
  rw [hkernel, ← halfMk_eq_zero_iff χ hχ, map_sub, AlgHom.commutes, sub_eq_zero]

/-- Over a nontrivial ring, the structure map from the coefficient ring to the half algebra is
bijective if and only if there are no generators. -/
theorem bijective_algebraMap_half_iff [Nontrivial R] :
    Function.Bijective (algebraMap R (Half χ hχ)) ↔ IsEmpty I := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun i ↦ one_ne_zero (α := R) ?_⟩
    obtain ⟨r, hr⟩ := h (halfGenerator χ hχ i)
    have hr0 : r = 0 := by simpa using congrArg (halfAugmentation χ hχ) hr
    have hp := halfPairing_generator_generator χ hχ i i
    rw [← hr, hr0] at hp
    simpa using hp.symm
  · intro
    refine ⟨half_algebraMap_injective χ hχ, fun x ↦ ⟨halfAugmentation χ hχ x, ?_⟩⟩
    exact ((forall_halfRemove_eq_zero_iff χ hχ x).1 isEmptyElim).symm

/-- The right skew Leibniz rule on the half algebra. -/
theorem halfRemoveRight_mul (i : I) (x y : Half χ hχ) :
    halfRemoveRight χ hχ i (x * y) =
      x * halfRemoveRight χ hχ i y + halfRemoveRight χ hχ i x * halfScale χ hχ (χ i) y :=
  HalfQuotient.removeRight_mul _ _ _ x y

/-- **The boson relation** `Rᵢ (x θⱼ) = δᵢⱼ x + χ i j Rᵢ x θⱼ` of the right skew derivative. -/
theorem halfRemoveRight_mul_generator (i j : I) (x : Half χ hχ) :
    halfRemoveRight χ hχ i (x * halfGenerator χ hχ j) =
      (if i = j then x else 0) + χ i j • (halfRemoveRight χ hχ i x * halfGenerator χ hχ j) := by
  rw [halfRemoveRight_mul, halfRemoveRight_generator, halfScale_generator, mul_smul_comm]
  split_ifs <;> simp

variable {χ hχ} in
/-- The right skew derivative `Rₖ` of a skew commutator with `θᵢ`:
`Rₖ (θᵢ x - σᵢ(x) θᵢ) = θᵢ Rₖ x - χᵢₖ² σᵢ(Rₖ x) θᵢ`. -/
theorem halfRemoveRight_halfAd {i : I} (k : I) (x : Half χ hχ) :
    halfRemoveRight χ hχ k (halfAd χ hχ i x) =
      halfGenerator χ hχ i * halfRemoveRight χ hχ k x - χ i k ^ 2 •
        (halfScale χ hχ (χ i) (halfRemoveRight χ hχ k x) * halfGenerator χ hχ i) := by
  simp only [halfAd_eq_ad, halfRemoveRight_def, halfScale_def, halfGenerator_def,
    HalfQuotient.removeRight_ad, hχ k i, sq]

variable {χ hχ} in
/-- The right skew derivative `Rₖ` of the `n`th iterate of the skew commutator with `θᵢ` on `θⱼ` is
`(1 - χᵢⱼ²) (1 - χᵢᵢ χᵢⱼ²) ⋯ (1 - χᵢᵢⁿ⁻¹ χᵢⱼ²) θᵢⁿ` if `k = j`, and `0` otherwise. -/
theorem halfRemoveRight_iterate_halfAd_generator {i : I} (j k : I) (n : ℕ) :
    halfRemoveRight χ hχ k ((halfAd χ hχ i)^[n] (halfGenerator χ hχ j)) =
      if k = j then (∏ m ∈ Finset.range n, (1 - χ i i ^ m * χ i j ^ 2)) • halfGenerator χ hχ i ^ n
      else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', halfRemoveRight_halfAd, ih]
    split_ifs with hkj
    · subst hkj
      simp only [halfScale_generator, map_smul, map_pow, smul_pow, smul_mul_assoc, mul_smul_comm,
        smul_smul, Finset.prod_range_succ, ← pow_succ, ← pow_succ', ← sub_smul]
      congr 1
      ring
    · simp

variable {χ hχ} in
/-- The left skew derivative `Lᵢ` is the only linear map that vanishes at `1` and satisfies the
boson relation for left multiplication by the generators. -/
theorem eq_halfRemove_of_generator_mul {i : I} {g : Half χ hχ →ₗ[R] Half χ hχ} (h1 : g 1 = 0)
    (hg : ∀ j x, g (halfGenerator χ hχ j * x) =
      (if i = j then x else 0) + χ i j • (halfGenerator χ hχ j * g x)) :
    g = (halfRemove χ hχ i).toLinearMap := by
  refine half_linearMap_ext_prod fun l => ?_
  induction l with
  | nil => simp [h1]
  | cons j l ih =>
    rw [SigmaDerivation.coe_toLinearMap] at ih ⊢
    rw [List.map_cons, List.prod_cons, hg, ih, halfRemove_generator_mul]

variable {χ hχ} in
/-- The right skew derivative `Rᵢ` is the only linear map that vanishes at `1` and satisfies the
boson relation for right multiplication by the generators. -/
theorem eq_halfRemoveRight_of_mul_generator {i : I} {g : Half χ hχ →ₗ[R] Half χ hχ}
    (h1 : g 1 = 0)
    (hg : ∀ j x, g (x * halfGenerator χ hχ j) =
      (if i = j then x else 0) + χ i j • (g x * halfGenerator χ hχ j)) :
    g = halfRemoveRight χ hχ i := by
  refine half_linearMap_ext_prod fun l => ?_
  induction l using List.reverseRecOn with
  | nil => simp [h1]
  | append_singleton l j ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hg, ih,
      halfRemoveRight_mul_generator]

/-- Diagonal scaling intertwines the left derivative with its generator coefficient. -/
theorem halfRemove_halfScale (i : I) (c : I → R) (x : Half χ hχ) :
    halfRemove χ hχ i (halfScale χ hχ c x) = c i • halfScale χ hχ c (halfRemove χ hχ i x) :=
  HalfQuotient.remove_scale _ _ _ c x

/-- Diagonal scaling intertwines the right derivative with its generator coefficient. -/
theorem halfRemoveRight_halfScale (i : I) (c : I → R) (x : Half χ hχ) :
    halfRemoveRight χ hχ i (halfScale χ hχ c x) =
      c i • halfScale χ hχ c (halfRemoveRight χ hχ i x) :=
  HalfQuotient.removeRight_scale _ _ _ c x

variable {χ hχ} in
/-- If `Lᵢ x = 0`, then `Lᵢᵐ (x y) = (σᵢᵐ x) (Lᵢᵐ y)`, where `σᵢ` is the scaling `θⱼ ↦ χᵢⱼ θⱼ`. -/
theorem iterate_halfRemove_mul_of_left_eq_zero {i : I} {x : Half χ hχ}
    (hx : halfRemove χ hχ i x = 0) (m : ℕ) (y : Half χ hχ) :
    (halfRemove χ hχ i)^[m] (x * y) =
      halfScale χ hχ (χ i ^ m) x * (halfRemove χ hχ i)^[m] y := by
  have hs (k : ℕ) : (halfScale χ hχ (χ i))^[k] x = halfScale χ hχ (χ i ^ k) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← AlgHom.comp_apply, halfScale_comp_halfScale,
        pow_succ']
  rw [← hs]
  exact SigmaDerivation.iterate_mul_of_left_eq_zero _
    (fun k => by rw [hs, halfRemove_halfScale, hx, map_zero, smul_zero]) m y

variable {χ hχ} in
/-- `Rᵢ(x θᵢⁿ⁺¹) = (1 + χᵢᵢ + ⋯ + χᵢᵢⁿ) x θᵢⁿ` if `Rᵢ x = 0`. -/
theorem halfRemoveRight_mul_halfGenerator_pow_succ {i : I} {x : Half χ hχ}
    (hx : halfRemoveRight χ hχ i x = 0) (n : ℕ) :
    halfRemoveRight χ hχ i (x * halfGenerator χ hχ i ^ (n + 1)) =
      (∑ m ∈ Finset.range (n + 1), χ i i ^ m) • (x * halfGenerator χ hχ i ^ n) :=
  HalfQuotient.removeRight_mul_ι_pow_succ _ _ hx n

variable {χ hχ} in
/-- If the geometric sums `1 + χᵢᵢ + ⋯ + χᵢᵢⁿ` are not zero divisors, the powers of `θᵢ` are left
linearly independent over the kernel of `Rᵢ`. -/
theorem eq_zero_of_sum_mul_halfGenerator_pow_eq_zero {i : I}
    (hc : ∀ n, IsLeftRegular (∑ m ∈ Finset.range (n + 1), χ i i ^ m)) {N : ℕ} {a : ℕ → Half χ hχ}
    (ha : ∀ n, halfRemoveRight χ hχ i (a n) = 0)
    (hsum : ∑ n ∈ Finset.range N, a n * halfGenerator χ hχ i ^ n = 0) {n : ℕ} (hn : n < N) :
    a n = 0 :=
  HalfQuotient.eq_zero_of_sum_mul_ι_pow_eq_zero _ _ (fun n => (hc n).isSMulRegular_half χ hχ) ha
    hsum hn

end TauCeti
