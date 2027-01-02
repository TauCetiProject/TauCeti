/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Representability of dynamic parabolic subgroups

For a cocharacter of an affine group scheme, universal conjugation has values in the
Laurent polynomials over its coordinate algebra. Its negative coefficients generate the
ideal cutting out those points whose conjugation extends over the origin. These points
are exactly the dynamic parabolic, over every value algebra, including nonreduced ones.

The pointwise subgroup criterion makes this ideal a Hopf ideal. Thus the dynamic parabolic
is represented by a closed affine subgroup scheme, without a smoothness, finite-type,
field, or reductivity assumption. For a finite-type ambient group its coordinate algebra
is again of finite type. This does not assert smoothness or properness of the homogeneous
space, nor that the dynamic unipotent subgroup is the unipotent radical.

A point lies in the dynamic parabolic exactly when it kills the coefficient ideal
(`BialgHom.mem_parabolic_iff_toIdeal_le_ker`). So membership can be tested after an injective map of
value algebras (`TauCeti.Cocharacter.mapValue_mem_parabolic_iff`). The extension over the origin of
the conjugates of such a point is homogeneous
(`TauCeti.Cocharacter.ofConv_extend_coeff_conjugationAlgHom`).

A cocharacter factors through its own dynamic parabolic (`BialgHom.parabolicCocharacter`).
Universal conjugation is natural in the group
(`BialgHom.coeff_conjugationAlgHom_map`) and fixes characters
(`BialgHom.conjugationAlgHom_groupLike`) and the identity
(`BialgHom.counit_coeff_conjugationAlgHom`). Passing to the opposite cocharacter reverses its
coefficients (`BialgHom.coeff_conjugationAlgHom_oppositeCocharacter`). For a commutative group the
dynamic parabolic of every cocharacter is the whole group
(`BialgHom.parabolicDefiningHopfIdeal_eq_bot`).

The coefficients of universal conjugation also decide integrality of conjugates: for `A ⊆ B`,
`g ∈ G(B)` and a unit `u` of `B`, the point `l(u) g l(u)⁻¹` lies in `G(A)` exactly when `A` contains
`cₙ(g) uⁿ` for every `n`-th coefficient `cₙ`
(`BialgHom.pointsHom_mul_mul_inv_mem_range_mapValue_iff`). For `g` in the dynamic parabolic of `A`
and `u` in `A` this always holds
(`TauCeti.Cocharacter.pointsHom_mul_mul_inv_mem_range_of_mem_parabolic`), and over a field, if
`u` is not a unit of `A`, the rational points for which it holds are those of the dynamic parabolic
(`TauCeti.Cocharacter.pointsHom_mul_mapValue_ofId_mul_inv_mem_range_iff`). Over a ring `R` separated
for the powers of `ϖ`, a point `g` whose conjugates `l(ϖ)ʲ g l(ϖ)⁻ʲ` are all integral lies in the
dynamic parabolic (`TauCeti.Cocharacter.mem_parabolic_of_forall_pow`): the coefficients of
`l(T) g l(T)⁻¹` at the negative powers of `T` are divisible by all the powers of `ϖ`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Cocharacter

universe u v w

section Semiring

variable {R : Type u} {H : Type v} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- Universal conjugation by a cocharacter, evaluated at the identity algebra homomorphism
(the universal point of the ambient group, not its identity element). -/
noncomputable def conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐ[R] LaurentPolynomial H :=
  (conjugate H l (toConv (AlgHom.id R H))).ofConv

/-- Universal conjugation by a cocharacter is conjugation of the universal point of the ambient
group, as an algebra homomorphism. -/
theorem conjugationAlgHom_def (l : H →ₐc[R] LaurentPolynomial R) :
    conjugationAlgHom l = (conjugate H l (toConv (AlgHom.id R H))).ofConv :=
  (rfl)

/-- The coefficients of conjugation at any point are evaluations of the universal coefficients. -/
theorem coeff_conjugate (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) (h : H) (n : ℤ) :
    ((conjugate A l g).ofConv h).coeff n = g.ofConv ((conjugationAlgHom l h).coeff n) := by
  have heq := mapValue_conjugate_mapAlgHom g.ofConv l (toConv (AlgHom.id R H))
  simp only [AlgHom.mapValue_apply, AlgHom.comp_id, toConv_ofConv] at heq
  have hc := congrArg (fun p : WithConv (H →ₐ[R] LaurentPolynomial A) ↦
    (p.ofConv h).coeff n) heq
  simpa only [AddMonoidAlgebra.coeff_mapAlgHom, AlgHom.comp_apply, conjugationAlgHom] using hc.symm

/-- The `j`-th coefficient of universal conjugation by a cocharacter, as a linear map: the
function `g ↦ cⱼ(h)(g)` on the group is the coefficient of `tʲ` in `h(l(t) g l(t)⁻¹)`. -/
noncomputable def conjugationCoeff (l : H →ₐc[R] LaurentPolynomial R) (j : ℤ) : H →ₗ[R] H :=
  LaurentPolynomial.lcoeff R j ∘ₗ (conjugationAlgHom l).toLinearMap

/-- The linear map `conjugationCoeff l j` takes the `j`-th coefficient of universal
conjugation. -/
@[simp]
theorem conjugationCoeff_apply (l : H →ₐc[R] LaurentPolynomial R) (j : ℤ) (h : H) :
    conjugationCoeff l j h = (conjugationAlgHom l h).coeff j :=
  LaurentPolynomial.lcoeff_apply R j _

/-- For a point `g` of the dynamic parabolic, the coefficients of the extension of `l(t) g l(t)⁻¹`
over the origin are the values at `g` of the coefficients of universal conjugation. -/
@[simp]
theorem coeff_extend {l : H →ₐc[R] LaurentPolynomial R} (g : parabolic A l) (h : H) (n : ℕ) :
    ((extend A l g).ofConv h).coeff n = g.val.ofConv (conjugationCoeff l n h) := by
  rw [conjugationCoeff_apply, ← coeff_conjugate, ← ofPolyPoint_extend, ofPolyPoint_apply,
    ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_toLaurentAlg,
    LaurentPolynomial.coeff_toLaurent_natCast]

end Semiring

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- The `n`-th coefficient of universal conjugation by the opposite cocharacter is the `(-n)`-th
coefficient of universal conjugation. -/
@[simp]
theorem _root_.BialgHom.coeff_conjugationAlgHom_oppositeCocharacter
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) (n : ℤ) :
    (conjugationAlgHom l.oppositeCocharacter h).coeff n = (conjugationAlgHom l h).coeff (-n) := by
  simpa only [coeff_conjugate, ofConv_toConv, AlgHom.id_apply] using
    coeff_conjugate_oppositeCocharacter l (toConv (AlgHom.id R H)) h n

/-- The counit takes the constant coefficient of universal conjugation to the counit, and the
other coefficients to zero: conjugation fixes the identity. -/
@[simp]
theorem _root_.BialgHom.counit_coeff_conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R)
    (h : H) (n : ℤ) :
    Coalgebra.counit (R := R) ((conjugationAlgHom l h).coeff n) =
      if n = 0 then Coalgebra.counit (R := R) h else 0 := by
  have key := coeff_conjugate l (1 : WithConv (H →ₐ[R] R)) h n
  rw [map_one, AlgHom.convOne_apply, AlgHom.convOne_apply, Algebra.algebraMap_self_apply,
    ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply] at key
  exact key.symm

/-- Universal conjugation is natural in the group: its coefficients on `φ h` are the images of the
coefficients of `h` for the cocharacter `l.comp φ`. -/
theorem _root_.BialgHom.coeff_conjugationAlgHom_map {K : Type*} [CommRing K] [HopfAlgebra R K]
    (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R) (h : H) (n : ℤ) :
    (conjugationAlgHom l (φ h)).coeff n = φ ((conjugationAlgHom (l.comp φ) h).coeff n) := by
  rw [conjugationAlgHom, ← BialgHom.mapDomain_apply_apply, mapDomain_conjugate, coeff_conjugate]
  simp

/-- Universal conjugation by a cocharacter sends a group-like element to a constant Laurent
polynomial, because characters are unchanged by conjugation. -/
@[simp]
theorem _root_.BialgHom.conjugationAlgHom_groupLike (l : H →ₐc[R] LaurentPolynomial R)
    (χ : GroupLike R H) :
    conjugationAlgHom l χ = LaurentPolynomial.C χ.val := by
  rw [conjugationAlgHom]
  simp

/-- A function on the group is the sum of the coefficients of its universal conjugate, its
components of the various weights for the conjugation action of the cocharacter. -/
theorem sum_coeff_conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    ((conjugationAlgHom l h).coeff.sum fun _ c ↦ c) = h := by
  have h1 := congr(($(mapValue_laurentEval_one_conjugate l (toConv (AlgHom.id R H)))).ofConv h)
  rw [← LaurentPolynomial.laurentEval_one_eq_sum, conjugationAlgHom]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.id_apply,
    AlgHom.restrictScalars_apply] using h1

/-- **The coefficients of universal conjugation are weight vectors.** Conjugating the `n`-th
coefficient of `h` produces only the monomial of degree `n`, whose coefficient is that same
coefficient. -/
@[simp]
theorem coeff_conjugationAlgHom_coeff (l : H →ₐc[R] LaurentPolynomial R) (h : H) (m n : ℤ) :
    (conjugationAlgHom l ((conjugationAlgHom l h).coeff n)).coeff m =
      if m = n then (conjugationAlgHom l h).coeff n else 0 := by
  have h' := coeff_coeff_conjugate_conjugate (l := l) (toConv (AlgHom.id R H)) h m n
  rwa [coeff_conjugate] at h'

/-- For a point `g` of the dynamic parabolic, the extension of `l(t) g l(t)⁻¹` over the origin is
homogeneous: it sends the `n`-th coefficient of universal conjugation to a monomial of degree
`n`. -/
theorem ofConv_extend_coeff_conjugationAlgHom {l : H →ₐc[R] LaurentPolynomial R}
    (g : parabolic A l) (h : H) (n : ℤ) :
    (extend A l g).ofConv ((conjugationAlgHom l h).coeff n) =
      if 0 ≤ n then Polynomial.monomial n.toNat (g.val.ofConv ((conjugationAlgHom l h).coeff n))
      else 0 := by
  ext m
  rw [coeff_extend, conjugationCoeff_apply, coeff_conjugationAlgHom_coeff]
  split_ifs with h1 h2 h2
  · subst h1
    simp
  · omega
  · rw [Polynomial.coeff_monomial_of_ne _ (by omega), map_zero]
  · simp

/-- Conjugation by the generic point sends the `n`-th coefficient of universal conjugation to a
monomial of degree `n`. -/
theorem conjugate_ofConv_coeff_conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) (h : H) (n : ℤ) :
    (conjugate A l g).ofConv ((conjugationAlgHom l h).coeff n) =
      LaurentPolynomial.C (g.ofConv ((conjugationAlgHom l h).coeff n)) *
        LaurentPolynomial.T n := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  rw [coeff_conjugate, coeff_conjugationAlgHom_coeff, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- The coefficients of negative degree of universal conjugation vanish at the points of the dynamic
parabolic. -/
theorem ofConv_coeff_conjugationAlgHom_eq_zero_of_mem_parabolic {l : H →ₐc[R] LaurentPolynomial R}
    {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) (h : H) {n : ℤ} (hn : n < 0) :
    g.ofConv ((conjugationAlgHom l h).coeff n) = 0 := by
  rw [← coeff_conjugate]
  exact mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mp hg h n hn

/-- Conjugation by `l(u)` multiplies the value on the `n`-th coefficient of universal conjugation by
`uⁿ`. -/
theorem _root_.BialgHom.ofConv_pointsHom_mul_mul_inv_coeff (l : H →ₐc[R] LaurentPolynomial R)
    (u : Aˣ) (g : WithConv (H →ₐ[R] A)) (h : H) (n : ℤ) :
    (pointsHom A l u * g * (pointsHom A l u)⁻¹).ofConv ((conjugationAlgHom l h).coeff n) =
      g.ofConv ((conjugationAlgHom l h).coeff n) * ↑(u ^ n) := by
  rw [l.ofConv_pointsHom_mul_mul_inv_apply, conjugate_ofConv_coeff_conjugationAlgHom, map_mul,
    laurentEval_T, AlgHom.apply_laurentPolynomial_C_self]

/-- Conjugation of a point `F` over `A[T;T⁻¹]` by the inverse of the generic point of `l` multiplies
the value on the `n`-th coefficient of universal conjugation by `T⁻ⁿ`. -/
theorem _root_.BialgHom.ofConv_inv_genericPoint_mul_mul_coeff (l : H →ₐc[R] LaurentPolynomial R)
    (F : WithConv (H →ₐ[R] LaurentPolynomial A)) (h : H) (n : ℤ) :
    ((genericPoint A l)⁻¹ * F * genericPoint A l).ofConv ((conjugationAlgHom l h).coeff n) =
      F.ofConv ((conjugationAlgHom l h).coeff n) * LaurentPolynomial.T (-n) := by
  have h := l.ofConv_pointsHom_mul_mul_inv_coeff (LaurentPolynomial.genericUnit A)⁻¹ F h n
  rwa [map_inv, inv_inv, ← genericPoint_eq_pointsHom, inv_zpow',
    LaurentPolynomial.genericUnit_zpow_val] at h

/-- **Integrality of a conjugate by `l(u)`.** Let `φ : A → B` be injective. For `g ∈ G(B)` and
`u ∈ Bˣ`, the point `l(u) g l(u)⁻¹` comes from `G(A)` exactly when `A` contains `cₙ(h)(g) uⁿ` for
all functions `h` on `G` and all `n`, where `cₙ(h)` is the `n`-th coefficient of universal
conjugation. -/
theorem _root_.BialgHom.pointsHom_mul_mul_inv_mem_range_mapValue_iff {B : Type*} [CommRing B]
    [Algebra R B] (l : H →ₐc[R] LaurentPolynomial R) {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    (u : Bˣ) (g : WithConv (H →ₐ[R] B)) :
    pointsHom B l u * g * (pointsHom B l u)⁻¹ ∈ (AlgHom.mapValue (H := H) φ).range ↔
      ∀ (h : H) (n : ℤ), g.ofConv ((conjugationAlgHom l h).coeff n) * ↑(u ^ n) ∈ φ.range := by
  refine (AlgHom.mem_mrange_mapValue_iff hφ).trans ⟨fun hg h n ↦ ?_, fun hg h ↦ ?_⟩
  · rw [← l.ofConv_pointsHom_mul_mul_inv_coeff]
    exact hg _
  · rw [l.ofConv_pointsHom_mul_mul_inv_apply, laurentEval_eq_eval₂,
      LaurentPolynomial.eval₂_eq_smeval, LaurentPolynomial.smeval_eq_sum]
    refine φ.range.sum_mem fun n _ ↦ ?_
    have hn := hg h n
    rw [← coeff_conjugate] at hn
    simpa using hn

section Integral

variable {R H A B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] {l : H →ₐc[R] LaurentPolynomial R}
  {ϖ : A} {t : Bˣ}

/-- Suppose that `A → B` is injective and sends `ϖ` to the unit `t`. For `g ∈ P(l)(A)`, the point
`l(t)⁻¹ g l(t)` comes from `G(A)` exactly when the `n`-th coefficients of universal conjugation take
values divisible by `ϖⁿ` at `g`. -/
theorem inv_pointsHom_mul_mul_mem_range_iff (hAB : Function.Injective (algebraMap A B))
    (ht : algebraMap A B ϖ = t) {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    (pointsHom B l t)⁻¹ * AlgHom.mapValue (IsScalarTower.toAlgHom R A B) g * pointsHom B l t ∈
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B)).range ↔
      ∀ (h : H) (n : ℕ), g.ofConv ((conjugationAlgHom l h).coeff n) ∈ Ideal.span {ϖ ^ n} := by
  have hconj := l.pointsHom_mul_mul_inv_mem_range_mapValue_iff
    (φ := IsScalarTower.toAlgHom R A B) hAB t⁻¹ (AlgHom.mapValue (IsScalarTower.toAlgHom R A B) g)
  rw [map_inv, inv_inv] at hconj
  refine hconj.trans (forall_congr' fun h ↦ ⟨fun hn n ↦ ?_, fun hn n ↦ ?_⟩)
  · obtain ⟨b, hb⟩ := AlgHom.mem_range _ |>.mp (hn n)
    rw [IsScalarTower.toAlgHom_apply] at hb
    exact Ideal.mem_span_singleton'.mpr ⟨b, hAB (by simp [hb, ht, mul_assoc, ← mul_pow])⟩
  · obtain hn0 | hn0 := lt_or_ge n 0
    · simp [ofConv_coeff_conjugationAlgHom_eq_zero_of_mem_parabolic hg h hn0]
    · lift n to ℕ using hn0
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hn n)
      exact AlgHom.mem_range _ |>.mpr ⟨b, by simp [← hb, ht, mul_assoc, ← mul_pow]⟩

end Integral

section RationalPoint

variable {L H A B : Type*} [Field L] [CommRing H] [HopfAlgebra L H] [CommRing A] [Algebra L A]
  [CommRing B] [Algebra L B] [Algebra A B] [IsScalarTower L A B] {l : H →ₐc[L] LaurentPolynomial L}
  {ϖ : A} {t : Bˣ}

/-- **The parabolic is the stabilizer among rational points.** Let `A → B` be an injective map of
algebras over a field `L`, sending the nonunit `ϖ` to the unit `t`. For a rational point `g ∈ G(L)`,
the conjugate `l(t) g l(t)⁻¹` comes from `G(A)` exactly when `g` lies in the dynamic parabolic
`P(l)`. -/
theorem pointsHom_mul_mapValue_ofId_mul_inv_mem_range_iff
    (hAB : Function.Injective (algebraMap A B)) (hϖ : ¬IsUnit ϖ) (ht : algebraMap A B ϖ = t)
    {g : WithConv (H →ₐ[L] L)} :
    pointsHom B l t * AlgHom.mapValue (Algebra.ofId L B) g * (pointsHom B l t)⁻¹ ∈
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range ↔ g ∈ parabolic L l := by
  refine ⟨fun hg ↦ mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mpr fun h n hn ↦ ?_,
    fun hg ↦ ?_⟩
  · obtain ⟨b, hb⟩ := AlgHom.mem_range _ |>.mp <| (l.pointsHom_mul_mul_inv_mem_range_mapValue_iff
      (φ := IsScalarTower.toAlgHom L A B) hAB t _).mp hg h n
    rw [IsScalarTower.toAlgHom_apply] at hb
    rw [coeff_conjugate]
    -- A nonzero value `c ∈ L` in degree `-m` gives `c = b ϖᵐ`, so `ϖ` divides a unit.
    by_contra h0
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    have hc : b * ϖ ^ m = algebraMap L A (g.ofConv ((conjugationAlgHom l h).coeff (-m))) :=
      hAB <| by simp [hb, ht, mul_assoc, ← mul_pow, ← IsScalarTower.algebraMap_apply]
    exact hϖ (isUnit_of_dvd_unit (dvd_mul_of_dvd_right (dvd_pow_self ϖ (by omega)) b)
      (hc ▸ (isUnit_iff_ne_zero.mpr h0).map (algebraMap L A)))
  · have hgA : AlgHom.mapValue (Algebra.ofId L A) g ∈ parabolic A l :=
      Subgroup.mem_comap.mp (parabolic_le_comap (Algebra.ofId L A) hg)
    rw [← AlgHom.mapValue_mapValue_ofId (IsScalarTower.toAlgHom L A B)]
    exact pointsHom_mul_mul_inv_mem_range_of_mem_parabolic ht hgA

end RationalPoint

/-- Let `l` be a cocharacter of `G` over a ring `R` which is separated for the powers of `ϖ`, and
let `ϖ` be invertible in an extension `K` of `R`, for instance the fraction field. If all the
conjugates `l(ϖ)ʲ g l(ϖ)⁻ʲ` of a point `g` of `G(K)`, for `j ≥ 0`, lie in `G(R)`, then `g` lies in
`P(l)(K)`. -/
theorem mem_parabolic_of_forall_pow {R K H : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [FaithfulSMul R K] [CommRing H] [HopfAlgebra R H]
    {l : H →ₐc[R] LaurentPolynomial R} {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {u : Kˣ}
    (hu : algebraMap R K ϖ = u) {g : WithConv (H →ₐ[R] K)}
    (hg : ∀ j : ℕ, pointsHom K l (u ^ j) * g * (pointsHom K l (u ^ j))⁻¹ ∈
      (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range) : g ∈ parabolic K l := by
  have hK := FaithfulSMul.algebraMap_injective R K
  have key (j : ℕ) (h : H) (n : ℤ) :
      ∃ s, algebraMap R K s = g.ofConv ((conjugationAlgHom l h).coeff n) * ↑((u ^ j) ^ n) := by
    simpa only [AlgHom.mem_range, Algebra.ofId_apply] using
      (l.pointsHom_mul_mul_inv_mem_range_mapValue_iff hK (u ^ j) g).mp (hg j) h n
  refine mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mpr fun h n hn ↦ ?_
  rw [coeff_conjugate]
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
  obtain ⟨r, hr⟩ : ∃ r, algebraMap R K r = g.ofConv ((conjugationAlgHom l h).coeff (-m)) := by
    simpa using key 0 h (-m)
  have hr0 : r = 0 := IsHausdorff.eq_zero_of_forall_pow_dvd ϖ fun j ↦ by
    obtain ⟨s, hs⟩ := key j h (-m)
    have hunit : (u : K) ^ (j * m) * ↑((u ^ j) ^ (-m : ℤ)) = 1 := by
      have : u ^ (j * m) * (u ^ j) ^ (-m : ℤ) = 1 := by group
      simpa using congrArg Units.val this
    have hs' : r = ϖ ^ (j * m) * s := hK <| by
      rw [hr, map_mul, hs, map_pow, hu, mul_left_comm, hunit, mul_one]
    exact (pow_dvd_pow ϖ (Nat.le_mul_of_pos_right j (by omega))).trans ⟨s, hs'⟩
  rw [← hr, hr0, map_zero]

private def negativeCoefficientIdeal (l : H →ₐc[R] LaurentPolynomial R) : Ideal H :=
  Ideal.span {x | ∃ h : H, ∃ n : ℤ, n < 0 ∧ (conjugationAlgHom l h).coeff n = x}

private theorem negativeCoefficientIdeal_le_ker_iff
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] A)) :
    negativeCoefficientIdeal l ≤ RingHom.ker (g.ofConv : H →+* A) ↔ g ∈ parabolic A l := by
  rw [negativeCoefficientIdeal, Ideal.span_le, mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  constructor
  · intro hg h n hn
    rw [coeff_conjugate]
    exact RingHom.mem_ker.mp (hg ⟨h, n, hn, rfl⟩)
  · rintro hg x ⟨h, n, hn, rfl⟩
    exact RingHom.mem_ker.mpr ((coeff_conjugate l g h n).symm.trans (hg h n hn))

/-- The defining Hopf ideal of the dynamic parabolic, generated by the negative coefficients
of universal conjugation. -/
noncomputable def parabolicDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    HopfIdeal R H :=
  HopfIdeal.ofIdealOfPointsSubgroup (negativeCoefficientIdeal l)
    (fun A ↦ parabolic A l) (fun _ g ↦ (negativeCoefficientIdeal_le_ker_iff l g).symm)

/-- The ideal defining the dynamic parabolic is generated by the negative Laurent coefficients. -/
@[simp]
theorem parabolicDefiningHopfIdeal_toIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    (parabolicDefiningHopfIdeal l).toIdeal =
      Ideal.span {x | ∃ h : H, ∃ n : ℤ, n < 0 ∧ (conjugationAlgHom l h).coeff n = x} := by
  rw [parabolicDefiningHopfIdeal, HopfIdeal.ofIdealOfPointsSubgroup_toIdeal]
  rfl

/-- Membership in the defining Hopf ideal is membership in the span of the negative coefficients. -/
@[simp]
theorem mem_parabolicDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) (x : H) :
    x ∈ parabolicDefiningHopfIdeal l ↔
      x ∈ Ideal.span {x | ∃ h : H, ∃ n : ℤ, n < 0 ∧ (conjugationAlgHom l h).coeff n = x} := by
  rw [← HopfIdeal.mem_toIdeal, parabolicDefiningHopfIdeal_toIdeal]

/-- All negative coefficients of universal conjugation vanish on the dynamic parabolic. -/
theorem coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) {n : ℤ} (hn : n < 0) :
    (conjugationAlgHom l h).coeff n ∈ parabolicDefiningHopfIdeal l := by
  rw [← HopfIdeal.mem_toIdeal, parabolicDefiningHopfIdeal_toIdeal]
  exact Ideal.subset_span ⟨h, n, hn, rfl⟩

/-- The dynamic parabolic is represented by the closed subgroup defined by its coefficient ideal. -/
@[simp]
theorem quotientPointsSubgroup_parabolicDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal l) (CommAlgCat.of R A) = parabolic A l := by
  ext g
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    AlgHom.toRingHom_eq_coe, parabolicDefiningHopfIdeal_toIdeal]
  exact negativeCoefficientIdeal_le_ker_iff l g

/-- A point of the ambient group that factors through the coordinate ring of the dynamic parabolic
lies in the dynamic parabolic. -/
theorem toConv_comp_mkₐ_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    (q : H ⧸ (parabolicDefiningHopfIdeal l).toIdeal →ₐ[R] A) :
    toConv (q.comp (Ideal.Quotient.mkₐ R _)) ∈ parabolic A l := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact CommHopfAlgCat.toConv_comp_mkₐ_mem_quotientPointsSubgroup (.of R H) _ (.of R A) q

/-- A point lies in the dynamic parabolic if and only if its kernel contains the defining ideal. -/
theorem _root_.BialgHom.mem_parabolic_iff_toIdeal_le_ker (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    g ∈ parabolic A l ↔
      (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker g.ofConv.toRingHom := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal l]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _

/-- Along an injective map of value algebras, a point lies in the dynamic parabolic exactly when its
image does. -/
theorem mapValue_mem_parabolic_iff {B : Type*} [CommRing B] [Algebra R B]
    {l : H →ₐc[R] LaurentPolynomial R} {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {g : WithConv (H →ₐ[R] A)} : AlgHom.mapValue φ g ∈ parabolic B l ↔ g ∈ parabolic A l := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    ← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff (.of R H) _ hφ g

/-- The universal point of a closed subgroup of the dynamic parabolic, that is, of a closed subgroup
whose defining ideal contains the coefficient ideal, lies in the dynamic parabolic. -/
theorem toConv_mkQuotient_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R) {I : HopfIdeal R H}
    (hI : parabolicDefiningHopfIdeal l ≤ I) :
    toConv (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toAlgHom ∈
      parabolic (CommHopfAlgCat.quotient (.of R H) I) l := by
  rw [l.mem_parabolic_iff_toIdeal_le_ker, ofConv_toConv, CommHopfAlgCat.mkQuotient_ker]
  exact HopfIdeal.toIdeal_le_toIdeal.mpr hI

/-- The coefficient ideal is the smallest Hopf ideal containing all the negative coefficients. -/
theorem parabolicDefiningHopfIdeal_le_iff (l : H →ₐc[R] LaurentPolynomial R)
    (I : HopfIdeal R H) :
    parabolicDefiningHopfIdeal l ≤ I ↔
      ∀ h : H, ∀ n : ℤ, n < 0 → (conjugationAlgHom l h).coeff n ∈ I := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, parabolicDefiningHopfIdeal_toIdeal, Ideal.span_le]
  constructor
  · intro hi h n hn
    exact hi ⟨h, n, hn, rfl⟩
  · rintro hi x ⟨h, n, hn, rfl⟩
    exact hi h n hn

/-- The quotient by the negative-coefficient ideal represents the dynamic parabolic functor. -/
noncomputable def parabolicPointsIso (l : H →ₐc[R] LaurentPolynomial R) :
    HopfAlgebra.pointsFunctor (R := R)
        (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)) ≅ parabolicFunctor.{u, v, w} l :=
  CommHopfAlgCat.quotientPointsSubgroupRepresentingIso (_root_.CommHopfAlgCat.of R H)
    (parabolicDefiningHopfIdeal l) (fun A ↦ parabolic A l)
    (fun _ _ ↦ by rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal])

/-- The representing isomorphism sends a quotient point to its ambient point. -/
@[simp]
theorem coe_parabolicPointsIso_hom_app_apply (l : H →ₐc[R] LaurentPolynomial R)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l)) A) :
    ((ConcreteCategory.hom
      (X := HopfAlgebra.pointsFunctor (R := R)
        (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)) |>.obj A)
      (Y := GrpCat.of (parabolic A l))
      ((parabolicPointsIso l).hom.app A) f : parabolic A l) :
        WithConv (H →ₐ[R] A)) =
      CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l) A f := by
  unfold parabolicPointsIso
  exact CommHopfAlgCat.coe_quotientPointsSubgroupRepresentingIso_hom_app_apply
    (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal l) _ _ A f

/-- Factoring a parabolic point through its representing algebra recovers its ambient point. -/
@[simp]
theorem quotientPointsHom_parabolicPointsIso_inv_app_apply
    (l : H →ₐc[R] LaurentPolynomial R) (A : CommAlgCat.{w} R) (g : parabolic A l) :
    CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (parabolicDefiningHopfIdeal l) A ((parabolicPointsIso l).inv.app A g) = g.val := by
  unfold parabolicPointsIso
  exact CommHopfAlgCat.quotientPointsHom_quotientPointsSubgroupRepresentingIso_inv_app_apply
    (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal l) (fun A ↦ parabolic A l) _ A g

end TauCeti.Cocharacter

namespace BialgHom

open TauCeti TauCeti.Cocharacter

variable {R : Type*} {H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- A cocharacter factors through its dynamic parabolic, so it kills every function vanishing
there. -/
theorem parabolicDefiningHopfIdeal_le_ker (l : H →ₐc[R] LaurentPolynomial R) :
    (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom := by
  have h : genericPoint R l ∈ parabolic (LaurentPolynomial R) l :=
    levi_le_parabolic (genericPoint_mem_levi l)
  rwa [mem_parabolic_iff_toIdeal_le_ker, l.genericPoint_self, ofConv_toConv] at h

/-- A cocharacter `l` of `G`, regarded as a cocharacter of its dynamic parabolic `P(l)`. -/
noncomputable def parabolicCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    H ⧸ (parabolicDefiningHopfIdeal l).toIdeal →ₐc[R] LaurentPolynomial R :=
  Bialgebra.Quotient.liftBialgHom (parabolicDefiningHopfIdeal l).toIdeal l
    l.parabolicDefiningHopfIdeal_le_ker

/-- Composing `l.parabolicCocharacter` with the inclusion `P(l) → G` gives back `l`. -/
@[simp]
theorem parabolicCocharacter_comp_mkBialgHom (l : H →ₐc[R] LaurentPolynomial R) :
    l.parabolicCocharacter.comp
      (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal) = l :=
  Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ l l.parabolicDefiningHopfIdeal_le_ker

/-- On the class of `h`, the cocharacter `l.parabolicCocharacter` takes the value `l h`. -/
@[simp]
theorem parabolicCocharacter_mk (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    l.parabolicCocharacter (Ideal.Quotient.mk (parabolicDefiningHopfIdeal l).toIdeal h) = l h :=
  Bialgebra.Quotient.liftBialgHom_mk _ l l.parabolicDefiningHopfIdeal_le_ker h

/-- If the dynamic parabolic of a cocharacter is the whole group, then its points over every
value algebra are all the points. -/
theorem parabolic_eq_top_of_parabolicDefiningHopfIdeal_eq_bot
    (l : H →ₐc[R] LaurentPolynomial R) (hl : parabolicDefiningHopfIdeal l = ⊥)
    (A : Type*) [CommRing A] [Algebra R A] :
    parabolic A l = ⊤ := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal, hl,
    CommHopfAlgCat.quotientPointsSubgroup_bot]

/-- For a commutative affine group the dynamic parabolic attached to any cocharacter is the whole
group, as a closed subgroup scheme. -/
theorem parabolicDefiningHopfIdeal_eq_bot [Coalgebra.IsCocomm R H]
    (l : H →ₐc[R] LaurentPolynomial R) : parabolicDefiningHopfIdeal l = ⊥ := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := _root_.CommHopfAlgCat.of R H) fun A ↦ ?_
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    CommHopfAlgCat.quotientPointsSubgroup_bot]
  exact parabolic_eq_top

end BialgHom
