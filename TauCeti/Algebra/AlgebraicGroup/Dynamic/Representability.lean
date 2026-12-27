/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite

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
(`BialgHom.mem_parabolic_iff_toIdeal_le_ker`).

A cocharacter factors through its own dynamic parabolic (`BialgHom.parabolicCocharacter`).
Universal conjugation is natural in the group
(`BialgHom.coeff_conjugationAlgHom_map`) and fixes characters
(`BialgHom.conjugationAlgHom_groupLike`) and the identity
(`BialgHom.counit_coeff_conjugationAlgHom`). Passing to the opposite cocharacter reverses its
coefficients (`BialgHom.coeff_conjugationAlgHom_oppositeCocharacter`). For a commutative group the
dynamic parabolic of every cocharacter is the whole group
(`BialgHom.parabolicDefiningHopfIdeal_eq_bot`).

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Cocharacter

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- Universal conjugation by a cocharacter, evaluated at the identity algebra homomorphism
(the universal point of the ambient group, not its identity element). -/
noncomputable def conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐ[R] LaurentPolynomial H :=
  (conjugate H l (toConv (AlgHom.id R H))).ofConv

/-- The coefficients of conjugation at any point are evaluations of the universal coefficients. -/
theorem coeff_conjugate (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) (h : H) (n : ℤ) :
    ((conjugate A l g).ofConv h).coeff n = g.ofConv ((conjugationAlgHom l h).coeff n) := by
  have heq := mapValue_conjugate_mapAlgHom g.ofConv l (toConv (AlgHom.id R H))
  simp only [AlgHom.mapValue_apply, AlgHom.comp_id, toConv_ofConv] at heq
  have hc := congrArg (fun p : WithConv (H →ₐ[R] LaurentPolynomial A) ↦
    (p.ofConv h).coeff n) heq
  simpa only [AddMonoidAlgebra.coeff_mapAlgHom, AlgHom.comp_apply, conjugationAlgHom] using hc.symm

/-- The `n`-th coefficient of universal conjugation by the opposite cocharacter is the `(-n)`-th
coefficient of universal conjugation. -/
@[simp]
theorem _root_.BialgHom.coeff_conjugationAlgHom_oppositeCocharacter
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) (n : ℤ) :
    (conjugationAlgHom l.oppositeCocharacter h).coeff n = (conjugationAlgHom l h).coeff (-n) := by
  simpa only [coeff_conjugate, ofConv_toConv, AlgHom.id_apply] using
    BialgHom.coeff_conjugate_oppositeCocharacter l (toConv (AlgHom.id R H)) h n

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

/-- **The coefficients of universal conjugation are weight vectors.** Conjugating the `n`-th
coefficient of `h` produces only the monomial of degree `n`, whose coefficient is that same
coefficient. -/
@[simp]
theorem coeff_conjugationAlgHom_coeff (l : H →ₐc[R] LaurentPolynomial R) (h : H) (m n : ℤ) :
    (conjugationAlgHom l ((conjugationAlgHom l h).coeff n)).coeff m =
      if m = n then (conjugationAlgHom l h).coeff n else 0 := by
  have h' := coeff_coeff_conjugate_conjugate (l := l) (toConv (AlgHom.id R H)) h m n
  rwa [coeff_conjugate] at h'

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

/-- A point lies in the dynamic parabolic if and only if its kernel contains the defining ideal. -/
theorem _root_.BialgHom.mem_parabolic_iff_toIdeal_le_ker (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    g ∈ parabolic A l ↔
      (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker g.ofConv.toRingHom := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal l]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _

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
