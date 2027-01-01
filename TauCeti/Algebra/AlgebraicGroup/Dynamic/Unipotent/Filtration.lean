/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# The congruence filtration of a dynamic unipotent subgroup

Let `l` be a cocharacter of an affine group `G = Spec H` over `R`. For a point `g` of the dynamic
parabolic `P(l)(A)`, the family `l(t) g l(t)⁻¹` extends to a point of `G(A[t])`. The points for
which this extension is congruent to the identity modulo `tⁿ` form a subgroup, the `n`-th term of a
decreasing filtration of `P(l)(A)`. The term `n = 0` is `P(l)(A)`, and the term `n = 1` is the
dynamic unipotent subgroup `U(l)(A)`.

The filtration is the pullback of the principal congruence subgroups of `G(A[t])` of the levels
`(tⁿ)`. So, for `0 < n`, the quotient of two successive terms embeds in the linear maps from the
cotangent space at the identity to `A`, and the Levi subgroup and the values of `l` act on it by
explicit formulas. The terms intersect in the trivial group, and for `G` of finite type the
filtration ends there. It follows that a homomorphism of affine groups which is injective on tangent
vectors is injective on `U(l)(A)`.

## Main declarations

* `TauCeti.Cocharacter.unipotentFiltration`: the filtration, with `unipotentFiltration_zero` and
  `unipotentFiltration_one` for its first two terms and `unipotentFiltration_antitone`.
* `TauCeti.Cocharacter.conj_mem_unipotentFiltration`: `P(l)(A)` normalizes each term.
* `TauCeti.Cocharacter.mem_unipotentFiltration_iff_coeff`: membership in terms of the coefficients
  of universal conjugation.
* `TauCeti.Cocharacter.exists_unipotentFiltration_eq_bot`: for `H` of finite type over `R`, some
  term is trivial.
* `TauCeti.Cocharacter.iInf_unipotentFiltration`: the terms intersect in the trivial group.
* `TauCeti.Cocharacter.unipotentFiltrationCotangentHom`: for `0 < n`, the homomorphism from the
  `n`-th term to the linear maps from the cotangent space to `A`. Its kernel is the next term
  (`TauCeti.Cocharacter.ker_unipotentFiltrationCotangentHom`).
* `BialgHom.injOn_mapDomain_unipotent`: a homomorphism with injective differential is injective on
  the points of the dynamic unipotent subgroups.
* `TauCeti.Cocharacter.unipotentFiltrationTangentSubmodule`: over an algebraically closed field and
  for `0 < n`, the image of this homomorphism, as a subspace of the tangent space at the identity.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1, for the dynamic subgroups.
* The graded pieces follow `TauCeti.HopfAlgebra.congruenceCotangentHom`.
-/

public section

open Polynomial (X)
open TauCeti.Bialgebra (CotangentSpace cotangentMap)
open WithConv

namespace TauCeti.Cocharacter

/-! ### The filtration -/

section Filtration

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

variable (A) in
/-- **The congruence filtration of `U(l)(A)`.** Its `n`-th term consists of the points `g` of
`P(l)(A)` for which the family `l(t) g l(t)⁻¹`, extended over the origin, lies in the principal
congruence subgroup of level `(tⁿ)` of the `A[t]`-points. The term `n = 0` is `P(l)(A)`. -/
noncomputable def unipotentFiltration (l : H →ₐc[R] LaurentPolynomial R) (n : ℕ) :
    Subgroup (WithConv (H →ₐ[R] A)) :=
  ((HopfAlgebra.congruenceSubgroup R H (Ideal.span {(X : Polynomial A) ^ n})).comap
    (extend A l)).map (parabolic A l).subtype

variable {l : H →ₐc[R] LaurentPolynomial R} {n : ℕ}

/-- A point lies in the `n`-th term of the filtration exactly when it lies in the dynamic parabolic
and its extension over the origin is congruent to the identity modulo `tⁿ`. -/
theorem mem_unipotentFiltration_iff {g : WithConv (H →ₐ[R] A)} :
    g ∈ unipotentFiltration A l n ↔ ∃ hg : g ∈ parabolic A l,
      extend A l ⟨g, hg⟩ ∈
        HopfAlgebra.congruenceSubgroup R H (Ideal.span {(X : Polynomial A) ^ n}) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, h, rfl⟩

/-- Every term of the filtration lies in the dynamic parabolic. -/
theorem unipotentFiltration_le_parabolic : unipotentFiltration A l n ≤ parabolic A l :=
  Subgroup.map_subtype_le _

/-- The filtration starts with the dynamic parabolic. -/
@[simp]
theorem unipotentFiltration_zero : unipotentFiltration A l 0 = parabolic A l := by
  ext g
  simp [mem_unipotentFiltration_iff]

/-- The first term of the filtration is the dynamic unipotent subgroup. -/
@[simp]
theorem unipotentFiltration_one : unipotentFiltration A l 1 = unipotent A l := by
  have hX : Ideal.span {(X : Polynomial A) ^ 1} =
      RingHom.ker (((Polynomial.aeval (0 : A)).restrictScalars R : Polynomial A →ₐ[R] A) :
        Polynomial A →+* A) := by
    simpa only [pow_one, AlgHom.coe_restrictScalars, Polynomial.coe_aeval_eq_evalRingHom, map_zero,
      sub_zero] using (Polynomial.ker_evalRingHom (0 : A)).symm
  ext g
  simp only [mem_unipotentFiltration_iff, mem_unipotent_iff, hX,
    ← HopfAlgebra.ker_mapValue_eq_congruenceSubgroup, MonoidHom.mem_ker, limit_apply,
    evalZeroPoint_def]

variable (A l) in
/-- The filtration is decreasing. -/
theorem unipotentFiltration_antitone : Antitone (unipotentFiltration A l) := fun _ _ hmn ↦
  Subgroup.map_mono <| Subgroup.comap_mono <|
    HopfAlgebra.congruenceSubgroup_mono R H (Polynomial A) <|
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hmn)

/-- Every term of the filtration is stable under conjugation by the dynamic parabolic, in
particular by the dynamic Levi subgroup. -/
theorem conj_mem_unipotentFiltration {p g : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l)
    (hg : g ∈ unipotentFiltration A l n) : p * g * p⁻¹ ∈ unipotentFiltration A l n := by
  obtain ⟨hgP, hg⟩ := mem_unipotentFiltration_iff.mp hg
  refine mem_unipotentFiltration_iff.mpr ⟨mul_mem (mul_mem hp hgP) (inv_mem hp), ?_⟩
  have hmul : (⟨p * g * p⁻¹, mul_mem (mul_mem hp hgP) (inv_mem hp)⟩ : parabolic A l) =
      ⟨p, hp⟩ * ⟨g, hgP⟩ * ⟨p, hp⟩⁻¹ := Subtype.ext (by simp)
  rw [hmul, map_mul, map_mul, map_inv]
  exact (HopfAlgebra.congruenceSubgroup_normal _).conj_mem _ hg _

end Filtration

section CommRing

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

/-- **The coefficient criterion.** A point of the dynamic parabolic lies in the `n`-th term exactly
when, in the degrees below `n`, the coefficients of universal conjugation take at it the values of
the identity: the counit in degree zero and zero in positive degrees. -/
theorem mem_unipotentFiltration_iff_coeff {l : H →ₐc[R] LaurentPolynomial R} {n : ℕ}
    (g : parabolic A l) :
    g.val ∈ unipotentFiltration A l n ↔ ∀ i < n, ∀ h,
      g.val.ofConv (conjugationCoeff l i h) =
        if i = 0 then algebraMap R A (Coalgebra.counit h) else 0 := by
  have hg : g.val ∈ unipotentFiltration A l n ↔ extend A l g ∈
      HopfAlgebra.congruenceSubgroup R H (Ideal.span {(X : Polynomial A) ^ n}) :=
    mem_unipotentFiltration_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨g.property, h⟩⟩
  simp only [hg, HopfAlgebra.mem_congruenceSubgroup_iff, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff, Polynomial.coeff_sub, coeff_extend, Polynomial.algebraMap_apply,
    Polynomial.coeff_C, sub_eq_zero]
  exact ⟨fun H i hi h ↦ H h i hi, fun H h i hi ↦ H i hi h⟩

/-- A point of the dynamic parabolic whose extension over the origin is trivial is trivial. -/
private theorem eq_one_of_extend_eq_one {l : H →ₐc[R] LaurentPolynomial R} {g : parabolic A l}
    (hg : extend A l g = 1) : g.val = 1 := by
  rw [← toConv_aeval_one_comp_extend, ← AlgHom.mapValue_apply, hg, map_one]

/-- For an affine group of finite type, the filtration ends at the trivial group. -/
theorem exists_unipotentFiltration_eq_bot [Algebra.FiniteType R H]
    (l : H →ₐc[R] LaurentPolynomial R) : ∃ N : ℕ, unipotentFiltration A l N = ⊥ := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := H)
  obtain ⟨b, hb⟩ := (S.biUnion fun h ↦ (conjugationAlgHom l h).coeff.support).exists_le
  refine ⟨b.toNat + 1, (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_⟩
  have hgP := unipotentFiltration_le_parabolic hg
  have hcoeff := (mem_unipotentFiltration_iff_coeff ⟨g, hgP⟩).mp hg
  have hext : extend A l ⟨g, hgP⟩ = 1 := by
    rw [← Subgroup.mem_bot, ← HopfAlgebra.congruenceSubgroup_bot R H (Polynomial A),
      HopfAlgebra.mem_congruenceSubgroup_iff_of_adjoin_eq_top hS]
    refine fun h hh ↦ Ideal.mem_bot.mpr ?_
    ext i
    obtain hi | hi := lt_or_ge i (b.toNat + 1)
    · rw [Polynomial.coeff_sub, coeff_extend, hcoeff i hi, Polynomial.algebraMap_apply,
        Polynomial.coeff_C, Polynomial.coeff_zero, sub_self]
    · -- The coefficients of universal conjugation vanish in the degrees above `b`.
      have h0 : conjugationCoeff l i h = 0 := by
        rw [conjugationCoeff_apply]
        by_contra hne
        have := hb i (Finset.mem_biUnion.mpr ⟨h, hh, Finsupp.mem_support_iff.mpr hne⟩)
        omega
      rw [Polynomial.coeff_sub, coeff_extend, h0, map_zero, Polynomial.algebraMap_apply,
        Polynomial.coeff_C_of_ne_zero (by omega), sub_zero, Polynomial.coeff_zero]
  exact eq_one_of_extend_eq_one hext

/-- The filtration is separated: its terms intersect in the trivial group. No finiteness of `H` is
needed, in contrast to `TauCeti.Cocharacter.exists_unipotentFiltration_eq_bot`. -/
theorem iInf_unipotentFiltration (l : H →ₐc[R] LaurentPolynomial R) :
    ⨅ n, unipotentFiltration A l n = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  have hg' := Subgroup.mem_iInf.mp hg
  have hgP := unipotentFiltration_le_parabolic (hg' 0)
  have hext : extend A l ⟨g, hgP⟩ = 1 := by
    refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
    ext i
    rw [coeff_extend,
      (mem_unipotentFiltration_iff_coeff ⟨g, hgP⟩).mp (hg' (i + 1)) i i.lt_succ_self,
      AlgHom.convOne_apply, Polynomial.algebraMap_apply, Polynomial.coeff_C]
  exact eq_one_of_extend_eq_one hext

/-! ### The graded pieces -/

variable (l : H →ₐc[R] LaurentPolynomial R) {n : ℕ} (hn : 0 < n)

/-- **The graded pieces of the filtration.** For `0 < n`, a point `g` of the `n`-th term gives the
linear map on the cotangent space at the identity that sends the class of `h` to the coefficient of
`tⁿ` in `h(l(t) g l(t)⁻¹)`. Products of points go to sums of linear maps. -/
noncomputable def unipotentFiltrationCotangentHom :
    unipotentFiltration A l n →* Multiplicative (CotangentSpace R H →ₗ[R] A) :=
  (polynomialGradedCoeff R A n).compRight R |>.toAddMonoidHom.toMultiplicative.comp <|
    (HopfAlgebra.congruenceCotangentHom R H (polynomial_span_X_pow_mul_self_le (R := A) hn)).comp <|
      ((extend A l).comp (Subgroup.inclusion unipotentFiltration_le_parabolic)).codRestrict _
        fun g ↦ by obtain ⟨_, h⟩ := mem_unipotentFiltration_iff.mp g.property; exact h

/-- The linear map of a point `g` of the `n`-th term sends the cotangent class of `h` to the value
at `g` of the `n`-th coefficient of universal conjugation. -/
@[simp]
theorem toAdd_unipotentFiltrationCotangentHom_cotangentMap (g : unipotentFiltration A l n) (h : H) :
    (unipotentFiltrationCotangentHom l hn g).toAdd (cotangentMap R H h) =
      g.val.ofConv (conjugationCoeff l n h) := by
  -- By the definition of `unipotentFiltrationCotangentHom`, the left side is
  -- `polynomialGradedCoeff` of the value of `congruenceCotangentHom` at the extension of `g`.
  refine (polynomialGradedCoeff_apply (S := R)
    (HopfAlgebra.coe_congruenceCotangentHom_apply_cotangentMap
      (polynomial_span_X_pow_mul_self_le (R := A) hn) _ h)).trans ?_
  rw [Polynomial.coeff_sub, Polynomial.algebraMap_apply, Polynomial.coeff_C_of_ne_zero hn.ne',
    sub_zero]
  exact coeff_extend _ h n

/-- A point of the `n`-th term gives the zero linear map exactly when it lies in the next term. -/
theorem ker_unipotentFiltrationCotangentHom :
    (unipotentFiltrationCotangentHom (A := A) l hn).ker =
      (unipotentFiltration A l (n + 1)).subgroupOf (unipotentFiltration A l n) := by
  have hinj : Function.Injective ((polynomialGradedCoeff R A n).compRight R
      (M := CotangentSpace R H)).toAddMonoidHom.toMultiplicative :=
    fun _ _ h ↦ LinearMap.ext fun c ↦
      polynomialGradedCoeff_injective R A n (LinearMap.congr_fun h c)
  ext g
  simp only [unipotentFiltrationCotangentHom, MonoidHom.mem_ker, MonoidHom.comp_apply,
    map_eq_one_iff _ hinj]
  rw [← MonoidHom.mem_ker, HopfAlgebra.ker_congruenceCotangentHom]
  simp only [Subgroup.mem_subgroupOf, mem_unipotentFiltration_iff]
  exact ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- **A homomorphism with injective differential is injective on the dynamic unipotent subgroups**:
if the homomorphism `G → G'` given by `φ` is injective on `A`-valued tangent vectors at the
identity, then it is injective on `U(l)(A)`. An element of the kernel lies in every term of the
filtration, since its image in each graded piece is a tangent vector which the differential
kills. -/
theorem _root_.BialgHom.injOn_mapDomain_unipotent {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    {φ : H' →ₐc[R] H} (hφ : Function.Injective (derivationComp (B := A) φ))
    (l : H →ₐc[R] LaurentPolynomial R) :
    Set.InjOn (BialgHom.mapDomain (A := A) φ) (unipotent A l) := by
  refine (Set.injOn_iff_map_eq_one _ _).mpr fun g hg hφg ↦ ?_
  have hmem (n : ℕ) : g ∈ unipotentFiltration A l (n + 1) := by
    induction n with
    | zero => rwa [unipotentFiltration_one]
    | succ n ih =>
      let x := unipotentFiltrationCotangentHom l n.succ_pos ⟨g, ih⟩
      have hx : x.toAdd ∘ₗ TauCeti.Bialgebra.cotangentSpaceMap φ = 0 := LinearMap.ext fun c ↦ by
        obtain ⟨h, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R H' c
        rw [LinearMap.comp_apply, TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap,
          toAdd_unipotentFiltrationCotangentHom_cotangentMap, conjugationCoeff_apply,
          BialgHom.coeff_conjugationAlgHom_map, ← BialgHom.mapDomain_apply_apply, hφg,
          AlgHom.convOne_apply, BialgHom.counit_coeff_conjugationAlgHom,
          ite_eq_right (by omega), map_zero, LinearMap.zero_apply]
      have hx0 : x.toAdd = 0 := Derivation.cotangentLinearEquiv.injective <| hφ <| by
        rw [← Derivation.cotangentLinearEquiv_comp_cotangentSpaceMap, hx, map_zero, map_zero,
          map_zero]
      have hk : (⟨g, ih⟩ : unipotentFiltration A l (n + 1)) ∈
          (unipotentFiltrationCotangentHom (A := A) l n.succ_pos).ker :=
        MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective hx0)
      rwa [ker_unipotentFiltrationCotangentHom, Subgroup.mem_subgroupOf] at hk
  rw [← Subgroup.mem_bot, ← iInf_unipotentFiltration l, Subgroup.mem_iInf]
  exact fun n ↦ unipotentFiltration_antitone A l n.le_succ (hmem n)

variable {l}

/-- Conjugation by a point of the dynamic Levi subgroup acts on the graded pieces through its
action on the coordinate ring. -/
theorem toAdd_unipotentFiltrationCotangentHom_conj_cotangentMap {g : WithConv (H →ₐ[R] R)}
    (hg : g ∈ levi R l) (u : unipotentFiltration R l n) (h : H) :
    (unipotentFiltrationCotangentHom l hn ⟨g * u.val * g⁻¹,
        conj_mem_unipotentFiltration (levi_le_parabolic hg) u.property⟩).toAdd
          (cotangentMap R H h) =
      (unipotentFiltrationCotangentHom l hn u).toAdd
        (cotangentMap R H (HopfAlgebra.pointConjugationAlgHom g h)) := by
  have hc := HopfAlgebra.comp_pointConjugationAlgHom g (conjugate R l u)
  rw [← constPoint_mapValue_ofId, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply,
    ← mem_levi_iff.mp hg, ← map_inv, ← map_mul, ← map_mul] at hc
  rw [toAdd_unipotentFiltrationCotangentHom_cotangentMap,
    toAdd_unipotentFiltrationCotangentHom_cotangentMap, conjugationCoeff_apply,
    conjugationCoeff_apply, ← coeff_conjugate, ← coeff_conjugate, ← hc]
  simp only [AlgHom.comp_apply]

/-- Conjugation by `l(s)` acts on the graded piece of degree `n` by `sⁿ`. -/
theorem toAdd_unipotentFiltrationCotangentHom_pointsHom_conj (s : Aˣ)
    (u : unipotentFiltration A l n) :
    (unipotentFiltrationCotangentHom l hn ⟨pointsHom A l s * u.val * (pointsHom A l s)⁻¹,
        conj_mem_unipotentFiltration (levi_le_parabolic (pointsHom_mem_levi s))
          u.property⟩).toAdd =
      (s : A) ^ n • (unipotentFiltrationCotangentHom l hn u).toAdd := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨h, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R H c
  rw [LinearMap.smul_apply, toAdd_unipotentFiltrationCotangentHom_cotangentMap,
    toAdd_unipotentFiltrationCotangentHom_cotangentMap, conjugationCoeff_apply,
    l.ofConv_pointsHom_mul_mul_inv_coeff]
  simp [mul_comm]

end CommRing

section IsAlgClosed

variable {k H : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {l : H →ₐc[k] LaurentPolynomial k} {n : ℕ}

variable (l) in
/-- Over an algebraically closed field, the image of the `n`-th term of the filtration in the
tangent space at the identity is a subspace: conjugation by `l(s)` multiplies it by `sⁿ`. -/
noncomputable def unipotentFiltrationTangentSubmodule (hn : 0 < n) :
    Submodule k (Module.Dual k (CotangentSpace k H)) where
  carrier := Set.range fun g : unipotentFiltration k l n ↦
    (unipotentFiltrationCotangentHom l hn g).toAdd
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨g * h, by simp⟩
  smul_mem' := by
    rintro c _ ⟨g, rfl⟩
    obtain rfl | hc := eq_or_ne c 0
    · exact ⟨1, by simp⟩
    obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn
    exact ⟨_, toAdd_unipotentFiltrationCotangentHom_pointsHom_conj hn
      (Units.mk0 s (ne_zero_pow hn.ne' hc)) g⟩

/-- The members of `unipotentFiltrationTangentSubmodule` are the linear maps of the points of the
`n`-th term of the filtration. -/
theorem mem_unipotentFiltrationTangentSubmodule_iff {hn : 0 < n}
    {φ : Module.Dual k (CotangentSpace k H)} :
    φ ∈ unipotentFiltrationTangentSubmodule l hn ↔
      ∃ g : unipotentFiltration k l n, (unipotentFiltrationCotangentHom l hn g).toAdd = φ :=
  Iff.rfl

end IsAlgClosed

end TauCeti.Cocharacter
