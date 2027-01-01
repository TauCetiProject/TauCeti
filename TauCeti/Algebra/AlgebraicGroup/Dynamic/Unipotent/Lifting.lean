/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import TauCeti.Algebra.MonoidAlgebra.CoeffOne
import TauCeti.Algebra.Polynomial.Laurent.Scale
import TauCeti.RingTheory.PowerSeries.Jet.Basic

/-!
# Lifting points of dynamic unipotent subgroups

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`, and
suppose that the dynamic unipotent subgroup `U(λ)` is formally smooth. This holds if `G` is formally
smooth (`BialgHom.formallySmooth_quotient_parabolicDefiningHopfIdeal` and
`BialgHom.formallySmooth_quotient_unipotentDefiningHopfIdeal`). This file proves that the points of
`U(λ)` lift along every surjection `A → B` of commutative `R`-algebras: `U(λ)(A) → U(λ)(B)` is
surjective. The definition of formal smoothness gives this only for surjections with nilpotent
kernel, and it can fail for smooth groups: a unit of `B` need not lift to a unit of `A`. The reason
is that `λ` contracts `U(λ)` to the identity.

## The proof

Let `I` be the kernel of `A → B`, and `u ∈ U(λ)(B)`. The family `T ↦ λ(T) u λ(T)⁻¹` extends to a
point `F` over `B[X]` with `F(0) = 1`, which is homogeneous: it sends a function of weight `n` for
the conjugation action of `λ` to a multiple of `Xⁿ`. We lift `F` to a homogeneous point over
`A[X]`, whose value at `X = 1` is the required point.

Let `Jⱼ` be the ideal of `A[X]` of the polynomials with coefficients in `I` and divisible by `Xʲ`.
As `F(0) = 1` lifts to the identity over `A`, the point `F` lifts to `A[X] ⧸ J₁`. Since
`Jⱼ² ≤ Jⱼ₊₁` for `j ≥ 1`, formal smoothness of `U(λ)` lifts a point over `A[X] ⧸ Jⱼ` to
`A[X] ⧸ Jⱼ₊₁`. The constant coefficient of a twist of this lift by `λ` is a homogeneous lift, as in
the proof that the dynamic parabolic is formally smooth. The resulting points have a limit over
`A⟦X⟧`, whose values are polynomials because it is homogeneous.

## Main results

* `TauCeti.Cocharacter.exists_mem_unipotent_mapValue_eq`: lifting a point of `U(λ)` along a
  surjection.
* `TauCeti.Cocharacter.map_mapValue_unipotent_eq`: the image of `U(λ)(A)` in `G(B)` is `U(λ)(B)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8 and §2.1, for
  dynamic unipotent subgroups.
-/

public section

open WithConv Polynomial

namespace TauCeti.Cocharacter

section JetIdeal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (I : Ideal A) (j : ℕ)

/-- The ideal of the polynomials with coefficients in `I` that are divisible by `Xʲ`. -/
private noncomputable def jetIdeal : Ideal A[X] :=
  Ideal.span {X ^ j} ⊓ I.map C

variable {I j} in
private theorem mem_jetIdeal {p : A[X]} :
    p ∈ jetIdeal I j ↔ (∀ n < j, p.coeff n = 0) ∧ ∀ n, p.coeff n ∈ I := by
  rw [jetIdeal, Ideal.mem_inf, Ideal.mem_span_singleton, X_pow_dvd_iff, Ideal.mem_map_C_iff]

private theorem jetIdeal_succ_le : jetIdeal I (j + 1) ≤ jetIdeal I j := fun _ hp ↦ by
  rw [mem_jetIdeal] at hp ⊢
  exact ⟨fun n hn ↦ hp.1 n (by omega), hp.2⟩

private theorem jetIdeal_sq_le (hj : j ≠ 0) : jetIdeal I j ^ 2 ≤ jetIdeal I (j + 1) := by
  refine le_inf ((Ideal.pow_right_mono inf_le_left 2).trans ?_)
    ((Ideal.pow_le_self two_ne_zero).trans inf_le_right)
  rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ (by omega)

/-- The reduction `A[X] ⧸ Jⱼ₊₁ → A[X] ⧸ Jⱼ`. -/
private noncomputable def reduce : A[X] ⧸ jetIdeal I (j + 1) →ₐ[R] A[X] ⧸ jetIdeal I j :=
  Ideal.Quotient.factorₐ R (jetIdeal_succ_le I j)

private theorem reduce_mk (p : A[X]) :
    reduce (R := R) I j (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p := by
  rw [reduce, Ideal.Quotient.factorₐ_apply_mk]

private theorem ker_reduce_sq (hj : j ≠ 0) :
    RingHom.ker (reduce (R := R) I j : A[X] ⧸ jetIdeal I (j + 1) →+* A[X] ⧸ jetIdeal I j) ^ 2 =
      ⊥ := by
  rw [reduce, Ideal.Quotient.coe_factorₐ, Ideal.Quotient.factor_ker, ← Ideal.map_pow,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact jetIdeal_sq_le I j hj

/-- The coaction `X ↦ X T` of the multiplicative group on `A[X] ⧸ Jⱼ`. -/
private noncomputable def scale :
    A[X] ⧸ jetIdeal I j →ₐ[R] LaurentPolynomial (A[X] ⧸ jetIdeal I j) :=
  Ideal.Quotient.liftₐ _ ((AddMonoidAlgebra.mapAlgHom ℤ (Ideal.Quotient.mkₐ R (jetIdeal I j))).comp
    ((scaleAlgHom A).restrictScalars R)) fun p hp ↦ by
    ext m
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.coeff_mapAlgHom, AlgHom.restrictScalars_apply,
      coeff_scaleAlgHom, Ideal.Quotient.mkₐ_eq_mk, AddMonoidAlgebra.coeff_zero, zero_apply]
    split_ifs
    · rw [Ideal.Quotient.eq_zero_iff_mem, mem_jetIdeal]
      rw [mem_jetIdeal] at hp
      refine ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩ <;>
        rw [coeff_monomial, Finsupp.single_apply] <;> split_ifs with h
      exacts [hp.1 _ (h ▸ hn), rfl, hp.2 _, I.zero_mem]
    · exact map_zero _

private theorem coeff_scale_mk (p : A[X]) (m : ℤ) :
    (scale (R := R) I j (Ideal.Quotient.mk _ p)).coeff m =
      if 0 ≤ m then Ideal.Quotient.mk _ (monomial m.toNat (p.coeff m.toNat)) else 0 := by
  rw [scale, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]
  simp [apply_ite (Ideal.Quotient.mk (jetIdeal I j))]

private theorem reduce_coeff_scale (q : A[X] ⧸ jetIdeal I (j + 1)) (m : ℤ) :
    reduce (R := R) I j ((scale (R := R) I (j + 1) q).coeff m) =
      (scale (R := R) I j (reduce (R := R) I j q)).coeff m := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [reduce_mk, coeff_scale_mk, coeff_scale_mk]
  split_ifs <;> simp [reduce_mk]

end JetIdeal

section Twist

variable {R H C : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing C] [Algebra R C]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The conjugate `l(T)⁻¹ F l(T)` of a point over `C[T;T⁻¹]`. -/
private noncomputable def twist (F : H →ₐ[R] LaurentPolynomial C) : H →ₐ[R] LaurentPolynomial C :=
  let t := pointsHom (LaurentPolynomial C) l (LaurentPolynomial.genericUnit C)⁻¹
  (t * toConv F * t⁻¹).ofConv

private theorem coeff_twist (F : H →ₐ[R] LaurentPolynomial C) (h : H) (n m : ℤ) :
    (twist l F ((conjugationAlgHom l h).coeff n)).coeff m =
      (F ((conjugationAlgHom l h).coeff n)).coeff (m + n) := by
  rw [twist, l.ofConv_pointsHom_mul_mul_inv_coeff, inv_zpow',
    LaurentPolynomial.genericUnit_zpow_val, LaurentPolynomial.coeff_mul_T, sub_neg_eq_add,
    ofConv_toConv]

end Twist

section Graded

variable {R A H : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing H] [HopfAlgebra R H]
  {I : Ideal A} {j : ℕ} {l : H →ₐc[R] LaurentPolynomial R}

variable (I j l) in
/-- A point `f` over `A[X] ⧸ Jⱼ` is graded if it sends a function of weight `n ≥ 0` for the
conjugation action of `l` to a multiple of `Xⁿ`, kills the functions of negative weight, and is the
counit on those of weight zero. -/
private structure IsGraded (f : H →ₐ[R] A[X] ⧸ jetIdeal I j) : Prop where
  neg (h : H) {n : ℤ} (hn : n < 0) : f ((conjugationAlgHom l h).coeff n) = 0
  zero (h : H) : f ((conjugationAlgHom l h).coeff 0) =
    Ideal.Quotient.mk _ (C (algebraMap R A (Coalgebra.counit h)))
  nat (h : H) (n : ℕ) : ∃ a : A, f ((conjugationAlgHom l h).coeff n) =
    Ideal.Quotient.mk _ (monomial n a)

/-- If `F` lifts a graded point `f`, then its twist is the constant `f` modulo the kernel of the
reduction. -/
private theorem IsGraded.reduce_coeff_twist {f : H →ₐ[R] A[X] ⧸ jetIdeal I j}
    (hf : IsGraded I j l f) {F : H →ₐ[R] A[X] ⧸ jetIdeal I (j + 1)} (hF : (reduce I j).comp F = f)
    (h : H) (m : ℤ) :
    reduce (R := R) I j ((twist l ((scale I (j + 1)).comp F) h).coeff m) =
      if m = 0 then f h else 0 := by
  have key (h : H) (n : ℤ) : reduce (R := R) I j ((twist l ((scale I (j + 1)).comp F)
      ((conjugationAlgHom l h).coeff n)).coeff m) =
        if m = 0 then f ((conjugationAlgHom l h).coeff n) else 0 := by
    have hn : reduce (R := R) I j (F ((conjugationAlgHom l h).coeff n)) =
        f ((conjugationAlgHom l h).coeff n) := by
      rw [← hF, AlgHom.comp_apply]
    rw [coeff_twist, AlgHom.comp_apply, reduce_coeff_scale, hn]
    obtain hn | hn := lt_or_ge n 0
    · simp [hf.neg h hn]
    · lift n to ℕ using hn
      obtain ⟨a, ha⟩ := hf.nat h n
      rw [ha, coeff_scale_mk]
      split_ifs with h1 h2 h2
      · subst h2
        simp
      · rw [coeff_monomial_of_ne _ (by omega), map_zero, map_zero]
      · omega
      · rfl
  -- Both sides are additive in `h`, which is the sum of its components of the various weights.
  rw [← sum_coeff_conjugationAlgHom l h, Finsupp.sum, map_sum, map_sum, AddMonoidAlgebra.coeff_sum,
    sum_apply, map_sum, Finset.sum_congr rfl fun n _ ↦ key h n]
  split_ifs <;> simp

/-- Graded points lift from `A[X] ⧸ Jⱼ` to `A[X] ⧸ Jⱼ₊₁`. -/
private theorem IsGraded.exists_lift
    [Algebra.FormallySmooth R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] (hj : j ≠ 0)
    {f : H →ₐ[R] A[X] ⧸ jetIdeal I j} (hf : IsGraded I j l f) :
    ∃ g : H →ₐ[R] A[X] ⧸ jetIdeal I (j + 1), IsGraded I (j + 1) l g ∧ (reduce I j).comp g = f := by
  have hK := ker_reduce_sq (R := R) I j hj
  have hnil : IsNilpotent (RingHom.ker
      (reduce (R := R) I j : A[X] ⧸ jetIdeal I (j + 1) →+* A[X] ⧸ jetIdeal I j)) := ⟨2, hK⟩
  have hsurj : Function.Surjective (reduce (R := R) I j) :=
    Ideal.Quotient.factor_surjective (jetIdeal_succ_le I j)
  -- As `f` is graded, it is a point of `U(l)`, so it lifts to a point `F` by formal smoothness.
  have hfU : l.unipotentDefiningHopfIdeal.toIdeal ≤ RingHom.ker f.toRingHom := by
    rw [← ofConv_toConv f, ← l.mem_unipotent_iff_toIdeal_le_ker,
      mem_unipotent_iff_forall_coeff_conjugationAlgHom, ofConv_toConv]
    refine ⟨fun h _ hn ↦ hf.neg h hn, fun h ↦ (hf.zero h).trans ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  let f' := Ideal.Quotient.liftₐ _ f fun _ hx ↦ RingHom.mem_ker.mp (hfU hx)
  let F := (Algebra.FormallySmooth.liftOfSurjective f' (reduce I j) hsurj hnil).comp
    (Ideal.Quotient.mkₐ R _)
  have hF : (reduce I j).comp F = f := by
    rw [← AlgHom.comp_assoc, Algebra.FormallySmooth.comp_liftOfSurjective,
      Ideal.Quotient.liftₐ_comp]
  -- The lift `F` need not be graded; the constant coefficient `g` of its twist is.
  let g := (twist l ((scale I (j + 1)).comp F)).coeffZero hK
    fun h n hn ↦ by rw [RingHom.mem_ker, RingHom.coe_coe, hf.reduce_coeff_twist hF, ite_eq_right hn]
  have hg (h : H) (n : ℤ) : g ((conjugationAlgHom l h).coeff n) =
      (scale (R := R) I (j + 1) (F ((conjugationAlgHom l h).coeff n))).coeff n := by
    rw [AlgHom.coeffZero_apply, coeff_twist, zero_add, AlgHom.comp_apply]
  have hgf : (reduce I j).comp g = f := AlgHom.ext fun h ↦ by
    rw [AlgHom.comp_apply, AlgHom.coeffZero_apply, hf.reduce_coeff_twist hF, ite_eq_left rfl]
  have hnat (h : H) (n : ℕ) : ∃ a : A, g ((conjugationAlgHom l h).coeff n) =
      Ideal.Quotient.mk _ (monomial n a) := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (F ((conjugationAlgHom l h).coeff n))
    exact ⟨p.coeff n, by rw [hg, ← hp, coeff_scale_mk]; simp⟩
  refine ⟨g, ⟨fun h n hn ↦ ?_, fun h ↦ ?_, hnat⟩, hgf⟩
  · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (F ((conjugationAlgHom l h).coeff n))
    rw [hg, ← hp, coeff_scale_mk, ite_eq_right (by omega)]
  · obtain ⟨a, ha⟩ := hnat h 0
    have h0 := hf.zero h
    rw [← hgf, AlgHom.comp_apply, ← Int.natCast_zero, ha, reduce_mk, Ideal.Quotient.eq,
      mem_jetIdeal] at h0
    have h1 := h0.1 0 (by omega)
    simp only [coeff_sub, coeff_monomial_same, coeff_C_zero, sub_eq_zero] at h1
    rw [← Int.natCast_zero, ha, monomial_zero_left, h1]

variable {B : Type*} [CommRing B] [Algebra R B]

/-- A homomorphism to `A[X] ⧸ J₁` is a compatible pair of homomorphisms to `A` and `B[X]`. -/
private theorem exists_injective_jetIdeal_one {φ : A →ₐ[R] B} (hI : ∀ a, a ∈ I ↔ φ a = 0) :
    ∃ ι : A[X] ⧸ jetIdeal I 1 →ₐ[R] A × B[X], Function.Injective ι ∧
      ∀ p, ι (Ideal.Quotient.mk _ p) = (p.coeff 0, mapAlgHom φ p) := by
  let ψ : A[X] →ₐ[R] A × B[X] := ((aeval (0 : A)).restrictScalars R).prod (mapAlgHom φ)
  have hψ (p : A[X]) : ψ p = (p.coeff 0, mapAlgHom φ p) := by
    simp [ψ, coeff_zero_eq_aeval_zero]
  have hker : jetIdeal I 1 = RingHom.ker (ψ : A[X] →+* A × B[X]) := by
    ext p
    have hp : mapAlgHom φ p = 0 ↔ ∀ n, φ (p.coeff n) = 0 := by
      simp [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
    rw [mem_jetIdeal, RingHom.mem_ker, RingHom.coe_coe, hψ, Prod.mk_eq_zero, hp]
    simp [hI]
  rw [hker]
  exact ⟨Ideal.kerLiftAlg ψ, Ideal.kerLiftAlg_injective ψ,
    fun p ↦ (Ideal.kerLiftAlg_mk ψ p).trans (hψ p)⟩

/-- The first lift: a graded point over `A[X] ⧸ J₁` that reduces to the extension over the origin
of the conjugation family of `u`. -/
private theorem exists_isGraded_one {φ : A →ₐ[R] B} (hφ : Function.Surjective φ)
    (hI : ∀ a, a ∈ I ↔ φ a = 0) {u : WithConv (H →ₐ[R] B)} (hu : u ∈ unipotent B l) :
    ∃ f : H →ₐ[R] A[X] ⧸ jetIdeal I 1, IsGraded I 1 l f ∧
      ∀ h p, f h = Ideal.Quotient.mk _ p →
        mapAlgHom φ p = (extend B l ⟨u, unipotent_le_parabolic hu⟩).ofConv h := by
  let F₀ := (extend B l ⟨u, unipotent_le_parabolic hu⟩).ofConv
  have hF₀ (h : H) (n : ℤ) : F₀ ((conjugationAlgHom l h).coeff n) = _ :=
    ofConv_extend_coeff_conjugationAlgHom _ h n
  obtain ⟨ι, hι, hιmk⟩ := exists_injective_jetIdeal_one (R := R) hI
  obtain ⟨⟨f⟩, hf⟩ := (AlgHom.mem_mrange_mapValue_iff (H := H) hι
      (f := toConv (((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R H)).prod F₀))).mpr
    fun h ↦ by
      obtain ⟨p, hp⟩ := Polynomial.map_surjective (φ : A →+* B) hφ (F₀ h)
      have hp0 : φ (p.coeff 0) = φ (algebraMap R A (Coalgebra.counit h)) := by
        rw [φ.commutes, ← coeff_zero_extend_of_mem_unipotent hu, ← RingHom.coe_coe, ← coeff_map, hp]
      refine ⟨Ideal.Quotient.mk _ (p + C (algebraMap R A (Coalgebra.counit h) - p.coeff 0)),
        (hιmk _).trans (Prod.ext (by simp [Algebra.ofId_apply]) ?_)⟩
      simp [hp0, hp]
  have hfι (h : H) : ι (f h) = (algebraMap R A (Coalgebra.counit h), F₀ h) := by
    simpa [AlgHom.mapValue_apply, Algebra.ofId_apply] using congrArg (fun x ↦ x.ofConv h) hf
  refine ⟨f, ⟨fun h n hn ↦ hι ?_, fun h ↦ hι ?_, fun h n ↦ ?_⟩, fun h p hp ↦ ?_⟩
  · simp [hfι, hF₀, hn.ne, hn]
  · simp [hfι, hF₀, hιmk, ofConv_coeff_zero_conjugationAlgHom_of_mem_unipotent hu]
  · obtain rfl | hn := eq_or_ne n 0
    · refine ⟨algebraMap R A (Coalgebra.counit h), hι ?_⟩
      simp [hfι, hF₀, hιmk, ofConv_coeff_zero_conjugationAlgHom_of_mem_unipotent hu]
    · obtain ⟨a, ha⟩ := hφ (u.ofConv ((conjugationAlgHom l h).coeff n))
      refine ⟨a, hι ?_⟩
      rw [hfι, BialgHom.counit_coeff_conjugationAlgHom, hιmk, hF₀, coeff_monomial_of_ne _ hn.symm]
      simp [hn, ha]
  · exact (congrArg Prod.snd ((hfι h).symm.trans ((congrArg ι hp).trans (hιmk p)))).symm

/-- The tower of graded lifts over the rings `A[X] ⧸ Jⱼ`. -/
private theorem exists_isGraded_tower
    [Algebra.FormallySmooth R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] {φ : A →ₐ[R] B}
    (hφ : Function.Surjective φ) (hI : ∀ a, a ∈ I ↔ φ a = 0) {u : WithConv (H →ₐ[R] B)}
    (hu : u ∈ unipotent B l) :
    ∃ f : ∀ j, H →ₐ[R] A[X] ⧸ jetIdeal I (j + 1), (∀ j, IsGraded I (j + 1) l (f j)) ∧
      (∀ j, (reduce I (j + 1)).comp (f (j + 1)) = f j) ∧
      ∀ j h p, f j h = Ideal.Quotient.mk _ p →
        mapAlgHom φ p = (extend B l ⟨u, unipotent_le_parabolic hu⟩).ofConv h := by
  obtain ⟨f₁, hf₁, hf₁u⟩ := exists_isGraded_one hφ hI hu
  choose next hnext hred using fun (j : ℕ) (f : {f // IsGraded (R := R) I (j + 1) l f}) ↦
    f.property.exists_lift j.succ_ne_zero
  let f (j : ℕ) : {f // IsGraded (R := R) I (j + 1) l f} :=
    Nat.rec ⟨f₁, hf₁⟩ (fun j f ↦ ⟨next j f, hnext j f⟩) j
  have hf (j : ℕ) : (reduce I (j + 1)).comp (f (j + 1)).val = (f j).val := hred j (f j)
  refine ⟨fun j ↦ (f j).val, fun j ↦ (f j).property, hf, fun j ↦ ?_⟩
  induction j with
  | zero => exact hf₁u
  | succ j ih =>
    intro h p hp
    refine ih h p ?_
    rw [← DFunLike.congr_fun (hf j) h, ← reduce_mk (R := R), ← hp, AlgHom.comp_apply]

/-- A compatible family of homomorphisms to the rings `A[X] ⧸ Jⱼ` has a limit over `A⟦X⟧`. -/
private theorem exists_powerSeries_of_tower {f : ∀ j, H →ₐ[R] A[X] ⧸ jetIdeal I (j + 1)}
    (hf : ∀ j, (reduce I (j + 1)).comp (f (j + 1)) = f j) :
    ∃ G : H →ₐ[R] PowerSeries A, ∀ j n, n < j → ∀ h p, f j h = Ideal.Quotient.mk _ p →
      PowerSeries.coeff n (G h) = p.coeff n := by
  let π (j : ℕ) : A[X] ⧸ jetIdeal I (j + 1) →ₐ[R] AdjoinRoot (X ^ j : A[X]) :=
    Ideal.Quotient.liftₐ _ ((AdjoinRoot.mkₐ (X ^ j : A[X])).restrictScalars R) fun p hp ↦ by
      rw [AlgHom.restrictScalars_apply, AdjoinRoot.coe_mkₐ, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff]
      exact fun n hn ↦ (mem_jetIdeal.mp hp).1 n (by omega)
  have hπ (j : ℕ) (p : A[X]) : π j (Ideal.Quotient.mk _ p) = AdjoinRoot.mk _ p := by simp [π]
  obtain ⟨G, hG⟩ := PowerSeries.exists_algHom_forall_jet_comp_eq (fun j ↦ (π j).comp (f j))
    fun j ↦ AlgHom.ext fun h ↦ by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f (j + 1) h)
      simp [← hf j, ← hp, reduce_mk, hπ]
  refine ⟨G, fun j n hn h p hp ↦ PowerSeries.jet_eq_mk_iff.mp ?_ n hn⟩
  simpa [hp, hπ] using DFunLike.congr_fun (hG j) h

/-- The extension over the origin of the conjugation family of a point of `U(l)(B)` lifts to a
point over `A[X]` that kills the functions of negative weight and is the counit on those of weight
zero. -/
private theorem exists_polynomial_lift
    [Algebra.FormallySmooth R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] {φ : A →ₐ[R] B}
    (hφ : Function.Surjective φ) {u : WithConv (H →ₐ[R] B)} (hu : u ∈ unipotent B l) :
    ∃ P : H →ₐ[R] A[X], (∀ h, ∀ n < 0, P ((conjugationAlgHom l h).coeff n) = 0) ∧
      (∀ h, P ((conjugationAlgHom l h).coeff 0) = C (algebraMap R A (Coalgebra.counit h))) ∧
      (mapAlgHom φ).comp P = (extend B l ⟨u, unipotent_le_parabolic hu⟩).ofConv := by
  obtain ⟨f, hf, hfs, hfu⟩ := exists_isGraded_tower (I := RingHom.ker (φ : A →+* B)) hφ
    (fun a ↦ by simp only [RingHom.mem_ker, AlgHom.coe_toRingHom]) hu
  obtain ⟨G, hG⟩ := exists_powerSeries_of_tower hfs
  let c : A[X] →ₐ[R] PowerSeries A := (coeToPowerSeries.algHom (R := A) A).restrictScalars R
  have hc (p : A[X]) : c p = (p : PowerSeries A) := by simp [c, coeToPowerSeries.algHom_apply]
  have hcinj : Function.Injective c := fun p q h ↦ Polynomial.coe_injective A (by rwa [hc, hc] at h)
  -- The limit `G` takes polynomial values on the functions of a fixed weight, hence on all.
  have hneg (h : H) {n : ℤ} (hn : n < 0) : G ((conjugationAlgHom l h).coeff n) = c 0 := by
    ext m
    rw [hG _ m m.lt_succ_self _ 0 (by rw [(hf _).neg h hn, map_zero]), hc, Polynomial.coeff_coe]
  have hzero (h : H) :
      G ((conjugationAlgHom l h).coeff 0) = c (C (algebraMap R A (Coalgebra.counit h))) := by
    ext m
    rw [hG _ m m.lt_succ_self _ _ ((hf _).zero h), hc, Polynomial.coeff_coe]
  have hnat (h : H) (n : ℕ) : G ((conjugationAlgHom l h).coeff n) =
      c (monomial n (PowerSeries.coeff n (G ((conjugationAlgHom l h).coeff n)))) := by
    ext m
    obtain ⟨a, ha⟩ := (hf (m + 1)).nat h n
    obtain rfl | hmn := eq_or_ne m n
    · simp [hc]
    · rw [hG _ m m.lt_succ_self _ _ ha, hc, Polynomial.coeff_coe, coeff_monomial_of_ne _ hmn,
        coeff_monomial_of_ne _ hmn]
  have hrange (h : H) : G h ∈ c.range := by
    rw [← sum_coeff_conjugationAlgHom l h, Finsupp.sum, map_sum]
    refine sum_mem fun n _ ↦ ?_
    obtain hn | hn := lt_or_ge n 0
    · exact ⟨_, (hneg h hn).symm⟩
    · lift n to ℕ using hn
      exact ⟨_, (hnat h n).symm⟩
  obtain ⟨⟨P⟩, hP⟩ := (AlgHom.mem_mrange_mapValue_iff (H := H) hcinj (f := toConv G)).mpr hrange
  have hPG (h : H) : c (P h) = G h := by
    simpa [AlgHom.mapValue_apply] using congrArg (fun x ↦ x.ofConv h) hP
  refine ⟨P, fun h n hn ↦ hcinj ((hPG _).trans (hneg h hn)),
    fun h ↦ hcinj ((hPG _).trans (hzero h)), ?_⟩
  ext h n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f (n + 1) h)
  have hn : (P h).coeff n = p.coeff n := by
    rw [← hG _ n n.lt_succ_self h p hp.symm, ← hPG, hc, Polynomial.coeff_coe]
  rw [← hfu (n + 1) h p hp.symm, AlgHom.comp_apply, coe_mapAlgHom, coeff_map, coeff_map, hn]

/-- **Points of dynamic unipotent subgroups lift along surjections.** Let `G = Spec H` be an affine
group over `R` with a cocharacter `l` such that `U(l)` is formally smooth, for instance a formally
smooth group. Let `φ : A → B` be a surjective homomorphism of commutative `R`-algebras. Every point
of `U(l)(B)` is the image of a point of `U(l)(A)`. The kernel of `φ` need not be nilpotent. -/
theorem exists_mem_unipotent_mapValue_eq (l : H →ₐc[R] LaurentPolynomial R)
    [Algebra.FormallySmooth R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    {φ : A →ₐ[R] B} (hφ : Function.Surjective φ) {u : WithConv (H →ₐ[R] B)}
    (hu : u ∈ unipotent B l) :
    ∃ v ∈ unipotent A l, AlgHom.mapValue φ v = u := by
  obtain ⟨P, hneg, hzero, hP⟩ := exists_polynomial_lift hφ hu
  have hu1 := toConv_aeval_one_comp_extend ⟨u, unipotent_le_parabolic hu⟩
  rw [← hP] at hu1
  let v : WithConv (H →ₐ[R] A) := toConv (((aeval (1 : A)).restrictScalars R).comp P)
  have hv (h : H) : v.ofConv h = (P h).eval 1 := by simp [v, coe_aeval_eq_eval]
  refine ⟨v, mem_unipotent_iff_forall_coeff_conjugationAlgHom.mpr
    ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · rw [hv, hneg h n hn, eval_zero]
  · rw [hv, hzero, eval_C]
  · refine Eq.trans ?_ hu1
    rw [AlgHom.mapValue_apply]
    refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
    simp [v, coe_aeval_eq_eval, eval_map, eval₂_at_one]

/-- If `U(l)` is formally smooth and `A → B` is a surjective homomorphism, then the image of
`U(l)(A)` in `G(B)` is `U(l)(B)`. -/
theorem map_mapValue_unipotent_eq (l : H →ₐc[R] LaurentPolynomial R)
    [Algebra.FormallySmooth R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    {φ : A →ₐ[R] B} (hφ : Function.Surjective φ) :
    (unipotent A l).map (AlgHom.mapValue φ) = unipotent B l :=
  le_antisymm (Subgroup.map_le_iff_le_comap.mpr (unipotent_le_comap φ))
    fun _ hu ↦ exists_mem_unipotent_mapValue_eq l hφ hu

end Graded

end TauCeti.Cocharacter
