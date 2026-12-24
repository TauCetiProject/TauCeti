/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.FlatLocallySplit
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate
import TauCeti.LinearAlgebra.QuadraticForm.LocalRing
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.RepresentationTheory.Spin.Polarization.Split.Nondegenerate
import TauCeti.RingTheory.Etale.QuadraticRoot
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Nondegenerate quadratic forms of even rank are split étale locally

Let `R` be a commutative ring and `q` a nondegenerate quadratic form on `R^{2n}`, in the sense that
the determinant of its polar form is a unit (`QuadraticForm.IsDiscrNondegenerate`). Over a
faithfully flat étale `R`-algebra, `q` becomes isometric to the standard split form
`q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` (`TauCeti.QuadraticForm.splitForm`). Nothing is assumed about
`2`. Conversely, a form which is split over a faithfully flat algebra is nondegenerate, since the
discriminant of the split form is a unit and faithfully flat maps reflect units.

The statements are for forms on `R^{2n}`, where `q` has a base change with no assumption on `2`
(`QuadraticForm.baseChangeForm`). They apply to a form on a free module of rank `2n` through its
coordinates in a basis, since nondegeneracy is invariant under isometry
(`QuadraticMap.Equivalent.isDiscrNondegenerate_iff`).

The proof has three steps.

* Over the local ring at a prime `p`, `q` is an orthogonal sum of binary forms `a x² + x y + c y²`
  with `1 - 4 a c` a unit (`QuadraticForm.exists_equivalent_pi_binaryQuadraticForm_of_isLocalRing`).
  Such a decomposition is given by `n` pairs of vectors and finitely many equations between their
  values, so it exists over a localization `R[1/s]` with `s ∉ p`. Finitely many of these cover the
  spectrum, and their product is a faithfully flat étale algebra `S`.
* Over a faithfully flat étale `S`-algebra `T`, each polynomial `X² + X + a c` has a unit root `r`
  (`TauCeti.exists_faithfullyFlat_etale_forall_isUnit_root_X_sq_add_C_mul_X_add_C`).
* If `e, f` is the basis of the plane `a x² + x y + c y²`, then `r e + a f` and `c e + r f` are
  isotropic, and their polar value `-r (1 - 4 a c)` is a unit. So `q` has `n` orthogonal hyperbolic
  pairs over `T`, and it is split (`QuadraticMap.IsHyperbolicFamily.equivalent_splitEvenForm`).

## Main results

* `QuadraticForm.IsDiscrNondegenerate.exists_faithfullyFlat_etale_equivalent_splitForm`: a
  nondegenerate form of even rank is split over a faithfully flat étale algebra.
* `QuadraticForm.isFlatLocallySplit_iff_isDiscrNondegenerate`: a form of even rank is split over
  some faithfully flat algebra exactly when it is nondegenerate. So the Dickson invariant
  `TauCeti.QuadraticOrthogonal.dicksonMap` and the group scheme
  `TauCeti.QuadraticOrthogonal.dicksonKernelGroupScheme` of `SO(q)` are defined for every
  nondegenerate form of rank `2n ≥ 2`.
* `QuadraticForm.IsFlatLocallySplit.of_coefficientMatrix_map`: a form whose coefficients are the
  images of those of a flat-locally split form is flat-locally split.
* `QuadraticForm.isFlatLocallySplit_iff_isUnit_discrim`: the case of binary forms.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Lemma C.2.1 (p. 309).
-/

public section

open Module QuadraticMap TauCeti
open TauCeti.QuadraticForm (splitForm)

namespace QuadraticForm

universe u

/-- A family of mutually orthogonal pairs `(e i, f i)` of vectors such that
`polar Q (e i) (f i) = 1` and `1 - 4 Q(e i) Q(f i)` is a unit. On the span of `e i` and
`f i` the form is `Q(e i) x² + x y + Q(f i) y²`, of unit discriminant. -/
private structure IsBinaryFamily {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (Q : QuadraticForm A M) (e f : ι → M) : Prop where
  polar_left_right : ∀ i, polar Q (e i) (f i) = 1
  isUnit_one_sub : ∀ i, IsUnit (1 - 4 * (Q (e i) * Q (f i)))
  polar_left_left : Pairwise fun i j ↦ polar Q (e i) (e j) = 0
  polar_left_right_of_ne : Pairwise fun i j ↦ polar Q (e i) (f j) = 0
  polar_right_right : Pairwise fun i j ↦ polar Q (f i) (f j) = 0

namespace IsBinaryFamily

/-- **A binary family with unit roots gives a hyperbolic family.** If `r` is a unit with
`r² + r + a c = 0`, the vectors `r e + a f` and `c e + r f` are isotropic for the form
`a x² + x y + c y²`, and their polar value is the unit `-r (1 - 4 a c)`. -/
private theorem exists_isHyperbolicFamily {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {Q : QuadraticForm A M} {e f : ι → M} (h : IsBinaryFamily Q e f) {r : ι → A}
    (hr : ∀ i, IsUnit (r i) ∧ r i ^ 2 + r i + Q (e i) * Q (f i) = 0) :
    ∃ e' f' : ι → M, IsHyperbolicFamily Q e' f' := by
  have hu (i : ι) : IsUnit (-(r i * (1 - 4 * (Q (e i) * Q (f i))))) :=
    ((hr i).1.mul (h.isUnit_one_sub i)).neg
  choose v hv using fun i ↦ (hu i).exists_right_inv
  have hfe : Pairwise fun i j ↦ polar Q (f i) (e j) = 0 := fun i j hij ↦
    (polar_comm _ _ _).trans (h.polar_left_right_of_ne hij.symm)
  refine ⟨fun i ↦ r i • e i + Q (e i) • f i, fun i ↦ v i • (Q (f i) • e i + r i • f i),
    ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
      polar_smul_right, h.polar_left_right]
    simp only [smul_eq_mul]
    linear_combination Q (e i) * (hr i).2
  · rw [QuadraticMap.map_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.map_smul, polar_smul_left, polar_smul_right, h.polar_left_right]
    simp only [smul_eq_mul]
    linear_combination v i * v i * Q (f i) * (hr i).2
  · simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, polar_self,
      polar_comm Q (f i) (e i), h.polar_left_right, smul_eq_mul]
    linear_combination hv i + v i * (hr i).2
  all_goals
    simp [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right,
      h.polar_left_left hij, h.polar_left_right_of_ne hij, hfe hij, h.polar_right_right hij]

variable {R : Type u} [CommRing R] {m : ℕ} {q : QuadraticForm R (Fin m → R)} {ι : Type*}

/-- The image of a binary family under a map of `R`-algebras is a binary family. -/
private theorem map {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    {e f : ι → Fin m → A} (h : IsBinaryFamily (baseChangeForm q A) e f) (φ : A →ₐ[R] B) :
    IsBinaryFamily (baseChangeForm q B) (fun i ↦ φ ∘ e i) (fun i ↦ φ ∘ f i) where
  polar_left_right i := by
    rw [polar_baseChangeForm_algHom_comp, h.polar_left_right, map_one]
  isUnit_one_sub i := by
    rw [baseChangeForm_algHom_comp, baseChangeForm_algHom_comp]
    simpa only [map_sub, map_one, map_mul, map_ofNat] using (h.isUnit_one_sub i).map φ
  polar_left_left i j hij :=
    (polar_baseChangeForm_algHom_comp q φ _ _).trans <|
      (congrArg φ (h.polar_left_left hij)).trans (map_zero φ)
  polar_left_right_of_ne i j hij :=
    (polar_baseChangeForm_algHom_comp q φ _ _).trans <|
      (congrArg φ (h.polar_left_right_of_ne hij)).trans (map_zero φ)
  polar_right_right i j hij :=
    (polar_baseChangeForm_algHom_comp q φ _ _).trans <|
      (congrArg φ (h.polar_right_right hij)).trans (map_zero φ)

/-- A family over a product of algebras is binary if its components are. -/
private theorem pi {κ : Type*} {A : κ → Type*} [∀ k, CommRing (A k)] [∀ k, Algebra R (A k)]
    {e f : ι → Fin m → ∀ k, A k}
    (h : ∀ k, IsBinaryFamily (baseChangeForm q (A k)) (fun i ↦ Pi.evalAlgHom R A k ∘ e i)
      (fun i ↦ Pi.evalAlgHom R A k ∘ f i)) :
    IsBinaryFamily (baseChangeForm q (∀ k, A k)) e f where
  polar_left_right i := funext fun k ↦ by
    have := (h k).polar_left_right i
    rwa [polar_baseChangeForm_algHom_comp] at this
  isUnit_one_sub i := Pi.isUnit_iff.mpr fun k ↦ by
    have := (h k).isUnit_one_sub i
    rwa [baseChangeForm_algHom_comp, baseChangeForm_algHom_comp] at this
  polar_left_left i j hij := funext fun k ↦
    (polar_baseChangeForm_algHom_comp q (Pi.evalAlgHom R A k) _ _).symm.trans
      ((h k).polar_left_left hij)
  polar_left_right_of_ne i j hij := funext fun k ↦
    (polar_baseChangeForm_algHom_comp q (Pi.evalAlgHom R A k) _ _).symm.trans
      ((h k).polar_left_right_of_ne hij)
  polar_right_right i j hij := funext fun k ↦
    (polar_baseChangeForm_algHom_comp q (Pi.evalAlgHom R A k) _ _).symm.trans
      ((h k).polar_right_right hij)

end IsBinaryFamily

/-- Over a local ring, a nondegenerate form of rank `2n` has a full binary family, by its
decomposition into binary forms. -/
private theorem exists_isBinaryFamily_of_isLocalRing {A W : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup W] [Module A W] {q : QuadraticForm A W} (hq : q.IsDiscrNondegenerate) {n : ℕ}
    (hn : finrank A W = 2 * n) : ∃ e f : Fin n → W, IsBinaryFamily q e f := by
  obtain ⟨a, c, hac, ⟨φ⟩⟩ := exists_equivalent_pi_binaryQuadraticForm_of_isLocalRing hq hn
  set Q := QuadraticMap.pi fun i ↦ binaryQuadraticForm A (a i) (c i)
  have hpol (x y : Fin n → Fin 2 → A) : polar q (φ.symm x) (φ.symm y) = polar Q x y := by
    simp only [polar, ← map_add, φ.symm.map_app]
  refine ⟨fun i ↦ φ.symm (Pi.single i (Pi.single 0 1)),
    fun i ↦ φ.symm (Pi.single i (Pi.single 1 1)),
    ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · simp [hpol, Q, polar_pi_single_left, polar_binaryQuadraticForm, -Ring.polar_pi]
  · simpa [φ.symm.map_app, Q, QuadraticMap.pi_apply_single, mul_assoc, -QuadraticMap.pi_apply]
      using hac i
  all_goals simp [hpol, Q, polar_pi_single_left, hij, -Ring.polar_pi]

variable {R : Type u} [CommRing R] {n : ℕ} {q : QuadraticForm R (Fin (2 * n) → R)}

/-- A nondegenerate form of rank `2n` has, near a prime `p`, vectors `E i`, `F i` with coordinates
in `R` which form a binary family up to the scalar `d` and to the annihilator of `t`, where `d` and
`t` lie outside `p`. -/
private theorem exists_binary_vectors (hq : q.IsDiscrNondegenerate) (p : Ideal R) [p.IsPrime] :
    ∃ d ∉ p, ∃ t ∉ p, ∃ E F : Fin n → Fin (2 * n) → R,
      (∀ i, d ^ 4 - 4 * (q (E i) * q (F i)) ∉ p) ∧
      (∀ i, t * (polar q (E i) (F i) - d * d) = 0) ∧
      ∀ i j, i ≠ j → t * polar q (E i) (E j) = 0 ∧ t * polar q (E i) (F j) = 0 ∧
        t * polar q (F i) (F j) = 0 := by
  obtain ⟨A, _, _, _⟩ : ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A),
    IsLocalization.AtPrime A p := ⟨Localization.AtPrime p, _, _, inferInstance⟩
  have := IsLocalization.AtPrime.isLocalRing A p
  obtain ⟨e, f, h⟩ := exists_isBinaryFamily_of_isLocalRing (n := n) (hq.baseChangeForm A) (by simp)
  -- Clear the denominators of the family: `E = d e` and `F = d f` have coordinates in `R`.
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite p.primeCompl
    (Sum.elim (fun x : Fin n × Fin (2 * n) ↦ e x.1 x.2) fun x : Fin n × Fin (2 * n) ↦ f x.1 x.2)
  choose E hE using fun i k ↦ hd (Sum.inl (i, k))
  choose F hF using fun i k ↦ hd (Sum.inr (i, k))
  have hE' (i : Fin n) : algebraMap R A ∘ E i = algebraMap R A d • e i :=
    funext fun k ↦ (hE i k).trans (Algebra.smul_def _ _)
  have hF' (i : Fin n) : algebraMap R A ∘ F i = algebraMap R A d • f i :=
    funext fun k ↦ (hF i k).trans (Algebra.smul_def _ _)
  -- The relations between the polar values hold after multiplication by some `t ∉ p`.
  obtain ⟨t, htp, ht⟩ := TauCeti.IsLocalization.exists_mem_forall_mul_eq_zero (S := A) p.primeCompl
    (z := Sum.elim (fun i ↦ polar q (E i) (F i) - (d : R) * d)
      fun x : {x : Fin n × Fin n // x.1 ≠ x.2} × Fin 3 ↦
        ![polar q (E x.1.val.1) (E x.1.val.2), polar q (E x.1.val.1) (F x.1.val.2),
          polar q (F x.1.val.1) (F x.1.val.2)] x.2) <| by
    rintro (i | ⟨⟨⟨i, j⟩, hij⟩, k⟩)
    · simp only [Sum.elim_inl, map_sub, map_mul, ← polar_baseChangeForm_algebraMap_comp, hE', hF',
        polar_smul_left, polar_smul_right, h.polar_left_right, smul_eq_mul, mul_one, sub_self]
    · fin_cases k <;> simp [← polar_baseChangeForm_algebraMap_comp, hE', hF',
        h.polar_left_left hij, h.polar_left_right_of_ne hij, h.polar_right_right hij]
  refine ⟨d, d.property, t, htp, E, F, fun i ↦ ?_, fun i ↦ ht (.inl i), fun i j hij ↦
    ⟨ht (.inr ⟨⟨(i, j), hij⟩, 0⟩), ht (.inr ⟨⟨(i, j), hij⟩, 1⟩), ht (.inr ⟨⟨(i, j), hij⟩, 2⟩)⟩⟩
  -- Up to units, `d ^ 4 - 4 q(E i) q(F i)` is the discriminant of the `i`-th binary form.
  refine (IsLocalization.AtPrime.isUnit_to_map_iff A p _).mp ?_
  have hδ : algebraMap R A (d ^ 4 - 4 * (q (E i) * q (F i))) = algebraMap R A d ^ 4 *
      (1 - 4 * (baseChangeForm q A (e i) * baseChangeForm q A (f i))) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, ← baseChangeForm_algebraMap_comp q A, hE',
      hF', QuadraticMap.map_smul, smul_eq_mul]
    ring
  rw [hδ]
  exact ((IsLocalization.map_units A d).pow 4).mul (h.isUnit_one_sub i)

/-- A nondegenerate form of rank `2n` has a full binary family over some basic open neighbourhood of
each prime. -/
private theorem exists_isBinaryFamily_localizationAway (hq : q.IsDiscrNondegenerate) (p : Ideal R)
    [p.IsPrime] : ∃ s ∉ p, ∃ e f : Fin n → Fin (2 * n) → Localization.Away s,
      IsBinaryFamily (baseChangeForm q (Localization.Away s)) e f := by
  obtain ⟨d, hdp, t, htp, E, F, hδ, hEF, hne⟩ := exists_binary_vectors hq p
  let δ (i : Fin n) : R := d ^ 4 - 4 * (q (E i) * q (F i))
  refine ⟨d * t * ∏ i, δ i, p.primeCompl.mul_mem (p.primeCompl.mul_mem hdp htp)
    (p.primeCompl.prod_mem fun i _ ↦ hδ i), ?_⟩
  generalize hs : d * t * ∏ i, δ i = s
  suffices h : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away s S],
      ∃ e f : Fin n → Fin (2 * n) → S, IsBinaryFamily (baseChangeForm q S) e f from h _
  intro S _ _ _
  have hunit {x : R} (hx : x ∣ s) : IsUnit (algebraMap R S x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit s)
  obtain ⟨c, hc⟩ := (hunit (x := d) ⟨t * ∏ i, δ i, by rw [← hs, mul_assoc]⟩).exists_right_inv
  have ht {x : R} (hx : t * x = 0) : algebraMap R S x = 0 :=
    (hunit (x := t) ⟨d * ∏ i, δ i, by rw [← hs]; ring⟩).mul_right_eq_zero.mp
      (by rw [← map_mul, hx, map_zero])
  refine ⟨fun i ↦ c • (algebraMap R S ∘ E i), fun i ↦ c • (algebraMap R S ∘ F i),
    ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · have := ht (hEF i)
    simp only [map_sub, map_mul] at this
    rw [polar_smul_left, polar_smul_right, polar_baseChangeForm_algebraMap_comp]
    simp only [smul_eq_mul]
    linear_combination c * c * this + (1 + c * algebraMap R S d) * hc
  · have hδS : 1 - 4 * (baseChangeForm q S (c • (algebraMap R S ∘ E i)) *
        baseChangeForm q S (c • (algebraMap R S ∘ F i))) = c ^ 4 * algebraMap R S (δ i) := by
      simp only [δ, QuadraticMap.map_smul, baseChangeForm_algebraMap_comp, smul_eq_mul, map_sub,
        map_mul, map_pow, map_ofNat]
      linear_combination -(1 + c * algebraMap R S d + (c * algebraMap R S d) ^ 2 +
        (c * algebraMap R S d) ^ 3) * hc
    rw [hδS]
    exact ((IsUnit.of_mul_eq_one_right _ hc).pow 4).mul
      (hunit (hs ▸ (Finset.dvd_prod_of_mem δ (Finset.mem_univ i)).mul_left _))
  · simp only [polar_smul_left, polar_smul_right, polar_baseChangeForm_algebraMap_comp,
      ht (hne i j hij).1, smul_zero]
  · simp only [polar_smul_left, polar_smul_right, polar_baseChangeForm_algebraMap_comp,
      ht (hne i j hij).2.1, smul_zero]
  · simp only [polar_smul_left, polar_smul_right, polar_baseChangeForm_algebraMap_comp,
      ht (hne i j hij).2.2, smul_zero]

/-- A nondegenerate form of rank `2n` has a full binary family over a finite product of principal
localizations covering the spectrum. -/
private theorem exists_faithfullyFlat_etale_isBinaryFamily (hq : q.IsDiscrNondegenerate) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Algebra.Etale R S), ∃ e f : Fin n → Fin (2 * n) → S,
        IsBinaryFamily (baseChangeForm q S) e f := by
  -- The elements `s` of `R` such that there is a family over `R[1/s]` generate the unit ideal.
  have hP : Ideal.span {s : R | ∃ e f : Fin n → Fin (2 * n) → Localization.Away s,
      IsBinaryFamily (baseChangeForm q (Localization.Away s)) e f} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hm.isPrime
    obtain ⟨s, hsm, hs⟩ := exists_isBinaryFamily_localizationAway hq m
    exact hsm (hle (Ideal.subset_span hs))
  obtain ⟨t, htP, ht⟩ := (Ideal.span_eq_top_iff_finite _).mp hP
  choose e f h using fun s : t ↦ htP s.property
  let S := ∀ s : t, Localization.Away (s : R)
  have : Module.FaithfullyFlat R S := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    exact RingHom.FaithfullyFlat.pi_algebraMap_localizationAway _ (by simpa using ht)
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i k s ↦ e s i k, fun i k s ↦ f s i k, .pi h⟩

/-- **Nondegenerate quadratic forms of even rank are split étale locally.** If `q` is a
nondegenerate quadratic form on `R^{2n}`, there is a faithfully flat étale `R`-algebra `T` over
which `q` is isometric to the standard split form `Σ_{i < n} x_i x_{2n-1-i}`. Nothing is assumed
about `2`. -/
theorem IsDiscrNondegenerate.exists_faithfullyFlat_etale_equivalent_splitForm
    (hq : q.IsDiscrNondegenerate) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Module.FaithfullyFlat R T)
      (_ : Algebra.Etale R T), (q.baseChangeForm T).Equivalent (splitForm T (2 * n)) := by
  obtain ⟨S, _, _, _, _, e, f, h⟩ := exists_faithfullyFlat_etale_isBinaryFamily hq
  obtain ⟨T, _, _, _, _, r, hr⟩ :=
    exists_faithfullyFlat_etale_forall_isUnit_root_X_sq_add_C_mul_X_add_C
    (b := fun _ : Fin n ↦ (1 : S))
    (c := fun i ↦ q.baseChangeForm S (e i) * q.baseChangeForm S (f i))
    fun i ↦ by rw [one_pow]; exact h.isUnit_one_sub i
  let _ : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e', f', h'⟩ := (h.map (IsScalarTower.toAlgHom R S T)).exists_isHyperbolicFamily (r := r)
    fun i ↦ ⟨(hr i).1, by
      rw [baseChangeForm_algHom_comp, baseChangeForm_algHom_comp]
      simpa only [map_one, one_mul, map_mul, IsScalarTower.coe_toAlgHom'] using (hr i).2⟩
  refine ⟨T, inferInstance, inferInstance, .trans R S T, .comp R S T, ?_⟩
  obtain _ | _ := subsingleton_or_nontrivial T
  · exact ⟨⟨.refl T _, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · exact (h'.equivalent_splitEvenForm (n := n) (by simp)).trans ⟨(splitFormIsometryEquiv T n).symm⟩

/-- **A nondegenerate quadratic form on `R^{2n}` is flat-locally split.** By
`QuadraticForm.IsDiscrNondegenerate.exists_faithfullyFlat_etale_equivalent_splitForm`, the
faithfully flat algebra which splits it can be taken étale. -/
theorem IsDiscrNondegenerate.isFlatLocallySplit (hq : q.IsDiscrNondegenerate) :
    IsFlatLocallySplit q := by
  obtain ⟨T, _, _, _, _, h⟩ := hq.exists_faithfullyFlat_etale_equivalent_splitForm
  obtain ⟨P, hP⟩ := exists_isSplitting_iff_equivalent.mpr h
  exact hP.isFlatLocallySplit

/-- **The flat-locally split forms on `R^{2n}` are the nondegenerate ones.** -/
theorem isFlatLocallySplit_iff_isDiscrNondegenerate :
    IsFlatLocallySplit q ↔ q.IsDiscrNondegenerate := by
  refine ⟨fun h ↦ ?_, fun hq ↦ hq.isFlatLocallySplit⟩
  obtain ⟨T, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp h
  exact .of_baseChangeForm T <| (isDiscrNondegenerate_splitForm_two_mul T n).of_equivalent
    (exists_isSplitting_iff_equivalent.mp ⟨P, hP⟩).symm

/-- **Being flat-locally split passes to a form with the same coefficients** over any `R`-algebra
`S`, in any universe: if the coefficients of `q` map to those of `q'` and `q` is flat-locally split,
so is `q'`. -/
theorem IsFlatLocallySplit.of_coefficientMatrix_map {S : Type*} [CommRing S] [Algebra R S]
    {q' : QuadraticForm S (Fin (2 * n) → S)} (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) : IsFlatLocallySplit q' := by
  rw [eq_baseChangeForm_of_coefficientMatrix_map h]
  exact ((isFlatLocallySplit_iff_isDiscrNondegenerate.mp hq).baseChangeForm S).isFlatLocallySplit

/-- **A binary form is flat-locally split exactly when its discriminant is a unit**: the form
`a x² + b x y + c y²` splits over a faithfully flat algebra if and only if `b² - 4 a c` is a unit.
No coefficient need be a unit. -/
theorem isFlatLocallySplit_iff_isUnit_discrim {q : QuadraticForm R (Fin (2 * 1) → R)} :
    IsFlatLocallySplit q ↔ IsUnit (discrim (q (Pi.single 0 1))
      (polar q (Pi.single 0 1) (Pi.single 1 1)) (q (Pi.single 1 1))) := by
  rw [isFlatLocallySplit_iff_isDiscrNondegenerate,
    isDiscrNondegenerate_iff_of_even (Pi.basisFun R (Fin (2 * 1))) (by simp), ← IsUnit.neg_iff]
  -- `Fin (2 * 1)` reduces to `Fin 2`.
  exact iff_of_eq (congrArg IsUnit (by
    rw [neg_eq_iff_eq_neg]; simpa using polarDiscr_fin_two q (Pi.basisFun R (Fin 2))))

end QuadraticForm
