/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.FormalImmersion
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Etale.Field
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Examples of formal immersions, and of morphisms which are not

Neither condition in the cotangent criterion for formal immersions can be dropped, and rigidity
fails for morphisms which are not formal immersions.

* The `n`-th power map of the affine line over a field `K` is a formal immersion at a rational point
  `a` if and only if `n a ^ (n - 1) ≠ 0` in `K`. So `t ↦ t ^ 2` is not a formal immersion at the
  origin, although it induces an isomorphism of residue fields there, and it is one at `1` if the
  characteristic of `K` is not `2`.
* In characteristic `p` the map `t ↦ t ^ p` is not a formal immersion at any point. Over `𝔽_p` this
  is the Frobenius, which is injective on points.
* `Spec L ⟶ Spec K` is étale and is not a formal immersion if `L / K` is a nontrivial finite
  separable extension of fields, for instance `𝔽_{ℓ ^ 2} / 𝔽_ℓ`, because the residue fields differ.
* The sections `t = r` and `t = -r` of the affine line over a local ring, where `r` is in the
  maximal ideal, have the same closed point and the same image under `t ↦ t ^ 2`. They are different
  if `r ≠ -r`, for instance for `r = 3` over `ℤ_(3)`.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

/-- The `n`-th power map `t ↦ t ^ n` of the affine line over a field is not a formal immersion at
any point at which the derivative `n t ^ (n - 1)` vanishes. -/
theorem not_isFormalImmersionAt_expand {K : Type u} [Field K] (n : ℕ) (x : Spec (.of K[X]))
    (hx : (n : K[X]) * X ^ (n - 1) ∈ x.asIdeal) :
    ¬ (Spec.map (CommRingCat.ofHom (expand K n : K[X] →+* K[X]))).IsFormalImmersionAt x := by
  intro h
  -- By rigidity the tangent vectors `t ↦ ξ + c ε` at `x`, for `c : κ(x)`, would all be equal.
  have := x.isPrime
  let κ := x.asIdeal.ResidueField
  let ξ : κ := algebraMap K[X] κ X
  let s (c : κ) : K[X] →ₐ[K] DualNumber κ := aeval (TrivSqZeroExt.inl ξ + TrivSqZeroExt.inr c)
  have hξ : (n : κ) * ξ ^ (n - 1) = 0 := by
    simpa only [map_mul, map_pow, map_natCast] using Ideal.algebraMap_residueField_eq_zero.mpr hx
  have hfst (c : κ) (p : K[X]) : (s c p).fst = algebraMap K[X] κ p := by
    have : (TrivSqZeroExt.fstHom K κ κ).comp (s c) = IsScalarTower.toAlgHom K K[X] κ :=
      Polynomial.algHom_ext (by simp [s, ξ])
    exact congr($this p)
  have hpt (c : κ) : Spec.map (CommRingCat.ofHom (s c : K[X] →+* DualNumber κ))
      (closedPoint (DualNumber κ)) = x := by
    refine PrimeSpectrum.ext (Ideal.ext fun p ↦ ?_)
    -- The prime of the left-hand side is by definition the preimage of the maximal ideal.
    change s c p ∈ maximalIdeal (DualNumber κ) ↔ _
    rw [TrivSqZeroExt.mem_maximalIdeal_iff, hfst, mem_maximalIdeal, mem_nonunits_iff,
      isUnit_iff_ne_zero, not_not, Ideal.algebraMap_residueField_eq_zero]
  have heq := h.hom_ext (hpt 1) (hpt 0) <| by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine Polynomial.ringHom_ext (fun a ↦ by simp [s]) (TrivSqZeroExt.ext ?_ ?_)
    · simp [s]
    · simp [s, TrivSqZeroExt.snd_pow, hξ]
  simpa [s] using congr(TrivSqZeroExt.snd ($(Spec.map_injective heq).hom X))

/-- The `n`-th power map `t ↦ t ^ n` of the affine line over a field is a formal immersion at the
rational point `a` if and only if its derivative `n a ^ (n - 1)` at `a` is not zero. -/
theorem isFormalImmersionAt_expand_iff {K : Type u} [Field K] (n : ℕ) (a : K)
    (x : Spec (.of K[X])) (hx : x.asIdeal = Ideal.span {X - C a}) :
    (Spec.map (CommRingCat.ofHom (expand K n : K[X] →+* K[X]))).IsFormalImmersionAt x ↔
      (n : K) * a ^ (n - 1) ≠ 0 := by
  refine ⟨fun h hn ↦ not_isFormalImmersionAt_expand n x ?_ h, fun hn ↦ ?_⟩
  · rw [hx, Ideal.mem_span_singleton, dvd_iff_isRoot]
    simpa using hn
  refine Scheme.Hom.isFormalImmersionAt_specMap_of_forall_exists_sub_mem_sq _ x fun p ↦ ?_
  -- Modulo `(t - a) ^ 2`, both `p` and `t ^ n` are equal to their first Taylor polynomials at `a`.
  have hmod (q : K[X]) :
      (X - C a) ^ 2 ∣ q - (C (q.eval a) + C (q.derivative.eval a) * (X - C a)) := by
    rw [← modByMonic_X_sub_C_sq]
    exact (dvd_sub_comm).mp (dvd_modByMonic_sub q _)
  set c : K := p.derivative.eval a / (n * a ^ (n - 1))
  have hcn : c * (n * a ^ (n - 1)) = p.derivative.eval a := div_mul_cancel₀ _ hn
  refine ⟨C (p.eval a) + C c * (X - C (a ^ n)), ?_⟩
  rw [hx, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  convert! dvd_sub (hmod p) ((hmod (X ^ n)).mul_left (C c)) using 1
  simp [← hcn, derivative_X_pow]
  ring

/-- The map `t ↦ t ^ 2` is not a formal immersion at the origin of the affine line. -/
example (K : Type u) [Field K] (x : Spec (.of K[X])) (hx : x.asIdeal = Ideal.span {X}) :
    ¬ (Spec.map (CommRingCat.ofHom (expand K 2 : K[X] →+* K[X]))).IsFormalImmersionAt x := by
  rw [isFormalImmersionAt_expand_iff 2 0 x (by simpa using hx)]
  simp

/-- The map `t ↦ t ^ 2` is a formal immersion at the point `1` of the affine line if the
characteristic is not `2`. -/
example (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) (x : Spec (.of K[X]))
    (hx : x.asIdeal = Ideal.span {X - 1}) :
    (Spec.map (CommRingCat.ofHom (expand K 2 : K[X] →+* K[X]))).IsFormalImmersionAt x := by
  rw [isFormalImmersionAt_expand_iff 2 1 x (by simpa using hx)]
  simpa using h2

/-- In characteristic `p` the map `t ↦ t ^ p` of the affine line, which over `𝔽_p` is the Frobenius,
is not a formal immersion at any point. -/
theorem not_isFormalImmersionAt_expand_char {K : Type u} [Field K] (p : ℕ) [CharP K p]
    (x : Spec (.of K[X])) :
    ¬ (Spec.map (CommRingCat.ofHom (expand K p : K[X] →+* K[X]))).IsFormalImmersionAt x :=
  not_isFormalImmersionAt_expand p x (by simp)

/-- For a nontrivial finite separable extension `L / K` of fields, for instance `𝔽_{ℓ ^ 2} / 𝔽_ℓ`,
the morphism `Spec L ⟶ Spec K` is étale and is not a formal immersion at its unique point. -/
theorem etale_and_not_isFormalImmersionAt_of_isSeparable {K L : Type u} [Field K] [Field L]
    [Algebra K L] [Algebra.IsSeparable K L] (h : 1 < Module.finrank K L) (x : Spec (.of L)) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧
      ¬ (Spec.map (CommRingCat.ofHom (algebraMap K L))).IsFormalImmersionAt x := by
  have : FiniteDimensional K L := .of_finrank_pos (zero_lt_one.trans h)
  refine ⟨?_, fun hx ↦ h.ne' ?_⟩
  · have : Algebra.FormallyEtale K L := .of_isSeparable K L
    have : Algebra.Etale K L :=
      ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr this
  · have hsurj := ((algebraMap K L).isIso_SpecMap_residueFieldMap_iff_surjective x).mp
      hx.isIso_residueFieldMap
    exact Module.finrank_of_bijective_algebraMap ⟨(algebraMap K L).injective, hsurj⟩

/-- **Rigidity needs a formal immersion.** Let `r` be an element of the maximal ideal of a local
ring `R` with `r ≠ -r`, for instance `r = 3` in `ℤ_(3)`. The sections `t = r` and `t = -r` of the
affine line over `R` have the same closed point and the same image under `t ↦ t ^ 2`, but they are
different. -/
theorem sections_ne_of_comp_expand_two_eq {R : Type u} [CommRing R] [IsLocalRing R] {r : R}
    (hr : r ∈ maximalIdeal R) (hr' : r ≠ -r) :
    let s (t : R) := Spec.map (CommRingCat.ofHom (aeval (R := R) t : R[X] →+* R))
    s r (closedPoint R) = s (-r) (closedPoint R) ∧
      s r ≫ Spec.map (CommRingCat.ofHom (expand R 2 : R[X] →+* R[X])) =
        s (-r) ≫ Spec.map (CommRingCat.ofHom (expand R 2 : R[X] →+* R[X])) ∧
      s r ≠ s (-r) := by
  intro s
  have hpt {t : R} (ht : t ∈ maximalIdeal R) (p : R[X]) :
      p ∈ (s t (closedPoint R)).asIdeal ↔ p.coeff 0 ∈ maximalIdeal R := by
    -- The prime on the left-hand side is by definition the preimage of the maximal ideal.
    change aeval t p ∈ maximalIdeal R ↔ _
    have h0 : aeval t p - p.coeff 0 ∈ maximalIdeal R := by
      rw [← p.divX_mul_X_add]
      simpa using Ideal.mul_mem_left _ _ ht
    exact ⟨fun h ↦ by simpa using sub_mem h h0, fun h ↦ by simpa using add_mem h0 h⟩
  refine ⟨?_, ?_, fun h ↦ hr' ?_⟩
  · exact PrimeSpectrum.ext (Ideal.ext fun p ↦ (hpt hr p).trans (hpt (neg_mem hr) p).symm)
  · rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  · simpa using congr($(Spec.map_injective h).hom X)

end TauCeti.AlgebraicGeometry
