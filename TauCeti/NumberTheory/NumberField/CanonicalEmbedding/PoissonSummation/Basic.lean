/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult

/-!
# Poisson summation on the mixed space of a number field

The mixed space `mixedSpace K = ℝ^r₁ × ℂ^r₂` of a number field `K` carries Mathlib's product sup
norm, so it is not an inner product space and Poisson summation for a lattice in a Euclidean
space does not apply to it as it stands. This file fixes the Euclidean structure on it once:

`mixedInner K x y = ∑_{w real} x_w y_w + ∑_{w complex} Re (x_w * conj y_w)`,

in which a complex coordinate counts once. It is the inner product of Mathlib's Euclidean model
`NumberField.mixedEmbedding.euclidean.mixedSpace K`, carried to the mixed space by the continuous
linear equivalence `euclidean.toMixed` (`mixedInner_toMixed`). That equivalence also carries
`volume` to `volume` (Mathlib's `euclidean.volumePreserving_toMixed`), so every Euclidean notion
can be read on the mixed space:

* the Fourier transform `mixedFourier K f w = ∫ x, 𝐞 (-mixedInner K x w) • f x`, with Mathlib's
  additive character `Real.fourierChar`, Mathlib's sign convention and the measure `volume`, is
  Mathlib's `𝓕` read through `euclidean.toMixed` (`mixedFourier_toMixed`);
* the dual `mixedDual K L` of a `ℤ`-submodule `L` of the mixed space, the points pairing
  integrally with every point of `L` under `mixedInner`, is the dual lattice `ZLattice.dual` of
  the pulled-back lattice (`comap_mixedDual`). Hence the dual of a full lattice is a full
  lattice, the dual of the dual is the lattice, and the covolume of the dual is the inverse
  covolume.

Poisson summation for a full lattice of a Euclidean space (`SchwartzMap.tsum_eq_tsum_dual_fourier`)
then reads, for a full lattice `L` of the mixed space, a Schwartz function `f` and `v` in the mixed
space (`tsum_eq_tsum_mixedDual_mixedFourier`),

`∑' ℓ : L, f (v + ℓ) = (covolume L)⁻¹ * ∑' m : L^∨, mixedFourier K f m * exp (2πi ⟨v, m⟩)`,

where `L^∨ = mixedDual K L` and `⟨v, m⟩ = mixedInner K v m`. Its instance at the lattice
`σ(I) = mixedEmbedding.idealLattice K I` of a fractional ideal `I` is the form of Poisson summation
behind the theta transformation of Hecke's proof of the functional equation of the Dedekind zeta
function (`tsum_idealLattice_eq_tsum_mixedDual_mixedFourier`); the covolume of `σ(I)` is
evaluated by Mathlib's `NumberField.mixedEmbedding.covolume_idealLattice`.

The Euclidean pairing rather than the trace form is used because the trace form is not positive
at a complex place (`Tr (i * i) = -2` over `ℚ(i)`), so it carries no Gaussian.

## Main definitions

* `TauCeti.NumberField.mixedEmbedding.mixedInner`: the Euclidean pairing of the mixed space.
* `TauCeti.NumberField.mixedEmbedding.mixedInnerBilin`: the same pairing as a bilinear form.
* `TauCeti.NumberField.mixedEmbedding.mixedFourier`: the Fourier transform of the mixed space.
* `TauCeti.NumberField.mixedEmbedding.mixedDual`: the dual of a `ℤ`-submodule of the mixed space.

## Main statements

* `TauCeti.NumberField.mixedEmbedding.mixedInner_def`: the coordinate formula for `mixedInner`.
* `TauCeti.NumberField.mixedEmbedding.mixedInner_eq_sum_stdBasis_repr`: `mixedInner` is the
  standard dot product in the coordinates of `NumberField.mixedEmbedding.stdBasis K`.
* `TauCeti.NumberField.mixedEmbedding.mixedInner_toMixed`: `euclidean.toMixed` carries the inner
  product to `mixedInner`.
* `TauCeti.NumberField.mixedEmbedding.finrank_mul_rpow_le_mixedInner_self`: the
  arithmetic–geometric mean inequality `[K : ℚ] (N(x)² / 4 ^ r₂) ^ (1 / [K : ℚ]) ≤ mixedInner K x x`
  between the squared Euclidean length and the norm `N(x) = mixedEmbedding.norm x`.
* `TauCeti.NumberField.mixedEmbedding.eq_of_forall_mixedInner_eq`: a point of the mixed space is
  determined by its pairings against a basis.
* `TauCeti.NumberField.mixedEmbedding.mixedFourier_toMixed`: `mixedFourier` is Mathlib's `𝓕` in
  the Euclidean model.
* `TauCeti.NumberField.mixedEmbedding.mixedDual_map_mulLeft`: scaling a lattice by a point with
  nonzero real coordinates scales its dual by the inverse point.
* `TauCeti.NumberField.mixedEmbedding.mixedDual_mixedDual`,
  `TauCeti.NumberField.mixedEmbedding.covolume_mixedDual`: biduality of a discrete lattice and the
  covolume of the dual of a full lattice.
* `TauCeti.NumberField.mixedEmbedding.tsum_eq_tsum_mixedDual_mixedFourier`: Poisson summation
  over a full lattice of the mixed space.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §3.
* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Lemma 16.3 (p. 78, proof
  pp. 78–79); not peer reviewed. The proof uses the arithmetic–geometric mean inequality
  `finrank_mul_rpow_le_mixedInner_self`, with each complex coordinate split into two equal terms.
-/

public section

open Complex MeasureTheory NumberField NumberField.mixedEmbedding
open LinearMap (BilinForm)
open scoped Real RealInnerProductSpace SchwartzMap FourierTransform nonZeroDivisors

namespace TauCeti.NumberField.mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

/-! ### The Euclidean pairing -/

open scoped Classical in
/-- The Euclidean pairing of the mixed space,
`∑_{w real} x_w y_w + ∑_{w complex} Re (x_w * conj y_w)`, in which a complex coordinate counts
once. It is the inner product of Mathlib's Euclidean model of the mixed space
(`mixedInner_toMixed`). -/
noncomputable def mixedInner (x y : mixedSpace K) : ℝ :=
  ∑ w : {w : InfinitePlace K // w.IsReal}, x.1 w * y.1 w +
    ∑ w : {w : InfinitePlace K // w.IsComplex}, (x.2 w * (starRingEnd ℂ) (y.2 w)).re

open scoped Classical in
/-- The coordinate formula for the Euclidean pairing: the sum of the products of the real
coordinates plus the sum of the real parts `Re (x_w * conj y_w)` over the complex coordinates. -/
theorem mixedInner_def (x y : mixedSpace K) :
    mixedInner K x y = ∑ w : {w : InfinitePlace K // w.IsReal}, x.1 w * y.1 w +
      ∑ w : {w : InfinitePlace K // w.IsComplex}, (x.2 w * (starRingEnd ℂ) (y.2 w)).re := by
  rw [mixedInner]

open scoped Classical in
/-- In the coordinates of `NumberField.mixedEmbedding.stdBasis K`, the Euclidean pairing
`mixedInner` is the standard dot product. -/
theorem mixedInner_eq_sum_stdBasis_repr (x y : mixedSpace K) :
    mixedInner K x y = ∑ c : index K, (stdBasis K).repr x c * (stdBasis K).repr y c := by
  rw [mixedInner_def, Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fin.sum_univ_two, stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_fst,
    stdBasis_apply_isComplex_snd, stdBasis_apply_isComplex_snd, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The Euclidean pairing is symmetric. -/
theorem mixedInner_comm (x y : mixedSpace K) : mixedInner K x y = mixedInner K y x := by
  simp only [mixedInner, mul_comm (x.1 _), Complex.mul_re, Complex.conj_re, Complex.conj_im]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplication by a point with real coordinates, `mixedSpaceOfRealSpace r`, is symmetric for
the Euclidean pairing: its coordinates are fixed by complex conjugation. -/
theorem mixedInner_mixedSpaceOfRealSpace_mul (r : realSpace K) (x y : mixedSpace K) :
    mixedInner K (mixedSpaceOfRealSpace r * x) y =
      mixedInner K x (mixedSpaceOfRealSpace r * y) := by
  simp only [mixedInner, mixedSpaceOfRealSpace_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    map_mul, Complex.conj_ofReal]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf

open NumberField.InfinitePlace in
/-- The squared Euclidean length is the sum of the squared absolute values at the infinite
places, each complex place counted once. -/
theorem mixedInner_self_eq_sum (x : mixedSpace K) :
    mixedInner K x x = ∑ w, normAtPlace w x ^ 2 := by
  classical
  rw [mixedInner_def,
    ← Equiv.sum_comp (Equiv.subtypeEquivRight (fun _ ↦ not_isReal_iff_isComplex)),
    ← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K ↦ w.IsReal)]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    rw [normAtPlace_apply_of_isReal w.prop, Real.norm_eq_abs, sq_abs]
    ring
  · apply Finset.sum_congr rfl
    intro w _
    rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp w.prop)]
    simp only [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    -- The subtype equivalence preserves the place; subtype eta identifies its complex coordinate.
    rfl

open scoped Classical in
open NumberField.InfinitePlace in
/-- The squared sup norm is at most the Euclidean squared length, since the sup norm
is the maximum of the absolute values at the infinite places. -/
theorem norm_sq_le_mixedInner_self (x : mixedSpace K) : ‖x‖ ^ 2 ≤ mixedInner K x x := by
  classical
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w ↦ normAtPlace w x)
  rw [norm_eq_sup'_normAtPlace, hw, mixedInner_self_eq_sum]
  exact Finset.single_le_sum (fun v _ ↦ sq_nonneg (normAtPlace v x)) (Finset.mem_univ w)

open scoped Classical in
/-- The squared Euclidean length of a mixed-space vector is nonnegative. -/
theorem mixedInner_self_nonneg (x : mixedSpace K) : 0 ≤ mixedInner K x x :=
  (sq_nonneg ‖x‖).trans (norm_sq_le_mixedInner_self K x)

open scoped Classical in
/-- A nonzero mixed-space vector has positive squared Euclidean length. -/
theorem mixedInner_self_pos {x : mixedSpace K} (hx : x ≠ 0) : 0 < mixedInner K x x :=
  (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (norm_sq_le_mixedInner_self K x)

variable {K} in
open NumberField.InfinitePlace in
/-- Nonzero vectors of a discrete lattice have uniformly positive squared Euclidean length
in the mixed embedding. The assertion also applies to the zero lattice. -/
theorem exists_pos_le_mixedInner (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] :
    ∃ δ > 0, ∀ x : L, x ≠ 0 → δ ≤ mixedInner K x x := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L)) 0 (by simp)
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun x hx ↦ ?_⟩
  have hεx : ε ≤ ‖x‖ := le_of_not_gt fun h ↦ hx <| by
    have := hball (by simpa using h)
    simpa using this
  rw [← Submodule.norm_coe] at hεx
  exact (pow_le_pow_left₀ hε.le hεx 2).trans (norm_sq_le_mixedInner_self K x)

open NumberField.InfinitePlace in
/-- **The arithmetic–geometric mean inequality on the mixed space**: the squared Euclidean length
of `x` is at least `[K : ℚ] (N(x)² / 4 ^ r₂) ^ (1 / [K : ℚ])`, where `N(x) = mixedEmbedding.norm x`
and `r₂` is the number of complex places. Splitting the term `|z|²` of each complex coordinate `z`
into two halves `|z|² / 2` writes the squared length as a sum of `[K : ℚ]` terms whose product is
`N(x)² / 4 ^ r₂`, and the inequality is the arithmetic–geometric mean inequality for them. -/
theorem finrank_mul_rpow_le_mixedInner_self (x : mixedSpace K) :
    Module.finrank ℚ K * (mixedEmbedding.norm x ^ 2 / 4 ^ nrComplexPlaces K) ^
      (Module.finrank ℚ K : ℝ)⁻¹ ≤ mixedInner K x x := by
  have hn : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ w : InfinitePlace K, (mult w : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast sum_mult_eq
  -- weights `mult w` and values `normAtPlace w x ^ 2 / mult w`
  have hmean := Real.geom_mean_le_arith_mean Finset.univ (fun w ↦ (mult w : ℝ))
    (fun w ↦ normAtPlace w x ^ 2 / mult w) (fun _ _ ↦ Nat.cast_nonneg _) (hsum ▸ hn)
    (fun _ _ ↦ by positivity)
  have hprod : ∏ w, (normAtPlace w x ^ 2 / mult w) ^ (mult w : ℝ) =
      mixedEmbedding.norm x ^ 2 / 4 ^ nrComplexPlaces K := by
    simp_rw [Real.rpow_natCast, div_pow, Finset.prod_div_distrib, prod_mult_pow_mult K ℝ,
      mixedEmbedding.norm_apply, ← Finset.prod_pow, ← pow_mul, mul_comm 2]
  have harith : ∑ w, (mult w : ℝ) * (normAtPlace w x ^ 2 / mult w) = mixedInner K x x := by
    rw [mixedInner_self_eq_sum]
    exact Finset.sum_congr rfl fun w _ ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr mult_ne_zero)
  rw [hprod, harith, hsum] at hmean
  rwa [mul_comm, ← le_div_iff₀ hn]

open scoped Classical in
/-- **The Euclidean model carries `mixedInner`**: Mathlib's continuous linear equivalence
`euclidean.toMixed` carries the inner product of `euclidean.mixedSpace K` to `mixedInner`. -/
@[simp]
theorem mixedInner_toMixed (x y : euclidean.mixedSpace K) :
    mixedInner K (euclidean.toMixed K x) (euclidean.toMixed K y) = ⟪x, y⟫ := by
  -- `euclidean.toMixed` only forgets the `WithLp` wrappers of the Euclidean model.
  have h (z : euclidean.mixedSpace K) :
      euclidean.toMixed K z = ((WithLp.ofLp z).1.ofLp, (WithLp.ofLp z).2.ofLp) := rfl
  simp only [mixedInner, h, WithLp.prod_inner_apply, PiLp.inner_apply, real_inner_eq_re_inner ℂ,
    RCLike.inner_apply, conj_trivial, RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

open scoped Classical in
/-- The Euclidean pairing `mixedInner` as a bilinear form: the inner product of Mathlib's
Euclidean model of the mixed space, read through `euclidean.toMixed`. -/
noncomputable def mixedInnerBilin : mixedSpace K →ₗ[ℝ] mixedSpace K →ₗ[ℝ] ℝ :=
  (innerₗ (euclidean.mixedSpace K)).compl₁₂ (euclidean.toMixed K).symm.toLinearMap
    (euclidean.toMixed K).symm.toLinearMap

@[simp]
theorem mixedInnerBilin_apply (x y : mixedSpace K) :
    mixedInnerBilin K x y = mixedInner K x y := by
  classical
  obtain ⟨x, rfl⟩ := (euclidean.toMixed K).surjective x
  obtain ⟨y, rfl⟩ := (euclidean.toMixed K).surjective y
  simp [mixedInnerBilin]

/-- The Euclidean pairing of the mixed space is negated with its second argument. -/
@[simp]
theorem mixedInner_neg_right (x y : mixedSpace K) :
    mixedInner K x (-y) = -mixedInner K x y := by
  rw [← mixedInnerBilin_apply, map_neg, mixedInnerBilin_apply]

/-- Two points of the mixed space with the same Euclidean pairing against every vector of a basis
are equal. -/
theorem eq_of_forall_mixedInner_eq {ι : Type*} (b : Module.Basis ι ℝ (mixedSpace K))
    {u v : mixedSpace K} (h : ∀ i, mixedInner K (b i) u = mixedInner K (b i) v) : u = v := by
  classical
  have hf : (mixedInnerBilin K).flip (u - v) = 0 :=
    b.ext fun i ↦ by simp [map_sub, h]
  have h0 : mixedInner K (u - v) (u - v) = 0 := by
    rw [← mixedInnerBilin_apply, ← LinearMap.flip_apply, hf, LinearMap.zero_apply]
  obtain ⟨z, hz⟩ := (euclidean.toMixed K).surjective (u - v)
  rw [← hz, mixedInner_toMixed, inner_self_eq_zero] at h0
  rw [← sub_eq_zero, ← hz, h0, map_zero]

/-! ### The Fourier transform -/

open scoped Classical in
/-- **The Fourier transform of the mixed space**,
`mixedFourier K f w = ∫ x, 𝐞 (-mixedInner K x w) • f x`, taken with Mathlib's additive character
`Real.fourierChar`, the Euclidean pairing `mixedInner` and the measure `volume`. It is Mathlib's
`𝓕` in the Euclidean model (`mixedFourier_toMixed`). -/
noncomputable def mixedFourier (f : mixedSpace K → ℂ) : mixedSpace K → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar volume (mixedInnerBilin K) f

open scoped Classical in
theorem mixedFourier_apply (f : mixedSpace K → ℂ) (w : mixedSpace K) :
    mixedFourier K f w = ∫ x, 𝐞 (-mixedInner K x w) • f x := by
  simp [mixedFourier, VectorFourier.fourierIntegral]

open scoped Classical in
/-- **The Fourier transform transports along the change of model**: read through
`euclidean.toMixed`, which carries `mixedInner` to the inner product (`mixedInner_toMixed`) and
`volume` to `volume` (`euclidean.volumePreserving_toMixed`), `mixedFourier` is Mathlib's `𝓕`. -/
theorem mixedFourier_toMixed (f : mixedSpace K → ℂ) (y : euclidean.mixedSpace K) :
    mixedFourier K f (euclidean.toMixed K y) = 𝓕 (fun x ↦ f (euclidean.toMixed K x)) y := by
  rw [mixedFourier_apply, Real.fourier_eq,
    ← (euclidean.volumePreserving_toMixed K).integral_comp
      (euclidean.toMixed K).toHomeomorph.measurableEmbedding]
  simp

/-! ### The dual of a lattice -/

open scoped Classical in
/-- The dual of a `ℤ`-submodule `L` of the mixed space for the Euclidean pairing: the points `y`
with `mixedInner K x y ∈ ℤ` for every `x ∈ L` (`mem_mixedDual`). It is Mathlib's
`BilinForm.dualSubmodule` of `mixedInnerBilin`, and the dual lattice `ZLattice.dual` read on the
mixed space (`comap_mixedDual`). -/
noncomputable def mixedDual (L : Submodule ℤ (mixedSpace K)) : Submodule ℤ (mixedSpace K) :=
  BilinForm.dualSubmodule (mixedInnerBilin K) L

variable {K} in
@[simp]
theorem mem_mixedDual {L : Submodule ℤ (mixedSpace K)} {y : mixedSpace K} :
    y ∈ mixedDual K L ↔ ∀ x ∈ L, ∃ n : ℤ, mixedInner K x y = n := by
  simp only [mixedDual, BilinForm.mem_dualSubmodule, Submodule.mem_one, mixedInnerBilin_apply,
    algebraMap_int_eq, eq_intCast, eq_comm, mixedInner_comm K y]

open scoped Classical in
/-- **The dual on the mixed space is the Euclidean dual lattice**: pulled back along
`euclidean.toMixed`, the dual `mixedDual K L` is the dual lattice of the pulled-back lattice. -/
theorem comap_mixedDual (L : Submodule ℤ (mixedSpace K)) :
    ZLattice.comap ℝ (mixedDual K L) (euclidean.toMixed K).toLinearMap =
      ZLattice.dual (ZLattice.comap ℝ L (euclidean.toMixed K).toLinearMap) := by
  ext y
  simp only [ZLattice.mem_comap, ZLattice.mem_dual, mem_mixedDual, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h _ hx
    exact ⟨n, by rw [← mixedInner_toMixed, mixedInner_comm, hn]⟩
  · obtain ⟨x, rfl⟩ := (euclidean.toMixed K).surjective x
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by rw [mixedInner_toMixed, real_inner_comm, hn]⟩

open scoped Classical in
/-- The dual on the mixed space is the image of the Euclidean dual lattice of the pulled-back
lattice under `euclidean.toMixed`. -/
theorem mixedDual_eq_comap (L : Submodule ℤ (mixedSpace K)) :
    mixedDual K L = ZLattice.comap ℝ
      (ZLattice.dual (ZLattice.comap ℝ L (euclidean.toMixed K).toLinearMap))
      (euclidean.toMixed K).symm.toLinearMap := by
  rw [← comap_mixedDual, ZLattice.comap_comp]
  ext
  simp

open scoped Classical in
instance (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (mixedDual K L) := by
  rw [mixedDual_eq_comap]
  infer_instance

open scoped Classical in
instance (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (mixedDual K L) where
  span_top := by
    rw [mixedDual_eq_comap]
    exact IsZLattice.span_top

open scoped Classical in
/-- **The dual of a scaled lattice**: multiplying a `ℤ`-submodule `L` of the mixed space by a point
`u` with nonzero real coordinates multiplies its dual by `u⁻¹`, as multiplication by `u` is
symmetric for the Euclidean pairing (`mixedInner_mixedSpaceOfRealSpace_mul`). -/
theorem mixedDual_map_mulLeft (L : Submodule ℤ (mixedSpace K)) {u : realSpace K}
    (hu : ∀ w, u w ≠ 0) :
    mixedDual K (L.map (LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace u))) =
      (mixedDual K L).map (LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace u⁻¹)) := by
  have h1 : mixedSpaceOfRealSpace u⁻¹ * mixedSpaceOfRealSpace u = 1 := by
    ext w <;> simp [mixedSpaceOfRealSpace_apply, hu]
  have hid (n : ℤ) : RingHom.id ℝ (algebraMap ℤ ℝ n) ∈ (1 : Submodule ℤ ℝ) :=
    Submodule.mem_one.2 ⟨n, rfl⟩
  let e : mixedSpace K ≃ₗ[ℤ] mixedSpace K :=
    .ofLinearMap (.mulLeft ℤ (mixedSpaceOfRealSpace u)) (.mulLeft ℤ (mixedSpaceOfRealSpace u⁻¹))
      (by rw [← LinearMap.mulLeft_mul, mul_comm, h1, LinearMap.mulLeft_one])
      (by rw [← LinearMap.mulLeft_mul, h1, LinearMap.mulLeft_one])
  simp only [mixedDual, ← LinearMap.dualSubmodule_eq_bilinFormDualSubmodule _ hid]
  rw [LinearMap.dualSubmodule_map (mixedInnerBilin K) hid _
    (g := .mulLeft ℤ (mixedSpaceOfRealSpace u)) fun w v ↦ by
      simp [mixedInner_mixedSpaceOfRealSpace_mul]]
  simpa only [e, LinearEquiv.symm_ofLinearMap, LinearEquiv.toLinearMap_ofLinearMap] using
    Submodule.comap_equiv_eq_map_symm e _

open scoped Classical in
/-- **Biduality**: the dual of the dual of a discrete lattice of the mixed space is the lattice. -/
@[simp]
theorem mixedDual_mixedDual (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] :
    mixedDual K (mixedDual K L) = L := by
  rw [mixedDual_eq_comap, comap_mixedDual, ZLattice.dual_dual, ZLattice.comap_comp]
  ext
  simp

open scoped Classical in
/-- The covolume of the dual of a full lattice of the mixed space is the inverse covolume. -/
@[simp]
theorem covolume_mixedDual (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] : ZLattice.covolume (mixedDual K L) = (ZLattice.covolume L)⁻¹ := by
  have he := euclidean.volumePreserving_toMixed K
  rw [← ZLattice.covolume_comap _ _ _ he, comap_mixedDual, ZLattice.covolume_dual,
    ZLattice.covolume_comap _ _ _ he]

/-! ### Poisson summation -/

open scoped Classical in
/-- **Poisson summation over a full lattice of the mixed space**: for a Schwartz function `f` and
`v` in the mixed space,
`∑' ℓ : L, f (v + ℓ) = (covolume L)⁻¹ * ∑' m : L^∨, mixedFourier K f m * exp (2πi ⟨v, m⟩)`,
with `L^∨ = mixedDual K L` and `⟨v, m⟩ = mixedInner K v m`.
It is `SchwartzMap.tsum_eq_tsum_dual_fourier` in Mathlib's Euclidean model, read back through
`mixedFourier_toMixed` and `euclidean.volumePreserving_toMixed`. -/
theorem tsum_eq_tsum_mixedDual_mixedFourier (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] (f : 𝓢(mixedSpace K, ℂ)) (v : mixedSpace K) :
    ∑' ℓ : L, f (v + ℓ) = (ZLattice.covolume L : ℂ)⁻¹ *
      ∑' m : mixedDual K L,
        mixedFourier K f m * cexp (2 * π * I * mixedInner K v m) := by
  let e := euclidean.toMixed K
  let L' := ZLattice.comap ℝ L e.toLinearMap
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  -- `e` identifies `L'` with `L`, and the dual of `L'` with `mixedDual K L`.
  let eL : L' ≃ L := e.toEquiv.subtypeEquiv fun x ↦ ZLattice.mem_comap ℝ L e.toLinearMap
  let eD : ZLattice.dual L' ≃ mixedDual K L :=
    e.toEquiv.subtypeEquiv fun m ↦ by
      rw [← comap_mixedDual]
      exact ZLattice.mem_comap ℝ _ e.toLinearMap
  have hcov : ZLattice.covolume L' = ZLattice.covolume L :=
    ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K)
  have h := SchwartzMap.tsum_eq_tsum_dual_fourier g L' (e.symm v)
  rw [hcov] at h
  rw [← eL.tsum_eq, ← eD.tsum_eq]
  convert h using 3 with ℓ m
  · simp [eL, g, e, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv]
  · ext m
    simp only [eD, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [mixedFourier_toMixed, ← mixedInner_toMixed, e.apply_symm_apply]
    simp [g, e, Function.comp_def]

open scoped Classical in
/-- **Poisson summation over an ideal lattice**: the lattice `σ(I)` of a fractional ideal `I` in
the mixed space, at `v = 0`. Its covolume `ZLattice.covolume (idealLattice K I)` is
`N(I) * 2 ^ (-r₂) * √|d_K|` by Mathlib's `NumberField.mixedEmbedding.covolume_idealLattice`. -/
theorem tsum_idealLattice_eq_tsum_mixedDual_mixedFourier (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (f : 𝓢(mixedSpace K, ℂ)) :
    ∑' x : idealLattice K I, f x = (ZLattice.covolume (idealLattice K I) : ℂ)⁻¹ *
      ∑' m : mixedDual K (idealLattice K I), mixedFourier K f m := by
  simpa [← mixedInnerBilin_apply] using tsum_eq_tsum_mixedDual_mixedFourier K (idealLattice K I) f 0

end TauCeti.NumberField.mixedEmbedding
