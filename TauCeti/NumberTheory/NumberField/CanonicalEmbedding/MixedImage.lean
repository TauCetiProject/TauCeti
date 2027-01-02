/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.Algebra.Module.ZLattice.LeastGauge
import TauCeti.LinearAlgebra.Dimension.Span
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Extraction.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# The mixed image of an `𝓞 K`-module

Let `K` be a number field and `ι` a finite type. An `𝓞 K`-submodule `Λ` of `ι → K` is carried
into `ι → mixedSpace K` by applying the mixed embedding in every coordinate. Its image
`Submodule.mixedImage Λ` is a `ℤ`-submodule of a finite-dimensional real vector space, and it is a
full lattice there, a `ZLattice` in the sense of Mathlib, as soon as `Λ` is finitely generated and
spans `ι → K` over `K`. This is how a finitely generated `𝓞 K`-module of `Kⁿ` becomes a lattice
to which the real geometry of numbers applies: covolumes, successive minima and Minkowski's
theorems for `Λ` are those of `Λ.mixedImage`.

The two hypotheses split, and each is also necessary: the mixed image is discrete exactly when `Λ`
is finitely generated, and it spans over `ℝ` exactly when `Λ` spans over `K`.

## Main definitions

* `Submodule.mixedImage Λ`: the image of `Λ` in `ι → mixedSpace K` under the coordinatewise mixed
  embedding, as a `ℤ`-submodule.
* `Submodule.mixedImageEquiv Λ`: the `ℤ`-linear equivalence `Λ ≃ₗ[ℤ] Λ.mixedImage`.

## Main results

* `NumberField.mixedEmbedding.mem_span_pi_latticeBasis`: the `ℤ`-span of
  `Pi.basis fun _ ↦ latticeBasis K` is the coordinatewise image of `ι → 𝓞 K`.
* `NumberField.mixedEmbedding.mem_span_pi_fractionalIdealLatticeBasis`: the same for products of
  the lattice bases of invertible fractional ideals `J i`, with the coefficients in `J i`.
* `NumberField.mixedEmbedding.finrank_pi`, `NumberField.mixedEmbedding.linearIndependent_pi`:
  `ι → mixedSpace K` has real dimension `[K : ℚ] * #ι`, and tuples independent over `ℚ` have
  coordinatewise mixed embeddings independent over `ℝ`.
* `NumberField.mixedEmbedding.sum_mixedEmbedding_mul_mixedEmbedding`: a `K`-linear form on
  `ι → K`, acting on `ι → mixedSpace K` through its coefficients as `z ↦ ∑ j, l eⱼ * zⱼ`, sends the
  image of `x` to the image of `l x`; `sum_mixedEmbedding_mul_sum_smul`,
  `sum_mixedEmbedding_sum_smul_mul`, and `sum_mixedEmbedding_proj_mul` record that this action
  commutes with finite `ℝ`-linear combinations of embedded vectors, is linear in the form, and reads
  off coordinates on coordinate forms.
* `NumberField.mixedEmbedding.linearIndependent_real_mixedEmbedding_mul`: `K`-linear independence of
  vectors in `ι → K` lifts to `ℝ`-linear independence of their scalar multiples by any family in `K`
  with `ℝ`-linearly independent mixed embeddings.
* `Submodule.mixedEmbedding_mul_mem_mixedImage`: the mixed image is stable under multiplication by
  `𝓞 K`.
* `Submodule.exists_linearIndependent_of_finrank_mul_lt_card`: a set with more than
  `[K : ℚ] * l` vectors of the mixed image independent over `ℝ` contains the images of `l + 1`
  vectors of the module independent over `K`.
* `Submodule.discreteTopology_mixedImage_iff`: the mixed image is discrete exactly when the
  module is finitely generated; the instance form takes `[Module.Finite (𝓞 K) Λ]`.
* `Submodule.span_real_mixedImage_eq_top_iff`: the mixed image spans `ι → mixedSpace K` over `ℝ`
  exactly when the module spans `ι → K` over `K`.
* `Submodule.isZLattice_mixedImage`, `Submodule.isZLattice_mixedImage_iff`: a discrete mixed
  image is a full lattice exactly when the module spans `ι → K` over `K`.
* `Submodule.finrank_span_eq_card_of_isZLattice`: if the mixed image is a full lattice, the `K`-span
  of the module has dimension `#ι`.
* `Submodule.finite_setOf_gauge_le`: if the mixed image is discrete, only finitely many vectors of
  the module have a mixed embedding of bounded gauge with respect to a relatively compact absorbent
  set.
* `Submodule.finrank_mixedImage_le`, `Submodule.summable_norm_mixedEmbedding_rpow`: the mixed image
  has rank at most `[K : ℚ] * #ι`, so for a finitely generated module the norms of its vectors are
  summable to every real power below `-[K : ℚ] * #ι`.

## Implementation notes

For finite generation, the generators of `Λ` have a common integer denominator `y`, so
multiplication by `y` sends the mixed image into the span of the `ℤ`-basis
`Pi.basis fun _ ↦ latticeBasis K` of the image of `(𝓞 K)^ι`, which is discrete. For the spanning
condition, every `c ∈ K` is `a / n` with `a ∈ 𝓞 K` and `n` a nonzero integer, so the image of
`c • x` for `x ∈ Λ` is a real multiple of the image of `a • x ∈ Λ`; hence the real span of the
mixed image contains the image of all of `ι → K`, and in particular the basis above. Conversely,
a nonzero `K`-linear functional `f` vanishing on `Λ` gives the real-linear map
`z ↦ ∑ i, f eᵢ * zᵢ` to `mixedSpace K`, which vanishes on the mixed image but not everywhere;
and a discrete subgroup of a finite-dimensional real space is finitely generated.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Appendix C.2 (the lattice of an `𝓞 K`-module in the Minkowski space).
-/

public section

open Module NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors

variable {K : Type*} [Field K] {ι : Type*}

namespace NumberField.mixedEmbedding

/-- The `ℤ`-span of the basis `Pi.basis fun _ ↦ latticeBasis K` of `ι → mixedSpace K` is the image
of `ι → 𝓞 K` under the mixed embedding applied in every coordinate; the coordinatewise form of
`NumberField.mixedEmbedding.mem_span_latticeBasis`. -/
theorem mem_span_pi_latticeBasis [NumberField K] [Fintype ι] {z : ι → mixedSpace K} :
    z ∈ Submodule.span ℤ (Set.range (Pi.basis fun _ : ι ↦ latticeBasis K)) ↔
      ∃ x : ι → 𝓞 K, (fun i ↦ mixedEmbedding K (x i)) = z := by
  rw [(Pi.basis fun _ : ι ↦ latticeBasis K).mem_span_iff_repr_mem ℤ]
  simp only [Pi.basis_repr, Sigma.forall, ← (latticeBasis K).mem_span_iff_repr_mem ℤ,
    mem_span_latticeBasis, LinearMap.mem_range]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ i ↦ ⟨x i, by simp [← hx]⟩⟩
  choose x hx using h
  exact ⟨x, funext fun i ↦ by simpa using hx i⟩

open scoped Classical in
/-- The `ℤ`-span of the product of the lattice bases of invertible fractional ideals `J i` consists
of the images `(mixedEmbedding K (c i))ᵢ` of the families `c` with `c i ∈ J i`; the coordinatewise
form of `NumberField.mixedEmbedding.mem_span_fractionalIdealLatticeBasis`. -/
theorem mem_span_pi_fractionalIdealLatticeBasis [NumberField K] [Fintype ι]
    {J : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ} (z : ι → mixedSpace K) :
    z ∈ Submodule.span ℤ (Set.range (Pi.basis fun i ↦ fractionalIdealLatticeBasis K (J i))) ↔
      ∃ c : ι → K, (∀ i, c i ∈ (J i : Set K)) ∧ (fun i ↦ mixedEmbedding K (c i)) = z := by
  have hU (i : ι) (x : mixedSpace K) :
      (∀ k, (fractionalIdealLatticeBasis K (J i)).repr x k ∈ Set.range (algebraMap ℤ ℝ)) ↔
        ∃ c ∈ (J i : Set K), mixedEmbedding K c = x := by
    rw [← Basis.mem_span_iff_repr_mem, mem_span_fractionalIdealLatticeBasis]
    simp
  rw [(Pi.basis fun i ↦ fractionalIdealLatticeBasis K (J i)).mem_span_iff_repr_mem ℤ]
  simp only [Pi.basis_repr, Sigma.forall, hU]
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose c hc hcz using h
    exact ⟨c, hc, funext hcz⟩
  · rintro ⟨c, hc, rfl⟩ i
    exact ⟨c i, hc i, rfl⟩

/-- The real dimension of `ι → mixedSpace K` is `[K : ℚ] * #ι`. -/
theorem finrank_pi [NumberField K] [Fintype ι] :
    finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, mixedEmbedding.finrank, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- **Tuples independent over `ℚ` have mixed embeddings independent over `ℝ`.** -/
theorem linearIndependent_pi [NumberField K] [Finite ι] {κ : Type*} {x : κ → ι → K}
    (hx : LinearIndependent ℚ x) :
    LinearIndependent ℝ fun k j ↦ mixedEmbedding K (x k j) := by
  classical
  cases nonempty_fintype ι
  -- In the coordinates of `P`, the mixed embedding of a tuple has the rational coordinates of the
  -- tuple in `Q` (`latticeBasis_repr_apply`), and rational vectors independent over `ℚ` are
  -- independent over `ℝ`.
  set P := Pi.basis fun _ : ι ↦ latticeBasis K
  set Q := Pi.basis fun _ : ι ↦ integralBasis K
  have hQ : LinearIndependent ℚ fun k ↦ Q.equivFun (x k) :=
    hx.map' Q.equivFun.toLinearMap Q.equivFun.ker
  refine LinearIndependent.of_comp P.equivFun.toLinearMap ?_
  convert (linearIndependent_algebraMap_comp_iff (S := ℝ)).2 hQ using 1
  ext k ⟨j, r⟩
  simp [P, Q, latticeBasis_repr_apply]

section Fintype

variable [Fintype ι]

/-- A `K`-linear form on `ι → K` acting through its coefficients on the coordinatewise mixed
embedding of a point is the mixed embedding of its value there. -/
theorem sum_mixedEmbedding_mul_mixedEmbedding (l : (ι → K) →ₗ[K] K) (x : ι → K) :
    ∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * mixedEmbedding K (x j) =
      mixedEmbedding K (l x) := by
  simp_rw [← map_mul, ← map_sum]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [mul_comm]

/-- A `K`-linear form on `ι → K` acting through its coefficients on a finite `ℝ`-linear
combination of coordinatewise mixed embeddings evaluates the form on each summand. -/
theorem sum_mixedEmbedding_mul_sum_smul {α : Type*} (l : (ι → K) →ₗ[K] K) (s : Finset α)
    (c : α → ℝ) (x : α → ι → K) :
    ∑ i, mixedEmbedding K (l (Pi.basisFun K ι i)) * ∑ a ∈ s, c a • mixedEmbedding K (x a i) =
      ∑ a ∈ s, c a • mixedEmbedding K (l (x a)) := by
  simp_rw [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.smul_sum, sum_mixedEmbedding_mul_mixedEmbedding]

/-- The action through coefficients of `K`-linear forms on `ι → mixedSpace K` is linear in the
form. -/
theorem sum_mixedEmbedding_sum_smul_mul {κ : Type*} [Fintype κ] (a : κ → K)
    (l : κ → (ι → K) →ₗ[K] K) (z : ι → mixedSpace K) :
    ∑ j, mixedEmbedding K ((∑ k, a k • l k) (Pi.basisFun K ι j)) * z j =
      ∑ k, mixedEmbedding K (a k) * ∑ j, mixedEmbedding K (l k (Pi.basisFun K ι j)) * z j := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- A coordinate form acting through its coefficients on `ι → mixedSpace K` reads off the
coordinate. -/
theorem sum_mixedEmbedding_proj_mul (j₀ : ι) (z : ι → mixedSpace K) :
    ∑ j, mixedEmbedding K (LinearMap.proj (R := K) (φ := fun _ : ι ↦ K) j₀ (Pi.basisFun K ι j)) *
      z j = z j₀ := by
  classical
  simp [Pi.basisFun_apply, Pi.single_apply]

end Fintype

/-- **Lifting `K`-linear independence to `ℝ`-linear independence of scalar multiples.** If
`v : κ → ι → K` is linearly independent over `K` and `ω : α → K` has `ℝ`-linearly independent
images in `mixedSpace K`, then the coordinatewise mixed embeddings of `ω a • v j` are linearly
independent over `ℝ` in `ι → mixedSpace K`. -/
theorem linearIndependent_real_mixedEmbedding_mul [Finite ι] {α κ : Type*}
    {ω : α → K} (hω : LinearIndependent ℝ fun a ↦ mixedEmbedding K (ω a))
    {v : κ → ι → K} (hv : LinearIndependent K v) :
    LinearIndependent ℝ fun (p : α × κ) i ↦ mixedEmbedding K (ω p.1 * v p.2 i) := by
  classical
  cases nonempty_fintype ι
  -- Choose `K`-linear forms `φ` biorthogonal to `v` and project the relation onto index `j₀`.
  obtain ⟨φ, hφ⟩ := hv.exists_dual_forall_apply_eq_ite
  rw [linearIndependent_iff']
  rintro s c hc ⟨a₀, j₀⟩ hp₀
  have hproj : ∑ p ∈ s, (if j₀ = p.2 then c p • mixedEmbedding K (ω p.1) else 0) = 0 := by
    have hlhs := sum_mixedEmbedding_mul_sum_smul (φ j₀) s c fun p ↦ ω p.1 • v p.2
    have hzero (i : ι) : ∑ p ∈ s, c p • mixedEmbedding K ((ω p.1 • v p.2) i) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc i
    simp only [hzero, mul_zero, Finset.sum_const_zero] at hlhs
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hlhs.symm
    rw [map_smul, smul_eq_mul, hφ]
    split_ifs <;> simp
  -- Reindex the `j₀`-slice over `α` and conclude from the `ℝ`-linear independence of `ω`.
  let s₀ := s.filter fun p ↦ j₀ = p.2
  have hinj : Set.InjOn Prod.fst (s₀ : Set (α × κ)) := fun p₁ hp₁ p₂ hp₂ h ↦
    Prod.ext h ((Finset.mem_filter.1 hp₁).2.symm.trans (Finset.mem_filter.1 hp₂).2)
  have hω_rel : ∑ a ∈ s₀.image Prod.fst, c (a, j₀) • mixedEmbedding K (ω a) = 0 := by
    rw [Finset.sum_image hinj]
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans ((Finset.sum_filter _ _).trans hproj)
    have hp_eq : (p.1, j₀) = p := Prod.ext rfl (Finset.mem_filter.1 hp).2
    rw [hp_eq]
  have ha₀ : a₀ ∈ s₀.image Prod.fst :=
    Finset.mem_image.2 ⟨(a₀, j₀), Finset.mem_filter.2 ⟨hp₀, rfl⟩, rfl⟩
  exact linearIndependent_iff'.1 hω (s₀.image Prod.fst) (fun a ↦ c (a, j₀)) hω_rel a₀ ha₀

end NumberField.mixedEmbedding

namespace Submodule

/-- The **mixed image** of an `𝓞 K`-submodule `Λ` of `ι → K`: its image in `ι → mixedSpace K`
under the mixed embedding applied in every coordinate, as a `ℤ`-submodule. -/
noncomputable def mixedImage (Λ : Submodule (𝓞 K) (ι → K)) :
    Submodule ℤ (ι → mixedSpace K) :=
  (Λ.restrictScalars ℤ).map (LinearMap.piMap fun _ ↦ (mixedEmbedding K).toIntAlgHom.toLinearMap)

@[simp]
theorem mem_mixedImage {Λ : Submodule (𝓞 K) (ι → K)} {y : ι → mixedSpace K} :
    y ∈ Λ.mixedImage ↔ ∃ x ∈ Λ, (fun i ↦ mixedEmbedding K (x i)) = y :=
  Iff.rfl

@[gcongr]
theorem mixedImage_mono {Λ Λ' : Submodule (𝓞 K) (ι → K)} (h : Λ ≤ Λ') :
    Λ.mixedImage ≤ Λ'.mixedImage :=
  fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, h hx, hxy⟩

/-- The mixed image is stable under multiplication by `𝓞 K`, stated on preimages: the mixed
embedding of an integral multiple of a vector of `Λ` lies in `Λ.mixedImage`. -/
theorem mixedEmbedding_mul_mem_mixedImage {Λ : Submodule (𝓞 K) (ι → K)} (a : 𝓞 K) {x : ι → K}
    (hx : x ∈ Λ) : (fun i ↦ mixedEmbedding K ((a : K) * x i)) ∈ Λ.mixedImage :=
  mem_mixedImage.2 ⟨a • x, Λ.smul_mem a hx, by ext1 i; simp [Algebra.smul_def]⟩

variable [NumberField K]

/-- The `ℤ`-linear equivalence between an `𝓞 K`-submodule `Λ` of `ι → K` and its mixed image,
given by the mixed embedding in every coordinate. -/
noncomputable def mixedImageEquiv (Λ : Submodule (𝓞 K) (ι → K)) :
    Λ.restrictScalars ℤ ≃ₗ[ℤ] Λ.mixedImage :=
  equivMapOfInjective _ (Function.Injective.piMap fun _ ↦ mixedEmbedding_injective K) _

@[simp]
theorem coe_mixedImageEquiv_apply (Λ : Submodule (𝓞 K) (ι → K)) (x : Λ.restrictScalars ℤ) :
    (Λ.mixedImageEquiv x : ι → mixedSpace K) = fun i ↦ mixedEmbedding K ((x : ι → K) i) :=
  coe_equivMapOfInjective_apply ..

/-- **Bounded gauge sublevels of `Λ` are finite.** If the mixed image of `Λ` is discrete and `B` is
relatively compact and absorbent, only finitely many vectors of `Λ` have a mixed embedding of gauge
at most `r` with respect to `B`. The set `B` need not be convex. -/
theorem finite_setOf_gauge_le (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    {B : Set (ι → mixedSpace K)} (hB : IsCompact (closure B)) (hBa : Absorbent ℝ B) (r : ℝ) :
    {x : ι → K | x ∈ Λ ∧ gauge B (fun j ↦ mixedEmbedding K (x j)) ≤ r}.Finite :=
  ((ZLattice.finite_setOf_gauge_le Λ.mixedImage hB hBa r).preimage
    (Function.Injective.piMap fun _ ↦ mixedEmbedding_injective K).injOn).subset
      fun x hx ↦ ⟨mem_mixedImage.2 ⟨x, hx.1, rfl⟩, hx.2⟩

/-- If a set contains more than `[K : ℚ] * l` vectors of `Λ.mixedImage` independent over `ℝ`, then
it contains the images of `l + 1` vectors of `Λ` independent over `K`: the preimages span more than
`l` dimensions over `K`. -/
theorem exists_linearIndependent_of_finrank_mul_lt_card {Λ : Submodule (𝓞 K) (ι → K)} {κ : Type*}
    [Fintype κ] {l : ℕ} (hl : finrank ℚ K * l < Fintype.card κ) {v : κ → ι → mixedSpace K}
    (hv : LinearIndependent ℝ v) {s : Set (ι → mixedSpace K)}
    (hvs : ∀ k, v k ∈ Λ.mixedImage ∧ v k ∈ s) :
    ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
      ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ s := by
  choose u huΛ hu using fun k ↦ mem_mixedImage.1 (hvs k).1
  let f : (ι → K) →ₗ[ℚ] ι → mixedSpace K :=
    LinearMap.piMap fun _ ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap
  have huv : f ∘ u = v := funext hu
  have hcard := LinearIndependent.card_le_finrank_mul (K := K) (f := f) (u := u) (huv ▸ hv)
  obtain ⟨x, hx, hxu⟩ := (le_rank_span_iff_exists_linearIndependent (n := l + 1)).1 <| by
    rw [Nat.cast_succ, Cardinal.natCast_add_one_le_iff]
    exact lt_rank_of_lt_finrank (lt_of_mul_lt_mul_left (hl.trans_le hcard) (Nat.zero_le _))
  choose i hi using hxu
  exact ⟨x, hx, fun k ↦ hi k ▸ ⟨huΛ _, (hu _).symm ▸ (hvs _).2⟩⟩

section Finite

variable [Finite ι]

private theorem discreteTopology_mixedImage_of_fg {Λ : Submodule (𝓞 K) (ι → K)} (hΛ : Λ.FG) :
    DiscreteTopology Λ.mixedImage := by
  classical
  cases nonempty_fintype ι
  obtain ⟨s, rfl⟩ := hΛ
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ
    (s.biUnion fun x ↦ Finset.univ.image x)
  -- Multiplication by `y` sends `span (𝓞 K) s` into the vectors with integral coordinates.
  have hint : ∀ x ∈ span (𝓞 K) (s : Set (ι → K)), ∀ i, IsIntegral ℤ (y • x i) := by
    intro x hx
    induction hx using span_induction with
    | mem x hx =>
      exact fun i ↦ hy _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (by simp)⟩)
    | zero => simpa using fun _ ↦ isIntegral_zero
    | add x z _ _ hx hz => simpa [smul_add] using fun i ↦ (hx i).add (hz i)
    | smul a x _ hx =>
      intro i
      have : y • (a • x) i = (a : K) * y • x i := by
        simp [Algebra.smul_def, mul_left_comm]
      rw [this]
      exact (a.isIntegral_coe.tower_top).mul (hx i)
  have hmaps : ∀ z : (span (𝓞 K) (s : Set (ι → K))).mixedImage,
      (y : ℝ) • (z : ι → mixedSpace K) ∈
        span ℤ (Set.range (Pi.basis fun _ : ι ↦ latticeBasis K)) := by
    rintro ⟨_, hz⟩
    obtain ⟨x, hx, rfl⟩ := mem_mixedImage.mp hz
    have : (y : ℝ) • (fun i ↦ mixedEmbedding K (x i)) =
        fun i ↦ mixedEmbedding K (y • x i) := by
      ext1 i
      rw [Pi.smul_apply, map_zsmul, Int.cast_smul_eq_zsmul]
    rw [this]
    exact mem_span_pi_latticeBasis.mpr ⟨fun i ↦ ⟨y • x i, hint x hx i⟩, rfl⟩
  refine DiscreteTopology.of_continuous_injective
    (f := fun z ↦ (⟨_, hmaps z⟩ : span ℤ (Set.range (Pi.basis fun _ : ι ↦ latticeBasis K))))
    (by fun_prop) fun z z' h ↦ ?_
  have hy0' : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy0
  exact Subtype.ext (smul_right_injective _ hy0' (congrArg Subtype.val h))

/-- **The mixed image of an `𝓞 K`-module is discrete exactly when the module is finitely
generated.** -/
theorem discreteTopology_mixedImage_iff {Λ : Submodule (𝓞 K) (ι → K)} :
    DiscreteTopology Λ.mixedImage ↔ Λ.FG := by
  refine ⟨fun _ ↦ ?_, discreteTopology_mixedImage_of_fg⟩
  classical
  cases nonempty_fintype ι
  have hinj : Function.Injective
      (LinearMap.piMap fun _ : ι ↦ (mixedEmbedding K).toIntAlgHom.toLinearMap) :=
    Function.Injective.piMap fun _ ↦ mixedEmbedding_injective K
  exact FG.of_restrictScalars ℤ
    (fg_of_fg_map_injective _ hinj (Module.Finite.iff_fg.mp (inferInstance :
      Module.Finite ℤ Λ.mixedImage)))

/-- The mixed image of a finitely generated `𝓞 K`-module is discrete. -/
instance (Λ : Submodule (𝓞 K) (ι → K)) [Module.Finite (𝓞 K) Λ] :
    DiscreteTopology Λ.mixedImage :=
  discreteTopology_mixedImage_iff.mpr (Module.Finite.iff_fg.mp ‹_›)

private theorem span_real_mixedImage_of_span_eq_top {Λ : Submodule (𝓞 K) (ι → K)}
    (hΛ : span K (Λ : Set (ι → K)) = ⊤) :
    span ℝ (Λ.mixedImage : Set (ι → mixedSpace K)) = ⊤ := by
  classical
  cases nonempty_fintype ι
  set V := span ℝ (Λ.mixedImage : Set (ι → mixedSpace K))
  -- the image of every vector `x` of `ι → K` lies in `V`, as a real multiple of the image of a
  -- vector `m • x ∈ Λ`
  have hall : ∀ x : ι → K, (fun i ↦ mixedEmbedding K (x i)) ∈ V := by
    intro x
    obtain ⟨m, hm0, hm⟩ := exists_zsmul_mem_of_mem_span (hΛ ▸ mem_top : x ∈ span K (Λ : Set _))
    have hmem : (fun i ↦ mixedEmbedding K ((m • x) i)) ∈ V :=
      subset_span (mem_mixedImage.mpr ⟨_, hm, rfl⟩)
    have h : (fun i ↦ mixedEmbedding K (x i)) =
        (m : ℝ)⁻¹ • fun i ↦ mixedEmbedding K ((m • x) i) := by
      ext1 i
      rw [Pi.smul_apply, Pi.smul_apply, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
        inv_smul_smul₀ (Int.cast_ne_zero.mpr hm0)]
    rw [h]
    exact V.smul_mem _ hmem
  refine eq_top_iff.mpr ?_
  rw [← (Pi.basis fun _ : ι ↦ latticeBasis K).span_eq, span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have : Pi.basis (fun _ : ι ↦ latticeBasis K) ⟨i, j⟩ =
      fun i' ↦ mixedEmbedding K (Pi.single (M := fun _ ↦ K) i (integralBasis K j) i') := by
    ext1 i'
    rw [Pi.basis_apply, latticeBasis_apply]
    by_cases h : i' = i
    · subst h; simp
    · simp [h]
  rw [this]
  exact hall _

/-- **The mixed image of an `𝓞 K`-module spans `ι → mixedSpace K` over `ℝ` exactly when the
module spans `ι → K` over `K`.** -/
theorem span_real_mixedImage_eq_top_iff {Λ : Submodule (𝓞 K) (ι → K)} :
    span ℝ (Λ.mixedImage : Set (ι → mixedSpace K)) = ⊤ ↔ span K (Λ : Set (ι → K)) = ⊤ := by
  refine ⟨fun h ↦ ?_, span_real_mixedImage_of_span_eq_top⟩
  classical
  cases nonempty_fintype ι
  by_contra hne
  obtain ⟨f, hf0, hle⟩ :=
    (span K (Λ : Set (ι → K))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  -- The real-linear map `z ↦ ∑ i, f eᵢ * zᵢ` on the mixed side, which reads `f` off the image.
  let F : (ι → mixedSpace K) →ₗ[ℝ] mixedSpace K :=
    ∑ i, LinearMap.mulLeft ℝ (mixedEmbedding K (f (Pi.basisFun K ι i))) ∘ₗ LinearMap.proj i
  have hF (x : ι → K) : F (fun i ↦ mixedEmbedding K (x i)) = mixedEmbedding K (f x) := by
    rw [← sum_mixedEmbedding_mul_mixedEmbedding]
    simp [F]
  have hker : span ℝ (Λ.mixedImage : Set (ι → mixedSpace K)) ≤ LinearMap.ker F := by
    rw [span_le]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_mixedImage.mp hz
    rw [SetLike.mem_coe, LinearMap.mem_ker, hF, hle (subset_span hx), map_zero]
  refine hf0 (LinearMap.ext fun x ↦ ?_)
  have hx : F (fun i ↦ mixedEmbedding K (x i)) = 0 := hker (h ▸ mem_top)
  rw [hF] at hx
  exact (map_eq_zero_iff _ (mixedEmbedding_injective K)).mp hx

end Finite

variable [Fintype ι]

open scoped Classical in
/-- **The mixed image of an `𝓞 K`-module spanning `ι → K` is a full lattice** whenever it is
discrete, in particular when the module is finitely generated
(`Submodule.discreteTopology_mixedImage_iff`). -/
theorem isZLattice_mixedImage {Λ : Submodule (𝓞 K) (ι → K)} [DiscreteTopology Λ.mixedImage]
    (hΛ : span K (Λ : Set (ι → K)) = ⊤) :
    IsZLattice ℝ Λ.mixedImage :=
  ⟨span_real_mixedImage_eq_top_iff.mpr hΛ⟩

open scoped Classical in
/-- A discrete mixed image is a full lattice exactly when the module spans `ι → K` over `K`. -/
theorem isZLattice_mixedImage_iff {Λ : Submodule (𝓞 K) (ι → K)} [DiscreteTopology Λ.mixedImage] :
    IsZLattice ℝ Λ.mixedImage ↔ span K (Λ : Set (ι → K)) = ⊤ :=
  ⟨fun h ↦ span_real_mixedImage_eq_top_iff.mp h.span_top, isZLattice_mixedImage⟩

open scoped Classical in
/-- If the mixed image of an `𝓞 K`-submodule `Λ` of `ι → K` is a full lattice, the `K`-span of `Λ`
has dimension `#ι`. -/
theorem finrank_span_eq_card_of_isZLattice (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] :
    finrank K (span K (Λ : Set (ι → K))) = Fintype.card ι := by
  rw [isZLattice_mixedImage_iff.1 ‹_›, finrank_top, finrank_fintype_fun_eq_card]

/-- The mixed image of an `𝓞 K`-submodule of `ι → K` has rank at most `[K : ℚ] * #ι`. -/
theorem finrank_mixedImage_le (Λ : Submodule (𝓞 K) (ι → K)) :
    finrank ℤ Λ.mixedImage ≤ finrank ℚ K * Fintype.card ι := by
  refine Λ.mixedImageEquiv.finrank_eq.symm.trans_le (Module.finrank_le_of_rank_le ?_)
  calc Module.rank ℤ (Λ.restrictScalars ℤ) ≤ Module.rank ℤ (ι → K) := Submodule.rank_le _
    _ = Module.rank ℚ (ι → K) := (IsFractionRing.rank_right_eq ℤ ℚ (ι → K)).symm
    _ = finrank ℚ (ι → K) := (Module.finrank_eq_rank ℚ (ι → K)).symm
    _ = (finrank ℚ K * Fintype.card ι : ℕ) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

open scoped Classical in
/-- **Power sums over a finitely generated `𝓞 K`-module of vectors converge.** For a finitely
generated `𝓞 K`-submodule `Λ` of `ι → K` and `r < -[K : ℚ] * #ι`, the series `∑_{x ∈ Λ} ‖σ x‖ ^ r`
converges, where `σ x ∈ (ℝ^{r₁} × ℂ^{r₂})^ι` is the coordinatewise mixed embedding of `x`. -/
theorem summable_norm_mixedEmbedding_rpow (Λ : Submodule (𝓞 K) (ι → K)) [Module.Finite (𝓞 K) Λ]
    {r : ℝ} (hr : r < -(finrank ℚ K * Fintype.card ι : ℕ)) :
    Summable fun x : Λ ↦ ‖fun i ↦ mixedEmbedding K ((x : ι → K) i)‖ ^ r := by
  have h := ZLattice.summable_norm_rpow Λ.mixedImage r
    (hr.trans_le (neg_le_neg_iff.2 (by exact_mod_cast finrank_mixedImage_le Λ)))
  refine (Λ.mixedImageEquiv.toEquiv.summable_iff.2 h).congr fun x ↦ ?_
  rw [Function.comp_apply, LinearEquiv.coe_toEquiv, ← Submodule.norm_coe, coe_mixedImageEquiv_apply]

end Submodule
