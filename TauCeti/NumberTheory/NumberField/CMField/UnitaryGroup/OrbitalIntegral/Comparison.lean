/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Charpoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.FrameClass.Signed
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrbitalIntegral.Splitting
import TauCeti.Algebra.Group.Conj
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.FrameClass.Centralizer
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Landherr

/-!
# Comparison of orbital integrals for spaces with different signs

Let `E` be a CM field and `P` an irreducible polynomial over `E` all of whose complex roots lie on
the unit circle. For a hermitian space `V` with an adelic frame of signs `s` and a function `k ⊗ φ`
on the adelic unitary group `G(s)`, with `k` measurable of enough decay and `φ` measurable and
bounded with compact support, the terms of the automorphic kernel at the rational points with
characteristic polynomial `P` have the integral `J_P(k ⊗ φ)` over `Γ_V \ G(s)`. This file shows that
`J_P(k ⊗ φ)` depends on the signs only through integrals over `G_∞(s)`: up to the number of
rearrangements of the roots that fix `s`, it is the sum over the orders `σ` of the roots of the
integrals of `k (h⁻¹ t_σ h)`, times a number `c` that is the same for all spaces and all signs
(`TauCeti.FramedHermitianSpace.exists_card_mul_integral_partialKernel_eq`). Here `t_σ ∈ G_∞(s)` is
the diagonal matrix of the roots in the order `σ`.

The number `c` is a sum of finite orbital integrals. For one class it is computed in a space of
signs `(1, …, 1)`, whose rational points are discrete in the finite adelic group. The classes with
given signs correspond to the classes with signs `1` when the number of infinite places is even, by
`TauCeti.FrameClass.exists_perm_image_signedClasses_eq`, and matching points have conjugate finite
components and centralisers. By Landherr's theorem every class with the signs of `V` comes from a
rational point of `V`; this is where the roots of unity in `E` are used.

## Main results

* `TauCeti.FramedHermitianSpace.exists_orbitalIntegral_eq_integral_mul`: the orbital integrals at
  matching points have the same finite factor.
* `TauCeti.FramedHermitianSpace.exists_frameClass_eq_of_mem_signedClasses`: classes with the signs
  of a space come from the space.
* `TauCeti.FramedHermitianSpace.exists_card_mul_integral_partialKernel_eq`: the part of the
  geometric side with characteristic polynomial `P`.

## Attribution

Adapted from `New.Space.exists_classIntegral_eq`, `New.Space.exists_tsum_signedClasses_eq` and
`New.Space.exists_geometricSide_singleton_eq` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). There the kernels are those of the discrete
series; here `k` is any kernel with enough decay.
-/

public section

open MeasureTheory Matrix NumberField Subgroup Equiv Polynomial
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.FramedHermitianSpace

open infiniteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- If the class of `γ` has the signs `s (σ_w⁻¹ i)` at the roots, the archimedean component of `γ`
in `G_∞(s)` is conjugate to the diagonal matrix `t` of the roots in the order `σ`. -/
private theorem exists_infiniteRationalEmbedding_eq_conj
    (V : FramedHermitianSpace E s) {Φ : CMType E} {γ : unitaryGroupOf V.gram} {x : GL ι 𝔸ᶠ[E]}
    {y : GL ι E} (h_class : V.frameClass γ = .mk x y) {σ : InfinitePlace E → Perm ι}
    (hx : (y : Matrix ι ι E).HasSignType x Φ
      (fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)) 1 {1})
    {t : infiniteAdelicUnitaryGroup E s}
    (ht : ∀ w, ((Φ.unitaryAt w s t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦
      ((y : Matrix ι ι E).charpoly.map (Φ.embedding w)).rootEnumeration ℂ ι (σ w i)) :
    ∃ g : infiniteAdelicUnitaryGroup E s, V.infiniteRationalEmbedding γ = g * t * g⁻¹ := by
  obtain ⟨W, hy, rfl, hW⟩ := exists_unitaryAt_infiniteRationalEmbedding_eq_diagonal hx
  have h_class' : V.frameClass γ = W.frameClass ⟨y, hy⟩ := by rw [h_class, W.frameClass_def]
  obtain ⟨z, hz, hγ⟩ := (V.frameClass_eq_frameClass_iff W).1 h_class'
  obtain ⟨g, hg⟩ := V.exists_rationalEmbedding_eq_conj W hz
  have h_t : W.infiniteRationalEmbedding ⟨y, hy⟩ = t :=
    Φ.ext_unitaryAt fun w ↦ Subtype.ext (Units.ext ((hW w).trans (ht w).symm))
  refine ⟨adelicUnitaryGroup.infinitePart E s g, ?_⟩
  rw [← infinitePart_rationalEmbedding, hg γ ⟨y, hy⟩ hγ, map_mul, map_mul, map_inv,
    infinitePart_rationalEmbedding, h_t]

/-- **The finite factor of an orbital integral does not depend on the signs.** Let `V'` be a space
such that `G_∞(s')` is compact, `y` a rational point of `V'`, and `φ` a measurable function on
`G_f`. There is a number `c` with the following property. Let `V` be a space of any signs `s`, and
`γ` a rational point of `V` with the class of `(u x'_f, y)`, for the finite frame `x'_f` of `V'` and
some `u ∈ GL_n(𝔸_f)` commuting with the centraliser of `y`. Suppose that `(y, u x'_f)` has the sign
`s (σ_w⁻¹ i)` at the `i`-th root at each infinite place `w`, and let `t ∈ G_∞(s)` be the diagonal
matrix of the roots in the order `σ`. Then, for Haar measures `μ = ν × νf` and every measurable `k`,
the orbital integral of `k ⊗ φ` at `γ` is the integral of `k (h⁻¹ t h)` over `G_∞(s)`, times `c`. -/
theorem exists_orbitalIntegral_eq_integral_mul [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)] {s' : ι → ℤˣ}
    [CompactSpace (infiniteAdelicUnitaryGroup E s')] (V' : FramedHermitianSpace E s')
    (y : unitaryGroupOf V'.gram) (νf : Measure (finiteAdelicUnitaryGroup E ι)) [SFinite νf]
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Measurable φ) :
    ∃ c : ℂ, ∀ {s : ι → ℤˣ} [MeasurableSpace (adelicUnitaryGroup E s)]
      [BorelSpace (adelicUnitaryGroup E s)] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
      [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (adelicUnitaryGroup E s)}
      [μ.IsHaarMeasure] {ν : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite ν],
      MeasurePreserving (adelicUnitaryGroup.prodEquiv E s) μ (ν.prod νf) →
      ∀ (V : FramedHermitianSpace E s) {γ : unitaryGroupOf V.gram} {u : GL ι 𝔸ᶠ[E]},
      (∀ a : GL ι E, Commute (y : GL ι E) a →
        Commute (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a) u) →
      V.frameClass γ = .mk (u * V'.frame.2) y →
      ∀ {Φ : CMType E} {σ : InfinitePlace E → Perm ι},
      ((y : GL ι E) : Matrix ι ι E).HasSignType (u * V'.frame.2) Φ
        (fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)) 1 {1} →
      ∀ {t : infiniteAdelicUnitaryGroup E s},
      (∀ w, ((Φ.unitaryAt w s t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦
        (((y : GL ι E) : Matrix ι ι E).charpoly.map (Φ.embedding w)).rootEnumeration ℂ ι
          (σ w i)) →
      ∀ {k : infiniteAdelicUnitaryGroup E s → ℂ}, Measurable k →
        V.orbitalIntegral μ k φ γ = (∫ h, k (h⁻¹ * t * h) ∂ν) * c := by
  let Δ := (centralizer {y}).map V'.finiteRationalEmbedding
  have h_le : Δ ≤ V'.finiteRationalPoints := by
    rw [finiteRationalPoints_def]
    exact Subgroup.map_le_range _ _
  have : DiscreteTopology Δ :=
    DiscreteTopology.of_subset (V'.discreteTopology_finiteRationalPoints) h_le
  have : IsClosed (Δ : Set (finiteAdelicUnitaryGroup E ι)) := Δ.isClosed_of_discreteTopology
  have : Countable Δ := Δ.countable_of_discreteTopology
  have : HasOrbitCutoff (Measure.count : Measure Δ) (finiteAdelicUnitaryGroup E ι) :=
    Subgroup.hasOrbitCutoff_of_isClosed _
  let β : finiteAdelicUnitaryGroup E ι → ℝ≥0∞ := (Measure.count : Measure Δ).orbitCutoff
  have hβ : IsOrbitCutoff (Measure.count : Measure Δ) β := Measure.isOrbitCutoff_orbitCutoff _
  refine ⟨∫ v, (β v).toReal • φ (v⁻¹ * V'.finiteRationalEmbedding y * v) ∂νf, ?_⟩
  intro s _ _ _ _ μ _ ν _ hμ V γ u hu h_class Φ σ hx t ht k hk
  obtain ⟨g, hg⟩ := V.exists_infiniteRationalEmbedding_eq_conj h_class hx ht
  obtain ⟨h, hh, h_cent⟩ := V.exists_map_finiteRationalEmbedding_centralizer_eq V' hu h_class
  have hβ' := hβ.comp_inv_mul_left h
  rw [← h_cent] at hβ'
  refine V.orbitalIntegral_eq_mul hμ hk hφ
    (g := (adelicUnitaryGroup.prodEquiv E s).symm (g, h)) ?_ ?_
  · refine (adelicUnitaryGroup.prodEquiv E s).injective (Prod.ext ?_ ?_)
    · simp [hg]
    · simp [hh]
  · simpa [Function.comp_def] using V.isOrbitCutoff_comp_finitePart hβ'

/-- **Classes with the signs of a space come from the space.** Let `E` contain primitive fourth and
seventh roots of unity. For a space `V` of signs `s` and permutations `σ_w`, every class with the
sign `s (σ_w⁻¹ i)` at the `i`-th root at each infinite place `w` is the class of a rational point of
`V`. -/
theorem exists_frameClass_eq_of_mem_signedClasses {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (V : FramedHermitianSpace E s) {Φ : CMType E} {P : E[X]}
    {σ : InfinitePlace E → Perm ι} {c : FrameClass E ι}
    (hc : c ∈ FrameClass.signedClasses Φ P
      fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)) :
    ∃ γ : unitaryGroupOf V.gram, V.frameClass γ = c := by
  induction c using FrameClass.ind with | _ x y
  obtain ⟨-, hx⟩ := FrameClass.mk_mem_signedClasses_iff.1 hc
  obtain ⟨W, hy, rfl, -⟩ := exists_unitaryAt_infiniteRationalEmbedding_eq_diagonal hx
  obtain ⟨a, ha⟩ := exists_star_mul_gram_mul_eq h₄ h₇ V W
  have ha' : star ((a⁻¹ : GL ι E) : Matrix ι ι E) * W.gram * (a⁻¹ : GL ι E) = V.gram := by
    have h : (a : Matrix ι ι E) * (a⁻¹ : GL ι E) = 1 := a.mul_inv
    rw [← ha]
    calc _ = star ((a : Matrix ι ι E) * (a⁻¹ : GL ι E)) * V.gram *
          ((a : Matrix ι ι E) * (a⁻¹ : GL ι E)) := by simp only [star_mul, Matrix.mul_assoc]
      _ = _ := by rw [h, star_one, Matrix.one_mul, Matrix.mul_one]
  have h_mem : a * y * a⁻¹ ∈ unitaryGroupOf V.gram := by
    simpa only [inv_inv] using inv_mul_mul_mem_unitaryGroupOf ha' hy
  have h_mk : FrameClass.mk W.frame.2 y = W.frameClass ⟨y, hy⟩ := by rw [frameClass_def]
  rw [h_mk]
  refine ⟨⟨_, h_mem⟩, ?_⟩
  exact (V.frameClass_eq_frameClass_iff W).2 ⟨a, ha, rfl⟩

/-- The orbital integrals `O` at the classes with characteristic polynomial `P` and the signs of `V`
in the order `σ` sum to the integral of `k (h⁻¹ t h)` over `G_∞(s)`, for `t` the diagonal matrix of
the roots in the order `σ`, times a number that is the same for all spaces and all signs. -/
private theorem exists_tsum_signedClasses_eq [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (hE : Even (Fintype.card (InfinitePlace E)))
    (Φ : CMType E) (P : E[X]) (νf : Measure (finiteAdelicUnitaryGroup E ι)) [SFinite νf]
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Measurable φ) :
    ∃ c : ℂ, ∀ {s : ι → ℤˣ} [MeasurableSpace (adelicUnitaryGroup E s)]
      [BorelSpace (adelicUnitaryGroup E s)] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
      [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (adelicUnitaryGroup E s)}
      [μ.IsHaarMeasure] {ν : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite ν],
      MeasurePreserving (adelicUnitaryGroup.prodEquiv E s) μ (ν.prod νf) →
      ∀ (V : FramedHermitianSpace E s) {k : infiniteAdelicUnitaryGroup E s → ℂ}, Measurable k →
      ∀ {O : FrameClass E ι → ℂ}, (∀ γ, O (V.frameClass γ) = V.orbitalIntegral μ k φ γ) →
      ∀ {σ : InfinitePlace E → Perm ι} {t : infiniteAdelicUnitaryGroup E s},
      (∀ w, ((Φ.unitaryAt w s t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦
        (P.map (Φ.embedding w)).rootEnumeration ℂ ι (σ w i)) →
        ∑' b : FrameClass.signedClasses (ι := ι) Φ P
            (fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)), O b =
          (∫ h, k (h⁻¹ * t * h) ∂ν) * c := by
  have h_repr (a : FrameClass.signedClasses (ι := ι) Φ P 1) :
      ∃ (V' : FramedHermitianSpace E (1 : ι → ℤˣ)) (y : unitaryGroupOf V'.gram),
        ((y : GL ι E) : Matrix ι ι E).charpoly = P ∧
          ((y : GL ι E) : Matrix ι ι E).HasSignType V'.frame.2 Φ 1 1 {1} ∧
          V'.frameClass y = a := by
    obtain ⟨a, ha⟩ := a
    induction a using FrameClass.ind with | _ x y
    obtain ⟨hP, hx⟩ := FrameClass.mk_mem_signedClasses_iff.1 ha
    obtain ⟨W, hy, rfl, -⟩ := exists_unitaryAt_infiniteRationalEmbedding_eq_diagonal
      (s := (1 : ι → ℤˣ)) (σ := 1) (x := x) (by convert hx; simp)
    exact ⟨W, ⟨y, hy⟩, hP, hx, by rw [frameClass_def]⟩
  choose V' y hP hy h_class using h_repr
  choose C hC using fun a ↦ exists_orbitalIntegral_eq_integral_mul (V' a) (y a) νf hφ
  refine ⟨∑' a, C a, ?_⟩
  intro s _ _ _ _ μ _ ν _ hμ V k hk O hO σ t ht
  have h_prod : ∏ w : InfinitePlace E, ∏ i, SignType.sign (s ((σ w).symm i) : ℤ) = 1 := by
    have h_place (w : InfinitePlace E) : ∏ i, SignType.sign (s ((σ w).symm i) : ℤ) =
        ∏ i, SignType.sign (s i : ℤ) :=
      (σ w).symm.prod_comp fun i ↦ SignType.sign (s i : ℤ)
    obtain ⟨m, hm⟩ := hE
    have h_sq : (∏ i, SignType.sign (s i : ℤ)) * ∏ i, SignType.sign (s i : ℤ) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi]
    simp only [h_place, Finset.prod_const, Finset.card_univ, hm, pow_add]
    rw [← mul_pow, h_sq, one_pow]
  obtain ⟨f, h_image, hf⟩ := FrameClass.exists_perm_image_signedClasses_eq (ι := ι) Φ
    (ε := 1) (by simpa using h_prod)
  rw [← h_image P, tsum_image _ f.injective.injOn, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  obtain ⟨u, hu, h_map, h_sign⟩ := hf (y a)
  have h_fa : f a = .mk (u * (V' a).frame.2) (y a) := by
    rw [← h_class a, frameClass_def, h_map]
  have h_mem : f a ∈ FrameClass.signedClasses Φ P
      fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ) := h_image P ▸ ⟨a, a.property, rfl⟩
  obtain ⟨γ, hγ⟩ := V.exists_frameClass_eq_of_mem_signedClasses h₄ h₇ h_mem
  rw [← hγ, hO γ]
  exact hC a hμ V hu (hγ.trans h_fa) ((h_sign _).1 (hy a)) (by simpa only [hP] using ht) hk

section Classes

variable (V : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
  (μ : Measure (adelicUnitaryGroup E s))

open scoped Classical in
/-- The orbital integral at a class of adelic frames: that of any rational point of `V` with this
class, or zero if there is none. -/
private noncomputable def classIntegral (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (b : FrameClass E ι) : ℂ :=
  if h : ∃ γ, V.frameClass γ = b then V.orbitalIntegral μ k φ h.choose else 0

variable [BorelSpace (adelicUnitaryGroup E s)] [μ.IsHaarMeasure]

private theorem classIntegral_frameClass (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (γ : unitaryGroupOf V.gram) :
    V.classIntegral μ k φ (V.frameClass γ) = V.orbitalIntegral μ k φ γ := by
  have h : ∃ δ, V.frameClass δ = V.frameClass γ := ⟨γ, rfl⟩
  rw [classIntegral, dite_eq_left h]
  exact V.orbitalIntegral_eq_of_isConj μ k φ
    (V.frameClass_eq_frameClass_iff_isConj.1 h.choose_spec)

/-- The kernel terms at the rational points with irreducible characteristic polynomial `P` have the
sum of the orbital integrals over the classes of these points as their integral. -/
private theorem hasSum_classIntegral [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)] {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk_meas : Measurable k)
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {P : E[X]} (hP : Irreducible P) :
    HasSum ((V.frameClass '' V.charpolyPreimage {P}).indicator (V.classIntegral μ k φ))
      (∫ x, V.partialKernel k φ (V.charpolyPreimage {P}) x x
        ∂V.rationalPoints.cutoffMeasure μ) := by
  let C : Set (ConjClasses (unitaryGroupOf V.gram)) := ConjClasses.mk '' V.charpolyPreimage {P}
  have hC : ConjClasses.mk ⁻¹' C = V.charpolyPreimage {P} := by
    refine (Set.subset_preimage_image _ _).antisymm' ?_
    rintro δ ⟨γ, hγ, h⟩
    rw [V.mem_charpolyPreimage_iff] at hγ ⊢
    rwa [← V.charpoly_frameClass,
      ← V.frameClass_eq_frameClass_iff_isConj.2 (ConjClasses.mk_eq_mk_iff_isConj.1 h),
      V.charpoly_frameClass]
  have h_irr (δ) (hδ : ConjClasses.mk δ ∈ C) :
      Irreducible ((δ : GL ι E) : Matrix ι ι E).charpoly := by
    rw [← Set.mem_preimage, hC] at hδ
    rwa [Set.mem_singleton_iff.1 (V.mem_charpolyPreimage_iff.1 hδ)]
  have h_sum := V.hasSum_orbitalIntegral μ hB hk_meas hk hφ_meas hφc hφb h_irr
  rw [hC] at h_sum
  -- the classes of adelic frames of the points in question correspond to their conjugacy classes
  let g (c : C) : FrameClass E ι := V.frameClass (Quotient.out c.val)
  have hg : Function.Injective g := fun c c' h ↦ by
    have h' := ConjClasses.mk_eq_mk_iff_isConj.2 (V.frameClass_eq_frameClass_iff_isConj.1 h)
    rwa [ConjClasses.mk_out, ConjClasses.mk_out, ← Subtype.ext_iff] at h'
  refine (hg.hasSum_iff fun b hb ↦ Set.indicator_of_notMem (fun hbP ↦ ?_) _).1 ?_
  · obtain ⟨γ, hγ, rfl⟩ := hbP
    refine hb ⟨⟨ConjClasses.mk γ, γ, hγ, rfl⟩, V.frameClass_eq_frameClass_iff_isConj.2 ?_⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mk_out _)
  · refine h_sum.congr_fun fun c ↦ ?_
    have h_out : Quotient.out c.val ∈ V.charpolyPreimage {P} := by
      rw [← hC, Set.mem_preimage, ConjClasses.mk_out]
      exact c.property
    rw [Function.comp_apply, Set.indicator_of_mem (Set.mem_image_of_mem _ h_out),
      V.classIntegral_frameClass]

end Classes

open scoped Classical in
/-- **The geometric side for one elliptic polynomial.** Let the CM field `E` contain primitive
fourth and seventh roots of unity and have an even number of infinite places. Let `P` be irreducible
over `E` with all complex roots on the unit circle, and let `φ` be measurable and bounded with
compact support. There is a number `c` with the following property. Let `V` be a space of any signs
`s`, and `k` measurable with `|k(z)| ‖z‖ ^ B` bounded for the size `‖z‖ = ∏_w ‖z_w‖` and some `B`,
where `B > 4 n³ + 4 n²` unless `n = 0`. For each family `σ` of permutations let `t σ ∈ G_∞(s)` be
the diagonal matrix of the numbered roots of `P` in the order `σ`. For Haar measures `μ = ν × νf`,
the integral over `Γ_V \ G(s)` of the kernel terms of `k ⊗ φ` at the rational points with
characteristic polynomial `P`, multiplied by the number of families of permutations that fix `s`, is
the sum over `σ` of the integrals of `k (h⁻¹ (t σ) h)` over `G_∞(s)`, times `c`. -/
theorem exists_card_mul_integral_partialKernel_eq
    [MeasurableSpace (finiteAdelicUnitaryGroup E ι)] [BorelSpace (finiteAdelicUnitaryGroup E ι)]
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hE : Even (Fintype.card (InfinitePlace E))) (Φ : CMType E) {P : E[X]} (hP : Irreducible P)
    (hP_roots : ∀ ψ : E →+* ℂ, ∀ r ∈ (P.map ψ).roots, star r * r = 1)
    (νf : Measure (finiteAdelicUnitaryGroup E ι)) [SFinite νf]
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ c : ℂ, ∀ {s : ι → ℤˣ} [MeasurableSpace (adelicUnitaryGroup E s)]
      [BorelSpace (adelicUnitaryGroup E s)] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
      [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (adelicUnitaryGroup E s)}
      [μ.IsHaarMeasure] {ν : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite ν],
      MeasurePreserving (adelicUnitaryGroup.prodEquiv E s) μ (ν.prod νf) →
      ∀ (V : FramedHermitianSpace E s) {B : ℕ},
      (Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B) →
      ∀ {k : infiniteAdelicUnitaryGroup E s → ℂ}, Measurable k →
      (∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C) →
      ∀ {t : (InfinitePlace E → Perm ι) → infiniteAdelicUnitaryGroup E s},
      (∀ σ w, ((Φ.unitaryAt w s (t σ) : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦
        (P.map (Φ.embedding w)).rootEnumeration ℂ ι (σ w i)) →
        (Nat.card {σ : Perm ι // s ∘ σ = s} : ℂ) ^ Fintype.card (InfinitePlace E) *
            ∫ x, V.partialKernel k φ (V.charpolyPreimage {P}) x x
              ∂V.rationalPoints.cutoffMeasure μ =
          (∑ σ, ∫ h, k (h⁻¹ * t σ * h) ∂ν) * c := by
  obtain ⟨c, hc⟩ := exists_tsum_signedClasses_eq h₄ h₇ hE Φ P νf hφ_meas
  refine ⟨c, ?_⟩
  intro s _ _ _ _ μ _ ν _ hμ V B hB k hk_meas hk t ht
  let O := V.classIntegral μ k φ
  let T := V.frameClass '' V.charpolyPreimage {P}
  let S (σ : InfinitePlace E → Perm ι) : Set (FrameClass E ι) := FrameClass.signedClasses Φ P
    fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)
  have h_sum : HasSum (T.indicator O) _ :=
    V.hasSum_classIntegral μ hB hk_meas hk hφ_meas hφc hφb hP
  have hST (σ) : S σ ⊆ T := fun b hb ↦ by
    obtain ⟨γ, rfl⟩ := V.exists_frameClass_eq_of_mem_signedClasses h₄ h₇ hb
    exact ⟨γ, V.mem_charpolyPreimage_iff.2 (frameClass_mem_signedClasses_iff.1 hb).1, rfl⟩
  have h_S (σ) : Summable ((S σ).indicator O) := by
    have h := h_sum.summable.indicator (S σ)
    rwa [Set.indicator_indicator, Set.inter_eq_left.2 (hST σ)] at h
  have h_count (b : FrameClass E ι) : ∑ σ, (S σ).indicator O b =
      (Nat.card {σ : Perm ι // s ∘ σ = s} : ℂ) ^ Fintype.card (InfinitePlace E) *
        T.indicator O b := by
    by_cases hb : b ∈ T
    · rw [Set.indicator_of_mem hb]
      obtain ⟨γ, hγ, rfl⟩ := hb
      rw [V.mem_charpolyPreimage_iff, Set.mem_singleton_iff] at hγ
      have h_ell : ((γ : GL ι E) : Matrix ι ι E).IsEllipticSimilitude V.gram 1 :=
        { multiplier_ne_zero := one_ne_zero
          irreducible_charpoly := by rwa [hγ]
          conjTranspose_mul_mul := by
            simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 γ.property
          star_mul_self_of_mem_roots := by
            rw [hγ, Rat.cast_one]
            exact hP_roots }
      have h_card := V.natCard_frameClass_mem_signedClasses Φ h_ell
      rw [hγ] at h_card
      rw [← Nat.cast_pow, ← h_card, Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul,
        ← Finset.sum_const, Finset.sum_filter]
      simp only [Set.indicator_apply, S]
    · rw [Set.indicator_of_notMem hb, mul_zero]
      exact Finset.sum_eq_zero fun σ _ ↦ Set.indicator_of_notMem (fun h ↦ hb (hST σ h)) _
  rw [← h_sum.tsum_eq, ← tsum_mul_left, ← tsum_congr h_count, Summable.tsum_finsetSum
    fun σ _ ↦ h_S σ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← tsum_subtype]
  exact hc hμ V hk_meas (V.classIntegral_frameClass μ k φ) (ht σ)

end TauCeti.FramedHermitianSpace
