/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# A fundamental domain for the maximal real subfield in the self-adjoint adeles

Let `E` be a CM field with maximal real subfield `E⁺`. The self-adjoint adeles of `E` play the
part of the adeles of `E⁺`; here they are written in coordinates as `ℝ^f × 𝔸_f⁺`, with one real
coordinate at each of the `f` infinite places of `E` and `𝔸_f⁺ = selfAdjoint 𝔸ᶠ[E]`. The field `E⁺`
acts on them by translation through `a ↦ ((Re Φ_v(a))_v, a)`
(`TauCeti.selfAdjointAdeleEmbedding`).

Always `E⁺ + 𝔡 = 𝔸_f⁺`, for the dual lattice `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}`; if `E` has an
algebraic integer `c` with `c + conj c = 1`, then `E⁺` meets `𝔡` in the inverse different of `E⁺`.
So there is then a bounded measurable `Ω ⊆ ℝ^f` such that `Ω × 𝔡` is a fundamental domain for
`E⁺`, with `√|D_{E⁺}| · vol(Ω) = 1`; if moreover `E / E⁺` is unramified, then
`|D_E| = D_{E⁺}²` and this reads `|D_E|^{1/4} · vol(Ω) = 1`. The measure is Lebesgue measure on
`ℝ^f` times the Haar measure `TauCeti.selfAdjointFiniteAdeleHaar` with `vol(𝔡) = 1`.

For `β ∈ E⁺` the character `z ↦ ψ(zβ/2)` of the self-adjoint adeles, with `ψ` the standard
character of the adeles of `E`, is `TauCeti.selfAdjointAdeleAddChar`; it is trivial on `E⁺`, so
its integral over a fundamental domain of `E⁺` is the measure of the domain when `β = 0` and `0`
otherwise.

## Main declarations

* `NumberField.mixedEmbedding.exists_existsUnique_add_mem_prod`: a fundamental domain `F × O` for
  a number field acting on a product, with `F` a parallelotope of a fractional ideal.
* `NumberField.IsCMField.exists_measurePreserving_mixedSpace_maximalRealSubfield`: the Minkowski
  space of `E⁺` is `ℝ^f`, measure-preservingly.
* `TauCeti.selfAdjointAdeleEmbedding`: the embedding `E⁺ → ℝ^f × 𝔸_f⁺`.
* `TauCeti.selfAdjointAdeleEmbedding_mem_selfAdjointFiniteAdeleDual_iff`,
  `TauCeti.exists_sub_selfAdjointAdeleEmbedding_mem_selfAdjointFiniteAdeleDual`: `E⁺ ∩ 𝔡` is the
  inverse different of `E⁺`, and `E⁺ + 𝔡 = 𝔸_f⁺`.
* `TauCeti.exists_isAddFundamentalDomain_selfAdjointAdele`,
  `TauCeti.exists_isAddFundamentalDomain_selfAdjointAdele_of_differentIdeal_eq_top`: the
  fundamental domain `Ω × 𝔡` and its volume.
* `TauCeti.selfAdjointAdeleAddChar`: the character `z ↦ ψ(zβ/2)` in coordinates.
* `TauCeti.setIntegral_selfAdjointAdeleAddChar`: its integral over a fundamental domain of `E⁺`.

## Provenance

Ported from `New.exists_fundamentalDomain_real`, `New.realAdele` and
`New.exists_isAddFundamentalDomain_realAdele` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean`,
`New.exists_fundDomain_prod` in `src/Lib/Adelic/Adeles/AdditiveCharacter.lean` and
`New.exists_mixedEquiv_maximalRealSubfield` in
`src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean), restated on Tau Ceti's self-adjoint finite adeles, their
dual lattice and Haar measure, and the standard characters of the adeles. The community assumes a
primitive `5040`-th root of unity; here the hypotheses are an integer `c` with `c + conj c = 1`
(for instance `TauCeti.WeilData.traceOne`) and, for the form with `|D_E|`, a trivial relative
different.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  NumberField.InfinitePlace MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing nonZeroDivisors Real

/-! ### A fundamental domain for a number field acting on a product -/

namespace NumberField.mixedEmbedding

open ZSpan in
open scoped Classical in
/-- Let `j : I →+ V × W` be additive on the number field `I`. Assume that the second component of
`j a` lies in the subgroup `O` exactly when `a` lies in the fractional ideal `J`, that every `w ∈ W`
lies in `O` up to a second component of `j`, and that the first component of `j` is the Minkowski
embedding followed by a measure-preserving real-linear isomorphism `e`. Then there is a bounded
measurable `F ⊆ V` of volume `N(J) · 2^{-r₂} · √|d_I|` such that every `x ∈ V × W` has exactly one
translate `j a + x` in `F × O`. -/
theorem exists_existsUnique_add_mem_prod {I V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasureSpace V] [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I]
    (j : I →+ V × W) (O : AddSubgroup W) (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ)
    (hO : ∀ a : I, (j a).2 ∈ O ↔ a ∈ (J : FractionalIdeal (𝓞 I)⁰ I))
    (h_approx : ∀ w : W, ∃ a : I, w - (j a).2 ∈ O)
    (e : mixedSpace I ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : I, e (mixedEmbedding I a) = (j a).1) :
    ∃ F : Set V, MeasurableSet F ∧ Bornology.IsBounded F ∧
      volume F = ENNReal.ofReal (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 I)⁰ I)) *
        ((2 : ENNReal)⁻¹ ^ nrComplexPlaces I * (‖discr I‖₊.sqrt : ENNReal)) ∧
      ∀ x : V × W, ∃! a : I, j a + x ∈ F ×ˢ (O : Set W) := by
  -- `F` is the fundamental parallelotope of the lattice `J`, moved to `V` by `e`
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℤ J) ℝ V :=
    (fractionalIdealLatticeBasis I J).map e
  refine ⟨fundamentalDomain b, by measurability, fundamentalDomain_isBounded b, ?_, fun x ↦ ?_⟩
  · -- `e` preserves the measure; Mathlib has the covolumes of `J` and of `𝓞 I`
    have h_preimage : e ⁻¹' fundamentalDomain b =
        fundamentalDomain (fractionalIdealLatticeBasis I J) := by
      simp [b, ← map_fundamentalDomain, e.injective.preimage_image]
    rw [← he.measure_preimage (fundamentalDomain_measurableSet b).nullMeasurableSet, h_preimage,
      volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis]
  · -- move the second component into `O` by some `j a`; the elements keeping it in `O` are those
    -- of `J`, and exactly one of them moves the first component into `F`
    obtain ⟨a, ha⟩ := h_approx x.2
    have h_span (v : V) : v ∈ Submodule.span ℤ (Set.range b) ↔ ∃ c ∈ (J : FractionalIdeal (𝓞 I)⁰ I),
        (j c).1 = v := by
      simp [b, ← ZSpan.map, ← h_emb, mem_span_fractionalIdealLatticeBasis]
    have h_inj : Function.Injective fun c : I ↦ (j c).1 := by
      simpa [← h_emb, Function.comp_def] using e.injective.comp (mixedEmbedding_injective I)
    have h_unique : ∃! c : I, (j c).1 + (x - j a).1 ∈ fundamentalDomain b ∧
        c ∈ (J : FractionalIdeal (𝓞 I)⁰ I) := by
      obtain ⟨⟨v, hv⟩, h_mem, h_uniq⟩ := exist_unique_vadd_mem_fundamentalDomain b (x - j a).1
      obtain ⟨c, hc, rfl⟩ := (h_span v).1 hv
      exact ⟨c, ⟨h_mem, hc⟩, fun d ⟨hd_mem, hd⟩ ↦ h_inj <|
        congrArg Subtype.val (h_uniq ⟨(j d).1, (h_span _).2 ⟨d, hd, rfl⟩⟩ hd_mem)⟩
    -- the translate sought is `c - a`
    refine (Equiv.subRight a).existsUnique_congr_right.1 ?_
    simpa [add_comm_sub, add_mem_cancel_right ha, hO] using h_unique

end NumberField.mixedEmbedding

/-! ### The Minkowski space of the maximal real subfield -/

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

omit [IsCMField E] in
/-- The embedding `Φ_v` at an infinite place `v` of a number field `E` is real on the maximal real
subfield: `Φ_v(a)` has imaginary part `0` for `a ∈ E⁺`. -/
theorem im_embedding_maximalRealSubfield (v : InfinitePlace E) (a : E⁺) :
    (v.embedding (a : E)).im = 0 := by
  have hr : ComplexEmbedding.IsReal (v.embedding.comp (algebraMap E⁺ E)) := by
    rw [← comap_embedding_of_isReal (algebraMap E⁺ E) (w := v) (IsTotallyReal.isReal _)]
    exact isReal_iff.mp (IsTotallyReal.isReal _)
  have h := RingHom.congr_fun hr a
  simp only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq] at h
  exact Complex.conj_eq_iff_im.mp h

open scoped Classical in
/-- The Minkowski space of the maximal real subfield `E⁺` of a CM field `E` is, measure
preservingly, the space of real functions on the infinite places of `E`, with the image of
`a ∈ E⁺` going to `v ↦ Re Φ_v(a)`. -/
theorem exists_measurePreserving_mixedSpace_maximalRealSubfield :
    ∃ e : mixedEmbedding.mixedSpace E⁺ ≃ₗ[ℝ] (InfinitePlace E → ℝ), MeasurePreserving e ∧
      ∀ a : E⁺, e (mixedEmbedding E⁺ a) = fun v ↦ (v.embedding (a : E)).re := by
  -- `E⁺` has no complex place, and its real places are those of `E` restricted to `E⁺`
  have : IsEmpty {w : InfinitePlace E⁺ // w.IsComplex} :=
    ⟨fun w ↦ not_isReal_iff_isComplex.mpr w.property (IsTotallyReal.isReal _)⟩
  let σ : InfinitePlace E ≃ {w : InfinitePlace E⁺ // w.IsReal} :=
    (equivInfinitePlace E).trans (Equiv.subtypeUnivEquiv IsTotallyReal.isReal).symm
  refine ⟨.prodUnique ≪≫ₗ .funCongrLeft ℝ ℝ σ, ?_, fun a ↦ funext fun v ↦ ?_⟩
  · have h_fst : MeasurePreserving (Prod.fst : mixedEmbedding.mixedSpace E⁺ →
        ({w : InfinitePlace E⁺ // w.IsReal} → ℝ)) :=
      ⟨measurable_fst, by simp [volume]⟩
    exact ((volume_measurePreserving_piCongrLeft _ σ).symm _).comp h_fst
  · -- the real embedding of the restriction of `v` is `Φ_v` on `E⁺`
    have h_emb := comap_embedding_of_isReal (algebraMap E⁺ E) (w := v) (IsTotallyReal.isReal _)
    simp only [σ, mixedEmbedding, LinearEquiv.trans_apply, LinearEquiv.prodUnique_apply,
      LinearEquiv.funCongrLeft_apply, RingHom.prod_apply, LinearMap.funLeft_apply,
      RingHom.pi_apply, Equiv.trans_apply, Equiv.subtypeUnivEquiv_symm_apply]
    apply Complex.ofReal_injective
    rw [embedding_of_isReal_apply, equivInfinitePlace_apply, h_emb, RingHom.comp_apply]
    exact Complex.ext (Complex.ofReal_re _).symm (by
      rw [Complex.ofReal_im]; exact im_embedding_maximalRealSubfield v a)

end NumberField.IsCMField

/-! ### The maximal real subfield in the self-adjoint adeles -/

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- The embedding of the maximal real subfield `E⁺` of a CM field `E` in its self-adjoint adeles,
written as `ℝ^f × 𝔸_f⁺`: `a ↦ ((Re Φ_v(a))_v, a)`, with `Φ_v` the embedding at the infinite
place `v` of `E`. -/
@[expose] def selfAdjointAdeleEmbedding : E⁺ →+ (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E] :=
  AddMonoidHom.prod
    { toFun a v := (v.embedding (a : E)).re
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }
    { toFun a := ⟨algebraMap E 𝔸ᶠ[E] a, by
        rw [selfAdjoint.mem_iff, ← algebraMap_complexConj, complexConj_apply_eq_self]⟩
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }

variable {E}

/-- The real coordinate of `a ∈ E⁺` at the infinite place `v` is `Re Φ_v(a)`. -/
@[simp]
theorem selfAdjointAdeleEmbedding_fst (a : E⁺) (v : InfinitePlace E) :
    (selfAdjointAdeleEmbedding E a).1 v = (v.embedding (a : E)).re :=
  (rfl)

/-- The finite coordinate of `a ∈ E⁺` is its image in the finite adeles of `E`. -/
@[simp]
theorem coe_selfAdjointAdeleEmbedding_snd (a : E⁺) :
    ((selfAdjointAdeleEmbedding E a).2 : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] a :=
  (rfl)

/-- The embedding of `E⁺` in its self-adjoint adeles is injective. -/
theorem selfAdjointAdeleEmbedding_injective :
    Function.Injective (selfAdjointAdeleEmbedding E) := fun a b h ↦ by
  have h2 := congrArg (fun z ↦ (z.2 : 𝔸ᶠ[E])) h
  simp only [coe_selfAdjointAdeleEmbedding_snd] at h2
  exact Subtype.ext (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E) h2)

/-- **`E⁺` meets the dual lattice in its inverse different.** If `E` has an algebraic integer `c`
with `c + conj c = 1`, an element `a` of `E⁺` lies in `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}` exactly when
it lies in the inverse different `𝔇_{E⁺}⁻¹` of `E⁺`. -/
theorem selfAdjointAdeleEmbedding_mem_selfAdjointFiniteAdeleDual_iff {c : E}
    (hc_int : IsIntegral ℤ c) (hc : c + star c = 1) (a : E⁺) :
    (selfAdjointAdeleEmbedding E a).2 ∈ selfAdjointFiniteAdeleDual E ↔
      a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E⁺)⁰ E⁺) := by
  -- the relative trace is `y ↦ y + conj y`, and `Tr_{E/ℚ}(a y) = Tr_{E⁺/ℚ}(a Tr_{E/E⁺}(y))`
  have h_tr (y : E) : algebraMap E⁺ E (Algebra.trace E⁺ E y) = y + complexConj E y :=
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add E⁺ E (complexConj_ne_one E) y
  have h_trace (y : E) : Algebra.trace ℚ E (a * y) =
      Algebra.trace ℚ E⁺ (a * Algebra.trace E⁺ E y) := by
    -- `a y = a • y` for `a ∈ E⁺`, and `Tr_{E/E⁺}` is `E⁺`-linear
    rw [← Algebra.trace_trace (S := E⁺), show (a : E) * y = a • y from (Algebra.smul_def a y).symm,
      LinearMap.map_smul, smul_eq_mul]
  rw [mem_selfAdjointFiniteAdeleDual_iff_mem_finiteAdelicIdeal, coe_selfAdjointAdeleEmbedding_snd,
    algebraMap_mem_finiteAdelicIdeal_iff, Units.val_mk0,
    FractionalIdeal.mem_dual one_ne_zero, FractionalIdeal.mem_dual one_ne_zero]
  simp only [FractionalIdeal.mem_one_iff, forall_exists_index, forall_apply_eq_imp_iff,
    Algebra.traceForm_apply]
  constructor
  · -- for `y ∈ 𝓞 E⁺`, `Tr_{E⁺/ℚ}(a y) = Tr_{E/ℚ}(a y c)`, as `c` has relative trace `1`
    intro h y
    have hc' : Algebra.trace E⁺ E c = 1 := (algebraMap E⁺ E).injective <| by
      rw [h_tr, map_one, ← star_eq_complexConj, hc]
    have hint : IsIntegral ℤ (algebraMap E⁺ E (y : E⁺) * c) :=
      (y.isIntegral_coe.algebraMap).mul hc_int
    have := h ⟨_, hint⟩
    -- the element `⟨y c, hint⟩` of `𝓞 E` is `y c` in `E`, and `y c = y • c` for `y ∈ E⁺`
    rwa [show algebraMap (𝓞 E) E ⟨_, hint⟩ = algebraMap E⁺ E y * c from rfl, h_trace,
      show algebraMap E⁺ E y * c = (y : E⁺) • c from (Algebra.smul_def _ _).symm,
      LinearMap.map_smul, smul_eq_mul, hc', mul_one] at this
  · -- for `y ∈ 𝓞 E`, `Tr_{E/ℚ}(a y) = Tr_{E⁺/ℚ}(a Tr_{E/E⁺}(y))`, and `Tr_{E/E⁺}(y) ∈ 𝓞 E⁺`
    intro h y
    rw [h_trace]
    exact h ⟨_, Algebra.isIntegral_trace (L := E⁺) y.isIntegral_coe⟩

/-- **`E⁺ + 𝔡 = 𝔸_f⁺`.** Every self-adjoint finite adele `z` of a CM field lies in the dual
lattice `𝔡` up to an element of `E⁺`. -/
theorem exists_sub_selfAdjointAdeleEmbedding_mem_selfAdjointFiniteAdeleDual
    (z : selfAdjoint 𝔸ᶠ[E]) :
    ∃ a : E⁺, z - (selfAdjointAdeleEmbedding E a).2 ∈ selfAdjointFiniteAdeleDual E := by
  -- with `x ∈ E` and `x - z/2 ∈ Ô`, take `a = x + conj x`, so `a - z = (x - z/2) + conj (x - z/2)`
  obtain ⟨x, -, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles
    (algebraMap E 𝔸ᶠ[E] 2⁻¹ * (z : 𝔸ᶠ[E])) Filter.univ_mem
  refine ⟨Algebra.trace E⁺ E x, mem_selfAdjointFiniteAdeleDual_iff.mpr fun u hu ↦
    finiteAdeleAddChar_apply_of_mem_integralAdeles (mul_mem ?_ hu)⟩
  have hz : star (z : 𝔸ᶠ[E]) = z := z.property
  have h_half : algebraMap E 𝔸ᶠ[E] 2⁻¹ + star (algebraMap E 𝔸ᶠ[E] 2⁻¹) = 1 := by
    have h : (2⁻¹ : E) + complexConj E 2⁻¹ = 1 := by rw [map_inv₀, map_ofNat]; norm_num
    rw [← algebraMap_complexConj, ← map_add, h, map_one]
  have h_tr : algebraMap E⁺ E (Algebra.trace E⁺ E x) = x + complexConj E x :=
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add E⁺ E (complexConj_ne_one E) x
  have h_eq : (z - (selfAdjointAdeleEmbedding E (Algebra.trace E⁺ E x)).2 : 𝔸ᶠ[E]) =
      -((algebraMap E 𝔸ᶠ[E] x - algebraMap E 𝔸ᶠ[E] 2⁻¹ * z) +
        star (algebraMap E 𝔸ᶠ[E] x - algebraMap E 𝔸ᶠ[E] 2⁻¹ * z)) := by
    -- the coercion `E⁺ → E` is `algebraMap E⁺ E`
    rw [coe_selfAdjointAdeleEmbedding_snd, show ((Algebra.trace E⁺ E x : E⁺) : E) =
      x + complexConj E x from h_tr, map_add, algebraMap_complexConj, star_sub, star_mul, hz]
    linear_combination (-(z : 𝔸ᶠ[E])) * h_half
  rw [AddSubgroupClass.coe_sub, h_eq]
  exact neg_mem (add_mem hx (star_mem_integralAdeles_iff.mpr hx))

/-! ### The fundamental domain -/

variable (E) in
/-- **A fundamental domain for `E⁺` in its self-adjoint adeles.** If the CM field `E` has an
algebraic integer `c` with `c + conj c = 1`, there is a bounded measurable `Ω ⊆ ℝ^f` with
`√|D_{E⁺}| · vol(Ω) = 1` such that `Ω × 𝔡` is a fundamental domain for the translations by `E⁺` of
`ℝ^f × 𝔸_f⁺`, for Lebesgue measure times the Haar measure of `𝔸_f⁺` with `vol(𝔡) = 1`. -/
theorem exists_isAddFundamentalDomain_selfAdjointAdele {c : E} (hc_int : IsIntegral ℤ c)
    (hc : c + star c = 1) :
    ∃ Ω : Set (InfinitePlace E → ℝ), MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      √|(discr E⁺ : ℝ)| * volume.real Ω = 1 ∧
      IsAddFundamentalDomain (selfAdjointAdeleEmbedding E).range
        (Ω ×ˢ (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])))
        (volume.prod (selfAdjointFiniteAdeleHaar E)) := by
  classical
  let J : (FractionalIdeal (𝓞 E⁺)⁰ E⁺)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ 1) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  obtain ⟨e, he, h_emb⟩ := exists_measurePreserving_mixedSpace_maximalRealSubfield (E := E)
  obtain ⟨Ω, hΩ, h_bdd, h_vol, h_unique⟩ := mixedEmbedding.exists_existsUnique_add_mem_prod
    (selfAdjointAdeleEmbedding E) (selfAdjointFiniteAdeleDual E) J
    (selfAdjointAdeleEmbedding_mem_selfAdjointFiniteAdeleDual_iff hc_int hc)
    exists_sub_selfAdjointAdeleEmbedding_mem_selfAdjointFiniteAdeleDual e he
    (fun a ↦ (h_emb a).trans (funext fun v ↦ (selfAdjointAdeleEmbedding_fst a v).symm))
  let s : E⁺ ≃+ (selfAdjointAdeleEmbedding E).range :=
    (selfAdjointAdeleEmbedding E).ofInjective selfAdjointAdeleEmbedding_injective
  have : Countable (selfAdjointAdeleEmbedding E).range := s.surjective.countable
  refine ⟨Ω, hΩ, h_bdd, ?_, .mk' (hΩ.prod (isOpen_selfAdjointFiniteAdeleDual E).measurableSet
    |>.nullMeasurableSet) fun x ↦ s.existsUnique_congr_right.1 (h_unique x)⟩
  -- `vol(Ω) = N(𝔇_{E⁺}⁻¹) √|D_{E⁺}| = |D_{E⁺}|^{-1/2}`, as `N(𝔇_{E⁺}) = |D_{E⁺}|`
  have hJ : FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 E⁺)⁰ E⁺) = (|discr E⁺| : ℚ)⁻¹ := by
    rw [Units.val_mk0, ← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E⁺)⁰ E⁺)),
      ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := E⁺) (B := 𝓞 E⁺), map_inv₀,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal E⁺ (𝓞 E⁺)]
    simp
  have hD : (|discr E⁺| : ℝ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr (discr_ne_zero E⁺)
  rw [measureReal_def, h_vol, hJ, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [Rat.cast_inv, Rat.cast_abs, Rat.cast_intCast, ENNReal.coe_toReal, Real.coe_sqrt,
    coe_nnNorm, Int.norm_eq_abs]
  rw [mul_left_comm, Real.mul_self_sqrt (abs_nonneg _), inv_mul_cancel₀ hD]

variable (E) in
/-- **A fundamental domain for `E⁺` in its self-adjoint adeles, unramified case.** If moreover the
relative different of `E / E⁺` is trivial, then `|D_E| = D_{E⁺}²` and the bounded measurable
`Ω ⊆ ℝ^f` of `exists_isAddFundamentalDomain_selfAdjointAdele` has `|D_E|^{1/4} · vol(Ω) = 1`. -/
theorem exists_isAddFundamentalDomain_selfAdjointAdele_of_differentIdeal_eq_top {c : E}
    (hc_int : IsIntegral ℤ c) (hc : c + star c = 1) (hd : differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤) :
    ∃ Ω : Set (InfinitePlace E → ℝ), MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      √√|(discr E : ℝ)| * volume.real Ω = 1 ∧
      IsAddFundamentalDomain (selfAdjointAdeleEmbedding E).range
        (Ω ×ˢ (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])))
        (volume.prod (selfAdjointFiniteAdeleHaar E)) := by
  have h : √|(discr E : ℝ)| = |(discr E⁺ : ℝ)| := by
    rw [← Int.cast_abs, abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top hd,
      Int.cast_pow, Real.sqrt_sq_eq_abs]
  rw [h]
  exact exists_isAddFundamentalDomain_selfAdjointAdele E hc_int hc

/-! ### The character `z ↦ ψ(zβ/2)` -/

variable (E) in
/-- For `β ∈ E⁺`, the character `z ↦ ψ(zβ/2)` of the self-adjoint adeles `ℝ^f × 𝔸_f⁺` of a CM
field, with `ψ = ψ_∞ ψ_f` the standard character of the adeles of `E`: at a self-adjoint adele with
real components `x_v` and finite part `y` it is `exp(-2πi ∑_v x_v Re Φ_v(β)) · ψ_f(β y / 2)`, the
local trace at the complex place `v` of `x_v Φ_v(β) / 2` being `x_v Re Φ_v(β)`. -/
@[expose] def selfAdjointAdeleAddChar (β : E⁺) :
    AddChar ((InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) Circle where
  toFun z := Real.fourierChar (-∑ v, z.1 v * (v.embedding (β : E)).re) *
    finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (2⁻¹ * β) * z.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by
    simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add,
      AddChar.map_add_eq_mul, Prod.snd_add, AddMemClass.coe_add, mul_add]
    exact mul_mul_mul_comm _ _ _ _

/-- The defining formula of `selfAdjointAdeleAddChar`. -/
theorem selfAdjointAdeleAddChar_apply (β : E⁺) (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    selfAdjointAdeleAddChar E β z = Real.fourierChar (-∑ v, z.1 v * (v.embedding (β : E)).re) *
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (2⁻¹ * β) * z.2) :=
  (rfl)

/-- **`z ↦ ψ(zβ/2)` is trivial on `E⁺`**: at `a ∈ E⁺` its two factors are
`exp(∓2πi Tr_{E/ℚ}(aβ/2))`. -/
@[simp]
theorem selfAdjointAdeleAddChar_selfAdjointAdeleEmbedding (β a : E⁺) :
    selfAdjointAdeleAddChar E β (selfAdjointAdeleEmbedding E a) = 1 := by
  -- the real part is `Tr_{E/ℚ}(β a / 2)`: every place of `E` is complex, `Φ_v` is real on `E⁺`
  have h_sum : ∑ v : InfinitePlace E, (v.embedding (a : E)).re * (v.embedding (β : E)).re =
      (Algebra.trace ℚ E (2⁻¹ * β * a) : ℝ) := by
    rw [← TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [IsTotallyComplex.mult_eq, im_embedding_maximalRealSubfield, map_ofNat]
    ring
  rw [selfAdjointAdeleAddChar_apply, coe_selfAdjointAdeleEmbedding_snd, ← map_mul,
    finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply]
  simp only [selfAdjointAdeleEmbedding_fst, h_sum, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]

open scoped Classical in
/-- **Orthogonality on a fundamental domain of `E⁺`.** For `β ∈ E⁺` and a fundamental domain `D`
of the translations by `E⁺` of `ℝ^f × 𝔸_f⁺`, the integral of `z ↦ ψ(zβ/2)` over `D` is the measure
of `D` if `β = 0`, and `0` otherwise. -/
theorem setIntegral_selfAdjointAdeleAddChar (β : E⁺)
    {D : Set ((InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])}
    (hD : IsAddFundamentalDomain (selfAdjointAdeleEmbedding E).range D
      (volume.prod (selfAdjointFiniteAdeleHaar E))) :
    ∫ z in D, (selfAdjointAdeleAddChar E β z : ℂ) ∂volume.prod (selfAdjointFiniteAdeleHaar E) =
      if β = 0 then ((volume.prod (selfAdjointFiniteAdeleHaar E)).real D : ℂ) else 0 := by
  set μ : Measure ((InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :=
    volume.prod (selfAdjointFiniteAdeleHaar E)
  set χ := selfAdjointAdeleAddChar E β
  -- instances for translating integrals over fundamental domains
  have : μ.IsAddLeftInvariant := inferInstance
  have : Countable (selfAdjointAdeleEmbedding E).range :=
    ((selfAdjointAdeleEmbedding E).ofInjective
      selfAdjointAdeleEmbedding_injective).surjective.countable
  split_ifs with hβ
  · subst hβ
    simp [χ, selfAdjointAdeleAddChar_apply]
  -- `χ` is invariant under `E⁺`, and the translate by `w = ((2 Re Φ_{v₀}(β))⁻¹ at v₀, 0)`
  -- multiplies it by `χ(w) = exp(-πi) = -1`, so its integral over `D` is its own negative
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace E))
  set b := (v₀.embedding (β : E)).re
  have hb : b ≠ 0 := fun h ↦ hβ <| Subtype.ext <| (map_eq_zero _).mp <|
    Complex.ext (by simpa using h) (by simpa using im_embedding_maximalRealSubfield v₀ β)
  let w : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E] := (Pi.single v₀ (2 * b)⁻¹, 0)
  have hw : (χ w : ℂ) = -1 := by
    simp only [χ, w, selfAdjointAdeleAddChar_apply, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ZeroMemClass.coe_zero, mul_zero,
      AddChar.map_zero_eq_one, mul_one]
    rw [Real.fourierChar_apply, show (2 * b)⁻¹ * b = 2⁻¹ by field_simp]
    push_cast
    rw [show 2 * (π : ℂ) * -2⁻¹ * Complex.I = -(π * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have h_periodic (g : (selfAdjointAdeleEmbedding E).range) (z) : χ (g +ᵥ z) = χ z := by
    obtain ⟨_, a, rfl⟩ := g
    simp [χ, AddSubgroup.vadd_def, vadd_eq_add, AddChar.map_add_eq_mul]
  have h_shift : ∫ z in D, (χ z : ℂ) ∂μ = -∫ z in D, (χ z : ℂ) ∂μ := by
    open scoped Pointwise in
    calc ∫ z in D, (χ z : ℂ) ∂μ = ∫ z in w +ᵥ D, (χ z : ℂ) ∂μ :=
          hD.setIntegral_eq (hD.vadd_of_comm w) fun g z ↦ by rw [h_periodic]
      _ = ∫ z in D, (χ (w + z) : ℂ) ∂μ :=
          (measurePreserving_vadd w μ).setIntegral_image_emb (measurableEmbedding_const_vadd w) _ _
      _ = -∫ z in D, (χ z : ℂ) ∂μ := by
          simp_rw [AddChar.map_add_eq_mul, Circle.coe_mul, hw, neg_one_mul, integral_neg]
  linear_combination h_shift / 2

end TauCeti
