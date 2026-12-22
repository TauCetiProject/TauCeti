/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Sums over the cosets of a level and their factorization over the places

Let `E` be a CM field, `G_f` its finite adelic unitary group and `K₀ ⊆ G_f` the integral subgroup.
For a set `A` of finite places, let `K_A` be the level at `A`
(`TauCeti.finiteAdelicUnitaryGroup.integralOn`), `G_f^A` the group of the elements supported on
`A ∪ conj A`, and `r(q) ∈ G_f^A` the representative of a coset `q ∈ G_f/K_A`
(`TauCeti.finiteAdelicUnitaryGroup.cosetRep`). This file studies the sum
`cosetSum f A = ∑_{q ∈ G_f/K_A} f(r(q))` of a function `f` on `G_f`.

If `f(u k) = f(u)` for `u ∈ G_f^A` and `k ∈ K₀ ∩ G_f^A`, the sum does not depend on the
representatives, as long as they lie in `G_f^A` (`cosetSum_eq_tsum`). If moreover `f` is
multiplicative on elements with disjoint supports in `A`, then absolutely convergent sums are
multiplicative over disjoint sets of places, and `cosetSum f A` is the product of the sums at the
pairs `{w, conj w}` with `w ∈ A` (`cosetSum_eq_of_hasProd`).

For the vacuum coefficient `f(g) = (b(det g) Δ(g)^m)⁻¹` of an automorphic character `b` of `U(1)`,
`cosetSum f A` is the vacuum sum: the eigenvalue on the constant function `1` of the series of
translates in the inner product formula of Rallis.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.cosetSum f A`: the sum `∑_{q ∈ G_f/K_A} f(r(q))`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.cosetSum_eq_tsum`: the sum can be computed with any
  representatives of the cosets in `G_f^A`.
* `TauCeti.finiteAdelicUnitaryGroup.cosetSum_union`,
  `TauCeti.finiteAdelicUnitaryGroup.cosetSum_union_eq_mul`: for `A₂` disjoint from `A₁ ∪ conj A₁`,
  the sum at `A₁ ∪ A₂` is the double sum of `f(r(q₁) r(q₂))`, and the product of the sums at `A₁`
  and `A₂` if `f` is multiplicative.
* `TauCeti.finiteAdelicUnitaryGroup.tendsto_cosetSum_inter`: the sums at `A ∩ R` tend to the sum
  at `A` as the finite set `R` of places grows.
* `TauCeti.finiteAdelicUnitaryGroup.cosetSum_eq_of_hasProd`: the factorization over the places.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean`, declarations `New.SiegelWeil.vacuumSum`,
`New.SiegelWeil.vacuumSum_eq_tsum`, `New.SiegelWeil.vacuumSum_empty`,
`New.SiegelWeil.vacuumSum_union`, `New.SiegelWeil.tendsto_vacuumSum_inter` and
`New.SiegelWeil.vacuumSum_eq_of_hasProd`, which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There `f` is the
vacuum coefficient.
-/

public section
noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open scoped Topology

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {A B A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))} {X : Type*} {f : finiteAdelicUnitaryGroup E ι → X}

/-! ### Invariant functions at the representatives -/

/-- Let `f(u k) = f(u)` for `u` supported on `A ∪ conj A` and `k ∈ K₀` supported there. Then `f`
takes the same value at `u` and at the representative of the coset `u K_A`. -/
theorem apply_cosetRep_mk
    (hf : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        f (u * k) = f u)
    {u : finiteAdelicUnitaryGroup E ι} (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) :
    f (cosetRep (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) = f u := by
  simpa only [mul_inv_cancel_left] using hf u hu _ (inv_mul_cosetRep_mem hu)

/-- For `B ⊆ A`, sending a coset of `K_B` to the coset of its representative modulo `K_A` is
injective. -/
theorem injective_mk_cosetRep_of_subset (h : B ⊆ A) :
    Function.Injective fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦
      (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :=
  Function.LeftInverse.injective (g := Subgroup.quotientMapOfLE (integralOn_antitone h))
    fun q ↦ by rw [Subgroup.quotientMapOfLE_apply_mk, mk_cosetRep]

/-- The representative of a coset of `K_B` is supported on `A ∪ conj A` for `B ⊆ A`. -/
theorem cosetRep_mem_supportedOn_of_subset (h : B ⊆ A)
    (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B) :
    cosetRep q ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) :=
  supportedOn_mono (Set.union_subset_union h (Set.preimage_mono h)) (cosetRep_mem_supportedOn q)

/-- The representatives of the cosets of the level at `A` represent every coset of the level at
`A ∪ conj A` exactly once: the two levels are equal. -/
theorem bijective_mk_cosetRep_union_preimage_conjPlace (A : Set (HeightOneSpectrum (𝓞 E))) :
    Function.Bijective fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∪ conjPlace ⁻¹' A)) := by
  refine ⟨injective_mk_cosetRep_of_subset Set.subset_union_left, fun q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with | H g => ?_
  refine ⟨g, QuotientGroup.eq.2 ?_⟩
  rw [integralOn_union_preimage_conjPlace]
  exact QuotientGroup.eq.1 (mk_cosetRep _)

/-- For every `g ∈ G_f` and every large enough finite set `R` of finite places, the coset `g K_A`
contains the representative of a coset of the level at `A ∩ R`. -/
theorem eventually_mem_range_mk_cosetRep_inter (A : Set (HeightOneSpectrum (𝓞 E)))
    (g : finiteAdelicUnitaryGroup E ι) :
    ∀ᶠ R : Finset (HeightOneSpectrum (𝓞 E)) in atTop,
      (g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) ∈
        Set.range fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ R) ↦
          (cosetRep q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
  have h_finite := eventually_cofinite.1 (eventually_proj_mem_range g)
  filter_upwards [eventually_ge_atTop h_finite.toFinset] with R hR
  set r := cosetRep (g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ R)) with hr_def
  have hr : r⁻¹ * g ∈ integralOn E ι ((A ∩ R) ∪ conjPlace ⁻¹' (A ∩ R)) := by
    rw [integralOn_union_preimage_conjPlace]
    exact QuotientGroup.eq.1 (mk_cosetRep _)
  refine ⟨g, QuotientGroup.eq.2 (mem_integralOn_iff.2 fun w hw ↦ ?_)⟩
  by_cases hwR : w ∈ (A ∩ R) ∪ conjPlace ⁻¹' (A ∩ R)
  · exact mem_integralOn_iff.1 hr w hwR
  · -- Here `r` has component `1` and `g` is integral, as `w` lies outside `R`.
    have hw_notMem : w ∉ R := fun h ↦ hwR (Or.inl ⟨hw, h⟩)
    rw [← hr_def, map_mul, map_inv, proj_cosetRep_of_notMem _ hwR, inv_one, one_mul]
    exact by_contra fun h ↦ hw_notMem (hR (h_finite.mem_toFinset.2 h))

/-! ### The sum over the cosets of a level -/

section Def

variable [AddCommMonoid X] [TopologicalSpace X]

/-- The sum `∑_{q ∈ G_f/K_A} f(r(q))` of a function `f` on `G_f` over the representatives `r(q)`
of the cosets of the level at `A`. -/
def cosetSum (f : finiteAdelicUnitaryGroup E ι → X) (A : Set (HeightOneSpectrum (𝓞 E))) : X :=
  ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, f (cosetRep q)

/-- The defining sum of `cosetSum`. -/
theorem cosetSum_def (f : finiteAdelicUnitaryGroup E ι → X)
    (A : Set (HeightOneSpectrum (𝓞 E))) :
    cosetSum f A = ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, f (cosetRep q) :=
  (rfl)

/-- Over the empty set of places there is one coset, represented by `1`. -/
@[simp]
theorem cosetSum_empty (f : finiteAdelicUnitaryGroup E ι → X) : cosetSum f ∅ = f 1 := by
  have h_one (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι ∅) : cosetRep q = 1 := by
    simpa using cosetRep_mem_supportedOn q
  have : Subsingleton (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι ∅) :=
    ⟨fun q q' ↦ cosetRep_injective ((h_one q).trans (h_one q').symm)⟩
  rw [cosetSum_def, tsum_eq_single ((1 : finiteAdelicUnitaryGroup E ι) :
    finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι ∅) fun q hq ↦ (hq (Subsingleton.elim _ _)).elim,
    h_one]

variable {κ : Type*} {r : κ → finiteAdelicUnitaryGroup E ι}
  (hf : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
    ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A), f (u * k) = f u)
  (hr : ∀ i, r i ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A))
  (hr_bij : Function.Bijective fun i ↦
    (r i : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A))
include hf hr hr_bij

/-- **Independence of the representatives.** Let `f(u k) = f(u)` for `u` supported on `A ∪ conj A`
and `k ∈ K₀` supported there. If the `r i` are supported on `A ∪ conj A` and represent every coset
of `K_A` exactly once, then `cosetSum f A = ∑ i, f(r i)`. -/
theorem cosetSum_eq_tsum : cosetSum f A = ∑' i, f (r i) := by
  rw [cosetSum_def, ← (Equiv.ofBijective _ hr_bij).tsum_eq]
  exact tsum_congr fun i ↦ apply_cosetRep_mk hf (hr i)

/-- Under the hypotheses of `cosetSum_eq_tsum`, the values of `f` at the representatives
`cosetRep q` are summable exactly when its values at the `r i` are. -/
theorem summable_comp_cosetRep_iff :
    Summable (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ f (cosetRep q)) ↔
      Summable fun i ↦ f (r i) := by
  rw [← (Equiv.ofBijective _ hr_bij).summable_iff]
  exact summable_congr fun i ↦ apply_cosetRep_mk hf (hr i)

end Def

/-! ### Sums at unions and at subsets of places -/

section Normed

variable [NormedAddCommGroup X] [CompleteSpace X]
  (hf : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
    ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A), f (u * k) = f u)
include hf

/-- Summability over the cosets of the level at `A` gives summability over the cosets of the level
at every `B ⊆ A`. -/
theorem summable_comp_cosetRep_of_subset (h : B ⊆ A)
    (hs : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ f (cosetRep q)) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦ f (cosetRep q) :=
  (hs.comp_injective (injective_mk_cosetRep_of_subset h)).congr fun q ↦
    apply_cosetRep_mk hf (cosetRep_mem_supportedOn_of_subset h q)

/-- **Sums at growing sets of places.** If `f` is absolutely summable over the cosets of the level
at `A`, the sums at `A ∩ R` tend to the sum at `A` as the finite set `R` of finite places
grows. -/
theorem tendsto_cosetSum_inter
    (hs : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖f (cosetRep q)‖) :
    Tendsto (fun R : Finset (HeightOneSpectrum (𝓞 E)) ↦ cosetSum f (A ∩ R)) atTop
      (𝓝 (cosetSum f A)) := by
  -- The cosets at `A ∩ R` embed in those at `A`, and every coset at `A` is reached for large `R`.
  let incl (R : Finset (HeightOneSpectrum (𝓞 E)))
      (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ R)) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A := cosetRep q
  let F (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) : X := f (cosetRep q)
  have h_sum (R : Finset (HeightOneSpectrum (𝓞 E))) :
      ∑' q, (Set.range (incl R)).indicator F q = cosetSum f (A ∩ R) := by
    rw [← tsum_subtype, tsum_range F (injective_mk_cosetRep_of_subset Set.inter_subset_left),
      cosetSum_def]
    exact tsum_congr fun q ↦
      apply_cosetRep_mk hf (cosetRep_mem_supportedOn_of_subset Set.inter_subset_left q)
  simp only [← h_sum, cosetSum_def f A]
  refine tendsto_tsum_of_dominated_convergence hs (fun q ↦ ?_)
    (.of_forall fun R q ↦ norm_indicator_le_norm_self F q)
  induction q using QuotientGroup.induction_on with | H g => ?_
  exact tendsto_const_nhds.congr' ((eventually_mem_range_mk_cosetRep_inter A g).mono
    fun R hR ↦ (Set.indicator_of_mem hR F).symm)

end Normed

/-- **The sum at a union as a double sum.** Let `A₂` be disjoint from `A₁ ∪ conj A₁`. If `f` is
right invariant under `K₀` on the elements supported on the places of `A₁ ∪ A₂` and their
conjugates, and summable over the cosets of the level at `A₁ ∪ A₂`, then its sum there is
`∑_{q₁} ∑_{q₂} f(r(q₁) r(q₂))`, over the cosets of the levels at `A₁` and at `A₂`. -/
theorem cosetSum_union [NormedAddCommGroup X] [CompleteSpace X]
    (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (hf : ∀ u ∈ supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)), f (u * k) = f u)
    (hs : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ↦
      f (cosetRep q)) :
    cosetSum f (A₁ ∪ A₂) =
      ∑' (q₁ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁)
        (q₂ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂),
        f (cosetRep q₁ * cosetRep q₂) := by
  have h_supp (p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
      (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂)) :
      cosetRep p.1 * cosetRep p.2 ∈ supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)) :=
    mul_mem (cosetRep_mem_supportedOn_of_subset Set.subset_union_left _)
      (cosetRep_mem_supportedOn_of_subset Set.subset_union_right _)
  rw [cosetSum_eq_tsum hf h_supp (bijective_mk_cosetRep_mul h)]
  exact ((summable_comp_cosetRep_iff hf h_supp (bijective_mk_cosetRep_mul h)).1 hs).tsum_prod

/-! ### Multiplicative functions -/

section Multiplicative

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {f : finiteAdelicUnitaryGroup E ι → 𝕜}

/-- **Multiplicativity over the places.** Let `A₂` be disjoint from `A₁ ∪ conj A₁`, and let `f` be
as in `cosetSum_union`. If `f(u v) = f(u) f(v)` for `u` supported on `A₁ ∪ conj A₁` and `v`
supported on `A₂ ∪ conj A₂`, then the sum of `f` at `A₁ ∪ A₂` is the product of its sums at `A₁`
and at `A₂`. -/
theorem cosetSum_union_eq_mul (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (hf : ∀ u ∈ supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)), f (u * k) = f u)
    (hs : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ↦
      f (cosetRep q))
    (hf_mul : ∀ u ∈ supportedOn E ι (A₁ ∪ conjPlace ⁻¹' A₁),
      ∀ v ∈ supportedOn E ι (A₂ ∪ conjPlace ⁻¹' A₂), f (u * v) = f u * f v) :
    cosetSum f (A₁ ∪ A₂) = cosetSum f A₁ * cosetSum f A₂ := by
  simp only [cosetSum_union h hf hs, hf_mul _ (cosetRep_mem_supportedOn _) _
    (cosetRep_mem_supportedOn _), tsum_mul_left, tsum_mul_right, cosetSum_def]

section Stable

variable [DecidableEq (HeightOneSpectrum (𝓞 E))]
  (hA : conjPlace ⁻¹' A = A)
  (hf : ∀ u ∈ supportedOn E ι A, ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι A,
    f (u * k) = f u)
  (hf_one : f 1 = 1)
  (hf_mul : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → ∀ u ∈ supportedOn E ι S, ∀ v ∈ supportedOn E ι T,
    f (u * v) = f u * f v)
  (hs : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖f (cosetRep q)‖)
  {loc : HeightOneSpectrum (𝓞 E) → 𝕜} (h_off : ∀ w ∉ A, loc w = 1)
  (h_pair : ∀ w ∈ A, cosetSum f {w, w.conjPlace} =
    ∏ u ∈ ({w, w.conjPlace} : Finset (HeightOneSpectrum (𝓞 E))), loc u)
include hA hf hf_mul hs h_off h_pair

/-- The step of `cosetSum_inter_image_union`: adding a pair `{w, conj w}` disjoint from `C`
multiplies the sum at `A ∩ C` by the product of `loc` over the pair. -/
private theorem cosetSum_inter_pair_union {w : HeightOneSpectrum (𝓞 E)}
    {C : Finset (HeightOneSpectrum (𝓞 E))} (hw : w ∉ C) (hw' : w.conjPlace ∉ C) :
    cosetSum f (A ∩ ↑({w, w.conjPlace} ∪ C)) =
      (∏ u ∈ ({w, w.conjPlace} : Finset (HeightOneSpectrum (𝓞 E))), loc u) *
        cosetSum f (A ∩ C) := by
  have hA_mem : w.conjPlace ∈ A ↔ w ∈ A := Set.ext_iff.1 hA w
  have hA_union : A ∪ conjPlace ⁻¹' A = A := by rw [hA, Set.union_self]
  rw [Finset.coe_union, Finset.coe_pair, Set.inter_union_distrib_left]
  by_cases hwA : w ∈ A
  · have h_pair_le : ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) ⊆ A :=
      Set.pair_subset hwA (hA_mem.2 hwA)
    have h_union_le := Set.union_subset h_pair_le (Set.inter_subset_left (s := A) (t := C))
    have h_closure {B : Set (HeightOneSpectrum (𝓞 E))} (hB : B ⊆ A) : B ∪ conjPlace ⁻¹' B ⊆ A :=
      (Set.union_subset_union hB (Set.preimage_mono hB)).trans hA_union.subset
    have h_disj : Disjoint ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) (A ∩ C) := by
      rw [Set.disjoint_left]
      rintro u (rfl | rfl) hu
      exacts [hw hu.2, hw' hu.2]
    have h_le := supportedOn_mono (E := E) (ι := ι) (h_closure h_union_le)
    rw [Set.inter_eq_right.2 h_pair_le, ← h_pair w hwA]
    exact cosetSum_union_eq_mul
      (by simpa only [preimage_conjPlace_pair, Set.union_self] using h_disj)
      (fun u hu k hk ↦ hf u (h_le hu) k ⟨hk.1, h_le hk.2⟩)
      (summable_comp_cosetRep_of_subset (by rwa [hA_union]) h_union_le hs.of_norm)
      (hf_mul _ (h_closure h_pair_le) _ (h_closure Set.inter_subset_left)
        (Function.Involutive.disjoint_union_preimage conjPlace_conjPlace
          (by simpa only [preimage_conjPlace_pair, Set.union_self] using h_disj)))
  · have hwA' : w.conjPlace ∉ A := hA_mem.not.2 hwA
    rw [Finset.prod_eq_one (by simp [h_off, hwA, hwA']), one_mul, Set.inter_insert_of_notMem hwA,
      Set.inter_singleton_eq_empty.2 hwA', Set.empty_union]

include hf_one in
/-- The factorization of `cosetSum_eq_of_hasProd` at the places of `A` in the closure under
conjugation of a finite set `R`. -/
private theorem cosetSum_inter_image_union (R : Finset (HeightOneSpectrum (𝓞 E))) :
    cosetSum f (A ∩ ↑(R.image conjPlace ∪ R)) = ∏ u ∈ R.image conjPlace ∪ R, loc u := by
  -- Add the pairs `{w, conj w}` with `w ∈ R` one by one.
  induction R using Finset.induction_on with
  | empty => simp [hf_one]
  | insert w R _ ih =>
    set C := R.image conjPlace ∪ R with hC
    have h_insert : (insert w R).image conjPlace ∪ insert w R = {w, w.conjPlace} ∪ C := by
      ext u
      simp only [hC, Finset.image_insert, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have h_conj (u : HeightOneSpectrum (𝓞 E)) (hu : u ∈ C) : u.conjPlace ∈ C := by
      simp only [hC, Finset.mem_union, Finset.mem_image] at hu ⊢
      rcases hu with ⟨v, hv, rfl⟩ | hu
      · exact Or.inr (by rwa [conjPlace_conjPlace])
      · exact Or.inl ⟨u, hu, rfl⟩
    rw [h_insert]
    by_cases hwC : w ∈ C
    · rwa [Finset.union_eq_right.2 (by simp [Finset.insert_subset_iff, hwC, h_conj w hwC])]
    have hwC' : w.conjPlace ∉ C := fun h ↦ hwC (by simpa using h_conj _ h)
    rw [Finset.prod_union (by simp [hwC, hwC']), ← ih]
    exact cosetSum_inter_pair_union hA hf hf_mul hs h_off h_pair hwC hwC'

end Stable

/-- **Factorization over the places.** Let `f` be a function on `G_f` with `f(1) = 1` which, on the
elements supported on `A ∪ conj A`, is right invariant under `K₀` and multiplicative for disjoint
supports, and let `f` be absolutely summable over the cosets of the level at `A`. If the numbers
`loc w` are `1` for `w ∉ A` and have the unconditional product `P`, and the sum of `f` at each pair
`{w, conj w}` with `w ∈ A` is the product of `loc` over the pair, then the sum of `f` at `A` is
`P`. -/
theorem cosetSum_eq_of_hasProd [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (hf : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        f (u * k) = f u)
    (hf_one : f 1 = 1)
    (hf_mul : ∀ S ⊆ A ∪ conjPlace ⁻¹' A, ∀ T ⊆ A ∪ conjPlace ⁻¹' A, Disjoint S T →
      ∀ u ∈ supportedOn E ι S, ∀ v ∈ supportedOn E ι T, f (u * v) = f u * f v)
    (hs : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖f (cosetRep q)‖)
    {loc : HeightOneSpectrum (𝓞 E) → 𝕜} (h_off : ∀ w ∉ A, loc w = 1)
    (h_pair : ∀ w ∈ A, cosetSum f {w, w.conjPlace} =
      ∏ u ∈ ({w, w.conjPlace} : Finset (HeightOneSpectrum (𝓞 E))), loc u)
    {P : 𝕜} (h_prod : HasProd loc P) : cosetSum f A = P := by
  -- Pass to `B = A ∪ conj A`, which has the same level and is stable under conjugation.
  set B := A ∪ conjPlace ⁻¹' A
  have hB : conjPlace ⁻¹' B = B := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  have hB_union : B ∪ conjPlace ⁻¹' B = B := by rw [hB, Set.union_self]
  have h_bij := bijective_mk_cosetRep_union_preimage_conjPlace (ι := ι) A
  have h_supp (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
      cosetRep q ∈ supportedOn E ι (B ∪ conjPlace ⁻¹' B) := by
    rw [hB_union]
    exact cosetRep_mem_supportedOn q
  have hsB := (summable_comp_cosetRep_iff (f := fun u ↦ ‖f u‖)
    (by rw [hB_union]; exact fun u hu k hk ↦ congrArg _ (hf u hu k hk)) h_supp h_bij).2 hs
  have h_pairB (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ B) : cosetSum f {w, w.conjPlace} =
      ∏ u ∈ ({w, w.conjPlace} : Finset (HeightOneSpectrum (𝓞 E))), loc u := by
    rcases hw with hw | hw
    · exact h_pair w hw
    · simpa only [conjPlace_conjPlace, Set.pair_comm w.conjPlace, Finset.pair_comm w.conjPlace]
        using h_pair _ hw
  rw [cosetSum_def, ← cosetSum_eq_tsum (by rwa [hB_union]) h_supp h_bij]
  refine tendsto_nhds_unique_of_frequently_eq
    (tendsto_cosetSum_inter (by rwa [hB_union]) hsB) h_prod (frequently_atTop.2 fun R ↦ ?_)
  exact ⟨R.image conjPlace ∪ R, Finset.subset_union_right, cosetSum_inter_image_union hB hf hf_one
    hf_mul hsB (fun w hw ↦ h_off w fun h ↦ hw (Or.inl h)) h_pairB R⟩

end Multiplicative

end TauCeti.finiteAdelicUnitaryGroup
