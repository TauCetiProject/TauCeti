/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Huber.Basic
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Rational subsets do not move under small perturbations

**A strengthening of Wedhorn, *Adic Spaces* (arXiv:1910.05934v1), Proposition 7.34.** Wedhorn
assumes a complete Hausdorff affinoid ring; the results here need only a Huber ring `A`. Fix a pair
of definition `(A₀, I)`, a ring of integral elements `A⁺`, a finite numerator set `T` whose ideal
`T · A` is open, and a denominator `s`. There is a basic neighbourhood `Iⁿ` of zero such that
replacing each numerator and the denominator by anything within `Iⁿ` of it leaves the rational
subset unchanged:

```text
R(T'/s') = R(T/s).
```

The perturbed data are not indexed by `T`: `T'` is any finite set each of whose elements is
`Iⁿ`-close to some element of `T` and which has an `Iⁿ`-close element for each of them. That is
what the statement actually needs, and it avoids carrying a bijection `T ≃ T'` — the same set may
be presented with different cardinality after perturbation.

Wedhorn's proposition also asserts that the perturbed ideal `T' · A` is again open, so that
`(T', s')` is a presentation of a rational subset. That clause does use completeness; it is
`TauCeti.Huber.exists_mem_nhds_forall_isOpen_span_of_sub_mem`.

The same estimate settles a second way of leaving a rational subset where it is: *enlarging* the
numerator set by elements too small to matter. Along a continuous homomorphism `φ : A → B` of
Huber rings, a rational subset `R(T/s)` of `Spa(B, B⁺)` with `T · B` open admits a finite `D ⊆ A`
spanning an open ideal of `A` whose image may be adjoined to `T` for free.

A third form measures the perturbation relatively to the perturbed element, and separately at each
point: if one numerator `c` is kept and every other element `a` of the presentation is replaced by
some `g a` with `v(a - g a) < max(v(g a), v(c))` at every point `v`, the rational subset does not
change. This is the form that approximation lemmas for perfectoid rings provide.

## Main results

* `TauCeti.ValuationSpectrum.valuation_lt_of_mem_idealImage` : elements of a sufficiently small
  basic neighbourhood have value strictly below the rational subset's denominator.
* `TauCeti.ValuationSpectrum.exists_forall_rationalSubset_eq_of_sub_mem_idealImage` : Proposition
  7.34, with the perturbation measured by an explicit power of the ideal of definition.
* `TauCeti.ValuationSpectrum.exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem` : the same
  statement over a Huber ring, with the perturbation measured by a neighbourhood of zero and no
  pair of definition in sight.
* `TauCeti.ValuationSpectrum.exists_subset_rationalSubset_image_eq_of_denseRange` : approximate
  a rational presentation along a dense function while retaining prescribed small numerators.
* `TauCeti.ValuationSpectrum.exists_pow_mem_rationalSubset_image_eq_of_denseRange` : the case of a
  dense multiplicative map from a monoid, with a power of an element whose image is topologically
  nilpotent among the numerators. It applies to polynomial subrings of Tate algebras.
* `TauCeti.ValuationSpectrum.exists_isOpen_span_rationalSubset_union_image_eq` : a rational subset
  is unchanged by adjoining the image of a suitable finite set spanning an open ideal of the
  source of a continuous homomorphism.
* `TauCeti.ValuationSpectrum.rationalSubset_insert_image_eq_of_valuation_sub_lt_max` : a rational
  subset with a distinguished numerator `c` is unchanged when the denominator and the other
  numerators are perturbed by less than the maximum of their value and the value of `c`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definition 7.29,
  Proposition 7.34, and the enlargement of a numerator set carried out in the proof of
  Proposition 8.2(2).
-/

public section

namespace TauCeti.ValuationSpectrum

open Filter Topology TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- Membership in a rational subset, phrased with the canonical valuation of the point rather
than with its valuative relation. -/
private theorem mem_rationalSubset_iff_valuation (Aplus : Subring A) (T : Finset A) (s : A)
    (v : Spv A) :
    v ∈ rationalSubset Aplus T s ↔
      v ∈ spa Aplus ∧ (∀ t ∈ T, v.valuation t ≤ v.valuation s) ∧ v.valuation s ≠ 0 := by
  rw [mem_rationalSubset_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun t _ ↦ (valuation_le_iff v t s).symm
  · exact ⟨fun h h0 ↦ h ((valuation_le_iff v s 0).mp (by simp [h0])),
      fun h h' ↦ h (by simpa using (valuation_le_iff v s 0).mpr h')⟩

omit [TopologicalSpace A] in
/-- The ultrametric triangle inequality, in the form used to compare a numerator with a
perturbed partner: `v x` is at most the larger of `v y` and the displacement `v (x - y)`. -/
private theorem valuation_le_max_sub (v : Spv A) (x y : A) :
    v.valuation x ≤ max (v.valuation y) (v.valuation (x - y)) := by
  have he : y + (x - y) = x := by ring
  calc v.valuation x = v.valuation (y + (x - y)) := by rw [he]
    _ ≤ max (v.valuation y) (v.valuation (x - y)) := Valuation.map_add _ _ _

/-- **A neighbourhood of zero is strictly dominated by the denominator of a rational subset.**
If the numerator ideal `T · A` supplies the decomposition of
`TauCeti.Huber.PairOfDefinition.exists_forall_mem_idealImage_exists_sum_eq` in degree `n`, then
at a continuous point at which every `t ∈ T` is dominated by a nonzero `v s`, every element of
`Iⁿ` has value strictly below `v s`.

The hypothesis is the decomposition itself rather than the openness of `T · A`, because
`TauCeti.ValuationSpectrum.exists_forall_rationalSubset_eq_of_sub_mem_idealImage` applies the
estimate with two different denominators and one fixed exponent. -/
theorem valuation_lt_of_mem_idealImage (P : PairOfDefinition A) {T : Finset A} {n : ℕ}
    (hdec : ∀ a ∈ P.idealImage n, ∃ w : A → A,
      (∀ t ∈ T, w t ∈ P.idealImage 1) ∧ ∑ t ∈ T, t * w t = a)
    {v : Spv A} (hv : v.IsContinuous) {s : A} (hs : v.valuation s ≠ 0)
    (hle : ∀ t ∈ T, v.valuation t ≤ v.valuation s) {a : A} (ha : a ∈ P.idealImage n) :
    v.valuation a < v.valuation s := by
  obtain ⟨w, hw, hsum⟩ := hdec a ha
  rw [← hsum]
  refine Valuation.map_sum_lt _ hs fun t ht ↦ ?_
  have h1 : v.valuation (w t) < 1 :=
    ((isContinuous_def v).mp hv).lt_one_of_isTopologicallyNilpotent
      (P.isTopologicallyNilpotent_of_mem_idealImage one_ne_zero (hw t ht))
  calc v.valuation (t * w t) = v.valuation t * v.valuation (w t) := map_mul _ _ _
    _ ≤ v.valuation s * v.valuation (w t) := mul_le_mul' (hle t ht) le_rfl
    _ < v.valuation s := mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hs) h1

open scoped Classical in
/-- **A rational subset does not move under relative perturbations above a fixed numerator.** Let
`c` be a numerator, and replace the denominator `s` and every other numerator `t ∈ T` by `g s` and
`g t`, where `v(a - g a) < max(v(g a), v(c))` for all `v ∈ Spa(A, A⁺)` and all `a ∈ T ∪ {s}`. Then
`R((g(T) ∪ {c}) / g(s)) = R((T ∪ {c}) / s)`. The size of the perturbation may vary with `v`. -/
theorem rationalSubset_insert_image_eq_of_valuation_sub_lt_max (Aplus : Subring A) (T : Finset A)
    (s c : A) (g : A → A)
    (hg : ∀ v ∈ spa Aplus, ∀ a ∈ insert s T,
      v.valuation (a - g a) < max (v.valuation (g a)) (v.valuation c)) :
    rationalSubset Aplus (insert c (T.image g)) (g s) = rationalSubset Aplus (insert c T) s := by
  ext v
  rw [mem_rationalSubset_iff_valuation, mem_rationalSubset_iff_valuation]
  refine and_congr_right fun hv ↦ ?_
  obtain ⟨hs, hT⟩ := (Finset.forall_mem_insert _ _ _).mp (hg v hv)
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
  by_cases hc : v.valuation c ≤ v.valuation s ∨ v.valuation c ≤ v.valuation (g s)
  · -- both denominators have the same value, which is at least `v c`
    have hss := v.valuation.map_eq_of_sub_lt_max hs hc
    have hcs : v.valuation c ≤ v.valuation s := hc.elim id fun h ↦ h.trans_eq hss.symm
    rw [← hss]
    refine and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
    exact (v.valuation.map_le_iff_of_sub_lt_max (hT t ht) hcs).symm
  · -- neither denominator dominates `c`
    rw [not_or] at hc
    exact iff_of_false (fun h ↦ hc.2 h.1.1) fun h ↦ hc.1 h.1.1

variable [IsTopologicalRing A]

/-- **A strengthening of Wedhorn Proposition 7.34.** Wedhorn assumes a complete Hausdorff
affinoid ring; here, for a numerator set `T` in a Huber ring with `T · A` open, there is an
exponent `n` such that perturbing the numerators and the denominator inside the basic
neighbourhood `Iⁿ` of zero does not change the rational subset.

The two matching hypotheses say that `T'` and `T` are `Iⁿ`-close as *sets*: every perturbed
numerator is near an original one and conversely. No hypothesis is placed on `T' · A`, and `A` is
not assumed complete. -/
theorem exists_forall_rationalSubset_eq_of_sub_mem_idealImage (P : PairOfDefinition A)
    (Aplus : Subring A)
    (T : Finset A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    ∃ n : ℕ, ∀ (T' : Finset A) (s' : A),
      (∀ t ∈ T, ∃ u ∈ T', t - u ∈ P.idealImage n) →
      (∀ u ∈ T', ∃ t ∈ T, u - t ∈ P.idealImage n) →
      s - s' ∈ P.idealImage n →
      rationalSubset Aplus T' s' = rationalSubset Aplus T s := by
  classical
  obtain ⟨n, hn⟩ :=
    P.exists_forall_mem_idealImage_exists_sum_eq T (hT.mem_nhds (Ideal.span _).zero_mem) 1
  refine ⟨n, fun T' s' hTT' hT'T hss' ↦ ?_⟩
  choose! u hu hδ using hTT'
  ext v
  rw [mem_rationalSubset_iff_valuation, mem_rationalSubset_iff_valuation]
  constructor
  · rintro ⟨hspa, hT'le, hs'⟩
    have hv : v.IsContinuous := ((mem_spa_iff _ _).mp hspa).1
    -- every displacement is strictly below `v s'`, by a maximality argument
    have hsmall : ∀ t ∈ T, v.valuation (t - u t) < v.valuation s' := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t₁, ht₁, hge⟩ := hcon
      obtain ⟨t₀, ht₀, hmax⟩ :=
        T.exists_max_image (fun t ↦ v.valuation (t - u t)) ⟨t₁, ht₁⟩
      have hge₀ : v.valuation s' ≤ v.valuation (t₀ - u t₀) := hge.trans (hmax t₁ ht₁)
      have hγ0 : v.valuation (t₀ - u t₀) ≠ 0 := fun h ↦ hs' (le_antisymm (h ▸ hge₀) zero_le)
      have hTγ : ∀ t ∈ T, v.valuation t ≤ v.valuation (t₀ - u t₀) := fun t ht ↦
        (valuation_le_max_sub v t (u t)).trans
          (max_le ((hT'le (u t) (hu t ht)).trans hge₀) (hmax t ht))
      exact absurd (valuation_lt_of_mem_idealImage P hn hv hγ0 hTγ (hδ t₀ ht₀)) (lt_irrefl _)
    have hTle : ∀ t ∈ T, v.valuation t ≤ v.valuation s' := fun t ht ↦
      (valuation_le_max_sub v t (u t)).trans
        (max_le (hT'le (u t) (hu t ht)) (hsmall t ht).le)
    have hss : v.valuation s = v.valuation s' := by
      have he : s' + (s - s') = s := by ring
      rw [← he]
      exact Valuation.map_add_eq_of_lt_left _
        (valuation_lt_of_mem_idealImage P hn hv hs' hTle hss')
    exact ⟨hspa, fun t ht ↦ hss ▸ hTle t ht, hss ▸ hs'⟩
  · rintro ⟨hspa, hTle, hs⟩
    have hv : v.IsContinuous := ((mem_spa_iff _ _).mp hspa).1
    have hlt : ∀ a ∈ P.idealImage n, v.valuation a < v.valuation s :=
      fun a ha ↦ valuation_lt_of_mem_idealImage P hn hv hs hTle ha
    have hss : v.valuation s' = v.valuation s := by
      have he : s - (s - s') = s' := by ring
      rw [← he]
      exact Valuation.map_sub_eq_of_lt_left _ (hlt _ hss')
    refine ⟨hspa, fun y hy ↦ ?_, hss ▸ hs⟩
    obtain ⟨t, ht, hyt⟩ := hT'T y hy
    exact hss ▸ (valuation_le_max_sub v y t).trans (max_le (hTle t ht) (hlt _ hyt).le)

/-- **A generalization of Wedhorn Proposition 7.34.** The source assumes a complete Hausdorff
affinoid ring; this theorem shows that, already over a Huber ring, a rational subset with open
numerator ideal is unchanged by perturbing its defining data inside a suitable neighbourhood of
zero.

This is the form the later theory uses: no pair of definition appears, so the neighbourhood is
the only datum a caller has to produce. -/
theorem exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem [IsHuberRing A]
    (Aplus : Subring A)
    (T : Finset A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    ∃ V ∈ 𝓝 (0 : A), ∀ (T' : Finset A) (s' : A),
      (∀ t ∈ T, ∃ u ∈ T', t - u ∈ V) →
      (∀ u ∈ T', ∃ t ∈ T, u - t ∈ V) →
      s - s' ∈ V →
      rationalSubset Aplus T' s' = rationalSubset Aplus T s := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨n, hn⟩ :=
    exists_forall_rationalSubset_eq_of_sub_mem_idealImage P Aplus T hT s
  exact ⟨(P.idealImage n : Set A),
    (P.isOpen_idealImage n).mem_nhds (P.idealImage n).zero_mem, hn⟩

open scoped Classical in
/-- Suppose a function into a Huber ring has dense range and some member of a family of finite
sets maps into each neighbourhood of zero. Every rational presentation with open numerator ideal
has an equivalent presentation in the range whose numerators include the image of such a set. -/
theorem exists_subset_rationalSubset_image_eq_of_denseRange [IsHuberRing A] {R ι : Type*}
    {φ : R → A} (hφ : DenseRange φ) (S : ι → Finset R)
    (hS : ∀ V ∈ 𝓝 (0 : A), ∃ i, ∀ x ∈ S i, φ x ∈ V) (Aplus : Subring A)
    (T : Finset A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    ∃ (i : ι) (G : Finset R) (p : R), S i ⊆ G ∧
      rationalSubset Aplus (G.image φ) (φ p) = rationalSubset Aplus T s := by
  classical
  obtain ⟨V, hV, hpert⟩ :=
    exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem Aplus (insert 0 T)
      (by simpa using hT) s
  obtain ⟨i, hi⟩ := hS V hV
  obtain ⟨G, p, hG, hTG, hGT, hs⟩ :=
    hφ.exists_finset_superset_forall_sub_mem hV (Finset.mem_insert_self 0 T) (S i) hi s
  refine ⟨i, G, p, hG, ?_⟩
  rw [hpert (G.image φ) (φ p) (by simpa using hTG) (by simpa using hGT) hs,
    rationalSubset_insert_of_forall_vle Aplus T s 0 fun v _ ↦ v.toValuativeRel.zero_vle s]

open scoped Classical in
/-- For a dense multiplicative map from a monoid to a Huber ring, any rational presentation with
open numerator ideal has an equivalent presentation using images of monoid elements. The numerators
can include a power of any prescribed element whose image is topologically nilpotent. -/
theorem exists_pow_mem_rationalSubset_image_eq_of_denseRange [IsHuberRing A] {R F : Type*}
    [Monoid R] [FunLike F R A] [MulHomClass F R A] (φ : F) (hφ : DenseRange φ) {u : R}
    (hnu : IsTopologicallyNilpotent (φ u)) (Aplus : Subring A)
    (T : Finset A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    ∃ (n : ℕ) (G : Finset R) (p : R), u ^ n ∈ G ∧
      rationalSubset Aplus (G.image φ) (φ p) = rationalSubset Aplus T s := by
  obtain ⟨n, G, p, hG, heq⟩ :=
    exists_subset_rationalSubset_image_eq_of_denseRange hφ (fun n : ℕ ↦ {u ^ (n + 1)}) (by
      intro V hV
      obtain ⟨n, hn⟩ := (((tendsto_add_atTop_iff_nat 1).mpr hnu).eventually_mem hV).exists
      exact ⟨n, by simpa [map_pow_succ] using hn⟩) Aplus T hT s
  exact ⟨n + 1, G, p, Finset.singleton_subset_iff.mp hG, heq⟩

open scoped Classical in
/-- **A rational subset absorbs the image of a small enough open-spanning finite set.** Along a
continuous homomorphism `φ : A → B` of Huber rings, a rational subset `R(T/s)` of `Spa(B, B⁺)`
whose numerator ideal `T · B` is open admits a finite `D ⊆ A` spanning an open ideal of `A` whose
image may be adjoined to the numerators for free:

```text
R((T ∪ φ(D))/s) = R(T/s).
```

Wedhorn carries out this enlargement inside the proof of Proposition 8.2(2). Neither ring is
assumed Tate, complete or Noetherian, and nothing is assumed relating the ideals of definition
of `A` and `B`: the ideal `D · A` is open for reasons internal to `A`. -/
theorem exists_isOpen_span_rationalSubset_union_image_eq [IsHuberRing A] {B : Type*} [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {φ : A →+* B} (hφ : Continuous φ)
    (Bplus : Subring B) (T : Finset B) (hT : IsOpen (Ideal.span (T : Set B) : Set B)) (s : B) :
    ∃ D : Finset A, IsOpen (Ideal.span (D : Set A) : Set A) ∧
      rationalSubset Bplus (T ∪ D.image φ) s = rationalSubset Bplus T s := by
  -- `0` is adjoined to the numerators before the perturbation theorem is applied and removed
  -- again afterwards. It is there because that theorem compares two presentations elementwise
  -- in both directions, and `0` is the element each adjoined `φ d` is close to; removing it
  -- costs nothing, since `v 0 ≤ v s` holds at every point.
  obtain ⟨V, hV, hpert⟩ :=
    exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem Bplus (insert 0 T) (by simpa using hT) s
  obtain ⟨D, hD, hDopen⟩ :=
    exists_finset_subset_isOpen_span <| hφ.continuousAt.preimage_mem_nhds <| map_zero φ ▸ hV
  refine ⟨D, hDopen, ?_⟩
  have h0 : (0 : B) ∈ V := mem_of_mem_nhds hV
  have h := hpert (insert 0 (T ∪ D.image φ)) s (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨(0 : B), Finset.mem_insert_self 0 _, by simpa using h0⟩
    · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_union_left _ ht), by simpa using h0⟩) (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨(0 : B), Finset.mem_insert_self 0 T, by simpa using h0⟩
    rcases Finset.mem_union.mp hu with hu | hu
    · exact ⟨u, Finset.mem_insert_of_mem hu, by simpa using h0⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨(0 : B), Finset.mem_insert_self 0 T, by simpa using hD hd⟩) (by simpa using h0)
  rw [rationalSubset_insert_of_forall_vle Bplus (T ∪ D.image φ) s 0
      (fun v _ ↦ v.toValuativeRel.zero_vle s),
    rationalSubset_insert_of_forall_vle Bplus T s 0
      (fun v _ ↦ v.toValuativeRel.zero_vle s)] at h
  exact h

end TauCeti.ValuationSpectrum

end
