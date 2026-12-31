/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

import TauCeti.RingTheory.Valuation.SpanPow
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Presentation

/-!
# Rational subsets of the adic spectrum


**The set-level constructions beneath Wedhorn, *Adic Spaces* (arXiv:1910.05934v1),
Definition 7.29 and Remark 7.30.**

For a finite numerator set `T` and a denominator `s`, the rational subset is the trace on
`spa A⁺` of the basic open `Spv(A)(T/s)`:

```text
R(T/s) = {v ∈ spa A⁺ | v(t) ≤ v(s) ≠ 0 for every t ∈ T} = spa A⁺ ∩ Spv(A)(T/s).
```

As with `spa` itself, the definition is stated for arbitrary data: no hypothesis relates the
topology of `A` to its ring operations, the subring is arbitrary, and Wedhorn's standing
condition that the ideal `T · A` be open is not assumed. It is Wedhorn's rational subset of
`Spa (A, A⁺)` under his hypotheses (a Huber ring, a ring of integral elements, `T · A` open);
the open-ideal condition enters only in the results that need it — pseudouniformiser
normalization here, and downstream in Wedhorn's admissibility setting, the basis claims of
Definition 7.29, and the quasi-compactness of Theorem 7.35. The generalized unit-ideal
standard-cover theorem itself requires no openness hypothesis.

The exported interface of the definition, the normalizations and the intersection identity
inherited from `Spv(A)(T/s)`, the whole-space case, containment in `spa A⁺`, and relative
openness in the subspace all hold with no extra hypotheses. The file also proves the forward
standard-cover implication of Corollary 7.53.

On the intersection identity, writing `Uᵢ = insert sᵢ Tᵢ` for each numerator set augmented by
its own denominator (which costs nothing, by `rationalSubset_insert_self`),

```text
R(T₁/s₁) ∩ R(T₂/s₂) = R(U₁U₂ / s₁s₂).
```

The augmentation is essential: with the bare products `T₁T₂` the identity is false — for
`T₁ = {t}` and `T₂ = ∅` the right-hand side would forget the condition `v(t) ≤ v(s₁)`. This
identity is the set-level half of Wedhorn's Remark 7.30(5); his full statement also says the
right-hand pair is again *admissible* (`U₁U₂ · A` open), which belongs to the open-ideal
layer deferred above.

## Main definitions

* `TauCeti.ValuationSpectrum.rationalSubset` : the rational subset `R(T/s)` of `spa A⁺`, as a
  `Set (Spv A)`.

## Main results

* `TauCeti.ValuationSpectrum.rationalSubset_def` and
  `TauCeti.ValuationSpectrum.mem_rationalSubset_iff` : the set-level and membership-level
  characterizations — the definition is not exposed across the module boundary, so these two
  are the exported interface, as for `spa_def`/`mem_spa_iff`.
* `TauCeti.ValuationSpectrum.rationalSubset_subset_spa` : every rational subset is contained
  in the adic spectrum.
* `TauCeti.ValuationSpectrum.trivialSection_mem_rationalSubset_iff` : the trivial valuation of a
  prime `𝔭` lies in `R(T/s)` exactly when `𝔭` is open and `s ∉ 𝔭`.
* `TauCeti.ValuationSpectrum.rationalSubset_subset_rationalSubset_of_subset` : the rational
  subset is antitone in its numerator set.
* `TauCeti.ValuationSpectrum.rationalSubset_mul_subset_rationalSubset` : refining a
  presentation by a cofactor shrinks the rational subset.
* `TauCeti.ValuationSpectrum.rationalSubset_subset_rationalSubset_of_le` : refinement of bundled
  presentations shrinks the rational subset.
* `TauCeti.ValuationSpectrum.rationalSubset_union_of_forall_vle` and
  `TauCeti.ValuationSpectrum.rationalSubset_insert_of_forall_vle` : numerators already
  dominated by the denominator throughout `R(T/s)` may be adjoined to `T` without changing the
  subset, a finite set of them at a time or one at a time.
* `TauCeti.ValuationSpectrum.rationalSubset_insert_self` : the denominator may be inserted
  among the numerators.
* `TauCeti.ValuationSpectrum.rationalSubset_image_mul_right` : multiplying every numerator and
  the denominator by the same unit does not change the rational subset.
* `TauCeti.ValuationSpectrum.basicOpenFinset_image_pow` and
  `TauCeti.ValuationSpectrum.rationalSubset_image_pow` : raising the numerators and denominator
  to a common positive power preserves the basic open and its restriction to the adic spectrum.
* `mem_spaBasicOpen_one_iff` and `isTopologicalBasis_spaBasicOpen_one` : over a field, the
  opens requiring a finite set to lie in the valuation subring form a basis.
* `TauCeti.ValuationSpectrum.rationalSubset_singleton_one` and
  `TauCeti.ValuationSpectrum.spaBasicOpen_singleton_one` : the whole spectrum is the
  rational subset `R({1}/1)` — Wedhorn's "`Spa (A, A⁺)` itself is rational".
* `TauCeti.ValuationSpectrum.mem_rationalSubset_singleton_one_iff` : `R({1}/s)` is the locus
  `v(s) ≥ 1`.
* `TauCeti.ValuationSpectrum.val_preimage_rationalSubset` : on the subtype `spa A⁺`, a
  rational subset is just the trace of its ambient basic open.
* `TauCeti.ValuationSpectrum.isOpen_val_preimage_rationalSubset` : a rational subset is
  relatively open in the subspace `spa A⁺`.
* `TauCeti.ValuationSpectrum.rationalSubset_inter` : the intersection identity above — the
  set-level half of Remark 7.30(5).
* `TauCeti.ValuationSpectrum.rationalSubset_eq_biInter_singleton` : over a nonempty `T`, a
  rational subset is the intersection of its one-numerator pieces `R({t}/s)`, the decomposition
  a refinement to a standard rational cover consumes.
* `TauCeti.ValuationSpectrum.exists_refinement_of_subset` : the re-presentation step of Wedhorn
  §8.2 — from `R(T'/s') ⊆ R(T/s)`, a presentation `R(T''/(s · s'))` of the smaller subset whose
  denominator has each original denominator as a factor and whose numerators contain `t · s'` for
  `t ∈ T` and `t' · s` for `t' ∈ T'`. Constructing a restriction map needs one further, algebraic
  input beyond these, the standing `HasDenominatorPower` hypothesis for the new pair, which this
  file does not supply.
* `TauCeti.ValuationSpectrum.mem_rationalSubset_of_mem_span_of_valuation_ne_zero` :
  the standard rational subsets cover every point whose support does not contain the span of `T`.
* `TauCeti.ValuationSpectrum.spa_eq_biUnion_rationalSubset_of_span_eq_top` : a finite set
  generating the unit ideal gives a standard rational cover, the forward implication of
  Corollary 7.53.
* `Subring.exists_rationalSubset_eq_insert_pseudoUniformizer_pow` : over a ring with separately
  continuous multiplication and a pseudouniformiser `ϖ`, every rational subset with open numerator
  ideal can be presented as `R((insert (ϖ ^ N) T) / s)` with `insert (ϖ ^ N) T ⊆ Aplus` and
  `s ∈ Aplus` for a given open subring `Aplus`.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.29, Remark 7.30, and
  Corollary 7.53.
* AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`,
  `projects/AdicSpaces/Adic spaces/RationalSubsets.lean`, is a prior formalisation of this
  material and was consulted. It develops the same statements around a
  standalone `rationalOpen` and an existential `IsRationalSubset` predicate, with the
  intersection identity conditioned on each denominator lying in its numerator set and the
  same insert-absorption discharging that condition. Here the rational subset is instead the
  trace of the merged `Spv A`-level `basicOpenFinset`, so the identities are inherited from
  `basicOpenFinset_insert_self` and `basicOpenFinset_inter` rather than reproved; no proof code
  is taken from that file.
* `rationalSubset_eq_biInter_singleton` is adapted from a *different* AINTLIB file and revision:
  commit `37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c`,
  `projects/AdicSpaces/Adic spaces/LaurentRefinementCore.lean`, theorem
  `rationalOpen_eq_iInter_singleton` (line 48). The statement is restated for this repository's
  API — that development spells the object `rationalOpen`, takes `A⁺` from a `[PlusSubring A]`
  instance and carries the `spa` conjunct inline, whereas `rationalSubset` takes
  `(Aplus : Subring A)` explicitly and cuts inside `spa Aplus` — but the *proof* follows the
  source closely: the same `ext`/`constructor` split, the same three-part destructuring, and the
  same use of a witness from `hT` to transport the two `t`-independent conditions. Only the
  unfolding step differs, `mem_rationalSubset_iff` here against `rationalOpen` there.
-/

public section

namespace TauCeti.ValuationSpectrum

open _root_.TopologicalSpace

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- The rational subset `R(T/s)` of the adic spectrum: the trace on `spa A⁺` of the basic open
`Spv(A)(T/s)`. Under Wedhorn's hypotheses — a Huber ring, a ring of integral elements, and the
ideal `T · A` open — this is his Definition 7.29; the definition itself asks for none of them,
and the open-ideal condition matters only for results such as Wedhorn's admissibility setting
or the basis claims, not for the definition nor the generalized unit-ideal cover. -/
def rationalSubset (Aplus : Subring A) (T : Finset A) (s : A) : Set (Spv A) :=
  spa Aplus ∩ basicOpenFinset T s

/-- The set-level characterization of a rational subset. The definition is not exposed across
the module boundary, so this equation is how consumers apply set-level results to
`rationalSubset` — for instance `rationalSubset_def _ _ _ ▸ Set.inter_subset_left` for the
containment in `spa A⁺`, which `rationalSubset_subset_spa` records. -/
theorem rationalSubset_def (Aplus : Subring A) (T : Finset A) (s : A) :
    rationalSubset Aplus T s = spa Aplus ∩ basicOpenFinset T s := (rfl)

/-- Membership in `R(T/s)`: a point of the adic spectrum where every numerator is dominated by
the denominator and the denominator is not in the support. -/
@[simp]
theorem mem_rationalSubset_iff (Aplus : Subring A) (T : Finset A) (s : A) (v : Spv A) :
    v ∈ rationalSubset Aplus T s ↔
      v ∈ spa Aplus ∧ (∀ t ∈ T, v.toValuativeRel.vle t s) ∧ ¬ v.toValuativeRel.vle s 0 := by
  rw [rationalSubset_def, Set.mem_inter_iff, mem_basicOpenFinset_iff]

/-- Every rational subset is contained in the adic spectrum. -/
theorem rationalSubset_subset_spa (Aplus : Subring A) (T : Finset A) (s : A) :
    rationalSubset Aplus T s ⊆ spa Aplus :=
  rationalSubset_def Aplus T s ▸ Set.inter_subset_left

/-- The trivial valuation of a prime `𝔭` lies in the rational subset `R(T/s)` exactly when `𝔭` is
open and `s ∉ 𝔭`. Its values are `0` and `1`, so the numerator conditions `v(t) ≤ v(s)` hold as
soon as `v(s) = 1`. High priority so that `simp` uses this rather than unfolding membership with
`mem_rationalSubset_iff`. -/
@[simp high]
theorem trivialSection_mem_rationalSubset_iff (Aplus : Subring A) (T : Finset A) (s : A)
    (p : PrimeSpectrum A) :
    trivialSection p ∈ rationalSubset Aplus T s ↔ IsOpen (p.asIdeal : Set A) ∧ s ∉ p.asIdeal := by
  simp only [mem_rationalSubset_iff, trivialSection_mem_spa_iff, trivialSection_vle_iff,
    p.asIdeal.zero_mem, not_true_eq_false, or_false]
  tauto

/-- **The containment criterion for rational subsets.** One rational subset is contained in
another exactly when, at every point of the smaller, the larger one's numerators are dominated
by its denominator and that denominator is off the support.

Containment in `spa A⁺` is automatic on both sides, so it drops out of the criterion: only the
`T`-over-`s` conditions are left to check. This is the set-level input to Wedhorn's comparison of
two presentations (§8.2) — it says *which* valuation-theoretic facts a containment gives you,
leaving the passage from those facts to invertibility of `s` and power-boundedness of `t/s` in
the coordinate ring as a separate, genuinely algebraic step. -/
theorem rationalSubset_subset_rationalSubset_iff (Aplus : Subring A) (T T' : Finset A)
    (s s' : A) :
    rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s ↔
      ∀ v ∈ rationalSubset Aplus T' s',
        (∀ t ∈ T, v.toValuativeRel.vle t s) ∧ ¬ v.toValuativeRel.vle s 0 := by
  constructor
  · intro h v hv
    exact ((mem_rationalSubset_iff Aplus T s v).mp (h hv)).2
  · intro h v hv
    exact (mem_rationalSubset_iff Aplus T s v).mpr
      ⟨rationalSubset_subset_spa Aplus T' s' hv, (h v hv).1, (h v hv).2⟩

/-- **Enlarging the numerator set shrinks the rational subset.** Each numerator carries one
domination condition, so asking for more of them can only cut the subset down. This is the
containment that makes Wedhorn's chain of Remark 7.55 descend. -/
theorem rationalSubset_subset_rationalSubset_of_subset (Aplus : Subring A) {T T' : Finset A}
    (h : T ⊆ T') (s : A) :
    rationalSubset Aplus T' s ⊆ rationalSubset Aplus T s := fun v hv ↦ by
  rw [mem_rationalSubset_iff] at hv ⊢
  exact ⟨hv.1, fun t ht ↦ hv.2.1 t (h ht), hv.2.2⟩

/-- **Refining a presentation shrinks the rational subset.** If a cofactor `r` carries every
numerator of `T` into `T'`, then `R(T'/(s · r)) ⊆ R(T/s)`: at a point of the smaller subset `r` is
off the support, so it cancels from `v(t · r) ≤ v(s · r)`. This is the containment behind a
refinement of presentations, whose restriction map goes from `A⟨T/s⟩` to `A⟨T'/(s · r)⟩`. -/
theorem rationalSubset_mul_subset_rationalSubset (Aplus : Subring A) {T T' : Finset A} {s r : A}
    (hT : ∀ t ∈ T, t * r ∈ T') :
    rationalSubset Aplus T' (s * r) ⊆ rationalSubset Aplus T s := fun v hv ↦ by
  rw [mem_rationalSubset_iff] at hv ⊢
  have h {t : A} (ht : v.toValuativeRel.vle (t * r) (s * r)) : v ∈ basicOpen t s :=
    basicOpen_mul_subset r t s <| by
      rw [mem_basicOpen_iff, mul_comm r t, mul_comm r s]
      exact ⟨ht, hv.2.2⟩
  exact ⟨hv.1, fun t ht ↦ ((mem_basicOpen_iff _ _ _).mp (h (hv.2.1 _ (hT t ht)))).1,
    ((mem_basicOpen_iff _ _ _).mp (h (v.toValuativeRel.vle_refl _))).2⟩

/-- **A refinement of presentations shrinks the rational subset**: if `q` refines `p`, then
`R(q) ⊆ R(p)`. -/
theorem rationalSubset_subset_rationalSubset_of_le {P : TauCeti.Huber.PairOfDefinition A}
    (Aplus : Subring A) {p q : P.Presentation} (h : p ≤ q) :
    rationalSubset Aplus q.num q.den ⊆ rationalSubset Aplus p.num p.den := by
  obtain ⟨r, hr, hT⟩ := TauCeti.Huber.PairOfDefinition.Presentation.le_def.mp h
  rw [hr]
  exact rationalSubset_mul_subset_rationalSubset Aplus hT

open scoped Classical in
/-- Inserting the denominator among the numerators changes nothing — Wedhorn's "one may
replace `T` by `T ∪ {s}`" (Definition 7.29). -/
@[simp]
theorem rationalSubset_insert_self (Aplus : Subring A) (T : Finset A) (s : A) :
    rationalSubset Aplus (insert s T) s = rationalSubset Aplus T s := by
  rw [rationalSubset_def, rationalSubset_def, basicOpenFinset_insert_self]

open scoped Classical in
/-- **Numerators dominated by the denominator may be adjoined for free.** If every element of
`T'` is dominated by `s` at every point of `R(T/s)`, then adjoining all of `T'` to the
numerators leaves the rational subset unchanged.

Only `T'` is constrained, and only where it has to be: nothing is asked of the ideal `T' · A`,
and the domination is required at the points of `R(T/s)` alone rather than throughout
`spa A⁺`. The one-numerator case is `rationalSubset_insert_of_forall_vle`. -/
theorem rationalSubset_union_of_forall_vle (Aplus : Subring A) (T T' : Finset A) (s : A)
    (hT' : ∀ u ∈ T', ∀ v ∈ rationalSubset Aplus T s, v.toValuativeRel.vle u s) :
    rationalSubset Aplus (T ∪ T') s = rationalSubset Aplus T s := by
  grind [mem_rationalSubset_iff]

open scoped Classical in
/-- **A numerator dominated by the denominator may be adjoined for free.** If every point of
`R(T/s)` satisfies `v(u) ≤ v(s)`, then adjoining `u` to the numerators does not change the
rational subset.

This is the step that closes Wedhorn's chain of Remark 7.55 at `Xₙ = U`: the whole point of
choosing `u` dominated by `s` on `U` is that the extra numerator condition it contributes is
already satisfied there. -/
theorem rationalSubset_insert_of_forall_vle (Aplus : Subring A) (T : Finset A) (s u : A)
    (hu : ∀ v ∈ rationalSubset Aplus T s, v.toValuativeRel.vle u s) :
    rationalSubset Aplus (insert u T) s = rationalSubset Aplus T s := by
  rw [Finset.insert_eq, Finset.union_comm]
  exact rationalSubset_union_of_forall_vle Aplus T {u} s (by simpa using hu)

open scoped Classical in
/-- **Multiplying a presentation by a unit changes nothing.** If `u` is a unit, then multiplying
every numerator and the denominator of `R(T/s)` by `u` gives the same rational subset.

No injectivity of `t ↦ t * u` is needed. -/
@[simp]
theorem rationalSubset_image_mul_right (Aplus : Subring A) (T : Finset A) (s u : A)
    (hu : IsUnit u) :
    rationalSubset Aplus (T.image fun t ↦ t * u) (s * u) = rationalSubset Aplus T s := by
  rw [rationalSubset_def, rationalSubset_def, basicOpenFinset_image_mul_right T s u hu]

omit [TopologicalSpace A] in
open scoped Classical in
/-- A common positive power preserves the basic open on the valuation spectrum. -/
@[simp]
theorem basicOpenFinset_image_pow (T : Finset A) (s : A) {m : ℕ} (hm : m ≠ 0) :
    basicOpenFinset (T.image (· ^ m)) (s ^ m) = basicOpenFinset T s := by
  ext v
  have cmp (x : A) : v.toValuativeRel.vle (x ^ m) (s ^ m) ↔ v.toValuativeRel.vle x s := by
    rw [← valuation_le_iff, ← valuation_le_iff, map_pow, map_pow]
    exact pow_le_pow_iff_left₀ zero_le zero_le hm
  simp only [mem_basicOpenFinset_iff, Finset.forall_mem_image, cmp, vle_pow_zero_iff v s hm]

open scoped Classical in
/-- Raising all entries of a rational presentation to the same positive power preserves it. -/
@[simp]
theorem rationalSubset_image_pow (Aplus : Subring A) (T : Finset A) (s : A)
    {m : ℕ} (hm : m ≠ 0) :
    rationalSubset Aplus (T.image (· ^ m)) (s ^ m) = rationalSubset Aplus T s := by
  rw [rationalSubset_def, rationalSubset_def, basicOpenFinset_image_pow T s hm]

/-- The whole adic spectrum is the rational subset `R({1}/1)` — Wedhorn's observation that
`Spa (A, A⁺)` itself is rational. The single condition `v(1) ≤ v(1) ≠ 0` holds at every
point. -/
@[simp]
theorem rationalSubset_singleton_one (Aplus : Subring A) :
    rationalSubset Aplus {1} 1 = spa Aplus := by
  rw [rationalSubset_def]
  refine Set.inter_eq_left.mpr fun v _ => (mem_basicOpenFinset_iff _ _ _).mpr ?_
  exact ⟨fun t ht => by simp [Finset.mem_singleton.mp ht],
    v.toValuativeRel.not_vle_one_zero⟩

/-- At a point of the adic spectrum, membership in `R({1}/s)` is `v(1) ≤ v(s)`: the nonvanishing
of `s` is automatic, since `v(s) = 0` would force `v(1) = 0`. -/
theorem mem_rationalSubset_singleton_one_iff {Aplus : Subring A} {v : Spv A} (hv : v ∈ spa Aplus)
    (s : A) : v ∈ rationalSubset Aplus {1} s ↔ v.toValuativeRel.vle 1 s := by
  simp only [mem_rationalSubset_iff, hv, Finset.mem_singleton, forall_eq, true_and]
  exact ⟨And.left, fun h ↦ ⟨h, fun h0 ↦ v.toValuativeRel.not_vle_one_zero
    (v.toValuativeRel.vle_trans h h0)⟩⟩

/-- For `a ∈ A⁺`, the trace of `R({1}/a)` on `spa A⁺` is the locus `{v : v(a) = 1}`. -/
theorem val_preimage_rationalSubset_singleton_one {Aplus : Subring A} (a : Aplus) :
    (Subtype.val ⁻¹' rationalSubset Aplus {1} (a : A) : Set (spa Aplus)) =
      {v : spa Aplus | (v : Spv A).valuation a = 1} := by
  ext v
  rw [Set.mem_preimage, mem_rationalSubset_singleton_one_iff v.property, ← valuation_le_iff,
    map_one, Set.mem_ofPred_eq]
  exact ⟨(valuation_le_one_of_mem_spa v.property a.property).antisymm, Eq.ge⟩

/-- On the subtype `spa A⁺`, the preimage of `R(T/s)` is the preimage of the ambient basic
open `Spv(A)(T/s)`: the `spa A⁺` condition is automatic from the subtype. This is the form used
to compare the rational bases of `Spa(A,A⁺)` and `Spv(A,I)`. -/
@[simp]
theorem val_preimage_rationalSubset (Aplus : Subring A) (T : Finset A) (s : A) :
    (Subtype.val ⁻¹' rationalSubset Aplus T s : Set (spa Aplus)) =
      Subtype.val ⁻¹' basicOpenFinset T s := by
  rw [rationalSubset_def, Set.preimage_inter, Subtype.coe_preimage_self, Set.univ_inter]

/-- The preimage of `R(T/s)` under the coercion of the subtype `spa A⁺` is open: a rational
subset is relatively open in the adic spectrum. -/
theorem isOpen_val_preimage_rationalSubset (Aplus : Subring A) (T : Finset A) (s : A) :
    IsOpen (Subtype.val ⁻¹' rationalSubset Aplus T s : Set (spa Aplus)) := by
  rw [val_preimage_rationalSubset]
  exact (isOpen_basicOpenFinset T s).preimage continuous_subtypeVal

/-- **The basic open `R(T/s)`, as an `Opens` of `spa A⁺`.** This packages
`rationalSubset` with its openness; it is a *rational* subset in Wedhorn's sense exactly when
`Ideal.span (T : Set A)` is open, which is not assumed here. -/
def spaBasicOpen (Aplus : Subring A) (T : Finset A) (s : A) :
    TopologicalSpace.Opens ↥(spa Aplus) :=
  ⟨Subtype.val ⁻¹' rationalSubset Aplus T s, isOpen_val_preimage_rationalSubset Aplus T s⟩

/-- **Membership in `spaBasicOpen`** is membership in the underlying `rationalSubset`. -/
@[simp]
theorem mem_spaBasicOpen {Aplus : Subring A} {T : Finset A} {s : A} {v : ↥(spa Aplus)} :
    v ∈ spaBasicOpen Aplus T s ↔ (v : Spv A) ∈ rationalSubset Aplus T s :=
  Iff.rfl

/-- **Membership in `spaBasicOpen` by inequalities**: `v ∈ R(T/s)` exactly when `v(t) ≤ v(s)` for
every `t ∈ T` and `v(s) ≠ 0`. -/
theorem mem_spaBasicOpen_iff_vle {Aplus : Subring A} {T : Finset A} {s : A} {v : ↥(spa Aplus)} :
    v ∈ spaBasicOpen Aplus T s ↔
      (∀ t ∈ T, (v : Spv A).toValuativeRel.vle t s) ∧ ¬ (v : Spv A).toValuativeRel.vle s 0 := by
  simp only [mem_spaBasicOpen, mem_rationalSubset_iff, v.property, true_and]

section Field

variable {K : Type*} [Field K] [TopologicalSpace K] {R : Subring K}

/-- The rational open with denominator one requires every numerator to lie in the
valuation subring of the point. -/
-- `mem_spaBasicOpen` already simplifies the left side.
theorem mem_spaBasicOpen_one_iff {w : spa R} {s : Finset K} :
    w ∈ spaBasicOpen R s 1 ↔ (s : Set K) ⊆ w.val.valuation.valuationSubring := by
  simp only [mem_spaBasicOpen_iff_vle, w.val.toValuativeRel.not_vle_one_zero,
    not_false_eq_true, and_true, Set.subset_def, SetLike.mem_coe,
    mem_valuationSubring_iff_vle]

/-- Over a field the rational opens with denominator one already form a basis. -/
theorem isTopologicalBasis_spaBasicOpen_one (R : Subring K) :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun s : Finset K ↦ (spaBasicOpen R s 1 : Set (spa R))) := by
  have h := isTopologicalBasis_setOf_subset_valuationSubring.induced
    (Subtype.val : spa R → Spv K)
  rw [← Set.range_comp'] at h
  have heq : (fun s : Finset K ↦ (spaBasicOpen R s 1 : Set (spa R))) =
      fun s : Finset K ↦ (Subtype.val : spa R → Spv K) ⁻¹'
        {w : Spv K | (s : Set K) ⊆ w.valuation.valuationSubring} :=
    funext fun s ↦ Set.ext fun w ↦ mem_spaBasicOpen_one_iff (w := w) (s := s)
  rwa [heq]

end Field

/-- The basic open `R({1}/1)` is the whole adic spectrum `⊤`. -/
@[simp]
theorem spaBasicOpen_singleton_one (Aplus : Subring A) :
    spaBasicOpen Aplus {1} 1 = ⊤ := by
  ext x
  simp [mem_spaBasicOpen, rationalSubset_singleton_one]

/-- **Containment of basic opens** is containment of the underlying rational subsets, since every
rational subset already lies in `spa A⁺`. -/
theorem spaBasicOpen_le_spaBasicOpen_iff {Aplus : Subring A} {T T' : Finset A} {s s' : A} :
    spaBasicOpen Aplus T' s' ≤ spaBasicOpen Aplus T s ↔
      rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s :=
  ⟨fun h v hv ↦ mem_spaBasicOpen.mp <|
    h ((mem_spaBasicOpen (v := ⟨v, rationalSubset_subset_spa Aplus T' s' hv⟩)).mpr hv),
    fun h _ hv ↦ mem_spaBasicOpen.mpr (h (mem_spaBasicOpen.mp hv))⟩

/-- **Equal basic opens have equal rational subsets**: the presentation data `(T, s)` is not
determined by the subset it presents, but the subset is determined by the basic open, by
antisymmetry of `spaBasicOpen_le_spaBasicOpen_iff`. -/
theorem rationalSubset_eq_of_spaBasicOpen_eq {Aplus : Subring A} {T T' : Finset A} {s s' : A}
    (h : spaBasicOpen Aplus T s = spaBasicOpen Aplus T' s') :
    rationalSubset Aplus T s = rationalSubset Aplus T' s' :=
  (spaBasicOpen_le_spaBasicOpen_iff.mp h.le).antisymm (spaBasicOpen_le_spaBasicOpen_iff.mp h.ge)

open scoped Classical Pointwise in
/-- **The set-level half of Wedhorn Remark 7.30(5)**: writing `Uᵢ = insert sᵢ Tᵢ` for each
numerator set augmented by its own denominator,
`R(T₁/s₁) ∩ R(T₂/s₂) = R(U₁U₂ / s₁s₂)`. The augmentation costs nothing
(`rationalSubset_insert_self`) and is essential — with the bare products the identity fails
for `T₂ = ∅`. Wedhorn's full Remark 7.30(5) additionally says the right-hand pair is again
admissible; that is `TauCeti.Huber.PairOfDefinition.isOpen_span_insert_mul_insert`, which needs
the open-ideal criterion and so lives downstream of this file. This identity is the form Theorem
7.35's own proof consumes. -/
@[simp]
theorem rationalSubset_inter (Aplus : Subring A) (T₁ T₂ : Finset A) (s₁ s₂ : A) :
    rationalSubset Aplus T₁ s₁ ∩ rationalSubset Aplus T₂ s₂
      = rationalSubset Aplus (insert s₁ T₁ * insert s₂ T₂) (s₁ * s₂) := by
  rw [rationalSubset_def, rationalSubset_def, rationalSubset_def, ← basicOpenFinset_inter]
  exact (Set.inter_inter_distrib_left _ _ _).symm

/-- The rational open of the common refinement of two presentations is their intersection. -/
theorem spaBasicOpen_commonRefinement {P : Huber.PairOfDefinition A} (Aplus : Subring A)
    (p q : P.Presentation) :
    spaBasicOpen Aplus (p.commonRefinement q).num (p.commonRefinement q).den =
      spaBasicOpen Aplus p.num p.den ⊓ spaBasicOpen Aplus q.num q.den := by
  classical
  apply Opens.ext
  apply Set.ext
  intro x
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_spaBasicOpen,
    Huber.PairOfDefinition.Presentation.commonRefinement_num,
    Huber.PairOfDefinition.Presentation.commonRefinement_den, ← rationalSubset_inter,
    Set.mem_inter_iff]

/-- **A rational subset is the intersection of its one-numerator pieces**:
`R(T/s) = ⋂ t ∈ T, R({t}/s)` for nonempty `T`. This is the finite-family companion of
`rationalSubset_inter`, and it unfolds directly from Definition 7.29 — a point dominates every
numerator by `s` exactly when it dominates each one separately. It is the decomposition that a
refinement to a *standard* rational cover consumes.

Nonemptiness of `T` cannot be dropped. Each `R({t}/s)` carries the ambient `spa A⁺` condition and
the requirement that the denominator be off the support, alongside its own numerator condition, so
some member of the family is what transports those two to the left-hand side. For `T = ∅` the
left-hand side is still cut out inside `spa A⁺` while the empty intersection is everything, so the
two sides need not agree. (They can still coincide: if `Spv A` is empty — as it is over the zero
ring — both sides are empty.)

Deliberately not `@[simp]`: the right-hand side is again a rational subset over a singleton, which
matches the left-hand pattern, so the rewrite re-fires on each factor instead of terminating. -/
theorem rationalSubset_eq_biInter_singleton (Aplus : Subring A) (T : Finset A) (hT : T.Nonempty)
    (s : A) : rationalSubset Aplus T s = ⋂ t ∈ T, rationalSubset Aplus {t} s := by
  ext v
  simp only [Set.mem_iInter, mem_rationalSubset_iff, Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨hv, hvT, hvs⟩ t ht
    exact ⟨hv, hvT t ht, hvs⟩
  · intro h
    obtain ⟨t₀, ht₀⟩ := hT
    exact ⟨(h t₀ ht₀).1, fun t ht => (h t ht).2.1, (h t₀ ht₀).2.2⟩

/-! ### Re-presenting a contained rational subset -/

open scoped Classical Pointwise in
/-- **A containment of rational subsets yields a presentation of the smaller one over the product
denominator.** If `R(T'/s') ⊆ R(T/s)` then `R(T'/s')` has a presentation `R(T''/(s · s'))` whose
numerators contain `t · s'` for every `t ∈ T` and `t' · s` for every `t' ∈ T'`.

The denominator is the point: it is divisible by `s`, so in a localisation presented by this pair
`s` is invertible by construction, and each numerator condition makes the fractions of one of the
two original presentations distinguished fractions of the new one. Those are the *set-level* inputs
a restriction map `A⟨T/s⟩ → A⟨T''/(s · s')⟩` is built from, and this is the re-presentation step of
Wedhorn §8.2.

**They are not by themselves enough to construct that map.** A presentation also carries the
standing hypothesis `HasDenominatorPower` for the new pair, an algebraic obligation about the ideal
of definition that this file does not supply — nothing here mentions coordinate rings at all.

Both numerator conditions are given rather than only the one for `T`, because discharging that
standing hypothesis for a product denominator needs the fractions of *each* factor; a consumer
holding one alone could not use it. -/
theorem exists_refinement_of_subset (Aplus : Subring A) (T T' : Finset A) (s s' : A)
    (h : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s) :
    ∃ T'' : Finset A, rationalSubset Aplus T' s' = rationalSubset Aplus T'' (s * s')
      ∧ (∀ t ∈ T, t * s' ∈ T'') ∧ ∀ t' ∈ T', t' * s ∈ T'' :=
  ⟨insert s T * insert s' T', by rw [← rationalSubset_inter, Set.inter_eq_right.mpr h],
    fun _ ht ↦ Finset.mul_mem_mul (Finset.mem_insert_of_mem ht) (Finset.mem_insert_self s' T'),
    fun t' ht' ↦ by
      rw [mul_comm t' s]
      exact Finset.mul_mem_mul (Finset.mem_insert_self s T) (Finset.mem_insert_of_mem ht')⟩

/-- If a point of the adic spectrum is nonzero on some element of the ideal generated
by `T`, it lies in a rational subset `R(T/s)` with denominator `s ∈ T`. -/
theorem mem_rationalSubset_of_mem_span_of_valuation_ne_zero (Aplus : Subring A)
    {T : Finset A} {v : Spv A} (hv : v ∈ spa Aplus) {a : A}
    (ha : a ∈ Ideal.span (T : Set A)) (ha0 : v.valuation a ≠ 0) :
    ∃ s ∈ T, v ∈ rationalSubset Aplus T s := by
  obtain ⟨s, hs, hs0, hmax'⟩ :=
    v.valuation.exists_mem_max_ne_zero (T := T) (Ideal.le_radical ha) ha0
  have hmax : ∀ t ∈ T, v.toValuativeRel.vle t s := fun t ht ↦
    (valuation_le_iff v t s).mp (hmax' t ht)
  refine ⟨s, hs, (mem_rationalSubset_iff Aplus T s v).mpr ⟨hv, hmax, fun hzero ↦ ?_⟩⟩
  exact hs0 (by simpa using (valuation_le_iff v s 0).mpr hzero)

/-- Generalization of the pointwise forward implication of Wedhorn Corollary 7.53 (which assumes
a complete Hausdorff affinoid ring): for an arbitrary commutative ring `A` and subring `A⁺`, if `T`
generates the unit ideal of `A`, then every point `v ∈ spa Aplus` belongs to the standard rational
subset `R(T/s)` for some `s ∈ T`. -/
theorem mem_rationalSubset_of_span_eq_top_of_mem_spa (Aplus : Subring A) {T : Finset A}
    (hT : Ideal.span (T : Set A) = ⊤) {v : Spv A} (hv : v ∈ spa Aplus) :
    ∃ s ∈ T, v ∈ rationalSubset Aplus T s := by
  exact mem_rationalSubset_of_mem_span_of_valuation_ne_zero Aplus hv (a := 1)
    (by rw [hT]; exact Submodule.mem_top) (by simp)

/-- Generalization of the forward implication of Wedhorn Corollary 7.53 (which assumes a complete
Hausdorff affinoid ring): for an arbitrary commutative ring `A` and subring `A⁺`, if a finite set
`T` generates the unit ideal of `A`, then the standard rational subsets `(R(T/t))_{t ∈ T}` cover
`spa Aplus`. -/
theorem spa_eq_biUnion_rationalSubset_of_span_eq_top (Aplus : Subring A) {T : Finset A}
    (hT : Ideal.span (T : Set A) = ⊤) :
    spa Aplus = ⋃ t ∈ T, rationalSubset Aplus T t := by
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨s, hs, hmem⟩ := mem_rationalSubset_of_span_eq_top_of_mem_spa Aplus hT hv
    exact Set.mem_iUnion₂_of_mem hs hmem
  · exact Set.iUnion₂_subset fun t _ ↦ rationalSubset_subset_spa Aplus T t

end TauCeti.ValuationSpectrum

namespace Subring

open Topology TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A] [TopologicalSpace A] [SeparatelyContinuousMul A]

open scoped Classical in
/-- Over a ring with separately continuous multiplication and a pseudouniformiser `ϖ`, every
rational subset with open numerator ideal has a presentation `R((insert (ϖ ^ N) T) / s)` with all
elements of `insert (ϖ ^ N) T` and `s` in a given open subring `Aplus` and a power of `ϖ` among
its numerators. -/
theorem exists_rationalSubset_eq_insert_pseudoUniformizer_pow (Aplus : Subring A)
    (hAplus : IsOpen (Aplus : Set A)) {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (T₀ : Finset A) (s₀ : A) (hT₀ : IsOpen ((Ideal.span (T₀ : Set A) : Ideal A) : Set A)) :
    ∃ (N : ℕ) (T : Finset A) (s : A),
      (∀ f ∈ insert (ϖ ^ N) T, f ∈ Aplus) ∧ s ∈ Aplus ∧
      rationalSubset Aplus T₀ s₀ = rationalSubset Aplus (insert (ϖ ^ N) T) s := by
  have hnil := hϖ.isTopologicallyNilpotent
  have htop : Ideal.span (T₀ : Set A) = ⊤ :=
    hϖ.eq_top_of_mem_nhds_zero (hT₀.mem_nhds (Ideal.span (T₀ : Set A)).zero_mem)
  have h1 : (1 : A) ∈ Ideal.span (T₀ : Set A) := htop ▸ Submodule.mem_top
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h1
  have hM₀ : ∃ M₀ : ℕ, ϖ ^ M₀ ∈ Aplus ∧ ∀ t ∈ T₀, c t * ϖ ^ M₀ ∈ Aplus :=
    ((hnil.eventually_mem (hAplus.mem_nhds Aplus.zero_mem)).and
      ((Filter.eventually_all_finite T₀.finite_toSet).mpr fun t _ ↦
        eventually_mul_pow_mem_of_isTopologicallyNilpotent hnil
          (hAplus.mem_nhds Aplus.zero_mem) (c t))).exists
  obtain ⟨M₀, hϖ₀, hM₀⟩ := hM₀
  have hM₁ : ∃ M₁ : ℕ,
      ϖ ^ M₁ ∈ Aplus ∧ s₀ * ϖ ^ M₁ ∈ Aplus ∧ ∀ t ∈ T₀, t * ϖ ^ M₁ ∈ Aplus :=
    ((hnil.eventually_mem (hAplus.mem_nhds Aplus.zero_mem)).and
      ((eventually_mul_pow_mem_of_isTopologicallyNilpotent hnil
          (hAplus.mem_nhds Aplus.zero_mem) s₀).and
        ((Filter.eventually_all_finite T₀.finite_toSet).mpr fun t _ ↦
          eventually_mul_pow_mem_of_isTopologicallyNilpotent hnil
            (hAplus.mem_nhds Aplus.zero_mem) t))).exists
  obtain ⟨M₁, hϖ₁, hs₁, hT₁⟩ := hM₁
  refine ⟨M₀ + M₁, T₀.image (fun t ↦ t * ϖ ^ M₁), s₀ * ϖ ^ M₁, ?_, hs₁, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [pow_add]
      exact mul_mem hϖ₀ hϖ₁
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
      exact hT₁ t ht
  have hunit : IsUnit (ϖ ^ M₁) := hϖ.isUnit.pow M₁
  rw [← rationalSubset_image_mul_right Aplus T₀ s₀ (ϖ ^ M₁) hunit]
  symm
  refine rationalSubset_insert_of_forall_vle Aplus _ _ (ϖ ^ (M₀ + M₁)) fun v hv ↦ ?_
  rw [rationalSubset_image_mul_right Aplus T₀ s₀ (ϖ ^ M₁) hunit] at hv
  rw [← valuation_le_iff, pow_add, map_mul, map_mul]
  have hle : v.valuation (ϖ ^ M₀) ≤ v.valuation s₀ := by
    calc v.valuation (ϖ ^ M₀)
      = v.valuation (ϖ ^ M₀ * ∑ t ∈ T₀, c t • t) := by rw [hc, mul_one]
    _ = v.valuation (∑ t ∈ T₀, (c t * ϖ ^ M₀) * t) := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [smul_eq_mul]
        ring
    _ ≤ v.valuation s₀ := by
        refine v.valuation.map_sum_le fun t ht ↦ ?_
        calc v.valuation ((c t * ϖ ^ M₀) * t)
            = v.valuation (c t * ϖ ^ M₀) * v.valuation t := map_mul _ _ _
          _ ≤ 1 * v.valuation s₀ := by
              gcongr
              · exact valuation_le_one_of_mem_spa
                  (rationalSubset_subset_spa Aplus T₀ s₀ hv) (hM₀ t ht)
              · exact (valuation_le_iff v t s₀).mpr
                  (((mem_rationalSubset_iff Aplus T₀ s₀ v).mp hv).2.1 t ht)
          _ = v.valuation s₀ := one_mul _
  gcongr

end Subring

end
