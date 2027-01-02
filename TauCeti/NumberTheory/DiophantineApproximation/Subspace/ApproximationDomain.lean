/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MixedImage

import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Dual.AbsoluteValue
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Approximation domains

Let `K` be a number field and `S₀` a finite set of finite places of `K`. Fix linear forms
`L v i` on `ι → K`, real exponents `c v i` and a level `Q`. The **approximation domain**
`TauCeti.NumberField.approxDomain S₀ L c Q` is the set of `x : ι → K` with

* `v (L v i x) ≤ Q ^ c v i` for every `i`, at every infinite place `v` and every `v ∈ S₀`;
* `v (x j) ≤ 1` for every `j`, at every finite place `v ∉ S₀`.

Schmidt's proof of the Subspace Theorem applies the geometry of numbers to these domains. The two
kinds of conditions separate. The finite-place conditions cut out an `𝓞 K`-submodule
`TauCeti.NumberField.approxModule S₀ L c Q` of `ι → K`; the infinite-place conditions cut out a
body `TauCeti.NumberField.approxBody L c Q` in `ι → mixedSpace K`, the real space `(K ⊗ ℝ)ⁱ`; and
the domain is the set of points of the module whose coordinatewise mixed embedding lies in the body
(`TauCeti.NumberField.approxDomain_eq`).

The body is convex and symmetric (`TauCeti.NumberField.convex_approxBody`,
`TauCeti.NumberField.neg_mem_approxBody`), compact when the forms at each infinite place are
linearly independent (`TauCeti.NumberField.isCompact_approxBody`), and a neighbourhood of `0` for
`0 < Q` (`TauCeti.NumberField.approxBody_mem_nhds_zero`); with both, it is a convex body with `0`
in its interior (`TauCeti.NumberField.exists_convexBody_eq_approxBody`). It is balanced over every
completion at once: multiplying a point by an element of `mixedSpace K` of norm at most `1` at
every infinite place keeps it in the body (`TauCeti.NumberField.mul_mem_approxBody`). When the
forms at the places of `S₀` are linearly independent the module is finitely generated
(`TauCeti.NumberField.fg_approxModule`), and for `Q ≠ 0` it spans `ι → K`
(`TauCeti.NumberField.span_approxModule_eq_top`). Its mixed image is therefore discrete
(`TauCeti.NumberField.discreteTopology_mixedImage_approxModule`) and, for `Q ≠ 0`, a full lattice
in `ι → mixedSpace K` (`TauCeti.NumberField.isZLattice_mixedImage_approxModule`), so an
approximation domain is the set of points of a lattice in a convex body. At the infinite places
an integer combination of `card τ` points of a domain with coefficients at most `Z` in absolute
value satisfies the conditions up to the factor `card τ · Z`
(`TauCeti.NumberField.apply_sum_intCast_mul_le`).

With independent forms at every relevant place, a domain contains only
finitely many points (`TauCeti.NumberField.finite_approxDomain`). More uniformly, the union over
levels in an interval bounded away from zero is finite
(`TauCeti.NumberField.finite_biUnion_approxDomain`): every such domain lies in one fixed domain
with absolute-valued exponents (`TauCeti.NumberField.approxDomain_subset_abs`). At a level
`Q ≥ 1` a domain grows with its exponents (`TauCeti.NumberField.approxDomain_mono`).

## Conventions

The forms and the exponents are indexed by the underlying absolute value of a place,
`L : AbsoluteValue K ℝ → ι → Module.Dual K (ι → K)`, so that one family serves the infinite places
and the places of `S₀`; their values at other absolute values are irrelevant. On the mixed space a
form `l` acts through its coefficients `l (Pi.basisFun K ι j)`, as
`z ↦ ∑ j, mixedEmbedding K (l (Pi.basisFun K ι j)) * z j`, and at an infinite place `w` the body
reads only the `w`-component through `normAtPlace w`. No statement needs `DecidableEq ι`.

The module is defined with `|Q|` in place of `Q`, so that it is a submodule for every real `Q`.
Real powers of a negative base are not meaningful bounds, and
`TauCeti.NumberField.approxDomain_eq` is stated for `0 ≤ Q`, where `|Q| = Q`.

Every infinite place carries a condition: a domain without a condition at some infinite place is
unbounded there.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  7.5.6 and Lemmas 7.5.7 and 7.5.12.
* The definitions and the structure results follow Ralf Stephan's
  `DiophantineApproximation/ApproximationDomain.lean` and
  `DiophantineApproximation/FinitePlaceValues.lean` in `rwst/Subspace-Theorems`, snapshot
  `c26d909dc48cf7fe` (Apache 2.0).
-/

public section

noncomputable section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Pointwise

namespace TauCeti.NumberField

variable {K : Type*} [Field K] {ι : Type*}

/-- **The approximation domain of level `Q`** (Bombieri–Gubler 7.5.6): the points `x` of `Kⁱ`
with `v (L v i x) ≤ Q ^ c v i` at every infinite place and every place of `S₀`, and with
`v (x j) ≤ 1` at every finite place outside `S₀`. -/
def approxDomain [NumberField K] (S₀ : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    Set (ι → K) :=
  {x | (∀ (v : InfinitePlace K) (i : ι), v (L v.val i x) ≤ Q ^ c v.val i) ∧
    (∀ v ∈ S₀, ∀ i : ι, v (L v.val i x) ≤ Q ^ c v.val i) ∧
    ∀ v : FinitePlace K, v ∉ S₀ → ∀ j : ι, v (x j) ≤ 1}

/-- Membership in an approximation domain, unfolded. -/
@[simp]
theorem mem_approxDomain [NumberField K] {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    {x : ι → K} :
    x ∈ approxDomain S₀ L c Q ↔
      (∀ (v : InfinitePlace K) (i : ι), v (L v.val i x) ≤ Q ^ c v.val i) ∧
      (∀ v ∈ S₀, ∀ i : ι, v (L v.val i x) ≤ Q ^ c v.val i) ∧
      ∀ v : FinitePlace K, v ∉ S₀ → ∀ j : ι, v (x j) ≤ 1 := by
  rw [approxDomain, Set.mem_ofPred_eq]

/-- **The finite part of an approximation domain**: the conditions `v (L v i x) ≤ |Q| ^ c v i` at
the places of `S₀` and integrality at the other finite places, an `𝓞 K`-submodule of `Kⁱ`. It is
stated with `|Q|` so that it is a submodule for every real `Q`. -/
def approxModule [NumberField K] (S₀ : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    Submodule (𝓞 K) (ι → K) where
  carrier := {x | (∀ v ∈ S₀, ∀ i : ι, v (L v.val i x) ≤ |Q| ^ c v.val i) ∧
    ∀ v : FinitePlace K, v ∉ S₀ → ∀ j : ι, v (x j) ≤ 1}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [map_add]
      exact (v.add_le _ _).trans (max_le (hx v hv i) (hy v hv i))
    · exact (v.add_le _ _).trans (max_le (hx' v hv j) (hy' v hv j))
  zero_mem' := ⟨fun v _ i ↦ by simpa using Real.rpow_nonneg (abs_nonneg Q) _, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    refine ⟨fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
    · rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (v.apply_le_one a)).trans (hx v hv i)
    · rw [Pi.smul_apply, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (v.apply_le_one a)).trans (hx' v hv j)

/-- Membership in the finite part of an approximation domain, unfolded. -/
@[simp]
theorem mem_approxModule [NumberField K] {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    {x : ι → K} :
    x ∈ approxModule S₀ L c Q ↔ (∀ v ∈ S₀, ∀ i : ι, v (L v.val i x) ≤ |Q| ^ c v.val i) ∧
      ∀ v : FinitePlace K, v ∉ S₀ → ∀ j : ι, v (x j) ≤ 1 :=
  Iff.rfl

/-- **Approximation domains grow with their exponents** at a level `Q ≥ 1`: raising the exponents
at the infinite places and at the places of `S₀` enlarges the domain. -/
theorem approxDomain_mono [NumberField K] {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c₁ c₂ : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    (hQ : 1 ≤ Q) (hInf : ∀ (v : InfinitePlace K) (i : ι), c₁ v.val i ≤ c₂ v.val i)
    (hFin : ∀ v ∈ S₀, ∀ i : ι, c₁ v.val i ≤ c₂ v.val i) :
    approxDomain S₀ L c₁ Q ⊆ approxDomain S₀ L c₂ Q := by
  intro x hx
  obtain ⟨hinf, hfin, hout⟩ := mem_approxDomain.1 hx
  exact mem_approxDomain.2 ⟨fun v i ↦ (hinf v i).trans (Real.rpow_le_rpow_of_exponent_le hQ
    (hInf v i)), fun v hv i ↦ (hfin v hv i).trans (Real.rpow_le_rpow_of_exponent_le hQ
    (hFin v hv i)), hout⟩

/-- **An approximation domain lies in its finite part**, at every real level `Q`: the bounds
`Q ^ c v i` at the places of `S₀` are at most `|Q| ^ c v i`. -/
theorem approxDomain_subset_approxModule [NumberField K] {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} :
    approxDomain S₀ L c Q ⊆ approxModule S₀ L c Q := by
  intro x hx
  obtain ⟨-, hfin, hout⟩ := mem_approxDomain.1 hx
  exact mem_approxModule.2 ⟨fun v hv i ↦ (hfin v hv i).trans
    ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)), hout⟩

/-- At an infinite place, an integer combination `∑ a, z a • y a` of points of an approximation
domain with `|z a| ≤ Z` satisfies the conditions of the domain up to the factor `card τ · Z`. -/
theorem apply_sum_intCast_mul_le [NumberField K] {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    {τ : Type*} [Fintype τ] {y : τ → ι → K} (hy : ∀ a, y a ∈ approxDomain S₀ L c Q)
    {z : τ → ℤ} {Z : ℝ} (hz : ∀ a, ((z a).natAbs : ℝ) ≤ Z) (v : InfinitePlace K) (i : ι) :
    v (L v.val i (fun j ↦ ∑ a, (z a : K) * y a j)) ≤ Fintype.card τ * Z * Q ^ c v.val i := by
  have heq : L v.val i (fun j ↦ ∑ a, (z a : K) * y a j) = ∑ a, (z a : K) * L v.val i (y a) := by
    have : (fun j ↦ ∑ a, (z a : K) * y a j) = ∑ a, (z a : K) • y a := by
      ext j
      simp [Finset.sum_apply]
    simp [this, map_sum]
  rw [heq, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ]
  refine (v.val.sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_)
  rw [map_mul, ← v.val.apply_natAbs_eq]
  exact mul_le_mul ((v.val.apply_nat_le_self _).trans (hz a))
    ((mem_approxDomain.1 (hy a)).1 v i) (apply_nonneg _ _) ((Nat.cast_nonneg _).trans (hz a))

variable [Fintype ι]

/-- **The infinite part of an approximation domain**: the body in `ι → mixedSpace K` cut out at
every infinite place `w` by the conditions `‖L w i z‖_w ≤ Q ^ c w i`, where a form acts on the
mixed space through its coefficients and `normAtPlace w` reads the `w`-component. -/
def approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Set (ι → mixedSpace K) :=
  {z | ∀ (w : InfinitePlace K) (i : ι),
    normAtPlace w (∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * z j) ≤ Q ^ c w.val i}

/-- Membership in the infinite part of an approximation domain, unfolded. -/
@[simp]
theorem mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} :
    z ∈ approxBody L c Q ↔ ∀ (w : InfinitePlace K) (i : ι),
      normAtPlace w (∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * z j) ≤ Q ^ c w.val i
          := by
  rw [approxBody, Set.mem_ofPred_eq]

/-- The coordinatewise mixed embedding of a point `x` of `Kⁱ` lies in the infinite part of an
approximation domain exactly when `w (L w i x) ≤ Q ^ c w i` at every infinite place `w`. -/
theorem mixedEmbedding_mem_approxBody_iff {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {x : ι → K} :
    (fun j ↦ mixedEmbedding K (x j)) ∈ approxBody L c Q ↔
      ∀ (w : InfinitePlace K) (i : ι), w (L w.val i x) ≤ Q ^ c w.val i := by
  simp only [mem_approxBody, sum_mixedEmbedding_mul_mixedEmbedding, normAtPlace_apply]

/-- The coordinatewise mixed embedding of a point `x` of `Kⁱ` lies in the dilate `t • B` of the
infinite part `B` of an approximation domain, for `t > 0`, exactly when
`w (L w i x) ≤ t * Q ^ c w i` at every infinite place `w`. -/
theorem mixedEmbedding_mem_smul_approxBody_iff {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q t : ℝ} (ht : 0 < t) {x : ι → K} :
    (fun j ↦ mixedEmbedding K (x j)) ∈ t • approxBody L c Q ↔
      ∀ (w : InfinitePlace K) (i : ι), w (L w.val i x) ≤ t * Q ^ c w.val i := by
  simp only [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_approxBody, Pi.smul_apply,
    mul_smul_comm, ← Finset.smul_sum, normAtPlace_smul, sum_mixedEmbedding_mul_mixedEmbedding,
    normAtPlace_apply, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht]

/-- **An approximation domain is the set of points of a module whose mixed embedding lies in a
body**: `x` lies in it exactly when it lies in the finite part and its coordinatewise mixed
embedding lies in the infinite part. -/
theorem approxDomain_eq [NumberField K] (S₀ : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) :
    approxDomain S₀ L c Q =
      {x | x ∈ approxModule S₀ L c Q ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ approxBody L c Q} := by
  ext x
  simp only [mem_approxDomain, mem_approxModule, mixedEmbedding_mem_approxBody_iff,
    Set.mem_ofPred_eq, abs_of_nonneg hQ]
  tauto

omit [Fintype ι] in
/-- At a place of `S₀` where the forms are linearly independent, the coordinates of the points of
the finite part of an approximation domain are bounded. -/
private theorem exists_forall_mem_approxModule_apply_le [Finite ι] [NumberField K]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {v : FinitePlace K} (hv : v ∈ S₀)
    (hL : LinearIndependent K (L v.val)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ approxModule S₀ L c Q, ∀ j, v (x j) ≤ R := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨D, hD0, hD⟩ := hL.exists_forall_abv_apply_le_mul v.val
  refine ⟨D * ∑ i, |Q| ^ c v.val i, by positivity, fun x hx j ↦ hD x _ (fun i ↦ ?_) j⟩
  exact ((mem_approxModule.1 hx).1 v hv i).trans <| Finset.single_le_sum
    (f := fun i ↦ |Q| ^ c v.val i) (fun _ _ ↦ by positivity) (Finset.mem_univ i)

/-- The body of an approximation domain is convex. -/
theorem convex_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Convex ℝ (approxBody L c Q) := by
  intro x hx y hy a b ha hb hab
  rw [mem_approxBody] at hx hy ⊢
  intro w i
  have hxy : ∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * (a • x + b • y) j =
      a • ∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * x j +
        b • ∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * y j := by
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, Finset.smul_sum,
      Finset.sum_add_distrib]
  rw [hxy]
  refine (normAtPlace_add_le _ _ _).trans ?_
  rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc _ ≤ a * Q ^ c w.val i + b * Q ^ c w.val i := by gcongr <;> [exact hx w i; exact hy w i]
    _ = Q ^ c w.val i := by rw [← add_mul, hab, one_mul]

/-- The body of an approximation domain is symmetric. -/
theorem neg_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q) :
    -z ∈ approxBody L c Q := by
  rw [mem_approxBody] at hz ⊢
  intro w i
  simpa [Finset.sum_neg_distrib, normAtPlace_neg] using hz w i

/-- **The body is balanced over every completion at once**: multiplying a point of the body by an
element of the mixed space whose norm at every infinite place is at most `1` keeps it in the body.
For instance, the image of `ω • x` lies in the body with that of `x` whenever every conjugate of
`ω ∈ K` has absolute value at most `1`. -/
theorem mul_mem_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ} {z : ι → mixedSpace K} (hz : z ∈ approxBody L c Q)
    {a : mixedSpace K} (ha : ∀ w, normAtPlace w a ≤ 1) :
    (fun j ↦ a * z j) ∈ approxBody L c Q := by
  rw [mem_approxBody] at hz ⊢
  intro w i
  have : ∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * (a * z j) =
      a * ∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * z j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, map_mul]
  exact (mul_le_of_le_one_left (normAtPlace_nonneg _ _) (ha w)).trans (hz w i)

/-- The body of an approximation domain is closed. -/
theorem isClosed_approxBody (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : IsClosed (approxBody L c Q) := by
  have : approxBody L c Q = ⋂ (w : InfinitePlace K) (i : ι),
      {z | normAtPlace w (∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * z j) ≤
        Q ^ c w.val i} := by
    ext z
    simp [mem_approxBody]
  rw [this]
  exact isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_le (by fun_prop)
    continuous_const

/-- The body of an approximation domain of positive level is a neighbourhood of `0`. -/
theorem approxBody_mem_nhds_zero [NumberField K] (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} (hQ : 0 < Q) : approxBody L c Q ∈ nhds 0 := by
  have h (w : InfinitePlace K) (i : ι) : ∀ᶠ z in nhds (0 : ι → mixedSpace K),
      normAtPlace w (∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * z j) ≤ Q ^ c w.val i
          := by
    have hcont : Continuous fun z : ι → mixedSpace K ↦
        normAtPlace w (∑ j, mixedEmbedding K (L w.val i (Pi.basisFun K ι j)) * z j) := by
      fun_prop
    refine hcont.continuousAt.eventually (ge_mem_nhds ?_)
    simpa using Real.rpow_pos_of_pos hQ _
  filter_upwards [Filter.eventually_all.2 fun w ↦ Filter.eventually_all.2 (h w)] with z hz
  exact mem_approxBody.2 hz

/-- **The body of an approximation domain is bounded** when the forms are linearly independent at
every infinite place. -/
theorem isBounded_approxBody [NumberField K] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.val)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : Bornology.IsBounded (approxBody L c Q) := by
  classical
  -- At each infinite place `w` every coordinate form is a combination `a w j` of the forms at `w`.
  choose a ha using fun w : InfinitePlace K ↦ (hL w).exists_sum_smul_eq_proj
  set R : ℝ := ∑ w : InfinitePlace K, ∑ j, ∑ i, w (a w j i) * |Q ^ c w.val i|
  have hR (w : InfinitePlace K) (j : ι) : ∑ i, w (a w j i) * |Q ^ c w.val i| ≤ R :=
    (Finset.single_le_sum (f := fun j ↦ ∑ i, w (a w j i) * |Q ^ c w.val i|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun w : InfinitePlace K ↦ ∑ j, ∑ i, w (a w j i) * |Q ^ c w.val i|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ w)
  refine (Metric.isBounded_closedBall (x := (0 : ι → mixedSpace K)) (r := R)).subset
    fun z hz ↦ ?_
  rw [mem_approxBody] at hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ ↦ le_trans ?_ (hR w j)
  have hzj := sum_mixedEmbedding_sum_smul_mul (a w j) (L w.val) z
  rw [ha w j, sum_mixedEmbedding_proj_mul] at hzj
  rw [hzj]
  refine (Finset.le_sum_of_subadditive (normAtPlace w) (map_zero _).le (normAtPlace_add_le w)
    _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_mul, normAtPlace_apply]
  exact mul_le_mul_of_nonneg_left ((hz w i).trans (le_abs_self _)) (apply_nonneg _ _)

/-- **The body of an approximation domain is compact** when the forms are linearly independent at
every infinite place. -/
theorem isCompact_approxBody [NumberField K] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.val)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (Q : ℝ) : IsCompact (approxBody L c Q) := by
  -- The metric on the mixed space is built with decidability of `IsReal`.
  classical
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_approxBody L c Q)
    (isBounded_approxBody hL c Q)

/-- For forms independent at every infinite place and `0 < Q`, the approximation body
`approxBody L c Q` is a convex body with `0` in its interior. Only statements about a
`ConvexBody` need this, such as the comparisons with the real minima `ZLattice.successiveMinNat`;
the other results on `Submodule.successiveMinimum` apply to `approxBody L c Q` directly. -/
theorem exists_convexBody_eq_approxBody [NumberField K]
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.val)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    ∃ B : ConvexBody (ι → mixedSpace K), (B : Set (ι → mixedSpace K)) = approxBody L c Q ∧
      0 ∈ interior (B : Set (ι → mixedSpace K)) :=
  ⟨⟨approxBody L c Q, convex_approxBody L c Q, isCompact_approxBody hL c Q,
      ⟨0, mem_of_mem_nhds (approxBody_mem_nhds_zero L c hQ)⟩⟩, rfl,
    mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩

omit [Fintype ι]

/-- **The finite part of an approximation domain is finitely generated** when the forms are
linearly independent at the places of `S₀`. -/
theorem fg_approxModule [Finite ι] [NumberField K] {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} (hL : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : (approxModule S₀ L c Q).FG := by
  have : Fintype ι := Fintype.ofFinite ι
  -- At each place of `S₀` the coordinates of a point of the module are at most `R v`.
  have hR (v : FinitePlace K) : ∃ R : ℝ, 0 ≤ R ∧ (v ∈ S₀ → ∀ x ∈ approxModule S₀ L c Q,
      ∀ j, v (x j) ≤ R) := by
    by_cases hv : v ∈ S₀
    · obtain ⟨R, hR0, hR⟩ := exists_forall_mem_approxModule_apply_le (c := c) (Q := Q) hv (hL v hv)
      exact ⟨R, hR0, fun _ ↦ hR⟩
    · exact ⟨0, le_rfl, fun h ↦ (hv h).elim⟩
  choose R hR0 hR using hR
  -- A nonzero algebraic integer `d` clears these denominators.
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_mul_apply_le S₀ fun v _ ↦ hR0 v
  have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hd0
  have hle : approxModule S₀ L c Q ≤
      Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j) := by
    intro x hx
    have hint (j : ι) : ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = d * x j := by
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun P ↦ ?_
      rw [← FinitePlace.mk_apply_le_one_iff, map_mul]
      set v := FinitePlace.mk P
      by_cases hv : v ∈ S₀
      · exact (mul_le_mul_of_nonneg_left (hR v hv x hx j) (apply_nonneg _ _)).trans (hd v hv)
      · exact (mul_le_mul (v.apply_le_one d) ((mem_approxModule.1 hx).2 v hv j)
          (apply_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
    choose z hz using hint
    have hsum : x = ∑ j, z j • ((d : K)⁻¹ • Pi.basisFun K ι j) := by
      ext k
      classical
      have hk : x k = (d : K)⁻¹ * (d * x k) := (inv_mul_cancel_left₀ hdK (x k)).symm
      simpa [Algebra.smul_def, hz, Pi.single_apply, mul_comm] using hk
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : IsNoetherian (𝓞 K)
      (Submodule.span (𝓞 K) (Set.range fun j ↦ (d : K)⁻¹ • Pi.basisFun K ι j)) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  exact Submodule.FG.of_le_of_isNoetherian hle

/-- **The finite part of an approximation domain of nonzero level spans `Kⁱ` over `K`**, for every
`S₀`, `L` and `c`. -/
theorem span_approxModule_eq_top [Finite ι] [NumberField K] (S₀ : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) : Submodule.span K (approxModule S₀ L c Q : Set (ι → K)) = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  set S : FinitePlace K → ℝ := fun v ↦ ∑ i, ∑ j, v (L v.val i (Pi.basisFun K ι j)) / |Q| ^ c v.val i
  have hQc (v : FinitePlace K) (i : ι) : 0 < |Q| ^ c v.val i :=
    Real.rpow_pos_of_pos (abs_pos.2 hQ) _
  have hS (v : FinitePlace K) (i j : ι) :
      v (L v.val i (Pi.basisFun K ι j)) ≤ S v * |Q| ^ c v.val i := by
    rw [← div_le_iff₀ (hQc v i)]
    refine (Finset.single_le_sum (f := fun j ↦ v (L v.val i (Pi.basisFun K ι j)) / |Q| ^ c v.val i)
      (fun _ _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum
      (f := fun i ↦ ∑ j, v (L v.val i (Pi.basisFun K ι j)) / |Q| ^ c v.val i)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (apply_nonneg _ _) (hQc v i).le)
      (Finset.mem_univ i)
  have hS0 (v : FinitePlace K) : 0 ≤ S v :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (apply_nonneg _ _) (hQc v i).le
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_mul_apply_le S₀ fun v _ ↦ hS0 v
  have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hd0
  have hmem (j : ι) : (d : K) • Pi.basisFun K ι j ∈ approxModule S₀ L c Q := by
    refine mem_approxModule.2 ⟨fun v hv i ↦ ?_, fun v _ k ↦ ?_⟩
    · rw [map_smul, smul_eq_mul, map_mul]
      calc v (d : K) * v (L v.val i (Pi.basisFun K ι j))
          ≤ v (d : K) * (S v * |Q| ^ c v.val i) :=
            mul_le_mul_of_nonneg_left (hS v i j) (apply_nonneg _ _)
        _ = v (d : K) * S v * |Q| ^ c v.val i := (mul_assoc _ _ _).symm
        _ ≤ |Q| ^ c v.val i := mul_le_of_le_one_left (hQc v i).le (hd v hv)
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.basisFun_apply, Pi.single_apply]
      split_ifs <;> simp [v.apply_le_one d]
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, ← inv_smul_smul₀ hdK (Pi.basisFun K ι j)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

/-- When the forms at `S₀` are linearly independent, the mixed image of `approxModule S₀ L c Q` is
discrete in `ι → mixedSpace K`. -/
theorem discreteTopology_mixedImage_approxModule [Finite ι] [NumberField K]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ v ∈ S₀, LinearIndependent K (L v.val)) (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    DiscreteTopology (approxModule S₀ L c Q).mixedImage :=
  Submodule.discreteTopology_mixedImage_iff.mpr (fg_approxModule hL c Q)

open scoped Classical in
/-- When the forms at `S₀` are linearly independent and `Q ≠ 0`, the mixed image of
`approxModule S₀ L c Q` is a full `ℤ`-lattice in `ι → mixedSpace K`. -/
theorem isZLattice_mixedImage_approxModule [Fintype ι] [NumberField K]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ v ∈ S₀, LinearIndependent K (L v.val)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : Q ≠ 0) :
    haveI := discreteTopology_mixedImage_approxModule hL c Q
    IsZLattice ℝ (approxModule S₀ L c Q).mixedImage :=
  letI := discreteTopology_mixedImage_approxModule hL c Q
  Submodule.isZLattice_mixedImage (span_approxModule_eq_top S₀ L c hQ)

open Set

variable [NumberField K] [Finite ι]

/-- With independent forms at every relevant place, an approximation domain contains finitely
many points. -/
theorem finite_approxDomain {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) :
    (approxDomain S₀ L c Q).Finite := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let Λ := approxModule S₀ L c Q
  let : DiscreteTopology Λ.mixedImage :=
    Submodule.discreteTopology_mixedImage_iff.mpr (fg_approxModule hLfin c Q)
  have hfinite := Λ.mixedImage.toAddSubgroup.finite_inter (isBounded_approxBody hLinf c Q)
  have hinj : Function.Injective (fun x : ι → K ↦ fun j ↦ mixedEmbedding K (x j)) :=
    Function.Injective.piMap fun _ ↦ mixedEmbedding_injective K
  refine (hfinite.preimage hinj.injOn).subset ?_
  intro x hx
  exact ⟨(mixedEmbedding_mem_approxBody_iff).2 (mem_approxDomain.mp hx).1,
    Submodule.mem_mixedImage.mpr ⟨x, approxDomain_subset_approxModule hx, rfl⟩⟩

omit [Finite ι] in
/-- A domain at a level between two positive bounds is contained in one fixed domain with
absolute-valued exponents. Negative exponents are controlled by the reciprocal lower bound. -/
theorem approxDomain_subset_abs {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ}
    {Q₁ Q Q₂ : ℝ} (hQ₁ : 0 < Q₁) (hQ : Q ∈ Icc Q₁ Q₂) :
    approxDomain S₀ L c Q ⊆
      approxDomain S₀ L (fun v i ↦ |c v i|) (max Q₂ Q₁⁻¹) := by
  have hpow (a : ℝ) : Q ^ a ≤ max Q₂ Q₁⁻¹ ^ |a| :=
    Real.rpow_le_rpow_abs (hQ₁.trans_le hQ.1).le (hQ.2.trans (le_max_left _ _))
      (((inv_le_inv₀ (hQ₁.trans_le hQ.1) hQ₁).mpr hQ.1).trans (le_max_right _ _)) a
  intro x hx
  obtain ⟨hinf, hfin, hout⟩ := mem_approxDomain.mp hx
  exact mem_approxDomain.mpr ⟨fun v i ↦ (hinf v i).trans (hpow _),
    fun v hv i ↦ (hfin v hv i).trans (hpow _), hout⟩

/-- Only finitely many points occur in approximation domains whose levels lie in an interval
bounded away from zero. -/
theorem finite_biUnion_approxDomain {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → ι → ℝ) {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) :
    (⋃ Q ∈ Icc Q₁ Q₂, approxDomain S₀ L c Q).Finite := by
  refine (finite_approxDomain hLinf hLfin (fun v i ↦ |c v i|) (max Q₂ Q₁⁻¹)).subset ?_
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨Q, hQ, hx⟩
  exact approxDomain_subset_abs hQ₁ hQ hx

end TauCeti.NumberField
