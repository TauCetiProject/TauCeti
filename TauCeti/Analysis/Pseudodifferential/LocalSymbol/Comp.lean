/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Calculus
public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Principal
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Pointwise composition of classical symbols on an open set

For an open set `U ⊆ ℝⁿ` of positions, the pointwise composition `(x, ξ) ↦ b(x, ξ) ∘ a(x, ξ)` of
classical symbols of orders `m'` and `m` on `U` (`TauCeti.LocalClassicalSymbol`) is a classical
symbol of order `m' + m` on `U` (`TauCeti.LocalClassicalSymbol.comp`). Its homogeneous term at
degree drop `k` is `cₖ = ∑_{i + j = k} bᵢ ∘ aⱼ` (`TauCeti.LocalClassicalSymbol.compTerms`), so its
principal symbol is the composite of the principal symbols
(`TauCeti.LocalClassicalSymbol.principal_comp`). For matrix-valued symbols this is the matrix
product; in a chart of a vector bundle it multiplies the full symbol of an operator by order-zero
symbols such as frame transition matrices, which are only defined on the chart overlap. This is the
product rule of `TauCeti.ClassicalSymbol.comp` on `ℝⁿ`, read in a chart.

The homogeneous terms of a classical symbol on `U` need not extend to `ℝⁿ`, so the composition on
`ℝⁿ` does not apply directly. It does apply after localization: near a position `x ∈ U`, choose a
cutoff `ψ` equal to `1` near `x` with support in `U`. Then the cut-off extensions `ψ b` and `ψ a`
are classical symbols on `ℝⁿ` (`TauCeti.LocalClassicalSymbol.extend`), and near `x` the remainders
of `b ∘ a` agree with those of `(ψ b) ∘ (ψ a)` on `ℝⁿ`, which have the right orders.

The composition is compatible with the operations relating symbols on different open sets:

* `TauCeti.LocalClassicalSymbol.restrict_comp`: it commutes with restriction to smaller open sets;
* `TauCeti.ClassicalSymbol.restrict_comp`: on `U` the composition on `ℝⁿ` restricts to the
  composition of the restrictions;
* `TauCeti.LocalClassicalSymbol.extend_comp_extend`: the composition of the cut-off extensions
  `ψ' b` and `ψ a` is the cut-off extension `(ψ' ψ) (b ∘ a)`.

## Main definitions

* `TauCeti.LocalClassicalSymbol.compTerms`: the homogeneous terms `cₖ = ∑_{i + j = k} qᵢ ∘ pⱼ` of
  the composition of two expansions on `U`.
* `TauCeti.LocalClassicalSymbol.comp`: the pointwise composition of classical symbols on `U`.

## Main results

* `TauCeti.LocalClassicalSymbol.principal_comp`: the principal symbol is multiplicative.
* `TauCeti.LocalClassicalSymbol.comp_add`, `TauCeti.LocalClassicalSymbol.add_comp` and their
  companions: the composition is bilinear.
* `TauCeti.LocalClassicalSymbol.ofHomogeneous_comp_ofHomogeneous`: the composition of two cut-off
  homogeneous terms is the cut-off composition of the terms, for the product cutoff.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5
  and Proposition 18.1.3.
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.15) and (1.17).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace TauCeti

variable {n : ℕ}

namespace LocalClassicalSymbol

variable {U U' : TopologicalSpace.Opens (CoordinateSpace n)} {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {m m' : ℝ}

/-! ### The homogeneous terms of a composition -/

section CompTerms

/-- The homogeneous terms `cₖ = ∑_{i + j = k} qᵢ ∘ pⱼ` on `U` of the pointwise composition of two
classical symbols on `U`, with the terms `qᵢ` of degree `m' - i` and `pⱼ` of degree `m - j`. The
term `cₖ` has degree `m' + m - k`. -/
def compTerms (q : (i : ℕ) → LocalHomogeneousSymbol U W Y (m' - i))
    (p : (j : ℕ) → LocalHomogeneousSymbol U V W (m - j)) (k : ℕ) :
    LocalHomogeneousSymbol U V Y (m' + m - k) :=
  ∑ i ∈ Finset.range (k + 1),
    if h : i ≤ k then ((q i).comp (p (k - i))).castDegree (by rw [Nat.cast_sub h]; ring) else 0

variable (q : (i : ℕ) → LocalHomogeneousSymbol U W Y (m' - i))
  (p : (j : ℕ) → LocalHomogeneousSymbol U V W (m - j))

/-- The coefficient of `cₖ` is `∑_{i ≤ k} qᵢ ∘ pₖ₋ᵢ`. -/
theorem coefficient_compTerms (k : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    (compTerms q p k).coefficient z =
      ∑ i ∈ Finset.range (k + 1), ((q i).coefficient z).comp ((p (k - i)).coefficient z) := by
  rw [compTerms, LocalHomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Nat.le_of_lt_succ (Finset.mem_range.1 hi)]

@[simp]
theorem coefficient_compTerms_zero (z : CoordinateSpace n × CoordinateSpace n) :
    (compTerms q p 0).coefficient z = ((q 0).coefficient z).comp ((p 0).coefficient z) := by
  simp [coefficient_compTerms]

/-- The terms of a composition commute with restriction to a smaller open set. -/
@[simp]
theorem restrict_compTerms (h : U' ≤ U) (k : ℕ) :
    LocalHomogeneousSymbol.restrict h (compTerms q p k) =
      compTerms (fun i => LocalHomogeneousSymbol.restrict h (q i))
        (fun j => LocalHomogeneousSymbol.restrict h (p j)) k :=
  LocalHomogeneousSymbol.coefficient_injective <| funext fun ⟨x, ξ⟩ => by
    by_cases hx : x ∈ U' <;>
      simp [coefficient_compTerms, LocalHomogeneousSymbol.coefficient_restrict_of_mem,
        LocalHomogeneousSymbol.coefficient_restrict_of_notMem, hx]

/-- The cut-off extension `(ψ' ψ) cₖ` of the terms of a composition is the term of the composition
of the cut-off extensions `ψ' qᵢ` and `ψ pⱼ` on `ℝⁿ`. -/
theorem extend_compTerms {ψ ψ' : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψU : tsupport ψ ⊆ U) (hψ' : ContDiff ℝ ∞ ψ') (hψ'U : tsupport ψ' ⊆ U) (k : ℕ) :
    LocalHomogeneousSymbol.extend (ψ' * ψ) (hψ'.mul hψ) (tsupport_mul_subset_right.trans hψU)
        (compTerms q p k) =
      ClassicalSymbol.compTerms (fun i => LocalHomogeneousSymbol.extend ψ' hψ' hψ'U (q i))
        (fun j => LocalHomogeneousSymbol.extend ψ hψ hψU (p j)) k :=
  HomogeneousSymbol.ext (funext fun z => by
    simp [coefficient_compTerms, ClassicalSymbol.coefficient_compTerms, Finset.smul_sum,
      smul_smul, mul_comm])

end CompTerms

/-! ### The composition -/

section Comp

/-- Near every position of `U`, the remainders of the pointwise composition of classical symbols on
`U` after `N` terms agree with the remainders of a composition of classical symbols on `ℝⁿ`, so
they have order `m' + m - N`. -/
private theorem exists_remainder_comp (χ : FrequencyCutoff (CoordinateSpace n))
    (b : LocalClassicalSymbol U W Y m') (a : LocalClassicalSymbol U V W m) (N : ℕ) :
    ∃ r : LocalSymbol U V Y (m' + m - N), ∀ p,
      r.coefficient p = (b.toLocalSymbol.comp a.toLocalSymbol).coefficient p -
        ∑ k ∈ Finset.range N, χ p.2 • (compTerms b.term a.term k).coefficient p := by
  refine ⟨LocalSymbol.ofEventuallyEq _ (fun x hx ξ => ?_) fun x hx => ?_,
    fun p => congrFun (LocalSymbol.coefficient_ofEventuallyEq _ _ _) p⟩
  · simp [coefficient_compTerms, a.toLocalSymbol.coefficient_of_notMem x hx ξ,
      fun j => (a.term j).coefficient_of_notMem x hx ξ]
  · -- Near `x`, cut off by `ψ = 1` and compare with the composition on `ℝⁿ`.
    obtain ⟨ψ, hψ, -, hψ1, -, hψU⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
      U.isOpen (singleton_subset_iff.2 hx)
    refine ⟨((extend ψ hψ hψU b).comp (extend ψ hψ hψU a)).remainder χ N, ?_⟩
    filter_upwards [hψ1 x rfl] with y hy η
    simp [coefficient_compTerms, ClassicalSymbol.coefficient_compTerms, hy]

/-- **Pointwise composition.** The pointwise composition `(x, ξ) ↦ b(x, ξ) ∘ a(x, ξ)` of classical
symbols of orders `m'` and `m` on `U` is a classical symbol of order `m' + m` on `U`, whose terms
`cₖ = ∑_{i + j = k} bᵢ ∘ aⱼ` collect the products of the terms of total degree drop `k`. This is
not the composition of the operators: the lower order terms of the symbol of a composition of
operators also involve derivatives of the symbols. -/
def comp (b : LocalClassicalSymbol U W Y m') (a : LocalClassicalSymbol U V W m) :
    LocalClassicalSymbol U V Y (m' + m) where
  toLocalSymbol := b.toLocalSymbol.comp a.toLocalSymbol
  term := compTerms b.term a.term
  exists_remainder' := ⟨default, fun N => exists_remainder_comp default b a N⟩

variable (b : LocalClassicalSymbol U W Y m') (a : LocalClassicalSymbol U V W m)

@[simp]
theorem toLocalSymbol_comp : (b.comp a).toLocalSymbol = b.toLocalSymbol.comp a.toLocalSymbol :=
  (rfl)

@[simp]
theorem term_comp (k : ℕ) : (b.comp a).term k = compTerms b.term a.term k :=
  (rfl)

/-- **The principal symbol is multiplicative** for the pointwise composition. -/
@[simp]
theorem principal_comp : (b.comp a).principal = b.principal.comp a.principal :=
  LocalHomogeneousSymbol.coefficient_injective (funext fun z => by simp)

theorem comp_add (a₁ a₂ : LocalClassicalSymbol U V W m) :
    b.comp (a₁ + a₂) = b.comp a₁ + b.comp a₂ :=
  ext (LocalSymbol.comp_add _ _ _)

theorem add_comp (b₁ b₂ : LocalClassicalSymbol U W Y m') :
    (b₁ + b₂).comp a = b₁.comp a + b₂.comp a :=
  ext (LocalSymbol.add_comp _ _ _)

@[simp]
theorem comp_smul (c : ℂ) : b.comp (c • a) = c • b.comp a :=
  ext (LocalSymbol.comp_smul _ _ _)

@[simp]
theorem smul_comp (c : ℂ) : (c • b).comp a = c • b.comp a :=
  ext (LocalSymbol.smul_comp _ _ _)

@[simp]
theorem comp_zero : b.comp (0 : LocalClassicalSymbol U V W m) = 0 :=
  ext (LocalSymbol.comp_zero _)

@[simp]
theorem zero_comp : (0 : LocalClassicalSymbol U W Y m').comp a = 0 :=
  ext (LocalSymbol.zero_comp _)

@[simp]
theorem comp_neg : b.comp (-a) = -b.comp a :=
  ext (LocalSymbol.comp_neg _ _)

@[simp]
theorem neg_comp : (-b).comp a = -b.comp a :=
  ext (LocalSymbol.neg_comp _ _)

theorem comp_sub (a₁ a₂ : LocalClassicalSymbol U V W m) :
    b.comp (a₁ - a₂) = b.comp a₁ - b.comp a₂ :=
  ext (LocalSymbol.comp_sub _ _ _)

theorem sub_comp (b₁ b₂ : LocalClassicalSymbol U W Y m') :
    (b₁ - b₂).comp a = b₁.comp a - b₂.comp a :=
  ext (LocalSymbol.sub_comp _ _ _)

/-- The composition of two cut-off homogeneous terms is the cut-off composition of the terms, for
the product cutoff. -/
theorem ofHomogeneous_comp_ofHomogeneous (χ χ' : FrequencyCutoff (CoordinateSpace n))
    (b : LocalHomogeneousSymbol U W Y m') (a : LocalHomogeneousSymbol U V W m) :
    (ofHomogeneous χ b).comp (ofHomogeneous χ' a) = ofHomogeneous (χ * χ') (b.comp a) :=
  ext (LocalSymbol.coefficient_injective (funext fun p => by
    simp [LocalHomogeneousSymbol.coefficient_cutoffSymbol, smul_smul, mul_comm]))

/-- The composition commutes with restriction to a smaller open set. -/
@[simp]
theorem restrict_comp (h : U' ≤ U) : restrict h (b.comp a) = (restrict h b).comp (restrict h a) :=
  ext (by simp)

/-- The composition of the cut-off extensions `ψ' b` and `ψ a` is the cut-off extension
`(ψ' ψ) (b ∘ a)` by the product of the cutoffs. -/
theorem extend_comp_extend {ψ ψ' : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψU : tsupport ψ ⊆ U) (hψ' : ContDiff ℝ ∞ ψ') (hψ'U : tsupport ψ' ⊆ U) :
    (extend ψ' hψ' hψ'U b).comp (extend ψ hψ hψU a) =
      extend (ψ' * ψ) (hψ'.mul hψ) (tsupport_mul_subset_right.trans hψU) (b.comp a) :=
  ClassicalSymbol.ext (by simp [LocalSymbol.extend_comp_extend])

end Comp

end LocalClassicalSymbol

namespace ClassicalSymbol

variable {U : TopologicalSpace.Opens (CoordinateSpace n)} {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {m m' : ℝ}

/-- On `U`, the terms of the composition of two expansions on `ℝⁿ` restrict to the terms of the
composition of the restricted expansions. -/
@[simp]
theorem restrict_compTerms
    (q : (i : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W Y (m' - i))
    (p : (j : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j))
    (k : ℕ) :
    HomogeneousSymbol.restrict U (ClassicalSymbol.compTerms q p k) =
      LocalClassicalSymbol.compTerms (fun i => HomogeneousSymbol.restrict U (q i))
        (fun j => HomogeneousSymbol.restrict U (p j)) k :=
  LocalHomogeneousSymbol.coefficient_injective <| funext fun ⟨x, ξ⟩ => by
    by_cases hx : x ∈ U <;>
      simp [LocalClassicalSymbol.coefficient_compTerms, coefficient_compTerms,
        HomogeneousSymbol.coefficient_restrict_of_mem,
        HomogeneousSymbol.coefficient_restrict_of_notMem, hx]

/-- On `U`, the composition of classical symbols on `ℝⁿ` restricts to the composition of the
restrictions. -/
@[simp]
theorem restrict_comp (b : ClassicalSymbol n W Y m') (a : ClassicalSymbol n V W m) :
    restrict U (b.comp a) = (restrict U b).comp (restrict U a) :=
  LocalClassicalSymbol.ext (by simp)

end ClassicalSymbol

end TauCeti
