/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Composition and commutators of classical symbols

Let `a` be a classical symbol of order `m'` with values in `W →L[ℂ] U` and `b` a classical symbol
of order `m` with values in `V →L[ℂ] W` that vanishes for positions outside a compact set. This
file shows that their composition symbol `a # b` (`TauCeti.Symbol.sharp`), whose quantization is
`Op(a) ∘ Op(b)`, is again classical, of order `m' + m`, and computes its homogeneous terms. As a
consequence, the commutator `a # b - b # a` of two classical symbols with commuting principal
symbols is classical of order `m' + m - 1`, with an explicit leading term. When one of them is a
scalar symbol times the identity, that leading term is `-i` times the Poisson bracket of the
principal symbols.

Each term `((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of the composition expansion is a
classical symbol of order `m' + m - k` (`TauCeti.ClassicalSymbol.sharpTerm`), built from the
pointwise composition and the derivatives of classical symbols. Collecting the homogeneous terms of
the same degree, the term of degree `m' + m - j` of `a # b` is the sum over `k ≤ j` of the
homogeneous term of index `j - k` of `sharpTerm a b k`. Expanding each `sharpTerm a b k` into the
homogeneous terms of `a` and `b`, this is the formal composition
`TauCeti.ClassicalSymbol.sharpTerms a.term b.term` of the two expansions,

`(a # b)_{m'+m-k} = ∑_{i + j + r = k} ((-i)ʳ / r!) ∑_{|w| = r} ∂_ξ^w a_{m'-i} ∘ ∂_x^w b_{m-j}`.

In particular the principal symbol of `a # b` is `a_{m'} ∘ b_m`, and its next term is

`a_{m'} ∘ b_{m-1} + a_{m'-1} ∘ b_m - i ∑ⱼ ∂_{ξⱼ} a_{m'} ∘ ∂_{xⱼ} b_m`.

## Main results

* `TauCeti.ClassicalSymbol.sharp`: **the composition of classical symbols is classical**, with the
  terms `sharpTerms a.term b.term` (`TauCeti.ClassicalSymbol.term_sharp`), the formal composition
  of the expansions of `a` and `b`.
* `TauCeti.ClassicalSymbol.exists_remainder_sharpTerms_of_isAsymptoticSum`: any asymptotic sum of
  the terms of the composition expansion has the classical expansion with the terms
  `sharpTerms a.term b.term`; this also gives the classical composition with a properly supported
  left factor, `TauCeti.ClassicalSymbol.properSharp`.
* `TauCeti.ClassicalSymbol.principal_sharp`: the principal symbol of `a # b` is `a_{m'} ∘ b_m`.
* `TauCeti.ClassicalSymbol.coefficient_term_one_sharp`: the term of degree `m' + m - 1` of `a # b`.
* `TauCeti.ClassicalSymbol.sharpCommutator`: the commutator symbol `a # b - b # a` of two classical
  symbols with values in `V →L[ℂ] V`, whose principal symbol is the pointwise commutator
  `[a_{m'}, b_m]` (`TauCeti.ClassicalSymbol.principal_sharpCommutator`).
* `TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator`: **the commutator formula**. If
  the principal symbols commute, the commutator is a classical symbol of order `m' + m - 1` with
  principal symbol `-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{ξⱼ} b_m ∂_{xⱼ} a_{m'})` plus the
  commutators `[a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]`.

  Commuting principal symbols do not remove the two commutators of a principal with a subprincipal
  term.
* `TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator_of_forall_commute`: **the Poisson
  bracket formula**. If every value of `a` commutes with every operator on `V`, the commutator has
  order `m' + m - 1` and principal symbol
  `-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{xⱼ} a_{m'} ∂_{ξⱼ} b_m)`; then all homogeneous terms of `a`
  are central, so the subprincipal commutators vanish
  (`TauCeti.ClassicalSymbol.smul_sum_add_add_eq_smul_sum_of_forall_commute`).
* `TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator_scalar`: the case of a scalar
  symbol `p` times the identity (`TauCeti.ClassicalSymbol.scalar`) and a symbol `b` with values in
  `V →L[ℂ] V`: the principal symbol of the commutator is
  `-i ∑ⱼ (∂_{ξⱼ} p_{m'} ∂_{xⱼ} b_m - ∂_{xⱼ} p_{m'} ∂_{ξⱼ} b_m)`.
* `TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator_of_scalar`: for scalar symbols the
  commutator has order `m' + m - 1` and principal symbol `-i {a_{m'}, b_m}`, with the Poisson
  bracket `{p, q} = ∑ⱼ (∂_{ξⱼ} p ∂_{xⱼ} q - ∂_{xⱼ} p ∂_{ξⱼ} q)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8 and
  the remarks following it.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open Finset

namespace TauCeti

open HomogeneousSymbol

namespace ClassicalSymbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The terms of the composition expansion -/

section Term

/-- The term `((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of the composition expansion, as a
classical symbol of order `m' + m - k`. It is defined by the recursion of
`TauCeti.Symbol.sharpTerm`, whose full symbol it has (`TauCeti.ClassicalSymbol.toSymbol_sharpTerm`):
`sharpTerm a b (k + 1) = (-i / (k + 1)) ∑ⱼ sharpTerm (∂_{ξⱼ} a) (∂_{xⱼ} b) k`, starting from the
pointwise composition `sharpTerm a b 0 = a ∘ b`. -/
def sharpTerm : {m m' : ℝ} → ClassicalSymbol n W U m' → ClassicalSymbol n V W m → (k : ℕ) →
    ClassicalSymbol n V U (m' + m - k)
  | _, _, a, b, 0 => inclusion 0 (by simp) (a.comp b)
  | _, _, a, b, k + 1 => inclusion 0 (by push_cast; ring)
      ((-Complex.I / (k + 1)) • ∑ j, sharpTerm (frequencyDeriv j a) (spatialDeriv j b) k)

theorem sharpTerm_zero (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m) :
    a.sharpTerm b 0 = inclusion 0 (by simp) (a.comp b) := by
  rw [sharpTerm]

theorem sharpTerm_succ (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m) (k : ℕ) :
    a.sharpTerm b (k + 1) = inclusion 0 (by push_cast; ring)
      ((-Complex.I / (k + 1)) • ∑ j, (frequencyDeriv j a).sharpTerm (spatialDeriv j b) k) := by
  rw [sharpTerm]

/-- The full symbol of the classical term `sharpTerm a b k` is the term `Symbol.sharpTerm` of the
composition expansion of the full symbols. -/
@[simp]
theorem toSymbol_sharpTerm (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m) (k : ℕ) :
    (a.sharpTerm b k).toSymbol = a.toSymbol.sharpTerm b.toSymbol k := by
  induction k generalizing m m' with
  | zero =>
    rw [sharpTerm_zero, Symbol.sharpTerm_zero]
    ext1
    simp
  | succ k ih =>
    rw [sharpTerm_succ, Symbol.sharpTerm_succ]
    ext1
    simp [ih]

/-- The homogeneous term of degree `m' + m - k - l` of `sharpTerm a b k` is
`∑_{i + j = l} HomogeneousSymbol.sharpTerm k a_{m'-i} b_{m-j}`. -/
theorem coefficient_term_sharpTerm (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m)
    (k l : ℕ) :
    ((a.sharpTerm b k).term l).coefficient =
      ∑ i ∈ range (l + 1),
        (HomogeneousSymbol.sharpTerm k (a.term i) (b.term (l - i))).coefficient := by
  induction k generalizing m' a b with
  | zero =>
    rw [ClassicalSymbol.sharpTerm_zero, term_inclusion_zero, coefficient_castDegree, term_comp]
    funext z
    simp [coefficient_compTerms]
  | succ k ih =>
    rw [ClassicalSymbol.sharpTerm_succ, term_inclusion_zero, coefficient_castDegree, term_smul,
      term_sum]
    funext z
    simp only [HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_sum,
      Pi.smul_apply, Finset.sum_apply, ih, HomogeneousSymbol.sharpTerm_succ, term_frequencyDeriv,
      term_spatialDeriv, sharpTerm_castDegree_left, coefficient_castDegree, smul_sum]
    exact Finset.sum_comm

end Term

/-! ### The homogeneous terms of a composition -/

section Terms

variable (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m)

/-- The term `c_j` of the formal composition `sharpTerms a.term b.term` collects the terms of
degree `m' + m - j` of the classical symbols `sharpTerm a b k`, `k ≤ j`: it is
`∑_{k ≤ j} (sharpTerm a b k)_{j - k}`. -/
theorem coefficient_sharpTerms_eq_sum_term_sharpTerm (j : ℕ)
    (z : CoordinateSpace n × CoordinateSpace n) :
    (sharpTerms a.term b.term j).coefficient z =
      ∑ k ∈ range (j + 1), ((a.sharpTerm b k).term (j - k)).coefficient z := by
  rw [coefficient_sharpTerms]
  simp only [coefficient_term_sharpTerm, Finset.sum_apply]
  exact (sum_range_sum_range_tsub_eq_sum_ite
    (fun r i j ↦ (HomogeneousSymbol.sharpTerm r (a.term i) (b.term j)).coefficient z) j).symm

end Terms

/-! ### The composition of classical symbols -/

/-- **Classical remainders of the composition expansion.** If a symbol `c` of order `m' + m` is an
asymptotic sum `c ∼ ∑ₖ sharpTerm a b k` of the terms of the composition expansion of classical
symbols `a` and `b`, then its remainder after the first `N` homogeneous terms
`sharpTerms a.term b.term` has order `m' + m - N`: it is the remainder of the asymptotic sum after
`N` terms, plus the remainder after `N - k` homogeneous terms of each term `sharpTerm a b k`,
`k < N`. This applies to the composition symbol `a # b` (`TauCeti.Symbol.isAsymptoticSum_sharp`)
and to the composition symbol with a properly supported left factor
(`TauCeti.Symbol.isAsymptoticSum_properSharp`). -/
theorem exists_remainder_sharpTerms_of_isAsymptoticSum (a : ClassicalSymbol n W U m')
    (b : ClassicalSymbol n V W m) {c : Symbol n V U (m' + m)}
    (hc : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (Symbol.inclusion (by simp) c)
      (a.toSymbol.sharpTerm b.toSymbol))
    (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    ∃ r : Symbol n V U (m' + m - N), ∀ p, r.coefficient p =
      c.coefficient p - ∑ j ∈ range N, χ p.2 • (sharpTerms a.term b.term j).coefficient p := by
  obtain ⟨r, hr⟩ := exists_remainder_of_isAsymptoticSum (a.sharpTerm b)
    (by simpa [toSymbol_sharpTerm] using hc) χ N
  exact ⟨r, fun p ↦ by simp [hr p, coefficient_sharpTerms_eq_sum_term_sharpTerm]⟩

section Sharp

variable [CompleteSpace W] [CompleteSpace U]

/-- **The composition of classical symbols is classical.** For classical symbols `a` of order
`m'` and `b` of order `m`, with `b` of compact spatial support, the composition symbol `a # b`,
whose quantization is `Op(a) ∘ Op(b)`, is a classical symbol of order `m' + m`. Its homogeneous
terms are the formal composition `sharpTerms a.term b.term` of the expansions of `a` and `b`; the
term of degree `m' + m - j` is `∑_{k ≤ j} (sharpTerm a b k)_{j - k}`
(`TauCeti.ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm`). -/
def sharp (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m)
    (hb : b.toSymbol.HasCompactSpatialSupport) : ClassicalSymbol n V U (m' + m) where
  toSymbol := a.toSymbol.sharp b.toSymbol hb
  term := sharpTerms a.term b.term
  exists_remainder' := ⟨default, exists_remainder_sharpTerms_of_isAsymptoticSum a b
    (Symbol.isAsymptoticSum_sharp hb) default⟩

variable (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m)
  (hb : b.toSymbol.HasCompactSpatialSupport)

@[simp]
theorem toSymbol_sharp : (a.sharp b hb).toSymbol = a.toSymbol.sharp b.toSymbol hb :=
  (rfl)

@[simp]
theorem term_sharp (j : ℕ) : (a.sharp b hb).term j = sharpTerms a.term b.term j :=
  (rfl)

/-- **The principal symbol of a composition** is the composition of the principal symbols. -/
@[simp]
theorem principal_sharp : (a.sharp b hb).principal = a.principal.comp b.principal := by
  ext1
  funext z
  simp

/-- The term of degree `m' + m - 1` of the composition `a # b` of classical symbols is
`a_{m'} ∘ b_{m-1} + a_{m'-1} ∘ b_m - i ∑ⱼ ∂_{ξⱼ} a_{m'} ∘ ∂_{xⱼ} b_m`. -/
theorem coefficient_term_one_sharp (z : CoordinateSpace n × CoordinateSpace n) :
    ((a.sharp b hb).term 1).coefficient z =
      (a.principal.coefficient z).comp ((b.term 1).coefficient z) +
        ((a.term 1).coefficient z).comp (b.principal.coefficient z) -
        Complex.I • ∑ j, ((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient
          z).comp ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z) := by
  rw [term_sharp, coefficient_sharpTerms_one, principal_def, principal_def]
  simp

@[simp]
theorem zero_sharp : (0 : ClassicalSymbol n W U m').sharp b hb = 0 :=
  ext (Symbol.zero_sharp hb)

@[simp]
theorem sharp_zero (hb : (0 : ClassicalSymbol n V W m).toSymbol.HasCompactSpatialSupport) :
    a.sharp 0 hb = 0 :=
  ext (Symbol.sharp_zero _)

theorem add_sharp (a₁ a₂ : ClassicalSymbol n W U m') :
    (a₁ + a₂).sharp b hb = a₁.sharp b hb + a₂.sharp b hb :=
  ext (Symbol.add_sharp _ _ hb)

theorem sharp_add {b₁ b₂ : ClassicalSymbol n V W m} (hb₁ : b₁.toSymbol.HasCompactSpatialSupport)
    (hb₂ : b₂.toSymbol.HasCompactSpatialSupport) :
    a.sharp (b₁ + b₂) (hb₁.add hb₂) = a.sharp b₁ hb₁ + a.sharp b₂ hb₂ :=
  ext (Symbol.sharp_add _ hb₁ hb₂)

@[simp]
theorem smul_sharp (c : ℂ) : (c • a).sharp b hb = c • a.sharp b hb :=
  ext (Symbol.smul_sharp c _ hb)

@[simp]
theorem sharp_smul (c : ℂ) : a.sharp (c • b) (hb.smul c) = c • a.sharp b hb :=
  ext (Symbol.sharp_smul _ hb c)

@[simp]
theorem neg_sharp : (-a).sharp b hb = -a.sharp b hb :=
  ext (Symbol.neg_sharp _ hb)

@[simp]
theorem sharp_neg : a.sharp (-b) hb.neg = -a.sharp b hb :=
  ext (Symbol.sharp_neg _ hb)

theorem sub_sharp (a₁ a₂ : ClassicalSymbol n W U m') :
    (a₁ - a₂).sharp b hb = a₁.sharp b hb - a₂.sharp b hb :=
  ext (Symbol.sub_sharp _ _ hb)

theorem sharp_sub {b₁ b₂ : ClassicalSymbol n V W m} (hb₁ : b₁.toSymbol.HasCompactSpatialSupport)
    (hb₂ : b₂.toSymbol.HasCompactSpatialSupport) :
    a.sharp (b₁ - b₂) (hb₁.sub hb₂) = a.sharp b₁ hb₁ - a.sharp b₂ hb₂ :=
  ext (Symbol.sharp_sub _ hb₁ hb₂)

end Sharp

/-! ### Commutators -/

section Commutator

variable [CompleteSpace V]

/-- The commutator symbol `a # b - b # a` of classical symbols with values in `V →L[ℂ] V`, both
of compact spatial support: the symbol of the commutator `[Op(a), Op(b)]`, a classical symbol of
order `m' + m`. -/
def sharpCommutator (a : ClassicalSymbol n V V m') (b : ClassicalSymbol n V V m)
    (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport) :
    ClassicalSymbol n V V (m' + m) :=
  a.sharp b hb - inclusion 0 (by push_cast; ring) (b.sharp a ha)

variable (a : ClassicalSymbol n V V m') (b : ClassicalSymbol n V V m)
  (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport)

@[simp]
theorem coefficient_toSymbol_sharpCommutator (z : CoordinateSpace n × CoordinateSpace n) :
    (sharpCommutator a b ha hb).toSymbol.coefficient z =
      (a.toSymbol.sharp b.toSymbol hb).coefficient z -
        (b.toSymbol.sharp a.toSymbol ha).coefficient z := by
  simp [sharpCommutator]

@[simp]
theorem coefficient_term_sharpCommutator (j : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    ((sharpCommutator a b ha hb).term j).coefficient z =
      ((a.sharp b hb).term j).coefficient z - ((b.sharp a ha).term j).coefficient z := by
  simp [sharpCommutator]

/-- The principal symbol of the commutator `a # b - b # a` is the pointwise commutator
`[a_{m'}, b_m]` of the principal symbols. -/
@[simp]
theorem principal_sharpCommutator :
    (sharpCommutator a b ha hb).principal =
      a.principal.comp b.principal - (b.principal.comp a.principal).castDegree (add_comm m m') := by
  ext1
  funext z
  simp

/-- **The commutator formula.** If the principal symbols of the classical symbols `a` and `b`
commute, their commutator `a # b - b # a` is a classical symbol of order `m' + m - 1`, with
principal symbol

`-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{ξⱼ} b_m ∂_{xⱼ} a_{m'}) + [a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]`.

The commutators of a principal with a subprincipal term remain, even though the principal terms
commute. -/
theorem exists_inclusion_eq_sharpCommutator
    (h : ∀ z, (a.principal.coefficient z).comp (b.principal.coefficient z) =
      (b.principal.coefficient z).comp (a.principal.coefficient z)) :
    ∃ c : ClassicalSymbol n V V (m' + m - 1), inclusion 1 (by simp) c = sharpCommutator a b ha hb ∧
      ∀ z, c.principal.coefficient z =
        -Complex.I • ∑ j,
          ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) -
          (((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z))) +
        ((a.principal.coefficient z).comp ((b.term 1).coefficient z) -
          ((b.term 1).coefficient z).comp (a.principal.coefficient z)) +
        (((a.term 1).coefficient z).comp (b.principal.coefficient z) -
          (b.principal.coefficient z).comp ((a.term 1).coefficient z)) := by
  have h0 : (sharpCommutator a b ha hb).principal = 0 := by
    ext1
    funext z
    have hz := h z
    simp only [coefficient_principal] at hz
    simp [hz]
  obtain ⟨c, hc⟩ := (principal_eq_zero_iff_exists_inclusion _).1 h0
  refine ⟨c, hc, fun z => ?_⟩
  rw [coefficient_principal_of_inclusion_eq hc, coefficient_term_sharpCommutator,
    coefficient_term_one_sharp, coefficient_term_one_sharp, Finset.sum_sub_distrib, smul_sub,
    neg_smul, neg_smul]
  abel

omit [CompleteSpace V] in
/-- For a central symbol `a`, the principal symbol in the commutator formula
(`TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator`) is the Poisson bracket term: if
every value of `a` commutes with every operator on `V`, then

`-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{ξⱼ} b_m ∂_{xⱼ} a_{m'}) + [a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]`

equals `-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{xⱼ} a_{m'} ∂_{ξⱼ} b_m)`, since all homogeneous terms of
`a` and the spatial derivatives of its principal symbol are central as well. -/
theorem smul_sum_add_add_eq_smul_sum_of_forall_commute
    (hc : ∀ z (T : V →L[ℂ] V), Commute (a.toSymbol.coefficient z) T)
    (z : CoordinateSpace n × CoordinateSpace n) :
    -Complex.I • ∑ j,
        ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) -
        (((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z))) +
      ((a.principal.coefficient z).comp ((b.term 1).coefficient z) -
        ((b.term 1).coefficient z).comp (a.principal.coefficient z)) +
      (((a.term 1).coefficient z).comp (b.principal.coefficient z) -
        (b.principal.coefficient z).comp ((a.term 1).coefficient z)) =
    -Complex.I • ∑ j,
        ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) -
        (((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z))) := by
  -- The homogeneous terms of `a` and the spatial derivatives of its principal symbol are central.
  have hterm (k : ℕ) (T : V →L[ℂ] V) :
      ((a.term k).coefficient z).comp T = T.comp ((a.term k).coefficient z) :=
    (commute_coefficient_term (fun q => hc q T) k z).eq
  have hx (j : Fin n) (T : V →L[ℂ] V) :
      ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp T =
        T.comp ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z) := by
    rw [← principal_spatialDeriv, coefficient_principal]
    exact (commute_coefficient_term (fun q => by
      simpa using Symbol.commute_coefficient_spatialDeriv (fun q' => hc q' T) j q) 0 z).eq
  rw [coefficient_principal, hterm 0, hterm 1, sub_self, sub_self, add_zero, add_zero]
  simp only [← hx]

/-- **The Poisson bracket formula for a central symbol.** If every value of the full symbol of
`a` commutes with every operator on `V`, as for a scalar symbol times the identity, the commutator
`a # b - b # a` with a classical symbol `b` is a classical symbol of order `m' + m - 1` with
principal symbol

`-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{xⱼ} a_{m'} ∂_{ξⱼ} b_m)`,

`-i` times the Poisson bracket of the principal symbols. Unlike for symbols whose principal symbols
merely commute (`TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator`), no commutators
with the subprincipal terms remain: all homogeneous terms of `a` are central as well
(`TauCeti.ClassicalSymbol.commute_coefficient_term`). -/
theorem exists_inclusion_eq_sharpCommutator_of_forall_commute
    (hc : ∀ z (T : V →L[ℂ] V), Commute (a.toSymbol.coefficient z) T) :
    ∃ c : ClassicalSymbol n V V (m' + m - 1), inclusion 1 (by simp) c = sharpCommutator a b ha hb ∧
      ∀ z, c.principal.coefficient z =
        -Complex.I • ∑ j,
          ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) -
          (((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z))) := by
  obtain ⟨c, hc', hσ⟩ := exists_inclusion_eq_sharpCommutator a b ha hb fun z => by
    simpa [ContinuousLinearMap.mul_def] using (commute_coefficient_term (fun q => hc q _) 0 z).eq
  exact ⟨c, hc', fun z => by rw [hσ z, smul_sum_add_add_eq_smul_sum_of_forall_commute a b hc z]⟩

/-- **The Poisson bracket formula.** For scalar classical symbols `a` and `b` of compact spatial
support, the commutator `a # b - b # a` is a classical symbol of order `m' + m - 1` whose principal
symbol is `-i {a_{m'}, b_m}`, with the Poisson bracket
`{p, q} = ∑ⱼ (∂_{ξⱼ} p ∂_{xⱼ} q - ∂_{xⱼ} p ∂_{ξⱼ} q)`. -/
theorem exists_inclusion_eq_sharpCommutator_of_scalar (a : ClassicalSymbol n ℂ ℂ m')
    (b : ClassicalSymbol n ℂ ℂ m) (ha : a.toSymbol.HasCompactSpatialSupport)
    (hb : b.toSymbol.HasCompactSpatialSupport) :
    ∃ c : ClassicalSymbol n ℂ ℂ (m' + m - 1), inclusion 1 (by simp) c = sharpCommutator a b ha hb ∧
      ∀ z, c.principal.coefficient z =
        -Complex.I • ∑ j,
          ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) -
          (((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z))) :=
  -- Continuous linear endomorphisms of `ℂ` commute.
  exists_inclusion_eq_sharpCommutator_of_forall_commute a b ha hb fun z T => by
    have h (f : ℂ →L[ℂ] ℂ) (x : ℂ) : f x = x * f 1 := by simpa using f.map_smul x 1
    rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    ext1
    simp only [ContinuousLinearMap.comp_apply]
    rw [h (a.toSymbol.coefficient z), h T (a.toSymbol.coefficient z 1), mul_comm]

/-- **The Poisson bracket formula for a scalar symbol times the identity.** For a scalar classical
symbol `p` and a classical symbol `b` with values in the endomorphisms of `V`, both of compact
spatial support, the commutator of `p · Id_V` and `b` is a classical symbol of order `m' + m - 1`
with principal symbol

`-i ∑ⱼ (∂_{ξⱼ} p_{m'} ∂_{xⱼ} b_m - ∂_{xⱼ} p_{m'} ∂_{ξⱼ} b_m)`. -/
theorem exists_inclusion_eq_sharpCommutator_scalar (p : ClassicalSymbol n ℂ ℂ m')
    (hp : p.toSymbol.HasCompactSpatialSupport) :
    ∃ c : ClassicalSymbol n V V (m' + m - 1),
      inclusion 1 (by simp) c =
        sharpCommutator (scalar V p) b (hasCompactSpatialSupport_toSymbol_scalar p hp) hb ∧
      ∀ z, c.principal.coefficient z =
        -Complex.I • ∑ j,
          ((p.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z 1 •
            (b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z -
          (p.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z 1 •
            (b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z) := by
  obtain ⟨c, hc, hσ⟩ := exists_inclusion_eq_sharpCommutator_of_forall_commute (scalar V p) b
    (hasCompactSpatialSupport_toSymbol_scalar p hp) hb (commute_coefficient_toSymbol_scalar p)
  refine ⟨c, hc, fun z => ?_⟩
  simp only [hσ z, ← principal_frequencyDeriv, ← principal_spatialDeriv, frequencyDeriv_scalar,
    spatialDeriv_scalar, coefficient_principal, coefficient_term_scalar,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

end Commutator

end ClassicalSymbol

end TauCeti
