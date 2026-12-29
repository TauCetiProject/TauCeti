/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Geometry.Symplectic.Darboux.Basis
public import TauCeti.Geometry.Symplectic.PolarCompatible
public import TauCeti.Geometry.Symplectic.Restrict
import TauCeti.Geometry.Symplectic.Complex.JointEigenvector
import TauCeti.Geometry.Symplectic.Complex.Module.Hom
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Weight decompositions of symplectic representations of compact abelian groups

Let `π` be a continuous linear action of a compact commutative group `G` on a finite-dimensional
real space `E` preserving a symplectic form `ω`. This file proves that `π` splits into rotations of
complex lines: there are a Darboux basis `(q₁, p₁, …, qₙ, pₙ)` of `(E, ω)` and continuous
characters `χ₁, …, χₙ : G → S¹` such that, writing `χₖ(g) = a + b i`,

`π g qₖ = a qₖ + b pₖ`,  `π g pₖ = -b qₖ + a pₖ`

(`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq`). In the complex coordinates
`zₖ = qₖ + i pₖ` dual to this basis, `ω = Σ dqₖ ∧ dpₖ` and `g` acts by `zₖ ↦ χₖ(g) zₖ`. This is
the weight decomposition of the isotropy representation of a compact torus at a fixed point of a
symplectic action, the linear input of the local model `TauCeti.weightRotation` near such a point.

The underlying algebraic statement is available separately
(`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_pairwise_commute`). Its
hypotheses are a complex structure `J` compatible with `ω` and an arbitrary pairwise commuting
family `f` of `J`-complex-linear maps preserving `ω`, with no group, topology or norm. It yields a
Darboux basis with `pₖ = J qₖ` in which each `fᵢ` rotates every line `span(qₖ, J qₖ)` by a
complex number of modulus one. The same splitting works for any commuting family of
`J`-complex-linear maps preserving the symplectic complements of their joint complex eigenlines
(`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_forall_mapsTo`), in particular
for commuting `J`-complex-linear elements of the symplectic Lie algebra `sp(V, ω)`
(`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_skewAdjoint`), which then act
on each line by an arbitrary complex number. For a compact abelian group,
`TauCeti.SymplecticForm.exists_compatible_forall_isComplexLinearMap` supplies `J`, and continuity
of `π` makes the rotation numbers continuous characters of `G`.

No inner product on `E` is assumed and the characters need not be distinct: a character may occur
several times, and a trivial character marks a fixed direction.

## Main results

* `TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_pairwise_commute`: a
  commuting family of complex-linear symplectic maps is simultaneously diagonal, by unit complex
  numbers, in a Darboux basis adapted to `J`.
* `TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_skewAdjoint`: a commuting
  family of complex-linear elements of `sp(V, ω)` is simultaneously diagonal, by complex numbers,
  in a Darboux basis adapted to `J`.
* `TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq`: the weight decomposition of a
  symplectic representation of a compact commutative group.
* `TauCeti.SymplecticForm.IsDarbouxBasis.finrank_add_card_le`: an isotropic subspace fixed by the
  representation has dimension at most `½ dim V` minus the number of nontrivial weights.
* `Module.Basis.ext_of_rotation`: a linear map is determined by the complex numbers by which it
  rotates the planes of a basis.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513, Section 2 (weights of the isotropy representation at a fixed point).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 27.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter II (complex representations of compact abelian
  groups split into characters).
-/

public section

open Module

universe u

namespace TauCeti

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

namespace SymplecticForm

variable {ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-! ### The splitting induction -/

/-- A joint eigenvector of a commuting family of complex-linear maps, normalized by
`ω(q, J q) = 1`. -/
private theorem exists_jointEigenvector_apply_eq_one [FiniteDimensional ℝ V] [Nontrivial V]
    (hJ : ω.Compatible J) {ι : Type*} (f : ι → V →ₗ[ℝ] V)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) (hfJ : ∀ i, IsComplexLinearMap J J (f i)) :
    ∃ (c : ι → ℂ) (q : V), ω q (J q) = 1 ∧ ∀ i, f i q = (c i).re • q + (c i).im • J q := by
  obtain ⟨c, v, hv, hcv⟩ := J.exists_jointEigenvector_of_pairwise_commute f hcomm hfJ
  have hr : 0 < ω v (J v) := hJ.tames v hv
  refine ⟨c, (Real.sqrt (ω v (J v)))⁻¹ • v, ?_, fun i ↦ ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  · simp only [map_smul, hcv i, smul_add, smul_comm (Real.sqrt (ω v (J v)))⁻¹]

/-- A complex-linear symplectic map rotating the line `span(q, J q)` preserves its symplectic
complement: it maps the line onto itself. -/
private theorem mapsTo_orthogonal_span_pair {f : V →ₗ[ℝ] V} (hf : ∀ x y, ω (f x) (f y) = ω x y)
    (hfJ : IsComplexLinearMap J J f) {q : V} (hq : ω q (J q) = 1) {a b : ℝ}
    (h : f q = a • q + b • J q) :
    ∀ x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}),
      f x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}) := by
  intro x hx
  simp only [mem_orthogonal_span_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] at hx ⊢
  have hab := sq_add_sq_eq_one_of_apply_eq hf hfJ (by rw [hq]; exact one_ne_zero) h
  have hJq := hfJ.apply_apply_eq_of_apply_eq h
  -- `q` and `J q` are the images of `a q - b J q` and `b q + a J q`.
  have h₁ : f (a • q - b • J q) = q := by
    rw [map_sub, map_smul, map_smul, h, hJq]
    linear_combination (norm := module) hab • q
  have h₂ : f (b • q + a • J q) = J q := by
    rw [map_add, map_smul, map_smul, h, hJq]
    linear_combination (norm := module) hab • J q
  have e₁ := hf (a • q - b • J q) x
  have e₂ := hf (b • q + a • J q) x
  rw [h₁] at e₁
  rw [h₂] at e₂
  beta_reduce at e₁ e₂
  rw [e₁, e₂]
  simp [hx.1, hx.2]

/-- For a `J`-invariant form, the symplectic complement of a complex line `span(q, J q)` is
`J`-invariant. -/
private theorem mapsTo_orthogonal_span_pair_apply (hJ : ω.Invariant J) (q : V) :
    ∀ x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}),
      J x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}) := by
  intro x hx
  simp only [mem_orthogonal_span_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] at hx ⊢
  have hinv := (ω.invariant_iff J).1 hJ
  beta_reduce at hinv
  refine ⟨?_, by rw [hinv]; exact hx.1⟩
  rw [← hinv q (J x), J.apply_apply]
  simp [hx.2]

/-- The complex line `span(q, J q)` of a nonzero vector, with its basis `(q, J q)` indexed by
`Fin 1 × Fin 2`. -/
private noncomputable def lineBasis (J : AlmostComplexStructure V) {q : V} (hq : q ≠ 0) :
    Basis (Fin 1 × Fin 2) ℝ (Submodule.span ℝ ({q, J q} : Set V)) :=
  (Basis.span ((J.linearIndependent_pair hq).comp Prod.snd fun _ _ h ↦
      Prod.ext (Subsingleton.elim _ _) h)).map
    (LinearEquiv.ofEq _ _ (by rw [Prod.snd_surjective.range_comp, Matrix.range_cons_cons_empty]))

private theorem coe_lineBasis_apply (J : AlmostComplexStructure V) {q : V} (hq : q ≠ 0)
    (k : Fin 1 × Fin 2) : (lineBasis J hq k : V) = ![q, J q] k.2 := by
  simp [lineBasis, Basis.span_apply]

/-- The symplectic complement of a complex line `span(q, J q)` of a nonzero vector has smaller
dimension than the ambient space. -/
private theorem finrank_orthogonal_span_pair_lt [FiniteDimensional ℝ V] {q : V} (hq : q ≠ 0) :
    finrank ℝ (ω.orthogonal (Submodule.span ℝ {q, J q})) < finrank ℝ V := by
  rw [ω.finrank_orthogonal]
  have hUpos : 0 < finrank ℝ V := Module.finrank_pos_iff_exists_ne_zero.2 ⟨q, hq⟩
  have hPpos : 0 < finrank ℝ (Submodule.span ℝ {q, J q}) :=
    Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨q, Submodule.subset_span (by simp)⟩, by simpa using hq⟩
  omega

/-- The basis `(q, J q)` of a complex line with `ω(q, J q) = 1` is a Darboux basis of the
restriction of `ω` to the line, whenever the line has a symplectic complement. -/
private theorem isDarbouxBasis_restrict_lineBasis {q : V} (hq : q ≠ 0) (hqJq : ω q (J q) = 1)
    (hcompl : IsCompl (Submodule.span ℝ {q, J q}) (ω.orthogonal (Submodule.span ℝ {q, J q}))) :
    (ω.restrict (Submodule.span ℝ {q, J q})
      (ω.toBilinForm.nondegenerate_restrict_of_disjoint_orthogonal ω.isRefl
        hcompl.disjoint)).IsDarbouxBasis (lineBasis J hq) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [coe_lineBasis_apply]
  · simp [coe_lineBasis_apply]
  · obtain rfl := Subsingleton.elim i j
    simp [coe_lineBasis_apply, hqJq]

/-- The invariance hypothesis of
`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_forall_mapsTo` passes to a
subspace `W` invariant under `J` and the family: the symplectic complement in `W` of a complex line
of `W` is the intersection of `W` with its symplectic complement in `V`. -/
private theorem forall_mapsTo_orthogonal_restrict {ι : Type*} {f : ι → V →ₗ[ℝ] V}
    {W : Submodule ℝ V} (hW : (ω.toBilinForm.restrict W).Nondegenerate) (hWJ : ∀ x ∈ W, J x ∈ W)
    (hWf : ∀ i, ∀ x ∈ W, f i x ∈ W)
    (hf : ∀ i q, ω q (J q) = 1 → (∀ j, ∃ a b : ℝ, f j q = a • q + b • J q) →
      ∀ x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}),
        f i x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}))
    (i : ι) (r : W) (hr : ω.restrict W hW r (J.restrict W hWJ r) = 1)
    (heig : ∀ j, ∃ a b : ℝ, (f j).restrict (hWf j) r = a • r + b • J.restrict W hWJ r) :
    ∀ x ∈ (ω.restrict W hW).orthogonal (Submodule.span ℝ {r, J.restrict W hWJ r}),
      (f i).restrict (hWf i) x ∈
        (ω.restrict W hW).orthogonal (Submodule.span ℝ {r, J.restrict W hWJ r}) := by
  intro x hx
  have hr' : ω r (J r) = 1 := by simpa using hr
  have heig' (j : ι) : ∃ a b : ℝ, f j r = a • (r : V) + b • J r := by
    obtain ⟨a, b, hab⟩ := heig j
    exact ⟨a, b, by simpa using congrArg Subtype.val hab⟩
  simp only [mem_orthogonal_span_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, restrict_toBilinForm, LinearMap.BilinForm.restrict_apply,
    AlmostComplexStructure.coe_restrict_apply, LinearMap.domRestrict_apply,
    LinearMap.coe_restrict_apply] at hx ⊢
  have h := hf i r hr' heig' x (by
    simp only [mem_orthogonal_span_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    exact hx)
  simpa only [mem_orthogonal_span_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] using h

/-- The induction on the dimension behind
`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_forall_mapsTo`: split off the
complex line of a joint eigenvector and recurse on its symplectic complement. -/
private theorem exists_isDarbouxBasis_aux {ι : Type*} (n : ℕ) :
    ∀ {U : Type u} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (ω : SymplecticForm U) (J : AlmostComplexStructure U) (f : ι → U →ₗ[ℝ] U),
      ω.Compatible J → (Pairwise fun i j ↦ Commute (f i) (f j)) →
      (∀ i, IsComplexLinearMap J J (f i)) →
      (∀ i q, ω q (J q) = 1 → (∀ j, ∃ a b : ℝ, f j q = a • q + b • J q) →
        ∀ x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}),
          f i x ∈ ω.orthogonal (Submodule.span ℝ {q, J q})) →
      finrank ℝ U ≤ n →
      ∃ (m : ℕ) (b : Basis (Fin m × Fin 2) ℝ U), ω.IsDarbouxBasis b ∧
        (∀ k, b (k, 1) = J (b (k, 0))) ∧
        ∀ i k, ∃ c : ℂ, f i (b (k, 0)) = c.re • b (k, 0) + c.im • b (k, 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U _ _ _ ω J f hJ hcomm hfJ hf hn
  rcases subsingleton_or_nontrivial U with _ | _
  · exact ⟨0, Basis.empty _, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
      fun k ↦ k.elim0, fun _ k ↦ k.elim0⟩
  -- Over `ℂ` the family has a joint eigenvector `q`. Its complex line `span(q, J q)` and the
  -- symplectic complement of that line are invariant, and the complement is again a symplectic
  -- space with a compatible complex structure, of smaller dimension.
  obtain ⟨c, q, hqJq, hcq⟩ := exists_jointEigenvector_apply_eq_one hJ f hcomm hfJ
  have hq : q ≠ 0 := fun h ↦ by simp [h] at hqJq
  -- The line `span(q, J q)` and its symplectic complement `W`, invariant under `J` and `f`.
  have hcompl : IsCompl (Submodule.span ℝ {q, J q}) (ω.orthogonal (Submodule.span ℝ {q, J q})) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint ω.isRefl).2
      (ω.disjoint_span_pair_orthogonal (by rw [hqJq]; exact one_ne_zero))
  have hWf (i : ι) := hf i q hqJq fun j ↦ ⟨_, _, hcq j⟩
  have hWJ := mapsTo_orthogonal_span_pair_apply hJ.invariant q
  let JW := J.restrict _ hWJ
  let ωW := ω.restrict (ω.orthogonal (Submodule.span ℝ {q, J q}))
    (ω.nondegenerate_restrict_orthogonal_of_isCompl hcompl)
  let fW (i : ι) := (f i).restrict (hWf i)
  have hJW : ωW.Compatible JW := hJ.restrict _ _ hWJ
  have hcommW : Pairwise fun i j ↦ Commute (fW i) (fW j) := fun i j hij ↦
    LinearMap.restrict_commute (hcomm hij) (hWf i) (hWf j)
  have hfJW (i : ι) : IsComplexLinearMap JW JW (fW i) :=
    (hfJ i).restrict hWJ (hWf i)
  have hfW := forall_mapsTo_orthogonal_restrict
    (ω.nondegenerate_restrict_orthogonal_of_isCompl hcompl) hWJ hWf hf
  obtain ⟨m, bW, hbW, hJbW, hrotW⟩ :=
    ih _ (lt_of_lt_of_le (finrank_orthogonal_span_pair_lt hq) hn) ωW JW fW hJW hcommW hfJW hfW
      le_rfl
  have hbP := isDarbouxBasis_restrict_lineBasis hq hqJq hcompl
  -- Concatenate the bases of the line and of `W` along their direct sum.
  let σ : (Fin 1 × Fin 2) ⊕ (Fin m × Fin 2) ≃ Fin (1 + m) × Fin 2 :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))
  let b := (((lineBasis J hq).prod bW).reindex σ).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have hb : ω.IsDarbouxBasis b :=
    (hbP.prod hbW).map (ω.isSymplectomorphism_prodEquivOfIsCompl hcompl)
  have hbl (a : Fin 2) : b (Fin.castAdd m 0, a) = ![q, J q] a := by
    simp [b, σ, Basis.reindex_apply, coe_lineBasis_apply]
  have hbr (j : Fin m) (a : Fin 2) : b (Fin.natAdd 1 j, a) = (bW (j, a) : U) := by
    simp [b, σ, Basis.reindex_apply]
  refine ⟨1 + m, b, hb, fun k ↦ ?_, fun i k ↦ ?_⟩
  · induction k using Fin.addCases with
    | left k =>
      obtain rfl := Subsingleton.elim k 0
      simp [hbl]
    | right j =>
      rw [hbr, hbr, hJbW j, AlmostComplexStructure.coe_restrict_apply]
  · induction k using Fin.addCases with
    | left k =>
      obtain rfl := Subsingleton.elim k 0
      exact ⟨c i, by simp [hbl, hcq i]⟩
    | right j =>
      obtain ⟨c', hc'⟩ := hrotW i j
      refine ⟨c', ?_⟩
      simpa [hbr, fW] using congrArg Subtype.val hc'

/-! ### Simultaneous diagonalization -/

/-- **Simultaneous normal form of commuting complex-linear maps.** Let `J` be a complex structure
compatible with a symplectic form `ω` on a finite-dimensional space, and let `f` be a pairwise
commuting family of `J`-complex-linear maps. Suppose that each `f i` preserves the symplectic
complement of every complex line `span(q, J q)`, normalized by `ω(q, J q) = 1`, on which all the
`f j` act by complex numbers. Then there is a Darboux basis `(q₁, p₁, …, qₙ, pₙ)` with
`pₖ = J qₖ` in which every `f i` acts on every line `span(qₖ, pₖ)` by a complex number
`c i k = a + b i`: `f i qₖ = a qₖ + b pₖ` and `f i pₖ = -b qₖ + a pₖ`.

The invariance hypothesis holds for maps preserving `ω`
(`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_pairwise_commute`) and for
elements of `sp(V, ω)`
(`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_skewAdjoint`). -/
theorem exists_isDarbouxBasis_forall_apply_eq_of_forall_mapsTo [FiniteDimensional ℝ V]
    (hJ : ω.Compatible J) {ι : Type*} (f : ι → V →ₗ[ℝ] V)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) (hfJ : ∀ i, IsComplexLinearMap J J (f i))
    (hf : ∀ i q, ω q (J q) = 1 → (∀ j, ∃ a b : ℝ, f j q = a • q + b • J q) →
      ∀ x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}),
        f i x ∈ ω.orthogonal (Submodule.span ℝ {q, J q})) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (c : ι → Fin n → ℂ), ω.IsDarbouxBasis b ∧
      (∀ k, b (k, 1) = J (b (k, 0))) ∧ ∀ i k,
        f i (b (k, 0)) = (c i k).re • b (k, 0) + (c i k).im • b (k, 1) ∧
        f i (b (k, 1)) = -(c i k).im • b (k, 0) + (c i k).re • b (k, 1) := by
  obtain ⟨n, b, hb, hbJ, hc⟩ := exists_isDarbouxBasis_aux _ ω J f hJ hcomm hfJ hf le_rfl
  choose c hc using hc
  refine ⟨n, b, c, hb, hbJ, fun i k ↦ ⟨hc i k, ?_⟩⟩
  rw [hbJ k, (hfJ i).apply_apply_eq_of_apply_eq (by rw [hc i k, hbJ]), neg_smul]

/-- **Simultaneous diagonalization of commuting complex-linear symplectic maps.** Let `J` be a
complex structure compatible with a symplectic form `ω` on a finite-dimensional space, and let
`f` be a pairwise commuting family of `J`-complex-linear maps preserving `ω`. Then there is a
Darboux basis `(q₁, p₁, …, qₙ, pₙ)` with `pₖ = J qₖ` in which every `f i` rotates every line
`span(qₖ, pₖ)` by a unit complex number `c i k = a + b i`:
`f i qₖ = a qₖ + b pₖ` and `f i pₖ = -b qₖ + a pₖ`. -/
theorem exists_isDarbouxBasis_forall_apply_eq_of_pairwise_commute [FiniteDimensional ℝ V]
    (hJ : ω.Compatible J) {ι : Type*} (f : ι → V →ₗ[ℝ] V)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) (hf : ∀ i x y, ω (f i x) (f i y) = ω x y)
    (hfJ : ∀ i, IsComplexLinearMap J J (f i)) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (c : ι → Fin n → Circle), ω.IsDarbouxBasis b ∧
      (∀ k, b (k, 1) = J (b (k, 0))) ∧ ∀ i k,
        f i (b (k, 0)) = (c i k : ℂ).re • b (k, 0) + (c i k : ℂ).im • b (k, 1) ∧
        f i (b (k, 1)) = -(c i k : ℂ).im • b (k, 0) + (c i k : ℂ).re • b (k, 1) := by
  obtain ⟨n, b, c, hb, hbJ, hc⟩ := exists_isDarbouxBasis_forall_apply_eq_of_forall_mapsTo hJ f
    hcomm hfJ fun i q hq heig ↦ by
      obtain ⟨a, b, h⟩ := heig i
      exact mapsTo_orthogonal_span_pair (hf i) (hfJ i) hq h
  have hq (k : Fin n) : ω (b (k, 0)) (J (b (k, 0))) ≠ 0 := by
    rw [← hbJ, hb.apply_fst_snd]
    simp
  have hnorm (i : ι) (k : Fin n) : ‖c i k‖ = 1 := by
    have h := sq_add_sq_eq_one_of_apply_eq (hf i) (hfJ i) (hq k) (by rw [(hc i k).1, hbJ])
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, h, Real.sqrt_one]
  let χ (i : ι) (k : Fin n) : Circle := ⟨c i k, mem_sphere_zero_iff_norm.2 (hnorm i k)⟩
  exact ⟨n, b, χ, hb, hbJ, hc⟩

/-- An element `A` of `sp(V, ω)` preserves the symplectic complement of any line on which it acts
by a complex number. -/
private theorem mapsTo_orthogonal_span_pair_of_skewAdjoint {A : V →ₗ[ℝ] V}
    (hA : A ∈ skewAdjointLieSubalgebra ω.toBilinForm) (hAJ : IsComplexLinearMap J J A) {q : V}
    {a b : ℝ}
    (h : A q = a • q + b • J q) :
    ∀ x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}),
      A x ∈ ω.orthogonal (Submodule.span ℝ {q, J q}) := by
  -- `A` preserves `span{q, J q}`, hence its symplectic complement.
  have hq : q ∈ Submodule.span ℝ {q, J q} := Submodule.subset_span (by simp)
  have hJq : J q ∈ Submodule.span ℝ {q, J q} := Submodule.subset_span (by simp)
  have hspan : Submodule.span ℝ {q, J q} ≤ (Submodule.span ℝ {q, J q}).comap A := by
    refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
    · rw [SetLike.mem_coe, Submodule.mem_comap, h]
      exact add_mem (Submodule.smul_mem _ _ hq) (Submodule.smul_mem _ _ hJq)
    · rw [SetLike.mem_coe, Submodule.mem_comap, hAJ.apply_apply_eq_of_apply_eq h]
      exact add_mem (Submodule.smul_mem _ _ hq) (Submodule.smul_mem _ _ hJq)
  exact fun _ ↦ ((LinearMap.mem_skewAdjointSubmodule A).1 hA).apply_mem_orthogonal
    (N := Submodule.span ℝ {q, J q}) fun _ hv ↦ hspan hv

/-- **Simultaneous diagonalization in `sp(V, ω) ∩ gl(V, J)`.** Let `J` be a complex structure
compatible with a symplectic form `ω` on a finite-dimensional space, and let `f` be a pairwise
commuting family of `J`-complex-linear elements of the symplectic Lie algebra `sp(V, ω)`. Then
there is a Darboux basis `(q₁, p₁, …, qₙ, pₙ)` with `pₖ = J qₖ` in which every `f i` acts on
every line `span(qₖ, pₖ)` by a complex number `c i k = a + b i`:
`f i qₖ = a qₖ + b pₖ` and `f i pₖ = -b qₖ + a pₖ`. -/
theorem exists_isDarbouxBasis_forall_apply_eq_of_skewAdjoint [FiniteDimensional ℝ V]
    (hJ : ω.Compatible J) {ι : Type*} (f : ι → V →ₗ[ℝ] V)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hf : ∀ i, f i ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hfJ : ∀ i, IsComplexLinearMap J J (f i)) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (c : ι → Fin n → ℂ), ω.IsDarbouxBasis b ∧
      (∀ k, b (k, 1) = J (b (k, 0))) ∧ ∀ i k,
        f i (b (k, 0)) = (c i k).re • b (k, 0) + (c i k).im • b (k, 1) ∧
        f i (b (k, 1)) = -(c i k).im • b (k, 0) + (c i k).re • b (k, 1) :=
  exists_isDarbouxBasis_forall_apply_eq_of_forall_mapsTo hJ f hcomm hfJ fun i q _ heig ↦ by
    obtain ⟨a, b, h⟩ := heig i
    exact mapsTo_orthogonal_span_pair_of_skewAdjoint (hf i) (hfJ i) h

/-- **Weight decomposition of a symplectic representation of a compact abelian group.** A
continuous linear action `π` of a compact commutative group `G` on a finite-dimensional real space
preserving a symplectic form `ω` is a sum of rotations of complex lines: there are a Darboux basis
`(q₁, p₁, …, qₙ, pₙ)` of `ω` and continuous characters `χₖ : G →ₜ* Circle` with
`π g qₖ = a qₖ + b pₖ` and `π g pₖ = -b qₖ + a pₖ`, where `χₖ g = a + b i`. -/
theorem exists_isDarbouxBasis_forall_apply_eq {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (ω : SymplecticForm E)
    (π : ContRepresentation ℝ G E) (hπ : Continuous π)
    (hω : ∀ g u v, ω (π g u) (π g v) = ω u v) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ E) (χ : Fin n → G →ₜ* Circle), ω.IsDarbouxBasis b ∧
      ∀ g k, π g (b (k, 0)) = (χ k g : ℂ).re • b (k, 0) + (χ k g : ℂ).im • b (k, 1) ∧
        π g (b (k, 1)) = -(χ k g : ℂ).im • b (k, 0) + (χ k g : ℂ).re • b (k, 1) := by
  obtain ⟨J, hJ, hπJ⟩ := ω.exists_compatible_forall_isComplexLinearMap π hπ hω
  obtain ⟨n, b, c, hb, hbJ, hc⟩ := exists_isDarbouxBasis_forall_apply_eq_of_pairwise_commute hJ
    (fun g ↦ (π g : E →ₗ[ℝ] E))
    (fun g h _ ↦ ((Commute.all g h).map π).map ContinuousLinearMap.toLinearMapRingHom)
    hω hπJ
  simp only [ContinuousLinearMap.coe_coe] at hc
  -- The rotation numbers are read off by pairing with the Darboux basis.
  have hre (g : G) (k : Fin n) : (c g k : ℂ).re = ω (π g (b (k, 0))) (b (k, 1)) := by
    rw [(hc g k).1]
    simp [hb.apply_fst_snd]
  have him (g : G) (k : Fin n) : (c g k : ℂ).im = ω (b (k, 0)) (π g (b (k, 0))) := by
    rw [(hc g k).1]
    simp [hb.apply_fst_snd, hb.apply_fst_fst]
  have hcont (k : Fin n) : Continuous fun g ↦ (c g k : ℂ) := by
    have h₁ : Continuous fun g ↦ ω (π g (b (k, 0))) (b (k, 1)) :=
      (ω.toBilinForm.flip (b (k, 1))).continuous_of_finiteDimensional.comp
        ((ContinuousLinearMap.apply ℝ E (b (k, 0))).continuous.comp hπ)
    have h₂ : Continuous fun g ↦ ω (b (k, 0)) (π g (b (k, 0))) :=
      (ω.toBilinForm (b (k, 0))).continuous_of_finiteDimensional.comp
        ((ContinuousLinearMap.apply ℝ E (b (k, 0))).continuous.comp hπ)
    have h : (fun g ↦ (c g k : ℂ)) =
        fun g ↦ (ω (π g (b (k, 0))) (b (k, 1)) : ℂ) + (ω (b (k, 0)) (π g (b (k, 0))) : ℂ) *
          Complex.I := by
      funext g
      rw [← hre, ← him, Complex.re_add_im]
    rw [h]
    exact (Complex.continuous_ofReal.comp h₁).add
      ((Complex.continuous_ofReal.comp h₂).mul continuous_const)
  -- In the complex structure `J`, each `b (k, 0)` is a joint eigenvector of the `π g` with
  -- eigenvalues `c g k`, so these are multiplicative in `g`.
  let := J.complexModule
  have := J.complexModule_isScalarTower
  let ρ : G →* Module.End ℂ E :=
    { toFun := fun g ↦ (hπJ g).toComplexLinearMap
      map_one' := LinearMap.ext fun x ↦ by simp
      map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by simp }
  have hmem (k : Fin n) (g : G) : b (k, 0) ∈ (ρ g).eigenspace (c g k : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, J.complexModule_smul_def, ← hbJ]
    exact (hc g k).1
  let χ (k : Fin n) : G →ₜ* Circle :=
    { toFun := fun g ↦ c g k
      map_one' := Circle.ext <| ρ.eigenvalue_one_of_jointEigenvector _ _ (b.ne_zero _) (hmem k)
      map_mul' := fun g h ↦
        Circle.ext <| ρ.eigenvalue_mul_of_jointEigenvector _ _ (b.ne_zero _) (hmem k) g h
      continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 (hcont k) }
  exact ⟨n, b, χ, hb, fun g k ↦ hc g k⟩

/-! ### Nontrivial weights and fixed isotropic subspaces -/

/-- A rotation by a complex number `z ≠ 1` fixes only `0`. -/
private theorem eq_zero_of_rotation_eq {z : ℂ} (hz : z ≠ 1) {x y : ℝ}
    (hx : z.re * x - z.im * y = x) (hy : z.im * x + z.re * y = y) : x = 0 ∧ y = 0 := by
  have hpos : (z.re - 1) ^ 2 + z.im ^ 2 ≠ 0 := by
    intro h
    have h1 : z.re - 1 = 0 := by nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    have h2 : z.im = 0 := by nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    exact hz (Complex.ext (by simp; linarith) (by simp [h2]))
  have hx' : ((z.re - 1) ^ 2 + z.im ^ 2) * x = 0 := by
    linear_combination (z.re - 1) * hx + z.im * hy
  have hy' : ((z.re - 1) ^ 2 + z.im ^ 2) * y = 0 := by
    linear_combination (-z.im) * hx + (z.re - 1) * hy
  exact ⟨(mul_eq_zero.1 hx').resolve_left hpos, (mul_eq_zero.1 hy').resolve_left hpos⟩

variable {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ V}

/-- If a linear map rotates every plane `span(qⱼ, pⱼ)` of a basis by `zⱼ`, it rotates the
coordinates of every vector in that plane by `zⱼ`. -/
private theorem repr_apply_of_rotation (f : V →ₗ[ℝ] V) (z : Fin n → ℂ)
    (hf : ∀ k, f (b (k, 0)) = (z k).re • b (k, 0) + (z k).im • b (k, 1) ∧
      f (b (k, 1)) = -(z k).im • b (k, 0) + (z k).re • b (k, 1)) (v : V) (k : Fin n) :
    b.repr (f v) (k, 0) = (z k).re * b.repr v (k, 0) - (z k).im * b.repr v (k, 1) ∧
      b.repr (f v) (k, 1) = (z k).im * b.repr v (k, 0) + (z k).re * b.repr v (k, 1) := by
  have h₀ : b.coord (k, 0) ∘ₗ f = (z k).re • b.coord (k, 0) - (z k).im • b.coord (k, 1) :=
    b.ext fun ⟨j, i⟩ ↦ by
      fin_cases i <;> rcases eq_or_ne j k with rfl | hj <;>
        simp [(hf j).1, (hf j).2, *]
  have h₁ : b.coord (k, 1) ∘ₗ f = (z k).im • b.coord (k, 0) + (z k).re • b.coord (k, 1) :=
    b.ext fun ⟨j, i⟩ ↦ by
      fin_cases i <;> rcases eq_or_ne j k with rfl | hj <;>
        simp [(hf j).1, (hf j).2, *]
  exact ⟨by simpa using LinearMap.congr_fun h₀ v, by simpa using LinearMap.congr_fun h₁ v⟩

variable (b) in
/-- **A linear map is determined by its rotation numbers.** Two linear maps which rotate every
plane `span(qⱼ, pⱼ)` of a basis by the same complex number `zⱼ` are equal. -/
theorem _root_.Module.Basis.ext_of_rotation {f f' : V →ₗ[ℝ] V} (z : Fin n → ℂ)
    (hf : ∀ k, f (b (k, 0)) = (z k).re • b (k, 0) + (z k).im • b (k, 1) ∧
      f (b (k, 1)) = -(z k).im • b (k, 0) + (z k).re • b (k, 1))
    (hf' : ∀ k, f' (b (k, 0)) = (z k).re • b (k, 0) + (z k).im • b (k, 1) ∧
      f' (b (k, 1)) = -(z k).im • b (k, 0) + (z k).re • b (k, 1)) : f = f' :=
  b.ext fun ⟨k, i⟩ ↦ by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact (hf k).1.trans (hf' k).1.symm
    · exact (hf k).2.trans (hf' k).2.symm

/-- **Fixed isotropic subspaces bound the number of nontrivial weights.** Let a
family `f` of linear maps rotate every plane `span(qⱼ, pⱼ)` of a Darboux basis of `(V, ω)` by
`zⱼ`, as in the weight decomposition
(`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq`), and let `W` be an isotropic
subspace fixed by every `f h`. If `s` is a set of indices `j` with `zⱼ(h) ≠ 1` for some `h`, then
`dim W + |s| ≤ ½ dim V`. For the isotropy representation of a torus at a point of a symplectic
toric manifold, with `W` the orbit tangent space, this bounds the number of nontrivial weights by
the dimension of the isotropy algebra. -/
theorem IsDarbouxBasis.finrank_add_card_le (hb : ω.IsDarbouxBasis b)
    {ι : Type*} (f : ι → V →ₗ[ℝ] V) (z : Fin n → ι → ℂ)
    (hf : ∀ h k, f h (b (k, 0)) = (z k h).re • b (k, 0) + (z k h).im • b (k, 1) ∧
      f h (b (k, 1)) = -(z k h).im • b (k, 0) + (z k h).re • b (k, 1))
    {W : Submodule ℝ V} (hW : ω.IsIsotropic W) (hWf : ∀ h, ∀ w ∈ W, f h w = w)
    {s : Finset (Fin n)} (hs : ∀ k ∈ s, ∃ h, z k h ≠ 1) :
    finrank ℝ W + s.card ≤ n := by
  have : FiniteDimensional ℝ V := .of_basis b
  -- A vector of `W` has no coordinates along the planes of `s`.
  have hcoord (w : V) (hw : w ∈ W) (k : Fin n) (hk : k ∈ s) :
      b.repr w (k, 0) = 0 ∧ b.repr w (k, 1) = 0 := by
    obtain ⟨h, hh⟩ := hs k hk
    have hr := repr_apply_of_rotation (b := b) (f h) (fun k ↦ z k h) (fun k ↦ hf h k) w k
    rw [hWf h w hw] at hr
    exact eq_zero_of_rotation_eq hh hr.1.symm hr.2.symm
  -- The planes of `s` span `F`, of dimension `2 |s|`.
  set T : Finset (Fin n × Fin 2) := s ×ˢ Finset.univ
  set F := Submodule.span ℝ (b '' (T : Set (Fin n × Fin 2))) with hFdef
  have hF : finrank ℝ F = 2 * s.card := by
    rw [hFdef, Set.image_eq_range]
    refine (finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)).trans ?_
    simp only [Finset.coe_sort_coe, Fintype.card_coe, T, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
    ring
  -- `F` lies in the symplectic complement of `W`, and meets `W` only in `0`.
  have hFW : F ≤ ω.orthogonal W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨k, i⟩, hki, rfl⟩
    have hk : k ∈ s := (Finset.mem_product.1 hki).1
    refine SymplecticForm.mem_orthogonal_iff'.2 fun w hw ↦ ?_
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · rw [hb.apply_fst, (hcoord w hw k hk).2]
    · rw [hb.apply_snd, (hcoord w hw k hk).1, neg_zero]
  have hinf : W ⊓ F = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw ↦ b.repr.injective ?_
    rw [map_zero]
    ext ⟨k, i⟩
    by_cases hk : k ∈ s
    · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · exact (hcoord w hw.1 k hk).1
      · exact (hcoord w hw.1 k hk).2
    · have hsupp := (b.mem_span_image.1 hw.2)
      exact Finsupp.notMem_support_iff.1 fun hm ↦ hk (Finset.mem_product.1 (hsupp hm)).1
  -- Count dimensions in `W ⊕ F ⊆ W^ω`.
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W F
  rw [hinf, finrank_bot, add_zero, hF] at hsup
  have hle := Submodule.finrank_mono (sup_le (SymplecticForm.isIsotropic_iff_le.1 hW) hFW)
  rw [SymplecticForm.finrank_orthogonal, finrank_eq_card_basis b, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hle
  omega

end SymplecticForm

end TauCeti
