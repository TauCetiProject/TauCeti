/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension
import TauCeti.RingTheory.Norm.Embeddings

/-!
# Multiplicities of infinite places in an extension

Let `L / K` be a finite extension of fields and `v` an infinite place of `K`. There are only
finitely many infinite places `w ∣ v` of `L` (`NumberField.InfinitePlace.finite_placesOver`), and
their multiplicities `m_w ∈ {1, 2}` compute the norm of `L / K` at `v`:
`∏_{w ∣ v} w(y) ^ m_w = v(N_{L/K} y) ^ m_v` for every `y ∈ L`. Evaluating at `y = 2` shows that the
multiplicities above `v` add up to `m_v [L : K]`. Neither formula needs `K` or `L` to be a number
field, so both apply to the archimedean absolute values of any field with a finite extension, for
instance in the base extension of a family of places satisfying the product formula.

Both formulas come from the complex embeddings of `L`. An infinite place `w` is induced by exactly
`m_w` complex embeddings, its embedding and the conjugate one
(`NumberField.InfinitePlace.setOf_mk_eq`), and `w` lies over `v` exactly when these restrict to an
embedding inducing `v`, that is, to the embedding `σ` of `v` or to its conjugate. Over each of
these, the embeddings of `L` multiply to `σ (N_{L/K} y)` (Mathlib's
`Algebra.norm_eq_prod_embeddings`, in the form `RingHom.apply_norm_eq_finprod_comp_algebraMap_eq`).

Grouping the infinite places of `L` by their restriction to `K` turns the degree formula into a
product formula for number fields: for any function `g` on the infinite places of `K`,
`∏_w g(w|_K) ^ m_w = ∏_v g(v) ^ (m_v [L : K])`. This is the archimedean half of the comparison of
heights computed over `K` and over `L`.

## Main results

* `NumberField.InfinitePlace.mem_placesOver`: `w ∈ v.placesOver L ↔ w.LiesOver v`.
* `NumberField.InfinitePlace.finite_placesOver`: in a finite extension, finitely many infinite
  places lie over `v`.
* `NumberField.InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm`:
  `∏_{w ∣ v} w(y) ^ m_w = v(N_{L/K} y) ^ m_v`.
* `NumberField.InfinitePlace.sum_mult_eq_mult_mul_finrank`: `∑_{w ∣ v} m_w = m_v [L : K]`.
* `NumberField.InfinitePlace.prod_comap_pow_mult`:
  `∏_w g(w|_K) ^ m_w = ∏_v g(v) ^ (m_v [L : K])`.
* `NumberField.InfinitePlace.prod_placesAbove_pow_mult`: the same grouping over the places
  `NumberField.InfinitePlace.placesAbove L S` of `L` above a finite set `S` of places of `K`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §8, pp. 28–29.
* X. Wu, *Diophantine geometry, week 08: arithmetic heights* (2023), §2, Lemma 2.2.
-/

public section

open Module

namespace NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An infinite place of `L` belongs to `v.placesOver L` exactly when it lies over `v`. -/
@[simp]
theorem mem_placesOver {v : InfinitePlace K} {w : InfinitePlace L} :
    w ∈ v.placesOver L ↔ w.LiesOver v :=
  Iff.rfl

/-! ### Infinite places above a place of an arbitrary field -/

/-- The complex embeddings inducing an infinite place `w` are its embedding and the conjugate of
its embedding; these coincide exactly when `w` is real. -/
theorem setOf_mk_eq (w : InfinitePlace L) :
    {τ : L →+* ℂ | mk τ = w} = {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext τ
  have h := mk_eq_iff (φ := τ) (ψ := w.embedding)
  rw [mk_embedding, ComplexEmbedding.conjugate, star_involutive.eq_iff] at h
  simpa [eq_comm (b := star _)] using h

/-- The product of `‖τ x‖` over the complex embeddings `τ` inducing an infinite place `w` is
`w x ^ w.mult`. -/
theorem finprod_mem_setOf_mk_eq_norm_apply (w : InfinitePlace L) (x : L) :
    ∏ᶠ τ ∈ {τ : L →+* ℂ | mk τ = w}, ‖τ x‖ = w x ^ w.mult := by
  rw [setOf_mk_eq]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [conjugate_embedding_eq_of_isReal hw, Set.pair_eq_singleton, finprod_mem_singleton,
      norm_embedding_eq, hw.mult_eq_one, pow_one]
  · rw [finprod_mem_pair fun h ↦ isComplex_iff.1 hw (ComplexEmbedding.isReal_iff.2 h.symm),
      ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, norm_embedding_eq, hw.mult_eq_two, sq]

/-- A complex embedding of `L` induces an infinite place over `v` exactly when its restriction
to `K` induces `v`. -/
theorem setOf_mk_comp_algebraMap_eq (v : InfinitePlace K) :
    {τ : L →+* ℂ | mk (τ.comp (algebraMap K L)) = v} =
      ⋃ w ∈ v.placesOver L, {τ : L →+* ℂ | mk τ = w} := by
  ext τ
  simp [liesOver_iff_comap_eq, comap_mk]

/-- The complex embeddings of `L` whose restriction to `K` induces `v` are those restricting to
the embedding of `v` and those restricting to its conjugate. -/
theorem setOf_mk_comp_algebraMap_eq_union (v : InfinitePlace K) :
    {τ : L →+* ℂ | mk (τ.comp (algebraMap K L)) = v} =
      {τ | τ.comp (algebraMap K L) = v.embedding} ∪
        {τ | τ.comp (algebraMap K L) = ComplexEmbedding.conjugate v.embedding} := by
  ext τ
  have h := mk_eq_iff (φ := τ.comp (algebraMap K L)) (ψ := v.embedding)
  rw [mk_embedding, ComplexEmbedding.conjugate, star_involutive.eq_iff] at h
  simpa using h

/-- In a finite extension `L / K`, only finitely many infinite places of `L` lie over a given
infinite place `v` of `K`. -/
theorem finite_placesOver [FiniteDimensional K L] (v : InfinitePlace K) :
    (v.placesOver L).Finite := by
  refine (((ComplexEmbedding.finite_setOf_comp_algebraMap_eq L v.embedding).union
    (ComplexEmbedding.finite_setOf_comp_algebraMap_eq L
      (ComplexEmbedding.conjugate v.embedding))).image mk).subset fun w hw ↦ ?_
  rw [← setOf_mk_comp_algebraMap_eq_union]
  refine ⟨w.embedding, ?_, mk_embedding w⟩
  rw [Set.mem_ofPred_eq, ← comap_mk, mk_embedding]
  exact liesOver_iff_comap_eq.1 hw

/-- The infinite places of a finite extension `L / K` above an infinite place `v` of `K` form a
finite type. -/
instance [FiniteDimensional K L] (v : InfinitePlace K) : Finite (v.placesOver L) :=
  (finite_placesOver v).to_subtype

/-- **The norm at an infinite place.** For a finite extension `L / K` of arbitrary fields, an
infinite place `v` of `K` and `y ∈ L`, the product over the infinite places `w ∣ v` of
`w(y) ^ m_w` is `v(N_{L/K} y) ^ m_v`, where `m` denotes the multiplicity of a place (two for a
complex place and one for a real one). -/
theorem prod_placesOver_pow_mult_eq_apply_norm [FiniteDimensional K L] (v : InfinitePlace K)
    [Fintype (v.placesOver L)] (y : L) :
    ∏ w ∈ (v.placesOver L).toFinset, w y ^ w.mult = v (Algebra.norm K y) ^ v.mult := by
  have : CharZero K := v.embedding.charZero
  have hfin (σ : K →+* ℂ) := ComplexEmbedding.finite_setOf_comp_algebraMap_eq L σ
  -- Over each embedding `σ` of `K`, the norms of the embeddings above it multiply to `‖σ (N y)‖`.
  have hnorm (σ : K →+* ℂ) :
      ∏ᶠ τ ∈ {τ : L →+* ℂ | τ.comp (algebraMap K L) = σ}, ‖τ y‖ = ‖σ (Algebra.norm K y)‖ := by
    rw [σ.apply_norm_eq_finprod_comp_algebraMap_eq]
    exact ((normHom : ℂ →*₀ ℝ).toMonoidHom.map_finprod_mem _ (hfin σ)).symm
  -- Both sides are the product of `‖τ y‖` over the embeddings `τ` of `L` inducing a place over `v`.
  have hS := setOf_mk_comp_algebraMap_eq (L := L) v
  rw [setOf_mk_comp_algebraMap_eq_union] at hS
  rw [← finprod_mem_eq_toFinset_prod,
    ← finprod_mem_congr rfl fun w _ ↦ finprod_mem_setOf_mk_eq_norm_apply w y,
    ← finprod_mem_biUnion (t := fun w ↦ {τ : L →+* ℂ | mk τ = w})
      (fun w _ w' _ hne ↦ Set.disjoint_left.2 fun τ (h : mk τ = w) (h' : mk τ = w') ↦
        hne (h.symm.trans h'))
      (finite_placesOver v) fun w _ ↦ setOf_mk_eq w ▸ Set.toFinite _, ← hS]
  rcases v.isReal_or_isComplex with hv | hv
  · rw [conjugate_embedding_eq_of_isReal hv, Set.union_self, hnorm, norm_embedding_eq,
      hv.mult_eq_one, pow_one]
  · rw [finprod_mem_union ?_ (hfin _) (hfin _), hnorm, hnorm, ComplexEmbedding.conjugate_coe_eq,
      Complex.norm_conj, norm_embedding_eq, hv.mult_eq_two, sq]
    exact Set.disjoint_left.2 fun τ h h' ↦ isComplex_iff.1 hv
      (ComplexEmbedding.isReal_iff.2 (h'.symm.trans h))

variable (L) in
/-- The multiplicities of the infinite places of `L` above an infinite place `v` of `K` add up to
the multiplicity of `v` times `[L : K]`. -/
theorem sum_mult_eq_mult_mul_finrank [FiniteDimensional K L] (v : InfinitePlace K)
    [Fintype (v.placesOver L)] :
    ∑ w ∈ (v.placesOver L).toFinset, w.mult = v.mult * finrank K L := by
  -- Evaluate the norm formula at `2`, where every infinite place takes the value `2`.
  have h := prod_placesOver_pow_mult_eq_apply_norm v (algebraMap K L (2 : ℕ))
  rw [Algebra.norm_algebraMap, map_pow, v.map_natCast, ← pow_mul,
    Finset.prod_congr rfl fun w _ ↦ by rw [map_natCast, w.map_natCast],
    Finset.prod_pow_eq_pow_sum] at h
  rw [mul_comm]
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)

/-! ### Number fields -/

variable [NumberField K] [NumberField L]

/-- Grouping the infinite places of `L` by their restriction to `K`: a product over the infinite
places `w` of `L` of `g (w|_K) ^ m_w` is the product over the infinite places `v` of `K` of
`g v ^ (m_v [L : K])`. -/
theorem prod_comap_pow_mult {M : Type*} [CommMonoid M] (g : InfinitePlace K → M) :
    ∏ w : InfinitePlace L, g (w.comap (algebraMap K L)) ^ w.mult =
      ∏ v : InfinitePlace K, g v ^ (v.mult * finrank K L) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ fun w : InfinitePlace L ↦ w.comap (algebraMap K L)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← sum_mult_eq_mult_mul_finrank L v, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr ?_ fun w hw ↦ ?_
  · ext w
    simp [liesOver_iff_comap_eq]
  · have : w.LiesOver v := by simpa using hw
    rw [LiesOver.comap_eq w v]

variable (L) in
/-- The infinite places of `L` lying over an infinite place in `S`. -/
noncomputable def placesAbove (S : Finset (InfinitePlace K)) : Finset (InfinitePlace L) := by
  classical
  exact Finset.univ.filter fun w ↦ w.comap (algebraMap K L) ∈ S

omit [NumberField K] in
@[simp]
theorem mem_placesAbove {S : Finset (InfinitePlace K)} {w : InfinitePlace L} :
    w ∈ placesAbove L S ↔ ∃ v ∈ S, w.LiesOver v := by
  classical
  simp only [placesAbove, Finset.mem_filter, Finset.mem_univ, true_and, liesOver_iff_comap_eq]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hv, h⟩ ↦ h ▸ hv⟩

omit [NumberField K] in
/-- Grouping the infinite places of `L` above a finite set `S` of infinite places of `K` by the
place below them: if `f w = g v` whenever `w` lies over `v ∈ S`, then
`∏_{w ∣ S} f w ^ m_w = (∏_{v ∈ S} g v ^ m_v) ^ [L : K]`. -/
theorem prod_placesAbove_pow_mult {M : Type*} [CommMonoid M] (S : Finset (InfinitePlace K))
    (f : InfinitePlace L → M) (g : InfinitePlace K → M)
    (hfg : ∀ v ∈ S, ∀ w : InfinitePlace L, w.LiesOver v → f w = g v) :
    ∏ w ∈ placesAbove L S, f w ^ w.mult = (∏ v ∈ S, g v ^ v.mult) ^ finrank K L := by
  classical
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun w : InfinitePlace L ↦ w.comap (algebraMap K L))
    (t := S) fun w hw ↦ by simpa [placesAbove] using hw, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hfib : {w ∈ placesAbove L S | w.comap (algebraMap K L) = v} =
      (v.placesOver L).toFinset := by
    ext w
    simp only [Finset.mem_filter, mem_placesAbove, Set.mem_toFinset, mem_placesOver,
      liesOver_iff_comap_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨v, hv, h⟩, h⟩⟩
  rw [hfib, ← pow_mul, ← sum_mult_eq_mult_mul_finrank L v, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr (by ext; simp) fun w hw ↦ ?_
  rw [hfg v hv w (by simpa using hw)]

end NumberField.InfinitePlace
