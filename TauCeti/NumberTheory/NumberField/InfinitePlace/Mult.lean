/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension
import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic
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

The identities extend to an arbitrary field extension when the fibre above `v` is finite.
A nonempty finite fibre forces the extension to be finite. For an infinite extension with
empty fibre the norm is one by definition, and the finrank is zero.

For a finite extension both formulas come from the complex embeddings of `L`.
An infinite place `w` is induced by exactly
`m_w` complex embeddings, its embedding and the conjugate one
(`NumberField.InfinitePlace.setOf_mk_eq`), and `w` lies over `v` exactly when these restrict to an
embedding inducing `v`, that is, to the embedding `σ` of `v` or to its conjugate. Over each of
these, the embeddings of `L` multiply to `σ (N_{L/K} y)` (Mathlib's
`Algebra.norm_eq_prod_embeddings`, in the form `RingHom.apply_norm_eq_finprod_comp_algebraMap_eq`).

Grouping the infinite places of `L` by their restriction to `K` turns the degree formula into a
product formula for number fields: for any function `g` on the infinite places of `K`,
`∏_w g(w|_K) ^ m_w = ∏_v g(v) ^ (m_v [L : K])`. This is the archimedean half of the comparison of
heights computed over `K` and over `L`.

The same grouping applies to the complex embeddings of a single number field: an infinite place
`w` is the place of exactly `m_w` embeddings, so `∏_φ g(w_φ) = ∏_w g(w) ^ m_w`.

## Main results

* `NumberField.InfinitePlace.mem_placesOver`: `w ∈ v.placesOver L ↔ w.LiesOver v`.
* `NumberField.InfinitePlace.mult_smul`: `m_{σ • w} = m_w` for `σ` in `Aut(L/K)`.
* `NumberField.InfinitePlace.mult_dvd_mult_of_liesOver`: `m_v ∣ m_w` for `w ∣ v`.
* `NumberField.InfinitePlace.finiteDimensional_of_finite_placesOver`: a finite nonempty fibre
  forces the field extension to be finite.
* `NumberField.InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm`:
  `∏_{w ∣ v} w(y) ^ m_w = v(N_{L/K} y) ^ m_v`.
* `NumberField.InfinitePlace.sum_mult_eq_mult_mul_finrank`: `∑_{w ∣ v} m_w = m_v [L : K]`.
* `NumberField.InfinitePlace.prod_comap_pow_mult`:
  `∏_w g(w|_K) ^ m_w = ∏_v g(v) ^ (m_v [L : K])`, with the additive form
  `NumberField.InfinitePlace.sum_comap_nsmul_mult`.
* `NumberField.InfinitePlace.prod_placesAbove_pow_mult`: the same grouping over the places
  `NumberField.InfinitePlace.placesAbove L S` of `L` above a finite set `S` of places of `K`.
* `NumberField.InfinitePlace.prod_comp_mk`: `∏_φ g(w_φ) = ∏_w g(w) ^ m_w` over the complex
  embeddings `φ` of a number field.
* `NumberField.InfinitePlace.prod_mult_pow_mult`: `∏_w m_w ^ m_w = 4 ^ r₂` for a number field with
  `r₂` complex places, and its square root `NumberField.InfinitePlace.prod_sqrt_mult_pow_mult`:
  `∏_w √m_w ^ m_w = 2 ^ r₂`.
* `NumberField.InfinitePlace.prod_pow_mult_ne_zero_iff`: `∏_w g(w) ^ m_w` is nonzero exactly when
  every `g(w)` is.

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

/-- The multiplicity of an infinite place is invariant under `Aut(L/K)`: `σ • w` is real exactly
when `w` is. -/
@[simp]
theorem mult_smul (σ : L ≃ₐ[K] L) (w : InfinitePlace L) : (σ • w).mult = w.mult := by
  rw [mult, mult, isReal_smul_iff]

/-- The multiplicity of an infinite place divides the multiplicity of every infinite place above
it: a complex place has only complex places above it. -/
theorem mult_dvd_mult_of_liesOver (w : InfinitePlace L) (v : InfinitePlace K) [w.LiesOver v] :
    v.mult ∣ w.mult := by
  rcases v.isReal_or_isComplex with hv | hv
  · rw [hv.mult_eq_one]
    exact one_dvd _
  · rw [hv.mult_eq_two, (LiesOver.isComplex_of_isComplex_under w hv).mult_eq_two]

/-- The local degree `m_w / m_v` of an infinite place `w` over `v` recovers `m_w` when multiplied
by `m_v`. -/
theorem mult_mul_div_mult_of_liesOver (w : InfinitePlace L) (v : InfinitePlace K)
    [w.LiesOver v] : v.mult * (w.mult / v.mult) = w.mult :=
  Nat.mul_div_cancel' (mult_dvd_mult_of_liesOver w v)

/-! ### Infinite places above a place of an arbitrary field -/

/-- A complex embedding of `L` induces an infinite place over `v` exactly when its restriction
to `K` induces `v`. -/
theorem setOf_mk_comp_algebraMap_eq (v : InfinitePlace K) :
    {τ : L →+* ℂ | mk (τ.comp (algebraMap K L)) = v} =
      ⋃ w ∈ v.placesOver L, {τ : L →+* ℂ | mk τ = w} := by
  ext τ
  simp [liesOver_iff_comap_eq, comap_mk]

/-- If an infinite place extends in finitely many ways and extends at least once,
the field extension is finite. A chosen complex embedding of `L` extends to its
algebraic closure, so all the embeddings counted by the separable degree give
distinct complex embeddings above `v`. -/
theorem finiteDimensional_of_finite_placesOver {v : InfinitePlace K}
    (hf : (v.placesOver L).Finite) (hne : (v.placesOver L).Nonempty) :
    FiniteDimensional K L := by
  obtain ⟨w, hw⟩ := hne
  have : CharZero K := v.embedding.charZero
  let : Algebra L ℂ := w.embedding.toAlgebra
  let e : AlgebraicClosure L →ₐ[L] ℂ := IsAlgClosed.lift
  have h : {τ : L →+* ℂ | mk (τ.comp (algebraMap K L)) = v}.Finite := by
    rw [setOf_mk_comp_algebraMap_eq]
    exact hf.biUnion fun u _ ↦ u.finite_setOf_mk_eq
  have : Finite (Field.Emb K L) := by
    apply Set.finite_univ_iff.mp
    refine h.of_injOn (f := fun σ : Field.Emb K L ↦
      (e : AlgebraicClosure L →+* ℂ).comp σ) ?_ ?_
    · intro σ _
      have hσ : ((e : AlgebraicClosure L →+* ℂ).comp σ).comp (algebraMap K L) =
          w.embedding.comp (algebraMap K L) := by
        ext x
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, σ.commutes,
          IsScalarTower.algebraMap_apply K L (AlgebraicClosure L), e.commutes,
          w.embedding.algebraMap_toAlgebra]
      rw [Set.mem_ofPred, hσ, ← comap_mk, mk_embedding]
      exact liesOver_iff_comap_eq.mp (mem_placesOver.mp hw)
    · exact fun σ _ τ _ hστ ↦ AlgHom.ext fun x ↦ e.injective (RingHom.congr_fun hστ x)
  have hpos : 0 < Field.finSepDegree K L := Nat.card_pos
  have : Algebra.IsAlgebraic K L := by
    by_contra hn
    have := Algebra.transcendental_iff_not_isAlgebraic.mpr hn
    exact hpos.ne' (Field.finSepDegree_eq_zero_of_transcendental K L)
  rw [Field.finSepDegree_eq_finrank_of_isSeparable] at hpos
  exact Module.finite_of_finrank_pos hpos

/-- **The norm at an infinite place.** For a field extension `L / K`, an infinite place
`v` of `K` with finite fibre, and `y ∈ L`, the product over the infinite places `w ∣ v` of
`w(y) ^ m_w` is `v(N_{L/K} y) ^ m_v`, where `m` denotes the multiplicity of a place (two for a
complex place and one for a real one). -/
theorem prod_placesOver_pow_mult_eq_apply_norm (v : InfinitePlace K)
    [Fintype (v.placesOver L)] (y : L) :
    ∏ w ∈ (v.placesOver L).toFinset, w y ^ w.mult = v (Algebra.norm K y) ^ v.mult := by
  by_cases h : FiniteDimensional K L
  case neg =>
    have hempty : v.placesOver L = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      h (finiteDimensional_of_finite_placesOver (Set.toFinite _) hne)
    rw [Set.toFinset_eq_empty.mpr hempty, Finset.prod_empty,
      Algebra.norm_eq_one_of_not_module_finite h, map_one, one_pow]
  have : CharZero K := v.embedding.charZero
  have hfin (σ : K →+* ℂ) := ComplexEmbedding.finite_setOf_comp_algebraMap_eq L σ
  -- Over each embedding `σ` of `K`, the norms of the embeddings above it multiply to `‖σ (N y)‖`.
  have hnorm (σ : K →+* ℂ) :
      ∏ᶠ τ ∈ {τ : L →+* ℂ | τ.comp (algebraMap K L) = σ}, ‖τ y‖ = ‖σ (Algebra.norm K y)‖ := by
    rw [σ.apply_norm_eq_finprod_comp_algebraMap_eq]
    exact ((normHom : ℂ →*₀ ℝ).toMonoidHom.map_finprod_mem _ (hfin σ)).symm
  -- Both sides are the product of `‖τ y‖` over the embeddings `τ` of `L` inducing a place over `v`,
  -- grouped by the place `mk τ` of `L` on the left and by the restriction of `τ` to `K` on the
  -- right.
  rw [← finprod_mem_eq_toFinset_prod,
    ← finprod_mem_congr rfl fun w _ ↦ finprod_mem_setOf_mk_eq_norm_apply w y,
    ← finprod_mem_biUnion (t := fun w ↦ {τ : L →+* ℂ | mk τ = w})
      (Set.pairwiseDisjoint_fiber mk _) (finite_placesOver v) fun w _ ↦
        w.finite_setOf_mk_eq,
    ← setOf_mk_comp_algebraMap_eq, ← finprod_mem_setOf_mk_eq_norm_apply v,
    ← finprod_mem_congr rfl fun σ _ ↦ hnorm σ,
    ← finprod_mem_biUnion (t := fun σ ↦ {τ : L →+* ℂ | τ.comp (algebraMap K L) = σ})
      (Set.pairwiseDisjoint_fiber _ _)
        v.finite_setOf_mk_eq fun σ _ ↦ hfin σ]
  congr 1
  ext τ
  simp

variable (L) in
/-- When the fibre above an infinite place `v` of `K` is finite, the multiplicities in it
sum to the multiplicity of `v` times the finrank of `L` over `K`. -/
theorem sum_mult_eq_mult_mul_finrank (v : InfinitePlace K)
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
@[to_additive /-- Grouping the infinite places of `L` by their restriction to `K`: a sum over the
infinite places `w` of `L` of `m_w • g (w|_K)` is the sum over the infinite places `v` of `K` of
`(m_v [L : K]) • g v`. -/]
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

/-- Grouping the complex embeddings of a number field by their infinite place: since the place `w`
comes from exactly `m_w` embeddings, a product over the embeddings `φ` of `g (w_φ)` is the
product over the infinite places `w` of `g w ^ m_w`. -/
@[to_additive /-- Group a sum over complex embeddings by infinite place, weighting each
summand by the multiplicity of its place. -/]
theorem prod_comp_mk {M : Type*} [CommMonoid M] (g : InfinitePlace K → M) :
    ∏ φ : K →+* ℂ, g (mk φ) = ∏ w : InfinitePlace K, g w ^ w.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ mk]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_congr rfl fun φ hφ ↦ congrArg g (Finset.mem_filter.1 hφ).2, Finset.prod_const,
    card_filter_mk_eq]

variable (K) in
/-- The multiplicities of the infinite places satisfy `∏_w m_w ^ m_w = 4 ^ r₂`: a real place
contributes `1 ^ 1` and a complex place `2 ^ 2`. -/
theorem prod_mult_pow_mult (R : Type*) [CommSemiring R] :
    ∏ w : InfinitePlace K, (w.mult : R) ^ w.mult = 4 ^ nrComplexPlaces K := by
  classical
  rw [prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, one_pow, Finset.prod_const_one, one_mul,
    Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  norm_num

variable (K) in
/-- The square roots of the multiplicities satisfy `∏_w √m_w ^ m_w = 2 ^ r₂`: a real place
contributes `√1 ^ 1` and a complex place `√2 ^ 2`. -/
theorem prod_sqrt_mult_pow_mult :
    ∏ w : InfinitePlace K, √(w.mult : ℝ) ^ w.mult = 2 ^ nrComplexPlaces K := by
  classical
  simp [prod_eq_prod_mul_prod, mult_isReal, mult_isComplex]

/-- The product of `g w ^ m_w` over the infinite places of a number field is nonzero exactly when
every `g w` is nonzero, since the multiplicities are positive. -/
theorem prod_pow_mult_ne_zero_iff {M : Type*} [CommMonoidWithZero M] [NoZeroDivisors M]
    {g : InfinitePlace K → M} :
    ∏ w, g w ^ w.mult ≠ 0 ↔ ∀ w, g w ≠ 0 := by
  -- in the zero ring both sides fail, since `K` has an infinite place
  rcases subsingleton_or_nontrivial M with hM | hM
  · simp [Subsingleton.elim _ (0 : M)]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff, pow_ne_zero_iff mult_ne_zero]

end NumberField.InfinitePlace
