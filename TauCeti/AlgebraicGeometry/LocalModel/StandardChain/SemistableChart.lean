/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Columns
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Rank.One
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable
import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable.Regular

/-!
# Semistable charts of the standard chain incidence scheme in quotient rank one

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin h` be strictly increasing with
`r ≥ 1`. This file covers the incidence scheme
`TauCeti.AlgebraicGeometry.standardChainScheme O π 1 a` of a standard periodic lattice chain, in
quotient rank one, by open subschemes with coordinate rings

`O[c_i : i ∈ T] / (∏ c_i - π) [y_k : k ∈ Y]`,

where `T` is a nonempty set of indices of the chain and `|T| + |Y| = h`. For the full chain in
`O^h` over a discrete valuation ring with uniformizer `π` this is the Drinfeld case, the Iwahori
local model of `GL_h` with one-dimensional quotients, and these are its standard semistable
coordinates. For `h = 2` the chart with `|T| = 2` is the node `O[c_0, c_1] / (c_0 c_1 - π)`.

It follows that the incidence scheme is regular if `O` and `O ⧸ (π)` are regular and `π` is a
nonzerodivisor, for instance if `π` is a uniformizer of a discrete valuation ring.

## The charts

Let `s k` be the step of the chain rescaling the basis vector `e_k`. A point is given by rows
`U_i : Fin h → A` with `D_i(k) U_i(k) = c_i U_{i+1}(k)`, where `D_i(k)` is `π` if `i = s k` and `1`
otherwise. Choose `κ : Fin r → Fin h` and consider the open subscheme on which the entries
`U_i(κ i)` are invertible; there the rows can be normalized by `U_i(κ i) = 1`. If `i ≠ s (κ i)`, the
equation at `k = κ i` shows that `U_{i+1}(κ i)` is then invertible too, so it is enough to consider
the *pivot families*, for which `κ (i+1) = κ i` whenever `i ≠ s (κ i)`
(`TauCeti.AlgebraicGeometry.IsStandardChainPivot`). For a pivot family the normalized rows
satisfy `c_i = 1` for `i ≠ s (κ i)`, and they are determined by the other `c_i`, whose product is
`π`, and by the entries `y_k = U_{s k}(k)` for `k` not in the range of `κ`, which are arbitrary. So
`T` is the set of the `i` with `i = s (κ i)`, and `Y` is the complement of the range of `κ`.

The charts of `TauCeti.AlgebraicGeometry.LocalModel.StandardChain.CyclicMatrix`, on which all the
`c_i` and `y_k` are coordinates, are not open subschemes, since rescaling the rows does not
change the point.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsStandardChainPivot s κ`: pivot families.
* `TauCeti.AlgebraicGeometry.StandardChainChartRing π s κ`: the coordinate ring of the chart, with
  the isomorphism `TauCeti.AlgebraicGeometry.standardChainChartRingEquiv` to a polynomial ring
  over `TauCeti.PolystableBlock`, and the universal normalized rows
  `TauCeti.AlgebraicGeometry.standardChainChartRow`.
* `TauCeti.AlgebraicGeometry.standardChainChart π hs hκ`: the chart, a morphism to the incidence
  scheme.
* `TauCeti.AlgebraicGeometry.standardChainPivotOpen π a κ`: the open subscheme on which the
  entries `κ i` of the rows are invertible.

## Main results

* `TauCeti.AlgebraicGeometry.exists_isStandardChainPivot_apply_eq_iff`: pivot families with a
  prescribed nonempty set of steps `i` with `s (κ i) = i`.
* `TauCeti.AlgebraicGeometry.exists_algHom_standardChainChartRow_eq`,
  `TauCeti.AlgebraicGeometry.StandardChainChartRing.algHom_ext`: normalized rows satisfying the
  equations of the chain come from a unique homomorphism out of the chart ring.
* `TauCeti.AlgebraicGeometry.isOpenImmersion_standardChainChart_left`,
  `TauCeti.AlgebraicGeometry.opensRange_standardChainChart_left`: the chart is an open immersion
  with image `standardChainPivotOpen π a κ`.
* `TauCeti.AlgebraicGeometry.exists_mem_standardChainPivotOpen`: the charts cover.
* `TauCeti.AlgebraicGeometry.isRegular_standardChainScheme_one_left`,
  `TauCeti.AlgebraicGeometry.isRegular_standardChainScheme_one_left_of_irreducible`: regularity of
  the incidence scheme.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4.4, for the charts, with the numbering of
  [arXiv:math/9912064](https://arxiv.org/abs/math/9912064). They are the open subschemes
  `U((t_i)_i)` of Theorem 4.4.7 for quotients of rank one, where Condition 4.4.2 on the families
  `(t_i)` corresponds to that of a pivot family. The equation `∏ c_i = π` of the Drinfeld case is in
  the first remark after Proposition 4.4.8.
* G. Pappas, M. Rapoport, B. Smithling, *Local models of Shimura varieties, I. Geometry and
  combinatorics*, Theorem 2.1.1, [arXiv:1011.5551](https://arxiv.org/abs/1011.5551), for the
  semistable reduction of the local model for the coweight `(1, 0, …, 0)` and an arbitrary periodic
  lattice chain.
* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Corollary 5.2 and Remark 5.3 of [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2),
  for the local rings of the special fibre in the Drinfeld case and the comparison of the Drinfeld
  model with the standard local model.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry TensorProduct
open Module.Grassmannian (chartι ofColumns toSchemeHom)

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ}

/-! ### Pivot families -/

/-- A **pivot family** for a standard lattice chain in quotient rank one, where `s k` is the step
rescaling the basis vector `k`: a choice of a basis vector `κ i` for every index `i` of the chain
such that the choice changes from `i` to `i + 1` only if the `i`th step rescales `κ i`. -/
def IsStandardChainPivot (s : Fin h → Fin r) (κ : Fin r → Fin h) : Prop :=
  ∀ i, s (κ i) = i ∨ κ (finRotate r i) = κ i

/-- The defining condition of a pivot family. -/
theorem isStandardChainPivot_iff {s : Fin h → Fin r} {κ : Fin r → Fin h} :
    IsStandardChainPivot s κ ↔ ∀ i, s (κ i) = i ∨ κ (finRotate r i) = κ i :=
  Iff.rfl

namespace IsStandardChainPivot

variable {s : Fin h → Fin r} {κ : Fin r → Fin h}

private theorem apply_eq_aux (hκ : IsStandardChainPivot s κ) (k : Fin h) (i : Fin r)
    (hi : κ i = k) : κ (s k) = k ∧ ∀ t ∈ Grid.cIco i (s k), κ t = k := by
  induction i using Fin.finRotate_induction (s k) with
  | self => simpa using hi
  | step i hik ih =>
    subst hi
    obtain ⟨h₁, h₂⟩ := ih ((hκ i).resolve_left (Ne.symm hik))
    rw [Grid.cIco_eq_insert_cIco_finRotate hik, Finset.forall_mem_insert]
    exact ⟨h₁, rfl, h₂⟩

/-- A pivot is still the pivot at the step rescaling it. -/
theorem apply_step (hκ : IsStandardChainPivot s κ) (i : Fin r) : κ (s (κ i)) = κ i :=
  (hκ.apply_eq_aux (κ i) i rfl).1

/-- A pivot remains the pivot until the step rescaling it. -/
theorem apply_eq_of_mem_cIco (hκ : IsStandardChainPivot s κ) {i t : Fin r}
    (ht : t ∈ Grid.cIco i (s (κ i))) : κ t = κ i :=
  (hκ.apply_eq_aux (κ i) i rfl).2 t ht

/-- The chart of a pivot family has `h` coordinates: the steps rescaling their pivot, and the basis
vectors that are not pivots. -/
theorem ncard_add_ncard_compl_range (hκ : IsStandardChainPivot s κ) :
    {i | s (κ i) = i}.ncard + (Set.range κ)ᶜ.ncard = h := by
  have himage : κ '' {i | s (κ i) = i} = Set.range κ :=
    (Set.image_subset_range _ _).antisymm <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨s (κ i), congrArg s (hκ.apply_step i), hκ.apply_step i⟩
  have hinj : Set.InjOn κ {i | s (κ i) = i} := Set.LeftInvOn.injOn (f₁' := s) fun _ hi ↦ hi
  rw [← hinj.ncard_image, himage, Set.ncard_add_ncard_compl, Nat.card_fin]

end IsStandardChainPivot

/-! ### The chart ring -/

section ChartRing

open _root_.MvPolynomial

variable {O : Type u} [CommRing O] (π : O) (s : Fin h → Fin r) (κ : Fin r → Fin h)

/-- The coordinate ring `O[c_i : s (κ i) = i] / (∏ c_i - π) [y_k : k ∉ range κ]` of the chart of a
pivot family `κ`; see `standardChainChartRingEquiv`. It is a definition, not an abbreviation,
because unification is slow on the instances of the iterated polynomial ring. -/
def StandardChainChartRing : Type u :=
  MvPolynomial {k : Fin h // k ∉ Set.range κ} (PolystableBlock O {i : Fin r // s (κ i) = i} π)

noncomputable instance : CommRing (StandardChainChartRing π s κ) :=
  inferInstanceAs (CommRing (MvPolynomial {k : Fin h // k ∉ Set.range κ}
    (PolystableBlock O {i : Fin r // s (κ i) = i} π)))

noncomputable instance : Algebra O (StandardChainChartRing π s κ) :=
  inferInstanceAs (Algebra O (MvPolynomial {k : Fin h // k ∉ Set.range κ}
    (PolystableBlock O {i : Fin r // s (κ i) = i} π)))

/-- The semistable coordinates: the chart ring is a polynomial ring over
`O[c_i : s (κ i) = i] / (∏ c_i - π)`. -/
noncomputable def standardChainChartRingEquiv : StandardChainChartRing π s κ ≃ₐ[O]
    MvPolynomial {k : Fin h // k ∉ Set.range κ} (PolystableBlock O {i : Fin r // s (κ i) = i} π) :=
  (AlgEquiv.refl : (MvPolynomial {k : Fin h // k ∉ Set.range κ}
    (PolystableBlock O {i : Fin r // s (κ i) = i} π)) ≃ₐ[O] _)

/-- The coefficient `c_i` of the `i`th transition in the chart: a coordinate if the step `i`
rescales the pivot `κ i`, and `1` otherwise. -/
noncomputable def standardChainChartCoeff (i : Fin r) : StandardChainChartRing π s κ :=
  if hi : s (κ i) = i then
    (standardChainChartRingEquiv π s κ).symm (C (Ideal.Quotient.mk _ (X ⟨i, hi⟩)))
  else 1

open scoped Classical in
/-- The entry `y_k` of the universal row at the step rescaling the basis vector `k`: a coordinate if
`k` is not a pivot, and `1` otherwise. -/
noncomputable def standardChainChartEntry (k : Fin h) : StandardChainChartRing π s κ :=
  if hk : k ∈ Set.range κ then 1 else (standardChainChartRingEquiv π s κ).symm (X ⟨k, hk⟩)

variable {s κ} in
/-- At a step rescaling its pivot, the coefficient of the transition is a coordinate. -/
theorem standardChainChartCoeff_of_eq {i : Fin r} (hi : s (κ i) = i) :
    standardChainChartCoeff π s κ i =
      (standardChainChartRingEquiv π s κ).symm (C (Ideal.Quotient.mk _ (X ⟨i, hi⟩))) :=
  dite_eq_left hi

variable {s κ} in
/-- At a step not rescaling its pivot, the coefficient of the transition is `1`. -/
theorem standardChainChartCoeff_of_ne {i : Fin r} (hi : s (κ i) ≠ i) :
    standardChainChartCoeff π s κ i = 1 :=
  dite_eq_right hi

variable {κ} in
/-- The entry at a basis vector that is not a pivot is a coordinate. -/
theorem standardChainChartEntry_of_notMem {k : Fin h} (hk : k ∉ Set.range κ) :
    standardChainChartEntry π s κ k = (standardChainChartRingEquiv π s κ).symm (X ⟨k, hk⟩) :=
  dite_eq_right hk

/-- The entry at a pivot is `1`. -/
@[simp]
theorem standardChainChartEntry_pivot (i : Fin r) : standardChainChartEntry π s κ (κ i) = 1 :=
  dite_eq_left (Set.mem_range_self i)

/-- The universal normalized rows over the chart ring, with coordinates
`standardChainChartCoeff π s κ` and `standardChainChartEntry π s κ`. -/
noncomputable def standardChainChartRow : Fin r → Fin h → StandardChainChartRing π s κ :=
  standardChainRow s (standardChainChartCoeff π s κ) (standardChainChartEntry π s κ)

/-- The universal normalized rows in terms of the coordinates. -/
theorem standardChainChartRow_def : standardChainChartRow π s κ =
    standardChainRow s (standardChainChartCoeff π s κ) (standardChainChartEntry π s κ) :=
  (rfl)

/-- The coefficients of the transitions in the chart multiply to `π`. -/
theorem prod_standardChainChartCoeff :
    ∏ i, standardChainChartCoeff π s κ i = algebraMap O (StandardChainChartRing π s κ) π := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ s (κ i) = i),
    Fintype.prod_eq_one (fun i : {i // ¬ s (κ i) = i} ↦ standardChainChartCoeff π s κ i) fun i ↦
      standardChainChartCoeff_of_ne π i.property, mul_one,
    Fintype.prod_congr _ _ fun i : {i // s (κ i) = i} ↦ standardChainChartCoeff_of_eq π i.property]
  simp only [← map_prod]
  rw [PolystableBlock.mk_prod_X, AlgEquiv.symm_apply_eq, AlgEquiv.commutes]
  simp [_root_.MvPolynomial.algebraMap_apply, ← Ideal.Quotient.mk_algebraMap]

variable {s κ}

/-- The universal rows are normalized at the pivots. -/
@[simp]
theorem standardChainChartRow_pivot (hκ : IsStandardChainPivot s κ) (i : Fin r) :
    standardChainChartRow π s κ i (κ i) = 1 := by
  rw [standardChainChartRow, standardChainRow_apply, standardChainChartEntry_pivot, mul_one]
  refine Finset.prod_eq_one fun t ht ↦ standardChainChartCoeff_of_ne π fun h ↦ ?_
  rw [hκ.apply_eq_of_mem_cIco ht] at h
  exact Grid.right_notMem_cIco _ _ (h.symm ▸ ht)

/-- Every universal row has an entry `1`, whether or not `κ` is a pivot family. -/
private theorem exists_standardChainChartRow_eq_one (i : Fin r) :
    ∃ t, standardChainChartRow π s κ i (κ t) = 1 := by
  have hself (t : Fin r) : standardChainChartRow π s κ (s (κ t)) (κ t) = 1 := by
    simp [standardChainChartRow]
  -- move back along the cycle, using the transitions with `c_i = 1`
  induction i using Fin.finRotate_induction (s (κ i)) with
  | self => exact ⟨_, hself _⟩
  | step i _ ih =>
    by_cases hi : s (κ i) = i
    · exact ⟨i, by simpa only [hi] using hself i⟩
    · obtain ⟨t, ht⟩ := ih
      refine ⟨t, ?_⟩
      by_cases hit : i = s (κ t)
      · exact hit ▸ hself t
      · have := mul_standardChainRow_finRotate s (standardChainChartCoeff π s κ)
          (standardChainChartEntry π s κ) i (κ t)
        rwa [← standardChainChartRow_def, ht, standardChainChartCoeff_of_ne π hi,
          ite_eq_right hit, one_mul, one_mul, eq_comm] at this

/-- The entries of a universal row generate the unit ideal. -/
theorem span_range_standardChainChartRow_eq_top (i : Fin r) :
    Ideal.span (Set.range (standardChainChartRow π s κ i)) = ⊤ :=
  have ⟨t, ht⟩ := exists_standardChainChartRow_eq_one π i
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨κ t, rfl⟩) (ht ▸ isUnit_one)

variable {π} {a : Fin r → Fin h} {A : Type*} [CommRing A] [Algebra O A]

/-- The universal rows satisfy the equations of the chain. -/
theorem algebraMap_standardChainDiag_mul_standardChainChartRow
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) (i : Fin r) (k : Fin h) :
    algebraMap O _ (standardChainDiag π a i k) * standardChainChartRow π s κ i k =
      standardChainChartCoeff π s κ i * standardChainChartRow π s κ (finRotate r i) k :=
  algebraMap_standardChainDiag_mul_standardChainRow π hs (prod_standardChainChartCoeff π s κ) _ i k

/-- A homomorphism out of the chart ring is determined by the images of the universal rows. -/
@[ext]
theorem StandardChainChartRing.algHom_ext {f g : StandardChainChartRing π s κ →ₐ[O] A}
    (hfg : ∀ i k, f (standardChainChartRow π s κ i k) = g (standardChainChartRow π s κ i k)) :
    f = g := by
  -- every row has an entry `1`, so the `i`th transition expresses `c_i` in terms of `π` and the
  -- `i`th row
  have hc (i : Fin r) :
      f (standardChainChartCoeff π s κ i) = g (standardChainChartCoeff π s κ i) := by
    obtain ⟨t, ht⟩ := exists_standardChainChartRow_eq_one π (s := s) (κ := κ) (finRotate r i)
    have := mul_standardChainRow_finRotate s (standardChainChartCoeff π s κ)
      (standardChainChartEntry π s κ) i (κ t)
    rw [← standardChainChartRow_def, ht, mul_one, prod_standardChainChartCoeff] at this
    rw [this, map_mul, map_mul, hfg]
    split_ifs <;> simp
  have hy (k : Fin h) :
      f (standardChainChartEntry π s κ k) = g (standardChainChartEntry π s κ k) := by
    simpa [standardChainChartRow] using hfg (s k) k
  have he : f.comp (standardChainChartRingEquiv π s κ).symm.toAlgHom =
      g.comp (standardChainChartRingEquiv π s κ).symm.toAlgHom := by
    refine MvPolynomial.algHom_ext'
      (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)) fun k ↦ ?_
    · simpa [standardChainChartCoeff_of_eq π i.property] using hc i
    · simpa [standardChainChartEntry_of_notMem π s k.property] using hy k
  exact AlgHom.ext fun x ↦ by
    simpa using DFunLike.congr_fun he (standardChainChartRingEquiv π s κ x)

/-- **The universal property of the chart.** Rows over an `O`-algebra `A` that satisfy the equations
of the chain and are normalized at a pivot family are the images of the universal rows under a
homomorphism, which is unique by `StandardChainChartRing.algHom_ext`. -/
theorem exists_algHom_standardChainChartRow_eq [NeZero r]
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) (hκ : IsStandardChainPivot s κ)
    {U : Fin r → Fin h → A}
    (hU : ∀ i, ∃ c, ∀ k,
      algebraMap O A (standardChainDiag π a i k) * U i k = c * U (finRotate r i) k)
    (hUκ : ∀ i, U i (κ i) = 1) :
    ∃ f : StandardChainChartRing π s κ →ₐ[O] A,
      ∀ i k, f (standardChainChartRow π s κ i k) = U i k := by
  choose c hc using hU
  obtain ⟨hprod, hrow⟩ := prod_eq_and_eq_standardChainRow π hs hc (i₀ := 0)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨κ 0, rfl⟩) (hUκ 0 ▸ isUnit_one))
  -- where the step does not rescale the pivot, the equation at the pivot says `c i = 1`
  have hc₁ (i : Fin r) (hi : s (κ i) ≠ i) : c i = 1 := by
    have := hc i (κ i)
    rwa [standardChainDiag_of_notMem π (mt (hs _ _).1 hi.symm), map_one, one_mul, hUκ,
      ← (hκ i).resolve_left hi, hUκ, mul_one, eq_comm] at this
  let b : PolystableBlock O {i : Fin r // s (κ i) = i} π →ₐ[O] A :=
    Ideal.Quotient.liftₐ _ (aeval fun i ↦ c i) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ s (κ i) = i),
        Fintype.prod_eq_one (fun i : {i // ¬ s (κ i) = i} ↦ c i) fun i ↦ hc₁ i i.property,
        mul_one] at hprod
      simp [hprod]
  let f : StandardChainChartRing π s κ →ₐ[O] A :=
    (aevalTower b fun k : {k : Fin h // k ∉ Set.range κ} ↦ U (s k) k).comp
      (standardChainChartRingEquiv π s κ).toAlgHom
  have hfc (i : Fin r) : f (standardChainChartCoeff π s κ i) = c i := by
    by_cases hi : s (κ i) = i
    · have hb (t) : b (Ideal.Quotient.mk _ (X t)) = c t := by
        rw [← Ideal.Quotient.mkₐ_eq_mk O, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, aeval_X]
      simp [standardChainChartCoeff_of_eq π hi, f, hb]
    · rw [standardChainChartCoeff_of_ne π hi, hc₁ i hi, map_one]
  have hfy (k : Fin h) : f (standardChainChartEntry π s κ k) = U (s k) k := by
    by_cases hk : k ∈ Set.range κ
    · obtain ⟨i, rfl⟩ := hk
      have := hUκ (s (κ i))
      rw [hκ.apply_step] at this
      rw [standardChainChartEntry_pivot, this, map_one]
    · simp [standardChainChartEntry_of_notMem π s hk, f]
  refine ⟨f, fun i k ↦ ?_⟩
  rw [hrow, standardChainChartRow, standardChainRow_apply, standardChainRow_apply, map_mul,
    map_prod, hfy]
  simp_rw [hfc]

end ChartRing

/-! ### The charts -/

section Chart

variable {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin h} {s : Fin h → Fin r}
  {κ : Fin r → Fin h}

/-- The chart of the incidence scheme at a pivot family `κ`: the point with values in the chart ring
given by the universal rows. For `r ≥ 1` it is an open immersion with image
`standardChainPivotOpen π a κ`; see `isOpenImmersion_standardChainChart_left` and
`opensRange_standardChainChart_left`. -/
noncomputable def standardChainChart (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hκ : IsStandardChainPivot s κ) :
    Over.mk (Spec.map (CommRingCat.ofHom (S := StandardChainChartRing π s κ) (algebraMap O _))) ⟶
      standardChainScheme O π 1 a :=
  standardChainSchemeHomOfRows π (standardChainChartRow π s κ)
    -- this step holds for every `κ`; the chart depends on `hκ` so that the open immersion
    -- `isOpenImmersion_standardChainChart_left` can be an instance
    (fun i ↦ Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨κ i, rfl⟩)
      (standardChainChartRow_pivot π hκ i ▸ isUnit_one))
    fun i ↦ ⟨_, algebraMap_standardChainDiag_mul_standardChainChartRow hs i⟩

/-- The chart is the point given by the universal rows. -/
theorem standardChainChart_def (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hκ : IsStandardChainPivot s κ) :
    standardChainChart π hs hκ = standardChainSchemeHomOfRows π (standardChainChartRow π s κ)
      (span_range_standardChainChartRow_eq_top π)
      fun i ↦ ⟨_, algebraMap_standardChainDiag_mul_standardChainChartRow hs i⟩ :=
  (rfl)

/-- The `i`th projection of the chart classifies the kernel of the linear form with coefficients the
`i`th universal row. -/
@[reassoc (attr := simp)]
theorem standardChainChart_left_π (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hκ : IsStandardChainPivot s κ) (i : Fin r) :
    (standardChainChart π hs hκ).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
          (standardChainTransition O π a) i =
      toSchemeHom (ofColumns O (fun k _ ↦ standardChainChartRow π s κ i k)
        (Submodule.span_range_eq_top_iff_of_unique.2
          (span_range_standardChainChartRow_eq_top π i))) := by
  rw [standardChainChart_def, standardChainSchemeHomOfRows_left_π]

/-- An `A`-valued point of the chart is the point of the incidence scheme given by the images of the
universal rows. -/
theorem SpecMap_comp_standardChainChart_left {A : Type u} [CommRing A] [Algebra O A]
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) (hκ : IsStandardChainPivot s κ)
    (f : StandardChainChartRing π s κ →ₐ[O] A) {U : Fin r → Fin h → A}
    {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc}
    (hf : ∀ i k, f (standardChainChartRow π s κ i k) = U i k) :
    Spec.map (CommRingCat.ofHom (f : StandardChainChartRing π s κ →+* A)) ≫
        (standardChainChart π hs hκ).left =
      (standardChainSchemeHomOfRows π (a := a) U hU hc).left := by
  rw [standardChainChart_def]
  exact SpecMap_comp_standardChainSchemeHomOfRows_left π f hf

variable (a κ) in
/-- The open subscheme of the incidence scheme on which the entry `κ i` of the `i`th row is
invertible, for every `i`: the intersection of the preimages of the charts of the Grassmannians at
the basis vectors `κ i`. -/
noncomputable def standardChainPivotOpen : (standardChainScheme O π 1 a).left.Opens :=
  ⨅ i, transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
    (standardChainTransition O π a) i ⁻¹ᵁ
      (chartι O fun _ : Fin 1 ↦ (Pi.single (κ i) 1 : Fin h → O)).opensRange

/-- A point lies in the open subscheme attached to `κ` exactly when its `i`th projection lies in the
chart of the Grassmannian at the basis vector `κ i`, for every `i`. -/
@[simp]
theorem mem_standardChainPivotOpen_iff {x : (standardChainScheme O π 1 a).left} :
    x ∈ standardChainPivotOpen π a κ ↔
      ∀ i, transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a) i x ∈
          (chartι O fun _ : Fin 1 ↦ (Pi.single (κ i) 1 : Fin h → O)).opensRange := by
  rw [standardChainPivotOpen, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage]

/-- A morphism lands in the open subscheme attached to `κ` exactly when its `i`th projection lands
in the chart of the Grassmannian at the basis vector `κ i`, for every `i`. -/
theorem range_subset_standardChainPivotOpen_iff {T : Scheme.{u}}
    {g : T ⟶ (standardChainScheme O π 1 a).left} :
    Set.range g ⊆ standardChainPivotOpen π a κ ↔
      ∀ i, Set.range (g ≫ transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a) i) ⊆
          Set.range (chartι O fun _ : Fin 1 ↦ (Pi.single (κ i) 1 : Fin h → O)) := by
  simp only [Set.range_subset_iff, SetLike.mem_coe, mem_standardChainPivotOpen_iff,
    Scheme.Hom.comp_apply, Scheme.Hom.mem_opensRange, Set.mem_range]
  exact forall_comm

private theorem isOpenImmersion_and_range_standardChainChart_left [NeZero r]
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) (hκ : IsStandardChainPivot s κ) :
    IsOpenImmersion (standardChainChart π hs hκ).left ∧
      Set.range (standardChainChart π hs hκ).left = standardChainPivotOpen π a κ := by
  refine Scheme.isOpenImmersion_and_range_eq_of_forall_spec_existsUnique _ _ ?_ fun A y ↦ ?_
  · rw [range_subset_standardChainPivotOpen_iff]
    intro i
    rw [standardChainChart_def, range_standardChainSchemeHomOfRows_left_π_subset_iff,
      standardChainChartRow_pivot π hκ]
    exact isUnit_one
  induction y using Scheme.affinePointOver_induction (standardChainScheme O π 1 a).hom with
  | over A y hy =>
  intro hr
  rw [range_subset_standardChainPivotOpen_iff] at hr
  obtain ⟨U, hU, hc, hUy, hUκ⟩ := exists_standardChainSchemeHomOfRows_eq_of_range_subset π κ
    (Over.homMk y hy) hr
  replace hUy : (standardChainSchemeHomOfRows π U hU hc).left = y := congrArg Over.Hom.left hUy
  obtain ⟨f, hf⟩ := exists_algHom_standardChainChartRow_eq hs hκ hc hUκ
  have hfy : Spec.map (CommRingCat.ofHom (f : StandardChainChartRing π s κ →+* A)) ≫
      (standardChainChart π hs hκ).left = y :=
    (SpecMap_comp_standardChainChart_left π hs hκ f hf).trans hUy
  refine ⟨_, hfy, fun x hx ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  -- `φ` is a homomorphism of `O`-algebras, as `y` is a morphism over `Spec O`
  have hφ : φ.hom.comp (algebraMap O (StandardChainChartRing π s κ)) = algebraMap O A := by
    have := congrArg (· ≫ (standardChainScheme O π 1 a).hom) hx
    simp only [Category.assoc, Over.w, hy, Over.mk_hom, ← Spec.map_comp] at this
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  let g : StandardChainChartRing π s κ →ₐ[O] A := { φ.hom with commutes' := RingHom.congr_fun hφ }
  -- `g` is `φ` repackaged as an `O`-algebra homomorphism
  have hg : φ = CommRingCat.ofHom (g : StandardChainChartRing π s κ →+* A) := rfl
  -- both homomorphisms give normalized rows of the same point, so their rows agree
  have hgU (i) : g (standardChainChartRow π s κ i (κ i)) = 1 := by
    rw [standardChainChartRow_pivot π hκ, map_one]
  have hgc (i k) :
      algebraMap O A (standardChainDiag π a i k) * g (standardChainChartRow π s κ i k) =
        g (standardChainChartCoeff π s κ i) *
          g (standardChainChartRow π s κ (finRotate r i) k) := by
    rw [← g.commutes, ← map_mul, ← map_mul,
      algebraMap_standardChainDiag_mul_standardChainChartRow hs]
  have heq : standardChainSchemeHomOfRows π (a := a) U hU hc =
      standardChainSchemeHomOfRows π (fun i k ↦ g (standardChainChartRow π s κ i k))
        (fun i ↦ Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨κ i, rfl⟩)
          (by simp only [hgU, isUnit_one])) fun i ↦ ⟨_, hgc i⟩ := by
    refine Over.OverMorphism.ext (hUy.trans (hx.symm.trans ?_))
    exact SpecMap_comp_standardChainChart_left π hs hκ g fun _ _ ↦ rfl
  rw [standardChainSchemeHomOfRows_eq_iff] at heq
  rw [hg, StandardChainChartRing.algHom_ext (f := g) (g := f) fun i k ↦ ?_]
  obtain ⟨u, hu⟩ := heq i
  have hu₁ := hu (κ i)
  rw [hUκ, hgU, mul_one] at hu₁
  rw [hf, ← hu, hu₁, one_mul]

variable (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) (hκ : IsStandardChainPivot s κ)

/-- A point of the chart at `κ` lies in the open subscheme attached to `κ'` exactly when no entry
`κ' i` of the universal rows vanishes at it. -/
theorem standardChainChart_left_apply_mem_standardChainPivotOpen_iff {κ' : Fin r → Fin h}
    {p : Spec (.of (StandardChainChartRing π s κ))} :
    (standardChainChart π hs hκ).left p ∈ standardChainPivotOpen π a κ' ↔
      ∀ i, standardChainChartRow π s κ i (κ' i) ∉ p.asIdeal := by
  simp only [standardChainChart_def, mem_standardChainPivotOpen_iff,
    standardChainSchemeHomOfRows_left_π_apply_mem_iff]

variable [NeZero r]

/-- **The charts are open.** The chart at a pivot family is an open immersion. -/
instance isOpenImmersion_standardChainChart_left :
    IsOpenImmersion (standardChainChart π hs hκ).left :=
  (isOpenImmersion_and_range_standardChainChart_left π hs hκ).1

/-- The image of the chart at a pivot family `κ` is the open subscheme on which the entries `κ i` of
the rows are invertible. -/
theorem opensRange_standardChainChart_left :
    (standardChainChart π hs hκ).left.opensRange = standardChainPivotOpen π a κ :=
  TopologicalSpace.Opens.ext (isOpenImmersion_and_range_standardChainChart_left π hs hκ).2

end Chart

/-! ### The charts cover -/

section Cover

variable {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin h} {s : Fin h → Fin r}

/-- Let `P` be a property of the entries of the rows that holds at the step rescaling some basis
vector, and that passes from the next row to the `i`th row if no basis vector rescaled at the
step `i` has it. Then it holds along some pivot family. -/
private theorem exists_isStandardChainPivot {P : Fin r → Fin h → Prop} (h₀ : ∃ k, P (s k) k)
    (h₁ : ∀ i, (∀ k, s k = i → ¬ P i k) → ∀ k, P (finRotate r i) k → P i k) :
    ∃ κ, IsStandardChainPivot s κ ∧ ∀ i, P i (κ i) := by
  classical
  obtain ⟨k₀, hk₀⟩ := h₀
  -- `T` is the set of the steps rescaling a possible pivot, and `κ i` is chosen at the first
  -- element of `T` that is reached from `i`
  let T (i : Fin r) : Prop := ∃ k, s k = i ∧ P i k
  have hT (i : Fin r) : ∃ n, T ((finRotate r)^[n] i) := by
    induction i using Fin.finRotate_induction (s k₀) with
    | self => exact ⟨0, k₀, rfl, hk₀⟩
    | step i _ ih => exact ih.imp' Nat.succ fun n hn ↦ by rwa [Function.iterate_succ_apply]
  choose τ hτ using fun (i : Fin r) (hi : T i) ↦ hi
  let κ (i : Fin r) : Fin h := τ _ (Nat.find_spec (hT i))
  have key {i j : Fin r} (hj : T j) (hij : (finRotate r)^[Nat.find (hT i)] i = j) :
      κ i = τ j hj := by
    subst hij
    rfl
  have hκT {i : Fin r} (hi : T i) : κ i = τ i hi :=
    key hi (by rw [(Nat.find_eq_zero (hT i)).2 hi, Function.iterate_zero_apply])
  have hκ {i : Fin r} (hi : ¬ T i) : κ i = κ (finRotate r i) := by
    have hi' : ∃ n, T ((finRotate r)^[n + 1] i) := by
      simpa only [Function.iterate_succ_apply] using hT (finRotate r i)
    refine key _ ?_
    rw [Nat.find_comp_succ (hT i) hi' hi, Function.iterate_succ_apply]
    simp only [Function.iterate_succ_apply]
  refine ⟨κ, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : T i
    · exact .inl (hκT hi ▸ (hτ i hi).1)
    · exact .inr (hκ hi).symm
  · induction i using Fin.finRotate_induction (s k₀) with
    | self => exact hκT ⟨k₀, rfl, hk₀⟩ ▸ (hτ _ _).2
    | step i _ ih =>
      by_cases hi : T i
      · exact hκT hi ▸ (hτ i hi).2
      · exact h₁ i (fun k hk hP ↦ hi ⟨k, hk, hP⟩) _ (hκ hi ▸ ih)

/-- For every nonempty set `S` of steps there is a pivot family whose steps rescaling their pivot
are those in `S`. -/
theorem exists_isStandardChainPivot_apply_eq_iff (hs : Function.Surjective s) {S : Set (Fin r)}
    (hS : S.Nonempty) : ∃ κ, IsStandardChainPivot s κ ∧ ∀ i, s (κ i) = i ↔ i ∈ S := by
  -- the pivot at `i` is rescaled at the first element of `S` reached from `i`
  obtain ⟨κ, hκ, hκS⟩ := exists_isStandardChainPivot (s := s)
    (P := fun i k ↦ s k ∈ S ∧ ∀ t ∈ Grid.cIco i (s k), t ∉ S)
    (by obtain ⟨i, hi⟩ := hS
        obtain ⟨k, rfl⟩ := hs i
        exact ⟨k, hi, by simp⟩) fun i hi k ⟨hk, hkS⟩ ↦ by
      have hiS : i ∉ S := fun h ↦ by
        obtain ⟨l, rfl⟩ := hs i
        exact hi l rfl ⟨h, by simp⟩
      refine ⟨hk, ?_⟩
      rw [Grid.cIco_eq_insert_cIco_finRotate (ne_of_mem_of_not_mem hk hiS).symm,
        Finset.forall_mem_insert]
      exact ⟨hiS, hkS⟩
  refine ⟨κ, hκ, fun i ↦ ⟨fun hi ↦ hi ▸ (hκS i).1, fun hi ↦ ?_⟩⟩
  by_contra h
  exact (hκS i).2 i (Grid.left_mem_cIco (Ne.symm h)) hi

/-- Every point of the incidence scheme with values in a local ring lands in the open subscheme
attached to some pivot family. -/
theorem exists_range_subset_standardChainPivotOpen
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) {A : CommRingCat.{u}} [IsLocalRing A]
    (g : Spec A ⟶ (standardChainScheme O π 1 a).left) :
    ∃ κ, IsStandardChainPivot s κ ∧ Set.range g ⊆ standardChainPivotOpen π a κ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨finZeroElim, finZeroElim, (range_subset_standardChainPivotOpen_iff π).2 finZeroElim⟩
  have : NeZero r := ⟨hr.ne'⟩
  -- read `g` as a point over an `O`-algebra, given by rows `U`
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ (standardChainScheme O π 1 a).hom)
  let : Algebra O A := φ.hom.toAlgebra
  obtain ⟨U, hU, hc, hg⟩ := exists_standardChainSchemeHomOfRows_eq π
    (Over.homMk (V := standardChainScheme O π 1 a) g (by
      simp only [← hφ, Over.mk_hom, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]))
  replace hg : (standardChainSchemeHomOfRows π U hU hc).left = g := congrArg Over.Hom.left hg
  choose k₁ hk₁ using fun i ↦ Module.isUnimodular_iff_exists_isUnit.1
    (Module.isUnimodular_pi_iff_span_range_eq_top.2 (hU i))
  choose c hc' using id hc
  -- a unit entry of a row that the transition does not rescale is a unit in the next row
  have hstep {i : Fin r} {k : Fin h} (hik : i ≠ s k) (hk : IsUnit (U i k)) :
      IsUnit (c i) ∧ IsUnit (U (finRotate r i) k) := by
    have := hc' i k
    rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_mul] at this
    exact IsUnit.mul_iff.1 (this ▸ hk)
  have hself (k : Fin h) (i : Fin r) : IsUnit (U i k) → IsUnit (U (s k) k) := by
    induction i using Fin.finRotate_induction (s k) with
    | self => exact id
    | step i hik ih => exact fun hk ↦ ih (hstep hik hk).2
  obtain ⟨κ, hκ, hκU⟩ := exists_isStandardChainPivot (s := s) (P := fun i k ↦ IsUnit (U i k))
    ⟨k₁ 0, hself _ 0 (hk₁ 0)⟩ fun i hi k hk ↦ isUnit_of_mul_isUnit_right
      (hc' i k ▸ (hstep (fun h ↦ hi _ h.symm (hk₁ i)) (hk₁ i)).1.mul hk)
  exact ⟨κ, hκ, hg ▸ (range_subset_standardChainPivotOpen_iff π).2 fun i ↦
    (range_standardChainSchemeHomOfRows_left_π_subset_iff π).2 (hκU i)⟩

/-- **The charts cover.** Every point of the incidence scheme in quotient rank one lies in the open
subscheme attached to some pivot family. For `r ≥ 1` this open subscheme is the image of a chart, by
`opensRange_standardChainChart_left`. -/
theorem exists_mem_standardChainPivotOpen
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) (x : (standardChainScheme O π 1 a).left) :
    ∃ κ, IsStandardChainPivot s κ ∧ x ∈ standardChainPivotOpen π a κ := by
  obtain ⟨κ, hκ, hx⟩ := exists_range_subset_standardChainPivotOpen π hs
    ((standardChainScheme O π 1 a).left.fromSpecStalk x)
  exact ⟨κ, hκ, hx ⟨_, Scheme.fromSpecStalk_closedPoint⟩⟩

end Cover

/-! ### Regularity -/

section Regular

variable {O : Type u} [CommRing O] {π : O}

/-- The chart rings are regular if `O` and `O ⧸ (π)` are regular and `π` is a nonzerodivisor. -/
theorem StandardChainChartRing.isRegularRing [NeZero r] {s : Fin h → Fin r} {κ : Fin r → Fin h}
    [IsRegularRing O] [IsRegularRing (O ⧸ Ideal.span {π})] (hπ : π ∈ nonZeroDivisors O)
    (hκ : IsStandardChainPivot s κ) : IsRegularRing (StandardChainChartRing π s κ) := by
  have : Nonempty {i : Fin r // s (κ i) = i} := ⟨s (κ 0), by rw [hκ.apply_step]⟩
  have := PolystableBlock.isRegularRing (σ := {i : Fin r // s (κ i) = i}) hπ
  exact IsRegularRing.of_ringEquiv (R := MvPolynomial {k : Fin h // k ∉ Set.range κ}
    (PolystableBlock O {i : Fin r // s (κ i) = i} π))
      (standardChainChartRingEquiv π s κ).symm.toRingEquiv

/-- **Regularity in quotient rank one.** If `O` and `O ⧸ (π)` are regular and `π` is a
nonzerodivisor, then the incidence scheme of a standard periodic lattice chain in quotient rank one
is regular.

Regularity of `O ⧸ (π)` cannot be omitted: the node `O[c_0, c_1] / (c_0 c_1 - π)` over a discrete
valuation ring is not regular if `π` is the square of a uniformizer. -/
theorem isRegular_standardChainScheme_one_left {a : Fin r → Fin h} (ha : StrictMono a)
    [IsRegularRing O] [IsRegularRing (O ⧸ Ideal.span {π})] (hπ : π ∈ nonZeroDivisors O) :
    IsRegular (standardChainScheme O π 1 a).left := by
  have : IsLocallyNoetherian (standardChainScheme O π 1 a).left :=
    LocallyOfFiniteType.isLocallyNoetherian (standardChainScheme O π 1 a).hom
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- the empty chain gives the base
    have : IsRegular (Spec (.of O)) := inferInstance
    exact .of_isOpenImmersion (standardChainScheme O π 1 a).hom
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨s, hs⟩ := exists_forall_mem_standardChainStep_iff_eq ha
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨κ, hκ, hx⟩ := exists_mem_standardChainPivotOpen π hs x
  rw [← opensRange_standardChainChart_left π hs hκ] at hx
  obtain ⟨y, rfl⟩ := hx
  have := StandardChainChartRing.isRegularRing hπ hκ
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion (standardChainChart π hs hκ).left y).2
    ((isRegular_Spec (.of (StandardChainChartRing π s κ))).isRegularLocalRing_stalk y)

/-- For a uniformizer `π` of a discrete valuation ring, the incidence scheme of a standard periodic
lattice chain in quotient rank one is regular. -/
theorem isRegular_standardChainScheme_one_left_of_irreducible {a : Fin r → Fin h}
    (ha : StrictMono a) [IsDomain O] [IsDiscreteValuationRing O] (hπ : Irreducible π) :
    IsRegular (standardChainScheme O π 1 a).left := by
  have := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let := Ideal.Quotient.field (Ideal.span {π})
  exact isRegular_standardChainScheme_one_left ha (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)

end Regular

end TauCeti.AlgebraicGeometry
