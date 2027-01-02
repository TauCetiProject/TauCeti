/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Product

/-!
# The even cohomology ring of a product with complex projective space

Let `K` be a commutative ring, `X` a space and `c` a class spanning `H²(CPⁿ; K)`. Write `pr₁` and
`pr₂` for the projections of `X × CPⁿ`. This file proves that the even cohomology ring
`⨁ i, H²ⁱ(X × CPⁿ; K)` (`TopCat.evenSingularCohomologyGCommRing`) is a free module over the even
cohomology ring of `X`, pulled back along `pr₁`, with basis `1, pr₂^* c, …, (pr₂^* c)ⁿ`:

`(a₀, …, aₙ) ↦ ∑ᵢ pr₁^* aᵢ · (pr₂^* c)ⁱ`

is a bijection from `(⨁ i, H²ⁱ(X; K))ⁿ⁺¹` onto `⨁ i, H²ⁱ(X × CPⁿ; K)`
(`TauCeti.ComplexProjectiveSpace.bijective_sum_evenSingularCohomologyAlgHom_fst_mul_pow`). This
is the Leray–Hirsch theorem for the product `X × CPⁿ`
(`TopCat.lerayHirsch_fst_bijective`), read in the even cohomology ring: the powers `cⁱ`, `i ≤ n`,
are a basis of the cohomology of `CPⁿ`
(`TauCeti.ComplexProjectiveSpace.span_of_one_pow_apply_eq_top`,
`TauCeti.ComplexProjectiveSpace.smul_left_injective_of_one_pow_apply`), which vanishes in odd
degrees and above the dimension. Only the even cohomology of `X` enters, since a class of degree
`2d` on `X × CPⁿ` is a sum of products of classes of degrees `2d - 2i` on `X` with `cⁱ`.

Iterating over the factors computes the cohomology ring of the finite models `(CPⁿ)^m` of the
classifying space of a torus.

## Main results

* `TauCeti.ComplexProjectiveSpace.bijective_sum_evenSingularCohomologyAlgHom_fst_mul_pow`: the
  even cohomology ring of `X × CPⁿ` is free over that of `X` on `1, pr₂^* c, …, (pr₂^* c)ⁿ`.
* `TauCeti.ComplexProjectiveSpace.injective_sum_singularCup_fst_singularCohomologyPow`: in a single
  degree of either parity, the coefficients `aᵢ` of `∑ᵢ pr₁^* aᵢ ⌣ pr₂^* cⁱ` are determined by the
  sum.
* `TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_prod_of_odd`: if `X` has no
  cohomology in odd degrees, neither has `X × CPⁿ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.12 (the cohomology ring of `CPⁿ`) and Theorem 4D.1 (Leray–Hirsch).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
open scoped DirectSum

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {K : Type} [CommRing K]

local notation "H" K:max n:max i:max => TopCat.singularCohomology (𝟙_ (ModuleCat K)) K
  (𝟙_ (ModuleCat K)) (TopCat.of (ComplexProjectiveSpace n)) (2 * i)

/-- The powers `cⁱ`, `i ≤ n`, of a class `c ∈ H²(CPⁿ; K)`, as a family of classes of `Hᵖ(CPⁿ; K)`
indexed degreewise: in degree `p` by the `i ≤ n` with `2 i = p`. -/
private def powFamily (c : H K n 1) (p : ℕ) :
    {i : Fin (n + 1) // 2 * (i : ℕ) = p} →
      (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat K)) K
        (𝟙_ (ModuleCat K)) p :=
  fun i ↦ i.property ▸ (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ (i : ℕ)) i

/-- In degree `2 i`, the family `powFamily c` is the power `cⁱ`, read in its summand of the even
cohomology ring. -/
private theorem powFamily_mk (c : H K n 1) (i : Fin (n + 1)) :
    powFamily c (2 * i) ⟨i, rfl⟩ = (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ (i : ℕ)) i :=
  rfl

/-- If `c` spans `H²(CPⁿ; K)`, the powers `cⁱ` are a basis of the cohomology of `CPⁿ` in every
degree. -/
private theorem powFamily_basis {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (p : ℕ) :
    LinearIndependent K (powFamily c p) ∧ ⊤ ≤ Submodule.span K (Set.range (powFamily c p)) := by
  by_cases hp : ∃ i : Fin (n + 1), 2 * (i : ℕ) = p
  · obtain ⟨i, rfl⟩ := hp
    -- The index type is the single power `cⁱ`.
    let _ : Unique {i' : Fin (n + 1) // 2 * (i' : ℕ) = 2 * i} :=
      { default := ⟨i, rfl⟩
        uniq := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext (show (j : ℕ) = i by omega)) }
    have hdef : powFamily c (2 * i) default = (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^
        (i : ℕ)) i := powFamily_mk c i
    refine ⟨linearIndependent_iff.2 fun l hl ↦ Finsupp.ext fun k ↦ ?_, ?_⟩
    · rw [Finsupp.linearCombination_unique, hdef] at hl
      rw [Subsingleton.elim k default]
      exact smul_left_injective_of_one_pow_apply hc (Nat.lt_succ_iff.1 i.isLt) (hl.trans
        (zero_smul K _).symm)
    · rw [Set.range_unique, hdef, span_of_one_pow_apply_eq_top hc]
  · -- In the remaining degrees, `p` odd or `p > 2 n`, the cohomology of `CPⁿ` vanishes.
    have : IsEmpty {i : Fin (n + 1) // 2 * (i : ℕ) = p} := ⟨fun i ↦ hp ⟨i.val, i.property⟩⟩
    have hZ : IsZero ((TopCat.of (ComplexProjectiveSpace n)).singularCohomology
        (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) p) := by
      rcases Nat.even_or_odd p with ⟨i, rfl⟩ | hodd
      · exact isZero_singularCohomology_of_lt _ _ (by
          by_contra! h
          exact hp ⟨⟨i, by omega⟩, by simp; omega⟩)
      · exact isZero_singularCohomology_of_odd _ _ hodd
    have := ModuleCat.isZero_iff_subsingleton.1 hZ
    exact ⟨linearIndependent_empty_type, fun x _ ↦ (Subsingleton.elim x 0) ▸ Submodule.zero_mem _⟩

variable (X : TopCat.{0})

local notation "Hev" X:max => ⨁ i, (TopCat.singularCohomology (𝟙_ (ModuleCat K)) K
  (𝟙_ (ModuleCat K)) X (2 * i) : Type)

/-- The summands of the source of the Leray–Hirsch map of `X × CPⁿ` in degree `2 d`, for the
powers of a class of `H²(CPⁿ; K)`: a fibre degree `p = 2 i` and a base degree `q`, with
`p + q = 2 d`. -/
private abbrev LHIndex (n d : ℕ) :=
  Σ pq : {pq : ℕ × ℕ // pq.fst + pq.snd = 2 * d},
    {i : Fin (n + 1) // 2 * (i : ℕ) = pq.val.fst}

/-- The summand `H^q(X; K)` of the source of the Leray–Hirsch map at an index of `LHIndex`. -/
private abbrev LHSummand (n d : ℕ) (j : LHIndex n d) : Type :=
  X.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) j.fst.val.snd

/-- The index of `LHIndex` holding the coefficient of `cⁱ` in base degree `2 j`, where
`j + i = d`. -/
private abbrev lhIndex {d : ℕ} (i : Fin (n + 1)) {j : ℕ} (h : j + i = d) : LHIndex n d :=
  ⟨⟨(2 * i, 2 * j), by omega⟩, ⟨i, rfl⟩⟩

/-- The Leray–Hirsch map of `X × CPⁿ` for the powers of `c`, in degree `2 d`. -/
private abbrev lerayHirschPow (c : H K n 1) (d : ℕ) :=
  TopCat.lerayHirsch (fst X (TopCat.of (ComplexProjectiveSpace n))) (2 * d)
    fun p i ↦ TopCat.singularCohomologyMap (snd X (TopCat.of (ComplexProjectiveSpace n))) p
      (powFamily c p i)

/-- The summand of the source of `lerayHirschPow` holding the coefficient of `cⁱ` in base degree
`2 j`, where `j + i = d`. -/
private abbrev lofPow (d : ℕ) (i : Fin (n + 1)) {j : ℕ} (h : j + i = d) :=
  DirectSum.lof K (LHIndex n d) (LHSummand (K := K) X n d) (lhIndex i h)

/-- The Leray–Hirsch isomorphism of `X × CPⁿ` for the powers of a class `c` spanning
`H²(CPⁿ; K)`, in degree `q`. -/
private def lerayHirschPowEquiv {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (q : ℕ) :=
  TopCat.lerayHirschProdEquiv X (F := TopCat.of (ComplexProjectiveSpace n)) (n := q)
    (powFamily c) (fun p _ ↦ powFamily_basis hc p) (hfin := fun _ _ ↦ inferInstance)

private theorem lerayHirschPowEquiv_apply {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (d : ℕ)
    (t : ⨁ j : LHIndex n d, LHSummand (K := K) X n d j) :
    lerayHirschPowEquiv X hc (2 * d) t = lerayHirschPow X c d t :=
  TopCat.lerayHirschProdEquiv_apply ..

/-- **A product `pr₁^* a · (pr₂^* c)ⁱ` is a value of the Leray–Hirsch map**: for `a` of degree
`2 j` and `j + i = d`, it is the Leray–Hirsch image, in degree `2 d`, of `a` placed in the summand
of `cⁱ`. -/
private theorem of_mul_pow_eq_of_lerayHirschPow (c : H K n 1) {j d : ℕ} (i : Fin (n + 1))
    (h : j + i = d) (a : X.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) (2 * j)) :
    TopCat.evenSingularCohomologyAlgHom (fst X (TopCat.of (ComplexProjectiveSpace n)))
        (DirectSum.of _ j a) *
      TopCat.evenSingularCohomologyAlgHom (snd X (TopCat.of (ComplexProjectiveSpace n)))
        (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) ^ (i : ℕ) =
      DirectSum.of (fun i ↦ ((X ⊗ TopCat.of (ComplexProjectiveSpace n)).singularCohomology
        (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) (2 * i) : Type)) d
        (lerayHirschPow X c d (lofPow X d i h a)) := by
  subst h
  rw [← map_pow, DirectSum.of_one_pow_eq_of_apply, TopCat.evenSingularCohomologyAlgHom_of,
    TopCat.evenSingularCohomologyAlgHom_of, TopCat.of_mul_of_evenSingularCohomology,
    TopCat.lerayHirsch_lof, powFamily_mk]

/-- The coefficient of `cⁱ` in base degree `2 j` of a class of degree `2 (j + i)` on `X × CPⁿ`:
its component in the summand of `cⁱ` under the inverse of the Leray–Hirsch isomorphism. -/
private def coeffPow {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (i : Fin (n + 1)) (j : ℕ) :
    (X ⊗ TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat K)) K
        (𝟙_ (ModuleCat K)) (2 * (j + (i : ℕ))) →ₗ[K]
      X.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) (2 * j) :=
  DirectSum.component K (LHIndex n (j + i)) (LHSummand X n (j + i)) (lhIndex i rfl) ∘ₗ
    (lerayHirschPowEquiv X hc (2 * (j + (i : ℕ)))).symm.toLinearMap

/-- The coefficient of `cⁱ` in base degree `2 j` of `pr₁^* a · (pr₂^* c)^{i'}`, for `a` of degree
`2 j'`, is `a` when `(i', j') = (i, j)` and `0` otherwise. -/
private theorem coeffPow_of_mul_pow {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    (i i' : Fin (n + 1)) (j j' : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) (2 * j')) :
    coeffPow X hc i j ((TopCat.evenSingularCohomologyAlgHom
        (fst X (TopCat.of (ComplexProjectiveSpace n))) (DirectSum.of _ j' a) *
      TopCat.evenSingularCohomologyAlgHom (snd X (TopCat.of (ComplexProjectiveSpace n)))
        (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) ^ (i' : ℕ)) (j + i)) =
      (Pi.single (M := fun _ : Fin (n + 1) ↦ Hev X) i' (DirectSum.of _ j' a) i) j := by
  by_cases hd : j' + i' = j + i
  · rw [of_mul_pow_eq_of_lerayHirschPow X c i' hd, DirectSum.of_eq_same, coeffPow,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← lerayHirschPowEquiv_apply X hc,
      LinearEquiv.symm_apply_apply]
    by_cases hi : i' = i
    · subst hi
      obtain rfl : j' = j := by omega
      simp
    · rw [Pi.single_eq_of_ne' hi, DirectSum.zero_apply, DirectSum.component.of,
        dite_eq_right_iff]
      exact fun h ↦ (hi (congrArg (fun t : LHIndex n (j + i) ↦ t.snd.val) h)).elim
  · rw [of_mul_pow_eq_of_lerayHirschPow X c i' rfl, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd),
      map_zero]
    by_cases hi : i' = i
    · subst hi
      rw [Pi.single_eq_same, DirectSum.of_eq_of_ne _ _ _ (by omega)]
    · rw [Pi.single_eq_of_ne' hi, DirectSum.zero_apply]

/-- The map `(a₀, …, aₙ) ↦ ∑ᵢ pr₁^* aᵢ · (pr₂^* c)ⁱ`, as a `K`-linear map. -/
private def mulPowSum (c : H K n 1) :
    (Fin (n + 1) → Hev X) →ₗ[K] Hev (X ⊗ TopCat.of (ComplexProjectiveSpace n)) :=
  ∑ i : Fin (n + 1), LinearMap.mulRight K (TopCat.evenSingularCohomologyAlgHom
      (snd X (TopCat.of (ComplexProjectiveSpace n)))
      (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) ^ (i : ℕ)) ∘ₗ
    (TopCat.evenSingularCohomologyAlgHom
      (fst X (TopCat.of (ComplexProjectiveSpace n)))).toLinearMap ∘ₗ
    LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) ↦ Hev X) i

private theorem mulPowSum_apply (c : H K n 1) (a : Fin (n + 1) → Hev X) :
    mulPowSum X c a = ∑ i,
      TopCat.evenSingularCohomologyAlgHom (fst X (TopCat.of (ComplexProjectiveSpace n))) (a i) *
        TopCat.evenSingularCohomologyAlgHom (snd X (TopCat.of (ComplexProjectiveSpace n)))
          (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) ^ (i : ℕ) := by
  simp [mulPowSum]

private theorem mulPowSum_single (c : H K n 1) (i : Fin (n + 1)) (x : Hev X) :
    mulPowSum X c (Pi.single i x) =
      TopCat.evenSingularCohomologyAlgHom (fst X (TopCat.of (ComplexProjectiveSpace n))) x *
        TopCat.evenSingularCohomologyAlgHom (snd X (TopCat.of (ComplexProjectiveSpace n)))
          (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) ^ (i : ℕ) := by
  rw [mulPowSum_apply, Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Pi.single_eq_of_ne hi'])
    (by simp), Pi.single_eq_same]

/-- `coeffPow` reads off the coefficients of `∑ᵢ pr₁^* aᵢ · (pr₂^* c)ⁱ`: the coefficient of `cⁱ`
in base degree `2 j` is the component of `aᵢ` of degree `2 j`. -/
private theorem coeffPow_mulPowSum {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    (a : Fin (n + 1) → Hev X) (i : Fin (n + 1)) (j : ℕ) :
    coeffPow X hc i j (mulPowSum X c a (j + i)) = a i j := by
  have h := LinearMap.congr_fun (show
    (DirectSum.component K ℕ _ j ∘ₗ LinearMap.proj i : (Fin (n + 1) → Hev X) →ₗ[K] _) =
      coeffPow X hc i j ∘ₗ DirectSum.component K ℕ _ (j + i) ∘ₗ mulPowSum X c from
    LinearMap.pi_ext' fun i' ↦ DirectSum.linearMap_ext K fun j' ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.proj_apply,
        ← DirectSum.apply_eq_component, DirectSum.lof_eq_of]
      rw [mulPowSum_single, coeffPow_of_mul_pow]) a
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, ← DirectSum.apply_eq_component]
    using h.symm

/-- Every class of `X × CPⁿ` of degree `2 d` is a sum of Leray–Hirsch images, hence of the form
`∑ᵢ pr₁^* aᵢ · (pr₂^* c)ⁱ`. -/
private theorem of_mem_range_mulPowSum {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (d : ℕ)
    (z : (X ⊗ TopCat.of (ComplexProjectiveSpace n)).singularCohomology
      (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) (2 * d)) :
    DirectSum.of _ d z ∈ LinearMap.range (mulPowSum X c) := by
  obtain ⟨t, rfl⟩ := (lerayHirschPowEquiv X hc (2 * d)).surjective z
  induction t using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | of idx x =>
    rcases idx with ⟨⟨⟨p, q⟩, hpq⟩, ⟨i, hi⟩⟩
    dsimp only at hi
    subst hi
    obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j := ⟨d - i, by omega⟩
    have h : j + i = d := by omega
    refine ⟨Pi.single i (DirectSum.of _ j x), ?_⟩
    rw [mulPowSum_single, of_mul_pow_eq_of_lerayHirschPow X c i h, lerayHirschPowEquiv_apply,
      lofPow, DirectSum.lof_eq_of]
  | add t t' ht ht' => rw [map_add, map_add]; exact Submodule.add_mem _ ht ht'

/-- **The even cohomology ring of `X × CPⁿ` is free over that of `X`**: for a class `c` spanning
`H²(CPⁿ; K)`, every element of `⨁ i, H²ⁱ(X × CPⁿ; K)` is uniquely `∑ᵢ pr₁^* aᵢ · (pr₂^* c)ⁱ` with
`aᵢ ∈ ⨁ i, H²ⁱ(X; K)`, for `i ≤ n`. -/
theorem bijective_sum_evenSingularCohomologyAlgHom_fst_mul_pow {c : H K n 1}
    (hc : Submodule.span K {c} = ⊤) :
    Function.Bijective fun a : Fin (n + 1) → Hev X ↦
      ∑ i, TopCat.evenSingularCohomologyAlgHom (fst X (TopCat.of (ComplexProjectiveSpace n)))
          (a i) *
        TopCat.evenSingularCohomologyAlgHom (snd X (TopCat.of (ComplexProjectiveSpace n)))
          (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) ^ (i : ℕ) := by
  simp_rw [← mulPowSum_apply X c]
  refine ⟨fun a b hab ↦ funext fun i ↦ DirectSum.ext fun j ↦ ?_, fun y ↦ ?_⟩
  · rw [← coeffPow_mulPowSum X hc a i j, ← coeffPow_mulPowSum X hc b i j]
    exact congrArg (fun y ↦ coeffPow X hc i j (y (j + i))) hab
  · refine LinearMap.mem_range.1 ?_
    induction y using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of d z => exact of_mem_range_mulPowSum X hc d z
    | add y y' hy hy' => exact Submodule.add_mem _ hy hy'

/-- **Products with different powers of a generator of `H²(CPⁿ; K)` are independent.** Let `c` span
`H²(CPⁿ; K)`, and let `d i ≤ n` be distinct exponents and `q i` degrees with `q i + 2 d i = m`, for
`i` in a finite type. Then a class `∑ᵢ pr₁^* aᵢ ⌣ pr₂^* c^(d i)` of `Hᵐ(X × CPⁿ; K)`, with
`aᵢ ∈ H^(q i)(X; K)`, determines all the `aᵢ`. -/
theorem injective_sum_singularCup_fst_singularCohomologyPow {c : H K n 1}
    (hc : Submodule.span K {c} = ⊤) {ι : Type*} [Fintype ι] {d q : ι → ℕ} {m : ℕ}
    (hd : Function.Injective d) (hdn : ∀ i, d i ≤ n) (hq : ∀ i, q i + 2 * d i = m) :
    Function.Injective fun a : ∀ i, X.singularCohomology (𝟙_ (ModuleCat K)) K
        (𝟙_ (ModuleCat K)) (q i) ↦
      ∑ i, (X ⊗ TopCat.of (ComplexProjectiveSpace n)).singularCup K (λ_ _).inv (λ_ _).hom
        (q i) (2 * d i) m (hq i)
        (TopCat.singularCohomologyMap (fst X (TopCat.of (ComplexProjectiveSpace n))) (q i) (a i))
        (TopCat.singularCohomologyMap (snd X (TopCat.of (ComplexProjectiveSpace n))) (2 * d i)
          (TopCat.singularCohomologyPow c (d i) (mul_comm _ _))) := by
  classical
  -- The index of the summand of `c^(d i)` in the source of the Leray–Hirsch map.
  let f (i : ι) : Σ pq : {pq : ℕ × ℕ // pq.fst + pq.snd = m},
      {j : Fin (n + 1) // 2 * (j : ℕ) = pq.val.fst} :=
    ⟨⟨(2 * d i, q i), (add_comm _ _).trans (hq i)⟩, ⟨⟨d i, Nat.lt_succ_of_le (hdn i)⟩, rfl⟩⟩
  have hf : Function.Injective f := fun i j h ↦ hd (congrArg (fun t ↦ (t.snd.val : ℕ)) h)
  have hterm (a : ∀ i, X.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) (q i)) :
      ∑ i, (X ⊗ TopCat.of (ComplexProjectiveSpace n)).singularCup K (λ_ _).inv (λ_ _).hom
        (q i) (2 * d i) m (hq i)
        (TopCat.singularCohomologyMap (fst X (TopCat.of (ComplexProjectiveSpace n))) (q i) (a i))
        (TopCat.singularCohomologyMap (snd X (TopCat.of (ComplexProjectiveSpace n))) (2 * d i)
          (TopCat.singularCohomologyPow c (d i) (mul_comm _ _))) =
      lerayHirschPowEquiv X hc m (∑ i, DirectSum.lof K _ (fun j ↦ X.singularCohomology
        (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) j.fst.val.snd) (f i) (a i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Eq.trans ?_ (TopCat.lerayHirschProdEquiv_apply ..).symm
    rw [TopCat.lerayHirsch_lof, powFamily_mk c ⟨d i, Nat.lt_succ_of_le (hdn i)⟩,
      TopCat.singularCohomologyPow_eq_of_one_pow_apply]
  intro a b hab
  simp only [hterm] at hab
  funext i
  have h := congrArg (DirectSum.component K _ _ (f i)) ((lerayHirschPowEquiv X hc m).injective hab)
  simp only [map_sum, DirectSum.component.of] at h
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h
  · simpa using h
  all_goals simp +contextual [hf.eq_iff]

/-- **A product with `CPⁿ` has no odd cohomology if the other factor has none**: if
`H^q(X; K) = 0` for every odd `q`, then `H^q(X × CPⁿ; K) = 0` for every odd `q`. By the Leray–Hirsch
theorem a class of odd degree on `X × CPⁿ` is a sum of products of classes of odd degree on `X`
with powers of a generator of `H²(CPⁿ; K)`. -/
theorem isZero_singularCohomology_prod_of_odd
    (hX : ∀ q, Odd q → IsZero (X.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) q))
    {q : ℕ} (hq : Odd q) :
    IsZero ((X ⊗ TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat K)) K
      (𝟙_ (ModuleCat K)) q) := by
  obtain ⟨c, hc⟩ := exists_span_singleton_eq_top (K := K) (n := n) 1
  have hsurj := (lerayHirschPowEquiv X hc q).surjective
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun z z' ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hsurj z
  obtain ⟨t', rfl⟩ := hsurj z'
  -- Every summand `H^{q - 2 i}(X; K)` of the source has odd degree, so vanishes.
  congr 1
  refine DFinsupp.ext fun ⟨⟨⟨p, q'⟩, h⟩, ⟨i, hi⟩⟩ ↦ ?_
  have hq' : Odd q' := by
    dsimp only at h hi
    obtain ⟨k, hk⟩ := hq
    exact ⟨k - i, by omega⟩
  exact (ModuleCat.isZero_iff_subsingleton.1 (hX q' hq')).elim _ _

end TauCeti.ComplexProjectiveSpace
