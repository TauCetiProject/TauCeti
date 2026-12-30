/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage
public import TauCeti.ModelTheory.OMinimal.FirstOrder
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.OMinimal
import TauCeti.ModelTheory.OMinimal.Connected
import TauCeti.ModelTheory.OMinimal.OneVariable
import TauCeti.ModelTheory.OMinimal.Semialgebraic
import TauCeti.Topology.Order.Frontier

/-!
# O-minimal expansions of the real field

A first-order structure on `ℝ` in a language `L` is an *o-minimal expansion of the real field*
(`FirstOrder.Language.IsOMinimalExpansion L`) when the strict order, addition, and multiplication
are definable with real parameters and every definable subset of `ℝ` has finite topological
frontier.

Over `ℝ`, having finite frontier is equivalent to being a finite union of points and open intervals
with endpoints in `ℝ ∪ {-∞}` and `ℝ ∪ {+∞}` (`TauCeti.finite_frontier_iff_exists_finset_Ioo`).
Consequently `IsOMinimalExpansion` agrees with the interval formulation
(`FirstOrder.Language.isOMinimalExpansion_iff_exists_finset_Ioo`), produces an
`OMinimalStructure ℝ` with the same definable sets, functions, and maps
(`FirstOrder.Language.IsOMinimalExpansion.toOMinimalStructure`), and forces every semialgebraic
set (equivalently, every set definable in the ordered field `ℝ`) to be `L`-definable
(`FirstOrder.Language.IsOMinimalExpansion.definable_of_isSemialgebraic`,
`FirstOrder.Language.IsOMinimalExpansion.definable_of_definable_orderedRing`).

The predicate is preserved by passing to a reduct in which `+` and `*` remain definable (the
strict order is then definable as well: `FirstOrder.Language.IsOMinimalExpansion.reduct`), and is
unchanged by adjoining constant symbols interpreted in `ℝ`
(`FirstOrder.Language.isOMinimalExpansion_withConstants_iff`). Concrete witnesses are the field `ℝ`
and the ordered field `ℝ`; every countable definable subset of `ℝ` is finite
(`FirstOrder.Language.IsOMinimalExpansion.finite_of_countable`), so any expansion defining `ℤ` or
`ℚ` fails o-minimality, and the empty language fails because it does not define the order.

## Main definitions

* `FirstOrder.Language.IsOMinimalExpansion`: predicate stating that an `L`-structure on `ℝ` is an
  o-minimal expansion of the real field.
* `FirstOrder.Language.IsOMinimalExpansion.toOMinimalStructure`: the associated
  `OMinimalStructure ℝ`.

## Main results

* `FirstOrder.Language.isOMinimalExpansion_def`: defining equation of `IsOMinimalExpansion`.
* `FirstOrder.Language.isOMinimalExpansion_iff_exists_finset_Ioo`: equivalence with the finite
  union of points and open intervals formulation.
* `FirstOrder.Language.IsOMinimalExpansion.definable_toOMinimalStructure_iff`,
  `FirstOrder.Language.IsOMinimalExpansion.definableFunOn_univ_toOMinimalStructure_iff`,
  `FirstOrder.Language.IsOMinimalExpansion.definableMapOn_univ_toOMinimalStructure_iff`:
  identification of definable sets, functions, and maps with those of `toOMinimalStructure`.
* `FirstOrder.Language.IsOMinimalExpansion.definable_of_isSemialgebraic`,
  `FirstOrder.Language.IsOMinimalExpansion.definable_of_definable_orderedRing`: every
  semialgebraic set in any coordinate type `σ → ℝ` is definable in every o-minimal expansion of
  `ℝ`.
* `FirstOrder.Language.IsOMinimalExpansion.reduct`: preservation under reducts defining `+` and
  `*`.
* `FirstOrder.Language.IsOMinimalExpansion.finite_of_countable`: every countable definable subset
  of `ℝ` is finite.
* `FirstOrder.Language.IsOMinimalExpansion.definable_connectedComponentIn`,
  `FirstOrder.Language.IsOMinimalExpansion.finite_image_connectedComponentIn`,
  `FirstOrder.Language.IsOMinimalExpansion.finite_connectedComponents`,
  `FirstOrder.Language.IsOMinimalExpansion.exists_ncard_image_connectedComponentIn_fiber_le`,
  `FirstOrder.Language.IsOMinimalExpansion.exists_natCard_connectedComponents_fiber_le`:
  connected components and uniform fibre bounds for o-minimal expansions of `ℝ`.
* `FirstOrder.Language.isOMinimalExpansion_withConstants_iff`: invariance under adding real
  constants.
* `TauCeti.isOMinimalExpansion_ring`, `TauCeti.isOMinimalExpansion_ring_sum_order`: the real field
  and ordered real field are o-minimal expansions.
* `Set.Definable.not_isOMinimalExpansion_of_definable_int`,
  `Set.Definable.not_isOMinimalExpansion_of_definable_rat`,
  `FirstOrder.Language.Structure.not_isOMinimalExpansion_empty`: non-examples.

## References

L. van den Dries and C. Miller, *Geometric categories and o-minimal structures*, Duke Math. J. 84
(1996), 497–540, §2.
-/

public section

open FirstOrder FirstOrder.Language Set TauCeti
open scoped Topology

namespace FirstOrder.Language

/-- An expansion of the real ordered field up to definability: order, addition and multiplication
are definable, and every definable unary set has finite topological boundary (Mathlib `frontier`,
closure minus interior). All real parameters are allowed. -/
def IsOMinimalExpansion (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  (Set.univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1} ∧
  (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2} ∧
  (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2} ∧
  ∀ s : Set (Fin 1 → ℝ), (Set.univ : Set ℝ).Definable L s →
    (frontier {x : ℝ | (fun _ : Fin 1 => x) ∈ s}).Finite

/-- Characterization of `IsOMinimalExpansion` by its four defining conditions. -/
theorem isOMinimalExpansion_def (L : FirstOrder.Language) [L.Structure ℝ] :
    L.IsOMinimalExpansion ↔
      (Set.univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1} ∧
      (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2} ∧
      (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2} ∧
      ∀ s : Set (Fin 1 → ℝ), (Set.univ : Set ℝ).Definable L s →
        (frontier {x : ℝ | (fun _ : Fin 1 => x) ∈ s}).Finite :=
  Iff.rfl

namespace IsOMinimalExpansion

variable {L : FirstOrder.Language} [L.Structure ℝ]

/-- The strict order is definable in an o-minimal expansion of `ℝ`. -/
theorem definable_lt (hL : L.IsOMinimalExpansion) :
    (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1} := hL.1

/-- The graph of addition is definable in an o-minimal expansion of `ℝ`. -/
theorem definable_add (hL : L.IsOMinimalExpansion) :
    (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2} := hL.2.1

/-- The graph of multiplication is definable in an o-minimal expansion of `ℝ`. -/
theorem definable_mul (hL : L.IsOMinimalExpansion) :
    (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2} := hL.2.2.1

/-- Every definable unary subset of `ℝ` has finite frontier. -/
theorem finite_frontier (hL : L.IsOMinimalExpansion) {s : Set (Fin 1 → ℝ)}
    (hs : (univ : Set ℝ).Definable L s) :
    (frontier {x : ℝ | (fun _ : Fin 1 => x) ∈ s}).Finite := hL.2.2.2 s hs

/-- Every definable subset of `Fin 1 → ℝ` is a finite union of points and open intervals with
endpoints in `ℝ ∪ {-∞}` and `ℝ ∪ {+∞}`. -/
theorem exists_finset_Ioo_of_definable (hL : L.IsOMinimalExpansion) {s : Set (Fin 1 → ℝ)}
    (hs : (univ : Set ℝ).Definable L s) :
    ∃ (F : Finset ℝ) (J : Finset (WithBot ℝ × WithTop ℝ)),
      s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot ℝ) ∧ (x 0 : WithTop ℝ) < p.2} := by
  obtain ⟨F, J, hFJ⟩ := finite_frontier_iff_exists_finset_Ioo.1 (hL.finite_frontier hs)
  refine ⟨F, J, ?_⟩
  ext x
  have h := Set.ext_iff.1 hFJ (x 0)
  have hx : (fun _ : Fin 1 => x 0) = x := funext (Fin.forall_fin_one.2 rfl)
  simpa only [mem_ofPred_eq, hx] using h

/-- The `OMinimalStructure ℝ` whose definable sets are the sets definable with real parameters in
the o-minimal expansion `L`. -/
noncomputable def toOMinimalStructure (hL : L.IsOMinimalExpansion) : OMinimalStructure ℝ :=
  OMinimalStructure.ofFirstOrder L hL.definable_lt fun _ => hL.exists_finset_Ioo_of_definable

/-- The definable sets of `hL.toOMinimalStructure` are precisely the sets definable in `L` with
real parameters. -/
@[simp]
theorem definable_toOMinimalStructure_iff (hL : L.IsOMinimalExpansion) {n : ℕ}
    {s : Set (Fin n → ℝ)} :
    hL.toOMinimalStructure.Definable n s ↔ (univ : Set ℝ).Definable L s :=
  OMinimalStructure.definable_ofFirstOrder_iff

/-- The functions `ℝᵐ → ℝ` definable in `hL.toOMinimalStructure` are precisely those definable in
`L` with real parameters. -/
@[simp]
theorem definableFunOn_univ_toOMinimalStructure_iff (hL : L.IsOMinimalExpansion) {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} :
    hL.toOMinimalStructure.DefinableFunOn f univ ↔ (univ : Set ℝ).DefinableFun L f :=
  OMinimalStructure.definableFunOn_univ_ofFirstOrder_iff

/-- The maps `ℝᵐ → ℝᵏ` definable in `hL.toOMinimalStructure` are precisely those definable in `L`
with real parameters. -/
@[simp]
theorem definableMapOn_univ_toOMinimalStructure_iff (hL : L.IsOMinimalExpansion) {m k : ℕ}
    {f : (Fin m → ℝ) → Fin k → ℝ} :
    hL.toOMinimalStructure.DefinableMapOn f univ ↔ (univ : Set ℝ).DefinableMap L f :=
  OMinimalStructure.definableMapOn_univ_ofFirstOrder_iff

/-- The graph of addition `{x | x 2 = x 0 + x 1}` is definable in `hL.toOMinimalStructure`. -/
theorem definable_add_toOMinimalStructure (hL : L.IsOMinimalExpansion) :
    hL.toOMinimalStructure.Definable 3 {x | x 2 = x 0 + x 1} := by
  rw [definable_toOMinimalStructure_iff]
  convert hL.definable_add using 1
  ext x
  exact eq_comm

/-- The graph of multiplication `{x | x 2 = x 0 * x 1}` is definable in
`hL.toOMinimalStructure`. -/
theorem definable_mul_toOMinimalStructure (hL : L.IsOMinimalExpansion) :
    hL.toOMinimalStructure.Definable 3 {x | x 2 = x 0 * x 1} := by
  rw [definable_toOMinimalStructure_iff]
  convert hL.definable_mul using 1
  ext x
  exact eq_comm

/-- Every semialgebraic subset of `σ → ℝ` is definable in any o-minimal expansion of `ℝ`. -/
theorem definable_of_isSemialgebraic (hL : L.IsOMinimalExpansion) {σ : Type*}
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    (univ : Set ℝ).Definable L s := by
  obtain ⟨N, a, T, hT, hTa⟩ :=
    (hs.preimage_comp (Sum.inl : σ → σ ⊕ Fin 0)).exists_sumElim_mem_iff
  let e : Fin N ⊕ Fin 0 ≃ Fin N := Equiv.sumEmpty (Fin N) (Fin 0)
  have hdef : (univ : Set ℝ).Definable L ((fun x : Fin N → ℝ => x ∘ e) ⁻¹' T) :=
    hL.definable_toOMinimalStructure_iff.1 <|
      hL.toOMinimalStructure.definable_of_isSemialgebraic
        hL.definable_add_toOMinimalStructure hL.definable_mul_toOMinimalStructure
        (hT.preimage_comp e)
  have hpre : (fun v : σ → ℝ => v ∘ a) ⁻¹' ((fun x : Fin N → ℝ => x ∘ e) ⁻¹' T) = s := by
    ext v
    have hv : (v ∘ a) ∘ e = Sum.elim (v ∘ a) Fin.elim0 := by
      ext (i | j)
      · rfl
      · exact j.elim0
    have hcomp : Sum.elim v Fin.elim0 ∘ Sum.inl = v := by ext i; rfl
    simpa only [mem_preimage, hv, hcomp] using (hTa v Fin.elim0).symm
  rw [← hpre]
  exact hdef.preimage_comp a

/-- Every subset of `σ → ℝ` definable with real parameters in the ordered field `ℝ` is definable in
any o-minimal expansion of `ℝ`. -/
theorem definable_of_definable_orderedRing (hL : L.IsOMinimalExpansion) {σ : Type*}
    {s : Set (σ → ℝ)}
    (hs : letI := FirstOrder.Ring.compatibleRingOfRing ℝ
      letI := Language.orderStructure ℝ
      (univ : Set ℝ).Definable (Language.ring.sum Language.order) s) :
    (univ : Set ℝ).Definable L s :=
  hL.definable_of_isSemialgebraic (isSemialgebraic_iff_definable_real.2 hs)

/-- A reduct of an o-minimal expansion of `ℝ` in which `+` and `*` remain definable with real
parameters is again an o-minimal expansion of `ℝ`; the strict order is then definable as
`x 0 < x 1 ↔ ¬ ∃ z w, z * z = w ∧ x 1 + w = x 0`. -/
theorem reduct (hL : L.IsOMinimalExpansion) {L' : FirstOrder.Language} [L'.Structure ℝ]
    (φ : L' →ᴸ L) [φ.IsExpansionOn ℝ]
    (hadd : (univ : Set ℝ).Definable L' {x : Fin 3 → ℝ | x 0 + x 1 = x 2})
    (hmul : (univ : Set ℝ).Definable L' {x : Fin 3 → ℝ | x 0 * x 1 = x 2}) :
    L'.IsOMinimalExpansion := by
  have hlt : (univ : Set ℝ).Definable L' {x : Fin 2 → ℝ | x 0 < x 1} := by
    let g₁ : Fin 3 → Fin 2 ⊕ Fin 2 := ![Sum.inr 0, Sum.inr 0, Sum.inr 1]
    let g₂ : Fin 3 → Fin 2 ⊕ Fin 2 := ![Sum.inl 1, Sum.inr 1, Sum.inl 0]
    have h := ((hmul.preimage_comp g₁).inter (hadd.preimage_comp g₂)).exists_of_finite
    convert h.compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, Function.comp_def,
      g₁, g₂, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro hlt ⟨u, hmul', hadd'⟩
      have h0 : 0 ≤ u 1 := hmul' ▸ mul_self_nonneg (u 0)
      linarith
    · intro hne
      by_contra hnot
      have hsub : 0 ≤ x 0 - x 1 := sub_nonneg.2 (not_lt.1 hnot)
      obtain ⟨z, hz⟩ := IsRealClosed.nonneg_iff_isSquare.1 hsub
      exact hne ⟨![z, x 0 - x 1], hz.symm, add_sub_cancel _ _⟩
  exact ⟨hlt, hadd, hmul, fun _ hs => hL.finite_frontier (hs.map_expansion φ)⟩

/-- Every countable unary subset of `ℝ` definable in an o-minimal expansion of `ℝ` is finite. -/
theorem finite_of_countable (hL : L.IsOMinimalExpansion) {A : Set ℝ}
    (hA : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ A}) (hAc : A.Countable) : A.Finite :=
  (hL.definable_toOMinimalStructure_iff.2 hA).finite_of_interior_eq_empty
    (interior_eq_empty_iff_dense_compl.2 (hAc.dense_compl ℝ))

/-- Every connected component of a definable subset of `ℝⁿ` is definable. -/
theorem definable_connectedComponentIn (hL : L.IsOMinimalExpansion) {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : (univ : Set ℝ).Definable L A) (x : Fin n → ℝ) :
    (univ : Set ℝ).Definable L (connectedComponentIn A x) :=
  hL.definable_toOMinimalStructure_iff.1 <|
    (hL.definable_toOMinimalStructure_iff.2 hA).connectedComponentIn x

/-- A definable subset of `ℝⁿ` has only finitely many distinct connected components. -/
theorem finite_image_connectedComponentIn (hL : L.IsOMinimalExpansion) {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    (connectedComponentIn A '' A).Finite :=
  (hL.definable_toOMinimalStructure_iff.2 hA).finite_image_connectedComponentIn

/-- A definable subset of `ℝⁿ` has finitely many connected components. -/
theorem finite_connectedComponents (hL : L.IsOMinimalExpansion) {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    Finite (ConnectedComponents A) :=
  (hL.definable_toOMinimalStructure_iff.2 hA).finite_connectedComponents

/-- **Uniform component bound for fibres** in an o-minimal expansion of `ℝ`. -/
theorem exists_ncard_image_connectedComponentIn_fiber_le (hL : L.IsOMinimalExpansion) {m n : ℕ}
    {A : Set (Fin (m + n) → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    ∃ N : ℕ, ∀ x : Fin m → ℝ,
      (connectedComponentIn {y : Fin n → ℝ | Fin.append x y ∈ A} ''
        {y : Fin n → ℝ | Fin.append x y ∈ A}).ncard ≤ N :=
  (hL.definable_toOMinimalStructure_iff.2 hA).exists_ncard_image_connectedComponentIn_fiber_le

/-- **Uniform component bound for fibres** in an o-minimal expansion of `ℝ`, stated with
`Nat.card (ConnectedComponents _)`. -/
theorem exists_natCard_connectedComponents_fiber_le (hL : L.IsOMinimalExpansion) {m n : ℕ}
    {A : Set (Fin (m + n) → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    ∃ N : ℕ, ∀ x : Fin m → ℝ,
      Nat.card (ConnectedComponents {y : Fin n → ℝ | Fin.append x y ∈ A}) ≤ N :=
  (hL.definable_toOMinimalStructure_iff.2 hA).exists_natCard_connectedComponents_fiber_le

end IsOMinimalExpansion

/-- A first-order structure on `ℝ` is an o-minimal expansion of the real field if and only if `<`,
`+`, and `*` are definable with real parameters and every definable subset of `Fin 1 → ℝ` is a
finite union of points and open intervals with endpoints in `ℝ ∪ {-∞}` and `ℝ ∪ {+∞}`. -/
theorem isOMinimalExpansion_iff_exists_finset_Ioo (L : FirstOrder.Language) [L.Structure ℝ] :
    L.IsOMinimalExpansion ↔
      (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1} ∧
      (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2} ∧
      (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2} ∧
      ∀ s : Set (Fin 1 → ℝ), (univ : Set ℝ).Definable L s →
        ∃ (F : Finset ℝ) (J : Finset (WithBot ℝ × WithTop ℝ)),
          s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot ℝ) ∧ (x 0 : WithTop ℝ) < p.2} := by
  refine ⟨fun hL => ⟨hL.1, hL.2.1, hL.2.2.1, fun _ => hL.exists_finset_Ioo_of_definable⟩, ?_⟩
  rintro ⟨hlt, hadd, hmul, hone⟩
  refine ⟨hlt, hadd, hmul, fun s hs => ?_⟩
  obtain ⟨F, J, hFJ⟩ := hone s hs
  have heq : {x : ℝ | (fun _ : Fin 1 => x) ∈ s} =
      {x : ℝ | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < p.2} := by
    ext x
    simpa using Set.ext_iff.1 hFJ (fun _ : Fin 1 => x)
  rw [heq]
  exact F.finite_frontier_setOf_mem_or_exists_lt_lt J

/-- Adding constant symbols interpreted in `ℝ` preserves `IsOMinimalExpansion`. -/
@[simp]
theorem isOMinimalExpansion_withConstants_iff (L : FirstOrder.Language) [L.Structure ℝ]
    {γ : Type*} [L[[γ]].Structure ℝ] [(L.lhomWithConstants γ).IsExpansionOn ℝ] :
    L[[γ]].IsOMinimalExpansion ↔ L.IsOMinimalExpansion := by
  simp only [IsOMinimalExpansion, definable_withConstants_univ_iff]

end FirstOrder.Language

namespace TauCeti

/-- The real field `(ℝ, +, -, *, 0, 1)` is an o-minimal expansion of itself. -/
theorem isOMinimalExpansion_ring :
    letI := FirstOrder.Ring.compatibleRingOfRing ℝ
    Language.ring.IsOMinimalExpansion :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  (isOMinimalExpansion_iff_exists_finset_Ioo Language.ring).2
    ⟨by convert (isSemialgebraic_eval_lt (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)
          (MvPolynomial.X 1)).definable_ring using 1; ext x; simp,
     by convert (isSemialgebraic_eval_eq (MvPolynomial.X 0 + MvPolynomial.X 1 :
          MvPolynomial (Fin 3) ℝ) (MvPolynomial.X 2)).definable_ring using 1; ext x; simp,
     by convert (isSemialgebraic_eval_eq (MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 3) ℝ) (MvPolynomial.X 2)).definable_ring using 1; ext x; simp,
     fun _ hs => isSemialgebraic_fin_one_iff.1 (isSemialgebraic_iff_definable_ring.2 hs)⟩

/-- The real ordered field `(ℝ, +, -, *, 0, 1, ≤)` is an o-minimal expansion of itself. -/
theorem isOMinimalExpansion_ring_sum_order :
    letI := FirstOrder.Ring.compatibleRingOfRing ℝ
    letI := Language.orderStructure ℝ
    (Language.ring.sum Language.order).IsOMinimalExpansion := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  let := Language.orderStructure ℝ
  have h := isOMinimalExpansion_ring
  simp only [isOMinimalExpansion_def, definable_ring_iff_definable] at h ⊢
  exact h

end TauCeti

/-- No o-minimal expansion of `ℝ` defines the set of integers `ℤ ⊆ ℝ`. -/
theorem _root_.Set.Definable.not_isOMinimalExpansion_of_definable_int
    {L : FirstOrder.Language} [L.Structure ℝ]
    (hZ : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)}) :
    ¬ L.IsOMinimalExpansion :=
  fun hL => infinite_range_of_injective Int.cast_injective
    (hL.finite_of_countable hZ (countable_range _))

/-- No o-minimal expansion of `ℝ` defines the set of rationals `ℚ ⊆ ℝ`. -/
theorem _root_.Set.Definable.not_isOMinimalExpansion_of_definable_rat
    {L : FirstOrder.Language} [L.Structure ℝ]
    (hQ : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℚ → ℝ)}) :
    ¬ L.IsOMinimalExpansion :=
  fun hL => infinite_range_of_injective Rat.cast_injective
    (hL.finite_of_countable hQ (countable_range _))

/-- The empty language on `ℝ` is not an o-minimal expansion of the real field, because the strict
order is not definable with parameters. -/
theorem _root_.FirstOrder.Language.Structure.not_isOMinimalExpansion_empty
    (s : Language.empty.Structure ℝ) :
    ¬ @Language.IsOMinimalExpansion Language.empty s :=
  fun hL => @Set.not_definable_lt_empty ℝ _ _ s univ hL.definable_lt
