/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic
public import TauCeti.Topology.CWComplex.Classical.Countable
import TauCeti.Topology.Coherent
import TauCeti.Topology.Separation.Quotient

/-!
# The James reduced product of a CW complex with countably many cells is a topological monoid

The multiplication of the James reduced product `J X` is continuous on the compactly generated
product `k(J X × J X)` (`TauCeti.JamesReducedProduct.continuous_mul_compactlyGenerated`), so `J X`
is a topological monoid as soon as the product topology of `J X × J X` is compactly generated.
This file shows that it is when `X` is a Hausdorff `k_ω`-space: the union of an increasing sequence
of compact subsets `A n` carrying the topology coherent with them. A Hausdorff CW complex with
countably many cells is such a space (`TauCeti.exists_isCoherentWith_monotone_isCompact`), so its
James reduced product is a topological monoid (`TauCeti.JamesReducedProduct.continuousMul`).

The proof shows that `J X` is in turn the union of an increasing sequence of compact Hausdorff
subspaces carrying its topology. The product of two such spaces carries the topology coherent with
the products of the pieces (`Topology.IsCoherentWith.prod`), which are compact Hausdorff, so it is
compactly generated (`Topology.IsCoherentWith.uCompactlyGeneratedSpace`). Hausdorffness of `J X`
itself is not needed.

* Two words have the same reduced word when their first letters agree and so do the reduced words
  of the rest, or when one of them begins with the basepoint and deleting it leaves the same
  reduced word (`TauCeti.JamesReducedProduct.mk_cons_eq_mk_cons_iff`). By induction on the lengths,
  for Hausdorff `X` the pairs of words with the same reduced word form a closed subset of
  `Xᵐ × Xⁿ` (`TauCeti.JamesReducedProduct.isClosed_setOf_mk_eq_mk`).
* So the reduced words of a compact set `C` of words form a closed subset of `J X`
  (`TauCeti.JamesReducedProduct.isClosed_image_mk`): the families of words from compact Hausdorff
  spaces that land in it are cut out by projecting a closed set along `C`. The same holds for the
  closed subsets of `C`, so `C` maps onto its image by a closed map, which identifies the image
  with the quotient of `C` by a closed relation; hence the image is compact Hausdorff
  (`TauCeti.JamesReducedProduct.isCompact_image_mk`,
  `TauCeti.JamesReducedProduct.t2Space_image_mk`).
* A continuous family of words over a compact Hausdorff space has its letters in a compact subset
  of `X`, hence in some `A N`. So `J X` carries the topology coherent with the reduced words of
  length at most `n` with letters in `A n`
  (`TauCeti.JamesReducedProduct.isCoherentWith_image_mk`), compact Hausdorff subspaces which
  increase and cover `J X`.

## Main results

* `TauCeti.JamesReducedProduct.isClosed_setOf_mk_eq_mk`: for Hausdorff `X`, having the same
  reduced word is a closed relation on words.
* `TauCeti.JamesReducedProduct.isClosed_image_mk`, `TauCeti.JamesReducedProduct.t2Space_image_mk`:
  for Hausdorff `X`, the reduced words of a compact set of words form a closed Hausdorff subspace of
  `J X`.
* `TauCeti.JamesReducedProduct.isCoherentWith_image_mk`: if a `T₁` space `X` carries the topology
  coherent with an increasing sequence of subsets `A n` covering it, then `J X` carries the topology
  coherent with the sets of reduced words of length at most `n` with letters in `A n`.
* `TauCeti.JamesReducedProduct.continuousMul_of_isCoherentWith`: the James reduced product of a
  Hausdorff `k_ω`-space is a topological monoid.
* `TauCeti.JamesReducedProduct.continuousMul`: the James reduced product of a Hausdorff CW complex
  with countably many cells is a topological monoid. No cell structure on `J X` is needed, and the
  basepoint need not be a `0`-cell.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C, and Appendix,
  Theorem A.6.
-/

public section

noncomputable section

universe u

open Set Topology

namespace TauCeti

namespace JamesReducedProduct

variable {X : Type u} {x₀ : X}

/-- A word of length at most `n` whose letters lie in a set `s` containing the basepoint has the
reduced word of a word of length `n` with letters in `s`. -/
private theorem mk_mem_image_pi {s : Set X} (hs : x₀ ∈ s) {m n : ℕ} (hmn : m ≤ n) {v : Fin m → X}
    (hv : ∀ i, v i ∈ s) : (mk v : JamesReducedProduct X x₀) ∈ mk '' univ.pi fun _ : Fin n => s := by
  obtain ⟨u, hu⟩ := exists_mk_eq_of_length_le (x₀ := x₀) ((length_mk_le v).trans hmn)
  refine ⟨u, fun i _ => ?_, hu⟩
  by_cases hi : u i = x₀
  · exact hi ▸ hs
  · -- A letter of `u` other than the basepoint is a letter of the reduced word of `v`.
    obtain ⟨j, hj⟩ := (mem_toList_freeMonoidEquiv_mk v ⟨u i, hi⟩).1
      (hu ▸ (mem_toList_freeMonoidEquiv_mk u ⟨u i, hi⟩).2 ⟨i, rfl⟩)
    rw [show u i = v j from hj.symm]
    exact hv j

variable [TopologicalSpace X]

/-! ### Closedness of the identifications -/

section T2Space

variable [T2Space X]

/-- For a Hausdorff space `X`, the pairs of words with the same reduced word form a closed subset of
`Xᵐ × Xⁿ`. -/
theorem isClosed_setOf_mk_eq_mk (m n : ℕ) :
    IsClosed {p : (Fin m → X) × (Fin n → X) | (mk p.1 : JamesReducedProduct X x₀) = mk p.2} := by
  induction m generalizing n with
  | zero =>
    simp only [mk_fin_zero, eq_comm (a := (1 : JamesReducedProduct X x₀)), mk_eq_one_iff,
      ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  | succ m ihm =>
    induction n with
    | zero =>
      simp only [mk_fin_zero, mk_eq_one_iff, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    | succ n ihn =>
      -- Split off the first letters, by `mk_cons_eq_mk_cons_iff`.
      have h : {p : (Fin (m + 1) → X) × (Fin (n + 1) → X) |
            (mk p.1 : JamesReducedProduct X x₀) = mk p.2} =
          {p | p.1 0 = x₀} ∩ (fun p => (Fin.tail p.1, p.2)) ⁻¹'
              {q | (mk q.1 : JamesReducedProduct X x₀) = mk q.2} ∪
            ({p | p.2 0 = x₀} ∩ (fun p => (p.1, Fin.tail p.2)) ⁻¹'
                {q | (mk q.1 : JamesReducedProduct X x₀) = mk q.2} ∪
              {p | p.1 0 = p.2 0} ∩ (fun p => (Fin.tail p.1, Fin.tail p.2)) ⁻¹'
                {q | (mk q.1 : JamesReducedProduct X x₀) = mk q.2}) := by
        ext ⟨u, v⟩
        induction u using Fin.consCases
        induction v using Fin.consCases
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, Fin.tail_cons,
          Fin.cons_zero]
        exact mk_cons_eq_mk_cons_iff
      rw [h]
      exact ((isClosed_eq (by fun_prop) continuous_const).inter
        ((ihm _).preimage (by fun_prop))).union
          (((isClosed_eq (by fun_prop) continuous_const).inter (ihn.preimage (by fun_prop))).union
            ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((ihm _).preimage (by fun_prop))))

/-- For a Hausdorff space `X`, the reduced words of a compact set of words form a closed subset of
`J X`. -/
theorem isClosed_image_mk {n : ℕ} {C : Set (Fin n → X)} (hC : IsCompact C) :
    IsClosed (mk '' C : Set (JamesReducedProduct X x₀)) := by
  have := isCompact_iff_compactSpace.1 hC
  refine isClosed_iff.2 fun m S g => ?_
  -- The parameters whose reduced word lies in the image are the projection to `S` of the closed
  -- set of pairs `(t, c)` with the same reduced word, along the compact space `C`.
  have h : (fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' (mk '' C) =
      Prod.fst '' {p : S × C | (mk (g p.1) : JamesReducedProduct X x₀) = mk p.2.val} := by
    ext t
    simp [eq_comm, Subtype.exists]
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_setOf_mk_eq_mk m n).preimage
    (g.continuous.prodMap continuous_subtypeVal))

/-- For a Hausdorff space `X`, the reduced words of a compact set of words form a compact subset of
`J X`. Hausdorffness makes the compact set `C` compactly generated, so that its reduced words depend
continuously on its points (`TauCeti.JamesReducedProduct.continuous_mk`): the topology of `J X` is
final for the compactly generated powers `k(Xⁿ)`, not for the powers `Xⁿ`. -/
theorem isCompact_image_mk {n : ℕ} {C : Set (Fin n → X)} (hC : IsCompact C) :
    IsCompact (mk '' C : Set (JamesReducedProduct X x₀)) := by
  have := isCompact_iff_compactSpace.1 hC
  rw [image_eq_range]
  exact isCompact_range (continuous_mk continuous_subtypeVal)

/-- For a Hausdorff space `X`, the reduced words of a compact set `C` of words form a Hausdorff
subspace of `J X`: the quotient of `C` by the closed relation of having the same reduced word. -/
theorem t2Space_image_mk {n : ℕ} {C : Set (Fin n → X)} (hC : IsCompact C) :
    T2Space (mk '' C : Set (JamesReducedProduct X x₀)) := by
  have := isCompact_iff_compactSpace.1 hC
  let φ : C(C, (mk '' C : Set (JamesReducedProduct X x₀))) :=
    ⟨fun c => ⟨mk c.val, mem_image_of_mem _ c.property⟩,
      (continuous_mk continuous_subtypeVal).subtype_mk _⟩
  -- `φ` is a closed map, by `isClosed_image_mk` for the closed, hence compact, subsets of `C`.
  have hφ : IsQuotientMap φ := by
    refine IsClosedMap.isQuotientMap (fun F hF => ?_) φ.continuous ?_
    · have hF' : φ '' F =
          Subtype.val ⁻¹' (mk '' (Subtype.val '' F) : Set (JamesReducedProduct X x₀)) := by
        ext ⟨_, c, hc, rfl⟩
        simp [φ, Subtype.ext_iff]
      rw [hF']
      exact (isClosed_image_mk (hF.isCompact.image continuous_subtypeVal)).preimage
        continuous_subtypeVal
    · rintro ⟨_, c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  have hker : {p : C × C | Setoid.ker φ p.1 p.2} =
      Prod.map Subtype.val Subtype.val ⁻¹' {p | (mk p.1 : JamesReducedProduct X x₀) = mk p.2} := by
    ext
    simp [φ, Setoid.ker_def, Subtype.ext_iff]
  have : T2Space (Quotient (Setoid.ker φ)) := Setoid.t2Space_quotient_of_isClosed _ <| by
    rw [hker]
    exact (isClosed_setOf_mk_eq_mk n n).preimage
      (continuous_subtypeVal.prodMap continuous_subtypeVal)
  exact hφ.homeomorph.t2Space

end T2Space

/-! ### `k_ω`-spaces -/

variable {A : ℕ → Set X}

/-- **The topology of the James reduced product of a `k_ω`-space.** If a `T₁` space `X` is the
union of an increasing sequence of subsets `A n` and carries the topology coherent with them, then
`J X` carries the topology coherent with the sets of reduced words of length at most `n` with
letters in `A n`. These sets increase and cover `J X`, and they are compact Hausdorff when `X` is
Hausdorff and the `A n` are compact (`TauCeti.JamesReducedProduct.isCompact_image_mk`,
`TauCeti.JamesReducedProduct.t2Space_image_mk`). -/
theorem isCoherentWith_image_mk [T1Space X] (hA : Monotone A) (hAc : IsCoherentWith (range A))
    (hAX : ⋃ n, A n = univ) :
    IsCoherentWith (range fun n =>
      (mk '' univ.pi fun _ : Fin n => insert x₀ (A n) : Set (JamesReducedProduct X x₀))) := by
  refine .of_isClosed fun s hs => isClosed_iff.2 fun m S g => ?_
  -- The letters of the family `g` form a compact set, which lies in some `A N`.
  obtain ⟨N, hN⟩ := hAc.exists_subset_of_isCompact hA hAX
    (isCompact_iUnion fun i => isCompact_range ((continuous_apply i).comp g.continuous))
  have hmem (t : S) : (mk (g t) : JamesReducedProduct X x₀) ∈
      mk '' univ.pi fun _ : Fin (max N m) => insert x₀ (A (max N m)) :=
    mk_mem_image_pi (mem_insert _ _) (le_max_right N m) fun i =>
      mem_insert_of_mem _ (hA (le_max_left N m) (hN (mem_iUnion.2 ⟨i, mem_range_self t⟩)))
  exact (hs _ (mem_range_self (max N m))).preimage ((continuous_mk g.continuous).subtype_mk hmem)

/-- **The James reduced product of a Hausdorff `k_ω`-space is a topological monoid.** If a
Hausdorff space `X` is the union of a sequence of compact subsets `A n` and carries the topology
coherent with them, then the multiplication of `J X` is continuous for the product topology of
`J X × J X`. -/
theorem continuousMul_of_isCoherentWith [T2Space X] (hAc : IsCoherentWith (range A))
    (hAX : ⋃ n, A n = univ) (hAK : ∀ n, IsCompact (A n)) :
    ContinuousMul (JamesReducedProduct X x₀) := by
  -- The finite unions of the `A n` are compact, increase, cover `X` and carry its topology.
  wlog hA : Monotone A generalizing A
  · exact this (A := accumulate A)
      (hAc.enlarge (forall_mem_range.2 fun n => ⟨_, mem_range_self n, subset_accumulate⟩))
      (iUnion_accumulate.trans hAX) (isCompact_accumulate hAK) monotone_accumulate
  -- The reduced words of length at most `n` with letters in `A n` form compact Hausdorff subspaces
  -- `K n` which increase, cover `J X` and carry its topology, so `J X × J X` carries the topology
  -- coherent with the compact Hausdorff `K n ×ˢ K n` and is compactly generated.
  let K (n : ℕ) : Set (JamesReducedProduct X x₀) := mk '' univ.pi fun _ : Fin n => insert x₀ (A n)
  have hKc (n : ℕ) : IsCompact (univ.pi fun _ : Fin n => insert x₀ (A n)) :=
    isCompact_univ_pi fun _ => (hAK n).insert x₀
  have hK : Monotone K := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨v, hv, rfl⟩
    exact mk_mem_image_pi (mem_insert _ _) n.le_succ fun i =>
      insert_subset_insert (hA n.le_succ) (hv i (mem_univ i))
  have hKX : ⋃ n, K n = univ := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨m, v, rfl⟩ := exists_mk_eq w
    obtain ⟨N, hN⟩ := hAc.exists_subset_of_isCompact hA hAX (finite_range v).isCompact
    exact mem_iUnion.2 ⟨max N m, mk_mem_image_pi (mem_insert _ _) (le_max_right N m) fun i =>
      mem_insert_of_mem _ (hA (le_max_left N m) (hN (mem_range_self i)))⟩
  have hKc' := isCoherentWith_image_mk hA hAc hAX (x₀ := x₀)
  have hKK (n : ℕ) : IsCompact (K n) := isCompact_image_mk (hKc n)
  have (n : ℕ) : T2Space (K n) := t2Space_image_mk (hKc n)
  have hKL (n : ℕ) : LocallyCompactSpace (K n) :=
    have := isCompact_iff_compactSpace.1 (hKK n)
    inferInstance
  have : CompactlyGeneratedSpace (JamesReducedProduct X x₀ × JamesReducedProduct X x₀) :=
    (hKc'.prod hK hKX hKL hK hKc' hKX hKL).uCompactlyGeneratedSpace fun n =>
      have := isCompact_iff_compactSpace.1 ((hKK n).prod (hKK n))
      have := (Homeomorph.Set.prod (K n) (K n)).symm.t2Space
      inferInstance
  exact continuousMul_of_uCompactlyGeneratedSpace_prod

/-- **The James reduced product of a Hausdorff CW complex with countably many cells is a
topological monoid**: its multiplication is continuous for the product topology of `J X × J X`. -/
instance continuousMul [T2Space X] [CWComplex (univ : Set X)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set X) n)] :
    ContinuousMul (JamesReducedProduct X x₀) :=
  have ⟨_, _, hAc, hAX, hAK⟩ := exists_isCoherentWith_monotone_isCompact (X := X)
  continuousMul_of_isCoherentWith hAc hAX hAK

end JamesReducedProduct

end TauCeti
