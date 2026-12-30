/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Basic
import TauCeti.ModelTheory.OMinimal.Cell.Connected
import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Existence
import TauCeti.Topology.Connected.FiniteComponents

/-!
# Connected components of definable sets

Let `S` be an o-minimal structure on a conditionally complete densely ordered linear order `R`
without endpoints, equipped with the order topology. Since every cell of `S` is connected
(`TauCeti.OMinimalStructure.IsCell.isConnected`), every definable set `A ⊆ Rⁿ` has finitely many
connected components, each definable and a union of the cells it contains from any cell
decomposition partitioning `A`
(`TauCeti.OMinimalStructure.IsCellDecomposition.connectedComponentIn_eq_sUnion`,
`TauCeti.OMinimalStructure.Definable.connectedComponentIn`,
`TauCeti.OMinimalStructure.Definable.finite_image_connectedComponentIn`,
`TauCeti.OMinimalStructure.Definable.finite_connectedComponents`).

Applying a cell decomposition after permuting coordinates gives a uniform bound on the number of
connected components of the fibres of a definable family `A ⊆ Rᵐ⁺ⁿ`
(`TauCeti.OMinimalStructure.Definable.exists_ncard_image_connectedComponentIn_fiber_le`,
`TauCeti.OMinimalStructure.Definable.exists_natCard_connectedComponents_fiber_le`).

## References

* L. van den Dries and C. Miller, *Geometric categories and o-minimal structures*, Duke Math. J. 84
  (1996), 497–540, §§4.3, 4.4.
* L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
  Note Series 248, Cambridge University Press, 1998, Chapter 3.
-/

public section

open Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [ConditionallyCompleteLinearOrder R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] [TopologicalSpace R] [OrderTopology R]
  {S : OMinimalStructure R} {m n : ℕ}

/-- In a cell decomposition partitioning a set `A`, every connected component of `A` is the union
of the cells it contains. -/
theorem IsCellDecomposition.connectedComponentIn_eq_sUnion {𝒟 : Set (Set (Fin n → R))}
    (h𝒟 : S.IsCellDecomposition n 𝒟) {A : Set (Fin n → R)}
    (hA : ∀ C ∈ 𝒟, C ⊆ A ∨ Disjoint C A) (x : Fin n → R) :
    connectedComponentIn A x = ⋃₀ {C ∈ 𝒟 | C ⊆ connectedComponentIn A x} := by
  have hcover : ⋃₀ {C ∈ 𝒟 | C ⊆ A} = A ∩ univ := by
    rw [inter_univ]
    exact h𝒟.sUnion_sep_subset hA
  have h := connectedComponentIn_inter_eq_sUnion
    (fun C hC => by obtain ⟨_, hd⟩ := h𝒟.exists_isCell hC.1; exact hd.isConnected.isPreconnected)
    hcover x
  rw [inter_univ] at h
  refine h.trans (congrArg sUnion (Set.ext fun C =>
    ⟨fun hC => ⟨hC.1.1, hC.2⟩,
      fun hC => ⟨⟨hC.1, hC.2.trans (connectedComponentIn_subset A x)⟩, hC.2⟩⟩))

/-- Every connected component of a definable set is definable. -/
theorem Definable.connectedComponentIn {A : Set (Fin n → R)} (hA : S.Definable n A)
    (x : Fin n → R) : S.Definable n (_root_.connectedComponentIn A x) := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA
  rw [h𝒟.connectedComponentIn_eq_sUnion (fun C hC => hsub C hC ()) x, sUnion_eq_biUnion]
  exact Definable.biUnion (h𝒟.finite.subset (sep_subset _ _)) fun C hC => h𝒟.definable hC.1

/-- A definable set has only finitely many distinct connected components. -/
theorem Definable.finite_image_connectedComponentIn {A : Set (Fin n → R)} (hA : S.Definable n A) :
    (_root_.connectedComponentIn A '' A).Finite := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA
  have hcover : ⋃₀ {C ∈ 𝒟 | C ⊆ A} = A := h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()
  rw [← hcover]
  exact (h𝒟.finite.subset (sep_subset _ _)).image_connectedComponentIn_sUnion
    (fun C hC => let ⟨_, hd⟩ := h𝒟.exists_isCell hC.1; hd.isConnected.isPreconnected)
    (hcover ▸ Subset.rfl)

/-- A definable set has finitely many connected components, as a `Finite` instance. -/
theorem Definable.finite_connectedComponents {A : Set (Fin n → R)} (hA : S.Definable n A) :
    Finite (ConnectedComponents A) :=
  finite_connectedComponents_iff_finite_image_connectedComponentIn.2
    hA.finite_image_connectedComponentIn

/-- **Uniform component bound for fibres.** For every definable family `A ⊆ Rᵐ⁺ⁿ`, there is a
natural number `N` such that every fibre `{y ∈ Rⁿ | Fin.append x y ∈ A}` has at most `N` distinct
connected components. -/
theorem Definable.exists_ncard_image_connectedComponentIn_fiber_le {A : Set (Fin (m + n) → R)}
    (hA : S.Definable (m + n) A) :
    ∃ N : ℕ, ∀ x : Fin m → R,
      (_root_.connectedComponentIn {y : Fin n → R | Fin.append x y ∈ A} ''
        {y : Fin n → R | Fin.append x y ∈ A}).ncard ≤ N := by
  obtain ⟨𝒟, 𝒞, -, h𝒞fin, hcover, h𝒞⟩ := hA.exists_isCellDecomposition_fiber
  refine ⟨𝒞.ncard, fun x => ?_⟩
  let fiberOf : Set (Fin (m + n) → R) → Set (Fin n → R) := fun C => {y | Fin.append x y ∈ C}
  have hfcover : ⋃₀ (fiberOf '' 𝒞) = {y | Fin.append x y ∈ A} := by
    rw [sUnion_image]
    ext y
    simp only [mem_iUnion, exists_prop, fiberOf, mem_ofPred_eq, ← hcover, mem_sUnion]
  have hfconn : ∀ t ∈ fiberOf '' 𝒞, IsPreconnected t := by
    rintro _ ⟨C, hC, rfl⟩
    rcases (fiberOf C).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
    · rw [hemp]; exact isPreconnected_empty
    · obtain ⟨-, -, _, _, _, -, -, hc⟩ := h𝒞 C hC
      have hx : x ∈ (fun z => z ∘ Fin.castAdd n) '' C :=
        ⟨Fin.append x y, hy, by ext i; simp⟩
      exact (hc x hx).isConnected.isPreconnected
  rw [← hfcover]
  exact ((h𝒞fin.image fiberOf).ncard_image_connectedComponentIn_sUnion_le hfconn
    Subset.rfl).trans (ncard_image_le h𝒞fin)

/-- **Uniform component bound for fibres**, stated with `Nat.card (ConnectedComponents _)`. -/
theorem Definable.exists_natCard_connectedComponents_fiber_le {A : Set (Fin (m + n) → R)}
    (hA : S.Definable (m + n) A) :
    ∃ N : ℕ, ∀ x : Fin m → R,
      Nat.card (ConnectedComponents {y : Fin n → R | Fin.append x y ∈ A}) ≤ N := by
  obtain ⟨N, hN⟩ := hA.exists_ncard_image_connectedComponentIn_fiber_le
  refine ⟨N, fun x => ?_⟩
  let s := {y : Fin n → R | Fin.append x y ∈ A}
  have hrange : range (ConnectedComponents.carrierIn (s := s)) =
      _root_.connectedComponentIn s '' s := by
    rw [← (ConnectedComponents.surjective_coe (X := s)).range_comp ConnectedComponents.carrierIn,
      image_eq_range]
    simp [Function.comp_def]
  rw [← Set.ncard_range_of_injective ConnectedComponents.carrierIn_injective, hrange]
  exact hN x

end TauCeti.OMinimalStructure
