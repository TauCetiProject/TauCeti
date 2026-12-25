/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Collapsed
public import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked.Link
import TauCeti.Data.Set.Function
import TauCeti.KnotTheory.Grid.XHomotopy.Grading

/-!
# The collapsed bigrading of simply blocked grid homology of a link

For a grid diagram `G` presenting an `ℓ`-component link, the unblocked grid complex `GC⁻` carries
the (`O`-Maslov, collapsed Alexander) bigrading
`TauCeti.GridDiagram.collapsedBigradedChainMinusGrading`, with collapsed Alexander grading
`(M_O - M_X) / 2 - (n - ℓ) / 2`, for any number of components. The chains blocked for a set `S` of
columns form a homogeneous submodule
(`TauCeti.GridDiagram.isHomogeneous_blockedChains_collapsedBigradedChainMinusGrading`), so the
partially blocked grid homology `G.partiallyBlockedHomology S` inherits the bigrading
(`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyGrading`). When `S` contains exactly
one column of each link component this is simply blocked grid homology `G-hat` of the link, and
with this bigrading it is the bigraded vector space of Ozsváth--Stipsicz--Szabó, Definition 8.2.7.

* **Independence of the blocked markings, bigraded.** Changing the blocked column of a component
  to another column of the same component along a homotopy of bidegree `(-1, -1)` between their
  variables, such as the `X`-marking homotopies, preserves the bigrading
  (`TauCeti.GridDiagram.isHomogeneous_partiallyBlockedHomologyEquivOfHomotopy`). Hence any two
  choices of one column on each component give isomorphic bigraded homologies
  (`TauCeti.GridDiagram.exists_isHomogeneous_linearEquiv_partiallyBlockedHomology_of_bijOn`,
  Proposition 8.2.9), with pieces of equal dimension in every bidegree.
* **Blocking one more column, bigraded.** Blocking a further column `t` on the component of a
  blocked column splits the bidegree-`g` piece as the bidegree-`g` piece plus the
  bidegree-`(g + (1, 1))` piece before
  (`TauCeti.GridDiagram.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert`): the
  graded form of the doubling behind `GH~ ≅ G-hat ⊗ W ^ (n - ℓ)`.
* **Fully blocked homology.** Blocking every column gives `GH~`
  (`TauCeti.GridDiagram.partiallyBlockedHomologyUnivEquiv`), which this file grades by transport
  along that identification (`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyGrading`).

For a diagram with an odd number of components, `Homology/PartiallyBlocked/Bigraded.lean` compares
this bigrading with the knot-normalized one.

## Main definitions

* `TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyGrading`: the
  (`O`-Maslov, collapsed Alexander) grading of partially blocked grid homology.
* `TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyGrading`: the
  (`O`-Maslov, collapsed Alexander) grading of fully blocked grid homology `GH~`.

## Main results

* `TauCeti.GridDiagram.mem_collapsedBigradedPartiallyBlockedHomologyGrading_piece_iff`: a class is
  homogeneous of bidegree `g` exactly when it is the class of a chain of bidegree `g`.
* `TauCeti.GridDiagram.isHomogeneous_partiallyBlockedHomologyEquivOfHomotopy`: the change of one
  blocked column along a homotopy of bidegree `(-1, -1)` has degree zero.
* `TauCeti.GridDiagram.exists_isHomogeneous_linearEquiv_partiallyBlockedHomology_of_bijOn` and
  `TauCeti.GridDiagram.finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq_of_bijOn`:
  bigraded simply blocked homology of a link does not depend on the blocked markings.
* `TauCeti.GridDiagram.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert`: the
  graded doubling when one more column of a blocked component is blocked.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2 (equation (8.2), Definition 8.2.7, Propositions 8.2.8 and
  8.2.9).
* C. Manolescu, P. Ozsváth, Z. Szabó, D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. 11 (2007), [arXiv:math/0610559](https://arxiv.org/abs/math/0610559), Section 2.
-/

public section

open MvPolynomial

namespace TauCeti.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

local notation "F" => ZMod 2

/-! ### Blocked chains form a homogeneous submodule -/

/-- The chains blocked for a set of columns form a homogeneous submodule of `GC⁻` for the
collapsed bigrading: a monomial involves a blocked variable whatever its bidegree. -/
theorem isHomogeneous_blockedChains_collapsedBigradedChainMinusGrading (R : Type*) [CommRing R]
    (S : Finset (Fin n)) :
    DirectSum.SetLike.IsHomogeneous (G.collapsedBigradedChainMinusGrading R).piece
      (blockedChains R S) := by
  rw [collapsedBigradedChainMinusGrading_eq_monomialDegreeGrading]
  exact isHomogeneous_blockedChains_monomialDegreeGrading R G.collapsedMonomialBidegree S

/-! ### The collapsed bigrading of partially blocked homology -/

/-- Over `𝔽₂`, the unblocked differential, viewed as an `𝔽₂`-linear map, has collapsed bidegree
`(-1, 0)`. -/
private theorem isHomogeneous_restrictScalars_unblockedDifferential :
    LinearMap.IsHomogeneous ((G.unblockedDifferential F).restrictScalars F)
      (G.collapsedBigradedChainMinusGrading F).piece
      (G.collapsedBigradedChainMinusGrading F).piece (-(1, 0)) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hc =>
    (G.isHomogeneous_unblockedDifferential_collapsedBigradedChainMinusGrading F).map_mem hc

private theorem isHomogeneous_restrictScalars_blockedChains (S : Finset (Fin n)) :
    DirectSum.SetLike.IsHomogeneous (G.collapsedBigradedChainMinusGrading F).piece
      ((blockedChains F S).restrictScalars F) :=
  fun g _ hc => G.isHomogeneous_blockedChains_collapsedBigradedChainMinusGrading F S g hc

/-- The internal (`O`-Maslov, collapsed Alexander) grading of the partially blocked grid homology
of the columns `S`, for a grid diagram with any number of link components: its bidegree-`g` piece
consists of the classes of the chains of `GC⁻` of collapsed bidegree `g` whose boundaries are
blocked. -/
noncomputable def collapsedBigradedPartiallyBlockedHomologyGrading (S : Finset (Fin n)) :
    InternalGrading F (G.partiallyBlockedHomology S) (ℤ × ℤ) :=
  (G.collapsedBigradedChainMinusGrading F).quotientHomology
    G.isHomogeneous_restrictScalars_unblockedDifferential
    (G.restrictScalars_unblockedDifferential_comp_self_eq_zero F)
    (G.blockedChains_le_comap_unblockedDifferential S)
    (G.isHomogeneous_restrictScalars_blockedChains S)

/-- A class of partially blocked homology is homogeneous of collapsed bidegree `g` exactly when it
is the class of a chain of collapsed bidegree `g` whose boundary is blocked. -/
theorem mem_collapsedBigradedPartiallyBlockedHomologyGrading_piece_iff {S : Finset (Fin n)}
    {g : ℤ × ℤ} {y : G.partiallyBlockedHomology S} :
    y ∈ (G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g ↔
      ∃ c ∈ G.collapsedBigradedChainMinusPiece F g,
        ∃ hc : G.unblockedDifferential F c ∈ blockedChains F S,
          Submodule.Quotient.mk
            ⟨Submodule.Quotient.mk c, (Submodule.mk_mem_ker_mapQ_iff c).mpr hc⟩ = y := by
  rw [collapsedBigradedPartiallyBlockedHomologyGrading,
    InternalGrading.mem_quotientHomology_piece_iff, collapsedBigradedChainMinusGrading_piece]
  simp only [LinearMap.quotientHomologyClass_def]
  -- The `𝔽₂`-linear restrictions of the differential and of the blocked chains have the same
  -- values and members as the polynomial-linear originals.
  rfl

/-- **Blocking one more column of a blocked component, bigraded.** If the column `i` is blocked,
`t` is not, and `t` and `i` lie on the same link component, then the collapsed bidegree-`g` piece
of the partially blocked homology after blocking `t` has the rank of the bidegree-`g` piece plus
that of the bidegree-`(g + (1, 1))` piece before. The second copy is the image of an `X`-marking
homotopy from `V_t` to `V_i`, of bidegree `(-1, -1)`. -/
theorem rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert {S : Finset (Fin n)}
    {i t : Fin n} (hti : G.componentPerm.SameCycle t i) (hi : i ∈ S) (ht : t ∉ S) (g : ℤ × ℤ) :
    Module.rank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading (insert t S)).piece g) =
      Module.rank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g) +
        Module.rank F
          ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece (g + (1, 1))) := by
  obtain ⟨m, rfl⟩ := hti.exists_nat_pow_eq
  have hH := G.unblockedDifferential_comp_componentPathXHomotopy_add_componentPathXHomotopy_comp F
    t m
  have e := (G.collapsedBigradedChainMinusGrading F).quotientHomologyProdPieceEquiv
    (h := (G.componentPathXHomotopy F t m).restrictScalars F)
    (v := DistribSMul.toLinearMap F (GridChainMinus F n)
      (MvPolynomial.X t : MvPolynomial (Fin n) F))
    (s := -(1, 1)) G.isHomogeneous_restrictScalars_unblockedDifferential
    (G.restrictScalars_unblockedDifferential_comp_self_eq_zero F)
    (G.blockedChains_le_comap_unblockedDifferential S)
    (G.isHomogeneous_restrictScalars_blockedChains S)
    (G.blockedChains_le_comap_unblockedDifferential (insert t S))
    (G.isHomogeneous_restrictScalars_blockedChains (insert t S))
    (blockedChains_mono (Finset.subset_insert t S))
    (fun m => X_smul_mem_blockedChains (Finset.mem_insert_self t S) m)
    (fun _ hx => exists_sub_X_smul_mem_blockedChains hx)
    (fun _ hm => map_mem_blockedChains _ hm)
    (fun _ hm => mem_blockedChains_of_X_smul_mem ht hm)
    (fun c => by
      simp only [LinearMap.restrictScalars_apply, DistribSMul.toLinearMap_apply,
        Submodule.restrictScalars_mem]
      rw [G.unblockedDifferential_apply_add_apply_unblockedDifferential hH c, add_sub_cancel_left]
      exact X_smul_mem_blockedChains hi c)
    (LinearMap.isHomogeneous_def.2 fun _ _ hc => by
      rw [collapsedBigradedChainMinusGrading_piece] at hc ⊢
      simpa only [sub_eq_add_neg, LinearMap.restrictScalars_apply] using
        G.componentPathXHomotopy_mem_collapsedBigradedChainMinusPiece t m hc) g
  unfold collapsedBigradedPartiallyBlockedHomologyGrading
  rw [← e.rank_eq, rank_prod', sub_neg_eq_add]

/-! ### Changing one blocked column preserves the bigrading -/

section Homotopy

variable {S : Finset (Fin n)} {i j : Fin n}
  {H : GridChainMinus F n →ₗ[MvPolynomial (Fin n) F] GridChainMinus F n}

/-- Multiplication by the variable `V_k`, as an `𝔽₂`-linear map of `GC⁻`, has collapsed bidegree
`(-2, -1)`. -/
private theorem isHomogeneous_X_smul (k : Fin n) :
    LinearMap.IsHomogeneous
      (DistribSMul.toLinearMap F (GridChainMinus F n)
        (MvPolynomial.X k : MvPolynomial (Fin n) F))
      (G.collapsedBigradedChainMinusGrading F).piece
      (G.collapsedBigradedChainMinusGrading F).piece (-(2, 1)) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hc => by
    rw [collapsedBigradedChainMinusGrading_piece] at hc ⊢
    simpa only [sub_eq_add_neg, DistribSMul.toLinearMap_apply] using
      G.X_smul_mem_collapsedBigradedChainMinusPiece k hc

/-- If a chain `b` of collapsed bidegree `g` has boundary blocked for `S` and `i`, then
`V_i • a + ∂⁻ b` is blocked for `S` for some chain `a` of collapsed bidegree `g + (1, 1)`: take
the bidegree-`(g + (1, 1))` component of any `u` with `∂⁻ b - V_i • u` blocked for `S`. -/
private theorem exists_X_smul_add_unblockedDifferential_mem_blockedChains {g : ℤ × ℤ}
    {b : GridChainMinus F n} (hb : b ∈ G.collapsedBigradedChainMinusPiece F g)
    (hdb : G.unblockedDifferential F b ∈ blockedChains F (insert i S)) :
    ∃ a ∈ G.collapsedBigradedChainMinusPiece F (g + (1, 1)),
      (MvPolynomial.X i : MvPolynomial (Fin n) F) • a + G.unblockedDifferential F b ∈
        blockedChains F S := by
  obtain ⟨u, hu⟩ := exists_sub_X_smul_mem_blockedChains hdb
  have hdb' : G.unblockedDifferential F b ∈
      (G.collapsedBigradedChainMinusGrading F).piece (g - (1, 0)) := by
    rw [collapsedBigradedChainMinusGrading_piece]
    exact G.unblockedDifferential_mem_collapsedBigradedChainMinusPiece hb
  have hg : g + (1, 1) + -(2, 1) = g - (1, 0) := by
    ext <;> simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_sub, Prod.snd_add, Prod.snd_neg,
      Prod.snd_sub] <;> omega
  have hV := (G.isHomogeneous_X_smul i).map_decompose (g + (1, 1)) u
  rw [hg] at hV
  simp only [DistribSMul.toLinearMap_apply] at hV
  -- Splitting `∂⁻ b = (∂⁻ b - V_i • u) + V_i • u` into bidegree-`(g - (1, 0))` components gives
  -- `∂⁻ b = w + V_i • a`, where `w` is blocked because the blocked chains form a homogeneous
  -- submodule.
  have hw := G.isHomogeneous_blockedChains_collapsedBigradedChainMinusGrading F S (g - (1, 0)) hu
  have hsplit := congrArg
    (fun c => (DirectSum.decompose (G.collapsedBigradedChainMinusGrading F).piece c (g - (1, 0)) :
      GridChainMinus F n))
    (sub_add_cancel (G.unblockedDifferential F b) ((MvPolynomial.X i : MvPolynomial (Fin n) F) • u))
  simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_same _ hdb', ← hV] at hsplit
  refine ⟨DirectSum.decompose (G.collapsedBigradedChainMinusGrading F).piece u (g + (1, 1)),
    (collapsedBigradedChainMinusGrading_piece G F _).le (SetLike.coe_mem _), ?_⟩
  rw [← hsplit]
  convert hw using 1
  rw [add_left_comm, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

variable (hi : i ∉ S) (hj : j ∉ S)
  (hH : G.unblockedDifferential F ∘ₗ H + H ∘ₗ G.unblockedDifferential F =
    (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial (Fin n) F) • LinearMap.id)

/-- **Changing one blocked column preserves the collapsed bigrading.** If the columns `i` and `j`
are not in `S` and `H` is a map of collapsed bidegree `(-1, -1)` on `GC⁻` with
`∂⁻ H + H ∂⁻ = V_i + V_j`, then the change of blocked column
`TauCeti.GridDiagram.partiallyBlockedHomologyEquivOfHomotopy` from the partially blocked homology
of `S` with `i` to that of `S` with `j` has degree zero. The component-path `X`-marking homotopies
are such maps when `i` and `j` lie on the same link component. -/
theorem isHomogeneous_partiallyBlockedHomologyEquivOfHomotopy
    (hHg : ∀ ⦃g : ℤ × ℤ⦄ ⦃c : GridChainMinus F n⦄, c ∈ G.collapsedBigradedChainMinusPiece F g →
      H c ∈ G.collapsedBigradedChainMinusPiece F (g - (1, 1))) :
    LinearMap.IsHomogeneous (G.partiallyBlockedHomologyEquivOfHomotopy hi hj hH).toLinearMap
      (G.collapsedBigradedPartiallyBlockedHomologyGrading (insert i S)).piece
      (G.collapsedBigradedPartiallyBlockedHomologyGrading (insert j S)).piece 0 :=
  InternalGrading.isHomogeneous_of_quotientHomologyClass _ _ _ _ _ fun g b hbg hdb => by
    rw [collapsedBigradedChainMinusGrading_piece] at hbg
    obtain ⟨a, ha, hab⟩ := G.exists_X_smul_add_unblockedDifferential_mem_blockedChains hbg hdb
    rw [add_zero, LinearEquiv.coe_toLinearMap, LinearMap.quotientHomologyClass_def,
      G.partiallyBlockedHomologyEquivOfHomotopy_mk hi hj hH hab]
    refine (G.mem_collapsedBigradedPartiallyBlockedHomologyGrading_piece_iff).2
      ⟨H a + b, add_mem ?_ hbg, G.unblockedDifferential_add_mem_blockedChains_insert hi hH hab,
        rfl⟩
    simpa only [add_sub_cancel_right] using hHg ha

end Homotopy

/-- Two columns `i` and `j` on the same link component, neither in `S`, give partially blocked
homologies of `S` with `i` and of `S` with `j` that are isomorphic by a degree-zero equivalence
for the collapsed bigradings: the change of blocked column along a component-path `X`-marking
homotopy. -/
theorem exists_isHomogeneous_linearEquiv_partiallyBlockedHomology_insert {S : Finset (Fin n)}
    {i j : Fin n} (hij : G.componentPerm.SameCycle i j) (hi : i ∉ S) (hj : j ∉ S) :
    ∃ e : G.partiallyBlockedHomology (insert i S) ≃ₗ[F] G.partiallyBlockedHomology (insert j S),
      LinearMap.IsHomogeneous e.toLinearMap
        (G.collapsedBigradedPartiallyBlockedHomologyGrading (insert i S)).piece
        (G.collapsedBigradedPartiallyBlockedHomologyGrading (insert j S)).piece 0 := by
  obtain ⟨m, rfl⟩ := hij.exists_nat_pow_eq
  have hH := G.unblockedDifferential_comp_componentPathXHomotopy_add_componentPathXHomotopy_comp F
    i m
  exact ⟨G.partiallyBlockedHomologyEquivOfHomotopy hi hj hH,
    G.isHomogeneous_partiallyBlockedHomologyEquivOfHomotopy hi hj hH fun _ _ hc =>
      G.componentPathXHomotopy_mem_collapsedBigradedChainMinusPiece i m hc⟩

/-- **Bigraded simply blocked homology of a link does not depend on the blocked markings.** Any
two sets `S` and `S'` containing exactly one column of each link component give partially blocked
homologies that are isomorphic by a degree-zero equivalence for the collapsed bigradings. -/
theorem exists_isHomogeneous_linearEquiv_partiallyBlockedHomology_of_bijOn
    {S S' : Finset (Fin n)} (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) :
    ∃ e : G.partiallyBlockedHomology S ≃ₗ[F] G.partiallyBlockedHomology S',
      LinearMap.IsHomogeneous e.toLinearMap
        (G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece
        (G.collapsedBigradedPartiallyBlockedHomologyGrading S').piece 0 := by
  classical
  -- Induct on the number of columns of `S` outside `S'`, exchanging one at a time for the column
  -- of `S'` on the same component.
  induction hk : (S \ S').card generalizing S with
  | zero =>
    have hsub : S ⊆ S' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    obtain rfl : S = S' := Finset.eq_of_subset_of_card_le hsub
      ((G.card_eq_componentCount_of_bijOn hS').trans (G.card_eq_componentCount_of_bijOn hS).symm).le
    exact ⟨LinearEquiv.refl F _, LinearMap.isHomogeneous_id _⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ : (S \ S').Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hiS, hiS'⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨j, hjS', hji⟩ := hS'.surjOn (Set.mem_univ (G.componentOfColumn i))
    have hjS : j ∉ S := fun hjS => hiS' (hS.injOn hjS hiS hji ▸ hjS')
    obtain ⟨T, hiT, rfl⟩ : ∃ T, i ∉ T ∧ insert i T = S :=
      ⟨S.erase i, Finset.notMem_erase i S, Finset.insert_erase hiS⟩
    have hjT : j ∉ T := fun h => hjS (Finset.mem_insert_of_mem h)
    obtain ⟨e₁, he₁⟩ := G.exists_isHomogeneous_linearEquiv_partiallyBlockedHomology_insert
      (G.componentOfColumn_eq_iff.mp hji.symm) hiT hjT
    -- Exchanging `i` for `j` keeps exactly one column on each component.
    have hT : Set.BijOn G.componentOfColumn (insert j T : Finset (Fin n)) Set.univ := by
      rw [Finset.coe_insert] at hS ⊢
      exact Set.BijOn.insert_exchange hS (by exact_mod_cast hiT) hji
    have hcard : (insert j T \ S').card = k := by
      rw [Finset.insert_sdiff_of_notMem _ hiS', Finset.card_insert_of_notMem
        (fun h => hiT (Finset.mem_sdiff.mp h).1)] at hk
      rw [Finset.insert_sdiff_of_mem _ hjS']
      omega
    obtain ⟨e₂, he₂⟩ := ih hT hcard
    exact ⟨e₁.trans e₂, by simpa using he₂.comp he₁⟩

/-- **The bigraded dimensions of simply blocked homology of a link do not depend on the blocked
markings.** For any two sets containing exactly one column of each link component, the
partially blocked homologies have pieces of the same dimension in every collapsed bidegree. -/
theorem finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq_of_bijOn
    {S S' : Finset (Fin n)} (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) (g : ℤ × ℤ) :
    Module.finrank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g) =
      Module.finrank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S').piece g) := by
  obtain ⟨e, he⟩ := G.exists_isHomogeneous_linearEquiv_partiallyBlockedHomology_of_bijOn hS hS'
  exact (he.pieceEquiv g).finrank_eq

/-! ### The collapsed bigrading of fully blocked homology -/

/-- The (`O`-Maslov, collapsed Alexander) grading of the fully blocked grid homology `GH~` of a
grid diagram with any number of link components, transported from the partially blocked homology
of every column (`TauCeti.GridDiagram.partiallyBlockedHomologyUnivEquiv`). For an odd number of
components it is the `(O-Maslov, Alexander)` grading shifted in the Alexander degree
(`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyGrading_piece_add_eq`). -/
noncomputable def collapsedBigradedFullyBlockedHomologyGrading :
    InternalGrading F G.fullyBlockedHomology (ℤ × ℤ) :=
  (G.collapsedBigradedPartiallyBlockedHomologyGrading Finset.univ).map
    G.partiallyBlockedHomologyUnivEquiv

/-- The bidegree-`g` piece of `GH~` is the image of the bidegree-`g` piece of the partially blocked
homology of every column. -/
@[simp]
theorem collapsedBigradedFullyBlockedHomologyGrading_piece (g : ℤ × ℤ) :
    G.collapsedBigradedFullyBlockedHomologyGrading.piece g =
      ((G.collapsedBigradedPartiallyBlockedHomologyGrading Finset.univ).piece g).map
        G.partiallyBlockedHomologyUnivEquiv.toLinearMap :=
  InternalGrading.map_piece _ _ _

/-- A class of `GH~` is homogeneous of collapsed bidegree `g` exactly when the corresponding class
of the partially blocked homology of every column is. -/
theorem mem_collapsedBigradedFullyBlockedHomologyGrading_piece_iff {g : ℤ × ℤ}
    {y : G.fullyBlockedHomology} :
    y ∈ G.collapsedBigradedFullyBlockedHomologyGrading.piece g ↔
      G.partiallyBlockedHomologyUnivEquiv.symm y ∈
        (G.collapsedBigradedPartiallyBlockedHomologyGrading Finset.univ).piece g :=
  InternalGrading.mem_map_piece_iff _ _ _ _

end TauCeti.GridDiagram
