/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked.Basic

/-!
# Simply blocked grid homology of a link

For a grid diagram `G` of size `n` presenting an `ℓ`-component link, simply blocked grid homology
`G-hat` blocks one `O`-marking on each component: it is the homology of the unblocked grid complex
`GC⁻` with the variables of a set `S` of columns set to zero, where `S` contains exactly one
column of each link component. In terms of partially blocked grid homology it is
`G.partiallyBlockedHomology S` for a set `S` on which `G.componentOfColumn` is a bijection onto
the components, `Set.BijOn G.componentOfColumn S Set.univ`. Such sets exist
(`exists_bijOn_componentOfColumn`), and each has `ℓ` columns
(`card_eq_componentCount_of_bijOn`). For a knot, `S` is a single column and this is the simply
blocked homology of `TauCeti.GridDiagram.IsKnot.simplyBlockedHomology`
(`TauCeti.GridDiagram.IsKnot.partiallyBlockedHomologySingletonEquiv`).

This file proves the basic properties of this homology.

* **The variables act by zero.** The variable `V_t` of any column is chain homotopic to the
  variable `V_i` of the blocked column `i` on its component, which vanishes on the blocked complex,
  so `V_t` acts by zero on homology (`quotientHomologyClass_X_smul_eq_zero`).
* **The dimension formula.** Fully blocked grid homology `GH~` has
  `dim GH~ = 2 ^ (n - ℓ) · dim G-hat`
  (`finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul`), the dimension count of the
  isomorphism `GH~ ≅ G-hat ⊗ W ^ (n - ℓ)` of Ozsváth--Stipsicz--Szabó, with `W`
  two-dimensional. In particular `G-hat` is finite-dimensional.
* **Independence of the blocked markings.** Changing the blocked column `i` of a component to
  another column `j` of the same component gives an explicit equivalence of the homologies, along
  a null-homotopy `H` of `V_i + V_j` (`partiallyBlockedHomologyEquivOfHomotopy`): it sends the
  class of `b`, for `V_i • a + ∂⁻ b` blocked for the other columns, to the class of `H a + b`.
  This is the comparison of the quotients of the complex blocked at the other columns by the
  homotopic injective chain maps `V_i` and `V_j`
  (`LinearMap.homologyEquivOfHomotopicInjective`). For any two choices of one column on each
  component the homologies have the same dimension and are isomorphic
  (`nonempty_linearEquiv_partiallyBlockedHomology_of_bijOn`).

The bigraded refinement, with the collapsed Alexander grading of a link, is not treated here.

## Main results

* `TauCeti.GridDiagram.quotientHomologyClass_X_smul_eq_zero`: the variables act by zero on the
  partially blocked homology of columns meeting every component.
* `TauCeti.GridDiagram.finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul`:
  `dim GH~ = 2 ^ (n - ℓ) · dim G-hat`.
* `TauCeti.GridDiagram.partiallyBlockedHomologyEquivOfHomotopy`,
  `TauCeti.GridDiagram.partiallyBlockedHomologyEquivOfHomotopy_mk` and
  `TauCeti.GridDiagram.partiallyBlockedHomologyEquivOfHomotopy_symm_mk`: the change of one blocked
  column along a homotopy, and its two directions on classes of chains.
* `TauCeti.GridDiagram.finrank_partiallyBlockedHomology_eq_of_bijOn` and
  `TauCeti.GridDiagram.nonempty_linearEquiv_partiallyBlockedHomology_of_bijOn`: independence of
  the choice of one column on each component.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2 (Definition 8.2.7 of simply blocked grid homology of a
  link, Propositions 8.2.8 and 8.2.9) and Section 4.6 (Lemma 4.6.9 and Proposition 4.6.15 for
  knots).
* C. Manolescu, P. Ozsváth, Z. Szabó, D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. 11 (2007), [arXiv:math/0610559](https://arxiv.org/abs/math/0610559), Section 2.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

local notation "F" => ZMod 2

/-! ### The variables act by zero -/

/-- **The variables act by zero on partially blocked homology.** If the column `t` lies on the
link component of a blocked column `i`, then multiplying a cycle by the variable `V_t` gives a
boundary: `V_t` is chain homotopic to `V_i`, which is zero on the blocked complex. -/
theorem quotientHomologyClass_X_smul_eq_zero {S : Finset (Fin n)} {i t : Fin n}
    (hti : G.componentPerm.SameCycle t i) (hi : i ∈ S) {c : GridChainMinus F n}
    (hc : G.unblockedDifferential F c ∈ blockedChains F S) :
    LinearMap.quotientHomologyClass (G.restrictScalars_unblockedDifferential_comp_self_eq_zero F)
        (G.blockedChains_le_comap_unblockedDifferential S) (MvPolynomial.X t • c)
        (G.unblockedDifferential_smul_mem_blockedChains _ hc) = 0 := by
  obtain ⟨m, rfl⟩ := hti.exists_nat_pow_eq
  have hH := G.unblockedDifferential_apply_add_apply_unblockedDifferential
    (G.unblockedDifferential_comp_componentPathXHomotopy_add_componentPathXHomotopy_comp F t m) c
  -- `V_t c = ∂⁻ (H c) + H (∂⁻ c) - V_i c`, and the last two terms are blocked.
  refine (LinearMap.quotientHomologyClass_eq_zero_iff _ _ _).mpr
    ⟨G.componentPathXHomotopy F t m c, ?_⟩
  rw [LinearMap.restrictScalars_apply, Submodule.restrictScalars_mem, eq_sub_of_add_eq hH]
  convert sub_mem (map_mem_blockedChains (G.componentPathXHomotopy F t m) hc)
    (X_smul_mem_blockedChains hi c) using 1
  abel

/-! ### The dimension formula -/

/-- **The dimension of fully blocked grid homology of a link.** For a grid of size `n` presenting
an `ℓ`-component link, and a set `S` containing exactly one column of each component, the fully
blocked grid homology `GH~` has `2 ^ (n - ℓ)` times the dimension of the simply blocked homology
`G.partiallyBlockedHomology S`. This is the dimension count of `GH~ ≅ G-hat ⊗ W ^ (n - ℓ)`. -/
theorem finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul {S : Finset (Fin n)}
    (hS : Set.BijOn G.componentOfColumn S Set.univ) :
    Module.finrank F G.fullyBlockedHomology =
      2 ^ (n - G.componentCount) * Module.finrank F (G.partiallyBlockedHomology S) := by
  rw [G.finrank_fullyBlockedHomology_eq_two_pow_mul (G.exists_mem_sameCycle_of_surjOn hS.surjOn),
    G.card_eq_componentCount_of_bijOn hS]

/-- **The dimension of simply blocked homology of a link does not depend on the blocked
markings.** Any two sets containing exactly one column of each link component give partially
blocked homologies of the same dimension. -/
theorem finrank_partiallyBlockedHomology_eq_of_bijOn {S S' : Finset (Fin n)}
    (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) :
    Module.finrank F (G.partiallyBlockedHomology S) =
      Module.finrank F (G.partiallyBlockedHomology S') := by
  have h := (G.finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul hS).symm.trans
    (G.finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul hS')
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h

/-- **Simply blocked homology of a link does not depend on the blocked markings.** Any two sets
containing exactly one column of each link component give isomorphic partially blocked
homologies. -/
theorem nonempty_linearEquiv_partiallyBlockedHomology_of_bijOn {S S' : Finset (Fin n)}
    (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) :
    Nonempty (G.partiallyBlockedHomology S ≃ₗ[F] G.partiallyBlockedHomology S') :=
  have := G.finite_partiallyBlockedHomology (G.exists_mem_sameCycle_of_surjOn hS.surjOn)
  have := G.finite_partiallyBlockedHomology (G.exists_mem_sameCycle_of_surjOn hS'.surjOn)
  ⟨LinearEquiv.ofFinrankEq _ _ (G.finrank_partiallyBlockedHomology_eq_of_bijOn hS hS')⟩

/-! ### Changing one blocked column along a homotopy -/

section Homotopy

variable {S : Finset (Fin n)} {i j : Fin n}
  {H : GridChainMinus F n →ₗ[MvPolynomial (Fin n) F] GridChainMinus F n}

/-- If `V_i • a + ∂⁻ b` is blocked for `S`, then the boundary of `b` is blocked for `S` and `i`. -/
theorem unblockedDifferential_mem_blockedChains_insert {a b : GridChainMinus F n}
    (hab : (MvPolynomial.X i : MvPolynomial (Fin n) F) • a + G.unblockedDifferential F b ∈
      blockedChains F S) :
    G.unblockedDifferential F b ∈ blockedChains F (insert i S) := by
  have hS := blockedChains_mono (R := F) (Finset.subset_insert i S)
  simpa using sub_mem (hS hab) (X_smul_mem_blockedChains (Finset.mem_insert_self i S) a)

variable (hi : i ∉ S) (hj : j ∉ S)
  (hH : G.unblockedDifferential F ∘ₗ H + H ∘ₗ G.unblockedDifferential F =
    (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial (Fin n) F) • LinearMap.id)

/-! The proofs below work in the complex blocked at `S`, the quotient of `GC⁻` by the chains
blocked for `S`, viewed over `𝔽₂`. Its maps are induced by maps of `GC⁻`, and the `*_mk` lemmas
compute them on classes of chains. They hold by `rfl`. `Submodule.mapQ_apply` cannot be used
instead: `rw` and `simp` reject these terms as not type-correct at instance transparency, since the
`𝔽₂`-module structure of `GC⁻` coming from `Submodule.restrictScalars` agrees with the one they
expect only after unfolding. -/

/-- Multiplication by the variable `V_k`, as an `𝔽₂`-linear map of the complex blocked at `S`. -/
private noncomputable def blockedXSmul (k : Fin n) :
    GridChainMinus F n ⧸ (blockedChains F S).restrictScalars F →ₗ[F]
      GridChainMinus F n ⧸ (blockedChains F S).restrictScalars F :=
  Submodule.mapQ _ _
    (DistribSMul.toLinearMap F (GridChainMinus F n) (MvPolynomial.X k : MvPolynomial (Fin n) F))
    fun _ hc => map_mem_blockedChains (DistribSMul.toLinearMap _ _ (MvPolynomial.X k)) hc

private theorem blockedXSmul_mk (k : Fin n) (c : GridChainMinus F n) :
    blockedXSmul (S := S) k (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ((MvPolynomial.X k : MvPolynomial (Fin n) F) • c) :=
  (rfl)

/-- The differential of the complex blocked at `S`, over `𝔽₂`. -/
private noncomputable def blockedDifferential (S : Finset (Fin n)) :
    GridChainMinus F n ⧸ (blockedChains F S).restrictScalars F →ₗ[F]
      GridChainMinus F n ⧸ (blockedChains F S).restrictScalars F :=
  Submodule.mapQ _ _ _ (G.blockedChains_le_comap_unblockedDifferential S)

private theorem blockedDifferential_mk (S : Finset (Fin n)) (c : GridChainMinus F n) :
    G.blockedDifferential S (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (G.unblockedDifferential F c) :=
  (rfl)

private theorem blockedDifferential_comp_self (S : Finset (Fin n)) :
    G.blockedDifferential S ∘ₗ G.blockedDifferential S = 0 :=
  LinearMap.mapQ_comp_mapQ_eq_zero _ (G.restrictScalars_unblockedDifferential_comp_self_eq_zero F)
    _ _

/-- The map induced by `H` on the complex blocked at `S`, over `𝔽₂`. -/
private noncomputable def blockedMap
    (H : GridChainMinus F n →ₗ[MvPolynomial (Fin n) F] GridChainMinus F n) :
    GridChainMinus F n ⧸ (blockedChains F S).restrictScalars F →ₗ[F]
      GridChainMinus F n ⧸ (blockedChains F S).restrictScalars F :=
  Submodule.mapQ _ _ (H.restrictScalars F) fun _ hc => map_mem_blockedChains H hc

private theorem blockedMap_mk
    (H : GridChainMinus F n →ₗ[MvPolynomial (Fin n) F] GridChainMinus F n)
    (c : GridChainMinus F n) :
    blockedMap (S := S) H (Submodule.Quotient.mk c) = Submodule.Quotient.mk (H c) :=
  (rfl)

/-- The quotient map from the complex blocked at `S` to the complex blocked at `S` and `k`. -/
private noncomputable def blockedInsertMap (k : Fin n) :
    GridChainMinus F n ⧸ (blockedChains F S).restrictScalars F →ₗ[F]
      GridChainMinus F n ⧸ (blockedChains F (insert k S)).restrictScalars F :=
  Submodule.mapQ _ _ LinearMap.id (blockedChains_mono (Finset.subset_insert k S))

private theorem blockedInsertMap_mk (k : Fin n) (c : GridChainMinus F n) :
    blockedInsertMap (S := S) k (Submodule.Quotient.mk c) = Submodule.Quotient.mk c :=
  (rfl)

private theorem blockedXSmul_comp (k : Fin n) :
    blockedXSmul k ∘ₗ G.blockedDifferential S = G.blockedDifferential S ∘ₗ blockedXSmul k :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, blockedXSmul_mk, blockedDifferential_mk,
      map_smul]

private theorem blockedXSmul_injective {k : Fin n} (hk : k ∉ S) :
    Function.Injective (blockedXSmul (S := S) k) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [blockedXSmul_mk, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem] at hx
  rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
  exact mem_blockedChains_of_X_smul_mem hk hx

private theorem blockedInsertMap_surjective (k : Fin n) :
    Function.Surjective (blockedInsertMap (S := S) k) := by
  intro x
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk c, blockedInsertMap_mk k c⟩

private theorem exact_blockedXSmul_blockedInsertMap (k : Fin n) :
    Function.Exact (blockedXSmul (S := S) k) (blockedInsertMap k) := by
  intro x
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [blockedInsertMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
  constructor
  · intro hc
    obtain ⟨u, hu⟩ := exists_sub_X_smul_mem_blockedChains hc
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    rw [blockedXSmul_mk, Submodule.Quotient.eq, Submodule.restrictScalars_mem, ← neg_sub]
    exact (blockedChains F S).neg_mem hu
  · rintro ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [blockedXSmul_mk, Submodule.Quotient.eq, Submodule.restrictScalars_mem] at hy
    rw [← sub_sub_cancel ((MvPolynomial.X k : MvPolynomial (Fin n) F) • u) c]
    exact sub_mem (X_smul_mem_blockedChains (Finset.mem_insert_self k S) u)
      (blockedChains_mono (Finset.subset_insert k S) hy)

private theorem blockedInsertMap_comp (k : Fin n) :
    blockedInsertMap k ∘ₗ G.blockedDifferential S =
      G.blockedDifferential (insert k S) ∘ₗ blockedInsertMap k :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, blockedInsertMap_mk,
      blockedDifferential_mk]

include hH in
private theorem blockedDifferential_homotopy :
    G.blockedDifferential S ∘ₗ blockedMap H + blockedMap H ∘ₗ G.blockedDifferential S =
      blockedXSmul i - blockedXSmul j := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, Submodule.mkQ_apply,
    blockedMap_mk, blockedDifferential_mk, blockedXSmul_mk, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_sub, G.unblockedDifferential_apply_add_apply_unblockedDifferential hH c,
    ← add_smul, ← sub_smul, CharTwo.sub_eq_add]

private theorem blockedXSmul_add_blockedDifferential_mk {k : Fin n} {a b : GridChainMinus F n}
    (hab : (MvPolynomial.X k : MvPolynomial (Fin n) F) • a + G.unblockedDifferential F b ∈
      blockedChains F S) :
    blockedXSmul k (Submodule.Quotient.mk a) + G.blockedDifferential S (Submodule.Quotient.mk b) =
      0 := by
  rw [blockedXSmul_mk, blockedDifferential_mk, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
  exact hab

include hi hH in
/-- If `V_i • a + ∂⁻ b` is blocked for `S`, with `i ∉ S`, and `H` is a null-homotopy of
`V_i + V_j`, then the boundary of `H a + b` is blocked for `S` and `j`. -/
theorem unblockedDifferential_add_mem_blockedChains_insert {a b : GridChainMinus F n}
    (hab : (MvPolynomial.X i : MvPolynomial (Fin n) F) • a + G.unblockedDifferential F b ∈
      blockedChains F S) :
    G.unblockedDifferential F (H a + b) ∈ blockedChains F (insert j S) :=
  (Submodule.mk_mem_ker_mapQ_iff (hN := G.blockedChains_le_comap_unblockedDifferential _) _).mp
    (LinearMap.map_add_mem_ker_of_homotopy (G.blockedDifferential_comp_self S)
      (G.blockedXSmul_comp i) (blockedXSmul_injective hi) (G.blockedDifferential_homotopy hH)
      (exact_blockedXSmul_blockedInsertMap j) (G.blockedInsertMap_comp j)
      (G.blockedXSmul_add_blockedDifferential_mk hab))

/-- **Changing one blocked column along a homotopy.** If the columns `i` and `j` are not in `S`
and `H` is a map on `GC⁻` with `∂⁻ H + H ∂⁻ = V_i + V_j`, then the partially blocked homologies
of `S` with `i` and of `S` with `j` are equivalent: both are quotients of the complex blocked at
`S` by the injective chain maps `V_i` and `V_j`, which `H` makes homotopic. Such an `H` exists
when `i` and `j` lie on the same link component (`componentPathXHomotopy`). -/
noncomputable def partiallyBlockedHomologyEquivOfHomotopy :
    G.partiallyBlockedHomology (insert i S) ≃ₗ[F] G.partiallyBlockedHomology (insert j S) :=
  LinearMap.homologyEquivOfHomotopicInjective (G.blockedDifferential_comp_self S)
    (G.blockedDifferential_comp_self S) (G.blockedDifferential_comp_self (insert i S))
    (G.blockedDifferential_comp_self (insert j S)) (G.blockedXSmul_comp i) (G.blockedXSmul_comp j)
    (blockedXSmul_injective hi) (blockedXSmul_injective hj) (G.blockedDifferential_homotopy hH)
    (blockedInsertMap_surjective i) (blockedInsertMap_surjective j)
    (exact_blockedXSmul_blockedInsertMap i) (exact_blockedXSmul_blockedInsertMap j)
    (G.blockedInsertMap_comp i) (G.blockedInsertMap_comp j)

/-- If `V_i • a + ∂⁻ b` is blocked for `S`, the change of blocked column sends the class of `b` to
the class of `H a + b`. -/
theorem partiallyBlockedHomologyEquivOfHomotopy_mk {a b : GridChainMinus F n}
    (hab : (MvPolynomial.X i : MvPolynomial (Fin n) F) • a + G.unblockedDifferential F b ∈
      blockedChains F S) :
    G.partiallyBlockedHomologyEquivOfHomotopy hi hj hH
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk b, (Submodule.mk_mem_ker_mapQ_iff b).mpr
          (G.unblockedDifferential_mem_blockedChains_insert hab)⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (H a + b), (Submodule.mk_mem_ker_mapQ_iff _).mpr
        (G.unblockedDifferential_add_mem_blockedChains_insert hi hH hab)⟩ :=
  -- This is `homologyEquivOfHomotopicInjective_mk` for the classes of `a` and `b` in the complex
  -- blocked at `S`, once the induced maps are evaluated on classes (`blockedInsertMap_mk`,
  -- `blockedMap_mk`), which holds by `rfl`.
  LinearMap.homologyEquivOfHomotopicInjective_mk (G.blockedDifferential_comp_self S)
    (G.blockedDifferential_comp_self S) (G.blockedDifferential_comp_self (insert i S))
    (G.blockedDifferential_comp_self (insert j S)) (G.blockedXSmul_comp i) (G.blockedXSmul_comp j)
    (blockedXSmul_injective hi) (blockedXSmul_injective hj) (G.blockedDifferential_homotopy hH)
    (blockedInsertMap_surjective i) (blockedInsertMap_surjective j)
    (exact_blockedXSmul_blockedInsertMap i) (exact_blockedXSmul_blockedInsertMap j)
    (G.blockedInsertMap_comp i) (G.blockedInsertMap_comp j)
    (G.blockedXSmul_add_blockedDifferential_mk hab) _

/-- If `V_j • a + ∂⁻ b` is blocked for `S`, the inverse of the change of blocked column sends the
class of `b` to the class of `H a + b`. -/
theorem partiallyBlockedHomologyEquivOfHomotopy_symm_mk {a b : GridChainMinus F n}
    (hab : (MvPolynomial.X j : MvPolynomial (Fin n) F) • a + G.unblockedDifferential F b ∈
      blockedChains F S) :
    (G.partiallyBlockedHomologyEquivOfHomotopy hi hj hH).symm
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk b, (Submodule.mk_mem_ker_mapQ_iff b).mpr
          (G.unblockedDifferential_mem_blockedChains_insert hab)⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (H a + b), (Submodule.mk_mem_ker_mapQ_iff _).mpr
        (G.unblockedDifferential_add_mem_blockedChains_insert hj
          (hH.trans (by rw [add_comm])) hab)⟩ := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  -- `∂⁻ a` is blocked, since `V_j • ∂⁻ a = ∂⁻ (V_j • a + ∂⁻ b)` is.
  have ha : G.unblockedDifferential F a ∈ blockedChains F S := by
    refine mem_blockedChains_of_X_smul_mem hj ?_
    have h := map_mem_blockedChains (G.unblockedDifferential F) hab
    rwa [map_add, ← LinearMap.comp_apply, G.unblockedDifferential_comp_self_eq_zero,
      LinearMap.zero_apply, add_zero, map_smul] at h
  -- So `V_i • a + ∂⁻ (H a + b) = V_j • a + ∂⁻ b - H (∂⁻ a)` is blocked.
  have hab' : (MvPolynomial.X i : MvPolynomial (Fin n) F) • a +
      G.unblockedDifferential F (H a + b) ∈ blockedChains F S := by
    rw [map_add, eq_sub_of_add_eq (G.unblockedDifferential_apply_add_apply_unblockedDifferential
      hH a)]
    convert sub_mem hab (map_mem_blockedChains H ha) using 1
    calc _ = (MvPolynomial.X i + MvPolynomial.X i : MvPolynomial (Fin n) F) • a +
          ((MvPolynomial.X j : MvPolynomial (Fin n) F) • a + G.unblockedDifferential F b -
            H (G.unblockedDifferential F a)) := by
          rw [add_smul]
          abel
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_smul, zero_add]
  rw [G.partiallyBlockedHomologyEquivOfHomotopy_mk hi hj hH hab']
  congr 3
  rw [← add_assoc, ← one_smul (MvPolynomial (Fin n) F) (H a), ← add_smul,
    CharTwo.add_self_eq_zero, zero_smul, zero_add]

end Homotopy

end GridDiagram

end TauCeti
