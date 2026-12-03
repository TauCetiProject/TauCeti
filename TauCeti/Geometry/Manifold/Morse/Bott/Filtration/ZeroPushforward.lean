/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration

/-!
# The homology of the Bott complex when every correspondence vanishes

If every trajectory correspondence of Bott data vanishes, the Bott differential is the internal
boundary `(-1)^λ_C ∂` of each component
(`TauCeti.BottChainData.differential_apply_of_forall_pushforward_eq_zero`), and the boundary `∂`
itself when every negative-normal rank `λ_C` is even
(`TauCeti.BottChainData.differential_apply_of_forall_pushforward_eq_zero_of_even`). The homology of
the Bott complex is then the direct sum of the homologies of the components, shifted by their
negative-normal ranks:

`H_n(Bott complex) ≅ ⨁_C H_(n - λ_C)(C)`

(`TauCeti.BottChainData.homologyIsoBiproductOfForallPushforwardEqZero`), where `H_j(C)` is the
homology in degree `j` of the chains on `C` with the boundary `∂`
(`TauCeti.BottChainData.componentChains`). The identification holds over any ring, `ℤ` included,
and is an isomorphism of modules, not a statement about ranks: no extension problem arises, so
torsion is retained.

This is the situation of a moment map of a circle action for a suitable invariant metric: there
the circle direction forces every correspondence between distinct critical components to drop
rank, so that all of them vanish in a current presentation of the chains, and the complex
orientations of the negative normal bundles make every `λ_C` even. The vanishing of the
correspondences is a hypothesis here; this file supplies the algebraic consequence.

The proof assigns the same value to every component, so the whole Bott complex is a band with a
single critical value. Such a band splits into its components
(`TauCeti.BottChainData.homologyComplexOnIsoBiproduct`), and the Bott complex of a single
component has the homology of its chains, shifted by its rank
(`TauCeti.BottChainData.componentComplexHomologyIso`). The Bott complex of the band of all
components is the Bott complex itself (`TauCeti.BottChainData.isIso_chainComplexOnι_of_forall`).

## Main results

* `TauCeti.BottChainData.isIso_chainComplexOnι_of_forall`: the Bott complex of a set containing
  every component is the Bott complex.
* `TauCeti.BottChainData.homologyIsoBiproductOfForallPushforwardEqZero`: if every pushforward
  vanishes, the homology of the Bott complex in total degree `n` is `⨁_C H_(n - λ_C)(C)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex of geometric chains).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti.BottChainData

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] (B : BottChainData R ι M)

variable {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))

section All

variable (p : ι → Prop) [DecidablePred p]
  (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0)
  (hall : ∀ C, p C)

include hall in
/-- If `p` holds for every component, the Bott complex of `p` has the total-degree pieces of the
Bott complex. -/
theorem restrict_totalDegree_eq_totalDegree_of_forall (k : ℤ) :
    (B.restrict p hp).totalDegree (restrictGrading p S) k = B.totalDegree S k := by
  ext x
  simp only [mem_totalDegree_iff, restrict_rank]
  exact forall_congr' fun C ↦ by rw [restrictGrading_of_pos S (hall C)]

/-- **The Bott complex of all components is the Bott complex**: if `p` holds for every
component, the inclusion of the Bott complex of `p` is an isomorphism. -/
theorem isIso_chainComplexOnι_of_forall :
    IsIso (B.chainComplexOnι p hp hboundary hpushforward fun _ D _ hD ↦ absurd (hall D) hD) := by
  have : Epi (B.chainComplexOnι p hp hboundary hpushforward fun _ D _ hD ↦ absurd (hall D) hD) :=
    epi_of_epi_f _ fun k ↦ (ModuleCat.epi_iff_surjective _).2 fun x ↦
      ⟨⟨x.val, (B.restrict_totalDegree_eq_totalDegree_of_forall p hp hall k).ge x.property⟩,
        -- the inclusion of submodules keeps the underlying chain
        (B.chainComplexOnι_f_apply p hp hboundary hpushforward _ k _).trans rfl⟩
  exact isIso_of_mono_of_epi _

end All

variable [DecidableEq ι] (h : ∀ C D, B.pushforward C D = 0)

/-- **The homology of the Bott complex when every correspondence vanishes.** If every pushforward
vanishes, the homology of the Bott complex in total degree `n` is the direct sum over the
components `C` of the homologies `H_(n - λ_C)(C)` of the chains on `C`
(`TauCeti.BottChainData.componentChains`), lifted to the universe of the Bott complex. The
identification is integral: no extension problem arises, so torsion is retained. The sign
`(-1)^λ_C` of the internal boundary does not change the homology of a component. -/
noncomputable def homologyIsoBiproductOfForallPushforwardEqZero (n : ℤ) :
    (B.chainComplex hboundary hpushforward).homology n ≅
      ⨁ fun C ↦ (ModuleCat.uliftFunctor R).obj
        ((B.componentChains hboundary C).homology (n - B.rank C)) :=
  -- All components have the same value `0`, so the whole Bott complex is a band with a single
  -- value, and the splitting of such a band into its components applies.
  have := B.isIso_chainComplexOnι_of_forall hboundary hpushforward (fun _ ↦ (0 : ℝ) ∈ univ)
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected (fun _ ↦ 0) (fun E F _ ↦ h E F) univ)
    fun _ ↦ mem_univ _
  (homologyFunctor _ _ n).mapIso (asIso (B.chainComplexOnι _ _ hboundary hpushforward
      fun _ _ _ hD ↦ absurd (mem_univ _) hD)).symm ≪≫
    B.homologyComplexOnIsoBiproduct (fun _ ↦ 0) (fun E F _ ↦ h E F) hboundary hpushforward univ
      (fun _ _ _ _ ↦ rfl) n ≪≫
    biproduct.mapIso (fun C ↦ B.componentComplexHomologyIso (fun _ ↦ 0) (fun E F _ ↦ h E F)
      hboundary hpushforward C.val n) ≪≫
    biproduct.whiskerEquiv (g := fun C ↦ (ModuleCat.uliftFunctor R).obj
        ((B.componentChains hboundary C).homology (n - B.rank C)))
      (Equiv.subtypeUnivEquiv fun _ ↦ mem_univ _) fun _ ↦ Iso.refl _

/-- The identification of the homology of the Bott complex with the direct sum of the homologies of
the components, when every pushforward vanishes, is the inverse of the inclusion of the band of
all components, followed by the splitting of that band
(`TauCeti.BottChainData.homologyComplexOnIsoBiproduct`), the homology of each component
(`TauCeti.BottChainData.componentComplexHomologyIso`) and the reindexing of the components. -/
theorem homologyIsoBiproductOfForallPushforwardEqZero_def (n : ℤ) :
    B.homologyIsoBiproductOfForallPushforwardEqZero hboundary hpushforward h n =
      haveI := B.isIso_chainComplexOnι_of_forall hboundary hpushforward (fun _ ↦ (0 : ℝ) ∈ univ)
        (B.pushforward_comp_pushforward_eq_zero_of_ordConnected (fun _ ↦ 0) (fun E F _ ↦ h E F)
          univ) fun _ ↦ mem_univ _
      (homologyFunctor _ _ n).mapIso (asIso (B.chainComplexOnι _ _ hboundary hpushforward
          fun _ _ _ hD ↦ absurd (mem_univ _) hD)).symm ≪≫
        B.homologyComplexOnIsoBiproduct (fun _ ↦ 0) (fun E F _ ↦ h E F) hboundary hpushforward univ
          (fun _ _ _ _ ↦ rfl) n ≪≫
        biproduct.mapIso (fun C ↦ B.componentComplexHomologyIso (fun _ ↦ 0) (fun E F _ ↦ h E F)
          hboundary hpushforward C.val n) ≪≫
        biproduct.whiskerEquiv (g := fun C ↦ (ModuleCat.uliftFunctor R).obj
            ((B.componentChains hboundary C).homology (n - B.rank C)))
          (Equiv.subtypeUnivEquiv fun _ ↦ mem_univ _) fun _ ↦ Iso.refl _ :=
  (rfl)

end TauCeti.BottChainData
