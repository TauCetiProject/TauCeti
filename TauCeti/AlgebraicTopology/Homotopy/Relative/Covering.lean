/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.AlgebraicTopology.Homotopy.Relative.SerreFibration
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering

/-!
# Relative homotopy groups of coverings

Let `(E, E', e) ⟶ (B, B', b)` be a morphism of based pairs whose ambient map is a covering and for
which `E'` contains every point of `E` over `B'`. Coverings are Serre fibrations, so the morphism
induces bijections of relative homotopy sets
(`TauCeti.RelHomotopyGroup.map_bijective_of_mem_serreFibrations`). In dimensions at least two
generalized loops lift too, and so a relation between an absolute and a relative class up to
commutators lifts from `(B, B', b)` to `(E, E', e)`. This lemma is kept apart from the general
results on Serre fibrations because it needs the group structure of relative homotopy groups.

## Main results

* `IsCoveringMap.exists_lift_ofHomotopyGroup_mul_eq`: a relation between an absolute and a relative
  class up to commutators lifts to coverings.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 4.1 and Theorem 4.41.
-/

public section

open CategoryTheory Set TauCeti
open scoped Topology Topology.Homotopy

universe u

/-- **Relations up to commutators lift to coverings.** Let `φ : P ⟶ Q` be a morphism of based pairs
whose ambient map is a covering and for which the subspace of `P` contains every point over the
subspace of `Q`. If the classes of `ω` and `ρ` in `π_{n+2}(Q)` agree up to an element of the
commutator subgroup, then `ω` and `ρ` have lifts to `P` with the same property. -/
theorem IsCoveringMap.exists_lift_ofHomotopyGroup_mul_eq
    {P Q : BasedTopPair.{u}} {φ : P ⟶ Q} {n : ℕ}
    (hp : IsCoveringMap (TopPair.Hom.fst φ.toTopPairHom))
    (hφ : ∀ y, TopPair.Hom.fst φ.toTopPairHom y ∈ range Q.pair.map → y ∈ range P.pair.map)
    {ω : Ω^ (Fin (n + 2)) Q.pair.fst (Q.pair.map Q.basepoint)} {ρ : RelGenLoop (Fin (n + 1)) Q}
    (h : ∃ c ∈ commutator (RelHomotopyGroup (Fin (n + 1)) Q),
      RelHomotopyGroup.ofHomotopyGroup (HomotopyGroup.congrEquiv (finSuccEquiv (n + 1)) ⟦ω⟧) * c =
        .mk ρ) :
    ∃ (ω' : Ω^ (Fin (n + 2)) P.pair.fst (P.pair.map P.basepoint)) (ρ' : RelGenLoop (Fin (n + 1)) P),
      GenLoop.map (TopPair.Hom.fst φ.toTopPairHom).hom φ.fst_map_basepoint ω' = ω ∧
      RelGenLoop.map φ ρ' = ρ ∧
      ∃ c ∈ commutator (RelHomotopyGroup (Fin (n + 1)) P),
        RelHomotopyGroup.ofHomotopyGroup
          (HomotopyGroup.congrEquiv (finSuccEquiv (n + 1)) ⟦ω'⟧) * c = .mk ρ' := by
  have hlift {y} (hy : TopPair.Hom.fst φ.toTopPairHom (P.pair.map P.basepoint) = y)
      (ω : Ω^ (Fin (n + 2)) Q.pair.fst y) :
      ∃ ω', GenLoop.map (TopPair.Hom.fst φ.toTopPairHom).hom hy ω' = ω := by
    subst hy
    exact _root_.GenLoop.map_surjective hp ω
  obtain ⟨ω', rfl⟩ := hlift φ.fst_map_basepoint ω
  obtain ⟨ρ', rfl⟩ :=
    RelGenLoop.map_surjective_of_mem_serreFibrations hp.mem_serreFibrations hφ ρ
  refine ⟨ω', ρ', rfl, rfl, ?_⟩
  obtain ⟨c, hc, h⟩ := h
  have hbij := RelHomotopyGroup.map_bijective_of_mem_serreFibrations (N := Fin (n + 1))
    hp.mem_serreFibrations hφ
  have hsurj : Function.Surjective (RelHomotopyGroup.mapHom (N := Fin (n + 1)) φ) := fun a ↦
    (hbij.surjective a).imp fun b hb ↦ (RelHomotopyGroup.mapHom_apply φ b).trans hb
  rw [← map_commutator_of_surjective hsurj] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  refine ⟨c, hc, hbij.injective ?_⟩
  have hω : HomotopyGroup.map (TopPair.Hom.fst φ.toTopPairHom).hom φ.fst_map_basepoint
      (HomotopyGroup.congrEquiv (finSuccEquiv (n + 1)) ⟦ω'⟧) =
        HomotopyGroup.congrEquiv (finSuccEquiv (n + 1)) ⟦GenLoop.map _ φ.fst_map_basepoint ω'⟧ :=
    (HomotopyGroup.map_congrEquiv ..).trans (congrArg _ (HomotopyGroup.map_mk ..))
  rw [RelHomotopyGroup.map_mul, RelHomotopyGroup.map_ofHomotopyGroup, hω, RelHomotopyGroup.map_mk,
    ← h, RelHomotopyGroup.mapHom_apply]
