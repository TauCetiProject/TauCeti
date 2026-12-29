/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Quadrangulation
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Basic

/-!
# Tutte's bijection between rooted planar maps and rooted planar quadrangulations

Tutte's quadrangulation of a map on a type `D` of darts is a map on `D × Bool`: its old vertices
are the vertices of the map, its new vertices are the faces of the map, and its edges are the
corners of the map. Every face of the quadrangulation has degree `4`. For finitely many darts, the
quadrangulation is planar if and only if the map is. For a finite type `D` of darts and a root
`r`, rooting the quadrangulation at `(r, true)` makes the construction a bijection from the rooted
planar maps on `D` rooted at `r` to the rooted planar quadrangulations on `D × Bool` rooted at
`(r, true)`: a planar quadrangulation is bipartite, and its two-colouring recovers the map from
the quadrangulation.

For finite types `D` and `D'` with `Nat.card D' = 2 * Nat.card D`, this gives equality between
the number of rooted planar maps on `D` and the number of rooted planar quadrangulations on `D'`,
at any roots. A planar quadrangulation on a finite type `D` with `Nat.card D = 4 * n` has `n + 2`
vertices, so there are `n + 2` times as many pointed rooted planar quadrangulations on `D` as
rooted ones. The cases of `Fin (2 * n)` and `Fin (4 * n)` rooted at `0` are recorded separately.

## Main definitions

* `TauCeti.CombinatorialMap.RootedClass.quadrangulation`: the function on rooted classes
  induced by the quadrangulation.

## Main statements

* `TauCeti.CombinatorialMap.RootedClass.quadrangulation_injective`,
  `TauCeti.CombinatorialMap.RootedClass.quadrangulation_surjective`: sufficient conditions for the
  function on rooted classes to be injective and to be surjective.
* `TauCeti.CombinatorialMap.RootedClass.quadrangulation_isPlanar_bijective`: for finitely many
  darts, the rooted planar maps on `D` correspond to the rooted planar quadrangulations on
  `D × Bool`.
* `TauCeti.CombinatorialMap.exists_rootedClass_equiv_quadrangulation`: for a finite type `D` of
  darts and a root `r`, the rooted planar maps on `D` rooted at `r` are equivalent to the rooted
  planar quadrangulations on `D × Bool` rooted at `(r, true)`, by sending a map to its
  quadrangulation.
* `TauCeti.CombinatorialMap.natCard_rootedClass_isPlanar_eq_isQuadrangulation_of_natCard_eq`:
  for finite dart types `D` and `D'` with `Nat.card D' = 2 * Nat.card D` and any roots, the
  number of rooted planar maps on `D` equals the number of rooted planar quadrangulations on `D'`.
* `TauCeti.CombinatorialMap.natCard_rootedClass_isPlanar_eq_isQuadrangulation`: the case of
  `Fin (2 * n)` rooted at `0` and `Fin (4 * n)` rooted at `0`, for `n ≠ 0`.
* `TauCeti.CombinatorialMap.natCard_pointedRootedClass_isQuadrangulation_of_natCard_eq`: for a
  finite dart type `D` with `Nat.card D = 4 * n` and any root, the number of pointed rooted planar
  quadrangulations on `D` is `n + 2` times the number of rooted ones.
* `TauCeti.CombinatorialMap.natCard_pointedRootedClass_isQuadrangulation_eq`: the case of
  `Fin (4 * n)` rooted at `0`, for `n ≠ 0`.

## References

* W. T. Tutte, *A census of planar maps*, Canad. J. Math. 15 (1963), 249-271, §5.
* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, in: Probability
  and Statistical Physics in Two and More Dimensions, Clay Math. Proc. 15 (2012), 155-211, §5.4.1.
-/

open Equiv Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*}

/-! ### Rooted classes -/

namespace RootedClass

variable {P : CombinatorialMap D → Prop} {Q : CombinatorialMap (D × Bool) → Prop} {r : D}

/-- The function on rooted classes induced by the quadrangulation, for properties `P` and `Q` such
that the quadrangulation of a map with property `P` has property `Q`. A map rooted at `r` goes to
its quadrangulation rooted at `(r, true)`. -/
def quadrangulation (hPQ : ∀ M, P M → Q M.quadrangulation) :
    RootedClass P r → RootedClass Q (r, true) :=
  lift (fun M ↦ mk (r, true) ⟨M.val.quadrangulation, hPQ _ M.property⟩) fun M M' τ hr hτ ↦
    mk_eq_mk_iff.2 ⟨τ.prodCongr (Equiv.refl Bool), by simp [hr], by
      simp only [← hτ, smul_eq_transport, quadrangulation_transport]⟩

/-- The class of a map is sent to the class of its quadrangulation. -/
@[simp]
theorem quadrangulation_mk (hPQ : ∀ M, P M → Q M.quadrangulation) (M : {M // P M}) :
    (mk r M).quadrangulation hPQ = mk (r, true) ⟨M.val.quadrangulation, hPQ _ M.property⟩ := by
  rw [quadrangulation, lift_mk]

/-- **A rooted connected map is determined by its rooted quadrangulation.** -/
theorem quadrangulation_injective (hconn : ∀ M, P M → M.IsConnected)
    (hPQ : ∀ M, P M → Q M.quadrangulation) :
    Injective (quadrangulation hPQ : RootedClass P r → RootedClass Q (r, true)) := by
  intro c c' h
  obtain ⟨M, rfl⟩ := mk_surjective c
  obtain ⟨M', rfl⟩ := mk_surjective c'
  rw [quadrangulation_mk, quadrangulation_mk, mk_eq_mk_iff] at h
  obtain ⟨τ, hr, hτ⟩ := h
  obtain ⟨ρ, rfl, hρ⟩ :=
    (hconn _ M.property).exists_prodCongr_eq_of_smul_quadrangulation_eq hτ (congrArg Prod.snd hr)
  exact mk_eq_mk_iff.2 ⟨ρ, by simpa using hr, hρ⟩

/-- Let `Q` be a property of two-colourable maps with faces of degree `4` such that a map has
property `P` as soon as a relabelling of its quadrangulation that fixes the root `(r, true)` has
property `Q`. Then every rooted class of maps with property `Q` is the class of the quadrangulation
of a map with property `P`. -/
theorem quadrangulation_surjective (hPQ : ∀ M, P M → Q M.quadrangulation)
    (hQ : ∀ N, Q N → (∀ x, N.faceDegree x = 4) ∧
      ∃ c : D × Bool → Bool, (∀ x, c (N.σ x) = c x) ∧ ∀ x, c (N.α x) ≠ c x)
    (hQP : ∀ M (τ : Perm (D × Bool)), τ (r, true) = (r, true) → Q (τ • M.quadrangulation) → P M) :
    Surjective (quadrangulation hPQ : RootedClass P r → RootedClass Q (r, true)) := by
  intro c
  obtain ⟨⟨N, hN⟩, rfl⟩ := mk_surjective c
  obtain ⟨h4, c, hσ, hα⟩ := hQ N hN
  obtain ⟨M, τ, hr, rfl⟩ := exists_smul_quadrangulation_eq h4 hσ hα r
  exact ⟨mk r ⟨M, hQP M τ hr hN⟩, by
    rw [quadrangulation_mk]; exact mk_eq_mk_iff.2 ⟨τ, hr, rfl⟩⟩

/-- **Rooted planar maps and their quadrangulations.** For finitely many darts, the quadrangulation
is a bijection from the rooted planar maps on `D` to the rooted planar quadrangulations on
`D × Bool`. -/
theorem quadrangulation_isPlanar_bijective [Finite D] (r : D) :
    Bijective (quadrangulation (P := fun M ↦ M.IsPlanar)
      (Q := fun N ↦ N.IsPlanar ∧ N.IsQuadrangulation)
      (r := r) fun M hM ↦ ⟨by simpa using hM, by simp⟩) :=
  ⟨quadrangulation_injective (fun _ h ↦ h.isConnected) _,
    quadrangulation_surjective _
      (fun N hN ↦ ⟨hN.2.faceDegree_eq, (isBipartite_iff_exists_dart_coloring (M := N)).1
        (hN.1.isBipartite_of_isQuadrangulation hN.2)⟩)
      fun _ _ _ h ↦ by simpa using h.1⟩

end RootedClass

/-! ### Tutte's bijection and the counts -/

/-- **Tutte's bijection between rooted planar maps and rooted planar quadrangulations.** For a
finite type `D` of darts and a root `r`, there is an equivalence from the rooted planar maps on
`D`, rooted at `r`, to the rooted planar quadrangulations on `D × Bool`, rooted at `(r, true)`.
The equivalence sends the class of a map to the class of its quadrangulation. -/
theorem exists_rootedClass_equiv_quadrangulation [Finite D] (r : D) :
    ∃ f : RootedClass (D := D) (fun M ↦ M.IsPlanar) r ≃
        RootedClass (D := D × Bool) (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) (r, true),
      ∀ M hM, ∃ hQ, f (.mk r ⟨M, hM⟩) = .mk (r, true) ⟨M.quadrangulation, hQ⟩ := by
  let hPQ : ∀ M : CombinatorialMap D, M.IsPlanar →
      M.quadrangulation.IsPlanar ∧ M.quadrangulation.IsQuadrangulation :=
    fun M hM ↦ ⟨by simpa using hM, by simp⟩
  refine ⟨Equiv.ofBijective (RootedClass.quadrangulation hPQ)
    (RootedClass.quadrangulation_isPlanar_bijective (D := D) (r := r)),
    fun M hM ↦ ⟨hPQ M hM, ?_⟩⟩
  rw [Equiv.coe_ofBijective, RootedClass.quadrangulation_mk]

/-- For finite dart types `D` and `D'` with `Nat.card D' = 2 * Nat.card D`, the number of rooted
planar maps on `D` equals the number of rooted planar quadrangulations on `D'`, at any roots. -/
theorem natCard_rootedClass_isPlanar_eq_isQuadrangulation_of_natCard_eq {D' : Type*}
    [Finite D] [Finite D'] (hD : Nat.card D' = 2 * Nat.card D) (r : D) (r' : D') :
    Nat.card (RootedClass (D := D) (fun M ↦ M.IsPlanar) r) =
      Nat.card (RootedClass (D := D') (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) r') := by
  classical
  obtain ⟨f, -⟩ := exists_rootedClass_equiv_quadrangulation (D := D) (r := r)
  rw [Nat.card_congr f]
  have hcard : Nat.card (D × Bool) = Nat.card D' := by
    have hbool : Nat.card Bool = 2 := by simp
    rw [Nat.card_prod, hbool, mul_comm, ← hD]
  obtain ⟨e₀⟩ := (Finite.card_eq (α := D × Bool) (β := D')).1 hcard
  let e := e₀.setValue (r, true) r'
  have he : e (r, true) = r' := Equiv.setValue_eq e₀ (r, true) r'
  have hQ : ∀ M : CombinatorialMap (D × Bool),
      (M.IsPlanar ∧ M.IsQuadrangulation) ↔
        ((M.transport e).IsPlanar ∧ (M.transport e).IsQuadrangulation) := by
    intro M
    rw [isPlanar_transport_iff, isQuadrangulation_transport_iff]
  rw [← he]
  exact Nat.card_congr (RootedClass.transportEquiv e hQ (r, true))

/-- For `n ≠ 0`, there are as many rooted planar maps on `Fin (2 * n)` as rooted planar
quadrangulations on `Fin (4 * n)`, both rooted at `0`. -/
theorem natCard_rootedClass_isPlanar_eq_isQuadrangulation (n : ℕ) [NeZero n] :
    Nat.card (RootedClass (D := Fin (2 * n)) (fun M ↦ M.IsPlanar) 0) =
    Nat.card (RootedClass (D := Fin (4 * n)) (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) := by
  have hD : Nat.card (Fin (4 * n)) = 2 * Nat.card (Fin (2 * n)) := by
    rw [Nat.card_fin, Nat.card_fin]
    omega
  exact natCard_rootedClass_isPlanar_eq_isQuadrangulation_of_natCard_eq hD 0 0

/-- **The number of pointed rooted planar quadrangulations.** For a finite dart type `D` with
`Nat.card D = 4 * n` and a root `r`, there are `n + 2` times as many pointed rooted planar
quadrangulations on `D` rooted at `r` as rooted ones. -/
theorem natCard_pointedRootedClass_isQuadrangulation_of_natCard_eq [Finite D] {n : ℕ}
    (hD : Nat.card D = 4 * n) (r : D) :
    Nat.card (PointedRootedClass (D := D)
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) r) =
      (n + 2) * Nat.card (RootedClass (D := D)
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) r) := by
  refine natCard_pointedRootedClass_of_vertexCount_eq (v := n + 2)
    (fun _ hM ↦ hM.1.isConnected) fun M hM ↦ ?_
  have hE := M.two_mul_edgeCount
  rw [hD] at hE
  have hQ := hM.2.edgeCount_eq
  have hV := hM.1.vertexCount_eq_of_isQuadrangulation hM.2
  omega

/-- **The number of pointed rooted planar quadrangulations.** For `n ≠ 0`, every rooted planar
quadrangulation on `Fin (4 * n)` has `n + 2` vertices, so there are `n + 2` times as many pointed
rooted planar quadrangulations on `Fin (4 * n)` rooted at `0` as rooted ones. -/
theorem natCard_pointedRootedClass_isQuadrangulation_eq (n : ℕ) [NeZero n] :
    Nat.card (PointedRootedClass (D := Fin (4 * n))
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) =
      (n + 2) * Nat.card (RootedClass (D := Fin (4 * n))
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) := by
  have hD : Nat.card (Fin (4 * n)) = 4 * n := Nat.card_fin _
  exact natCard_pointedRootedClass_isQuadrangulation_of_natCard_eq (n := n) hD 0

end CombinatorialMap

end TauCeti
