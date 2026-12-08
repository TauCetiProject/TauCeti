/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ProSimplicialSet.Pointed
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# A connected pro-simplicial set without a point

The inverse tower with every level the nerve of the ordered set of natural numbers
and with each successive transition induced by `n ↦ n + 1` has connected levels.
It has no point: compatible vertices would satisfy `x₀ = xₙ + n` for every `n`.
Thus choosing a vertex at one level cannot supply a basepoint for a pro-space.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace TauCeti.ProSSet

/-- The inverse system of ordered natural numbers whose map from level `i` to level `j`
adds `i - j`, for `j ≤ i`. -/
-- The stage objects must compute to ordered natural numbers in the vertex formulas below.
@[expose, implicit_reducible]
def natShiftSystem : ℕᵒᵖ ⥤ PartOrd.{0} where
  obj _ := PartOrd.of ℕ
  map {i j} _ := PartOrd.ofHom
    { toFun n := n + (i.unop - j.unop)
      monotone' := fun _ _ h ↦ Nat.add_le_add_right h _ }
  map_id i := by
    ext n
    -- Unbundle the order maps so arithmetic can see the transition formula.
    change n + (i.unop - i.unop) = n
    simp only [Nat.sub_self, Nat.add_zero]
  map_comp {i j k} f g := by
    have hji : j.unop ≤ i.unop := leOfHom f.unop
    have hkj : k.unop ≤ j.unop := leOfHom g.unop
    ext n
    -- Unbundle composition in PartOrd to compare the two arithmetic formulas.
    change n + (i.unop - k.unop) = n + (i.unop - j.unop) + (j.unop - k.unop)
    have h : i.unop - k.unop = (i.unop - j.unop) + (j.unop - k.unop) := by omega
    rw [h, Nat.add_assoc]

/-- The tower of nerves of natural numbers with successor transition maps. -/
-- Expose the levels so vertices are typed as vertices of the nerve of natural numbers.
@[expose, implicit_reducible]
def natShiftTower : ℕᵒᵖ ⥤ SSet.{0} := natShiftSystem ⋙ PartOrd.nerveFunctor

/-- A transition in the tower adds the difference of the two indices to its vertex. -/
@[simp]
theorem natShiftTower_map_vertex {i j : ℕᵒᵖ} (f : i ⟶ j) (n : ℕ) :
    (natShiftTower.map f).app (op ⦋0⦌) (nerveEquiv.symm n) =
      nerveEquiv.symm (n + (i.unop - j.unop)) :=
  nerveMap_app_nerveEquiv_symm _ n

/-- Each level of the shift tower is connected. -/
instance natShiftTower_isConnected (i : ℕᵒᵖ) : (natShiftTower.obj i).IsConnected where
  allEq a b := by
    induction a using SSet.π₀.rec with | mk a =>
    induction b using SSet.π₀.rec with | mk b =>
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
    exact (SSet.π₀.sound (nerve.edgeMk (homOfLE (Nat.zero_le a)))).symm.trans
      (SSet.π₀.sound (nerve.edgeMk (homOfLE (Nat.zero_le b))))
  nonempty := ⟨nerveEquiv.symm (0 : ℕ)⟩

/-- The shift tower has no compatible actual vertices. -/
theorem not_nonempty_natShiftTower_vertices : ¬ Nonempty (Vertices natShiftTower) := by
  rintro ⟨x⟩
  let n : ℕ := nerveEquiv (C := ℕ) (x.val (op 0)) + 1
  have h := x.property (homOfLE (Nat.zero_le n)).op
  obtain ⟨a, ha⟩ := (nerveEquiv (C := ℕ)).symm.surjective (x.val (op n))
  -- Unpack evaluation in the section equation to use the degree-zero transition formula.
  change (natShiftTower.map (homOfLE (Nat.zero_le n)).op).app (op ⦋0⦌)
    (x.val (op n)) = x.val (op 0) at h
  rw [← ha, natShiftTower_map_vertex] at h
  have := congrArg nerveEquiv h
  simp only [Equiv.apply_symm_apply, Nat.sub_zero] at this
  omega

/-- The connected-level tower is unpointed, despite having vertices at every level. -/
instance isEmpty_natShiftTower_points :
    IsEmpty (Pro.const.obj (Δ[0] : SSet.{0}) ⟶ Pro.mk natShiftTower) :=
  ⟨fun p ↦ not_nonempty_natShiftTower_vertices ⟨verticesOfPoint _ p⟩⟩

/-- No isomorphic presentation of the shift tower can have compatible vertices. -/
theorem not_nonempty_vertices_of_iso_natShiftTower {I : Type} [SmallCategory I]
    [IsCofiltered I] (F : I ⥤ SSet.{0}) (e : Pro.mk F ≅ Pro.mk natShiftTower) :
    ¬ Nonempty (Vertices F) := by
  rintro ⟨x⟩
  exact isEmptyElim (pointOfVertices F x ≫ e.hom)

end TauCeti.ProSSet
