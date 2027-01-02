/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCover.Basic
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization
public import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Deck transformations of a pointed cover as disc automorphisms

Let `F : PointedCover Ω a` be a pointed holomorphic universal cover of `Ω` at `a`. A point
`c` of the fibre `F ⁻¹' {a}` determines a unique deck transformation `g` of the cover with
`g 0 = c`; it is a holomorphic automorphism of the unit disc. Thus the deck group of the cover is
realized in the automorphism group `unitDiscAut` of the disc, which is parametrized by
`Circle × 𝔻` via `TauCeti.unitDiscAutEquivProd`.

## Main results

* `TauCeti.PointedCover.existsUnique_deckAut`: for every `c` in the fibre over the base point,
  there is a unique `g : unitDiscAut` with `g 0 = c` and `F (g z) = F z` on the disc.
* `TauCeti.PointedCover.deckAut`: the deck automorphism attached to a fibre point.
* `TauCeti.PointedCover.deckAut_apply_zero`, `PointedCover.deckAut_comp`: its defining
  properties.
-/

public section

open _root_.Complex Metric Set
open scoped Topology

noncomputable section

namespace TauCeti

namespace PointedCover

variable {Ω : Set ℂ} {a : ℂ} (F : PointedCover Ω a)

/-- The deck group of a pointed cover, realized as a subgroup of the holomorphic automorphism
group of the unit disc: the holomorphic disc automorphisms preserving the cover map. -/
def deckSubgroup : Subgroup unitDiscAut where
  carrier := {g | ∀ z : Complex.UnitDisc,
    F.toFun ((((g : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ) =
      F.toFun z}
  one_mem' := by
    intro z
    rfl
  mul_mem' := by
    intro g h hg hh z
    change F.toFun ((((g * h : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z :
      Complex.UnitDisc) : ℂ) = F.toFun z
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    exact (hg _).trans (hh z)
  inv_mem' := by
    intro g hg z
    have h := hg (((g⁻¹ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z)
    have hleft : ((g : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
        ((((g⁻¹ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z)) = z := by
      simp
    rw [hleft] at h
    exact h.symm

lemma mem_deckSubgroup_iff (g : unitDiscAut) :
    g ∈ deckSubgroup F ↔ ∀ z : Complex.UnitDisc,
      F.toFun ((((g : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z :
        Complex.UnitDisc) : ℂ) = F.toFun z :=
  Iff.rfl

/-- Two holomorphic lifts of the same cover on the unit disc that are inverse to each other define
a disc automorphism. -/
private lemma exists_unitDiscAut_of_lift_composition {l l' : ℂ → ℂ}
    (hl_diff : DifferentiableOn ℂ l (Metric.ball (0 : ℂ) 1))
    (hl'_diff : DifferentiableOn ℂ l' (Metric.ball (0 : ℂ) 1))
    (hl_maps : MapsTo l (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hl'_maps : MapsTo l' (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hcomp1 : EqOn (l' ∘ l) id (Metric.ball (0 : ℂ) 1))
    (hcomp2 : EqOn (l ∘ l') id (Metric.ball (0 : ℂ) 1)) :
    ∃ g : unitDiscAut,
      ∀ z : Complex.UnitDisc, ((g : Equiv.Perm Complex.UnitDisc) z : ℂ) = l (z : ℂ) := by
  let e : Equiv.Perm Complex.UnitDisc :=
    { toFun := fun z => Complex.UnitDisc.mk (l (z : ℂ))
        (mem_ball_zero_iff.1 (hl_maps z.property))
      invFun := fun z => Complex.UnitDisc.mk (l' (z : ℂ))
        (mem_ball_zero_iff.1 (hl'_maps z.property))
      left_inv := fun z => Complex.UnitDisc.coe_injective <| by
        change l' (l (z : ℂ)) = (z : ℂ)
        exact hcomp1 (by simpa [mem_ball_zero_iff] using z.norm_lt_one)
      right_inv := fun z => Complex.UnitDisc.coe_injective <| by
        change l (l' (z : ℂ)) = (z : ℂ)
        exact hcomp2 (by simpa [mem_ball_zero_iff] using z.norm_lt_one) }
  have he : e ∈ unitDiscAut := by
    obtain ⟨u, a', -, hform⟩ :=
      exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
        (f := l) (g := l') hl_diff hl'_diff hl_maps hl'_maps hcomp1 hcomp2
    rw [mem_unitDiscAut_iff]
    refine ⟨u, a', Equiv.ext fun z => ?_⟩
    apply Complex.UnitDisc.coe_injective
    change l (z : ℂ) = (unitDiscStandardAutomorphismEquiv u a' z : ℂ)
    exact hform z
  exact ⟨⟨e, he⟩, fun z => rfl⟩

/-- Existence of a deck automorphism of the disc sending one point of a fibre to another
point of the same fibre. -/
private theorem exists_deckAut_of_map_eq {x y : Complex.UnitDisc}
    (hxy : F.toFun (x : ℂ) = F.toFun (y : ℂ)) :
    ∃ g : unitDiscAut,
      ((g : Equiv.Perm Complex.UnitDisc) x) = y ∧
        ∀ z : Complex.UnitDisc,
          F.toFun (((g : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ) = F.toFun z := by
  have hUo : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hU : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    Convex.isSimplyConnected (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩
  have hUpre : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    Convex.isPreconnected (convex_ball (0 : ℂ) 1)
  have hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using x.norm_lt_one
  have hy : (y : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using y.norm_lt_one
  -- Lift `F` through itself sending `x` to `y`, and the inverse lift sending `y` to `x`.
  obtain ⟨l, hl_diff, hl_maps, hlx, hFl⟩ :=
    F.exists_differentiableOn_lift hUo hU F.differentiableOn F.mapsTo hx hy hxy.symm
  obtain ⟨l', hl'_diff, hl'_maps, hl'y, hFl'⟩ :=
    F.exists_differentiableOn_lift hUo hU F.differentiableOn F.mapsTo hy hx hxy
  have hcomp1 : EqOn (l' ∘ l) id (Metric.ball (0 : ℂ) 1) := by
    refine F.eqOn_of_comp_eqOn hUpre (hl'_diff.continuousOn.comp hl_diff.continuousOn hl_maps)
      continuousOn_id (hl'_maps.comp hl_maps) (mapsTo_id _) ?_ hx ?_
    · intro z hz
      exact (hFl' (hl_maps hz)).trans (hFl hz)
    · simp [hlx, hl'y]
  have hcomp2 : EqOn (l ∘ l') id (Metric.ball (0 : ℂ) 1) := by
    refine F.eqOn_of_comp_eqOn hUpre (hl_diff.continuousOn.comp hl'_diff.continuousOn hl'_maps)
      continuousOn_id (hl_maps.comp hl'_maps) (mapsTo_id _) ?_ hy ?_
    · intro z hz
      exact (hFl (hl'_maps hz)).trans (hFl' hz)
    · simp [hl'y, hlx]
  obtain ⟨g, hg_apply⟩ :=
    exists_unitDiscAut_of_lift_composition hl_diff hl'_diff hl_maps hl'_maps hcomp1 hcomp2
  have hgcomp : ∀ z : Complex.UnitDisc,
      F.toFun (((g : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ) = F.toFun z := by
    intro z
    rw [hg_apply z]
    exact hFl (by simpa [mem_ball_zero_iff] using z.norm_lt_one)
  refine ⟨g, ?_, hgcomp⟩
  apply Complex.UnitDisc.coe_injective
  rw [hg_apply x]
  exact hlx

/-- A deck automorphism of the cover that fixes a point of the unit disc is the identity. -/
theorem deckAut_eq_one_of_fix (h : unitDiscAut)
    (hcomp : ∀ z : Complex.UnitDisc,
      F.toFun ((((h : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ) =
        F.toFun z)
    {x : Complex.UnitDisc} (hx : (h : Equiv.Perm Complex.UnitDisc) x = x) : h = 1 := by
  have hUpre : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    Convex.isPreconnected (convex_ball (0 : ℂ) 1)
  have hxB : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using x.norm_lt_one
  obtain ⟨u, a', hheq⟩ := mem_unitDiscAut_iff.mp h.property
  let f' : ℂ → ℂ := fun z =>
    (u : ℂ) * ((z - (a' : ℂ)) / (1 - (starRingEnd ℂ) (a' : ℂ) * z))
  have hf'_diff : DifferentiableOn ℂ f' (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_unitDiscStandardAutomorphismFormula u a'
  have hf'_eq : ∀ z : Complex.UnitDisc,
      ((h : Equiv.Perm Complex.UnitDisc) z : ℂ) = f' z := by
    intro z
    rw [hheq]
    exact coe_unitDiscStandardAutomorphismEquiv_apply u a' z
  have hf'_maps : MapsTo f' (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    mapsTo_ball_of_forall_unitDisc_coe_eq hf'_eq
  have hf'_cont : ContinuousOn f' (Metric.ball (0 : ℂ) 1) := hf'_diff.continuousOn
  have hf'_comp : EqOn (F.toFun ∘ f') F.toFun (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [Function.comp_apply]
    have hval : (((h : Equiv.Perm Complex.UnitDisc)
        (Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz)) : Complex.UnitDisc) : ℂ) = f' z := by
      simpa using hf'_eq (Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz))
    rw [← hval]
    exact hcomp (Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz))
  have hf'_x : f' (x : ℂ) = (x : ℂ) := by
    have h := hf'_eq x
    rw [hx] at h
    exact h.symm
  have hf'_comp' : EqOn (F.toFun ∘ f') (F.toFun ∘ id) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    simpa using hf'_comp hz
  have hlk : EqOn f' id (Metric.ball (0 : ℂ) 1) :=
    F.eqOn_of_comp_eqOn hUpre hf'_cont continuousOn_id hf'_maps (mapsTo_id _) hf'_comp' hxB
      hf'_x
  apply Subtype.ext
  apply Equiv.ext
  intro z
  apply Complex.UnitDisc.coe_injective
  rw [hf'_eq z]
  change f' (z : ℂ) = (z : ℂ)
  exact hlk (by simpa [mem_ball_zero_iff] using z.norm_lt_one)

/-- A point `c` in the fibre of a pointed cover over its base point determines a unique deck
automorphism of the unit disc sending `0` to `c` and preserving the cover. -/
theorem existsUnique_deckAut {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1)
    (hFc : F.toFun c = a) :
    ∃! g : unitDiscAut,
      ((g : Equiv.Perm Complex.UnitDisc) 0 : ℂ) = c ∧
        ∀ z : Complex.UnitDisc,
          F.toFun (((g : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ) = F.toFun z := by
  let y : Complex.UnitDisc := Complex.UnitDisc.mk c (mem_ball_zero_iff.1 hc)
  have hxy : F.toFun ((0 : Complex.UnitDisc) : ℂ) = F.toFun (y : ℂ) := by
    change F.toFun 0 = F.toFun c
    rw [F.map_zero, hFc]
  obtain ⟨g, hgxy, hgcomp⟩ := exists_deckAut_of_map_eq F hxy
  have hg0 : ((g : Equiv.Perm Complex.UnitDisc) 0 : ℂ) = c := by
    have := congrArg (fun z : Complex.UnitDisc => (z : ℂ)) hgxy
    simpa [y] using this
  refine ⟨g, ⟨hg0, hgcomp⟩, ?_⟩
  rintro g' ⟨hg'0, hg'comp⟩
  have hmem_g : g ∈ deckSubgroup F := (mem_deckSubgroup_iff F g).mpr hgcomp
  have hg'zero : ((g' : Equiv.Perm Complex.UnitDisc) 0) =
      ((g : Equiv.Perm Complex.UnitDisc) 0) := by
    apply Complex.UnitDisc.coe_injective
    rw [hg'0, hg0]
  let h : unitDiscAut := g⁻¹ * g'
  have hfix : (h : Equiv.Perm Complex.UnitDisc) 0 = 0 := by
    apply Complex.UnitDisc.coe_injective
    change ((((g⁻¹ : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
      (((g' : unitDiscAut) : Equiv.Perm Complex.UnitDisc) 0)) : ℂ) = (0 : ℂ)
    rw [hg'zero]
    simp
  have hcomp_h : ∀ z : Complex.UnitDisc,
      F.toFun ((((h : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z : Complex.UnitDisc) : ℂ) =
        F.toFun z := by
    intro z
    change F.toFun ((((g⁻¹ : unitDiscAut) : Equiv.Perm Complex.UnitDisc)
      (((g' : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z)) : ℂ) = F.toFun z
    have hginv : ∀ w : Complex.UnitDisc,
        F.toFun ((((g⁻¹ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) w : Complex.UnitDisc) : ℂ) =
          F.toFun w :=
      (mem_deckSubgroup_iff F (g⁻¹)).mp ((deckSubgroup F).inv_mem hmem_g)
    rw [hginv, hg'comp z]
  have hprod : g⁻¹ * g' = 1 := deckAut_eq_one_of_fix F h hcomp_h hfix
  calc g' = g * (g⁻¹ * g') := by group
    _ = g * 1 := by rw [hprod]
    _ = g := by simp

/-- The fibre of a pointed cover over its base point parametrizes its deck group: every point
`c` in the fibre is the image of `0` under a unique deck automorphism in `deckSubgroup F`. -/
theorem existsUnique_deckSubgroup_apply_zero {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1)
    (hFc : F.toFun c = a) :
    ∃! g : deckSubgroup F,
      ((((g : deckSubgroup F) : unitDiscAut) : Equiv.Perm Complex.UnitDisc) 0 : ℂ) = c := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_deckAut F hc hFc
  obtain ⟨hg0, hgc⟩ := hg
  refine ⟨⟨g, (mem_deckSubgroup_iff F g).mpr hgc⟩, ?_, ?_⟩
  · exact hg0
  · intro g' hg'0
    apply Subtype.ext
    exact huniq g' ⟨hg'0, (mem_deckSubgroup_iff F (g' : unitDiscAut)).mp g'.property⟩

/-- The deck group acts transitively on each fibre of a pointed cover. -/
theorem exists_deckSubgroup_smul_eq {x y : Complex.UnitDisc}
    (hxy : F.toFun (x : ℂ) = F.toFun (y : ℂ)) :
    ∃ g : deckSubgroup F,
      (((g : deckSubgroup F) : unitDiscAut) : Equiv.Perm Complex.UnitDisc) x = y := by
  obtain ⟨g, hgxy, hgcomp⟩ := exists_deckAut_of_map_eq F hxy
  exact ⟨⟨g, (mem_deckSubgroup_iff F g).mpr hgcomp⟩, hgxy⟩

end PointedCover

end TauCeti

end

end
