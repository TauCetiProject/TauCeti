/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.WeylPoint
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.FixedSubgroup
import TauCeti.LinearAlgebra.RootSystem.Coxeter.BasedAut

/-!
# The Weyl group of the fixed points of a pinned automorphism

Let `G` be a split reductive group over a field `k` of characteristic zero, with a pinning and a
root model `M` of a based root datum `(P, b)` on its torus `T`. Let `σ` be an automorphism of `G`
that preserves the pinning, and let `δ` be the automorphism of `(P, b)` that it induces. This file
shows that every element `w` of the Weyl group that commutes with `δ` has a representative in
`N(T)(k)` that is fixed by `σ`. So the group of `BialgHom.weylGroupOfFixedPoints`, through which the
`σ`-fixed rational points that normalize `T` act on the characters, is as large as possible: it is
`RootPairing.fixedWeylGroup P δ`.

This fails for automorphisms that only preserve `T` and a Borel subgroup. For `GL₂` and conjugation
by `diag(2, 1)` the automorphism `δ` is trivial, but no representative of the nontrivial Weyl
element is fixed.

The proof is the argument of Tits. The pinning determines representatives `nᵢ` of the simple
reflections, which satisfy the braid relations. Here `δ` describes the action of `σ` on the
characters of `T` by pullback, so on points `σ` permutes the representatives through the inverse:
it carries `nᵢ` to the representative of the simple root `δ⁻¹ i`. By Matsumoto's theorem the product
of the `nᵢ` along a reduced word of `w` depends only on `w`. If `w` commutes with `δ`, then `δ⁻¹`
carries a reduced word of `w` to another reduced word of `w`, so `σ` fixes this product.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.weylGroupOfFixedPoints_eq_map`: the Weyl group of
  the fixed points is the image of the fixed Weyl group of `δ`.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.mem_weylGroupOfFixedPoints_iff`: it consists of
  the elements of the Weyl group that commute with the action of `σ` on the characters.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.weylGroupOfFixedPoints_eq_map` and
  `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.mem_weylGroupOfFixedPoints_iff`: the same for
  the automorphisms of an action that preserves the pinning.

## References

* J. Tits, *Normalisateurs de tores. I. Groupes de Coxeter étendus*, J. Algebra 4 (1966), 96–116.
* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33 (1979), part 2, §6.
-/

public section

open BialgHom CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}

section IsPinnedIso

variable {δ : P.Aut} {e : H ≅ H}

omit [CharZero k] in
/-- A Weyl element commutes with `δ` exactly when its action on the characters does. -/
private theorem comp_characterAut_eq_iff {w : P.weylGroup} :
    (M.characterAut w).toMonoidHom.comp (M.characterAut δ).toMonoidHom =
        (M.characterAut δ).toMonoidHom.comp (M.characterAut w).toMonoidHom ↔
      w ∈ P.fixedWeylGroup δ := by
  rw [RootPairing.mem_fixedWeylGroup_iff, ← commute_map_iff M.characterAut_injective,
    commute_iff_eq, MonoidHom.ext_iff, MulEquiv.ext_iff]
  simp

/-- **Every Weyl element that commutes with `δ` has a fixed representative.** -/
private theorem IsPinnedIso.characterAut_mem_weylGroupOfFixedPoints (h : M.IsPinnedIso M δ e)
    {w : P.weylGroup} (hw : w ∈ P.fixedWeylGroup δ) :
    M.characterAut w ∈ weylGroupOfFixedPoints e.hom.hom p.torus.coordinateMap.hom := by
  have := M.finite_index
  have := M.isReduced
  let δ' : b.basedAut := ⟨δ⁻¹, inv_mem (RootPairing.Base.mem_basedAut_iff_map_eq.mpr h.map_base_eq)⟩
  have hc : Commute (δ⁻¹ : P.Aut) ((w⁻¹ : P.weylGroup) : P.Aut) :=
    (RootPairing.mem_fixedWeylGroup_iff.mp (inv_mem hw)).inv_right.symm
  -- A point acts on the characters from the right, so we take a reduced word of `w⁻¹`.
  obtain ⟨l, hl, hlw⟩ := (weylCoxeterSystem P b).exists_isReduced w⁻¹
  refine mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy.mpr
    ⟨(l.map M.simpleWeylPoint).prod, ?_, by
      simpa [← hlw] using M.conjugatesBy_prod_map_simpleWeylPoint l⟩
  refine CoxeterSystem.map_prod_map_eq_self_of_diagramAut_eq_self _ (b.basedAutSupportPerm δ')
    (coxeterMatrixOfBase_basedAutSupportPerm P b δ') M.prod_map_simpleWeylPoint_braidWord
    (fun i ↦ h.mapDomain_simpleWeylPoint _ _ ?_) hl ?_
  · simp [δ']
  · rw [← conjWeylGroup_eq_diagramAut, ← hlw]
    refine Subtype.ext ?_
    rw [RootPairing.Base.coe_conjWeylGroup_apply, mul_inv_eq_iff_eq_mul]
    exact hc.eq

/-- **The action of a Weyl element comes from a fixed point exactly when it commutes with `δ`.** -/
-- Not `@[simp]`: the left-hand side does not determine `δ`.
theorem IsPinnedIso.characterAut_mem_weylGroupOfFixedPoints_iff (h : M.IsPinnedIso M δ e)
    {w : P.weylGroup} :
    M.characterAut w ∈ weylGroupOfFixedPoints e.hom.hom p.torus.coordinateMap.hom ↔
      w ∈ P.fixedWeylGroup δ :=
  ⟨fun hw ↦ comp_characterAut_eq_iff.mp <|
      comp_comm_of_mem_weylGroupOfFixedPoints p.torus.surjective h.coordinateMap_comp_hom hw,
    h.characterAut_mem_weylGroupOfFixedPoints⟩

/-- **The Weyl group of the fixed points of a pinned automorphism is the fixed Weyl group.** Let
`σ` be an automorphism of a pinned reductive group over a field of characteristic zero which is
pinned over the automorphism `δ` of the root datum. The automorphisms of the character lattice
through which the `σ`-fixed rational points that normalize the torus act are those of the Weyl
elements that commute with `δ`. -/
theorem IsPinnedIso.weylGroupOfFixedPoints_eq_map (h : M.IsPinnedIso M δ e) :
    weylGroupOfFixedPoints e.hom.hom p.torus.coordinateMap.hom =
      (P.fixedWeylGroup δ).map (M.characterAut.comp P.weylGroup.subtype) := by
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · obtain ⟨v, rfl⟩ : ∃ v : P.weylGroup, M.characterAut v = w :=
      ⟨_, M.characterAut_weylGroupEquiv
        ⟨w, weylGroupOfFixedPoints_le_weylGroup _ _ p.torus.surjective hw⟩⟩
    exact ⟨v, h.characterAut_mem_weylGroupOfFixedPoints_iff.mp hw, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact h.characterAut_mem_weylGroupOfFixedPoints hw

/-- **Every Weyl element that commutes with a pinned automorphism has a fixed representative.** An
automorphism of the character lattice is in the Weyl group of the fixed points of a pinned
automorphism exactly when it is in the Weyl group and commutes with the action of the pinned
automorphism. -/
theorem IsPinnedIso.mem_weylGroupOfFixedPoints_iff (h : M.IsPinnedIso M δ e)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} :
    w ∈ weylGroupOfFixedPoints e.hom.hom p.torus.coordinateMap.hom ↔
      w ∈ weylGroup p.torus.coordinateMap.hom p.torus.surjective ∧
        w.toMonoidHom.comp (M.characterAut δ).toMonoidHom =
          (M.characterAut δ).toMonoidHom.comp w.toMonoidHom := by
  refine ⟨fun hw ↦ ⟨weylGroupOfFixedPoints_le_weylGroup _ _ p.torus.surjective hw,
    comp_comm_of_mem_weylGroupOfFixedPoints p.torus.surjective h.coordinateMap_comp_hom hw⟩,
    fun ⟨hw, hc⟩ ↦ ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v : P.weylGroup, M.characterAut v = w :=
    ⟨_, M.characterAut_weylGroupEquiv ⟨w, hw⟩⟩
  exact h.characterAut_mem_weylGroupOfFixedPoints (comp_characterAut_eq_iff.mp hc)

end IsPinnedIso

/-! ### Actions that preserve a pinning -/

section PinnedAction

variable {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} (L : M.PinnedAction a) (q : Q)
include L

/-- **The Weyl group of the fixed points for an action that preserves a pinning.** The
automorphisms of the character lattice through which the rational points fixed by `q` act are those
of the Weyl elements that commute with `a q`. -/
theorem PinnedAction.weylGroupOfFixedPoints_eq_map :
    weylGroupOfFixedPoints ((L.coordinate q)⁻¹).asIso.hom.hom p.torus.coordinateMap.hom =
      (P.fixedWeylGroup (a q)).map (M.characterAut.comp P.weylGroup.subtype) := by
  rw [(L.isPinnedIso_coordinate_inv q).weylGroupOfFixedPoints_eq_map,
    RootPairing.fixedWeylGroup_inv]

/-- **Every Weyl element that commutes with the action has a fixed representative.** An automorphism
of the character lattice comes from a rational point fixed by `q` exactly when it is in the Weyl
group and commutes with the action of `q`. -/
theorem PinnedAction.mem_weylGroupOfFixedPoints_iff
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} :
    w ∈ weylGroupOfFixedPoints ((L.coordinate q)⁻¹).asIso.hom.hom p.torus.coordinateMap.hom ↔
      w ∈ weylGroup p.torus.coordinateMap.hom p.torus.surjective ∧
        w.toMonoidHom.comp (M.characterAut (a q : P.Aut)⁻¹).toMonoidHom =
          (M.characterAut (a q : P.Aut)⁻¹).toMonoidHom.comp w.toMonoidHom :=
  (L.isPinnedIso_coordinate_inv q).mem_weylGroupOfFixedPoints_iff

end PinnedAction

end TauCeti.SplitMaximalTorus.RootModel
