/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.HomologyLift
public import TauCeti.Geometry.Symplectic.Floer.Seamed.TorusClassCover

/-!
# Loops of constant sections and the torsion of the group of swept classes

For the identity of a space `F`, the seamed paths are the free loops of `F`, the mapping torus is
`F × S¹`, and the constant path `x` at a point of `F` is a seamed path. A loop `g` of `F` at `x₀`
therefore gives a loop `s ↦ (t ↦ g s)` of constant seamed paths at the constant path at `x₀`. It
sweeps out the torus `(t, s) ↦ [g s, t]` in the mapping torus, whose class lies in the group

`H ⊆ H₂(Y_id; ℤ)`

of classes swept out by loops of seamed paths at that constant path
(`TauCeti.Floer.seamedTorusClassGroup`). For a path-connected `F` these classes depend only on the
class of `g` in `H₁(F; ℤ)`, through the degree-one Hurewicz theorem, and assemble into a
homomorphism `H₁(F; ℤ) → H` (`TauCeti.Floer.constSectionTorusClass`). The Wang boundary of the
mapping torus sends the class swept out by `g` back to the class of its loop of start points,
which is `g` itself (`TauCeti.SeamedPath.torusWangSign_smul_wangδ_torusClassHom_ofMul_mk`). So
this homomorphism is split by the Wang boundary, up to the sign `torusWangSign`
(`TauCeti.Floer.torusWangSign_smul_wangδ_constSectionTorusClass`), and in particular injective.

Hence `H` retains the torsion of `H₁(F; ℤ)`: a class of finite order `m` in `H₁(F; ℤ)` is swept
out, as a class of the same order `m` in `H`, by a loop of constant sections
(`TauCeti.Floer.addOrderOf_constSectionTorusClass`). If `H₁(F; ℤ)` has a nonzero element of finite
order, then `H` is not torsion-free
(`TauCeti.Floer.not_isAddTorsionFree_seamedTorusClassGroup_refl`), and every homomorphism from `H`
to `ℝ` or to `ℤ`, such as a period or an index character of Floer–Novikov theory, vanishes on
these nonzero classes, since those groups are torsion-free. Replacing `H` by its quotient by
torsion would lose them. For instance, for a closed four-manifold `F` with `H₁(F; ℤ) = ℤ/2`, such
as an Enriques surface, the loop of constant sections along a loop representing the nontrivial
class sweeps out a class of order two in `H`.

## Main definitions

* `TauCeti.Floer.constSectionTorusClass x₀`: the homomorphism `H₁(F; ℤ) → H` sending the class of
  a loop `g` at `x₀` to the class of the torus swept out by the constant sections along `g`.

## Main results

* `TauCeti.Floer.coe_constSectionTorusClass_loopClass`: the class of a loop goes to the class of
  the torus swept out by the constant sections along it.
* `TauCeti.Floer.torusWangSign_smul_wangδ_constSectionTorusClass`: the Wang boundary splits the
  homomorphism, up to the sign `torusWangSign`.
* `TauCeti.Floer.constSectionTorusClass_injective`: the homomorphism is injective.
* `TauCeti.Floer.addOrderOf_constSectionTorusClass`: it preserves additive orders, so every
  torsion class of `H₁(F; ℤ)` is swept out by a torsion class of `H` of the same order.
* `TauCeti.Floer.not_isAddTorsionFree_seamedTorusClassGroup_refl`: `H` is not torsion-free when
  `H₁(F; ℤ)` is not.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38, for the Wang sequence of a fibration over a circle.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti.HurewiczOne
open scoped unitInterval Topology.Homotopy

namespace TauCeti.Floer

variable {F : Type} [TopologicalSpace F] [PathConnectedSpace F] (x₀ : F)

/-- The constant seamed paths of the identity, as a map into the path component of the constant
path at `x₀`, which contains all of them because `F` is path-connected. -/
private def constSectionMap :
    C(F, pathComponent (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x₀ rfl)) :=
  let c : C(F, SeamedPath ⇑(Homeomorph.refl F)) := ⟨fun x ↦ SeamedPath.const x rfl,
    (continuous_subtypeVal.comp ((SeamedPath.fixedPointsHomeomorph _).continuous.comp
      (continuous_id.subtype_mk fun x ↦ (rfl : Function.IsFixedPt (Homeomorph.refl F) x)))).congr
        fun _ ↦ SeamedPath.fixedPointsHomeomorph_apply _⟩
  ⟨fun x ↦ ⟨c x, ⟨(PathConnectedSpace.somePath x₀ x).map c.continuous⟩⟩,
    c.continuous.subtype_mk _⟩

/-- The torus class of the loop of constant sections along a loop of `F` at `x₀`, as a
homomorphism on the fundamental group of `F`. -/
private def constSectionLoopHom :
    FundamentalGroup F x₀ →*
      Multiplicative (seamedTorusClassGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x₀ rfl))
    :=
  (AddMonoidHom.toMultiplicativeRight
      (seamedTorusClass (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x₀ rfl))).comp
    ((HomotopyGroup.mapHom (x := x₀) (constSectionMap x₀) rfl).comp
      (HomotopyGroup.pi1MulEquivFundamentalGroup (x := x₀)).symm.toMonoidHom)

/-- On the class of a loop `γ`, the homomorphism is the torus class of the loop of constant
sections along the cube loop of `γ`. -/
private theorem toAdd_constSectionLoopHom_fromPath (γ : Path x₀ x₀) :
    (constSectionLoopHom x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd =
      seamedTorusClass (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x₀ rfl) (Additive.ofMul
        ⟦GenLoop.map (constSectionMap x₀) rfl ((genLoopEquivOfUnique (Fin 1)).symm γ)⟧) := by
  -- `pi1MulEquivFundamentalGroup` and `HomotopyGroup.map` are computed on representatives
  -- (`HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk`, `HomotopyGroup.map_mk`).
  (rfl)

/-- **The swept classes of loops of constant sections.** For the identity of a path-connected
space `F` and a point `x₀`, the homomorphism `H₁(F; ℤ) → H` to the group of classes swept out by
loops of seamed paths at the constant path at `x₀`, sending the class of a loop `g` at `x₀` to the
class of the torus `(t, s) ↦ [g s, t]` swept out by the constant sections along `g`
(`TauCeti.Floer.coe_constSectionTorusClass_loopClass`). -/
def constSectionTorusClass :
    ((singularChains ℤ).obj (TopCat.of F)).homology 1 →+
      seamedTorusClassGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x₀ rfl) :=
  homologyLift x₀ (constSectionLoopHom x₀)

/-- **The class of a loop goes to the class of the torus swept out by its constant sections.** Let
`γ` be a loop of `F` at `x₀`, and let `ℓ` be the circle of constant seamed paths along it,
`ℓ [s] = (t ↦ γ s)`. Then the class of `γ` in `H₁(F; ℤ)` goes to the class of the torus
`(t, s) ↦ [γ s, t]` that `ℓ` sweeps out in the mapping torus of the identity. -/
theorem coe_constSectionTorusClass_loopClass (γ : Path x₀ x₀)
    (ℓ : C(UnitAddCircle, SeamedPath ⇑(Homeomorph.refl F)))
    (hℓ : ∀ s t : I, (ℓ (s : ℝ)).val t = γ s) :
    (constSectionTorusClass x₀ (H₁AddEquivHomology ℤ (TopCat.of F) (loopClass ℤ γ)) :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (MappingTorus (Homeomorph.refl F)))) =
      ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily (Homeomorph.refl F) ℓ).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1) := by
  rw [constSectionTorusClass, homologyLift_H₁AddEquivHomology_loopClass,
    toAdd_constSectionLoopHom_fromPath, coe_seamedTorusClass, seamedTorusClassHom_apply]
  -- The image of the class of the cube loop in the seamed paths is the class of its image
  -- (`HomotopyGroup.map_mk`, by definition).
  exact SeamedPath.torusClassHom_ofMul_mk_eq_singularHomologyMap _
    (GenLoop.map ⟨Subtype.val, continuous_subtypeVal⟩ rfl
      (GenLoop.map (constSectionMap x₀) rfl ((genLoopEquivOfUnique (Fin 1)).symm γ))) ℓ
    fun s ↦ by
      rw [GenLoop.map_apply, GenLoop.map_apply, GenLoop.genLoopEquivOfUnique_symm_apply]
      exact SeamedPath.ext fun t ↦ (hℓ s t).trans (SeamedPath.const_apply _ _ t).symm

/-- **The Wang boundary splits the swept classes of loops of constant sections.** For the identity
of a path-connected space `F`, the Wang boundary `H₂(Y_id; ℤ) → H₁(F; ℤ)` of the mapping torus,
multiplied by the sign `torusWangSign`, sends the class swept out by the constant sections along a
loop back to the class of the loop. -/
theorem torusWangSign_smul_wangδ_constSectionTorusClass
    (x : ((singularChains ℤ).obj (TopCat.of F)).homology 1) :
    MappingTorus.torusWangSign • (MappingTorus.wangδ (Homeomorph.refl F) (ModuleCat.of ℤ ℤ) 1).hom
      (constSectionTorusClass x₀ x).val = x := by
  -- Every class of `H₁(F; ℤ)` is the class of a loop at `x₀`, by the Hurewicz theorem.
  obtain ⟨b, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of F) x₀ (.refl ℤ)).surjective x
  obtain ⟨a, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of b
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x₀ x₀, FundamentalGroup.fromPath (.mk γ) = a :=
    ⟨_, FundamentalGroup.fromPath_mk_out a⟩
  rw [hurewiczHomologyAddEquiv_ofMul_of_mk]
  obtain ⟨g, hg⟩ := GenLoop.exists_unitAddCircle_apply_eq
    ((genLoopEquivOfUnique (Fin 1)).symm γ)
  -- The circle of constant sections along `g` sweeps out the class of `γ`, whose Wang boundary is
  -- the class of the loop of start points, the loop `g` itself.
  let ℓ : C(UnitAddCircle, SeamedPath ⇑(Homeomorph.refl F)) :=
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(_, SeamedPath ⇑(Homeomorph.refl F))).comp
      ((constSectionMap x₀).comp g)
  have hsweep := coe_constSectionTorusClass_loopClass x₀ γ ℓ fun s t ↦
    (SeamedPath.const_apply _ _ t).trans (hg s)
  rw [hsweep,
    SeamedPath.torusWangSign_smul_wangδ_singularHomologyMap_sectionFamily_comp_prodSwap _ ℓ g
      fun s ↦ SeamedPath.const_apply _ _ 0,
    AddCircle.fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  rw [Path.map_coe, Function.comp_apply, AddCircle.zsmulLoop_zero_apply_eq_coe]
  simpa using hg t

/-- The swept classes of loops of constant sections are injective on `H₁(F; ℤ)`: the Wang boundary
recovers the class of the loop. -/
theorem constSectionTorusClass_injective : Function.Injective (constSectionTorusClass x₀) :=
  fun x y hxy ↦ by
    rw [← torusWangSign_smul_wangδ_constSectionTorusClass x₀ x,
      ← torusWangSign_smul_wangδ_constSectionTorusClass x₀ y, hxy]

/-- **The group of swept classes retains the torsion of `H₁(F; ℤ)`.** For the identity of a
path-connected space `F`, the class swept out by the constant sections along a loop has the same
additive order as the class of the loop in `H₁(F; ℤ)`. -/
theorem addOrderOf_constSectionTorusClass
    (x : ((singularChains ℤ).obj (TopCat.of F)).homology 1) :
    addOrderOf (constSectionTorusClass x₀ x) = addOrderOf x :=
  addOrderOf_injective _ (constSectionTorusClass_injective x₀) x

/-- **The group of swept classes is not torsion-free when `H₁(F; ℤ)` is not.** For the identity of
a path-connected space `F` and a point `x₀`, if `H₁(F; ℤ)` has a nonzero element of finite order,
then so does the group `H` of classes swept out by loops of seamed paths at the constant path at
`x₀`. -/
theorem not_isAddTorsionFree_seamedTorusClassGroup_refl
    {x : ((singularChains ℤ).obj (TopCat.of F)).homology 1} (hx₀ : x ≠ 0)
    (hx : IsOfFinAddOrder x) :
    ¬ IsAddTorsionFree (seamedTorusClassGroup (SeamedPath.const (φ := ⇑(Homeomorph.refl F)) x₀
      rfl)) := by
  intro h
  refine hx₀ ((map_eq_zero_iff _ (constSectionTorusClass_injective x₀)).1 ?_)
  exact ((constSectionTorusClass x₀).isOfFinAddOrder hx).eq_zero'

end TauCeti.Floer
