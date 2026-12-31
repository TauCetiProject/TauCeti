/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Torsor.Quotient
public import TauCeti.CategoryTheory.Groupoid.Torsor
public import TauCeti.Geometry.Symplectic.Floer.Cap.Basic
public import TauCeti.Geometry.Symplectic.Floer.SphericalPeriodGroup
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.PathSpace.Prepend
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace.Reversal

/-!
# Caps of contractible loops

Let `γ` be a loop in a space `X` based at `x`. A *raw cap* of `γ` (`TauCeti.Floer.RawCap γ`) is a
homotopy class, relative to its endpoints, of paths `s ↦ D_s` in the loop space `Ω X x` from
`D_0 = γ` to the constant loop `D_1`. Such a path is the map `(s, t) ↦ D_s t` of the square whose
bottom edge is `γ` and whose three other edges go to `x`; that is, a disc bounding `γ`. A homotopy
of such paths is a homotopy of discs relative to the boundary. The raw caps are the
morphisms from `γ` to the constant loop in the fundamental groupoid of `Ω X x`, so:

* `γ` has a raw cap exactly when it is null-homotopic (`TauCeti.Floer.RawCap.nonempty_iff`).
* Gluing a sphere at the centre of a disc is postcomposition with a loop of loops at the
  constant loop. By `HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`, these loops of loops
  form `π₂(X, x)`. Two raw caps differ by a unique sphere, so the raw caps of a contractible
  loop form a torsor under `π₂(X, x)`
  (`TauCeti.Floer.RawCap.instAddTorsor`, from `CategoryTheory.End.torsorRight`). Here
  `D' -ᵥ D` is the sphere obtained by running `D` backwards from the centre to `γ` and then
  `D'` from `γ` back to the centre. If `π₂(X, x)` is trivial, as on an aspherical space, a loop
  therefore has at most one raw cap.
* A homotopy of loops `p` from `γ₁` to `γ₂`, which is a cylinder whose seam stays at `x`, glues
  to a cap `D` of `γ₂` and gives the cap `p ≫ D` of `γ₁`. This commutes with gluing spheres and
  preserves differences of caps (`TauCeti.Floer.RawCap.comp_vadd`,
  `TauCeti.Floer.RawCap.comp_vsub_comp`).
* A homotopy of loops `u` from `γ₀` to `γ₁.trans γ₂`, a pair of pants with inputs `γ₁`, `γ₂` and
  output `γ₀`, glues caps `D₁` of `γ₁` and `D₂` of `γ₂` to the cap
  `TauCeti.Floer.RawCap.glue₂ u D₁ D₂` of `γ₀`: follow `u`, then concatenate `D₁` and `D₂`
  pointwise in the loop space. Gluing a sphere to either input glues it to the output
  (`TauCeti.Floer.RawCap.glue₂_vadd_left`, `TauCeti.Floer.RawCap.glue₂_vadd_right`), because
  concatenating every loop of a loop of loops with the constant loop does not change its class
  (`Path.Homotopic.Quotient.cast_map_trans_prod_refl`).
* Reversing every loop of a cap `D` of `γ` gives the **reflected cap**
  `TauCeti.Floer.RawCap.reflect D` of the reversed loop `γ.symm`, the disc `(s, t) ↦ D_s (1 - t)`.
  Reversing the loops of a double loop inverts its class in `π₂(X, x)`
  (`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm`), so reflection turns
  gluing a sphere `a` into gluing `-a` (`TauCeti.Floer.RawCap.reflect_vadd`), and it is a bijection
  of raw caps (`TauCeti.Floer.RawCap.reflect_bijective`).

Capped Hamiltonian Floer theory works with caps modulo spheres of zero symplectic area and zero
first Chern number. For homomorphisms `ω` and `c` on `H₂(X; ℤ)`, the *cap classes* of `γ`
(`TauCeti.Floer.SphericalCapClass ω c γ`) are the raw caps modulo spheres whose Hurewicz classes
lie in the joint kernel of `ω` and `c`. On a path-connected space every class of the period
group `Γ = TauCeti.Floer.SphericalPeriodGroup ω c` is the class of a sphere at `x`. So the cap
classes of a contractible loop form a torsor under `Γ`
(`TauCeti.Floer.SphericalCapClass.instAddTorsor`), with
`SphericalCapClass.mk D' -ᵥ SphericalCapClass.mk D` the class of the sphere `D' -ᵥ D`. When `Γ` is
trivial, as on a symplectically aspherical target with first Chern class vanishing on spheres, a
loop has at most one cap class, so capping carries no information. The group
`Γ` does not depend on the base point. This gives one common coefficient group acting on the
caps of all the contractible orbits of a Hamiltonian, whose based loops have different base
points. Gluing a homotopy of loops descends to cap classes
(`TauCeti.Floer.SphericalCapClass.glue`) and commutes with recapping. So does gluing along a pair
of pants (`TauCeti.Floer.SphericalCapClass.glue₂`), which is equivariant in each input: these are
the hypotheses of the product-class laws of `TauCeti.Geometry.Symplectic.Floer.Cap.Basic`, such
as `TauCeti.Floer.productClass_eq_add_sub`. The product class of the classes of caps `D₁`, `D₂`,
`D₀` is the class of the sphere `D₀ -ᵥ RawCap.glue₂ u D₁ D₂`
(`TauCeti.Floer.SphericalCapClass.productClass_glue₂_mk`). Functions on raw caps that
obey a recapping law descend to cap classes (`TauCeti.Floer.SphericalCapClass.lift`); this is how
the action and the grading of a capped orbit descend. Reflection descends to cap classes as well
(`TauCeti.Floer.SphericalCapClass.reflect`), turning recapping by `g` into recapping by `-g`
(`TauCeti.Floer.SphericalCapClass.reflect_vadd`).

The torsors constructed here satisfy the hypotheses of the cap-class API of
`TauCeti.Geometry.Symplectic.Floer.Cap.Basic`, such as `TauCeti.Floer.productClass` and
`TauCeti.Floer.eq_iff_action_eq_and_index_eq`, with the abstract torsors there replaced by the
cap classes of actual loops.

## Main definitions

* `TauCeti.Floer.RawCap γ`: the homotopy classes of discs bounding the loop `γ`.
* `TauCeti.Floer.RawCap.instAddTorsor`: for a null-homotopic loop, the raw caps form a torsor under
  `π₂(X, x)`.
* `TauCeti.Floer.RawCap.glue₂`, `TauCeti.Floer.SphericalCapClass.glue₂`: gluing caps of the inputs
  of a pair of pants to a cap of its output.
* `TauCeti.Floer.RawCap.reflect`, `TauCeti.Floer.SphericalCapClass.reflect`: the reflected cap of
  the reversed loop.
* `TauCeti.Floer.SphericalCapClass ω c γ`: the cap classes of `γ` with respect to `ω` and `c`.
* `TauCeti.Floer.SphericalCapClass.instAddTorsor`: on a path-connected space, the cap classes of a
  null-homotopic loop form a torsor under the spherical period group.
* `TauCeti.Floer.SphericalCapClass.glue`: gluing a homotopy of loops to cap classes, a bijection
  `TauCeti.Floer.SphericalCapClass.glueEquiv`.
* `TauCeti.Floer.SphericalCapClass.congrLoop`: the cap classes of two loops with the same values
  and propositionally equal base points are identified; the identification is transitive
  (`TauCeti.Floer.SphericalCapClass.congrLoop_trans`), preserves differences
  (`TauCeti.Floer.SphericalCapClass.congrLoop_vsub_congrLoop`) and commutes with reflection
  (`TauCeti.Floer.SphericalCapClass.reflect_congrLoop`).
* `TauCeti.Floer.SphericalCapClass.lift`: the descent of a function on raw caps obeying a recapping
  law.

## Main results

* `TauCeti.Floer.RawCap.nonempty_iff`: a loop has a raw cap exactly when it is null-homotopic.
* `TauCeti.Floer.RawCap.comp_vadd`, `TauCeti.Floer.RawCap.comp_vsub_comp`: gluing a homotopy of
  loops commutes with gluing spheres and preserves differences of caps.
* `TauCeti.Floer.SphericalCapClass.mk_eq_mk_iff`: two raw caps have the same class exactly when
  the sphere by which they differ has zero area and zero first Chern number.
* `TauCeti.Floer.RawCap.bijective_of_vadd`, `TauCeti.Floer.SphericalCapClass.bijective_of_vsub`:
  maps of raw caps and of cap classes compatible with the torsor structures are bijections.
* `TauCeti.Floer.SphericalCapClass.ofHomotopyGroup_vadd_mk`,
  `TauCeti.Floer.SphericalCapClass.mk_vsub_mk`: the torsor structure on cap classes is computed on
  raw caps.
* `TauCeti.Floer.SphericalCapClass.glue_id`, `TauCeti.Floer.SphericalCapClass.glue_comp`: gluing is
  functorial in the homotopy of loops.
* `TauCeti.Floer.SphericalCapClass.glue_vadd`, `TauCeti.Floer.SphericalCapClass.glue_vsub_glue`,
  `TauCeti.Floer.SphericalCapClass.lift_vadd`: gluing and descended functions obey the recapping
  laws.
* `TauCeti.Floer.RawCap.glue₂_vadd_left`, `TauCeti.Floer.RawCap.glue₂_vadd_right`,
  `TauCeti.Floer.SphericalCapClass.glue₂_vadd_left`,
  `TauCeti.Floer.SphericalCapClass.glue₂_vadd_right`: gluing along a pair of pants is equivariant
  in each input.
* `TauCeti.Floer.RawCap.reflect_vadd`, `TauCeti.Floer.RawCap.reflect_vsub_reflect`,
  `TauCeti.Floer.SphericalCapClass.reflect_vadd`,
  `TauCeti.Floer.SphericalCapClass.reflect_vsub_reflect`: reflection reverses recapping and the
  differences of caps.
* `TauCeti.Floer.RawCap.reflect_comp`, `TauCeti.Floer.SphericalCapClass.reflect_glue`: reflection
  turns gluing a homotopy of loops into gluing the homotopy of reversed loops.
* `TauCeti.Floer.RawCap.reflect_bijective`, `TauCeti.Floer.SphericalCapClass.reflect_bijective`:
  reflection is a bijection onto the caps of the reversed loop.
* `TauCeti.Floer.RawCap.reflect_reflect`, `TauCeti.Floer.SphericalCapClass.reflect_reflect`:
  reflection is an involution, up to `Path.symm_symm`.
* `TauCeti.Floer.SphericalCapClass.productClass_glue₂_mk`: the product class of actual caps is the
  class of the sphere by which the output cap differs from the glued cap.
* `TauCeti.Floer.SphericalCapClass.existsUnique_zsmul_vadd_eq`: when a nonzero class `σ` generates
  the period group, any two cap classes of a contractible loop differ by a unique multiple of `σ`.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on capped loops and the covering of the space of
  contractible loops.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology, on capped periodic orbits.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy

namespace TauCeti.Floer

section Raw

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The **raw caps** of a loop `γ` based at `x`: the homotopy classes, relative to the endpoints,
of paths in the loop space `Ω X x` from `γ` to the constant loop. Such a path `s ↦ D_s` is a disc
`(s, t) ↦ D_s t` bounding `γ`, and its homotopy class is the class of the disc relative to its
boundary. They are the morphisms from `γ` to the constant loop in the fundamental groupoid of
`Ω X x`; it is an abbreviation so that the groupoid structure applies to raw caps directly. In
particular a homotopy of loops `p` from `γ₁` to `γ₂`, which is a cylinder whose seam stays at `x`,
glues to a raw cap `D` of `γ₂` to give the raw cap `p ≫ D` of `γ₁`. -/
abbrev RawCap (γ : Ω X x) : Type _ :=
  (⟨γ⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨Path.refl x⟩

namespace RawCap

variable {γ γ₀ γ₁ γ₂ : Ω X x}

/-- **A loop has a raw cap exactly when it is null-homotopic.** -/
theorem nonempty_iff : Nonempty (RawCap γ) ↔ γ.Homotopic (Path.refl x) := by
  rw [← Path.joined_iff_homotopic]
  exact ⟨fun ⟨D⟩ => ⟨D.out⟩, fun ⟨D⟩ => ⟨Path.Homotopic.Quotient.mk D⟩⟩

/-- **If the fundamental group at `x` is trivial, every loop at `x` has a raw cap.** This covers
every simply connected space. -/
instance [Subsingleton (FundamentalGroup X x)] : Nonempty (RawCap γ) :=
  nonempty_iff.2 <| Quotient.exact <| congrArg FundamentalGroup.toPath <|
    Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl x⟧)

/-- Gluing a sphere `a ∈ π₂(X, x)` at the centre of a disc: `a +ᵥ D` is `D` followed by the loop
of loops at the constant loop corresponding to `a`. -/
instance instAddAction : AddAction (Additive (π_ 2 X x)) (RawCap γ) where
  vadd a D := fundamentalGroupLoopSpaceMulEquiv.symm a.toMul • D
  -- unfold `+ᵥ` to the action of the vertex group by postcomposition
  zero_vadd D := by
    change fundamentalGroupLoopSpaceMulEquiv.symm (Additive.toMul 0) • D = D
    rw [toMul_zero, _root_.map_one, one_smul]
  add_vadd a b D := by
    change fundamentalGroupLoopSpaceMulEquiv.symm (Additive.toMul (a + b)) • D = _ • _ • D
    rw [toMul_add, _root_.map_mul, mul_smul]

theorem vadd_def (a : Additive (π_ 2 X x)) (D : RawCap γ) :
    a +ᵥ D = D ≫ (fundamentalGroupLoopSpaceMulEquiv.symm a.toMul).asHom :=
  (rfl)

/-- The sphere `D' -ᵥ D` by which two raw caps differ: `D` run backwards, followed by `D'`. -/
instance instVSub : VSub (Additive (π_ 2 X x)) (RawCap γ) where
  vsub D' D := .ofMul <| fundamentalGroupLoopSpaceMulEquiv (D' /ₛ D)

theorem vsub_def (D' D : RawCap γ) :
    D' -ᵥ D = .ofMul (fundamentalGroupLoopSpaceMulEquiv (D' /ₛ D)) :=
  (rfl)

/-- **The raw caps of a contractible loop form a torsor under `π₂(X, x)`.** Any two discs bounding
`γ` differ by a unique sphere glued at the centre. -/
instance instAddTorsor [Nonempty (RawCap γ)] : AddTorsor (Additive (π_ 2 X x)) (RawCap γ) where
  vsub_vadd' D' D := by
    rw [vadd_def, vsub_def, toMul_ofMul, MulEquiv.symm_apply_apply, ← End.smul_right, sdiv_smul]
  vadd_vsub' a D := by
    rw [vadd_def, vsub_def, ← End.smul_right, smul_sdiv, MulEquiv.apply_symm_apply, ofMul_toMul]

/-- **An equivariant map of raw caps is a bijection.** A map `f` from the raw caps of `γ` to those
of a loop `γ'` that moves glued spheres along a bijection `φ` of the second homotopy groups is a
bijection, provided `γ` has a raw cap whenever `γ'` does. -/
theorem bijective_of_vadd {Y : Type*} [TopologicalSpace Y] {y : Y} {γ' : Ω Y y}
    {f : RawCap γ → RawCap γ'} {φ : Additive (π_ 2 X x) → Additive (π_ 2 Y y)}
    (hφ : Function.Bijective φ) (hf : ∀ a D, f (a +ᵥ D) = φ a +ᵥ f D)
    (hne : Nonempty (RawCap γ') → Nonempty (RawCap γ)) : Function.Bijective f := by
  refine ⟨fun D D' h => ?_, fun D' => ?_⟩
  · have : Nonempty (RawCap γ) := ⟨D⟩
    have : Nonempty (RawCap γ') := ⟨f D⟩
    -- `φ` sends the difference `D -ᵥ D'` to `f D -ᵥ f D' = 0`, and `0` to `0`
    have hvsub (D₁ D₂ : RawCap γ) : φ (D₁ -ᵥ D₂) = f D₁ -ᵥ f D₂ := by
      rw [← vadd_vsub (φ (D₁ -ᵥ D₂)) (f D₂), ← hf, vsub_vadd]
    refine eq_of_vsub_eq_zero (hφ.1 ?_)
    rw [hvsub, h, vsub_self, ← vsub_self D', hvsub, vsub_self]
  · obtain ⟨D₀⟩ := hne ⟨D'⟩
    have : Nonempty (RawCap γ) := ⟨D₀⟩
    have : Nonempty (RawCap γ') := ⟨D'⟩
    obtain ⟨a, ha⟩ := hφ.2 (D' -ᵥ f D₀)
    exact ⟨a +ᵥ D₀, by rw [hf, ha, vsub_vadd]⟩

/-- **If `π₂(X, x)` is trivial, a loop has at most one raw cap**: two discs bounding it differ by a
sphere, which is null-homotopic. This holds on aspherical spaces such as tori. -/
instance [Subsingleton (π_ 2 X x)] : Subsingleton (RawCap γ) where
  allEq D D' := by
    have : Nonempty (RawCap γ) := ⟨D⟩
    exact ((AddTorsor.subsingleton_iff (Additive (π_ 2 X x)) (RawCap γ)).1 inferInstance).elim D D'

/-- Gluing a homotopy of loops to a cap commutes with gluing spheres at the centre. -/
@[simp]
theorem comp_vadd (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) (a : Additive (π_ 2 X x))
    (D : RawCap γ₂) : p ≫ (a +ᵥ D) = a +ᵥ (p ≫ D) := by
  simp only [vadd_def, Category.assoc]

/-- Gluing a homotopy of loops to caps preserves the sphere by which they differ. -/
@[simp]
theorem comp_vsub_comp (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (D' D : RawCap γ₂) : (p ≫ D' : RawCap γ₁) -ᵥ (p ≫ D) = D' -ᵥ D := by
  have : Nonempty (RawCap γ₁) := ⟨p ≫ D⟩
  have : Nonempty (RawCap γ₂) := ⟨D⟩
  have h := vadd_vsub (D' -ᵥ D) (p ≫ D : RawCap γ₁)
  rwa [← comp_vadd, vsub_vadd] at h

/-- **Gluing caps along a pair of pants.** A homotopy of loops `u` from `γ₀` to the concatenation
`γ₁.trans γ₂`, a pair of pants with inputs `γ₁`, `γ₂` and output `γ₀`, glues raw caps `D₁` of
`γ₁` and `D₂` of `γ₂` to a raw cap of `γ₀`: follow `u`, then concatenate `D₁` and `D₂` pointwise
in the loop space, ending at the concatenation of the constant loop with itself, which is the
constant loop. -/
def glue₂ (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) : RawCap γ₀ :=
  u ≫ ((Path.Homotopic.prod D₁ D₂).map
    ⟨fun ρ : Path x x × Path x x => ρ.1.trans ρ.2, Path.continuous_trans⟩).cast rfl
      Path.refl_trans_refl.symm

theorem glue₂_def (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    glue₂ u D₁ D₂ = u ≫ ((Path.Homotopic.prod D₁ D₂).map
      ⟨fun ρ : Path x x × Path x x => ρ.1.trans ρ.2, Path.continuous_trans⟩).cast rfl
        Path.refl_trans_refl.symm :=
  (rfl)

/-- Gluing a sphere to the cap of the first input of a pair of pants glues it to the glued cap of
the output. -/
@[simp]
theorem glue₂_vadd_left (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (a : Additive (π_ 2 X x)) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    glue₂ u (a +ᵥ D₁) D₂ = a +ᵥ glue₂ u D₁ D₂ := by
  rw [vadd_def, vadd_def, glue₂_def, glue₂_def]
  refine (congrArg (u ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  conv_lhs => rw [FundamentalGroupoid.comp_eq, ← Path.Homotopic.Quotient.trans_refl D₂,
    ← Path.Homotopic.comp_prod_eq_prod_comp,
    Path.Homotopic.Quotient.map_trans_cast _ _ rfl Path.refl_trans_refl.symm
      Path.refl_trans_refl.symm]
  exact congrArg _ (Path.Homotopic.Quotient.cast_map_trans_prod_refl _)

/-- Gluing a sphere to the cap of the second input of a pair of pants glues it to the glued cap
of the output. -/
@[simp]
theorem glue₂_vadd_right (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (a : Additive (π_ 2 X x)) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    glue₂ u D₁ (a +ᵥ D₂) = a +ᵥ glue₂ u D₁ D₂ := by
  rw [vadd_def, vadd_def, glue₂_def, glue₂_def]
  refine (congrArg (u ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  conv_lhs => rw [FundamentalGroupoid.comp_eq, ← Path.Homotopic.Quotient.trans_refl D₁,
    ← Path.Homotopic.comp_prod_eq_prod_comp,
    Path.Homotopic.Quotient.map_trans_cast _ _ rfl Path.refl_trans_refl.symm
      Path.refl_trans_refl.symm]
  exact congrArg _ (Path.Homotopic.Quotient.cast_map_trans_refl_prod _)

/-- **The reflected raw cap.** A raw cap `D` of `γ`, a path `s ↦ D_s` in the loop space from `γ` to
the constant loop, reflects to the raw cap `s ↦ D_s.symm` of the reversed loop `γ.symm`: the image
of `D` under the reversal of loops, which fixes the constant loop. As a disc it is
`(s, t) ↦ D_s (1 - t)`. -/
def reflect (D : RawCap γ) : RawCap γ.symm :=
  (FundamentalGroupoid.map ⟨Path.symm, Path.continuous_symm⟩).map D

/-- The reflected raw cap of the class of a path in the loop space is the class of the path of
reversed loops. -/
theorem reflect_mk (p : Path γ (Path.refl x)) :
    reflect (Path.Homotopic.Quotient.mk p : RawCap γ) =
      Path.Homotopic.Quotient.mk ((p.map Path.continuous_symm).cast rfl Path.refl_symm.symm) :=
  (rfl)

/-- **Reflection reverses the spheres glued to a cap.** Gluing a sphere `a` to a raw cap and then
reflecting is gluing `-a` to the reflected cap: reversing the loops of a double loop inverts its
class in `π₂(X, x)`. -/
@[simp]
theorem reflect_vadd (a : Additive (π_ 2 X x)) (D : RawCap γ) :
    reflect (a +ᵥ D) = -a +ᵥ reflect D := by
  obtain ⟨β, hβ⟩ := fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_surjective (X := X) (x := x)
    a.toMul
  rw [vadd_def, vadd_def, reflect, Functor.map_comp, reflect, toMul_neg, ← hβ,
    ← fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply]
  -- Both sides are the class of the double loop of reversed loops: the image of a class under
  -- `FundamentalGroupoid.map` is by definition the class of the image path.
  rfl

/-- Reflection preserves differences of raw caps up to sign: the sphere by which two reflected
caps differ is the reverse of the sphere by which the caps differ. -/
@[simp]
theorem reflect_vsub_reflect (D' D : RawCap γ) : reflect D' -ᵥ reflect D = -(D' -ᵥ D) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  have : Nonempty (RawCap γ.symm) := ⟨reflect D⟩
  conv_lhs => rw [← vsub_vadd D' D, reflect_vadd]
  exact vadd_vsub _ _

/-- **Reflection commutes with gluing a cylinder.** Gluing a homotopy of loops `p` to a raw cap and
then reflecting is gluing the homotopy of reversed loops to the reflected cap. -/
@[simp]
theorem reflect_comp (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) (D : RawCap γ₂) :
    reflect (p ≫ D) = (p.map ⟨Path.symm, Path.continuous_symm⟩ :
      (⟨γ₁.symm⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂.symm⟩) ≫ reflect D :=
  Functor.map_comp _ _ _

/-- Reflection is a bijection from the raw caps of `γ` to those of the reversed loop `γ.symm`. -/
theorem reflect_bijective : Function.Bijective (reflect : RawCap γ → RawCap γ.symm) :=
  -- a raw cap of `γ.symm` reflects to a raw cap of `γ.symm.symm = γ`
  bijective_of_vadd (Equiv.neg _).bijective reflect_vadd fun ⟨D'⟩ ↦ by
    rw [← Path.symm_symm γ]
    exact ⟨reflect D'⟩

/-- **Reflection is an involution.** Reflecting a raw cap twice gives back the raw cap, read as a
raw cap of `γ.symm.symm`, which is `γ` only up to `Path.symm_symm`. -/
@[simp]
theorem reflect_reflect (D : RawCap γ) :
    reflect (reflect D) = eqToHom (congrArg FundamentalGroupoid.mk (Path.symm_symm γ)) ≫ D := by
  obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective D
  -- Composing with `eqToHom` along an equality of loops is casting the disc.
  have hcast : ∀ {γ' : Ω X x} (h : γ' = γ) (D : RawCap γ),
      eqToHom (congrArg FundamentalGroupoid.mk h) ≫ D = Path.Homotopic.Quotient.cast D h rfl := by
    rintro _ rfl D
    rw [eqToHom_refl, Category.id_comp, Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [reflect_mk, reflect_mk, hcast (Path.symm_symm γ), ← Path.Homotopic.Quotient.mk_cast]
  -- Every loop of the disc is reversed twice.
  exact congrArg _ (Path.ext (funext fun s ↦ by
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.symm_symm]))

end RawCap

end Raw

section Spherical

variable {X : Type} [TopologicalSpace X] {x : X}

variable (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ)

/-- The **cap classes** of a loop `γ` based at `x`, with respect to homomorphisms `ω` and `c` on
`H₂(X; ℤ)` (for a symplectic manifold, the symplectic area and the first Chern number): the raw
caps of `γ` modulo gluing spheres whose Hurewicz classes have zero area and zero first Chern
number. On a path-connected space, the cap classes of a null-homotopic loop form a torsor under
`SphericalPeriodGroup ω c`. -/
@[expose] def SphericalCapClass (γ : Ω X x) : Type :=
  AddAction.orbitRel.Quotient (SphericalPeriodGroup.ofHomotopyGroup ω c x).ker (RawCap γ)

namespace SphericalCapClass

variable {ω c} {γ γ₀ γ₁ γ₂ : Ω X x}

variable (ω c) in
/-- The cap class of a raw cap. -/
def mk (D : RawCap γ) : SphericalCapClass ω c γ :=
  Quotient.mk'' D

/-- The cap class of a raw cap is its class in the orbit quotient. -/
theorem mk_def (D : RawCap γ) : mk ω c D = Quotient.mk'' D :=
  (rfl)

theorem mk_surjective : Function.Surjective (mk ω c : RawCap γ → SphericalCapClass ω c γ) :=
  Quotient.mk''_surjective

@[elab_as_elim]
theorem induction_on {motive : SphericalCapClass ω c γ → Prop} (q : SphericalCapClass ω c γ)
    (h : ∀ D, motive (mk ω c D)) : motive q :=
  Quotient.inductionOn q h

/-- Two raw caps of a contractible loop have the same cap class exactly when the sphere by which
they differ has zero area and zero first Chern number. -/
theorem mk_eq_mk_iff {D D' : RawCap γ} :
    mk ω c D = mk ω c D' ↔
      ω (hurewiczIntHom X x 1 (D -ᵥ D')) = 0 ∧ c (hurewiczIntHom X x 1 (D -ᵥ D')) = 0 := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  refine Quotient.eq''.trans <| (AddAction.orbitRel.Quotient.orbitRel_iff_vsub_mem _).trans ?_
  rw [AddMonoidHom.mem_ker, PeriodGroup.ext_iff]
  simp

/-- The class of the period group by which two cap classes differ: the class of the sphere by
which representatives differ. -/
instance instVSub : VSub (SphericalPeriodGroup ω c) (SphericalCapClass ω c γ) where
  vsub q' q := Quotient.liftOn₂' q' q
    (fun D' D => SphericalPeriodGroup.ofHomotopyGroup ω c x (D' -ᵥ D))
    fun D₁ D₂ D₁' D₂' h h' => by
      have : Nonempty (RawCap γ) := ⟨D₁⟩
      simpa only [QuotientAddGroup.kerLift_mk] using
        congrArg (QuotientAddGroup.kerLift (SphericalPeriodGroup.ofHomotopyGroup ω c x))
          (AddAction.orbitRel.Quotient.mk_vsub_eq_mk_vsub _ h h')

/-- Two cap classes differ by the class of the sphere by which their representatives differ. -/
@[simp]
theorem mk_vsub_mk (D' D : RawCap γ) :
    mk ω c D' -ᵥ mk ω c D = SphericalPeriodGroup.ofHomotopyGroup ω c x (D' -ᵥ D) :=
  (rfl)

/-- Two cap classes are equal exactly when the class of the period group by which they differ is
zero. Unlike the torsor lemma `vsub_eq_zero_iff_eq`, this needs no path-connectedness. -/
protected theorem vsub_eq_zero_iff_eq {q' q : SphericalCapClass ω c γ} : q' -ᵥ q = 0 ↔ q' = q := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D => rw [mk_vsub_mk, mk_eq_mk_iff, PeriodGroup.ext_iff, map_zero, map_zero,
      SphericalPeriodGroup.area_ofHomotopyGroup, SphericalPeriodGroup.chern_ofHomotopyGroup]

/-- A cap class differs from itself by zero. Unlike the torsor lemma `vsub_self`, this needs no
path-connectedness. -/
@[simp]
protected theorem vsub_self (q : SphericalCapClass ω c γ) : q -ᵥ q = 0 :=
  SphericalCapClass.vsub_eq_zero_iff_eq.2 rfl

/-- Exchanging two cap classes negates the class of the period group by which they differ. Unlike
the torsor lemma `neg_vsub_eq_vsub_rev`, this needs no path-connectedness. -/
protected theorem neg_vsub_eq_vsub_rev (q' q : SphericalCapClass ω c γ) :
    -(q' -ᵥ q) = q -ᵥ q' := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D =>
    have : Nonempty (RawCap γ) := ⟨D⟩
    rw [mk_vsub_mk, mk_vsub_mk, ← map_neg, _root_.neg_vsub_eq_vsub_rev]

/-- The classes of the period group by which cap classes differ add up. Unlike the torsor lemma
`vsub_add_vsub_cancel`, this needs no path-connectedness. -/
@[simp]
protected theorem vsub_add_vsub_cancel (q₁ q₂ q₃ : SphericalCapClass ω c γ) :
    (q₁ -ᵥ q₂) + (q₂ -ᵥ q₃) = q₁ -ᵥ q₃ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  induction q₃ using induction_on with
  | h D₃ =>
    have : Nonempty (RawCap γ) := ⟨D₁⟩
    rw [mk_vsub_mk, mk_vsub_mk, mk_vsub_mk, ← map_add, _root_.vsub_add_vsub_cancel]

/-- **A map of cap classes covering a surjection of raw caps is a bijection** when it changes the
class by which two cap classes differ by a map `φ` of the period group vanishing only at zero. -/
theorem bijective_of_vsub {y : X} {γ' : Ω X y} {f : RawCap γ → RawCap γ'}
    {F : SphericalCapClass ω c γ → SphericalCapClass ω c γ'}
    (hF : ∀ D, F (mk ω c D) = mk ω c (f D)) (hf : Function.Surjective f)
    {φ : SphericalPeriodGroup ω c → SphericalPeriodGroup ω c} (hφ : ∀ B, φ B = 0 → B = 0)
    (hvsub : ∀ q' q, F q' -ᵥ F q = φ (q' -ᵥ q)) : Function.Bijective F := by
  refine ⟨fun q q' h => ?_, fun q' => ?_⟩
  · rw [← SphericalCapClass.vsub_eq_zero_iff_eq]
    exact hφ _ (by rw [← hvsub, h, SphericalCapClass.vsub_eq_zero_iff_eq])
  · induction q' using induction_on with | h D' =>
    obtain ⟨D, rfl⟩ := hf D'
    exact ⟨mk ω c D, hF D⟩

variable {A : Type*} [AddMonoid A]

/-- The descent to cap classes of a function `f` on raw caps obeying the recapping law
`f (a +ᵥ D) = φ [a] + f D` for a homomorphism `φ` on the period group, where `[a]` is the class of
the sphere `a`. The action and the grading of a capped orbit are of this form. -/
def lift (φ : SphericalPeriodGroup ω c →+ A) (f : RawCap γ → A)
    (hf : ∀ a D, f (a +ᵥ D) = φ (SphericalPeriodGroup.ofHomotopyGroup ω c x a) + f D) :
    SphericalCapClass ω c γ → A :=
  Quotient.lift (s := AddAction.orbitRel _ _) f fun D D' ⟨k, hk⟩ => by
    rw [← hk]
    simp only [AddSubgroup.vadd_def, hf, AddMonoidHom.mem_ker.1 k.property, map_zero, zero_add]

@[simp]
theorem lift_mk (φ : SphericalPeriodGroup ω c →+ A) (f : RawCap γ → A)
    (hf : ∀ a D, f (a +ᵥ D) = φ (SphericalPeriodGroup.ofHomotopyGroup ω c x a) + f D)
    (D : RawCap γ) : lift φ f hf (mk ω c D) = f D :=
  (rfl)

/-- Gluing a homotopy of loops `p` from `γ₁` to `γ₂` to cap classes of `γ₂` gives cap classes of
`γ₁`, computed on representatives by composition in the fundamental groupoid of the loop
space. -/
def glue (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    SphericalCapClass ω c γ₂ → SphericalCapClass ω c γ₁ :=
  Quotient.map' (p ≫ ·) fun _ D' ⟨k, hk⟩ =>
    ⟨k, by simp only [← hk, AddSubgroup.vadd_def, RawCap.comp_vadd]⟩

@[simp]
theorem glue_mk (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) (D : RawCap γ₂) :
    glue p (mk ω c D) = mk ω c (p ≫ D) :=
  (rfl)

/-- Gluing the constant homotopy of loops does nothing. -/
@[simp]
theorem glue_id (q : SphericalCapClass ω c γ) : glue (𝟙 _) q = q := by
  induction q using induction_on with
  | h D => rw [glue_mk, Category.id_comp]

/-- Gluing a composite homotopy of loops is gluing one after the other. -/
@[simp]
theorem glue_comp {γ₃ : Ω X x} (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (p' : (⟨γ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₃⟩) (q : SphericalCapClass ω c γ₃) :
    glue (p ≫ p') q = glue p (glue p' q) := by
  induction q using induction_on with
  | h D => rw [glue_mk, glue_mk, glue_mk, Category.assoc]

/-- Gluing a homotopy of loops `p` from `γ₁` to `γ₂` is a bijection from the cap classes of `γ₂`
to those of `γ₁`, with inverse gluing the reversed homotopy. -/
@[expose, simps]
def glueEquiv (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :
    SphericalCapClass ω c γ₂ ≃ SphericalCapClass ω c γ₁ where
  toFun := glue p
  invFun := glue (inv p)
  left_inv q := by rw [← glue_comp, IsIso.inv_hom_id, glue_id]
  right_inv q := by rw [← glue_comp, IsIso.hom_inv_id, glue_id]

/-- Gluing a homotopy preserves the class by which two cap classes differ. -/
@[simp]
theorem glue_vsub_glue (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (q' q : SphericalCapClass ω c γ₂) :
    glue p q' -ᵥ glue p q = q' -ᵥ q := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D => rw [glue_mk, glue_mk, mk_vsub_mk, mk_vsub_mk, RawCap.comp_vsub_comp]

/-- **Gluing cap classes along a pair of pants.** A homotopy of loops `u` from `γ₀` to
`γ₁.trans γ₂` glues cap classes of `γ₁` and `γ₂` to a cap class of `γ₀`, computed on
representatives by `TauCeti.Floer.RawCap.glue₂`. -/
def glue₂ (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) :
    SphericalCapClass ω c γ₁ → SphericalCapClass ω c γ₂ → SphericalCapClass ω c γ₀ :=
  Quotient.map₂ (RawCap.glue₂ u) fun _ D₁ ⟨k₁, hk₁⟩ _ D₂ ⟨k₂, hk₂⟩ =>
    ⟨k₂ + k₁, by simp only [← hk₁, ← hk₂, AddSubgroup.vadd_def, RawCap.glue₂_vadd_left,
      RawCap.glue₂_vadd_right, add_vadd]⟩

@[simp]
theorem glue₂_mk (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    glue₂ u (mk ω c D₁) (mk ω c D₂) = mk ω c (RawCap.glue₂ u D₁ D₂) :=
  (rfl)

/-- **The reflected cap class.** Reflecting raw caps (`TauCeti.Floer.RawCap.reflect`) descends to
cap classes: a cap class of `γ` reflects to a cap class of the reversed loop `γ.symm`. It is well
defined because reflection reverses the sphere glued to a cap, and the reverse of a sphere of zero
area and zero first Chern number is again one. -/
def reflect : SphericalCapClass ω c γ → SphericalCapClass ω c γ.symm :=
  Quotient.map' RawCap.reflect fun _ D' ⟨k, hk⟩ =>
    ⟨-k, by simp only [← hk, AddSubgroup.vadd_def, RawCap.reflect_vadd, AddSubgroup.coe_neg]⟩

/-- The reflection of the cap class of a raw cap is the cap class of the reflected raw cap. -/
@[simp]
theorem reflect_mk (D : RawCap γ) : reflect (mk ω c D) = mk ω c (RawCap.reflect D) :=
  (rfl)

/-- The class by which two reflected cap classes differ is the negative of the class by which they
differ. -/
@[simp]
theorem reflect_vsub_reflect (q' q : SphericalCapClass ω c γ) :
    reflect q' -ᵥ reflect q = -(q' -ᵥ q) := by
  induction q' using induction_on with | h D' =>
  induction q using induction_on with
  | h D => rw [reflect_mk, reflect_mk, mk_vsub_mk, mk_vsub_mk, RawCap.reflect_vsub_reflect, map_neg]

/-- **Reflection commutes with gluing a cylinder.** Gluing a homotopy of loops `p` to a cap class
and then reflecting is gluing the homotopy of reversed loops to the reflected cap class. -/
@[simp]
theorem reflect_glue (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (q : SphericalCapClass ω c γ₂) :
    reflect (glue p q) =
      glue (p.map ⟨Path.symm, Path.continuous_symm⟩ :
        (⟨γ₁.symm⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂.symm⟩) (reflect q) := by
  induction q using induction_on with
  | h D => exact congrArg (mk ω c) (RawCap.reflect_comp p D)

/-- Reflection is a bijection from the cap classes of `γ` to those of the reversed loop
`γ.symm`. -/
theorem reflect_bijective :
    Function.Bijective (reflect : SphericalCapClass ω c γ → SphericalCapClass ω c γ.symm) :=
  bijective_of_vsub reflect_mk RawCap.reflect_bijective.2 (φ := Neg.neg) (fun _ ↦ neg_eq_zero.1)
    reflect_vsub_reflect

/-- **Reflection of cap classes is an involution.** Reflecting a cap class twice gives back the cap
class, read as a cap class of `γ.symm.symm`, which is `γ` only up to `Path.symm_symm`. -/
@[simp]
theorem reflect_reflect (q : SphericalCapClass ω c γ) :
    reflect (reflect q) =
      glue (eqToHom (congrArg FundamentalGroupoid.mk (Path.symm_symm γ))) q := by
  induction q using induction_on with
  | h D => rw [reflect_mk, reflect_mk, glue_mk, RawCap.reflect_reflect]

/-- **Cap classes of equal loops.** A loop `γ'` based at `x'` with the same values as a loop `γ`
based at `x` has the same cap classes: the identification of
`TauCeti.Floer.SphericalCapClass ω c γ` with `TauCeti.Floer.SphericalCapClass ω c γ'`. The base
points are only propositionally equal, as for the loop of the reflected orbit and the reversed loop
of an orbit, so the two loops have different types. -/
def congrLoop {x' : X} (hx : x = x') {γ' : Ω X x'} (hγ : ∀ t, γ t = γ' t) :
    SphericalCapClass ω c γ ≃ SphericalCapClass ω c γ' :=
  Equiv.cast (by
    subst hx
    rw [Path.ext (funext hγ)])

/-- Along the identity of loops, `TauCeti.Floer.SphericalCapClass.congrLoop` is the identity. -/
@[simp]
theorem congrLoop_refl (hγ : ∀ t, γ t = γ t) (q : SphericalCapClass ω c γ) :
    congrLoop rfl hγ q = q :=
  cast_eq rfl q

/-- Identifying the cap classes of equal loops twice is identifying them once. -/
@[simp]
theorem congrLoop_trans {x' x'' : X} (hx : x = x') (hx' : x' = x'') {γ' : Ω X x'} {γ'' : Ω X x''}
    (hγ : ∀ t, γ t = γ' t) (hγ' : ∀ t, γ' t = γ'' t) (q : SphericalCapClass ω c γ) :
    congrLoop hx' hγ' (congrLoop hx hγ q) =
      congrLoop (hx.trans hx') (fun t ↦ (hγ t).trans (hγ' t)) q := by
  subst hx hx'
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  obtain rfl : γ = γ'' := Path.ext (funext hγ')
  rw [congrLoop_refl, congrLoop_refl]

/-- Identifying the cap classes of equal loops preserves the classes by which they differ. -/
@[simp]
theorem congrLoop_vsub_congrLoop {x' : X} (hx : x = x') {γ' : Ω X x'} (hγ : ∀ t, γ t = γ' t)
    (q' q : SphericalCapClass ω c γ) :
    congrLoop hx hγ q' -ᵥ congrLoop hx hγ q = q' -ᵥ q := by
  subst hx
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  rw [congrLoop_refl, congrLoop_refl]

/-- Gluing the identity homotopy of equal loops is identifying their cap classes. -/
theorem glue_eqToHom (h : γ₁ = γ₂) (q : SphericalCapClass ω c γ₂) :
    glue (eqToHom (congrArg FundamentalGroupoid.mk h)) q =
      congrLoop rfl (fun t ↦ congrFun (congrArg DFunLike.coe h.symm) t) q := by
  subst h
  rw [eqToHom_refl, glue_id, congrLoop_refl]

/-- **Reflection commutes with identifying the cap classes of equal loops.** -/
theorem reflect_congrLoop {x' : X} (hx : x = x') {γ' : Ω X x'} (hγ : ∀ t, γ t = γ' t)
    (q : SphericalCapClass ω c γ) :
    reflect (congrLoop hx hγ q) =
      congrLoop hx (fun t ↦ by simp only [Path.symm_apply, Function.comp_apply, hγ])
        (reflect q) := by
  subst hx
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  rw [congrLoop_refl]
  exact (congrLoop_refl _ _).symm

variable [PathConnectedSpace X]

/-- Recapping a cap class by a class of the period group: `[a] +ᵥ mk D = mk (a +ᵥ D)` for any
sphere `a`, where `[a]` is its class. It is the action of the quotient of `π₂(X, x)` on the orbit
space, transported along the first isomorphism theorem for the surjection
`SphericalPeriodGroup.ofHomotopyGroup`. -/
instance instAddAction : AddAction (SphericalPeriodGroup ω c) (SphericalCapClass ω c γ) :=
  AddAction.compHom (AddAction.orbitRel.Quotient
      (SphericalPeriodGroup.ofHomotopyGroup ω c x).ker (RawCap γ))
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (SphericalPeriodGroup.ofHomotopyGroup_surjective x)).symm.toAddMonoidHom

/-- Recapping by the class of a sphere `a` is gluing `a` to a representative. -/
@[simp]
theorem ofHomotopyGroup_vadd_mk (a : Additive (π_ 2 X x)) (D : RawCap γ) :
    SphericalPeriodGroup.ofHomotopyGroup ω c x a +ᵥ mk ω c D = mk ω c (a +ᵥ D) := by
  -- the action is that of the quotient group on the orbit space, after transport along the
  -- inverse of the first isomorphism theorem
  exact (congrArg (· +ᵥ (Quotient.mk'' D : AddAction.orbitRel.Quotient _ (RawCap γ)))
    (TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_symm_apply _
      (SphericalPeriodGroup.ofHomotopyGroup_surjective x) a)).trans
    (AddAction.orbitRel.Quotient.mk_vadd_mk _ a D)

/-- **The cap classes of a contractible loop form a torsor under the spherical period group**, on
a path-connected space. -/
instance instAddTorsor [Nonempty (RawCap γ)] :
    AddTorsor (SphericalPeriodGroup ω c) (SphericalCapClass ω c γ) where
  nonempty := ⟨mk ω c (Classical.arbitrary _)⟩
  vsub_vadd' q' q := by
    induction q' using induction_on with | h D' =>
    induction q using induction_on with
    | h D => rw [mk_vsub_mk, ofHomotopyGroup_vadd_mk, vsub_vadd]
  vadd_vsub' g q := by
    obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
    induction q using induction_on with
    | h D => rw [ofHomotopyGroup_vadd_mk, mk_vsub_mk, vadd_vsub]

/-- **On a target with trivial period group a loop has at most one cap class**, for instance on a
symplectically aspherical target whose first Chern class vanishes on spheres: any two cap classes
differ by the trivial class. A contractible loop therefore has exactly one. -/
instance [Subsingleton (SphericalPeriodGroup ω c)] : Subsingleton (SphericalCapClass ω c γ) where
  allEq q q' := by
    induction q using induction_on with | h D =>
    have : Nonempty (RawCap γ) := ⟨D⟩
    exact ((AddTorsor.subsingleton_iff (SphericalPeriodGroup ω c) (SphericalCapClass ω c γ)).1
      inferInstance).elim _ q'

/-- Gluing a homotopy commutes with recapping. -/
@[simp]
theorem glue_vadd (p : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)
    (g : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ₂) :
    glue p (g +ᵥ q) = g +ᵥ glue p q := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q using induction_on with
  | h D => rw [ofHomotopyGroup_vadd_mk, glue_mk, glue_mk, ofHomotopyGroup_vadd_mk,
      RawCap.comp_vadd]

/-- Recapping the first input of a pair of pants recaps the glued output by the same class. -/
@[simp]
theorem glue₂_vadd_left (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (g : SphericalPeriodGroup ω c)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    glue₂ u (g +ᵥ q₁) q₂ = g +ᵥ glue₂ u q₁ q₂ := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [ofHomotopyGroup_vadd_mk, glue₂_mk, glue₂_mk, ofHomotopyGroup_vadd_mk,
      RawCap.glue₂_vadd_left]

/-- Recapping the second input of a pair of pants recaps the glued output by the same class. -/
@[simp]
theorem glue₂_vadd_right (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (g : SphericalPeriodGroup ω c)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    glue₂ u q₁ (g +ᵥ q₂) = g +ᵥ glue₂ u q₁ q₂ := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [ofHomotopyGroup_vadd_mk, glue₂_mk, glue₂_mk, ofHomotopyGroup_vadd_mk,
      RawCap.glue₂_vadd_right]

/-- **Reflection reverses recapping.** Recapping by a class `g` of the period group and then
reflecting is recapping the reflected class by `-g`. -/
@[simp]
theorem reflect_vadd (g : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ) :
    reflect (g +ᵥ q) = -g +ᵥ reflect q := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q using induction_on with
  | h D => rw [ofHomotopyGroup_vadd_mk, reflect_mk, reflect_mk, ← map_neg,
      ofHomotopyGroup_vadd_mk, RawCap.reflect_vadd]

/-- Identifying the cap classes of equal loops (`TauCeti.Floer.SphericalCapClass.congrLoop`)
commutes with recapping. -/
@[simp]
theorem congrLoop_vadd {x' : X} (hx : x = x') {γ' : Ω X x'} (hγ : ∀ t, γ t = γ' t)
    (g : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ) :
    congrLoop hx hγ (g +ᵥ q) = g +ᵥ congrLoop hx hγ q := by
  subst hx
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  rw [congrLoop_refl, congrLoop_refl]

/-- The class `D₀ − u − D₁ − D₂` of a pair of pants `u` relative to caps `D₁`, `D₂` of its inputs
and `D₀` of its output, oriented from the loop to the centre, is the class of the sphere
`D₀ -ᵥ RawCap.glue₂ u D₁ D₂` by which the output cap differs from the glued cap. -/
@[simp]
theorem productClass_glue₂_mk [Nonempty (RawCap γ₀)]
    (u : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂)
    (D₀ : RawCap γ₀) :
    productClass (ω := ω.comp (sphericalClasses X 1).subtype)
        (c := c.comp (sphericalClasses X 1).subtype) (glue₂ u) (mk ω c D₁) (mk ω c D₂)
        (mk ω c D₀) =
      SphericalPeriodGroup.ofHomotopyGroup ω c x (D₀ -ᵥ RawCap.glue₂ u D₁ D₂) := by
  rw [productClass_def, glue₂_mk, mk_vsub_mk]

/-- The descended function obeys the recapping law on cap classes. -/
@[simp]
theorem lift_vadd (φ : SphericalPeriodGroup ω c →+ A) (f : RawCap γ → A)
    (hf : ∀ a D, f (a +ᵥ D) = φ (SphericalPeriodGroup.ofHomotopyGroup ω c x a) + f D)
    (g : SphericalPeriodGroup ω c) (q : SphericalCapClass ω c γ) :
    lift φ f hf (g +ᵥ q) = φ g + lift φ f hf q := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q using induction_on with
  | h D => rw [ofHomotopyGroup_vadd_mk, lift_mk, lift_mk, hf]

/-- **Recapping in a cyclic period group.** If a nonzero class `σ` generates the period group, as
the class of the generating sphere does on the two-sphere and on complex projective space, any two
cap classes of a contractible loop differ by recapping with a unique multiple of `σ`. -/
theorem existsUnique_zsmul_vadd_eq {σ : SphericalPeriodGroup ω c}
    (hσ : AddSubgroup.zmultiples σ = ⊤) (hσ0 : σ ≠ 0) (D D' : SphericalCapClass ω c γ) :
    ∃! k : ℤ, k • σ +ᵥ D = D' := by
  have : Nonempty (RawCap γ) := by
    induction D using induction_on with | h D₀ => exact ⟨D₀⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.eq_top_iff' _).1 hσ (D' -ᵥ D))
  refine ⟨k, ?_, fun l hl => IsAddTorsionFree.zsmul_left_injective hσ0 ?_⟩
  · dsimp only
    rw [hk, vsub_vadd]
  · simp only [hk, ← hl, vadd_vsub]

end SphericalCapClass

end Spherical

end TauCeti.Floer
