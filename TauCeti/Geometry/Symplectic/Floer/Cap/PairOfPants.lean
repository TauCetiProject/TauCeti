/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.HSpace
public import TauCeti.Geometry.Symplectic.Floer.Cap.Loop
public import TauCeti.Topology.PathSpace.CollaredTrans
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Path.Map
import TauCeti.Topology.PathSpace.Loop

/-!
# Gluing caps along a pair of pants

Let `γ₁`, `γ₂` and `γ₀` be loops in a space `X` based at `x`. A *pair of pants* with inputs `γ₁`,
`γ₂` and output `γ₀`, with its two seams at `x`, is a homotopy of loops from `γ₀` to the
concatenation `γ₁ ⬝ γ₂`: cutting a pair of pants along two seams from the output boundary to the
input boundaries gives a square, whose bottom edge runs along `γ₀`, whose top edge runs along
`γ₁` and then `γ₂`, and whose sides are the seams. Its homotopy class relative to the boundary is a
morphism `P : γ₀ ⟶ γ₁ ⬝ γ₂` in the fundamental groupoid of the loop space `Ω X x`.

Caps of the inputs glue to the pair of pants and give a cap of the output. A raw cap `D` of `γ` is
a morphism `γ ⟶ c` to the constant loop `c` (`TauCeti.Floer.RawCap`). Placing caps `D₁` and `D₂`
of the inputs side by side is the product `D₁ ⋀ D₂ : γ₁ ⬝ γ₂ ⟶ c ⬝ c` of path classes in the
H-space `Ω X x` (`HSpace.pathHmul`), and the glued cap is

`RawCap.pantsGlue P D₁ D₂ = P ≫ (D₁ ⋀ D₂) ≫ (c ⬝ c = c)`.

When `P`, `D₁` and `D₂` are the classes of paths of loops, the glued cap is the class of the
concatenation of the path of `P` with the pointwise concatenation of the paths of `D₁` and `D₂`
(`TauCeti.Floer.RawCap.pantsGlue_fromPath_mk`). Gluing caps given by paths of loops `e₀`, `e₁`
along the comparison of the collared concatenation `Path.collaredTrans` of the loops with their
concatenation gives the class of the path of loops
`TauCeti.Floer.RawCap.collaredPantsGluePath e₀ e₁`
(`TauCeti.Floer.RawCap.pantsGlue_inv_collaredTransHom_fromPath_mk`), which commutes with
pointwise images (`TauCeti.Floer.RawCap.collaredPantsGluePath_apply_of_apply`). So caps of
continuous families of loops, given by continuous families of paths of loops, glue along this
comparison into caps given by a continuous family of paths of loops
(`TauCeti.Floer.RawCap.exists_continuous_pantsGlue_inv_collaredTransHom`).

Gluing a sphere at the centre of an input cap glues the same sphere at the centre of the output
cap (`TauCeti.Floer.RawCap.pantsGlue_vadd_left`, `TauCeti.Floer.RawCap.pantsGlue_vadd_right`).
This is the unit law of the H-space `Ω X x` on loops of loops at the constant loop
(`HSpace.pathHmul_id_right_comp_eqToHom`, `HSpace.pathHmul_id_left_comp_eqToHom`): placing the
constant disc beside a sphere does not change the sphere. Gluing is natural in the three boundary
loops: a homotopy of loops at the output composes with the pair of pants
(`TauCeti.Floer.RawCap.comp_pantsGlue`), and homotopies of loops at the inputs compose with it
through their product (`TauCeti.Floer.RawCap.pantsGlue_comp_comp`).

Capping one input of a pair of pants leaves a cylinder. Placing a raw cap `D₁` on the first input
turns `γ₁ ⬝ γ₂` into `c ⬝ γ₂`, and the left unit homotopy of the H-space `Ω X x` removes `c`; the
result is a homotopy of loops `RawCap.pantsCapLeft P D₁ : γ₀ ⟶ γ₂` from the output to the second
input, and gluing a cap `D₂` along `P` is gluing it to this cylinder,
`RawCap.pantsGlue P D₁ D₂ = RawCap.pantsCapLeft P D₁ ≫ D₂`
(`TauCeti.Floer.RawCap.pantsGlue_eq_pantsCapLeft_comp`). The same holds for the second input with
the right unit homotopy (`TauCeti.Floer.RawCap.pantsCapRight`,
`TauCeti.Floer.RawCap.pantsGlue_eq_pantsCapRight_comp`), and both descend to cap classes
(`TauCeti.Floer.SphericalCapClass.pantsGlue_mk_left`,
`TauCeti.Floer.SphericalCapClass.pantsGlue_mk_right`). This is the cap bookkeeping of a disc, such
as a plane of the PSS maps, glued into an input of a pair of pants.

The equivariance descends to the cap classes of `TauCeti.Floer.SphericalCapClass`, the raw caps
modulo spheres of zero area and zero first Chern number. Changing an input cap class changes the
glued cap class by the same class of the spherical period group `Γ`
(`TauCeti.Floer.SphericalCapClass.pantsGlue_vsub_pantsGlue_left`,
`TauCeti.Floer.SphericalCapClass.pantsGlue_vsub_pantsGlue_right`). On a path-connected space,
`TauCeti.Floer.SphericalCapClass.pantsGlue P` is equivariant in each input under `Γ`. So
it is a gluing map of the kind that the cap-class API of
`TauCeti.Geometry.Symplectic.Floer.Cap.Basic` takes as input. In particular the class
`A = D₀ - u - D₁ - D₂ ∈ Γ` of the pair of pants `u = P` relative to caps `D₁`, `D₂`, `D₀` oriented
from the loop to the centre, which is
`TauCeti.Floer.productClass (SphericalCapClass.pantsGlue P) D₁ D₂ D₀`, obeys the change of
reference caps, and the topological energy `A₁(D₁) + A₂(D₂) - A₀(D₀) - ω(A)` of a pair of pants
does not depend on the caps. The area enters with a minus sign because `A` is minus the class
`D₀ + u - D₁ - D₂` formed with caps oriented from the centre to the loop: recapping by a class
lowers the action by its area (`TauCeti.Floer.SphericalCapClass.action_vadd`). These are
`TauCeti.Floer.productClass_eq_add_sub` and `TauCeti.Floer.add_sub_add_map_productClass_eq`, the
latter for minus the area homomorphism, applied to the equivariance laws
`TauCeti.Floer.SphericalCapClass.pantsGlue_vadd_left P` and
`TauCeti.Floer.SphericalCapClass.pantsGlue_vadd_right P`.

The three loops share the base point `x`, which is where the two seams of the pair of pants
start and end. Orbits with different base points are brought to this form by conjugating the input
loops along paths to the base point of the output (`Path.conjLoop`); the corresponding transport of
caps is `TauCeti.Floer.SphericalCapClass.transport`, in
`TauCeti.Geometry.Symplectic.Floer.Cap.Transport`.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on capped loops.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their boundary orbits.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy HSpaces

namespace TauCeti.Floer

section Raw

variable {X : Type*} [TopologicalSpace X] {x : X}

namespace RawCap

variable {γ₀ γ₁ γ₂ : Ω X x}

/-- **Gluing caps along a pair of pants.** For a pair of pants `P : γ₀ ⟶ γ₁ ⬝ γ₂`, a homotopy
class of homotopies of loops from the output `γ₀` to the concatenation of the inputs, and raw caps
`D₁` of `γ₁` and `D₂` of `γ₂`, the raw cap of `γ₀` obtained by placing `D₁` and `D₂` side by side
on top of `P`. -/
def pantsGlue (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) : RawCap γ₀ :=
  P ≫ HSpace.pathHmul D₁ D₂ ≫ eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e)

theorem pantsGlue_def (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    pantsGlue P D₁ D₂ =
      P ≫ HSpace.pathHmul D₁ D₂ ≫ eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e) :=
  (rfl)

/-- **Gluing caps given by paths of loops.** When the pair of pants is the class of a path of
loops `p` from `γ₀` to `γ₁ ⬝ γ₂` and the caps are the classes of paths of loops `d₁` and `d₂` to
the constant loop, the glued cap is the class of `p` followed by the pointwise concatenation of
`d₁` and `d₂`, which ends at the concatenation of two constant loops, read as ending at the
constant loop. -/
theorem pantsGlue_fromPath_mk (p : Path γ₀ (γ₁.trans γ₂)) (d₁ : Path γ₁ (Path.refl x))
    (d₂ : Path γ₂ (Path.refl x)) :
    pantsGlue (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₁))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₂)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
        ((p.trans ((d₁.prod d₂).map (HSpace.hmul (X := Ω X x)).continuous)).cast rfl
          HSpace.hmul_e_e.symm)) := by
  have hmul : HSpace.pathHmul (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₁))
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₂)) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
          ((d₁.prod d₂).map (HSpace.hmul (X := Ω X x)).continuous)) :=
    HSpace.pathHmul_mk d₁ d₂
  have hcomp : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
        ((d₁.prod d₂).map (HSpace.hmul (X := Ω X x)).continuous)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
        (p.trans ((d₁.prod d₂).map (HSpace.hmul (X := Ω X x)).continuous))) :=
    (Path.Homotopic.Quotient.mk_trans _ _).symm
  rw [pantsGlue_def, ← Category.assoc, hmul, hcomp]
  exact FundamentalGroupoid.fromPath_mk_comp_eqToHom
    (p.trans ((d₁.prod d₂).map (HSpace.hmul (X := Ω X x)).continuous)) HSpace.hmul_e_e

/-- **The path of loops of caps glued along the collared concatenation.** For paths of loops `e₀`
and `e₁` from loops `ℓ₀` and `ℓ₁` to the constant loop, the reverse of the path of loops
`Path.collaredTransPath ℓ₀ ℓ₁` from the concatenation to the collared concatenation, followed by
the pointwise concatenation of `e₀` and `e₁`, read as ending at the constant loop. Its class is the
cap glued from those of `e₀` and `e₁` along the comparison of the collared concatenation with the
concatenation (`TauCeti.Floer.RawCap.pantsGlue_inv_collaredTransHom_fromPath_mk`). -/
def collaredPantsGluePath {ℓ₀ ℓ₁ : Ω X x} (e₀ : Path ℓ₀ (Path.refl x))
    (e₁ : Path ℓ₁ (Path.refl x)) : Path (ℓ₀.collaredTrans ℓ₁) (Path.refl x) :=
  ((Path.collaredTransPath ℓ₀ ℓ₁).symm.trans
    ((e₀.prod e₁).map (HSpace.hmul (X := Ω X x)).continuous)).cast rfl HSpace.hmul_e_e.symm

theorem collaredPantsGluePath_def {ℓ₀ ℓ₁ : Ω X x} (e₀ : Path ℓ₀ (Path.refl x))
    (e₁ : Path ℓ₁ (Path.refl x)) :
    collaredPantsGluePath e₀ e₁ = ((Path.collaredTransPath ℓ₀ ℓ₁).symm.trans
      ((e₀.prod e₁).map (HSpace.hmul (X := Ω X x)).continuous)).cast rfl HSpace.hmul_e_e.symm :=
  (rfl)

/-- **Gluing caps given by paths of loops along the collared concatenation.** Gluing the classes of
paths of loops `e₀` and `e₁` along the comparison `Path.collaredTransHom` of the collared
concatenation of their loops with the concatenation is the class of the path of loops
`TauCeti.Floer.RawCap.collaredPantsGluePath e₀ e₁`. -/
theorem pantsGlue_inv_collaredTransHom_fromPath_mk {ℓ₀ ℓ₁ : Ω X x} (e₀ : Path ℓ₀ (Path.refl x))
    (e₁ : Path ℓ₁ (Path.refl x)) :
    pantsGlue (Groupoid.inv (Path.collaredTransHom ℓ₀ ℓ₁))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e₀))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk e₁)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (collaredPantsGluePath e₀ e₁)) := by
  have hK : Path.collaredTransHom ℓ₀ ℓ₁ = FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (Path.collaredTransPath ℓ₀ ℓ₁)) :=
    Path.collaredTransHom_def _ _
  rw [hK, Groupoid.inv_eq_inv, FundamentalGroupoid.inv_fromPath_mk]
  exact pantsGlue_fromPath_mk (Path.collaredTransPath ℓ₀ ℓ₁).symm e₀ e₁

/-- **Glued caps of images.** If paths of loops `e₀` and `e₁` are pointwise the images under `v` of
paths of loops `e₀'` and `e₁'`, every loop of `TauCeti.Floer.RawCap.collaredPantsGluePath e₀ e₁` is
pointwise the image of the corresponding loop of
`TauCeti.Floer.RawCap.collaredPantsGluePath e₀' e₁'`. -/
theorem collaredPantsGluePath_apply_of_apply {Z : Type*} [TopologicalSpace Z] (v : C(Z, X))
    {x' : Z} {ℓ₀ ℓ₁ : Ω X x} {ℓ₀' ℓ₁' : Ω Z x'} {e₀ : Path ℓ₀ (Path.refl x)}
    {e₁ : Path ℓ₁ (Path.refl x)} {e₀' : Path ℓ₀' (Path.refl x')} {e₁' : Path ℓ₁' (Path.refl x')}
    (he₀ : ∀ r t, e₀ r t = v (e₀' r t)) (he₁ : ∀ r t, e₁ r t = v (e₁' r t)) (r t : unitInterval) :
    collaredPantsGluePath e₀ e₁ r t = v (collaredPantsGluePath e₀' e₁' r t) := by
  have hx : v x' = x := by simpa using (he₀ 1 0).symm
  -- Loops at `x` pointwise the images of loops at `x'` are their images under the loop map.
  have hΦ {ℓ : Ω X x} {ℓ' : Ω Z x'} (hℓ : ∀ t, ℓ t = v (ℓ' t)) : ℓ = v.loopMap hx ℓ' :=
    v.eq_loopMap_of_apply hx hℓ
  have key : collaredPantsGluePath e₀ e₁ r = v.loopMap hx (collaredPantsGluePath e₀' e₁' r) :=
    Path.trans_apply_of_apply _
      (Path.symm_apply_of_apply _ fun r ↦ hΦ (Path.collaredTransPath_apply_of_apply v
        (by simpa using he₀ 0) (by simpa using he₁ 0) r))
      (fun r ↦ by
        simp only [Path.map_coe, Function.comp_apply, Path.prod_coe]
        exact (congrArg₂ Path.trans (hΦ (he₀ r)) (hΦ (he₁ r))).trans
          (v.loopMap_trans _ _ _).symm) r
  rw [key, ContinuousMap.loopMap_apply]

/-- **Gluing caps along the collared concatenation in families.** Let `ℓ₀ μ` and `ℓ₁ μ`, for `μ`
in a topological space `Λ`, be loops at moving base points `z μ`, and `e₀ μ`, `e₁ μ` paths of
loops from them to the constant loops, all continuous jointly in `μ` and their own variables.
Gluing the caps of `e₀ μ` and `e₁ μ` along the comparison of the collared concatenation
`Path.collaredTrans` of the loops with their concatenation gives the classes of paths of loops
which, read as loops in `X`, depend continuously on `μ` and on their two variables. -/
theorem exists_continuous_pantsGlue_inv_collaredTransHom {Λ : Type*} [TopologicalSpace Λ]
    {z : Λ → X} {ℓ₀ ℓ₁ : ∀ μ, Path (z μ) (z μ)} (hℓ₀ : Continuous ↿ℓ₀) (hℓ₁ : Continuous ↿ℓ₁)
    (e₀ : ∀ μ, Path (ℓ₀ μ) (Path.refl (z μ)))
    (he₀ : Continuous ↿fun v : Λ × unitInterval ↦ e₀ v.1 v.2)
    (e₁ : ∀ μ, Path (ℓ₁ μ) (Path.refl (z μ)))
    (he₁ : Continuous ↿fun v : Λ × unitInterval ↦ e₁ v.1 v.2) :
    ∃ f : ∀ μ, Path ((ℓ₀ μ).collaredTrans (ℓ₁ μ)) (Path.refl (z μ)),
      (Continuous fun q : Λ × unitInterval × unitInterval ↦ f q.1 q.2.1 q.2.2) ∧
      ∀ μ, pantsGlue (Groupoid.inv (Path.collaredTransHom (ℓ₀ μ) (ℓ₁ μ)))
          (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e₀ μ)))
          (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e₁ μ))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (f μ)) := by
  -- The comparison of the concatenation of the loops with their collared concatenation.
  have hKc :
      Continuous ↿fun v : Λ × unitInterval ↦ Path.collaredTransPath (ℓ₀ v.1) (ℓ₁ v.1) v.2 := by
    refine (Path.reparamHomotopy_continuous_family
      (fun v : Λ × unitInterval ↦ (ℓ₀ v.1).trans (ℓ₁ v.1))
      (Path.trans_continuous_family _
        (hℓ₀.comp (f := fun w : (Λ × unitInterval) × unitInterval ↦ (w.1.1, w.2)) (by fun_prop))
        _ (hℓ₁.comp (f := fun w : (Λ × unitInterval) × unitInterval ↦ (w.1.1, w.2)) (by fun_prop)))
      continuous_snd Path.continuous_collaredTransReparam Path.collaredTransReparam_zero
      Path.collaredTransReparam_one).congr fun ⟨⟨μ, s⟩, t⟩ ↦ ?_
    -- `simp` does not unfold the uncurried families, so both sides are named at the point.
    change ((Path.Homotopy.reparam ((ℓ₀ μ).trans (ℓ₁ μ)) Path.collaredTransReparam
      Path.continuous_collaredTransReparam Path.collaredTransReparam_zero
      Path.collaredTransReparam_one).eval s) t = Path.collaredTransPath (ℓ₀ μ) (ℓ₁ μ) s t
    rw [Path.collaredTransPath_apply_eq_eval]
  -- The reversed comparison followed by the caps placed side by side.
  let f : ∀ μ, Path ((ℓ₀ μ).collaredTrans (ℓ₁ μ)) (Path.refl (z μ)) := fun μ ↦
    collaredPantsGluePath (e₀ μ) (e₁ μ)
  have hfc : Continuous ↿fun v : Λ × unitInterval ↦ f v.1 v.2 :=
    Path.trans_apply_continuous_family (fun μ ↦ (Path.collaredTransPath (ℓ₀ μ) (ℓ₁ μ)).symm)
      (Path.symm_apply_continuous_family (fun μ ↦ Path.collaredTransPath (ℓ₀ μ) (ℓ₁ μ)) hKc)
      (fun μ ↦ ((e₀ μ).prod (e₁ μ)).map (HSpace.hmul (X := Ω X (z μ))).continuous)
      (Path.trans_continuous_family (fun v : Λ × unitInterval ↦ e₀ v.1 v.2) he₀
        (fun v : Λ × unitInterval ↦ e₁ v.1 v.2) he₁)
  refine ⟨f, hfc.comp (f := fun q : Λ × unitInterval × unitInterval ↦ ((q.1, q.2.1), q.2.2))
    (by fun_prop), fun μ ↦ pantsGlue_inv_collaredTransHom_fromPath_mk (e₀ μ) (e₁ μ)⟩

/-- **Recapping the first input recaps the glued cap**: gluing a sphere at the centre of the first
input cap glues the same sphere at the centre of the glued cap. -/
@[simp]
theorem pantsGlue_vadd_left (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (a : Additive (π_ 2 X x)) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    pantsGlue P (a +ᵥ D₁) D₂ = a +ᵥ pantsGlue P D₁ D₂ := by
  have h := HSpace.pathHmul_comp D₁ (fundamentalGroupLoopSpaceMulEquiv.symm a.toMul).asHom D₂
    (𝟙 _)
  rw [Category.comp_id] at h
  rw [pantsGlue_def, pantsGlue_def, vadd_def, vadd_def, h]
  simp only [Category.assoc]
  exact congrArg (P ≫ HSpace.pathHmul D₁ D₂ ≫ ·) (HSpace.pathHmul_id_right_comp_eqToHom _)

/-- **Recapping the second input recaps the glued cap**: gluing a sphere at the centre of the
second input cap glues the same sphere at the centre of the glued cap. -/
@[simp]
theorem pantsGlue_vadd_right (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (a : Additive (π_ 2 X x)) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    pantsGlue P D₁ (a +ᵥ D₂) = a +ᵥ pantsGlue P D₁ D₂ := by
  have h := HSpace.pathHmul_comp D₁ (𝟙 _) D₂
    (fundamentalGroupLoopSpaceMulEquiv.symm a.toMul).asHom
  rw [Category.comp_id] at h
  rw [pantsGlue_def, pantsGlue_def, vadd_def, vadd_def, h]
  simp only [Category.assoc]
  exact congrArg (P ≫ HSpace.pathHmul D₁ D₂ ≫ ·) (HSpace.pathHmul_id_left_comp_eqToHom _)

/-- Gluing a homotopy of loops `p` from `γ₀'` to the output `γ₀` to a glued cap is gluing caps
along the composite pair of pants `p ≫ P`. -/
@[simp]
theorem comp_pantsGlue {γ₀' : Ω X x} (p : (⟨γ₀'⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₀⟩)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) : p ≫ pantsGlue P D₁ D₂ = pantsGlue (p ≫ P) D₁ D₂ := by
  simp only [pantsGlue_def, Category.assoc]

/-- Gluing caps glued to homotopies of loops `p₁` and `p₂` at the inputs is gluing caps along
the pair of pants `P` followed by the product `p₁ ⋀ p₂` of the homotopies. -/
theorem pantsGlue_comp_comp {γ₁' γ₂' : Ω X x}
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (p₁ : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁'⟩)
    (p₂ : (⟨γ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂'⟩) (D₁ : RawCap γ₁') (D₂ : RawCap γ₂') :
    pantsGlue P (p₁ ≫ D₁) (p₂ ≫ D₂) = pantsGlue (P ≫ HSpace.pathHmul p₁ p₂) D₁ D₂ := by
  simp only [pantsGlue_def, HSpace.pathHmul_comp, Category.assoc]

/-- Gluing a cap glued along a pair of pants `Q` at the first input of a pair of pants `P` is
gluing the caps side by side along `P` followed by the product `Q ⋀ 𝟙`. -/
theorem pantsGlue_pantsGlue_left {γ₃ γ₁₂ : Ω X x}
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁₂.trans γ₃⟩)
    (Q : (⟨γ₁₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) (D₃ : RawCap γ₃) :
    pantsGlue P (pantsGlue Q D₁ D₂) D₃ =
      pantsGlue (P ≫ HSpace.pathHmul Q (𝟙 _)) (pantsGlue (𝟙 _) D₁ D₂) D₃ := by
  rw [← pantsGlue_comp_comp, comp_pantsGlue, Category.comp_id, Category.id_comp]

/-- Gluing a cap glued along a pair of pants `Q` at the second input of a pair of pants `P` is
gluing the caps side by side along `P` followed by the product `𝟙 ⋀ Q`. -/
theorem pantsGlue_pantsGlue_right {γ₃ γ₂₃ : Ω X x}
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂₃⟩)
    (Q : (⟨γ₂₃⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂.trans γ₃⟩) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) (D₃ : RawCap γ₃) :
    pantsGlue P D₁ (pantsGlue Q D₂ D₃) =
      pantsGlue (P ≫ HSpace.pathHmul (𝟙 _) Q) D₁ (pantsGlue (𝟙 _) D₂ D₃) := by
  rw [← pantsGlue_comp_comp, comp_pantsGlue, Category.comp_id, Category.id_comp]

/-- Changing the first input cap changes the glued cap by the same sphere. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_left
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁' D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) : pantsGlue P D₁' D₂ -ᵥ pantsGlue P D₁ D₂ = D₁' -ᵥ D₁ := by
  have : Nonempty (RawCap γ₁) := ⟨D₁⟩
  have : Nonempty (RawCap γ₀) := ⟨pantsGlue P D₁ D₂⟩
  rw [← vsub_vadd D₁' D₁, pantsGlue_vadd_left, vadd_vsub, vsub_vadd]

/-- Changing the second input cap changes the glued cap by the same sphere. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_right
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁)
    (D₂' D₂ : RawCap γ₂) : pantsGlue P D₁ D₂' -ᵥ pantsGlue P D₁ D₂ = D₂' -ᵥ D₂ := by
  have : Nonempty (RawCap γ₂) := ⟨D₂⟩
  have : Nonempty (RawCap γ₀) := ⟨pantsGlue P D₁ D₂⟩
  rw [← vsub_vadd D₂' D₂, pantsGlue_vadd_right, vadd_vsub, vsub_vadd]

/-- **A pair of pants with its first input capped.** For a pair of pants `P : γ₀ ⟶ γ₁ ⬝ γ₂` and a
raw cap `D₁` of its first input, the homotopy of loops from the output `γ₀` to the second input
`γ₂` obtained by placing the disc `D₁` on the first input, which turns `γ₁ ⬝ γ₂` into `c ⬝ γ₂` for
the constant loop `c`, and then removing `c` along the left unit homotopy `HSpace.eHmul` of the
loop space. It is the cylinder from the second input to the output left by gluing a disc, such as
a plane, into the first input. -/
def pantsCapLeft (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁) :
    (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩ :=
  P ≫ HSpace.pathHmul D₁ (𝟙 _) ≫
    (⟦HSpace.eHmul.evalAt γ₂⟧ : (⟨HSpace.e ⋀ γ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩)

theorem pantsCapLeft_def (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₁ : RawCap γ₁) :
    pantsCapLeft P D₁ =
      P ≫ HSpace.pathHmul D₁ (𝟙 _) ≫
        (⟦HSpace.eHmul.evalAt γ₂⟧ : (⟨HSpace.e ⋀ γ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) :=
  (rfl)

/-- **A pair of pants with its second input capped.** For a pair of pants `P : γ₀ ⟶ γ₁ ⬝ γ₂` and
a raw cap `D₂` of its second input, the homotopy of loops from the output `γ₀` to the first input
`γ₁` obtained by placing the disc `D₂` on the second input, which turns `γ₁ ⬝ γ₂` into `γ₁ ⬝ c`,
and then removing the constant loop `c` along the right unit homotopy `HSpace.hmulE` of the loop
space. -/
def pantsCapRight (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₂ : RawCap γ₂) :
    (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩ :=
  P ≫ HSpace.pathHmul (𝟙 _) D₂ ≫
    (⟦HSpace.hmulE.evalAt γ₁⟧ : (⟨γ₁ ⋀ HSpace.e⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩)

theorem pantsCapRight_def (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₂ : RawCap γ₂) :
    pantsCapRight P D₂ =
      P ≫ HSpace.pathHmul (𝟙 _) D₂ ≫
        (⟦HSpace.hmulE.evalAt γ₁⟧ : (⟨γ₁ ⋀ HSpace.e⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩) :=
  (rfl)

/-- **Gluing caps along a pair of pants with a capped first input**: gluing raw caps `D₁` and
`D₂` along `P` is gluing `D₂` to the cylinder `pantsCapLeft P D₁` that `D₁` leaves. -/
theorem pantsGlue_eq_pantsCapLeft_comp (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) : pantsGlue P D₁ D₂ = pantsCapLeft P D₁ ≫ D₂ := by
  -- split `D₁ ⋀ D₂` as `(D₁ ⋀ 𝟙) ≫ (𝟙 ⋀ D₂)`; then `𝟙 ⋀ D₂` followed by `c ⬝ c = c` is the trace
  -- of the left unit homotopy at `γ₂` followed by `D₂`
  have h := HSpace.pathHmul_comp D₁ (𝟙 _) (𝟙 _) D₂
  rw [Category.comp_id, Category.id_comp] at h
  have hD₂ : HSpace.pathHmul (𝟙 (⟨HSpace.e⟩ : FundamentalGroupoid (Ω X x))) D₂ ≫
      eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e) =
        (⟦HSpace.eHmul.evalAt γ₂⟧ :
          (⟨HSpace.e ⋀ γ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂⟩) ≫ D₂ := by
    rw [← HSpace.mk_evalAt_eHmul_e]
    exact HSpace.pathHmul_id_left_comp_evalAt_eHmul D₂
  rw [pantsGlue_def, pantsCapLeft_def, h]
  simp only [Category.assoc]
  -- the objects `c ⬝ γ₂` of `D₁ ⋀ 𝟙` and of the trace agree only up to unfolding the H-space
  -- structure of the loop space, so the last reassociation is written as a term
  exact (congrArg (P ≫ HSpace.pathHmul D₁ (𝟙 _) ≫ ·) hD₂).trans
    (congrArg (P ≫ ·) (Category.assoc _ _ _).symm)

/-- **Gluing caps along a pair of pants with a capped second input**: gluing raw caps `D₁` and
`D₂` along `P` is gluing `D₁` to the cylinder `pantsCapRight P D₂` that `D₂` leaves. -/
theorem pantsGlue_eq_pantsCapRight_comp
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    pantsGlue P D₁ D₂ = pantsCapRight P D₂ ≫ D₁ := by
  -- split `D₁ ⋀ D₂` as `(𝟙 ⋀ D₂) ≫ (D₁ ⋀ 𝟙)`; then `D₁ ⋀ 𝟙` followed by `c ⬝ c = c` is the trace
  -- of the right unit homotopy at `γ₁` followed by `D₁`
  have h := HSpace.pathHmul_comp (𝟙 _) D₁ D₂ (𝟙 _)
  rw [Category.comp_id, Category.id_comp] at h
  have hD₁ : HSpace.pathHmul D₁ (𝟙 (⟨HSpace.e⟩ : FundamentalGroupoid (Ω X x))) ≫
      eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e) =
        (⟦HSpace.hmulE.evalAt γ₁⟧ :
          (⟨γ₁ ⋀ HSpace.e⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁⟩) ≫ D₁ := by
    rw [← HSpace.mk_evalAt_hmulE_e]
    exact HSpace.pathHmul_id_right_comp_evalAt_hmulE D₁
  rw [pantsGlue_def, pantsCapRight_def, h]
  simp only [Category.assoc]
  -- as in `pantsGlue_eq_pantsCapLeft_comp`, the last reassociation is written as a term
  exact (congrArg (P ≫ HSpace.pathHmul (𝟙 _) D₂ ≫ ·) hD₁).trans
    (congrArg (P ≫ ·) (Category.assoc _ _ _).symm)

end RawCap

end Raw

section Spherical

variable {X : Type} [TopologicalSpace X] {x : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

namespace SphericalCapClass

variable {γ₀ γ₁ γ₂ : Ω X x}

/-- **Gluing cap classes along a pair of pants** `P : γ₀ ⟶ γ₁ ⬝ γ₂`, computed on representatives
by `TauCeti.Floer.RawCap.pantsGlue`. -/
def pantsGlue (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) :
    SphericalCapClass ω c γ₁ → SphericalCapClass ω c γ₂ → SphericalCapClass ω c γ₀ :=
  Quotient.map₂ (sa := AddAction.orbitRel _ _) (sb := AddAction.orbitRel _ _)
    (sc := AddAction.orbitRel _ _) (RawCap.pantsGlue P)
    fun _ _ ⟨k₁, hk₁⟩ _ _ ⟨k₂, hk₂⟩ =>
      ⟨k₁ + k₂, by
        simp only [← hk₁, ← hk₂, AddSubgroup.vadd_def, RawCap.pantsGlue_vadd_left,
          RawCap.pantsGlue_vadd_right, add_vadd, add_comm (k₁ : _)]⟩

@[simp]
theorem pantsGlue_mk (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₁ : RawCap γ₁) (D₂ : RawCap γ₂) :
    pantsGlue P (mk ω c D₁) (mk ω c D₂) = mk ω c (RawCap.pantsGlue P D₁ D₂) := by
  rw [mk_def, mk_def, mk_def]
  rfl

/-- Gluing a homotopy of loops at the output to a glued cap class is gluing along the composite
pair of pants. -/
@[simp]
theorem glue_pantsGlue {γ₀' : Ω X x} (p : (⟨γ₀'⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₀⟩)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) : glue p (pantsGlue P q₁ q₂) = pantsGlue (p ≫ P) q₁ q₂ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [pantsGlue_mk, pantsGlue_mk, glue_mk, RawCap.comp_pantsGlue]

/-- Gluing cap classes glued to homotopies of loops `p₁` and `p₂` at the inputs is gluing along
the pair of pants followed by the product `p₁ ⋀ p₂` of the homotopies. -/
theorem pantsGlue_glue_glue {γ₁' γ₂' : Ω X x}
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (p₁ : (⟨γ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁'⟩)
    (p₂ : (⟨γ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₂'⟩) (q₁ : SphericalCapClass ω c γ₁')
    (q₂ : SphericalCapClass ω c γ₂') :
    pantsGlue P (glue p₁ q₁) (glue p₂ q₂) = pantsGlue (P ≫ HSpace.pathHmul p₁ p₂) q₁ q₂ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [glue_mk, glue_mk, pantsGlue_mk, pantsGlue_mk, RawCap.pantsGlue_comp_comp]

/-- **Gluing along a pair of pants with a capped first input** is gluing along a cylinder: with
the first input capped by the class of a raw cap `D₁`, gluing along `P` is gluing the cylinder
`TauCeti.Floer.RawCap.pantsCapLeft P D₁` from the second input to the output. -/
theorem pantsGlue_mk_left (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (D₁ : RawCap γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    pantsGlue P (mk ω c D₁) q₂ = glue (RawCap.pantsCapLeft P D₁) q₂ := by
  induction q₂ using induction_on with
  | h D₂ => rw [pantsGlue_mk, glue_mk, RawCap.pantsGlue_eq_pantsCapLeft_comp]

/-- **Gluing along a pair of pants with a capped second input** is gluing along a cylinder: with
the second input capped by the class of a raw cap `D₂`, gluing along `P` is gluing the cylinder
`TauCeti.Floer.RawCap.pantsCapRight P D₂` from the first input to the output. -/
theorem pantsGlue_mk_right (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (q₁ : SphericalCapClass ω c γ₁) (D₂ : RawCap γ₂) :
    pantsGlue P q₁ (mk ω c D₂) = glue (RawCap.pantsCapRight P D₂) q₁ := by
  induction q₁ using induction_on with
  | h D₁ => rw [pantsGlue_mk, glue_mk, RawCap.pantsGlue_eq_pantsCapRight_comp]

/-- Changing the first input cap class changes the glued cap class by the same class of the period
group. This needs no path-connectedness. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_left
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁' q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) : pantsGlue P q₁' q₂ -ᵥ pantsGlue P q₁ q₂ = q₁' -ᵥ q₁ := by
  induction q₁' using induction_on with | h D₁' =>
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [pantsGlue_mk, pantsGlue_mk, mk_vsub_mk, mk_vsub_mk,
      RawCap.pantsGlue_vsub_pantsGlue_left]

/-- Changing the second input cap class changes the glued cap class by the same class of the period
group. This needs no path-connectedness. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_right
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂' q₂ : SphericalCapClass ω c γ₂) :
    pantsGlue P q₁ q₂' -ᵥ pantsGlue P q₁ q₂ = q₂' -ᵥ q₂ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂' using induction_on with | h D₂' =>
  induction q₂ using induction_on with
  | h D₂ => rw [pantsGlue_mk, pantsGlue_mk, mk_vsub_mk, mk_vsub_mk,
      RawCap.pantsGlue_vsub_pantsGlue_right]

variable [PathConnectedSpace X]

/-- **Gluing cap classes is equivariant in the first input** under the spherical period group:
recapping the first input by `g` recaps the glued cap class by `g`. -/
@[simp]
theorem pantsGlue_vadd_left (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (g : SphericalPeriodGroup ω c) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) : pantsGlue P (g +ᵥ q₁) q₂ = g +ᵥ pantsGlue P q₁ q₂ := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [ofHomotopyGroup_vadd_mk, pantsGlue_mk, pantsGlue_mk, ofHomotopyGroup_vadd_mk,
      RawCap.pantsGlue_vadd_left]

/-- **Gluing cap classes is equivariant in the second input** under the spherical period group:
recapping the second input by `g` recaps the glued cap class by `g`. -/
@[simp]
theorem pantsGlue_vadd_right (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩)
    (g : SphericalPeriodGroup ω c) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) : pantsGlue P q₁ (g +ᵥ q₂) = g +ᵥ pantsGlue P q₁ q₂ := by
  obtain ⟨a, rfl⟩ := SphericalPeriodGroup.ofHomotopyGroup_surjective (ω := ω) (c := c) x g
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with
  | h D₂ => rw [ofHomotopyGroup_vadd_mk, pantsGlue_mk, pantsGlue_mk, ofHomotopyGroup_vadd_mk,
      RawCap.pantsGlue_vadd_right]

end SphericalCapClass

end Spherical

end TauCeti.Floer
