/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport

/-!
# Gluing caps of periodic orbits along seamed pairs of pants and cylinders

The generators of the capped Floer complex of a closed manifold `M` are the contractible
one-periodic orbits `x` with a cap class `q`, a class of discs bounding `x` with the orientation of
discs (`TauCeti.Floer.OrbitCapClass`, `TauCeti.Floer.CappedOrbit`). The coefficient of a pair of
pants `u` with inputs `x₁`, `x₂` and output `x₀` in the pair-of-pants product is indexed by its
class `A = D₀ + u - D₁ - D₂` in the spherical period group `Γ`, relative to caps `D₁`, `D₂`, `D₀`
of the three orbits. This file constructs the gluing of caps of the inputs along `u` for actual
orbits, which in general have three different base points, proves that it is equivariant in each
input, and deduces that the topological energy and the index of a pair of pants do not depend on
the caps. It does the same for cylinders between two orbits.

**Seamed pairs of pants.** Cut along two seams `p₁` and `p₂` running from the base points of the
inputs to the base point of the output, a pair of pants is a homotopy of loops at the base point
`x₀ 0` of the output, from the loop of `x₀` to the concatenation of the input loops conjugated
along their seams. Its homotopy class is a morphism

`P : x₀ ⟶ p₁.conjLoop x₁ ⬝ p₂.conjLoop x₂`

in the fundamental groupoid of the loop space `Ω M (x₀ 0)`. Caps of the inputs are transported
along the seams (`TauCeti.Floer.SphericalCapClass.transport`) and glued side by side on top of `P`
(`TauCeti.Floer.SphericalCapClass.pantsGlue`). This is
`TauCeti.Floer.OrbitCapClass.pantsGlue p₁ p₂ P`, the gluing map of the class of a pair of pants of
capped Hamiltonian Floer theory:
`TauCeti.Floer.productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁ q₂ q₀` is the class `A`.

**Equivariance.** On a path-connected `M`, transport and gluing commute with recapping, so the
gluing map is equivariant in each input for the recapping of orbit cap classes
(`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_left`,
`TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_right`): gluing a class `B` to the disc of an input
cap glues `B` to the disc of the glued cap. The orbit cap classes glue `B` to the disc oriented
from its centre to the orbit, the reverse of the orientation of `SphericalCapClass`, so the class
of a pair of pants is minus the class formed with the cap classes of the loops
(`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue`). With equivariance, the product-class laws
of `TauCeti.Geometry.Symplectic.Floer.Cap.Basic` and `TauCeti.Geometry.Symplectic.Floer.Cap.Sewing`
apply to actual capped orbits: recapping the output by `B` adds `B` to `A`, recapping an input
subtracts it, and `A` at arbitrary caps is its value at reference caps corrected by the recapping
classes.

**Energy and index.** For a closed `C¹` two-form `σ` whose integral over spheres is `ω`, and
Hamiltonians `Ham₁`, `Ham₂`, `Ham₀` whose fields have the orbits `x₁`, `x₂`, `x₀`, the topological
energy

`A_{Ham₁}(x₁, q₁) + A_{Ham₂}(x₂, q₂) - A_{Ham₀}(x₀, q₀) + ω(A)`

of a pair of pants does not depend on the caps
(`TauCeti.Floer.CappedOrbit.action_add_sub_add_area_productClass_eq`), since recapping raises the
capped action by the area (`TauCeti.Floer.CappedOrbit.action_vadd`). For Hamiltonian vector
fields of a symplectic form, with `c` the first Chern number on spherical classes, the expected
index `μ₁ + μ₂ - μ₀ + 2 c₁(A)` of the gradings of the capped orbits does not depend on the caps
either (`TauCeti.Floer.CappedOrbit.grading_add_sub_add_two_mul_chern_productClass_eq`); the
expected Fredholm index of the pair of pants in class `A` is this number minus half the dimension
of `M`.

**Cylinders.** A cylinder from an orbit `x₁` to an orbit `x₀`, such as a Floer cylinder or a
continuation cylinder, is a free homotopy of loops `F` from the loop of `x₁` to that of `x₀`, whose
base point moves along a seam. Caps of `x₁` lift along `F` to caps of `x₀`
(`TauCeti.Floer.SphericalCapClass.transportAlong`), equivariantly for the orbit cap classes
(`TauCeti.Floer.OrbitCapClass.transportAlong_vadd`). So the class of the cylinder relative to caps
`q₁` and `q₀`, `TauCeti.Floer.cylinderClass (OrbitCapClass.transportAlong F) q₁ q₀`, obeys the
cylinder laws of `TauCeti.Geometry.Symplectic.Floer.Cap.Cylinder`, and the topological energy
`A_{Ham₁}(x₁, q₁) - A_{Ham₀}(x₀, q₀) + ω(A)` and the index `μ₁ - μ₀ + 2 c₁(A)` of a cylinder do not
depend on the caps (`TauCeti.Floer.CappedOrbit.action_sub_add_area_cylinderClass_eq`,
`TauCeti.Floer.CappedOrbit.grading_sub_add_two_mul_chern_cylinderClass_eq`).

**Sewing a cylinder into an input.** For loops in any space, a free homotopy of loops `F` from
`γ₃` to the loop `γ₁` of the first input of a pair of pants `P` with seam `p₁` sews into it, giving
a pair of pants whose first input is `γ₃` with seam `F.basepointPath ⬝ p₁`
(`TauCeti.Floer.SphericalCapClass.sewLeft`): lifting cap classes along `F` and then gluing along
`P` is gluing along the sewn pair of pants
(`TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_left`), by transport along
the concatenated seam (`TauCeti.Floer.SphericalCapClass.transport_trans`). For a cylinder `F`
from an orbit `x₃` to the first input `x₁` of a seamed pair of pants, this gives a seamed pair of
pants from `x₃` and `x₂` to `x₀` (`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`).
So the class of the sewn pair of pants is the class of `P` plus the class of `F`, whatever the cap
of the intermediate orbit `x₁` (`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_sewLeft`),
and likewise at the second input.

## Main definitions

* `TauCeti.Floer.OrbitCapClass.pantsGlue`: gluing caps of the inputs along a seamed pair of pants.
* `TauCeti.Floer.OrbitCapClass.transportAlong`: lifting caps along a cylinder between two orbits.
* `TauCeti.Floer.SphericalCapClass.sewLeft`, `TauCeti.Floer.SphericalCapClass.sewRight`: the
  pair of pants obtained by sewing a free homotopy of loops into an input of a pair of pants.

## Main results

* `TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_left`,
  `TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_right`: gluing along a seamed pair of pants is
  equivariant in each input.
* `TauCeti.Floer.OrbitCapClass.productClass_pantsGlue`: the class of a pair of pants relative to
  orbit cap classes, in terms of the cap classes of the loops.
* `TauCeti.Floer.OrbitCapClass.transportAlong_vadd`: lifting caps along a cylinder is equivariant.
* `TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_left`,
  `TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_right`: lifting cap classes
  along a free homotopy of loops and gluing along a pair of pants is gluing along the sewn pair of
  pants, for loops in any space.
* `TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`,
  `TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_right`: a cylinder sewn into an input of
  a seamed pair of pants gives a seamed pair of pants with the concatenated seam.
* `TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_sewLeft`,
  `TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_sewRight`: the class of the sewn pair of
  pants is the sum of the classes of the pieces.
* `TauCeti.Floer.CappedOrbit.action_add_sub_add_area_productClass_eq`,
  `TauCeti.Floer.CappedOrbit.grading_add_sub_add_two_mul_chern_productClass_eq`: the topological
  energy and the index of a pair of pants do not depend on the caps.
* `TauCeti.Floer.CappedOrbit.action_sub_add_area_cylinderClass_eq`,
  `TauCeti.Floer.CappedOrbit.grading_sub_add_two_mul_chern_cylinderClass_eq`: the same for a
  cylinder.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the classes of
  connecting cylinders.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their boundary orbits.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap AlgebraicTopology HomotopyGroup
-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer

/-! ### Sewing a free homotopy of loops into an input of a pair of pants -/

namespace SphericalCapClass

section Sewing

variable {X : Type} [TopologicalSpace X] {x y₁ y₂ y₃ : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ δ : Ω X x} {γ₁ : Ω X y₁} {γ₂ : Ω X y₂} {γ₃ : Ω X y₃}

/-- **A free homotopy of loops sewn into the first input of a pair of pants.** For a pair of pants
`P : γ₀ ⟶ p₁.conjLoop γ₁ ⬝ δ` whose first input is the loop `γ₁` conjugated along a seam `p₁`,
and a free homotopy of loops `F` from `γ₃` to `γ₁`, this is the pair of pants from `γ₀` to
`(F.basepointPath ⬝ p₁).conjLoop γ₃ ⬝ δ`: `P` followed, on the first factor of the concatenated
input loops, by the based homotopy of `F` conjugated along `p₁`, reversed, and the
reparametrization `Path.conjLoopTransPath` of `γ₃` conjugated along the concatenated seam. -/
noncomputable def sewLeft (p₁ : Path y₁ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans δ⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₁ fun g => g 0 = g 1) :
    (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨((F.basepointPath.trans p₁).conjLoop γ₃).trans δ⟩ :=
  P ≫ HSpace.pathHmul ((inv F.conjLoopHom).map p₁.conjLoop ≫
    inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (F.basepointPath.conjLoopTransPath p₁ γ₃)))) (𝟙 _)

theorem sewLeft_def (p₁ : Path y₁ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans δ⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₁ fun g => g 0 = g 1) :
    sewLeft p₁ P F =
      P ≫ HSpace.pathHmul ((inv F.conjLoopHom).map p₁.conjLoop ≫
        inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
          (F.basepointPath.conjLoopTransPath p₁ γ₃)))) (𝟙 _) :=
  (rfl)

/-- **A free homotopy of loops sewn into the second input of a pair of pants.** For a pair of
pants `P : γ₀ ⟶ δ ⬝ p₂.conjLoop γ₂` and a free homotopy of loops `F` from `γ₃` to `γ₂`, this is
the pair of pants from `γ₀` to `δ ⬝ (F.basepointPath ⬝ p₂).conjLoop γ₃`, built as
`TauCeti.Floer.SphericalCapClass.sewLeft` on the second factor of the input loops. -/
noncomputable def sewRight (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨δ.trans (p₂.conjLoop γ₂)⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₂ fun g => g 0 = g 1) :
    (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨δ.trans ((F.basepointPath.trans p₂).conjLoop γ₃)⟩ :=
  P ≫ HSpace.pathHmul (𝟙 _) ((inv F.conjLoopHom).map p₂.conjLoop ≫
    inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (F.basepointPath.conjLoopTransPath p₂ γ₃))))

theorem sewRight_def (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨δ.trans (p₂.conjLoop γ₂)⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₂ fun g => g 0 = g 1) :
    sewRight p₂ P F =
      P ≫ HSpace.pathHmul (𝟙 _) ((inv F.conjLoopHom).map p₂.conjLoop ≫
        inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
          (F.basepointPath.conjLoopTransPath p₂ γ₃)))) :=
  (rfl)

/-- **A free homotopy of loops glued into the first input of a pair of pants.** Lifting a cap
class `q₃` of `γ₃` along a free homotopy of loops `F` from `γ₃` to `γ₁`, transporting it along the
seam `p₁` and gluing it along `P` is gluing along the sewn pair of pants
`TauCeti.Floer.SphericalCapClass.sewLeft p₁ P F` after transport along the concatenated seam
`F.basepointPath ⬝ p₁`. -/
theorem pantsGlue_transport_transportAlong_left (p₁ : Path y₁ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans δ⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₁ fun g => g 0 = g 1)
    (q₃ : SphericalCapClass ω c γ₃) (q : SphericalCapClass ω c δ) :
    pantsGlue P (transport p₁ (transportAlong F q₃)) q =
      pantsGlue (sewLeft p₁ P F) (transport (F.basepointPath.trans p₁) q₃) q := by
  simp only [sewLeft_def, transportAlong_def, transport_glue, transport_trans,
    ← pantsGlue_glue_glue, ← glue_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    glue_id]

/-- **A free homotopy of loops glued into the second input of a pair of pants.** Lifting a cap
class `q₃` of `γ₃` along a free homotopy of loops `F` from `γ₃` to `γ₂`, transporting it along the
seam `p₂` and gluing it along `P` is gluing along the sewn pair of pants
`TauCeti.Floer.SphericalCapClass.sewRight p₂ P F` after transport along the concatenated seam
`F.basepointPath ⬝ p₂`. -/
theorem pantsGlue_transport_transportAlong_right (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨δ.trans (p₂.conjLoop γ₂)⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₂ fun g => g 0 = g 1)
    (q : SphericalCapClass ω c δ) (q₃ : SphericalCapClass ω c γ₃) :
    pantsGlue P q (transport p₂ (transportAlong F q₃)) =
      pantsGlue (sewRight p₂ P F) q (transport (F.basepointPath.trans p₂) q₃) := by
  simp only [sewRight_def, transportAlong_def, transport_glue, transport_trans,
    ← pantsGlue_glue_glue, ← glue_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    glue_id]

end Sewing

end SphericalCapClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X₀ X₁ X₂ : ℝ → (x : M) → TangentSpace I x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {x₀ : contractiblePeriodicSolutions X₀ 1} {x₁ : contractiblePeriodicSolutions X₁ 1}
  {x₂ : contractiblePeriodicSolutions X₂ 1}

/-! ### Seamed pairs of pants -/

namespace OrbitCapClass

section PairOfPants

variable (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- **Gluing caps of orbits along a seamed pair of pants.** For seams `p₁` and `p₂` from the base
points of the input orbits `x₁` and `x₂` to the base point of the output orbit `x₀`, and a pair of
pants `P`, a homotopy class of homotopies of loops at `x₀ 0` from the loop of `x₀` to the
concatenation of the input loops conjugated along the seams, the cap class of `x₀` obtained by
transporting cap classes `q₁` of `x₁` and `q₂` of `x₂` along the seams and gluing them side by
side on top of `P`. -/
def pantsGlue (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) : OrbitCapClass ω c x₀ :=
  toSphericalCapClass.symm <| SphericalCapClass.pantsGlue P
    (SphericalCapClass.transport p₁ (toSphericalCapClass q₁))
    (SphericalCapClass.transport p₂ (toSphericalCapClass q₂))

/-- The glued cap class is computed on the cap classes of the loops by transport along the seams
and `TauCeti.Floer.SphericalCapClass.pantsGlue`. -/
@[simp]
theorem toSphericalCapClass_pantsGlue (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) :
    toSphericalCapClass (pantsGlue p₁ p₂ P q₁ q₂) =
      SphericalCapClass.pantsGlue P (SphericalCapClass.transport p₁ (toSphericalCapClass q₁))
        (SphericalCapClass.transport p₂ (toSphericalCapClass q₂)) :=
  Equiv.apply_symm_apply _ _

variable [PathConnectedSpace M]

/-- **The class of a seamed pair of pants** relative to orbit cap classes `q₁`, `q₂`, `q₀` is minus
its class relative to the corresponding cap classes of the loops, since orbit cap classes glue
classes of the period group to the disc with the opposite orientation. -/
theorem productClass_pantsGlue (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ =
      -productClass (SphericalCapClass.pantsGlue P)
        (SphericalCapClass.transport p₁ (toSphericalCapClass q₁))
        (SphericalCapClass.transport p₂ (toSphericalCapClass q₂)) (toSphericalCapClass q₀) := by
  rw [productClass_def, productClass_def, vsub_def, toSphericalCapClass_pantsGlue]

/-- **Gluing along a seamed pair of pants is equivariant in the first input**: gluing a class `B`
of the period group to the disc of the first input cap glues `B` to the disc of the glued cap. -/
@[simp]
theorem pantsGlue_vadd_left (B : SphericalPeriodGroup ω c) (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) : pantsGlue p₁ p₂ P (B +ᵥ q₁) q₂ = B +ᵥ pantsGlue p₁ p₂ P q₁ q₂ :=
  toSphericalCapClass.injective (by simp)

/-- **Gluing along a seamed pair of pants is equivariant in the second input**: gluing a class
`B` of the period group to the disc of the second input cap glues `B` to the disc of the glued
cap. -/
@[simp]
theorem pantsGlue_vadd_right (B : SphericalPeriodGroup ω c) (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) : pantsGlue p₁ p₂ P q₁ (B +ᵥ q₂) = B +ᵥ pantsGlue p₁ p₂ P q₁ q₂ :=
  toSphericalCapClass.injective (by simp)

/-- Changing the first input cap changes the glued cap by the same class of the period group. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_left (q₁' q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) :
    pantsGlue p₁ p₂ P q₁' q₂ -ᵥ pantsGlue p₁ p₂ P q₁ q₂ = q₁' -ᵥ q₁ := by
  rw [← vsub_vadd q₁' q₁, pantsGlue_vadd_left, vadd_vsub, vsub_vadd]

/-- Changing the second input cap changes the glued cap by the same class of the period group. -/
@[simp]
theorem pantsGlue_vsub_pantsGlue_right (q₁ : OrbitCapClass ω c x₁) (q₂' q₂ : OrbitCapClass ω c x₂) :
    pantsGlue p₁ p₂ P q₁ q₂' -ᵥ pantsGlue p₁ p₂ P q₁ q₂ = q₂' -ᵥ q₂ := by
  rw [← vsub_vadd q₂' q₂, pantsGlue_vadd_right, vadd_vsub, vsub_vadd]

end PairOfPants

/-! ### Cylinders between orbits -/

section Cylinder

variable (F : HomotopyWith (orbitLoop x₁ : C(unitInterval, M)) (orbitLoop x₀) fun g => g 0 = g 1)

/-- **Lifting caps of orbits along a cylinder.** For a free homotopy of loops `F` from the loop of
the orbit `x₁` to that of the orbit `x₀`, such as a Floer cylinder, the cap class of `x₀` obtained
by following a cap class of `x₁` along the loops of `F`
(`TauCeti.Floer.SphericalCapClass.transportAlong`). -/
def transportAlong (q : OrbitCapClass ω c x₁) : OrbitCapClass ω c x₀ :=
  toSphericalCapClass.symm (SphericalCapClass.transportAlong F (toSphericalCapClass q))

/-- The lifted cap class is computed on the cap classes of the loops by
`TauCeti.Floer.SphericalCapClass.transportAlong`. -/
@[simp]
theorem toSphericalCapClass_transportAlong (q : OrbitCapClass ω c x₁) :
    toSphericalCapClass (transportAlong F q) =
      SphericalCapClass.transportAlong F (toSphericalCapClass q) :=
  Equiv.apply_symm_apply _ _

/-- Lifting caps along a cylinder preserves the class of the period group by which two cap classes
differ. -/
@[simp]
theorem transportAlong_vsub_transportAlong (q' q : OrbitCapClass ω c x₁) :
    transportAlong F q' -ᵥ transportAlong F q = q' -ᵥ q := by
  rw [vsub_def, vsub_def, toSphericalCapClass_transportAlong, toSphericalCapClass_transportAlong,
    SphericalCapClass.transportAlong_vsub_transportAlong]

variable [PathConnectedSpace M]

/-- **The class of a cylinder** relative to orbit cap classes `q₁` and `q₀` is minus its class
relative to the corresponding cap classes of the loops. -/
theorem cylinderClass_transportAlong (q₁ : OrbitCapClass ω c x₁) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (transportAlong F) q₁ q₀ =
      -cylinderClass (SphericalCapClass.transportAlong F) (toSphericalCapClass q₁)
        (toSphericalCapClass q₀) := by
  rw [cylinderClass_def, cylinderClass_def, vsub_def, toSphericalCapClass_transportAlong]

/-- **Lifting caps along a cylinder is equivariant**: gluing a class `B` of the period group to the
disc of a cap class of `x₁` glues `B` to the disc of the lifted cap class. -/
@[simp]
theorem transportAlong_vadd (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x₁) :
    transportAlong F (B +ᵥ q) = B +ᵥ transportAlong F q :=
  toSphericalCapClass.injective (by simp)

end Cylinder

/-! ### Cylinders glued into the inputs of a seamed pair of pants -/

section Sewing

variable {X₃ : ℝ → (x : M) → TangentSpace I x} {x₃ : contractiblePeriodicSolutions X₃ 1}
  (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- **A cylinder glued into the first input of a seamed pair of pants.** Let `F` be a cylinder
from an orbit `x₃` to the first input `x₁` of a seamed pair of pants `P` with seams `p₁`, `p₂`.
Lifting a cap class of `x₃` along `F` and gluing along `P` is gluing along the seamed pair of
pants `TauCeti.Floer.SphericalCapClass.sewLeft p₁ P F`, with seams `F.basepointPath ⬝ p₁` and
`p₂`, obtained by sewing `F` into the first input. -/
theorem pantsGlue_transportAlong_left
    (F : HomotopyWith (orbitLoop x₃ : C(unitInterval, M)) (orbitLoop x₁) fun g => g 0 = g 1)
    (q₃ : OrbitCapClass ω c x₃) (q₂ : OrbitCapClass ω c x₂) :
    pantsGlue p₁ p₂ P (transportAlong F q₃) q₂ =
      pantsGlue (F.basepointPath.trans p₁) p₂ (SphericalCapClass.sewLeft p₁ P F) q₃ q₂ :=
  toSphericalCapClass.injective <| by
    simp only [toSphericalCapClass_pantsGlue, toSphericalCapClass_transportAlong,
      SphericalCapClass.pantsGlue_transport_transportAlong_left]

/-- **A cylinder glued into the second input of a seamed pair of pants.** Lifting a cap class of
`x₃` along a cylinder `F` from `x₃` to the second input `x₂` and gluing along `P` is gluing along
the seamed pair of pants `TauCeti.Floer.SphericalCapClass.sewRight p₂ P F`, with seams `p₁` and
`F.basepointPath ⬝ p₂`, obtained by sewing `F` into the second input. -/
theorem pantsGlue_transportAlong_right
    (F : HomotopyWith (orbitLoop x₃ : C(unitInterval, M)) (orbitLoop x₂) fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₃ : OrbitCapClass ω c x₃) :
    pantsGlue p₁ p₂ P q₁ (transportAlong F q₃) =
      pantsGlue p₁ (F.basepointPath.trans p₂) (SphericalCapClass.sewRight p₂ P F) q₁ q₃ :=
  toSphericalCapClass.injective <| by
    simp only [toSphericalCapClass_pantsGlue, toSphericalCapClass_transportAlong,
      SphericalCapClass.pantsGlue_transport_transportAlong_right]

variable [PathConnectedSpace M]

/-- **Class addition for a cylinder sewn into the first input.** The class of the seamed pair of
pants obtained by sewing a cylinder `F` from `x₃` to `x₁` into the first input of `P`, relative to
caps `q₃`, `q₂`, `q₀`, is the class of `P` relative to `q₁`, `q₂`, `q₀` plus the class of `F`
relative to `q₃` and `q₁`, for any cap class `q₁` of the intermediate orbit `x₁`. -/
theorem productClass_pantsGlue_sewLeft
    (F : HomotopyWith (orbitLoop x₃ : C(unitInterval, M)) (orbitLoop x₁) fun g => g 0 = g 1)
    (q₃ : OrbitCapClass ω c x₃) (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue (F.basepointPath.trans p₁) p₂ (SphericalCapClass.sewLeft p₁ P F))
        q₃ q₂ q₀ =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₃ q₁ := by
  rw [← funext₂ (pantsGlue_transportAlong_left p₁ p₂ P F)]
  -- the second input is sewn to the identity cylinder, of class zero
  refine (productClass_comp_in (transportAlong F) id (pantsGlue p₁ p₂ P)
    (pantsGlue_vadd_left p₁ p₂ P) (pantsGlue_vadd_right p₁ p₂ P) q₃ q₂ q₁ q₂ q₀).trans ?_
  rw [cylinderClass_def (glue := id), id_eq, vsub_self, add_zero]

/-- **Class addition for a cylinder sewn into the second input.** The class of the seamed pair of
pants obtained by sewing a cylinder `F` from `x₃` to `x₂` into the second input of `P`, relative to
caps `q₁`, `q₃`, `q₀`, is the class of `P` relative to `q₁`, `q₂`, `q₀` plus the class of `F`
relative to `q₃` and `q₂`, for any cap class `q₂` of the intermediate orbit `x₂`. -/
theorem productClass_pantsGlue_sewRight
    (F : HomotopyWith (orbitLoop x₃ : C(unitInterval, M)) (orbitLoop x₂) fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₃ : OrbitCapClass ω c x₃) (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue p₁ (F.basepointPath.trans p₂) (SphericalCapClass.sewRight p₂ P F))
        q₁ q₃ q₀ =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₃ q₂ := by
  rw [← funext₂ (pantsGlue_transportAlong_right p₁ p₂ P F)]
  -- the first input is sewn to the identity cylinder, of class zero
  refine (productClass_comp_in id (transportAlong F) (pantsGlue p₁ p₂ P)
    (pantsGlue_vadd_left p₁ p₂ P) (pantsGlue_vadd_right p₁ p₂ P) q₁ q₃ q₁ q₂ q₀).trans ?_
  rw [cylinderClass_def (glue := id), id_eq, vsub_self, add_zero]

end Sewing

end OrbitCapClass

/-! ### The topological energy and the index do not depend on the caps -/

namespace CappedOrbit

section Action

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M]
  {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
  (hω : ∀ y a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- **The topological energy of a pair of pants does not depend on the caps.** For a seamed pair
of pants `P` with inputs `x₁`, `x₂` and output `x₀`, and Hamiltonians `Ham₁`, `Ham₂`, `Ham₀`, the
topological energy `A_{Ham₁}(x₁, q₁) + A_{Ham₂}(x₂, q₂) - A_{Ham₀}(x₀, q₀) + ω(A)` of `P` in its
class `A` relative to the caps `q₁`, `q₂`, `q₀` takes the same value for all choices of caps. -/
theorem action_add_sub_add_area_productClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₂ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    (Ham₁ Ham₂ Ham₀ : ℝ → M → ℝ) (p₁ : Path (x₁.val 0) (x₀.val 0))
    (p₂ : Path (x₂.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₂ q₂' : OrbitCapClass ω c x₂)
    (q₀ q₀' : OrbitCapClass ω c x₀) :
    action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁⟩ + action hX₂ hσ hdσ hω Ham₂ ⟨x₂, q₂⟩ -
        action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀⟩ +
        PeriodGroup.area _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁ q₂ q₀) =
      action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁'⟩ + action hX₂ hσ hdσ hω Ham₂ ⟨x₂, q₂'⟩ -
          action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀'⟩ +
        PeriodGroup.area _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁' q₂' q₀') :=
  add_sub_add_map_productClass_eq (PeriodGroup.area _ _)
    (f₁ := fun q ↦ action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q⟩)
    (f₂ := fun q ↦ action hX₂ hσ hdσ hω Ham₂ ⟨x₂, q⟩)
    (f₀ := fun q ↦ action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q⟩)
    (OrbitCapClass.pantsGlue_vadd_left p₁ p₂ P) (OrbitCapClass.pantsGlue_vadd_right p₁ p₂ P)
    (fun _ _ ↦ by rw [action_vadd, add_comm]) (fun _ _ ↦ by rw [action_vadd, add_comm])
    (fun _ _ ↦ by rw [action_vadd, add_comm]) q₁ q₁' q₂ q₂' q₀ q₀'

/-- **The topological energy of a cylinder does not depend on the caps.** For a free homotopy of
loops `F` from the orbit `x₁` to the orbit `x₀`, and Hamiltonians `Ham₁` and `Ham₀`, the
topological energy `A_{Ham₁}(x₁, q₁) - A_{Ham₀}(x₀, q₀) + ω(A)` of `F` in its class `A` relative to
the caps `q₁` and `q₀` takes the same value for all choices of caps. -/
theorem action_sub_add_area_cylinderClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    (Ham₁ Ham₀ : ℝ → M → ℝ)
    (F : HomotopyWith (orbitLoop x₁ : C(unitInterval, M)) (orbitLoop x₀) fun g => g 0 = g 1)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₀ q₀' : OrbitCapClass ω c x₀) :
    action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁⟩ - action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀⟩ +
        PeriodGroup.area _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁ q₀) =
      action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q₁'⟩ - action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q₀'⟩ +
        PeriodGroup.area _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁' q₀') :=
  sub_add_map_cylinderClass_eq (PeriodGroup.area _ _)
    (f₁ := fun q ↦ action hX₁ hσ hdσ hω Ham₁ ⟨x₁, q⟩)
    (f₀ := fun q ↦ action hX₀ hσ hdσ hω Ham₀ ⟨x₀, q⟩)
    (OrbitCapClass.transportAlong_vadd F) (fun _ _ ↦ by rw [action_vadd, add_comm])
    (fun _ _ ↦ by rw [action_vadd, add_comm]) q₁ q₁' q₀ q₀'

end Action

section Grading

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- **The index of a pair of pants does not depend on the caps.** For a seamed pair of pants `P`
with inputs `x₁`, `x₂` and output `x₀`, orbits of the Hamiltonian vector fields of `Ham₁`, `Ham₂`,
`Ham₀` for a symplectic form `σ`, and `c` the first Chern number of `σ` on spherical classes, the
number `μ₁(q₁) + μ₂(q₂) - μ₀(q₀) + 2 c₁(A)` of the gradings of the capped orbits and the class `A`
of `P` relative to the caps takes the same value for all choices of caps. -/
theorem grading_add_sub_add_two_mul_chern_productClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₂ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    {Ham₁ Ham₂ Ham₀ : ℝ → M → ℝ} (hXH₁ : ∀ t, σ.IsHamiltonianVectorField (Ham₁ t) (X₁ t))
    (hXH₂ : ∀ t, σ.IsHamiltonianVectorField (Ham₂ t) (X₂ t))
    (hXH₀ : ∀ t, σ.IsHamiltonianVectorField (Ham₀ t) (X₀ t))
    (hHam₁ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₁ t)) (hHam₂ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₂ t))
    (hHam₀ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₀ t)) (p₁ : Path (x₁.val 0) (x₀.val 0))
    (p₂ : Path (x₂.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₂ q₂' : OrbitCapClass ω c x₂)
    (q₀ q₀' : OrbitCapClass ω c x₀) :
    grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁⟩ + grading hX₂ hσ hXH₂ hHam₂ hc ⟨x₂, q₂⟩ -
        grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀⟩ +
        2 * PeriodGroup.chern _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁ q₂ q₀) =
      grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁'⟩ + grading hX₂ hσ hXH₂ hHam₂ hc ⟨x₂, q₂'⟩ -
          grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀'⟩ +
        2 * PeriodGroup.chern _ _ (productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁' q₂' q₀') :=
  add_sub_add_two_mul_chern_productClass_eq
    (m₁ := fun q ↦ grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q⟩)
    (m₂ := fun q ↦ grading hX₂ hσ hXH₂ hHam₂ hc ⟨x₂, q⟩)
    (m₀ := fun q ↦ grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q⟩)
    (OrbitCapClass.pantsGlue_vadd_left p₁ p₂ P) (OrbitCapClass.pantsGlue_vadd_right p₁ p₂ P)
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm])
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm])
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm]) q₁ q₁' q₂ q₂' q₀ q₀'

/-- **The index of a cylinder does not depend on the caps.** For a free homotopy of loops `F`
from the orbit `x₁` to the orbit `x₀` of the Hamiltonian vector fields of `Ham₁` and `Ham₀` for a
symplectic form `σ`, and `c` the first Chern number of `σ` on spherical classes, the number
`μ₁(q₁) - μ₀(q₀) + 2 c₁(A)` of the gradings of the capped orbits and the class `A` of `F` relative
to the caps takes the same value for all choices of caps. -/
theorem grading_sub_add_two_mul_chern_cylinderClass_eq
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₁ p.1 p.2⟩ : TangentBundle I M)))
    (hX₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X₀ p.1 p.2⟩ : TangentBundle I M)))
    {Ham₁ Ham₀ : ℝ → M → ℝ} (hXH₁ : ∀ t, σ.IsHamiltonianVectorField (Ham₁ t) (X₁ t))
    (hXH₀ : ∀ t, σ.IsHamiltonianVectorField (Ham₀ t) (X₀ t))
    (hHam₁ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₁ t)) (hHam₀ : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham₀ t))
    (F : HomotopyWith (orbitLoop x₁ : C(unitInterval, M)) (orbitLoop x₀) fun g => g 0 = g 1)
    (q₁ q₁' : OrbitCapClass ω c x₁) (q₀ q₀' : OrbitCapClass ω c x₀) :
    grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁⟩ - grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀⟩ +
        2 * PeriodGroup.chern _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁ q₀) =
      grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q₁'⟩ - grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q₀'⟩ +
        2 * PeriodGroup.chern _ _ (cylinderClass (OrbitCapClass.transportAlong F) q₁' q₀') :=
  sub_add_two_mul_chern_cylinderClass_eq
    (m₁ := fun q ↦ grading hX₁ hσ hXH₁ hHam₁ hc ⟨x₁, q⟩)
    (m₀ := fun q ↦ grading hX₀ hσ hXH₀ hHam₀ hc ⟨x₀, q⟩)
    (OrbitCapClass.transportAlong_vadd F)
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm])
    (fun _ _ ↦ by rw [grading_vadd, PeriodGroup.degree_apply, add_comm]) q₁ q₁' q₀ q₀'

end Grading

end CappedOrbit

end TauCeti.Floer
