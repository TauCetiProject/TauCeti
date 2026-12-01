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

**Cylinders glued into an input.** A cylinder `F` from an orbit `x₁'` to the first input `x₁` of a
seamed pair of pants `P`, such as a Floer cylinder breaking off at that input, glues to `P` into a
seamed pair of pants with inputs `x₁'` and `x₂`: its first seam is the seam of `F` followed by
`p₁`, and its homotopy of loops is `P` followed by the based homotopy `F.conjLoopTransHom p₁` on
the first input. Lifting cap classes along `F` and then gluing along `P` is gluing along this
composite, for loops in any space
(`TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_left`) and for orbits
(`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`, and
`TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_right` at the second input), and the class
of the composite is the class of `P` plus the class of `F`, whatever cap class is chosen at the
intermediate orbit (`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_left`,
`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_right`).

**Cylinders glued to the output.** A cylinder `F` from the output `x₀` of a seamed pair of pants
`P` to an orbit `x₀'`, such as a Floer cylinder breaking off at the output, glues to `P` into a
seamed pair of pants with output `x₀'`, `F.outputPantsHom p₁ p₂ P`: its seams are `p₁` and `p₂`
followed by the seam of `F`, and its homotopy of loops at `x₀' 0` is `F` read backwards, followed by
`P` conjugated along the seam of `F` (`TauCeti.Floer.SphericalCapClass.transport_pantsGlue`) and by
the reparametrizations of the iterated conjugates of the input loops. Gluing cap classes along `P`
and lifting the result along `F` is gluing along this composite, for loops in any space
(`TauCeti.Floer.SphericalCapClass.transportAlong_pantsGlue_transport`) and for orbits
(`TauCeti.Floer.OrbitCapClass.transportAlong_pantsGlue`), and the class of the composite is the
class of `P` plus the class of `F`, whatever cap class is chosen at the intermediate orbit
(`TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_outputPantsHom`). With the input case, the
class of a pair of pants is additive under gluing a cylinder into any of its three ends.

## Main definitions

* `TauCeti.Floer.OrbitCapClass.pantsGlue`: gluing caps of the inputs along a seamed pair of pants.
* `TauCeti.Floer.OrbitCapClass.transportAlong`: lifting caps along a cylinder between two orbits.
* `ContinuousMap.HomotopyWith.outputPantsHom`: the seamed pair of pants with a free homotopy of
  loops glued to its output.

## Main results

* `TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_left`,
  `TauCeti.Floer.OrbitCapClass.pantsGlue_vadd_right`: gluing along a seamed pair of pants is
  equivariant in each input.
* `TauCeti.Floer.OrbitCapClass.productClass_pantsGlue`: the class of a pair of pants relative to
  orbit cap classes, in terms of the cap classes of the loops.
* `TauCeti.Floer.OrbitCapClass.transportAlong_vadd`: lifting caps along a cylinder is equivariant.
* `TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_left`,
  `TauCeti.Floer.SphericalCapClass.pantsGlue_transport_transportAlong_right`: for loops in any
  space, a free homotopy of loops glued into an input of a pair of pants with seams gives a pair of
  pants with the concatenated seam.
* `TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`,
  `TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_right`: a cylinder glued into an input of a
  seamed pair of pants gives a seamed pair of pants.
* `TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_left`,
  `TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_transportAlong_right`: the classes of the
  pair of pants and of the cylinder add.
* `TauCeti.Floer.SphericalCapClass.transportAlong_pantsGlue`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_pantsGlue_transport`: for loops in any space,
  a free homotopy of loops glued to the output of a pair of pants, with or without seams, gives a
  pair of pants at the base point of its end.
* `TauCeti.Floer.OrbitCapClass.transportAlong_pantsGlue`: a cylinder glued to the output of a
  seamed pair of pants gives a seamed pair of pants.
* `TauCeti.Floer.OrbitCapClass.productClass_pantsGlue_outputPantsHom`: the classes of the pair of
  pants and of the cylinder add.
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

/-! ### Free homotopies of loops glued into an input of a pair of pants -/

namespace SphericalCapClass

section InputHomotopy

variable {X : Type} [TopologicalSpace X] {x y₁ y₂ y₃ : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ δ : Ω X x} {γ₁ : Ω X y₁} {γ₂ : Ω X y₂} {γ₃ : Ω X y₃}

/-- **A free homotopy of loops glued into the first input of a pair of pants.** Lifting a cap
class `q₃` of `γ₃` along a free homotopy of loops `F` from `γ₃` to `γ₁`, transporting it along a
seam `p₁` and gluing it along a pair of pants `P` is gluing along `P` followed by the based
homotopy `F.conjLoopTransHom p₁` on the first input, after transport along the concatenated seam
`F.basepointPath ⬝ p₁`. -/
theorem pantsGlue_transport_transportAlong_left (p₁ : Path y₁ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans δ⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₁ fun g => g 0 = g 1)
    (q₃ : SphericalCapClass ω c γ₃) (q : SphericalCapClass ω c δ) :
    pantsGlue P (transport p₁ (transportAlong F q₃)) q =
      pantsGlue (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _))
        (transport (F.basepointPath.trans p₁) q₃) q := by
  rw [transport_transportAlong, ← pantsGlue_glue_glue, glue_id]

/-- **A free homotopy of loops glued into the second input of a pair of pants.** Lifting a cap
class `q₃` of `γ₃` along a free homotopy of loops `F` from `γ₃` to `γ₂`, transporting it along a
seam `p₂` and gluing it along a pair of pants `P` is gluing along `P` followed by the based
homotopy `F.conjLoopTransHom p₂` on the second input, after transport along the concatenated seam
`F.basepointPath ⬝ p₂`. -/
theorem pantsGlue_transport_transportAlong_right (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨δ.trans (p₂.conjLoop γ₂)⟩)
    (F : HomotopyWith (γ₃ : C(unitInterval, X)) γ₂ fun g => g 0 = g 1)
    (q : SphericalCapClass ω c δ) (q₃ : SphericalCapClass ω c γ₃) :
    pantsGlue P q (transport p₂ (transportAlong F q₃)) =
      pantsGlue (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂)) q
        (transport (F.basepointPath.trans p₂) q₃) := by
  rw [transport_transportAlong, ← pantsGlue_glue_glue, glue_id]

end InputHomotopy

section OutputHomotopy

variable {X : Type} [TopologicalSpace X] {x y y₁ y₂ : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ : Ω X x} {γ₀' : Ω X y} {γ₁ γ₂ : Ω X x}

/-- **A free homotopy of loops glued to the output of a pair of pants.** Gluing cap classes along
a pair of pants `P : γ₀ ⟶ γ₁ ⬝ γ₂` and lifting the glued class along a free homotopy of loops `F`
from `γ₀` to `γ₀'` is gluing, after transport along the seam `F.basepointPath`, along a pair of
pants at the base point of `γ₀'`: `F` read backwards, followed by the conjugate of `P` along the
seam and the comparison `Path.conjLoopTransHom` of the conjugate of `γ₁ ⬝ γ₂` with the
concatenation of the conjugates. -/
theorem transportAlong_pantsGlue
    (F : HomotopyWith (γ₀ : C(unitInterval, X)) γ₀' fun g => g 0 = g 1)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨γ₁.trans γ₂⟩) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) :
    transportAlong F (pantsGlue P q₁ q₂) =
      pantsGlue (inv F.conjLoopHom ≫ (FundamentalGroupoid.map F.basepointPath.conjLoop).map P ≫
          F.basepointPath.conjLoopTransHom γ₁ γ₂)
        (transport F.basepointPath q₁) (transport F.basepointPath q₂) := by
  rw [transportAlong_def, transport_pantsGlue, glue_pantsGlue]

end OutputHomotopy

section OutputSeams

variable {X : Type} [TopologicalSpace X] {x y y₁ y₂ : X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {γ₀ : Ω X x} {γ₀' : Ω X y} {γ₁ : Ω X y₁} {γ₂ : Ω X y₂}

/-- **The seamed pair of pants with a free homotopy of loops glued to its output.** For a pair of
pants `P` from `γ₀` to the concatenation of the loops `γ₁` and `γ₂` conjugated along seams `p₁`
and `p₂`, and a free homotopy of loops `F` from `γ₀` to `γ₀'`, the pair of pants at the base point
of `γ₀'` with the seams `p₁ ⬝ F.basepointPath` and `p₂ ⬝ F.basepointPath`: `F` read backwards, the
conjugate of `P` along the seam of `F`, the comparison `Path.conjLoopTransHom` of the conjugate of
a concatenation with the concatenation of the conjugates, and on each input the reparametrization
`Path.conjLoopTransPath` read backwards, from the loop conjugated along `p_i` and then along the
seam of `F` to the loop conjugated along the concatenated seam. -/
def _root_.ContinuousMap.HomotopyWith.outputPantsHom
    (F : HomotopyWith (γ₀ : C(unitInterval, X)) γ₀' fun g => g 0 = g 1) (p₁ : Path y₁ x)
    (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩) :
    (⟨γ₀'⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨((p₁.trans F.basepointPath).conjLoop γ₁).trans ((p₂.trans F.basepointPath).conjLoop γ₂)⟩ :=
  inv F.conjLoopHom ≫ (FundamentalGroupoid.map F.basepointPath.conjLoop).map P ≫
    F.basepointPath.conjLoopTransHom (p₁.conjLoop γ₁) (p₂.conjLoop γ₂) ≫
      HSpace.pathHmul
        (inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₁ F.basepointPath γ₁))))
        (inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₂ F.basepointPath γ₂))))

theorem _root_.ContinuousMap.HomotopyWith.outputPantsHom_def
    (F : HomotopyWith (γ₀ : C(unitInterval, X)) γ₀' fun g => g 0 = g 1) (p₁ : Path y₁ x)
    (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩) :
    F.outputPantsHom p₁ p₂ P =
      inv F.conjLoopHom ≫ (FundamentalGroupoid.map F.basepointPath.conjLoop).map P ≫
        F.basepointPath.conjLoopTransHom (p₁.conjLoop γ₁) (p₂.conjLoop γ₂) ≫
          HSpace.pathHmul
            (inv (FundamentalGroupoid.fromPath
              (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₁ F.basepointPath γ₁))))
            (inv (FundamentalGroupoid.fromPath
              (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₂ F.basepointPath γ₂)))) :=
  (rfl)

/-- **A free homotopy of loops glued to the output of a seamed pair of pants.** Transporting cap
classes `q₁` of `γ₁` and `q₂` of `γ₂` along seams `p₁` and `p₂`, gluing them along a pair of pants
`P` and lifting the result along a free homotopy of loops `F` out of its output is gluing them
along the seamed pair of pants `F.outputPantsHom p₁ p₂ P`, after transport along the concatenated
seams `p₁ ⬝ F.basepointPath` and `p₂ ⬝ F.basepointPath`. -/
theorem transportAlong_pantsGlue_transport
    (F : HomotopyWith (γ₀ : C(unitInterval, X)) γ₀' fun g => g 0 = g 1) (p₁ : Path y₁ x)
    (p₂ : Path y₂ x)
    (P : (⟨γ₀⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨(p₁.conjLoop γ₁).trans (p₂.conjLoop γ₂)⟩)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    transportAlong F (pantsGlue P (transport p₁ q₁) (transport p₂ q₂)) =
      pantsGlue (F.outputPantsHom p₁ p₂ P) (transport (p₁.trans F.basepointPath) q₁)
        (transport (p₂.trans F.basepointPath) q₂) := by
  rw [transportAlong_pantsGlue, transport_trans p₁, transport_trans p₂, pantsGlue_glue_glue]
  congr 1
  rw [ContinuousMap.HomotopyWith.outputPantsHom_def]
  -- the products of the reparametrizations and their inverses cancel; the middle objects of the
  -- composites agree with those of `HSpace.pathHmul_comp` only after unfolding the H-space
  -- structure of the loop space, so the reassociation is written as a term
  have h := (HSpace.pathHmul_comp (Y := Ω X y) _ _ _ _).symm.trans
    ((congrArg₂ HSpace.pathHmul (IsIso.inv_hom_id (FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₁ F.basepointPath γ₁))))
      (IsIso.inv_hom_id (FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath p₂ F.basepointPath γ₂))))).trans
      (HSpace.pathHmul_id _ _))
  exact ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _)
    ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _)
      ((Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _) h).trans
        (Category.comp_id _))))))).symm

end OutputSeams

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

/-! ### Cylinders glued into an input -/

section InputCylinder

variable {X₁' X₂' : ℝ → (x : M) → TangentSpace I x} {x₁' : contractiblePeriodicSolutions X₁' 1}
  {x₂' : contractiblePeriodicSolutions X₂' 1}
  (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- **A cylinder glued into the first input of a seamed pair of pants** gives a seamed pair of
pants: lifting a cap class of `x₁'` along a cylinder `F` from `x₁'` to `x₁` and then gluing it
along `P` is gluing along the composite pair of pants, whose first seam is the seam of `F`
followed by `p₁` and whose homotopy of loops is `P` followed by the based homotopy
`F.conjLoopTransHom p₁` on the first input. -/
theorem pantsGlue_transportAlong_left
    (F : HomotopyWith (orbitLoop x₁' : C(unitInterval, M)) (orbitLoop x₁) fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁') (q₂ : OrbitCapClass ω c x₂) :
    pantsGlue p₁ p₂ P (transportAlong F q₁) q₂ =
      pantsGlue (F.basepointPath.trans p₁) p₂
        (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _)) q₁ q₂ := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue,
    toSphericalCapClass_transportAlong, SphericalCapClass.pantsGlue_transport_transportAlong_left]

/-- **A cylinder glued into the second input of a seamed pair of pants** gives a seamed pair of
pants: lifting a cap class of `x₂'` along a cylinder `F` from `x₂'` to `x₂` and then gluing it
along `P` is gluing along the composite pair of pants, whose second seam is the seam of `F`
followed by `p₂` and whose homotopy of loops is `P` followed by the based homotopy
`F.conjLoopTransHom p₂` on the second input. -/
theorem pantsGlue_transportAlong_right
    (F : HomotopyWith (orbitLoop x₂' : C(unitInterval, M)) (orbitLoop x₂) fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂') :
    pantsGlue p₁ p₂ P q₁ (transportAlong F q₂) =
      pantsGlue p₁ (F.basepointPath.trans p₂)
        (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂)) q₁ q₂ := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue,
    toSphericalCapClass_transportAlong, SphericalCapClass.pantsGlue_transport_transportAlong_right]

variable [PathConnectedSpace M]

/-- **Classes add when a cylinder is glued into the first input.** The class of the composite
seamed pair of pants of `TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_left`, relative to
caps `q₁'` of `x₁'`, `q₂` of `x₂` and `q₀` of `x₀`, is the class of `P` plus the class of the
cylinder `F`, for any cap class `q₁` of the intermediate orbit `x₁`. -/
theorem productClass_pantsGlue_transportAlong_left
    (F : HomotopyWith (orbitLoop x₁' : C(unitInterval, M)) (orbitLoop x₁) fun g => g 0 = g 1)
    (q₁' : OrbitCapClass ω c x₁') (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue (F.basepointPath.trans p₁) p₂
        (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _))) q₁' q₂ q₀ =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₁' q₁ := by
  have h : (pantsGlue (F.basepointPath.trans p₁) p₂
      (P ≫ HSpace.pathHmul (F.conjLoopTransHom p₁) (𝟙 _)) · q₂) =
        fun q₁' => pantsGlue p₁ p₂ P (transportAlong F q₁') q₂ :=
    funext fun q₁' => (pantsGlue_transportAlong_left p₁ p₂ P F q₁' q₂).symm
  rw [productClass_eq_cylinderClass_fst, h, productClass_eq_cylinderClass_fst]
  exact cylinderClass_comp (transportAlong F) (pantsGlue p₁ p₂ P · q₂)
    (pantsGlue_vadd_left p₁ p₂ P · · q₂) q₁' q₁ q₀

/-- **Classes add when a cylinder is glued into the second input.** The class of the composite
seamed pair of pants of `TauCeti.Floer.OrbitCapClass.pantsGlue_transportAlong_right`, relative to
caps `q₁` of `x₁`, `q₂'` of `x₂'` and `q₀` of `x₀`, is the class of `P` plus the class of the
cylinder `F`, for any cap class `q₂` of the intermediate orbit `x₂`. -/
theorem productClass_pantsGlue_transportAlong_right
    (F : HomotopyWith (orbitLoop x₂' : C(unitInterval, M)) (orbitLoop x₂) fun g => g 0 = g 1)
    (q₁ : OrbitCapClass ω c x₁) (q₂' : OrbitCapClass ω c x₂') (q₂ : OrbitCapClass ω c x₂)
    (q₀ : OrbitCapClass ω c x₀) :
    productClass (pantsGlue p₁ (F.basepointPath.trans p₂)
        (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂))) q₁ q₂' q₀ =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₂' q₂ := by
  have h : pantsGlue p₁ (F.basepointPath.trans p₂)
      (P ≫ HSpace.pathHmul (𝟙 _) (F.conjLoopTransHom p₂)) q₁ =
        fun q₂' => pantsGlue p₁ p₂ P q₁ (transportAlong F q₂') :=
    funext fun q₂' => (pantsGlue_transportAlong_right p₁ p₂ P F q₁ q₂').symm
  rw [productClass_eq_cylinderClass_snd, h, productClass_eq_cylinderClass_snd]
  exact cylinderClass_comp (transportAlong F) (pantsGlue p₁ p₂ P q₁)
    (pantsGlue_vadd_right p₁ p₂ P · q₁) q₂' q₂ q₀

end InputCylinder

/-! ### Cylinders glued to the output -/

section OutputCylinder

variable {X₀' : ℝ → (x : M) → TangentSpace I x} {x₀' : contractiblePeriodicSolutions X₀' 1}
  (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)
  (F : HomotopyWith (orbitLoop x₀ : C(unitInterval, M)) (orbitLoop x₀') fun g => g 0 = g 1)

/-- **A cylinder glued to the output of a seamed pair of pants** gives a seamed pair of pants:
gluing cap classes of `x₁` and `x₂` along `P` and then lifting the result along a cylinder `F`
from `x₀` to `x₀'` is gluing them along the composite pair of pants
`F.outputPantsHom p₁ p₂ P`, whose seams are `p₁` and `p₂` followed by the seam of `F`. -/
theorem transportAlong_pantsGlue (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) :
    transportAlong F (pantsGlue p₁ p₂ P q₁ q₂) =
      pantsGlue (p₁.trans F.basepointPath) (p₂.trans F.basepointPath) (F.outputPantsHom p₁ p₂ P)
        q₁ q₂ := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_transportAlong, toSphericalCapClass_pantsGlue,
    toSphericalCapClass_pantsGlue, SphericalCapClass.transportAlong_pantsGlue_transport]

variable [PathConnectedSpace M]

/-- **Classes add when a cylinder is glued to the output.** The class of the composite seamed pair
of pants of `TauCeti.Floer.OrbitCapClass.transportAlong_pantsGlue`, relative to caps `q₁` of
`x₁`, `q₂` of `x₂` and `q₀'` of `x₀'`, is the class of `P` plus the class of the cylinder `F`, for
any cap class `q₀` of the intermediate orbit `x₀`. -/
theorem productClass_pantsGlue_outputPantsHom (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) (q₀ : OrbitCapClass ω c x₀) (q₀' : OrbitCapClass ω c x₀') :
    productClass (pantsGlue (p₁.trans F.basepointPath) (p₂.trans F.basepointPath)
        (F.outputPantsHom p₁ p₂ P)) q₁ q₂ q₀' =
      productClass (pantsGlue p₁ p₂ P) q₁ q₂ q₀ + cylinderClass (transportAlong F) q₀ q₀' := by
  have h : pantsGlue (p₁.trans F.basepointPath) (p₂.trans F.basepointPath)
      (F.outputPantsHom p₁ p₂ P) =
        fun (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) =>
          transportAlong F (pantsGlue p₁ p₂ P q₁ q₂) :=
    funext₂ fun q₁ q₂ => (transportAlong_pantsGlue p₁ p₂ P F q₁ q₂).symm
  rw [h]
  exact (productClass_comp_out (pantsGlue p₁ p₂ P) (transportAlong F) (transportAlong_vadd F)
    q₁ q₂ q₀ q₀').trans (add_comm _ _)

end OutputCylinder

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
