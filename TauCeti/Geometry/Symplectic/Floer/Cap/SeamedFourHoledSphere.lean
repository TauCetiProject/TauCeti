/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.FourHoledSphere.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue

/-!
# Gluing caps of periodic orbits along seamed four-holed spheres

The associativity of the pair-of-pants product is proved with a one-parameter family of
four-punctured spheres with three input orbits `x₁`, `x₂`, `x₃` and an output orbit `x₀`, whose two
ends are the two broken configurations `(x₁ x₂) x₃` and `x₁ (x₂ x₃)`. The coefficient of such a
sphere is indexed by its class relative to caps of its four orbits, and the class of a broken
configuration is the sum of the classes of its two pairs of pants. This file constructs the
gluing of caps of the inputs along a four-holed sphere for actual orbits, which in general have
four different base points, and proves that sewing a seamed pair of pants into an input of another
gives a seamed four-holed sphere, along which the classes add.

**Seamed four-holed spheres.** Cut along three seams `s₁`, `s₂`, `s₃` running from the base points
of the inputs to the base point of the output, a four-holed sphere is a homotopy of loops at the
base point `x₀ 0` of the output, from the loop of `x₀` to the concatenation of the input loops
conjugated along their seams. Its homotopy class is a morphism

`W : x₀ ⟶ (s₁.conjLoop x₁ ⬝ s₂.conjLoop x₂) ⬝ s₃.conjLoop x₃`

in the fundamental groupoid of the loop space `Ω M (x₀ 0)`. Caps of the inputs are transported
along the seams (`TauCeti.Floer.SphericalCapClass.transport`) and glued side by side on top of `W`
(`TauCeti.Floer.SphericalCapClass.glue₃`). This is `TauCeti.Floer.OrbitCapClass.glue₃ s₁ s₂ s₃ W`,
equivariant in each input (`TauCeti.Floer.OrbitCapClass.glue₃_vadd_left` and its variants), so that
the class `q₀ -ᵥ glue₃ s₁ s₂ s₃ W q₁ q₂ q₃` of the four-holed sphere changes by the recapping
classes when the caps change.

**Sewing.** Let `P'` be a seamed pair of pants with inputs `x₁`, `x₂`, seams `p₁`, `p₂` and output
an orbit `x`, and let `P` be a seamed pair of pants whose first input is `x`, with seam `p` there.
Gluing caps along `P'` and then along `P` is gluing along a seamed four-holed sphere
(`TauCeti.Floer.OrbitCapClass.glue₃_eq_pantsGlue_pantsGlue_left`): its seams are `p₁ ⬝ p`,
`p₂ ⬝ p` and the seam of `P` at its second input, and its homotopy of loops is `P` followed, on the
first input, by `P'` moved along `p` (`Path.pantsConjHom`). On the cap classes of the loops, this
is transport along the seam `p` of the cap glued along `P'`
(`TauCeti.Floer.SphericalCapClass.transport_pantsGlue_transport`), together with the first sewing
law of a four-holed sphere for loops at one base point
(`TauCeti.Floer.SphericalCapClass.glue₃_eq_pantsGlue_pantsGlue_left`). Sewing into the second input
is the same after the associator of the loop space
(`TauCeti.Floer.OrbitCapClass.glue₃_eq_pantsGlue_pantsGlue_right`). In both cases the class of the
four-holed sphere is the class of the outer pair of pants plus the class of the inner one, for any
cap class at the intermediate orbit
(`TauCeti.Floer.OrbitCapClass.vsub_glue₃_eq_productClass_add_productClass_left`,
`TauCeti.Floer.OrbitCapClass.vsub_glue₃_eq_productClass_add_productClass_right`).

So when the two broken configurations at the ends of the associativity family are decompositions
of one seamed four-holed sphere `W`, their classes have the same sum, the class of `W`: this is the
geometric identification of glued caps that `TauCeti.Floer.productClass_add_eq_add_iff` asks for,
at actual capped orbits. These are statements about homotopy classes of loops; no Floer equation,
moduli space or count is involved.

## Main definitions

* `TauCeti.Floer.OrbitCapClass.glue₃`: gluing caps of the inputs along a seamed four-holed sphere.

## Main results

* `TauCeti.Floer.OrbitCapClass.glue₃_vadd_left`, `TauCeti.Floer.OrbitCapClass.glue₃_vadd_middle`,
  `TauCeti.Floer.OrbitCapClass.glue₃_vadd_right`: gluing along a seamed four-holed sphere is
  equivariant in each input.
* `TauCeti.Floer.OrbitCapClass.glue₃_eq_pantsGlue_pantsGlue_left`,
  `TauCeti.Floer.OrbitCapClass.glue₃_eq_pantsGlue_pantsGlue_right`: a seamed pair of pants sewn
  into an input of another is a seamed four-holed sphere.
* `TauCeti.Floer.OrbitCapClass.vsub_glue₃_eq_productClass_add_productClass_left`,
  `TauCeti.Floer.OrbitCapClass.vsub_glue₃_eq_productClass_add_productClass_right`: the classes of
  the two pairs of pants add to the class of the four-holed sphere.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes of pairs of pants relative to caps and the associativity of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy

namespace TauCeti.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X₀ X₁ X₂ X₃ X : ℝ → (x : M) → TangentSpace I x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {x₀ : contractiblePeriodicSolutions X₀ 1} {x₁ : contractiblePeriodicSolutions X₁ 1}
  {x₂ : contractiblePeriodicSolutions X₂ 1} {x₃ : contractiblePeriodicSolutions X₃ 1}
  {x : contractiblePeriodicSolutions X 1}

namespace OrbitCapClass

/-! ### Seamed four-holed spheres -/

section FourHoledSphere

variable (s₁ : Path (x₁.val 0) (x₀.val 0)) (s₂ : Path (x₂.val 0) (x₀.val 0))
  (s₃ : Path (x₃.val 0) (x₀.val 0))
  (W : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨((s₁.conjLoop (orbitLoop x₁)).trans (s₂.conjLoop (orbitLoop x₂))).trans
      (s₃.conjLoop (orbitLoop x₃))⟩)

/-- **Gluing caps of orbits along a seamed four-holed sphere.** For seams `s₁`, `s₂` and `s₃` from
the base points of the input orbits `x₁`, `x₂` and `x₃` to the base point of the output orbit `x₀`,
and a four-holed sphere `W`, a homotopy class of homotopies of loops at `x₀ 0` from the loop of
`x₀` to the concatenation of the input loops conjugated along the seams, the cap class of `x₀`
obtained by transporting cap classes `q₁`, `q₂` and `q₃` of the inputs along the seams and gluing
them side by side on top of `W`. -/
def glue₃ (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃) :
    OrbitCapClass ω c x₀ :=
  toSphericalCapClass.symm <| SphericalCapClass.glue₃ W
    (SphericalCapClass.transport s₁ (toSphericalCapClass q₁))
    (SphericalCapClass.transport s₂ (toSphericalCapClass q₂))
    (SphericalCapClass.transport s₃ (toSphericalCapClass q₃))

/-- The glued cap class is computed on the cap classes of the loops by transport along the seams
and `TauCeti.Floer.SphericalCapClass.glue₃`. -/
@[simp]
theorem toSphericalCapClass_glue₃ (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₃ : OrbitCapClass ω c x₃) :
    toSphericalCapClass (glue₃ s₁ s₂ s₃ W q₁ q₂ q₃) =
      SphericalCapClass.glue₃ W (SphericalCapClass.transport s₁ (toSphericalCapClass q₁))
        (SphericalCapClass.transport s₂ (toSphericalCapClass q₂))
        (SphericalCapClass.transport s₃ (toSphericalCapClass q₃)) :=
  Equiv.apply_symm_apply _ _

variable [PathConnectedSpace M]

/-- **Gluing along a seamed four-holed sphere is equivariant in the first input**: gluing a class
`B` of the period group to the disc of the first input cap glues `B` to the disc of the glued
cap. -/
@[simp]
theorem glue₃_vadd_left (B : SphericalPeriodGroup ω c) (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃) :
    glue₃ s₁ s₂ s₃ W (B +ᵥ q₁) q₂ q₃ = B +ᵥ glue₃ s₁ s₂ s₃ W q₁ q₂ q₃ :=
  toSphericalCapClass.injective (by simp)

/-- **Gluing along a seamed four-holed sphere is equivariant in the second input.** -/
@[simp]
theorem glue₃_vadd_middle (B : SphericalPeriodGroup ω c) (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃) :
    glue₃ s₁ s₂ s₃ W q₁ (B +ᵥ q₂) q₃ = B +ᵥ glue₃ s₁ s₂ s₃ W q₁ q₂ q₃ :=
  toSphericalCapClass.injective (by simp)

/-- **Gluing along a seamed four-holed sphere is equivariant in the third input.** -/
@[simp]
theorem glue₃_vadd_right (B : SphericalPeriodGroup ω c) (q₁ : OrbitCapClass ω c x₁)
    (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃) :
    glue₃ s₁ s₂ s₃ W q₁ q₂ (B +ᵥ q₃) = B +ᵥ glue₃ s₁ s₂ s₃ W q₁ q₂ q₃ :=
  toSphericalCapClass.injective (by simp)

/-- Changing the first input cap changes the glued cap by the same class of the period group. -/
@[simp]
theorem glue₃_vsub_glue₃_left (q₁' q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₃ : OrbitCapClass ω c x₃) :
    glue₃ s₁ s₂ s₃ W q₁' q₂ q₃ -ᵥ glue₃ s₁ s₂ s₃ W q₁ q₂ q₃ = q₁' -ᵥ q₁ := by
  rw [← vsub_vadd q₁' q₁, glue₃_vadd_left, vadd_vsub, vsub_vadd]

/-- Changing the second input cap changes the glued cap by the same class of the period group. -/
@[simp]
theorem glue₃_vsub_glue₃_middle (q₁ : OrbitCapClass ω c x₁) (q₂' q₂ : OrbitCapClass ω c x₂)
    (q₃ : OrbitCapClass ω c x₃) :
    glue₃ s₁ s₂ s₃ W q₁ q₂' q₃ -ᵥ glue₃ s₁ s₂ s₃ W q₁ q₂ q₃ = q₂' -ᵥ q₂ := by
  rw [← vsub_vadd q₂' q₂, glue₃_vadd_middle, vadd_vsub, vsub_vadd]

/-- Changing the third input cap changes the glued cap by the same class of the period group. -/
@[simp]
theorem glue₃_vsub_glue₃_right (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂)
    (q₃' q₃ : OrbitCapClass ω c x₃) :
    glue₃ s₁ s₂ s₃ W q₁ q₂ q₃' -ᵥ glue₃ s₁ s₂ s₃ W q₁ q₂ q₃ = q₃' -ᵥ q₃ := by
  rw [← vsub_vadd q₃' q₃, glue₃_vadd_right, vadd_vsub, vsub_vadd]

end FourHoledSphere

/-! ### Sewing a seamed pair of pants into an input of another -/

section Sewing

/-- **A seamed pair of pants sewn into the first input of another is a seamed four-holed
sphere.** Let `P'` be a seamed pair of pants with inputs `x₁`, `x₂`, seams `p₁`, `p₂` and output
`x`, and `P` a seamed pair of pants with inputs `x`, `x₃`, seams `p`, `p₃` and output `x₀`. If the
four-holed sphere `W` with seams `p₁ ⬝ p`, `p₂ ⬝ p` and `p₃` is `P` followed by `P'` moved along `p`
on the first input, then gluing cap classes along `W` is gluing them along `P'` and then along
`P`. -/
theorem glue₃_eq_pantsGlue_pantsGlue_left (p : Path (x.val 0) (x₀.val 0))
    (p₃ : Path (x₃.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p.conjLoop (orbitLoop x)).trans (p₃.conjLoop (orbitLoop x₃))⟩)
    (p₁ : Path (x₁.val 0) (x.val 0)) (p₂ : Path (x₂.val 0) (x.val 0))
    (P' : (⟨orbitLoop x⟩ : FundamentalGroupoid (Ω M (x.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)
    (W : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(((p₁.trans p).conjLoop (orbitLoop x₁)).trans ((p₂.trans p).conjLoop (orbitLoop x₂))).trans
        (p₃.conjLoop (orbitLoop x₃))⟩)
    (hW : P ≫ HSpace.pathHmul (p.pantsConjHom p₁ p₂ P') (𝟙 _) = W)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃) :
    glue₃ (p₁.trans p) (p₂.trans p) p₃ W q₁ q₂ q₃ =
      pantsGlue p p₃ P (pantsGlue p₁ p₂ P' q₁ q₂) q₃ := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue, toSphericalCapClass_glue₃,
    SphericalCapClass.transport_pantsGlue_transport]
  -- the codomain of `HSpace.pathHmul` is the H-space product, which is the concatenation of the
  -- glued loops only after unfolding the H-space structure of the loop space, so `rw` does not
  -- find the sewing law and it is applied as a term
  exact SphericalCapClass.glue₃_eq_pantsGlue_pantsGlue_left _ _ _ hW _ _ _

/-- **A seamed pair of pants sewn into the second input of another is a seamed four-holed
sphere.** Let `P'` be a seamed pair of pants with inputs `x₂`, `x₃`, seams `p₂`, `p₃` and output
`x`, and `P` a seamed pair of pants with inputs `x₁`, `x`, seams `p₁`, `p` and output `x₀`. If the
four-holed sphere `W` with seams `p₁`, `p₂ ⬝ p` and `p₃ ⬝ p` is `P` followed by `P'` moved along `p`
on the second input and by the associator of the loop space, then gluing cap classes along `W` is
gluing them along `P'` and then along `P`. -/
theorem glue₃_eq_pantsGlue_pantsGlue_right (p₁ : Path (x₁.val 0) (x₀.val 0))
    (p : Path (x.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p.conjLoop (orbitLoop x))⟩)
    (p₂ : Path (x₂.val 0) (x.val 0)) (p₃ : Path (x₃.val 0) (x.val 0))
    (P' : (⟨orbitLoop x⟩ : FundamentalGroupoid (Ω M (x.val 0))) ⟶
      ⟨(p₂.conjLoop (orbitLoop x₂)).trans (p₃.conjLoop (orbitLoop x₃))⟩)
    (W : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨((p₁.conjLoop (orbitLoop x₁)).trans ((p₂.trans p).conjLoop (orbitLoop x₂))).trans
        ((p₃.trans p).conjLoop (orbitLoop x₃))⟩)
    (hW : P ≫ HSpace.pathHmul (𝟙 _) (p.pantsConjHom p₂ p₃ P') ≫ Path.loopTransAssoc _ _ _ = W)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃) :
    glue₃ p₁ (p₂.trans p) (p₃.trans p) W q₁ q₂ q₃ =
      pantsGlue p₁ p P q₁ (pantsGlue p₂ p₃ P' q₂ q₃) := by
  refine toSphericalCapClass.injective ?_
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue, toSphericalCapClass_glue₃,
    SphericalCapClass.transport_pantsGlue_transport]
  -- as in `glue₃_eq_pantsGlue_pantsGlue_left`, the sewing law is applied as a term
  exact SphericalCapClass.glue₃_eq_pantsGlue_pantsGlue_right _ _ _ hW _ _ _

variable [PathConnectedSpace M]

/-- **Classes add when a seamed pair of pants is sewn into the first input.** If the seamed
four-holed sphere `W` is the pair of pants `P` with `P'` sewn into its first input, as in
`TauCeti.Floer.OrbitCapClass.glue₃_eq_pantsGlue_pantsGlue_left`, its class relative to caps `q₁`,
`q₂`, `q₃` of the inputs and `q₀` of the output is the class of the outer pair of pants `P` plus
the class of the inner one `P'`, for any cap class `q` of the intermediate orbit `x`. -/
theorem vsub_glue₃_eq_productClass_add_productClass_left (p : Path (x.val 0) (x₀.val 0))
    (p₃ : Path (x₃.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p.conjLoop (orbitLoop x)).trans (p₃.conjLoop (orbitLoop x₃))⟩)
    (p₁ : Path (x₁.val 0) (x.val 0)) (p₂ : Path (x₂.val 0) (x.val 0))
    (P' : (⟨orbitLoop x⟩ : FundamentalGroupoid (Ω M (x.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)
    (W : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(((p₁.trans p).conjLoop (orbitLoop x₁)).trans ((p₂.trans p).conjLoop (orbitLoop x₂))).trans
        (p₃.conjLoop (orbitLoop x₃))⟩)
    (hW : P ≫ HSpace.pathHmul (p.pantsConjHom p₁ p₂ P') (𝟙 _) = W)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃)
    (q : OrbitCapClass ω c x) (q₀ : OrbitCapClass ω c x₀) :
    q₀ -ᵥ glue₃ (p₁.trans p) (p₂.trans p) p₃ W q₁ q₂ q₃ =
      productClass (pantsGlue p p₃ P) q q₃ q₀ + productClass (pantsGlue p₁ p₂ P') q₁ q₂ q := by
  rw [← productClass_comp_fst (pantsGlue p₁ p₂ P') (pantsGlue p p₃ P)
    (pantsGlue_vadd_left p p₃ P), productClass_def,
    glue₃_eq_pantsGlue_pantsGlue_left p p₃ P p₁ p₂ P' W hW]

/-- **Classes add when a seamed pair of pants is sewn into the second input.** If the seamed
four-holed sphere `W` is the pair of pants `P` with `P'` sewn into its second input, as in
`TauCeti.Floer.OrbitCapClass.glue₃_eq_pantsGlue_pantsGlue_right`, its class relative to caps `q₁`,
`q₂`, `q₃` of the inputs and `q₀` of the output is the class of the outer pair of pants `P` plus
the class of the inner one `P'`, for any cap class `q` of the intermediate orbit `x`. -/
theorem vsub_glue₃_eq_productClass_add_productClass_right (p₁ : Path (x₁.val 0) (x₀.val 0))
    (p : Path (x.val 0) (x₀.val 0))
    (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p.conjLoop (orbitLoop x))⟩)
    (p₂ : Path (x₂.val 0) (x.val 0)) (p₃ : Path (x₃.val 0) (x.val 0))
    (P' : (⟨orbitLoop x⟩ : FundamentalGroupoid (Ω M (x.val 0))) ⟶
      ⟨(p₂.conjLoop (orbitLoop x₂)).trans (p₃.conjLoop (orbitLoop x₃))⟩)
    (W : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
      ⟨((p₁.conjLoop (orbitLoop x₁)).trans ((p₂.trans p).conjLoop (orbitLoop x₂))).trans
        ((p₃.trans p).conjLoop (orbitLoop x₃))⟩)
    (hW : P ≫ HSpace.pathHmul (𝟙 _) (p.pantsConjHom p₂ p₃ P') ≫ Path.loopTransAssoc _ _ _ = W)
    (q₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₃ : OrbitCapClass ω c x₃)
    (q : OrbitCapClass ω c x) (q₀ : OrbitCapClass ω c x₀) :
    q₀ -ᵥ glue₃ p₁ (p₂.trans p) (p₃.trans p) W q₁ q₂ q₃ =
      productClass (pantsGlue p₁ p P) q₁ q q₀ + productClass (pantsGlue p₂ p₃ P') q₂ q₃ q := by
  rw [← productClass_comp_snd (pantsGlue p₂ p₃ P') (pantsGlue p₁ p P)
    (pantsGlue_vadd_right p₁ p P), productClass_def,
    glue₃_eq_pantsGlue_pantsGlue_right p₁ p P p₂ p₃ P' W hW]

end Sewing

end OrbitCapClass

end TauCeti.Floer
