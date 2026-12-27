/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Handle.Deformation
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GoldmanForm

/-!
# The deformations of a one-handle form a Lagrangian subspace

Let `x = (A₁, B₁, …, A_g, B_g)` be a point of the twisted relation set
`[A₁, B₁] ⋯ [A_g, B_g] = ζ • 1` and `C ∈ SU(r)`. In the holonomy model of a one-handle the
incoming tuple `x` extends to the outgoing tuple `y = (x, (C, 1))`
(`TauCeti.GaugeModuli.handleExtend`), and restriction to the two ends sends the first deformation
cohomology of the handle (`TauCeti.GaugeModuli.HandleH1`) to the deformation cohomologies of the
two surfaces (`TauCeti.GaugeModuli.handleIncomingH1`, `TauCeti.GaugeModuli.handleOutgoingH1`).
Each of these carries Goldman's symplectic form
(`TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm`), packaged here as a
`TauCeti.SymplecticForm` (`TauCeti.SpecialUnitaryDeformation.surfaceSymplecticForm`).

Restriction to the outgoing end preserves Goldman's form, relative to restriction to the incoming
end (`TauCeti.GaugeModuli.surfaceGoldmanForm_handleOutgoingH1`). In the cup product on the
outgoing surface the last handle `a_(g+1)⁻¹ b_(g+1)⁻¹ a_(g+1) b_(g+1)` contributes nothing,
because the holonomy of `b_(g+1)` is `1` and a deformation of the handle does not vary it
(`Representation.orientableCupPairing_comp_castSucc`); the first `g` handles contribute the cup
product on the incoming surface. So the image of the handle deformations in the product of the
two ends is isotropic for the twisted product form `ω_x ⊖ ω_y`
(`TauCeti.GaugeModuli.isIsotropic_range_handleIncomingH1_prod_handleOutgoingH1`), at every
point of every twisted relation set.

The handle deformation space has half the dimension of the product of the two ends
(`TauCeti.GaugeModuli.two_mul_finrank_handleH1`), and it injects into that product, so its image
is Lagrangian (`TauCeti.GaugeModuli.isLagrangian_range_handleIncomingH1_prod_handleOutgoingH1`),
again at every point of every twisted relation set. For a primitive `r`-th root of unity `ζ`,
the coprime case, the incoming, handle and outgoing spaces have dimensions `(2g - 2)(r² - 1)`,
`(2g - 1)(r² - 1)` and `2g (r² - 1)`. This is the
linear Lagrangian condition for the one-handle correspondence in the holonomy model, the
infinitesimal form of Wehrheim–Woodward's statement that the moduli space of a one-handle
bordism embeds as a Lagrangian correspondence. The form `ω_x ⊖ ω_y` is the negative of
`(-ω_x) ⊕ ω_y`, the form of `M(P₋)⁻ × M(P₊)`, and has the same Lagrangian subspaces.

These are statements about the deformation cohomology at a point; they do not assert a smooth or
symplectic structure on the orbit spaces.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, Lemma 3.4.4 and Theorem 3.4.3.
-/

public section

noncomputable section

open Matrix Module TauCeti.SurfaceGroup

namespace TauCeti

variable {r g : ℕ} {ζ : ℂ}

namespace SpecialUnitaryDeformation

/-- **The first deformation cohomology is a symplectic vector space.** Goldman's form
`TauCeti.SpecialUnitaryDeformation.surfaceGoldmanForm` on the first deformation cohomology of a
point of a twisted relation set, as a symplectic form: it is alternating and nondegenerate. -/
def surfaceSymplecticForm (x : relationSet r ζ g) : SymplecticForm (SurfaceH1 x) where
  toBilinForm := surfaceGoldmanForm x
  isAlt := isAlt_surfaceGoldmanForm x
  nondegenerate := nondegenerate_surfaceGoldmanForm x

@[simp]
theorem surfaceSymplecticForm_apply (x : relationSet r ζ g) (p q : SurfaceH1 x) :
    surfaceSymplecticForm x p q = surfaceGoldmanForm x p q := (rfl)

end SpecialUnitaryDeformation

namespace GaugeModuli

open SpecialUnitaryDeformation

/-- On the generators of the first `g` handles, the adjoint representation of the outgoing tuple
`(x, (C, 1))` is that of `x`. -/
private theorem adjointRepresentation_handleExtend_a (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (i : Fin g) :
    adjointRepresentation (handleExtend r ζ g (x, C)) (Orientable.a (g + 1) 0 i.castSucc) =
      adjointRepresentation x (Orientable.a g 0 i) := by
  simp [adjointRepresentation_a]

private theorem adjointRepresentation_handleExtend_b (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (i : Fin g) :
    adjointRepresentation (handleExtend r ζ g (x, C)) (Orientable.b (g + 1) 0 i.castSucc) =
      adjointRepresentation x (Orientable.b g 0 i) := by
  simp [adjointRepresentation_b]

/-- The last generator `b_(g+1)` of the outgoing surface has holonomy `1`, so it acts trivially. -/
private theorem adjointRepresentation_handleExtend_b_last (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    adjointRepresentation (handleExtend r ζ g (x, C)) (Orientable.b (g + 1) 0 (Fin.last g)) =
      1 := by
  simp [adjointRepresentation_b]

/-- On the generators of the first `g` handles, the cocycle of an outgoing restriction takes the
values of the incoming cocycle. -/
private theorem cocyclesEvalOf_handleOutgoingCocycles_comp_castSucc (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (w : HandleCocycles x) :
    Representation.cocyclesEvalOf (adjointRepresentation (handleExtend r ζ g (x, C)))
        (surfaceCocyclesEquiv _ (handleOutgoingCocycles x C w)) ∘ OrientableGenerator.castSucc =
      Representation.cocyclesEvalOf (adjointRepresentation x) (surfaceCocyclesEquiv x w.1) := by
  funext s
  rcases s with j | j | j
  · rw [Function.comp_apply, OrientableGenerator.castSucc_a, Representation.cocyclesEvalOf_apply,
      Representation.cocyclesEvalOf_apply, ← Orientable.a_def, ← Orientable.a_def,
      surfaceCocyclesEquiv_apply_a, surfaceCocyclesEquiv_apply_a, coe_handleOutgoingCocycles_apply,
      Fin.snoc_castSucc]
  · rw [Function.comp_apply, OrientableGenerator.castSucc_b, Representation.cocyclesEvalOf_apply,
      Representation.cocyclesEvalOf_apply, ← Orientable.b_def, ← Orientable.b_def,
      surfaceCocyclesEquiv_apply_b, surfaceCocyclesEquiv_apply_b, coe_handleOutgoingCocycles_apply,
      Fin.snoc_castSucc]
  · exact j.elim0

/-- The cocycle of an outgoing restriction vanishes at the last generator `b_(g+1)`. -/
private theorem cocyclesEvalOf_handleOutgoingCocycles_b_last (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (w : HandleCocycles x) :
    Representation.cocyclesEvalOf (adjointRepresentation (handleExtend r ζ g (x, C)))
        (surfaceCocyclesEquiv _ (handleOutgoingCocycles x C w)) (.b (Fin.last g)) = 0 := by
  rw [Representation.cocyclesEvalOf_apply, ← Orientable.b_def, surfaceCocyclesEquiv_apply_b,
    coe_handleOutgoingCocycles_apply, Fin.snoc_last]

/-- **Restriction across a one-handle preserves Goldman's form.** For two deformations of the
one-handle at `(x, C)`, Goldman's form of their restrictions to the outgoing surface equals
Goldman's form of their restrictions to the incoming surface. This holds at every point of every
twisted relation set. -/
theorem surfaceGoldmanForm_handleOutgoingH1 (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (p q : HandleH1 x C) :
    surfaceGoldmanForm (handleExtend r ζ g (x, C)) (handleOutgoingH1 x C p)
        (handleOutgoingH1 x C q) =
      surfaceGoldmanForm x (handleIncomingH1 x C p) (handleIncomingH1 x C q) := by
  induction p using Submodule.Quotient.induction_on with | _ w =>
  induction q using Submodule.Quotient.induction_on with | _ w' =>
  rw [handleOutgoingH1_mk, handleOutgoingH1_mk, handleIncomingH1_mk, handleIncomingH1_mk,
    surfaceGoldmanForm_mk_mk, surfaceGoldmanForm_mk_mk,
    Representation.orientableCocyclesPairing_apply, Representation.orientableCocyclesPairing_apply,
    ← cocyclesEvalOf_handleOutgoingCocycles_comp_castSucc x C w,
    ← cocyclesEvalOf_handleOutgoingCocycles_comp_castSucc x C w',
    Representation.orientableCupPairing_comp_castSucc
      (adjointRepresentation_handleExtend_a x C) (adjointRepresentation_handleExtend_b x C)
      (adjointRepresentation_handleExtend_b_last x C)
      (cocyclesEvalOf_handleOutgoingCocycles_b_last x C w)
      (cocyclesEvalOf_handleOutgoingCocycles_b_last x C w')]

/-- **The handle deformations are isotropic in the product of the two ends.** The image of the
first deformation cohomology of the one-handle at `(x, C)` under restriction to the incoming and
the outgoing surface is isotropic for the twisted product `ω_x ⊖ ω_y` of Goldman's forms, at every
point of every twisted relation set. -/
theorem isIsotropic_range_handleIncomingH1_prod_handleOutgoingH1 (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    ((surfaceSymplecticForm x).twistedProd
        (surfaceSymplecticForm (handleExtend r ζ g (x, C)))).IsIsotropic
      (LinearMap.range ((handleIncomingH1 x C).prod (handleOutgoingH1 x C))) := by
  rw [SymplecticForm.isIsotropic_iff]
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  simp [surfaceGoldmanForm_handleOutgoingH1]

/-- **The handle deformations form a Lagrangian subspace of the product of the two ends.** The
image of the first deformation cohomology of the one-handle at `(x, C)` under restriction to the
incoming and the outgoing surface is Lagrangian for the twisted product `ω_x ⊖ ω_y` of Goldman's
forms, hence also for `(-ω_x) ⊕ ω_y`, at every point of every twisted relation set. -/
theorem isLagrangian_range_handleIncomingH1_prod_handleOutgoingH1 (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    ((surfaceSymplecticForm x).twistedProd
        (surfaceSymplecticForm (handleExtend r ζ g (x, C)))).IsLagrangian
      (LinearMap.range ((handleIncomingH1 x C).prod (handleOutgoingH1 x C))) := by
  -- The image is isotropic, and of half the dimension: restriction to the outgoing end is
  -- injective and the handle cohomology has half the dimension of the two ends together.
  refine (isIsotropic_range_handleIncomingH1_prod_handleOutgoingH1 x C).isLagrangian_of_finrank ?_
  have hinj : Function.Injective ((handleIncomingH1 x C).prod (handleOutgoingH1 x C)) :=
    fun p q h ↦ handleOutgoingH1_injective x C (congrArg Prod.snd h)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, two_mul_finrank_handleH1]

end GaugeModuli

end TauCeti
