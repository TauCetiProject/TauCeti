/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic

/-!
# Meromorphic functions on a compactified Fuchsian quotient, read on the upper half-plane

Let `Γ ≤ PSL(2, ℝ)` be discrete and let `F` be a meromorphic function on the compactified quotient
`Subgroup.CompactifiedQuotient Γ`. Since the coarse quotient is dense in it and `F` is a continuous
map to the Riemann sphere, `F` is determined by its values at the orbits of the points of the upper
half-plane.

Near the cusp of a cusp datum `D` with scaling `σ` and width `w`, `F` is read through the function
`z ↦ F (σ⁻¹ • z)` on the upper half-plane. Its finite part is `w`-periodic, and its cusp function
in `q = exp (2 π i z / w)` is `F` read in the cusp chart of `D` off `q = 0`, so it is meromorphic
at `q = 0`.

## Main declarations

* `Subgroup.CompactifiedQuotient.meromorphicFunction_ext`: meromorphic functions on the
  compactified quotient are determined by their values on the coarse quotient.
* `Subgroup.CompactifiedQuotient.mem_holomorphicSubalgebra_range_ofQuotient_iff`: being holomorphic
  on the coarse quotient means having no pole at the orbit of any point of the upper half-plane.
* `Subgroup.CompactifiedQuotient.ext_of_evalFiniteOn`: functions without poles on the coarse
  quotient are determined by their complex values (`evalFiniteOn`) at the orbits of points of the
  upper half-plane.
* `Subgroup.CompactifiedQuotient.periodic_finitePart`: the pullback read in the scaling of `D` has
  the width of `D` as a period.
* `Subgroup.CompactifiedQuotient.meromorphicAt_cuspFunction_finitePart`: its cusp function is
  meromorphic at `q = 0`.
-/

public noncomputable section

open Function UpperHalfPlane TauCeti.RiemannSurface
open scoped MatrixGroups

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

/-- **Meromorphic functions are determined on the coarse quotient.** Two meromorphic functions on
the compactified quotient that agree at the orbit of every point of the upper half-plane are equal,
since the coarse quotient is dense and meromorphic functions are continuous maps to the Riemann
sphere. -/
theorem meromorphicFunction_ext {F G : MeromorphicFunction Γ.CompactifiedQuotient}
    (h : ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = G (ofQuotient (Quotient.mk _ z))) : F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on dense_range_ofQuotient G.continuous <| by
    rintro _ ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h z => exact h z

/-- A meromorphic function on the compactified quotient is holomorphic on the coarse quotient
exactly when it has no pole at the orbit of any point of the upper half-plane. -/
theorem mem_holomorphicSubalgebra_range_ofQuotient_iff
    {F : MeromorphicFunction Γ.CompactifiedQuotient} :
    F ∈ MeromorphicFunction.holomorphicSubalgebra (Set.range ofQuotient) ↔
      ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) ≠ OnePoint.infty := by
  rw [MeromorphicFunction.mem_holomorphicSubalgebra, Set.forall_mem_range, Quotient.forall]

/-- Two meromorphic functions on the compactified quotient without poles on the coarse quotient are
equal when their complex values at the orbit of every point of the upper half-plane are. -/
theorem ext_of_evalFiniteOn
    {f g : MeromorphicFunction.holomorphicSubalgebra (Set.range (ofQuotient (Γ := Γ)))}
    (h : ∀ z : ℍ, MeromorphicFunction.evalFiniteOn (Set.mem_range_self (Quotient.mk _ z)) f =
      MeromorphicFunction.evalFiniteOn (Set.mem_range_self (Quotient.mk _ z)) g) : f = g := by
  refine Subtype.ext (meromorphicFunction_ext fun z ↦ ?_)
  rw [← MeromorphicFunction.coe_evalFiniteOn (Set.mem_range_self _), h,
    MeromorphicFunction.coe_evalFiniteOn]

variable (D : Γ.CuspDatum)

/-- The pullback of a meromorphic function on the compactified quotient, read in the scaling of
`D`, is periodic with the width of `D` as a period. -/
theorem periodic_finitePart (F : MeromorphicFunction Γ.CompactifiedQuotient) :
    Periodic ((fun z ↦ F.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z)))) ∘ ofComplex)
      D.width :=
  TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul D
    (fun z ↦ F.finitePart (ofQuotient (Quotient.mk _ z))) fun g ↦
      apply_smul_of_forall_eq (fun _ ↦ rfl) (g : Γ)

/-- The cusp function of the pullback of a meromorphic function on the compactified quotient,
read in the scaling of `D`, is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction_finitePart (F : MeromorphicFunction Γ.CompactifiedQuotient) :
    _root_.MeromorphicAt (cuspFunction D.width
      (fun z ↦ F.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))))) 0 := by
  have h := (meromorphicAt_ofCusp_iff (F := F.finitePart) D fun _ ↦ rfl).mp
    (F.meromorphicAt_finitePart _)
  rwa [TauCeti.Subgroup.CuspDatum.cuspExtension_def] at h

end Subgroup.CompactifiedQuotient
