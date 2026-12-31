/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Invertible
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen

/-!
# Differentials on a blowup whose cotangent map is surjective

Let `X` be a scheme over `Spec R`, `I` an ideal sheaf of `X` and `ν : Bl_I X ⟶ X` the blowup,
a morphism over `Spec R`. Suppose that the cotangent map `ν^* Ω_{X/R} ⟶ Ω_{Bl_I X/R}` is an
epimorphism, as it is when `ν` is formally unramified. Let `L` be a finite locally free sheaf on
`X` and `c : Ω_{X/R} ⟶ L` a morphism.

The kernel of the cotangent map is supported on the exceptional divisor `E`, and `ν^* L` has no
section supported on `E`, because the complement of an effective Cartier divisor is
scheme-theoretically dense. So `ν^* c` factors uniquely through a morphism
`Ω_{Bl_I X/R} ⟶ ν^* L` (`blowupCotangentDesc`), whose cokernel is that of `ν^* c`; its Fitting
ideals are therefore the inverse images of the Fitting ideals of the cokernel of `c`.

If moreover `L` and `Ω_{Bl_I X/R}` are invertible and the zeroth Fitting ideal of the cokernel
of `c` is `I`, the scheme-theoretic zero locus of `Ω_{Bl_I X/R} ⟶ ν^* L` is `E`, and
`ν^* L ≅ Ω_{Bl_I X/R}(E)`. For a nodal curve `X` over a field and `I` the ideal of the nodes, `E`
is reduced, so the morphism vanishes simply along `E`, and `ν^* L` is the sheaf of differentials
with at most simple poles at the points over the nodes. The sources give this description for the
dualizing sheaf of `X`; that its class morphism satisfies the condition on the Fitting ideal is not
proved here.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.kernel_ι_cotangentMap_blowupToBase_comp_eq_zero`: a
  morphism from `ν^* Ω_{X/R}` to a finite locally free sheaf vanishes on the kernel of the
  cotangent map of `ν`.
* `AlgebraicGeometry.Scheme.IdealSheafData.blowupCotangentDesc`: when the cotangent map is an
  epimorphism and `L` is finite locally free, the morphism `Ω_{Bl_I X/R} ⟶ ν^* L` through which
  `ν^* c` factors, with `cotangentMap_comp_blowupCotangentDesc`, `eq_blowupCotangentDesc` and
  `fittingIdeal_cokernel_blowupCotangentDesc`.
* `AlgebraicGeometry.Scheme.IdealSheafData.pullback_mk_eq_mk_differentials_mul_exceptionalClass`:
  `ν^* [L] = [Ω_{Bl_I X/R}] · [𝒪(E)]` in the Picard group when the cotangent map is an epimorphism,
  `L` and `Ω_{Bl_I X/R}` are invertible and the zeroth Fitting ideal of the cokernel of `c` is `I`.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ.
  Math. IHÉS 36 (1969), §1 (the dualizing sheaf of a nodal curve as the sheaf of differentials
  on the normalization with at most simple poles at the points over the nodes and opposite
  residues at the two points over each node).
* E. Arbarello, M. Cornalba and P. Griffiths, *Geometry of Algebraic Curves*, Volume II,
  Chapter X, §2 (the same description).
* The Stacks Project, Section 53.19, Tag 0C46 (nodal curves).
* The module `TauCeti.AlgebraicGeometry.Blowup.Canonical`: the last result is modelled on
  `mk_canonicalBundle_blowup`, the canonical bundle formula of a blowup.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  (I : X.IdealSheafData) [I.blowup.Over (Spec (.of R))] [I.blowupToBase.IsOver (Spec (.of R))]

/-- A morphism from the pullback `ν^* Ω_{X/R}` of the differentials of `X` along a blowup
`ν : Bl_I X ⟶ X` over `Spec R` to a finite locally free sheaf on `Bl_I X` vanishes on the kernel
of the cotangent map `ν^* Ω_{X/R} ⟶ Ω_{Bl_I X/R}`: this kernel is supported on the exceptional
divisor, whose complement is scheme-theoretically dense. -/
theorem kernel_ι_cotangentMap_blowupToBase_comp_eq_zero {N : I.blowup.Modules}
    (hN : Scheme.Modules.isFiniteLocallyFree I.blowup N)
    (g : (Scheme.Modules.pullback I.blowupToBase).obj (X.relativeDifferentials R) ⟶ N) :
    kernel.ι (cotangentMap R I.blowupToBase) ≫ g = 0 := by
  have hE := I.isEffectiveCartier_comap_blowupToBase
  have := hE.isSchemeTheoreticallyDominant_support_compl_ι
  have := (I.comap I.blowupToBase).isAffineHom_support_compl_ι_of_locallyPrincipal
    hE.locallyPrincipal
  have := I.isOpenImmersion_compl_support_ι_comp_blowupToBase
  let j := Scheme.Opens.ι (I.comap I.blowupToBase).support.compl
  have := isIso_pullback_map_cotangentMap_of_isIso_cotangentMap_comp R j I.blowupToBase
  exact j.kernel_ι_comp_eq_zero_of_mono_pullback_map hN _ g

variable [Epi (cotangentMap R I.blowupToBase)]

section Desc

variable (L : FiniteLocallyFreeSheaf X) (c : X.relativeDifferentials R ⟶ L.obj)

/-- For a blowup `ν : Bl_I X ⟶ X` over `Spec R` whose cotangent map is an epimorphism, a finite
locally free sheaf `L` on `X` and a morphism `c : Ω_{X/R} ⟶ L`, the morphism
`Ω_{Bl_I X/R} ⟶ ν^* L` through which `ν^* c` factors. -/
noncomputable def blowupCotangentDesc :
    I.blowup.relativeDifferentials R ⟶ (Scheme.Modules.pullback I.blowupToBase).obj L.obj :=
  Abelian.epiDesc (cotangentMap R I.blowupToBase) ((Scheme.Modules.pullback I.blowupToBase).map c)
    (I.kernel_ι_cotangentMap_blowupToBase_comp_eq_zero R
      (Scheme.Modules.isFiniteLocallyFree_pullback I.blowupToBase L.property) _)

/-- The cotangent map of the blowup followed by `blowupCotangentDesc` is the pullback of `c`. -/
@[reassoc (attr := simp)]
theorem cotangentMap_comp_blowupCotangentDesc :
    cotangentMap R I.blowupToBase ≫ I.blowupCotangentDesc R L c =
      (Scheme.Modules.pullback I.blowupToBase).map c :=
  Abelian.comp_epiDesc _ _ _

/-- `blowupCotangentDesc` is the only morphism `Ω_{Bl_I X/R} ⟶ ν^* L` whose composition with the
cotangent map of the blowup is the pullback of `c`. -/
theorem eq_blowupCotangentDesc
    {ρ : I.blowup.relativeDifferentials R ⟶ (Scheme.Modules.pullback I.blowupToBase).obj L.obj}
    (h : cotangentMap R I.blowupToBase ≫ ρ = (Scheme.Modules.pullback I.blowupToBase).map c) :
    ρ = I.blowupCotangentDesc R L c := by
  rw [← cancel_epi (cotangentMap R I.blowupToBase), h, cotangentMap_comp_blowupCotangentDesc]

/-- The Fitting ideals of the cokernel of `blowupCotangentDesc` are the inverse images under the
blowup morphism of the Fitting ideals of the cokernel of `c : Ω_{X/R} ⟶ L`. -/
theorem fittingIdeal_cokernel_blowupCotangentDesc (k : ℕ) :
    (cokernel (I.blowupCotangentDesc R L c)).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) k =
      ((cokernel c).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) k).comap
          I.blowupToBase := by
  rw [← Scheme.Modules.fittingIdeal_cokernel_pullback I.blowupToBase c k]
  exact Scheme.Modules.fittingIdeal_congr _
    ((cokernelEpiComp (I.blowupCotangentDesc R L c) (cotangentMap R I.blowupToBase)).symm ≪≫
      cokernelIsoOfEq (I.cotangentMap_comp_blowupCotangentDesc R L c)) k

end Desc

variable (L : InvertibleSheaf X) (c : X.relativeDifferentials R ⟶ L.obj)
  [SheafOfModules.isInvertible I.blowup (I.blowup.relativeDifferentials R)]
  (hc : (cokernel c).fittingIdeal
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 = I)
include hc

/-- If `L` and `Ω_{Bl_I X/R}` are invertible and the zeroth Fitting ideal of the cokernel of
`c : Ω_{X/R} ⟶ L` is `I`, then `blowupCotangentDesc`, twisted by the dual of `ν^* L` into the
structure sheaf, has image the ideal of the exceptional divisor. -/
theorem imageIdealSheaf_twistedToUnit_blowupCotangentDesc :
    (InvertibleSheaf.twistedToUnit ⟨I.blowup.relativeDifferentials R, inferInstance⟩
      ⟨(Scheme.Modules.pullback I.blowupToBase).obj L.obj,
        SheafOfModules.isInvertible_pullback I.blowupToBase L.obj⟩
      (I.blowupCotangentDesc R ((InvertibleSheaf.toFiniteLocallyFree X).obj L) c)).imageIdealSheaf =
        I.comap I.blowupToBase := by
  rw [InvertibleSheaf.imageIdealSheaf_twistedToUnit,
    I.fittingIdeal_cokernel_blowupCotangentDesc R ((InvertibleSheaf.toFiniteLocallyFree X).obj L) c,
    hc]

/-- **The pullback of an invertible sheaf receiving the differentials, on an unramified blowup.**
Let `ν : Bl_I X ⟶ X` be a blowup over `Spec R` whose cotangent map is an epimorphism and such
that `Ω_{Bl_I X/R}` is invertible, `L` an invertible sheaf on `X` and `c : Ω_{X/R} ⟶ L` a
morphism such that the zeroth Fitting ideal of its cokernel is `I`. Then
`ν^* [L] = [Ω_{Bl_I X/R}] · [𝒪(E)]` in `Pic(Bl_I X)` for the exceptional divisor `E`. -/
theorem pullback_mk_eq_mk_differentials_mul_exceptionalClass :
    LineBundleClass.pullback I.blowupToBase (LineBundleClass.mk L) =
      LineBundleClass.mk ⟨I.blowup.relativeDifferentials R, inferInstance⟩ *
        I.blowupExceptionalClass := by
  have h := LineBundleClass.mk_eq_mk_iff.mpr
    ⟨eqToIso (InvertibleSheaf.pullback_obj_obj I.blowupToBase L) ≪≫
      InvertibleSheaf.isoTensorProductDualOfImageIdealSheaf _
        I.isEffectiveCartier_comap_blowupToBase
        (I.imageIdealSheaf_twistedToUnit_blowupCotangentDesc R L c hc)⟩
  simpa only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk, ← blowupExceptionalClass_def] using h

end AlgebraicGeometry.Scheme.IdealSheafData
