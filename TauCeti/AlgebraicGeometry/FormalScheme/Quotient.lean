/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Quotient
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Quotient

/-!
# The quotient of a formal scheme by an ideal of definition

An ideal of definition `𝒥` of a formal scheme `X` is a proper ideal over every nonempty open set
(`IdealSheafData.IsIdealOfDefinition.eq_bot_of_sections_eq_top`): locally it is the ideal sheaf
`J^Δ` of an ideal of definition `J` of an adic ring `A`, whose sections are killed by the projection
onto the structure sheaf of the nonempty spectrum `Spec (A ⧸ J)`. Hence the quotient
`X_𝒥 = (X, O_X ⧸ 𝒥)` is a locally ringed space with the same underlying space as `X`
(`AlgebraicGeometry.LocallyRingedSpace.quotient`), together with the canonical morphism
`X_𝒥 ⟶ X` whose kernel is `𝒥`, which is surjective on stalks, and through which every morphism to
`X` killing `𝒥` factors uniquely.

On the formal spectrum `Spf A` of an adic ring, the quotient by `J^Δ` is the spectrum
`Spec (A ⧸ J)`: the canonical morphism `Spec (A ⧸ J) ⟶ Spf A` induces an isomorphism onto the
quotient (`TauCeti.FormalScheme.Spf.specQuotientIsoQuotient`).

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.3.2 and
  10.5.2.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, 1.1.19–1.1.20.
-/

public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open TauCeti.SheafOfModules

universe u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 : X.IdealSheafData}

/-- An ideal of definition of a formal scheme is a proper ideal over every nonempty open set: an
open set over which `1` is a section of `𝒥` is empty. -/
theorem IsIdealOfDefinition.eq_bot_of_sections_eq_top (h : 𝒥.IsIdealOfDefinition) {U : Opens X}
    (hU : 𝒥.sections (op U) = ⊤) : U = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨A, _, _, _, _, f, -, ⟨y, rfl⟩, J, hJ, hfJ⟩ := isIdealOfDefinition_iff.mp h x
  -- the unit section restricts to a unit section of `J^Δ` over the preimage `V` of `U` in `Spf A`
  have h1 := map_mem_extension_sections 𝒥 f ((Ideal.eq_top_iff_one _).mp hU)
  rw [map_one, hfJ] at h1
  replace h1 := (SheafOfModules.Submodule.mem_sections
    (R := Spf.structureSheaf (IsAdicRing.ideal_spec A).2.1)).mp h1
  replace h1 := (Spf.idealSheaf_sections (IsAdicRing.ideal_spec A).2.1 hJ
    ((Opens.map f.hom.base).obj U)).le h1
  -- the unit section of the module `O_X` is the unit of the ring of sections
  have h2 : (Spf.toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 hJ).hom.app
      (op ((Opens.map f.hom.base).obj U)) 1 = 0 := RingHom.mem_ker.mp h1
  rw [map_one] at h2
  -- so `1 = 0` on the nonempty preimage of `V` in `Spec (A ⧸ J)`, whose stalks are local rings
  obtain ⟨q, hq⟩ := (Spf.fromSpecQuotient_isHomeomorph hJ).surjective y
  rw [Spf.fromSpecQuotient_base] at hq
  subst hq
  have h0 := congrArg ((Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ J))).presheaf.germ
    ((Opens.map (Spf.quotientInclusion hJ)).obj ((Opens.map f.hom.base).obj U)) q hx) h2
  exact one_ne_zero ((map_one _).symm.trans (h0.trans (map_zero _)))

end TauCeti.FormalScheme.IdealSheafData

namespace TauCeti.FormalScheme.Spf

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {J : Ideal A}

/-- The sections of `J^Δ` are those killed by the canonical morphism `Spec (A ⧸ J) ⟶ Spf A`. -/
theorem mem_idealSheaf_sections_iff (hJ : IsAdic J) {U : Opens (Spf A)}
    {s : (Spf A).presheaf.obj (op U)} :
    s ∈ (idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ).sections (op U) ↔
      (fromSpecQuotient hJ).c.app (op U) s = 0 := by
  -- the sheaf map of `fromSpecQuotient` is the projection `toQuotientSheaf` onto `Spec (A ⧸ J)`
  have key (φ : (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ J))).toPresheafedSpace ⟶
      (Spf A).toPresheafedSpace)
      (hφ : φ = { base := quotientInclusion hJ
                  c := (toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 hJ).hom }) :
      φ.c.app (op U) s = 0 ↔
        (toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 hJ).hom.app (op U) s = 0 := by
    subst hφ
    rfl
  refine ((SheafOfModules.Submodule.mem_sections
    (R := structureSheaf (IsAdicRing.ideal_spec A).2.1)).trans ?_).trans
      (key _ (fromSpecQuotient_toHom hJ)).symm
  exact (SetLike.ext_iff.mp (idealSheaf_sections (IsAdicRing.ideal_spec A).2.1 hJ U) s).trans
    RingHom.mem_ker

/-- **The thickening of `Spf A` along `J`.** The canonical morphism `Spec (A ⧸ J) ⟶ Spf A`
identifies `Spec (A ⧸ J)` with the quotient of `Spf A` by the ideal sheaf `J^Δ` of an ideal of
definition `J`. -/
noncomputable def specQuotientIsoQuotient (hJ : IsAdic J) :
    Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ J)) ≅
      (Spf A).quotient (idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ)
        fun _ ↦ (IdealSheafData.isIdealOfDefinition_idealSheaf hJ).eq_bot_of_sections_eq_top :=
  have := LocallyRingedSpace.isIso_quotientLift (fromSpecQuotient hJ)
    (fun _ _ ↦ mem_idealSheaf_sections_iff hJ) (fromSpecQuotient_isHomeomorph hJ)
    (fromSpecQuotient_stalk_surjective hJ)
  asIso (LocallyRingedSpace.quotientLift (fromSpecQuotient hJ)
    fun _ _ ↦ (mem_idealSheaf_sections_iff hJ).mp)

/-- The identification of `Spec (A ⧸ J)` with the quotient of `Spf A` by `J^Δ` lies over `Spf A`. -/
@[reassoc (attr := simp)]
theorem specQuotientIsoQuotient_hom_quotientι (hJ : IsAdic J) :
    (specQuotientIsoQuotient hJ).hom ≫ (Spf A).quotientι _ _ = fromSpecQuotient hJ :=
  LocallyRingedSpace.quotientLift_quotientι (fromSpecQuotient hJ)
    fun _ _ ↦ (mem_idealSheaf_sections_iff hJ).mp

end TauCeti.FormalScheme.Spf
