/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Basic
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat

import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedNeighbourhood.Noetherian
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.Flat.Colimit
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.Regular.Flat
import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# The stalks of a formal spectrum and the localisations of its ring

Let `A` be a noetherian adic ring and `p` a point of `Spf A`, an open prime `𝔭` of `A`. The stalk
`O_{Spf A, p}` is the colimit of the completed localisations `A_{f}` over the basic open
neighbourhoods `D(f)` of `p`, and the elements of `A ∖ 𝔭` become units in it, so it receives a
canonical map from the local ring `A_𝔭` (EGA I, Ch. 0, 7.6.17; Ch. I, 10.1.6). This file shows
that this map is a flat local homomorphism of noetherian local rings under which `𝔭 A_𝔭`
generates the maximal ideal of the stalk:

* flatness holds because every `A_{f}` is flat over `A`, and a filtered colimit of flat
  `A`-algebras is flat (`RingHom.Flat.of_isColimit_codomain`); flatness over `A` and over its
  localisation `A_𝔭` agree;
* an element of `A_{f}` vanishing at `p` is, modulo `I A_{f}`, a fraction `a / fⁿ` with `a ∈ 𝔭`,
  and `I ⊆ 𝔭`, so it lies in `𝔭 A_{f}`.

The closed fibre of `A_𝔭 → O_{Spf A, p}` is therefore the residue field of the stalk. Along such a
homomorphism the Krull dimension, regularity and the Cohen–Macaulay property are unchanged, so
the stalk and `A_𝔭` share these invariants. This is how the local dimension, regularity and the
Cohen–Macaulay condition at a point of a formal spectrum are computed from its ring.

## Main definitions

* `TauCeti.FormalScheme.Spf.localizationToStalk p`: the canonical map `A_𝔭 → O_{Spf A, p}`.
* `TauCeti.FormalScheme.Spf.stalkAlgebra`: the `A`-algebra structure of the stalk `O_{Spf A, p}`.
* `TauCeti.FormalScheme.Spf.germAway`: the germ map `A_{f} → O_{Spf A, p}` for `p ∈ D(f)`, a
  homomorphism of `A`-algebras.

## Main results

* `TauCeti.FormalScheme.Spf.germAway_comp_algebraMap`: on the image of `A`, the germ map out of
  `A_{f}` is `A → A_𝔭 → O_{Spf A, p}`.
* `TauCeti.FormalScheme.Spf.germAway_restrict`: the germ maps commute with restriction.
* `TauCeti.FormalScheme.Spf.exists_germAway_eq`: every element of a stalk of `Spf A` is the germ of
  a section over a basic open set.
* `TauCeti.FormalScheme.Spf.flat_localizationToStalk`: the map `A_𝔭 → O_{Spf A, p}` is flat.
* `TauCeti.FormalScheme.Spf.faithfullyFlat_localizationToStalk`: for noetherian `A`, the map
  `A_𝔭 → O_{Spf A, p}` is faithfully flat.
* `TauCeti.FormalScheme.Spf.subsingleton_iff_forall_subsingleton_stalk_tensorProduct`,
  `TauCeti.FormalScheme.Spf.flat_iff_forall_flat_stalk_tensorProduct`: for noetherian `A`, an
  `A`-module `M` is zero, respectively flat, if and only if all the modules `O_{Spf A, p} ⊗_A M`
  are.
* `TauCeti.FormalScheme.Spf.map_maximalIdeal_localizationToStalk`: the maximal ideal of `A_𝔭`
  generates the maximal ideal of the stalk.
* `TauCeti.FormalScheme.Spf.germ_topSectionsIso_inv`: the germ at `p` of the global section given
  by `a ∈ A` is the image of `a`; for noetherian `A` it is a nonzerodivisor exactly when the image
  of `a` in `A_𝔭` is (`germ_topSectionsIso_inv_mem_nonZeroDivisors_iff`).
* `TauCeti.FormalScheme.Spf.exists_stalkMap_germ_eq_germ_topSectionsIso_inv`: along a morphism
  `Spf A ⟶ X` with image in `U`, a section over `U` pulls back to the global section given by some
  `a ∈ A`.
* `TauCeti.FormalScheme.Spf.ringKrullDim_stalk`: the stalk `O_{Spf A, p}` and `A_𝔭` have the same
  Krull dimension.
* `TauCeti.FormalScheme.Spf.ringKrullDim_stalk_eq_height`: the stalk `O_{Spf A, p}` has Krull
  dimension the height of `𝔭`.
* `TauCeti.FormalScheme.Spf.isRegularLocalRing_stalk_iff`: the stalk is regular if and only if
  `A_𝔭` is.
* `TauCeti.FormalScheme.Spf.isCohenMacaulay_stalk_iff`: the stalk is Cohen–Macaulay if and only if
  `A_𝔭` is.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 7.6.15–7.6.18,
  and Ch. I, 10.1.5–10.1.6.
* H. Matsumura, *Commutative Ring Theory*, Theorem 15.1, Theorem 23.7 and the Corollary of
  Theorem 23.3, for the invariance of the dimension, of regularity and of the Cohen–Macaulay
  property along a flat local homomorphism whose closed fibre is a field.
-/

public section

universe u

open CategoryTheory Limits IsLocalRing TensorProduct TopologicalSpace Opposite AlgebraicGeometry

namespace TauCeti.FormalScheme.Spf

open AdicRing

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  (p : carrier A)

/-! ### The map from `A_𝔭` to the colimit of the completed localisations -/

/-- The leg `A_{f} → colim_{f ∉ 𝔭} A_{f}` of the colimit, as a ring homomorphism out of the
completed localisation `A_{f}`. -/
private noncomputable abbrev leg (f : BasicNeighbourhood p) :
    CompletedAway A f.elem →+* (colimit (completedNeighbourhoodDiagram p) : CommRingCat) :=
  (colimit.ι (completedNeighbourhoodDiagram p) f).hom

/-- Every element of the colimit comes from some completed localisation `A_{f}`. -/
private theorem exists_leg_eq (x : (colimit (completedNeighbourhoodDiagram p) : CommRingCat)) :
    ∃ (f : BasicNeighbourhood p) (y : CompletedAway A f.elem), leg p f y = x :=
  Concrete.colimit_exists_rep _ x

/-- The image of `A` in `colim_{f ∉ 𝔭} A_{f}`, through the completed localisation at `1`. -/
private noncomputable def toColimit :
    A →+* (colimit (completedNeighbourhoodDiagram p) : CommRingCat) :=
  (leg p ⊥).comp (algebraMap A (CompletedAway A 1))

/-- The image of `a ∈ A` in the colimit does not depend on the completed localisation it is read
in. -/
private theorem leg_algebraMap (f : BasicNeighbourhood p) (a : A) :
    leg p f (algebraMap A (CompletedAway A f.elem) a) = toColimit p a := by
  let t := homOfLE (bot_le : ⊥ ≤ f)
  rw [← completedNeighbourhoodDiagram_map_algebraMap p t a]
  exact colimit.w_apply (completedNeighbourhoodDiagram p) t (algebraMap A (CompletedAway A 1) a)

private theorem leg_comp_algebraMap (f : BasicNeighbourhood p) :
    (leg p f).comp (algebraMap A (CompletedAway A f.elem)) = toColimit p :=
  RingHom.ext (leg_algebraMap p f)

/-- The elements of `A ∖ 𝔭` become units in the colimit. -/
private theorem isUnit_toColimit (s : (p : PrimeSpectrum A).asIdeal.primeCompl) :
    IsUnit (toColimit p s) := by
  rw [← leg_algebraMap p ⟨s, s.property⟩]
  exact (CompletedAway.isUnit_algebraMap_self A (s : A)).map _

/-- The map `A_𝔭 → colim_{f ∉ 𝔭} A_{f}`. -/
private noncomputable def fromLocalization :
    Localization.AtPrime (p : PrimeSpectrum A).asIdeal →+*
      (colimit (completedNeighbourhoodDiagram p) : CommRingCat) :=
  IsLocalization.lift (M := (p : PrimeSpectrum A).asIdeal.primeCompl) (isUnit_toColimit p)

private theorem fromLocalization_comp_algebraMap :
    (fromLocalization p).comp (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)) =
      toColimit p :=
  IsLocalization.lift_comp _

/-- For noetherian `A`, the colimit `colim_{f ∉ 𝔭} A_{f}` is flat over `A`, being a filtered
colimit of the flat `A`-algebras `A_{f}`. -/
private theorem flat_toColimit [IsNoetherianRing A] : (toColimit p).Flat :=
  RingHom.Flat.of_isColimit_codomain (colimit.isColimit _) (toColimit p)
    (fun f ↦ algebraMap A (CompletedAway A f.elem))
    (fun t ↦ RingHom.ext (completedNeighbourhoodDiagram_map_algebraMap p t))
    (leg_comp_algebraMap p)
    (fun f ↦ (RingHom.flat_algebraMap_iff (R := A) (S := CompletedAway A f.elem)).mpr inferInstance)

/-- For noetherian `A`, the colimit `colim_{f ∉ 𝔭} A_{f}` is flat over `A_𝔭`. -/
private theorem flat_fromLocalization [IsNoetherianRing A] : (fromLocalization p).Flat := by
  let P := (p : PrimeSpectrum A).asIdeal
  algebraize [fromLocalization p, (fromLocalization p).comp (algebraMap A (Localization.AtPrime P))]
  have : Module.Flat A (colimit (completedNeighbourhoodDiagram p) : CommRingCat) := by
    have := flat_toColimit p
    rwa [← fromLocalization_comp_algebraMap p] at this
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl _).mpr this

/-- The residue isomorphism of the colimit sends the class of `a ∈ A` to its image in
`Frac(A ⧸ 𝔭)`. -/
private theorem stalkResidueIso_toColimit (a : A) :
    stalkResidueIso p (residue _ (toColimit p a)) =
      algebraMap (A ⧸ (p : PrimeSpectrum A).asIdeal) _ (Ideal.Quotient.mk _ a) := by
  rw [← leg_algebraMap p ⊥]
  exact stalkResidueIso_coeff p _ a

/-- The image of `a ∈ A` lies in the maximal ideal of the colimit exactly when `a ∈ 𝔭`. -/
private theorem toColimit_mem_maximalIdeal_iff {a : A} :
    toColimit p a ∈ maximalIdeal (colimit (completedNeighbourhoodDiagram p) : CommRingCat) ↔
      a ∈ (p : PrimeSpectrum A).asIdeal := by
  rw [← residue_eq_zero_iff, ← EmbeddingLike.map_eq_zero_iff (f := stalkResidueIso p),
    stalkResidueIso_toColimit, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The ideal generated by `𝔭` in the colimit `colim_{f ∉ 𝔭} A_{f}` lies in its maximal ideal. -/
private theorem map_toColimit_le_maximalIdeal :
    (p : PrimeSpectrum A).asIdeal.map (toColimit p) ≤
      maximalIdeal (colimit (completedNeighbourhoodDiagram p) : CommRingCat) :=
  Ideal.map_le_iff_le_comap.mpr fun _ ha ↦ (toColimit_mem_maximalIdeal_iff p).mpr ha

/-- The ideal generated by `𝔭` in the colimit `colim_{f ∉ 𝔭} A_{f}` contains its maximal ideal: an
element of `A_{f}` vanishing at `p` is, modulo `I A_{f}`, a fraction `a / fⁿ` with `a ∈ 𝔭`. -/
private theorem maximalIdeal_le_map_toColimit :
    maximalIdeal (colimit (completedNeighbourhoodDiagram p) : CommRingCat) ≤
      (p : PrimeSpectrum A).asIdeal.map (toColimit p) := by
  intro x hx
  set P := (p : PrimeSpectrum A).asIdeal
  obtain ⟨f, y, rfl⟩ := exists_leg_eq p x
  -- modulo `I A_{f}`, `y` is a fraction `a / fⁿ`
  obtain ⟨z, hz⟩ := CompletedAway.exists_sub_mem_map_pow A f.elem 1 y
  rw [pow_one] at hz
  obtain ⟨n, a, hza⟩ := IsLocalization.Away.surj f.elem z
  -- the error term lies in `I A_{f}`, hence maps into `𝔭` times the colimit
  have herr : leg p f (y - algebraMap _ _ z) ∈ P.map (toColimit p) := by
    have hIP : IsAdicRing.ideal A ≤ P :=
      (mem_carrier_iff_le (IsAdicRing.ideal_spec A).2.1).mp p.property
    have := Ideal.mem_map_of_mem (leg p f) (Ideal.map_mono hIP hz)
    rwa [Ideal.map_map, leg_comp_algebraMap] at this
  -- the fraction itself has numerator `a` and the unit denominator `fⁿ`
  have hfrac : leg p f (algebraMap _ _ z) * toColimit p (f.elem ^ n) = toColimit p a := by
    have := congrArg (leg p f ∘ algebraMap _ (CompletedAway A f.elem)) hza
    simpa only [Function.comp_apply, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
      leg_algebraMap] using this
  obtain ⟨v, hv⟩ := isUnit_toColimit p ⟨f.elem ^ n, P.primeCompl.pow_mem f.notMem n⟩
  have hz' : leg p f (algebraMap _ _ z) = toColimit p a * ↑v⁻¹ := by
    rw [← hfrac, ← hv, Units.mul_inv_cancel_right]
  -- the numerator lies in `𝔭`, as `y` vanishes at `p`
  have ha : a ∈ P := by
    refine (toColimit_mem_maximalIdeal_iff p).mp ?_
    have : leg p f (algebraMap _ _ z) ∈ maximalIdeal _ := by
      rw [← sub_sub_cancel (leg p f y) (leg p f (algebraMap _ _ z)), ← map_sub]
      exact sub_mem hx (map_toColimit_le_maximalIdeal p herr)
    rw [← hfrac]
    exact Ideal.mul_mem_right _ _ this
  rw [← sub_add_cancel y (algebraMap _ _ z), map_add, hz']
  exact add_mem herr (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha))

/-- The maximal ideal of `A_𝔭` generates the maximal ideal of `colim_{f ∉ 𝔭} A_{f}`. -/
private theorem map_maximalIdeal_fromLocalization :
    (maximalIdeal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)).map (fromLocalization p) =
      maximalIdeal (colimit (completedNeighbourhoodDiagram p) : CommRingCat) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
    fromLocalization_comp_algebraMap]
  exact le_antisymm (map_toColimit_le_maximalIdeal p) (maximalIdeal_le_map_toColimit p)

/-! ### The map from `A_𝔭` to the stalk -/

/-- The identification of `colim_{f ∉ 𝔭} A_{f}` with the stalk of `Spf A` at `p`. -/
private noncomputable abbrev colimitIso :
    colimit (completedNeighbourhoodDiagram p) ≅ (Spf A).presheaf.stalk p :=
  completedNeighbourhoodColimitIso p (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1

/-- The canonical map `A_𝔭 → O_{Spf A, p}` from the localisation of `A` at the open prime `𝔭`
corresponding to `p` to the stalk of `Spf A` at `p`. It sends `a ∈ A` to the germ at `p` of the
section `a` over any basic open neighbourhood of `p`, see
`TauCeti.FormalScheme.Spf.localizationToStalk_algebraMap`. -/
noncomputable def localizationToStalk :
    Localization.AtPrime (p : PrimeSpectrum A).asIdeal →+* (Spf A).presheaf.stalk p :=
  (colimitIso p).hom.hom.comp (fromLocalization p)

/-- The map `A_𝔭 → O_{Spf A, p}` sends `a ∈ A` to the germ at `p` of the section over any basic
open neighbourhood `D(f)` of `p` given by the image of `a` in `A_{f}`. Since `A_𝔭` is a
localisation of `A`, this determines the map. -/
theorem localizationToStalk_algebraMap (f : BasicNeighbourhood p) (a : A) :
    localizationToStalk p (algebraMap A _ a) =
      (Spf A).presheaf.germ (basicOpen f.elem) p (mem_basicOpen.mpr f.notMem)
        ((basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1
          f.elem).inv (algebraMap A (CompletedAway A f.elem) a)) := by
  rw [localizationToStalk, RingHom.comp_apply, ← RingHom.comp_apply (fromLocalization p),
    fromLocalization_comp_algebraMap, ← leg_algebraMap p f]
  exact ConcreteCategory.congr_hom (completedNeighbourhoodColimitIso_germ p _ _ f) _

/-- The local ring of `Spf A` at an open prime `𝔭`, as an `A`-algebra through
`A → A_𝔭 → 𝒪_{Spf A, 𝔭}`. -/
noncomputable instance stalkAlgebra : Algebra A ((Spf A).presheaf.stalk p) :=
  ((localizationToStalk p).comp (algebraMap A _)).toAlgebra

/-- The structure map `A → 𝒪_{Spf A, 𝔭}` factors through the canonical map
`A_𝔭 → 𝒪_{Spf A, 𝔭}`. -/
@[simp]
theorem algebraMap_stalk (a : A) : algebraMap A ((Spf A).presheaf.stalk p) a =
    localizationToStalk p (algebraMap A _ a) := (rfl)

/-- The germ at `𝔭` of the section of `Spf A` over `D(f)` given by an element of `A_{f}`, as a
homomorphism of `A`-algebras. -/
noncomputable def germAway (f : BasicNeighbourhood p) :
    CompletedAway A f.elem →ₐ[A] (Spf A).presheaf.stalk p where
  __ := ((basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1
    f.elem).inv ≫ (Spf A).presheaf.germ (basicOpen f.elem) p (mem_basicOpen.mpr f.notMem)).hom
  commutes' a := (localizationToStalk_algebraMap p f a).symm

/-- The germ map out of `A_{f}` takes the section over `D(f)` given by `x ∈ A_{f}` to its germ. -/
theorem germAway_apply (f : BasicNeighbourhood p) (x : CompletedAway A f.elem) :
    germAway p f x = (Spf A).presheaf.germ (basicOpen f.elem) p (mem_basicOpen.mpr f.notMem)
      ((basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1
        f.elem).inv x) :=
  (rfl)

/-- The germ map out of `A_{f}` is the leg of the colimit of the completed localisations. -/
theorem germAway_eq (f : BasicNeighbourhood p)
    (x : CompletedAway A f.elem) :
    germAway p f x = (completedNeighbourhoodColimitIso p (IsAdicRing.ideal_spec A).2.1
      (IsAdicRing.ideal_spec A).1).hom (colimit.ι (completedNeighbourhoodDiagram p) f x) :=
  (ConcreteCategory.congr_hom (completedNeighbourhoodColimitIso_germ p
    (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f) x).symm

/-- On the image of `A`, the germ map out of `A_{f}` is the map `A → A_𝔭 → 𝒪_{Spf A, 𝔭}`. -/
theorem germAway_comp_algebraMap (f : BasicNeighbourhood p) :
    (germAway p f : CompletedAway A f.elem →+* (Spf A).presheaf.stalk p).comp
        (algebraMap A (CompletedAway A f.elem)) =
      (localizationToStalk p).comp (algebraMap A _) :=
  RingHom.ext fun a ↦ ((germAway p f).commutes a).trans (algebraMap_stalk p a)

/-- The germ maps out of the completed localisations are compatible with restriction to smaller
basic open neighbourhoods. -/
@[simp]
theorem germAway_restrict {f g : BasicNeighbourhood p}
    (h : g.elem ∈ (Ideal.span {f.elem} ⊔ IsAdicRing.ideal A).radical)
    (x : CompletedAway A f.elem) :
    germAway p g (CompletedAway.restrict h x) = germAway p f x := by
  rw [germAway_eq, germAway_eq]
  exact congrArg _ (colimit.w_apply (completedNeighbourhoodDiagram p)
    (homOfLE ((BasicNeighbourhood.le_iff_mem_radical (IsAdicRing.ideal_spec A).2.1).mpr h)) x)

/-- Every element of the stalk of `Spf A` at an open prime `𝔭` is the germ of a section over a
basic open neighbourhood `D(f)` of `𝔭`, given by an element of the completed localisation
`A_{f}`. -/
theorem exists_germAway_eq (s : (Spf A).presheaf.stalk p) :
    ∃ (f : BasicNeighbourhood p) (x : CompletedAway A f.elem), germAway p f x = s := by
  -- the stalk is the colimit of the completed localisations `A_{f}` over `f ∉ 𝔭`
  obtain ⟨f, x, hx⟩ := Concrete.colimit_exists_rep (completedNeighbourhoodDiagram p)
    ((completedNeighbourhoodColimitIso p (IsAdicRing.ideal_spec A).2.1
      (IsAdicRing.ideal_spec A).1).inv s)
  exact ⟨f, x, (germAway_eq p f x).trans ((congrArg _ hx).trans (Iso.inv_hom_id_apply _ s))⟩

/-- The germ at `p` of the global section of `Spf A` given by `a ∈ A` is the image of `a` under
`A → A_𝔭 → O_{Spf A, p}`. -/
theorem germ_topSectionsIso_inv (a : A) :
    (Spf A).presheaf.germ ⊤ p trivial ((topSectionsIso A).inv a) =
      localizationToStalk p (algebraMap A _ a) :=
  ((localizationToStalk_algebraMap p ⊥ a).trans
    (germ_basicOpenSectionsIso_inv_algebraMap ⊥ a)).symm

/-- Let `f : Spf A ⟶ X` be a morphism with image in an open subset `U`. A section `t` of the
structure sheaf of `X` over `U` pulls back to the global section of `Spf A` given by some `a ∈ A`:
the map of local rings at every point `q` sends the germ of `t` to that of `a`. -/
theorem exists_stalkMap_germ_eq_germ_topSectionsIso_inv {X : LocallyRingedSpace.{u}}
    (f : Spf A ⟶ X) {U : Opens X} (hU : ∀ q, f.base q ∈ U) (t : X.presheaf.obj (op U)) :
    ∃ a : A, ∀ q, f.stalkMap q (X.presheaf.germ U (f.base q) (hU q) t) =
      (Spf A).presheaf.germ ⊤ q trivial ((topSectionsIso A).inv a) := by
  have hle : ⊤ ≤ (Opens.map f.base).obj U := fun q _ ↦ hU q
  refine ⟨(topSectionsIso A).hom ((Spf A).presheaf.map (homOfLE hle).op (f.c.app (op U) t)),
    fun q ↦ ?_⟩
  rw [Iso.hom_inv_id_apply]
  exact (LocallyRingedSpace.stalkMap_germ_apply f U q (hU q) t).trans
    (TopCat.Presheaf.germ_res_apply (Spf A).presheaf (homOfLE hle) q trivial _).symm

/-- The stalks of the formal spectrum of a noetherian adic ring are noetherian (EGA I, Ch. 0,
7.6.17; Ch. I, 10.1.6). -/
instance isNoetherianRing_stalk [IsNoetherianRing A] :
    IsNoetherianRing ((Spf A).presheaf.stalk p) :=
  isNoetherianRing_of_ringEquiv _ (colimitIso p).commRingCatIsoToRingEquiv

/-- For a noetherian adic ring `A`, the map `A_𝔭 → O_{Spf A, p}` is flat. -/
theorem flat_localizationToStalk [IsNoetherianRing A] : (localizationToStalk p).Flat :=
  (flat_fromLocalization p).comp
    (RingHom.Flat.of_bijective (colimitIso p).commRingCatIsoToRingEquiv.bijective)

/-- For a noetherian adic ring `A`, the map `Γ(Spf A, O) → O_{Spf A, p}` taking germs of global
sections is flat. -/
theorem flat_germ_top [IsNoetherianRing A] :
    ((Spf A).presheaf.germ ⊤ p trivial).hom.Flat := by
  have h : ((Spf A).presheaf.germ ⊤ p trivial).hom = ((localizationToStalk p).comp
      (algebraMap A _)).comp (topSectionsIso A).commRingCatIsoToRingEquiv.toRingHom :=
    RingHom.ext fun s ↦ .symm <| (germ_topSectionsIso_inv p _).symm.trans
      (congrArg _ (Iso.hom_inv_id_apply (topSectionsIso A) s))
  rw [h]
  exact (RingHom.Flat.of_bijective (topSectionsIso A).commRingCatIsoToRingEquiv.bijective).comp
    (.comp ((RingHom.flat_algebraMap_iff).mpr
      (IsLocalization.flat _ (p : PrimeSpectrum A).asIdeal.primeCompl))
        (flat_localizationToStalk p))

/-- The maximal ideal of `A_𝔭` generates the maximal ideal of the stalk `O_{Spf A, p}`: the closed
fibre of `A_𝔭 → O_{Spf A, p}` is the residue field of the stalk. -/
theorem map_maximalIdeal_localizationToStalk :
    (maximalIdeal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)).map
        (localizationToStalk p) =
      maximalIdeal ((Spf A).presheaf.stalk p) := by
  rw [localizationToStalk, ← Ideal.map_map, map_maximalIdeal_fromLocalization]
  exact map_maximalIdeal_of_surjective _ (colimitIso p).commRingCatIsoToRingEquiv.surjective

/-- The map `A_𝔭 → O_{Spf A, p}` is a local homomorphism. -/
instance isLocalHom_localizationToStalk : IsLocalHom (localizationToStalk p) :=
  ((local_hom_tfae (localizationToStalk p)).out 1 3).mpr
    (map_maximalIdeal_localizationToStalk p).le

/-- The map `A_𝔭 → O_{Spf A, p}` as an algebra structure, used to apply results about flat
algebras to it. -/
private noncomputable abbrev localizationToStalkAlgebra :
    Algebra (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) ((Spf A).presheaf.stalk p) :=
  (localizationToStalk p).toAlgebra

attribute [local instance] localizationToStalkAlgebra

private theorem flat_localizationToStalkAlgebra [IsNoetherianRing A] :
    Module.Flat (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) ((Spf A).presheaf.stalk p) :=
  flat_localizationToStalk p

attribute [local instance] flat_localizationToStalkAlgebra

/-- For a noetherian adic ring `A`, the map `A_𝔭 → O_{Spf A, p}` is faithfully flat: it is a flat
local homomorphism of local rings. -/
theorem faithfullyFlat_localizationToStalk [IsNoetherianRing A] :
    (localizationToStalk p).FaithfullyFlat :=
  have : IsLocalHom (algebraMap (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)
    ((Spf A).presheaf.stalk p)) := isLocalHom_localizationToStalk p
  Module.FaithfullyFlat.of_flat_of_isLocalHom

private theorem faithfullyFlat_localizationToStalkAlgebra [IsNoetherianRing A] :
    Module.FaithfullyFlat (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)
      ((Spf A).presheaf.stalk p) :=
  RingHom.faithfullyFlat_algebraMap_iff.mp (faithfullyFlat_localizationToStalk p)

private theorem isScalarTower_localizationToStalkAlgebra :
    IsScalarTower A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)
      ((Spf A).presheaf.stalk p) :=
  .of_algebraMap_eq (algebraMap_stalk p)

attribute [local instance] faithfullyFlat_localizationToStalkAlgebra
  isScalarTower_localizationToStalkAlgebra

/-- The base change `𝒪_{Spf A, p} ⊗_A M` is zero if and only if `A_𝔭 ⊗_A M` is. -/
private theorem subsingleton_stalk_tensorProduct_iff [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] :
    Subsingleton ((Spf A).presheaf.stalk p ⊗[A] M) ↔
      Subsingleton (Localization.AtPrime (p : PrimeSpectrum A).asIdeal ⊗[A] M) :=
  (AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)
    ((Spf A).presheaf.stalk p) ((Spf A).presheaf.stalk p) M).subsingleton_congr.symm.trans
      (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _)

/-- If the base change `𝒪_{Spf A, p} ⊗_A M` is flat over `𝒪_{Spf A, p}`, then `A_𝔭 ⊗_A M` is flat
over `A`. -/
private theorem flat_localization_tensorProduct [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M]
    (h : Module.Flat ((Spf A).presheaf.stalk p) ((Spf A).presheaf.stalk p ⊗[A] M)) :
    Module.Flat A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal ⊗[A] M) := by
  let P := (p : PrimeSpectrum A).asIdeal
  let S := (Spf A).presheaf.stalk p
  have : Module.Flat S (S ⊗[Localization.AtPrime P] (Localization.AtPrime P ⊗[A] M)) :=
    .of_linearEquiv (AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime P) S S M)
  have := Module.Flat.of_flat_tensorProduct (Localization.AtPrime P)
    (Localization.AtPrime P ⊗[A] M) S
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl _).mp this

/-- A module `M` over a noetherian adic ring `A` is zero if and only if `𝒪_{Spf A, p} ⊗_A M` is zero
for every point `p` of `Spf A`. Only the open primes of `A` are needed, because they include the
maximal ideals. -/
theorem subsingleton_iff_forall_subsingleton_stalk_tensorProduct [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] :
    Subsingleton M ↔ ∀ p : carrier A, Subsingleton ((Spf A).presheaf.stalk p ⊗[A] M) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦
    Module.subsingleton_of_localization_maximal (R := A) (fun m _ ↦ Localization.AtPrime m ⊗[A] M)
      (fun m _ ↦ TensorProduct.mk A (Localization.AtPrime m) M 1) fun m _ ↦
        (subsingleton_stalk_tensorProduct_iff (pointOfIsMaximal m)).mp (h _)⟩

/-- A module `M` over a noetherian adic ring `A` is flat if and only if `𝒪_{Spf A, p} ⊗_A M` is flat
over `𝒪_{Spf A, p}` for every point `p` of `Spf A`. Only the open primes of `A` are needed, because
they include the maximal ideals. -/
theorem flat_iff_forall_flat_stalk_tensorProduct [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] :
    Module.Flat A M ↔ ∀ p : carrier A, Module.Flat ((Spf A).presheaf.stalk p)
      ((Spf A).presheaf.stalk p ⊗[A] M) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦
    Module.flat_of_isLocalized_maximal A M (fun m _ ↦ Localization.AtPrime m ⊗[A] M)
      (fun m _ ↦ TensorProduct.mk A (Localization.AtPrime m) M 1) fun m _ ↦
        flat_localization_tensorProduct (pointOfIsMaximal m) (h _)⟩

/-- For a noetherian adic ring `A`, the germ at `p` of the global section of `Spf A` given by an
element `a` of `A` is a nonzerodivisor exactly when the image of `a` in `A_𝔭` is. -/
theorem germ_topSectionsIso_inv_mem_nonZeroDivisors_iff [IsNoetherianRing A] {a : A} :
    (Spf A).presheaf.germ ⊤ p trivial ((topSectionsIso A).inv a) ∈
        nonZeroDivisors ↑((Spf A).presheaf.stalk p) ↔
      algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) a ∈ nonZeroDivisors _ := by
  rw [germ_topSectionsIso_inv, ← isSMulRegular_iff_mem_nonZeroDivisors,
    ← isSMulRegular_iff_mem_nonZeroDivisors]
  exact (IsBaseChange.linearMap _ _).isSMulRegular_algebraMap_iff_of_faithfullyFlat _

/-- The stalk of the formal spectrum of a noetherian adic ring `A` at an open prime `𝔭` has the
Krull dimension of `A_𝔭`. -/
theorem ringKrullDim_stalk [IsNoetherianRing A] :
    ringKrullDim ((Spf A).presheaf.stalk p) =
      ringKrullDim (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) :=
  ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq (map_maximalIdeal_localizationToStalk p)

/-- The stalk of the formal spectrum of a noetherian adic ring `A` at an open prime `𝔭` has
Krull dimension the height of `𝔭`. -/
theorem ringKrullDim_stalk_eq_height [IsNoetherianRing A] :
    ringKrullDim ((Spf A).presheaf.stalk p) = (p : PrimeSpectrum A).asIdeal.height :=
  (ringKrullDim_stalk p).trans (IsLocalization.AtPrime.ringKrullDim_eq_height _ _)

/-- The stalk of the formal spectrum of a noetherian adic ring `A` at an open prime `𝔭` is a
regular local ring if and only if `A_𝔭` is. -/
theorem isRegularLocalRing_stalk_iff [IsNoetherianRing A] :
    IsRegularLocalRing ((Spf A).presheaf.stalk p) ↔
      IsRegularLocalRing (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) :=
  isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq (map_maximalIdeal_localizationToStalk p)

/-- The stalk of the formal spectrum of a noetherian adic ring `A` at an open prime `𝔭` is a
Cohen–Macaulay local ring if and only if `A_𝔭` is. -/
theorem isCohenMacaulay_stalk_iff [IsNoetherianRing A] :
    Module.IsCohenMacaulay ((Spf A).presheaf.stalk p) ((Spf A).presheaf.stalk p) ↔
      Module.IsCohenMacaulay (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)
        (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) :=
  Module.isCohenMacaulay_self_iff_of_flat_of_map_maximalIdeal_eq
    (map_maximalIdeal_localizationToStalk p)

end TauCeti.FormalScheme.Spf
