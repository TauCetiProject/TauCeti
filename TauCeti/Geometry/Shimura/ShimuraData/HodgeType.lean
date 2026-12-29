/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Siegel.Weight

/-!
# Shimura data of Hodge type

A pure Shimura datum `(G, X)` is of Hodge type if it embeds into a Siegel datum: there is a closed
immersion `G → GSp₂ₘ` over `ℚ`, for some `m ≠ 0`, carrying `X` into the class of the Siegel datum.
In coordinates a closed immersion is a surjective homomorphism `O(GSp₂ₘ) → O(G)`.

By the description of the points of the Siegel datum, this can be tested on one point `h` of `X`:
the composite `S → G_ℝ → GSp₂ₘ,ℝ` has to be `a + b i ↦ (a + b A, a² + b²)` for a complex structure
`A` on `ℝ²ᵐ` which preserves the standard symplectic form `ψ` and for which `ψ(x, A y)` is symmetric
and positive or negative definite.

The condition `m ≠ 0` excludes the Siegel datum of rank zero, whose group is the multiplier group
`𝔾ₘ` and which does not embed into the Siegel datum of any other rank.

## Main definitions

* `TauCeti.Shimura.PureDatum.IsOfHodgeType`: the data of Hodge type.

## Main results

* `TauCeti.Shimura.PureDatum.isOfHodgeType_iff_exists_isDefiniteComplexStructure`: the test on one
  point.
* `TauCeti.Shimura.PureDatum.IsOfHodgeType.of_surjective_comap`: a datum with a closed immersion
  into a datum of Hodge type is of Hodge type. In particular this holds for the torus datum of a
  special pair (`TauCeti.Shimura.PureDatum.SpecialPair.isOfHodgeType_datum`).
* `TauCeti.Shimura.PureDatum.isOfHodgeType_siegel_iff` and
  `TauCeti.Shimura.PureDatum.isOfHodgeType_gl2`: the Siegel data of nonzero rank and the datum of
  the modular curves are of Hodge type.
* `TauCeti.Shimura.PureDatum.IsOfHodgeType.hasRationalWeight`: the weight of a datum of Hodge type
  is rational.
* `TauCeti.Shimura.PureDatum.IsOfHodgeType.weightCocharacter_ne_trivialCocharacter`: it is not
  trivial. So a datum with trivial center, in particular an adjoint datum, is not of Hodge type
  (`TauCeti.Shimura.PureDatum.not_isOfHodgeType_adjoint`).

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §7.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki 389 (1971), §1.
-/

public section

open CategoryTheory WithConv TauCeti.DeligneTorus

namespace TauCeti.Shimura.PureDatum

local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

variable {D E : PureDatum}

/-- **Data of Hodge type**: a pure Shimura datum is of Hodge type if it has a closed immersion into
the Siegel datum of some rank `m ≠ 0`. -/
def IsOfHodgeType (D : PureDatum) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧ ∃ f : D ⟶ siegel m, Function.Surjective f.comap.hom

/-- The definition of data of Hodge type. -/
theorem isOfHodgeType_iff :
    D.IsOfHodgeType ↔ ∃ m : ℕ, m ≠ 0 ∧ ∃ f : D ⟶ siegel m, Function.Surjective f.comap.hom :=
  (Iff.rfl)

/-- **A closed immersion can be tested on one point.** Given a point `h` of a datum, the datum is of
Hodge type exactly when its group has a closed immersion into some `GSp₂ₘ` with `m ≠ 0`, for which
the composite with `h` is `a + b i ↦ (a + b A, a² + b²)` for a definite complex structure `A`. -/
theorem isOfHodgeType_iff_exists_isDefiniteComplexStructure (x : D.Point) :
    D.IsOfHodgeType ↔ ∃ m : ℕ, m ≠ 0 ∧ ∃ f : (siegel m).G.obj.obj ⟶ D.G.obj.obj,
      Function.Surjective f.hom ∧
        ∃ A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, IsDefiniteComplexStructure A ∧
          ∀ s : WithConv (S →ₐ[ℝ] ℝ),
            (siegel.similitude ((Fℝ).map f ≫ x.val) s).val.1.val =
              (realPointsMulEquiv s : ℂ).re • 1 + (realPointsMulEquiv s : ℂ).im • A ∧
            ((siegel.similitude ((Fℝ).map f ≫ x.val) s).val.2 : ℝ) =
              Complex.normSq (realPointsMulEquiv s) := by
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨fun ⟨f, hf⟩ ↦ ⟨f.comap, hf, ?_⟩,
    fun ⟨f, hf, h⟩ ↦ ⟨⟨f, ?_⟩, hf⟩⟩
  · exact siegel.mem_orbit_X_iff.1 ((ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ x).1 f.map_X)
  · exact (ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ x).2 (siegel.mem_orbit_X_iff.2 h)

/-! ### Permanence -/

/-- **A subdatum of a datum of Hodge type is of Hodge type.** -/
theorem IsOfHodgeType.of_surjective_comap (hE : E.IsOfHodgeType) (f : D ⟶ E)
    (hf : Function.Surjective f.comap.hom) : D.IsOfHodgeType := by
  obtain ⟨m, hm, g, hg⟩ := hE
  refine ⟨m, hm, f ≫ g, ?_⟩
  rw [comp_comap, CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact hf.comp hg

/-- Being of Hodge type is invariant under isomorphisms of data. -/
theorem isOfHodgeType_iff_of_isIso (f : D ⟶ E) [IsIso f] :
    D.IsOfHodgeType ↔ E.IsOfHodgeType := by
  have h {D E : PureDatum} (f : D ⟶ E) [IsIso f] (hE : E.IsOfHodgeType) : D.IsOfHodgeType := by
    have := (isIso_iff_isIso_comap f).1 inferInstance
    exact hE.of_surjective_comap f (ConcreteCategory.bijective_of_isIso f.comap).surjective
  exact ⟨h (inv f), h f⟩

/-- **The torus datum of a special pair in a datum of Hodge type is of Hodge type.** -/
theorem SpecialPair.isOfHodgeType_datum (P : D.SpecialPair) (hD : D.IsOfHodgeType) :
    P.datum.IsOfHodgeType :=
  hD.of_surjective_comap P.inclusion <| by
    rw [P.inclusion_comap]
    exact CommHopfAlgCat.mkQuotient_surjective _ _

/-! ### The weight -/

/-- **The weight of a datum of Hodge type is rational.** -/
theorem IsOfHodgeType.hasRationalWeight (hD : D.IsOfHodgeType) : D.HasRationalWeight := by
  obtain ⟨m, _, f, hf⟩ := hD
  exact (hasRationalWeight_iff_of_surjective_comap f hf).2 (siegel.hasRationalWeight m)

/-- **The weight of a datum of Hodge type is not trivial.** -/
theorem IsOfHodgeType.weightCocharacter_ne_trivialCocharacter (hD : D.IsOfHodgeType) :
    D.weightCocharacter ≠ CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj)) := by
  obtain ⟨m, _, f, _⟩ := hD
  intro h
  refine siegel.weightCocharacter_ne_trivialCocharacter m ?_
  rw [← f.map_weightCocharacter, h]
  apply CommHopfAlgCat.hom_ext
  ext x
  simp

/-- The center of the group of a datum of Hodge type is not trivial. -/
theorem IsOfHodgeType.centerDefiningIdeal_ne_augmentation (hD : D.IsOfHodgeType) :
    CommHopfAlgCat.centerDefiningIdeal D.G.obj.obj ≠ HopfIdeal.augmentation ℚ D.G.obj.obj :=
  fun h ↦ hD.weightCocharacter_ne_trivialCocharacter (D.weightCocharacter_eq_trivialCocharacter h)

/-- **An adjoint datum is not of Hodge type.** -/
@[simp]
theorem not_isOfHodgeType_adjoint (D : PureDatum) : ¬D.adjoint.IsOfHodgeType :=
  fun h ↦ h.centerDefiningIdeal_ne_augmentation D.centerDefiningIdeal_adjoint

/-! ### Examples -/

/-- For a point `h` of a datum of Hodge type, `h(i)` is not trivial: its image in `GSp₂ₘ(ℝ)` has
square `-1`. -/
theorem IsOfHodgeType.mapDomain_imaginaryUnitPoint_ne_one (hD : D.IsOfHodgeType) (x : D.Point) :
    BialgHom.mapDomain x.val.hom imaginaryUnitPoint ≠ 1 := by
  obtain ⟨m, hm, f, _⟩ := hD
  intro h
  have h1 : siegel.complexStructure (f.mapPoint x) = 1 := by
    rw [siegel.complexStructure_def, siegel.similitude_apply, Hom.coe_mapPoint,
      CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply, h, map_one, map_one]
    rfl
  have h2 := (siegel.isDefiniteComplexStructure_complexStructure (f.mapPoint x)).mul_self
  have := congrFun (congrFun (h1 ▸ h2) ⟨0, by omega⟩) ⟨0, by omega⟩
  norm_num at this

/-- **The Siegel datum of rank `m` is of Hodge type exactly when `m ≠ 0`.** For `m = 0` its group is
the multiplier group `𝔾ₘ`, and `h(i) = 1`. -/
@[simp]
theorem isOfHodgeType_siegel_iff {m : ℕ} : (siegel m).IsOfHodgeType ↔ m ≠ 0 := by
  refine ⟨?_, fun hm ↦ ⟨m, hm, 𝟙 _, fun x ↦ ⟨x, rfl⟩⟩⟩
  rintro h rfl
  refine h.mapDomain_imaginaryUnitPoint_ne_one (siegel.point 0)
    (siegel.realPointsMulEquiv.injective ?_)
  rw [map_one, ← siegel.similitude_apply]
  have : IsEmpty (Fin (0 + 0)) := Fin.isEmpty
  refine Subtype.ext (Prod.ext (Units.ext (Subsingleton.elim _ _)) (Units.ext ?_))
  rw [siegel.coe_point, siegel.coe_similitude_siegelHom_snd]
  simp

/-- **The datum of the modular curves is of Hodge type.** -/
@[simp]
theorem isOfHodgeType_gl2 : gl2.IsOfHodgeType :=
  (isOfHodgeType_iff_of_isIso (siegel.ofGL2 1)).2 (isOfHodgeType_siegel_iff.2 one_ne_zero)

end TauCeti.Shimura.PureDatum
