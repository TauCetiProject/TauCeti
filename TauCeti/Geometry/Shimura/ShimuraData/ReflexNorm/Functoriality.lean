/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ReflexNorm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction.Norm

/-!
# Functoriality of the reflex norm

Let `f : T → T'` be a homomorphism of tori over `ℚ`, let `h` be a homomorphism from the Deligne
torus to `T_ℝ`, and let `h' = f ∘ h`. Then `μ_{h'} = f ∘ μ_h`, so the reflex field `E' = E(T', h')`
is contained in `E = E(T, h)` (`TauCeti.Shimura.PureDatum.Hom.reflexField_le`). The reflex norms of
`(T, h)` and `(T', h')` satisfy

`f ∘ r_h = r_{h'} ∘ N_{E/E'}`

as homomorphisms `Res_{E/ℚ} 𝔾ₘ → T'` over `ℚ`. In particular this holds on rational points, on the
ideles of `E` with their archimedean components, and on the finite ideles of `E`. The norm
`N_{E/E'}` cannot be left out: `E'` can be smaller than `E`, for example if `f` is trivial.

A morphism `g : (G, X) → (G', X')` of pure Shimura data sends a special pair `(T, h)` of `(G, X)` to
the special pair `(g(T), g ∘ h)`. So for an idele `a` of the reflex field of `(T, h)`, the element
`r_h(a)` of `G(𝔸)` is sent by `g` to the reflex norm of `(g(T), g ∘ h)` at the norm of `a`.

The statements take the inclusion `E' ⊆ E` as an algebra structure of `E` over `E'` that is
compatible with the inclusions in `ℂ`. The inclusion of intermediate fields given by
`TauCeti.Shimura.PureDatum.Hom.reflexField_le` provides one.

## Main results

* `TauCeti.Shimura.reflexNorm_comp`: `f ∘ r_h = r_{h'} ∘ N_{E/E'}` over `ℚ`.
* `TauCeti.Shimura.mapDomain_rationalReflexNorm`, `TauCeti.Shimura.mapDomain_idelicReflexNorm` and
  `TauCeti.Shimura.mapDomain_finiteIdelicReflexNorm`: the same identity on `Eˣ`, on ideles and on
  finite ideles.
* `TauCeti.Shimura.PureDatum.SpecialPair.reflexNorm_comp_mapTorus`: the identity for the image of a
  special pair.
* `TauCeti.Shimura.PureDatum.SpecialPair.mapDomain_idelicReflexNorm` and
  `TauCeti.Shimura.PureDatum.SpecialPair.mapDomain_finiteIdelicReflexNorm`: the identity in the
  adelic points of the ambient groups.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12, Remark
  12.3(c), p. 112, and formulas (60) and (61), p. 114.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki, exposé 389 (1971), 5.4, pp. 155–156.
-/

public section

open CategoryTheory IsDedekindDomain NumberField WithConv TauCeti.Cocharacter
open TauCeti.CommHopfAlgCat TauCeti.Algebra TauCeti.Algebra.WeilRestriction
open TauCeti.GlobalNumberFields
open scoped LaurentPolynomial TensorProduct TauCeti.PointTopology

namespace TauCeti.Shimura

/-! ### Homomorphisms of tori -/

section Torus

variable {T T' : TorusCommHopfAlgCat ℚ}
  {h : baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
  {h' : baseChange (K := ℝ) T'.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}

/-- The reflex field `E(T, h)`. -/
local notation "E" => PureDatum.reflexField (PureDatum.ofTorus T h)

/-- The reflex field `E(T', h')`. -/
local notation "E'" => PureDatum.reflexField (PureDatum.ofTorus T' h')

/-- **The reflex norm under a homomorphism of tori.** Let `f : T → T'` be a homomorphism of tori
over `ℚ` that carries `h` to `h'`, and let `E' ⊆ E` be the reflex fields of `(T', h')` and `(T, h)`.
Then `f ∘ r_h = r_{h'} ∘ N_{E/E'}` as homomorphisms `Res_{E/ℚ} 𝔾ₘ → T'` over `ℚ`. -/
theorem reflexNorm_comp [Algebra E' E] [IsScalarTower E' E ℂ] (f : T'.obj.obj ⟶ T.obj.obj)
    (hf : baseChangeMap f ≫ h = h') :
    (reflexNorm T h).comp f.hom = (multiplicativeGroupNorm ℚ E' E).comp (reflexNorm T' h') := by
  -- both sides are determined by their cocharacter at the inclusion `E ⊆ ℂ`
  refine bialgHom_ext_multiplicativeGroupCocharacter_comp_map_of_isPretransitive (E).val ?_
  have hE : (E).val.domRestrict E' = (E').val :=
    AlgHom.ext fun x ↦ (IsScalarTower.algebraMap_apply E' E ℂ x).symm
  rw [TauCeti.Bialgebra.TensorProduct.map_id_comp, TauCeti.Bialgebra.TensorProduct.map_id_comp,
    ← BialgHom.comp_assoc, ← BialgHom.comp_assoc,
    multiplicativeGroupCocharacter_comp_map_reflexNorm,
    multiplicativeGroupCocharacter_comp_map_multiplicativeGroupNorm, hE,
    multiplicativeGroupCocharacter_comp_map_reflexNorm,
    PureDatum.cocharacter_ofTorus_point_eq_comp f hf]
  -- The map underlying `baseChangeMap f` is `id ⊗ f`.
  rfl

/-- **The reflex norm on rational points under a homomorphism of tori.** For `b ∈ Eˣ`, the
homomorphism `f` sends `r_h(b) ∈ T(ℚ)` to `r_{h'}(N_{E/E'}(b)) ∈ T'(ℚ)`. -/
theorem mapDomain_rationalReflexNorm [Algebra E' E] [IsScalarTower E' E ℂ]
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : baseChangeMap f ≫ h = h') (b : (E)ˣ) :
    BialgHom.mapDomain f.hom (rationalReflexNorm T h b) =
      rationalReflexNorm T' h' (Algebra.normUnits E' b) := by
  rw [rationalReflexNorm_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    reflexNorm_comp f hf, ← unitsPointsHom_apply, unitsPointsHom_multiplicativeGroupNorm_comp,
    unitsPointsHom_apply, rationalReflexNorm_apply]

/-- **The reflex norm on ideles under a homomorphism of tori.** For an idele `a` of `E`, with its
archimedean components, the homomorphism `f` sends `r_h(a) ∈ T(𝔸)` to `r_{h'}(N_{E/E'}(a))`. -/
theorem mapDomain_idelicReflexNorm [Algebra E' E] [IsScalarTower E' E ℂ]
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : baseChangeMap f ≫ h = h') (a : IdeleGroup (𝓞 E) E) :
    BialgHom.mapDomain f.hom (idelicReflexNorm T h a) =
      idelicReflexNorm T' h' (ideleNormMap E' E a) := by
  rw [idelicReflexNorm_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    reflexNorm_comp f hf, ← idelePointsHom_apply, idelePointsHom_multiplicativeGroupNorm_comp,
    idelePointsHom_apply, idelicReflexNorm_apply]

/-- **The reflex norm on finite ideles under a homomorphism of tori.** For a finite idele `a` of
`E`, the homomorphism `f` sends `r_h(a) ∈ T(𝔸_f)` to `r_{h'}(N_{E/E'}(a))`. -/
theorem mapDomain_finiteIdelicReflexNorm [Algebra E' E] [IsScalarTower E' E ℂ]
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : baseChangeMap f ≫ h = h')
    (a : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    BialgHom.mapDomain f.hom (finiteIdelicReflexNorm T h a) =
      finiteIdelicReflexNorm T' h' (Units.map (finiteAdeleNorm E' E) a) := by
  rw [finiteIdelicReflexNorm_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    reflexNorm_comp f hf, ← finiteIdelePointsHom_apply,
    finiteIdelePointsHom_multiplicativeGroupNorm_comp, finiteIdelePointsHom_apply,
    finiteIdelicReflexNorm_apply]

end Torus

/-! ### Special pairs -/

namespace PureDatum.SpecialPair

section Points

variable {D D' : PureDatum} (P : D.SpecialPair) (g : D ⟶ D')

/-- The hypothesis of `TauCeti.Shimura.reflexNorm_comp` for the map to the image torus. -/
private theorem baseChangeMap_mapTorus_comap_comp_lift_eq :
    baseChangeMap (K := ℝ) (P.mapTorus g).comap ≫ P.lift = (P.map g).lift := by
  have h := P.baseChangeMap_mapTorus_comap_comp_lift g
  rwa [baseChangeFunctor_map] at h

/-- A morphism `g : (G, X) → (G', X')` sends a point of the torus of a special pair, viewed in `G`,
to its image in the image torus, viewed in `G'`. -/
theorem mapDomain_comap_mapDomain_inclusion_comap {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : WithConv (P.datum.G.obj.obj →ₐ[ℚ] R)) :
    BialgHom.mapDomain g.comap.hom (BialgHom.mapDomain P.inclusion.comap.hom x) =
      BialgHom.mapDomain (P.map g).inclusion.comap.hom
        (BialgHom.mapDomain (P.mapTorus g).comap.hom x) := by
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← BialgHom.mapDomain_comp]
  have h := congrArg Hom.comap (P.mapTorus_comp_inclusion g)
  rw [comp_comap, comp_comap] at h
  exact congr(BialgHom.mapDomain (CommHopfAlgCat.Hom.hom $h) x).symm

end Points

variable {D D' : PureDatum} (P : D.SpecialPair) (g : D ⟶ D')
  [Algebra (P.map g).datum.reflexField P.datum.reflexField]
  [IsScalarTower (P.map g).datum.reflexField P.datum.reflexField ℂ]

/-- **The reflex norm of the image of a special pair.** Let `P = (T, h)` be a special pair of
`(G, X)` and `g : (G, X) → (G', X')` a morphism. The reflex norm of `P` followed by `T → g(T)` is
the norm of the reflex field of `P` over that of the image pair, followed by the reflex norm of the
image pair. -/
theorem reflexNorm_comp_mapTorus :
    P.reflexNorm.comp (P.mapTorus g).comap.hom =
      (multiplicativeGroupNorm ℚ (P.map g).datum.reflexField P.datum.reflexField).comp
        (P.map g).reflexNorm := by
  have h := Shimura.reflexNorm_comp (T := P.torus) (T' := (P.map g).torus) (h := P.lift)
    (h' := (P.map g).lift) (P.mapTorus g).comap (P.baseChangeMap_mapTorus_comap_comp_lift_eq g)
  exact h

/-- **Functoriality of the reflex norm of special pairs, on ideles.** Let `P = (T, h)` be a special
pair of `(G, X)` and `g : (G, X) → (G', X')` a morphism. For an idele `a` of the reflex field of
`P`, the image under `g` of `r_P(a) ∈ G(𝔸)` is the element `r_{g(P)}(N(a))` of `G'(𝔸)`, where `N` is
the idele norm to the reflex field of the image pair. -/
theorem mapDomain_idelicReflexNorm
    (a : IdeleGroup (𝓞 P.datum.reflexField) P.datum.reflexField) :
    BialgHom.mapDomain g.comap.hom
        (BialgHom.mapDomain P.inclusion.comap.hom (idelicReflexNorm P.torus P.lift a)) =
      BialgHom.mapDomain (P.map g).inclusion.comap.hom
        (idelicReflexNorm (P.map g).torus (P.map g).lift
          (ideleNormMap (P.map g).datum.reflexField P.datum.reflexField a)) := by
  have h := Shimura.mapDomain_idelicReflexNorm (T := P.torus) (T' := (P.map g).torus)
    (h := P.lift) (h' := (P.map g).lift) (P.mapTorus g).comap
    (P.baseChangeMap_mapTorus_comap_comp_lift_eq g) a
  exact (P.mapDomain_comap_mapDomain_inclusion_comap g _).trans (congrArg _ h)

/-- **Functoriality of the reflex norm of special pairs, on finite ideles.** Let `P = (T, h)` be a
special pair of `(G, X)` and `g : (G, X) → (G', X')` a morphism. For a finite idele `a` of the
reflex field of `P`, the image under `g` of `r_P(a) ∈ G(𝔸_f)` is the element `r_{g(P)}(N(a))` of
`G'(𝔸_f)`, where `N` is the norm to the reflex field of the image pair. -/
theorem mapDomain_finiteIdelicReflexNorm
    (a : (FiniteAdeleRing (𝓞 P.datum.reflexField) P.datum.reflexField)ˣ) :
    BialgHom.mapDomain g.comap.hom
        (BialgHom.mapDomain P.inclusion.comap.hom (finiteIdelicReflexNorm P.torus P.lift a)) =
      BialgHom.mapDomain (P.map g).inclusion.comap.hom
        (finiteIdelicReflexNorm (P.map g).torus (P.map g).lift
          (Units.map (finiteAdeleNorm (P.map g).datum.reflexField P.datum.reflexField) a)) := by
  have h := Shimura.mapDomain_finiteIdelicReflexNorm (T := P.torus) (T' := (P.map g).torus)
    (h := P.lift) (h' := (P.map g).lift) (P.mapTorus g).comap
    (P.baseChangeMap_mapTorus_comap_comp_lift_eq g) a
  exact (P.mapDomain_comap_mapDomain_inclusion_comap g _).trans (congrArg _ h)

end PureDatum.SpecialPair

end TauCeti.Shimura
