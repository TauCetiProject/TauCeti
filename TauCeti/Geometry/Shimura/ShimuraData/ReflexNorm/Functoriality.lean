/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.SpecialPair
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

For a special pair `(T, h)` of a pure Shimura datum `(G, X)`, the composite of the reflex norm with
the inclusion `T → G` is a homomorphism `r_h : Res_{E/ℚ} 𝔾ₘ → G` over `ℚ`. It is determined by its
restriction `μ_h` to one factor over `ℂ`, also if `G` is not commutative. Hence `r_h` depends only
on `h` and not on `T`. If a morphism `g : (G, X) → (G', X')` sends `h` to `h'`, and `(T', h')` is
any special pair over `h'`, then `g ∘ r_h = r_{h'} ∘ N_{E/E'}`. The torus `T'` need not contain
`g(T)`.

The statements take the inclusion `E' ⊆ E` as an algebra structure of `E` over `E'` that is
compatible with the inclusions in `ℂ`. The inclusion of intermediate fields provides one. For a
homomorphism of tori, and for the image of a special pair, it is given by
`TauCeti.Shimura.PureDatum.Hom.reflexField_le`. For special pairs over `h` and `h' = g ∘ h` it is
given by `TauCeti.Shimura.PureDatum.SpecialPair.reflexField_le_of_mapPoint_eq`.

## Main results

* `TauCeti.Shimura.reflexNorm_comp`: `f ∘ r_h = r_{h'} ∘ N_{E/E'}` over `ℚ`.
* `TauCeti.Shimura.mapDomain_rationalReflexNorm`, `TauCeti.Shimura.mapDomain_idelicReflexNorm` and
  `TauCeti.Shimura.mapDomain_finiteIdelicReflexNorm`: the same identity on `Eˣ`, on ideles and on
  finite ideles.
* `TauCeti.Shimura.PureDatum.SpecialPair.reflexNorm_comp_mapTorus`: the identity for the image of a
  special pair.
* `TauCeti.Shimura.PureDatum.SpecialPair.reflexNorm_comp_mkQuotient_comp`: the identity
  `g ∘ r_h = r_{h'} ∘ N_{E/E'}` for special pairs over `h` and `h' = g ∘ h`.
* `TauCeti.Shimura.PureDatum.SpecialPair.mapDomain_idelicReflexNorm` and
  `TauCeti.Shimura.PureDatum.SpecialPair.mapFiniteAdelicPoints_finiteIdelicReflexNorm`: the same
  identity in the adelic and in the finite adelic points of the ambient groups.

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
  have hE : (E).val.domRestrict E' = (E').val :=
    AlgHom.ext fun x ↦ (IsScalarTower.algebraMap_apply E' E ℂ x).symm
  -- the norm of `μ_{h'}` from `E` is `N_{E/E'}` followed by its norm from `E'`
  have hnorm := multiplicativeGroupNorm_comp_cocharacterNorm (B := E') (H := T'.obj.obj) (E).val
    (PureDatum.cocharacter (PureDatum.ofTorus.point T' h')).hom fun σ hσ ↦
      PureDatum.scalarConjCocharacter_hom_cocharacter_ofTorus_eq_self_of_smul_val_eq T' h' σ
        (hE ▸ hσ)
  simp only [hE] at hnorm
  rw [reflexNorm_eq_cocharacterNorm, reflexNorm_eq_cocharacterNorm]
  refine ((cocharacterNorm_comp (H := T.obj.obj) (E).val _ _ f.hom).trans ?_).trans hnorm.symm
  -- `f ∘ μ_h = μ_{h'}`; the map underlying `baseChangeMap f` is `id ⊗ f`
  congr 1
  exact congrArg CommHopfAlgCat.Hom.hom (PureDatum.cocharacter_ofTorus_point_eq_comp f hf).symm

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
  rw [finiteIdelicReflexNorm_apply,
    AdelicPoints.mapDomain_finiteAdelicPointsExtensionContinuousMulEquiv_symm,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, reflexNorm_comp f hf,
    ← finiteIdelePointsHom_apply, finiteIdelePointsHom_multiplicativeGroupNorm_comp,
    finiteIdelePointsHom_apply, finiteIdelicReflexNorm_apply]

end Torus

/-! ### Special pairs -/

namespace PureDatum.SpecialPair

variable {D D' : PureDatum}

section Image

variable (P : D.SpecialPair) (g : D ⟶ D')
  [Algebra (P.map g).datum.reflexField P.datum.reflexField]
  [IsScalarTower (P.map g).datum.reflexField P.datum.reflexField ℂ]

-- `SpecialPair.baseChangeMap_mapTorus_comap_comp_lift` is stated with the map of the base change
-- functor, which is `baseChangeMap` by definition (`CommHopfAlgCat.baseChangeFunctor_map`).

/-- **The reflex norm of the image of a special pair.** Let `P = (T, h)` be a special pair of
`(G, X)` and `g : (G, X) → (G', X')` a morphism. The reflex norm of `P` followed by `T → g(T)` is
the norm of the reflex field of `P` over that of the image pair, followed by the reflex norm of the
image pair. -/
theorem reflexNorm_comp_mapTorus :
    P.reflexNorm.comp (P.mapTorus g).comap.hom =
      (multiplicativeGroupNorm ℚ (P.map g).datum.reflexField P.datum.reflexField).comp
        (P.map g).reflexNorm := by
  have h := Shimura.reflexNorm_comp (T := P.torus) (T' := (P.map g).torus) (h := P.lift)
    (h' := (P.map g).lift) (P.mapTorus g).comap (P.baseChangeMap_mapTorus_comap_comp_lift g)
  exact h

end Image

section AmbientGroup

/-- The homomorphism `r_h : Res_{E/ℚ} 𝔾ₘ → G` of a special pair `(T, h)` of `(G, X)` restricts to
the cocharacter `μ_h` of `G_ℂ` along the cocharacter of `Res_{E/ℚ} 𝔾ₘ` over `ℂ` attached to the
inclusion `E ⊆ ℂ`. -/
theorem multiplicativeGroupCocharacter_comp_map_reflexNorm_comp_mkQuotient (P : D.SpecialPair) :
    (multiplicativeGroupCocharacter (P.datum.reflexField).val).comp
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
        (P.reflexNorm.comp (CommHopfAlgCat.mkQuotient D.G.obj.obj P.ideal).hom)) =
      (cocharacter P.point).hom := by
  have h := P.cocharacter_point
  rw [inclusion_comap] at h
  rw [TauCeti.Bialgebra.TensorProduct.map_id_comp, ← BialgHom.comp_assoc,
    multiplicativeGroupCocharacter_comp_map_reflexNorm]
  -- The coordinate algebra of the datum of `P` reduces to that of its torus (`ofTorus_G`).
  exact (congrArg CommHopfAlgCat.Hom.hom h).symm

variable {P : D.SpecialPair} {Q : D'.SpecialPair}
  [Algebra Q.datum.reflexField P.datum.reflexField]
  [IsScalarTower Q.datum.reflexField P.datum.reflexField ℂ]

/-- **The reflex norm in the ambient group depends only on the point.** Let `g : (G, X) → (G', X')`
be a morphism of pure Shimura data that sends the point `h` of a special pair `P` to the point `h'`
of a special pair `Q`. Then `g ∘ r_h = r_{h'} ∘ N_{E/E'}` as homomorphisms `Res_{E/ℚ} 𝔾ₘ → G'` over
`ℚ`, where `E' ⊆ E` are the reflex fields of `Q` and `P`. -/
theorem reflexNorm_comp_mkQuotient_comp (g : D ⟶ D') (hg : g.mapPoint P.point = Q.point) :
    (P.reflexNorm.comp (CommHopfAlgCat.mkQuotient D.G.obj.obj P.ideal).hom).comp g.comap.hom =
      (multiplicativeGroupNorm ℚ Q.datum.reflexField P.datum.reflexField).comp
        (Q.reflexNorm.comp (CommHopfAlgCat.mkQuotient D'.G.obj.obj Q.ideal).hom) := by
  have hE : (P.datum.reflexField).val.domRestrict Q.datum.reflexField =
      (Q.datum.reflexField).val := AlgHom.ext fun x ↦
    (IsScalarTower.algebraMap_apply Q.datum.reflexField P.datum.reflexField ℂ x).symm
  -- both sides are determined by their restriction along the cocharacter of the inclusion `E ⊆ ℂ`
  refine bialgHom_ext_multiplicativeGroupCocharacter_comp_map_of_isPretransitive
    (P.datum.reflexField).val ?_
  rw [TauCeti.Bialgebra.TensorProduct.map_id_comp, ← BialgHom.comp_assoc,
    multiplicativeGroupCocharacter_comp_map_reflexNorm_comp_mkQuotient,
    TauCeti.Bialgebra.TensorProduct.map_id_comp, ← BialgHom.comp_assoc,
    multiplicativeGroupCocharacter_comp_map_multiplicativeGroupNorm, hE,
    multiplicativeGroupCocharacter_comp_map_reflexNorm_comp_mkQuotient, ← hg,
    cocharacter_mapPoint, CommHopfAlgCat.hom_comp, hom_baseChangeMap]

/-- **Functoriality of the reflex norm of special pairs, on ideles.** Let `g : (G, X) → (G', X')`
send the point of a special pair `P` to the point of a special pair `Q`. For an idele `a` of the
reflex field of `P`, the image under `g` of `r_P(a) ∈ G(𝔸)` is the element `r_Q(N(a))` of `G'(𝔸)`,
where `N` is the idele norm to the reflex field of `Q`. -/
theorem mapDomain_idelicReflexNorm (g : D ⟶ D') (hg : g.mapPoint P.point = Q.point)
    (a : IdeleGroup (𝓞 P.datum.reflexField) P.datum.reflexField) :
    BialgHom.mapDomain g.comap.hom
        (BialgHom.mapDomain P.inclusion.comap.hom (idelicReflexNorm P.torus P.lift a)) =
      BialgHom.mapDomain Q.inclusion.comap.hom (idelicReflexNorm Q.torus Q.lift
        (ideleNormMap Q.datum.reflexField P.datum.reflexField a)) := by
  have h := congrArg (fun r ↦ idelePointsHom r a) (reflexNorm_comp_mkQuotient_comp g hg)
  rw [idelePointsHom_multiplicativeGroupNorm_comp] at h
  simp only [idelePointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply] at h
  rw [← idelicReflexNorm_apply (T := P.torus) (h := P.lift),
    ← idelicReflexNorm_apply (T := Q.torus) (h := Q.lift)] at h
  rw [inclusion_comap, inclusion_comap]
  -- The coordinate algebras of the data of `P` and `Q` reduce to those of their tori (`ofTorus_G`).
  exact h

/-- **Functoriality of the reflex norm of special pairs, on finite ideles.** Let
`g : (G, X) → (G', X')` send the point of a special pair `P` to the point of a special pair `Q`. For
a finite idele `a` of the reflex field of `P`, the image under `g` of `r_P(a) ∈ G(𝔸_f)` is the
element `r_Q(N(a))` of `G'(𝔸_f)`, where `N` is the norm to the reflex field of `Q`. -/
theorem mapFiniteAdelicPoints_finiteIdelicReflexNorm (g : D ⟶ D')
    (hg : g.mapPoint P.point = Q.point)
    (a : (FiniteAdeleRing (𝓞 P.datum.reflexField) P.datum.reflexField)ˣ) :
    g.mapFiniteAdelicPoints
        (P.inclusion.mapFiniteAdelicPoints (finiteIdelicReflexNorm P.torus P.lift a)) =
      Q.inclusion.mapFiniteAdelicPoints (finiteIdelicReflexNorm Q.torus Q.lift
        (Units.map (finiteAdeleNorm Q.datum.reflexField P.datum.reflexField) a)) := by
  have h := congrArg (fun r ↦ (AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ _
    (𝓞 ℚ)).symm (finiteIdelePointsHom r a)) (reflexNorm_comp_mkQuotient_comp g hg)
  rw [finiteIdelePointsHom_multiplicativeGroupNorm_comp] at h
  simp only [finiteIdelePointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← AdelicPoints.mapDomain_finiteAdelicPointsExtensionContinuousMulEquiv_symm
      (CommHopfAlgCat.Hom.hom _)] at h
  rw [← finiteIdelicReflexNorm_apply (T := P.torus) (h := P.lift),
    ← finiteIdelicReflexNorm_apply (T := Q.torus) (h := Q.lift)] at h
  rw [Hom.mapFiniteAdelicPoints_apply, Hom.mapFiniteAdelicPoints_apply,
    Hom.mapFiniteAdelicPoints_apply, inclusion_comap, inclusion_comap]
  -- The coordinate algebras of the data of `P` and `Q` reduce to those of their tori (`ofTorus_G`).
  exact h

end AmbientGroup

end PureDatum.SpecialPair

end TauCeti.Shimura
