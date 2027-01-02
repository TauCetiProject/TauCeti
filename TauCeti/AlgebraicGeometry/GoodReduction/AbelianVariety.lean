/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-!
# Good reduction of abelian varieties

Let `K` be a field that is an algebra over a commutative ring `R`; in the arithmetic application
`R` is a discrete valuation ring with fraction field `K`, or the local ring of a Dedekind scheme at
a closed point. An abelian variety `A` over `K` has **good reduction** over `R`
(`TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel`) when it extends to an abelian scheme
over `Spec R`: there is an abelian scheme `𝒜` over `Spec R`, that is, a group scheme whose structure
morphism is proper and smooth with geometrically connected fibres, together with an isomorphism
over `Spec K` between the base change `𝒜 ×_{Spec R} Spec K` and `A`. When `R` is a domain with
fraction field `K`, this base change is the generic fibre of `𝒜`.

Over a discrete valuation ring such an abelian scheme is the Néron model of `A`
(Bosch–Lütkebohmert–Raynaud, §1.2, Proposition 8), so this is the predicate that separates good
reduction from the degenerations measured by the special fibre of the Néron model. It is a
property of the abelian variety only up to isomorphism of the underlying schemes over `Spec K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel.of_iso`): the marking is not required to
respect the group laws. It can always be chosen to respect them
(`TauCeti.AlgebraicGeometry.AbelianVariety.hasGoodModel_iff_exists_baseChange_iso`), since by
rigidity an isomorphism of the underlying schemes is a homomorphism followed by a translation.

For elliptic curves, an integral Weierstrass equation whose discriminant is a unit gives such an
abelian scheme, the projective model of the equation over `Spec R`
(`WeierstrassCurve.hasGoodModel_toAbelianVariety`).

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel R A`: the abelian variety `A` over `K`
  extends to an abelian scheme over `Spec R`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.hasGoodModel_iff`: unbundled form of the predicate, as
  a smooth proper group object of `Over (Spec R)` with geometrically connected fibres whose base
  change to `Spec K` is isomorphic to `A`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel.of_iso` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.hasGoodModel_congr`: the predicate is invariant under
  isomorphisms of the underlying schemes over `Spec K`, in particular under isomorphisms of abelian
  varieties.
* `TauCeti.AlgebraicGeometry.AbelianVariety.hasGoodModel_iff_exists_baseChange_iso`: `A` has good
  reduction over `R` exactly when it is isomorphic, as an abelian variety, to the base change of an
  abelian scheme over `Spec R`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel.baseChange`: good reduction is stable under
  base change along a map from `R → K` to `O → L`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 8.
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968),
  492–517, §1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] (R : Type u) [CommRing R] [Algebra R K]

/-- **Good reduction of an abelian variety.** An abelian variety `A` over a field `K` has good
reduction over a ring `R` with `Algebra R K` when it extends to an abelian scheme over `Spec R`:
there is an abelian scheme `𝒜` over `Spec R` whose base change to `Spec K`, the pullback of `𝒜`
along `Spec K ⟶ Spec R`, is isomorphic over `Spec K` to `A`. When `R` is a domain with fraction
field `K`, this base change is the generic fibre of `𝒜`. -/
def HasGoodModel (A : AbelianVariety K) : Prop :=
  ∃ 𝒜 : AbelianScheme (Spec (.of R)),
    Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝒜.toOver ≅
      A.toOver)

/-- The defining property of good reduction: an abelian scheme over `Spec R` whose base change to
`Spec K` is isomorphic to `A`. -/
theorem hasGoodModel_def (A : AbelianVariety K) :
    A.HasGoodModel R ↔ ∃ 𝒜 : AbelianScheme (Spec (.of R)),
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝒜.toOver ≅
        A.toOver) :=
  Iff.rfl

/-- **Unbundled form of good reduction.** An abelian variety `A` over `K` has good reduction over
`R` exactly when there is an object `X` of `Over (Spec R)` whose structure morphism is smooth,
proper and has geometrically connected fibres, which carries a group-object structure, and whose
base change to `Spec K` is isomorphic to `A` over `Spec K`. -/
theorem hasGoodModel_iff (A : AbelianVariety K) :
    A.HasGoodModel R ↔ ∃ X : Over (Spec (.of R)),
      Smooth X.hom ∧ IsProper X.hom ∧ GeometricallyConnected X.hom ∧ Nonempty (GrpObj X) ∧
        Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X ≅
          A.toOver) := by
  refine ⟨fun ⟨𝒜, e⟩ ↦ ⟨𝒜.toOver, inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩, e⟩,
    fun ⟨X, hs, hp, hc, ⟨g⟩, e⟩ ↦ ⟨⟨X, g, hp, hs, hc⟩, e⟩⟩

variable {R}

/-- Good reduction is invariant under isomorphisms of the underlying schemes over `Spec K`; the
isomorphism need not respect the group laws. -/
theorem HasGoodModel.of_iso {A B : AbelianVariety K} (h : A.HasGoodModel R)
    (e : A.toOver ≅ B.toOver) : B.HasGoodModel R :=
  let ⟨𝒜, ⟨e'⟩⟩ := h
  ⟨𝒜, ⟨e' ≪≫ e⟩⟩

/-- Isomorphic abelian varieties have good reduction over `R` simultaneously. -/
theorem hasGoodModel_congr {A B : AbelianVariety K} (e : A ≅ B) :
    A.HasGoodModel R ↔ B.HasGoodModel R :=
  ⟨fun h ↦ h.of_iso (isoToOver e), fun h ↦ h.of_iso (isoToOver e).symm⟩

/-- **The good model can be chosen compatibly with the group laws.** An abelian variety `A` over `K`
has good reduction over `R` exactly when it is isomorphic, as a group scheme, to the base change of
an abelian scheme over `Spec R`. -/
theorem hasGoodModel_iff_exists_baseChange_iso {A : AbelianVariety K} :
    A.HasGoodModel R ↔ ∃ 𝒜 : AbelianScheme (Spec (.of R)),
      Nonempty (𝒜.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅
        AbelianScheme.ofAbelianVariety A) := by
  -- the underlying objects over `Spec K` are the ones in the definition of good reduction, by
  -- `AbelianScheme.baseChange_toOver` and `AbelianScheme.ofAbelianVariety_toOver`, which hold by
  -- definition
  refine ⟨fun ⟨𝒜, ⟨e⟩⟩ ↦ ⟨𝒜, ?_⟩, fun ⟨𝒜, ⟨e⟩⟩ ↦ ⟨𝒜, ⟨AbelianScheme.toOverFunctor.mapIso e⟩⟩⟩
  let B := 𝒜.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let C := AbelianScheme.ofAbelianVariety A
  let i : C.toOver ≅ B.toOver := e.symm
  -- `i` need not respect the group laws, but its translate `g` that preserves the unit does;
  -- the structure morphism of `C` is that of `A`, again by `AbelianScheme.ofAbelianVariety_toOver`
  obtain ⟨g, ⟨_, hg⟩, -⟩ := existsUnique_isMonHom_comp_leftTranslation_hom_eq_of_flat
    (fun V ↦ A.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) i.hom
  have : IsIso g := by
    rw [(Iso.eq_comp_inv _).2 hg]
    infer_instance
  have : IsMonHom (asIso g).hom := by rwa [asIso_hom]
  exact ⟨(AbelianScheme.isoMk (asIso g)).symm⟩

/-- **Good reduction is stable under base change.** Let `A` be an abelian variety over `K` with good
reduction over `R`. Let `L` be an extension of `K` and `O` a commutative `R`-algebra mapping to `L`
over `R`. Then the base change of `A` to `L` has good reduction over `O`. -/
theorem HasGoodModel.baseChange {A : AbelianVariety K} (h : A.HasGoodModel R) (O L : Type u)
    [CommRing O] [Field L] [Algebra R O] [Algebra K L] [Algebra O L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R O L] : (A.baseChange L).HasGoodModel O := by
  obtain ⟨𝒜, ⟨e⟩⟩ := h
  let s := Spec.map (CommRingCat.ofHom (algebraMap R O))
  let t := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hcomm : Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ s =
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  -- `toOverFunctor` sends an iterated base change of `𝒜` to the iterated pullback of `𝒜.toOver`, by
  -- definition (`AbelianScheme.toOverFunctor_obj`, `AbelianScheme.baseChange_toOver`), so its value
  -- on the comparison of base changes composes with the pullback of the marking `e` along `t`
  exact ⟨𝒜.baseChange s, ⟨AbelianScheme.toOverFunctor.mapIso
    (𝒜.baseChangeCompIsoOfEq _ hcomm ≪≫ (𝒜.baseChangeCompIsoOfEq t rfl).symm) ≪≫
      (Over.pullback t).mapIso e ≪≫ eqToIso (A.baseChange_toOver L).symm⟩⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
