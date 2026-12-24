/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedAtPrime.Completion
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.HomEquiv
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# The canonical morphism from a formal spectrum to the spectrum

Let `A` be an adic ring with ideal of definition `I`. The identity of `A`, regarded as a ring
homomorphism `A → Γ(Spf A, 𝒪)`, corresponds to a morphism of formal schemes
`i : Spf A ⟶ Spec A` (`TauCeti.FormalScheme.ofSpfToSpec`). For noetherian `A` it exhibits `Spf A`
as the formal completion of `Spec A` along the closed subset `V(I)`. This file constructs `i` and
computes it:

* on points it is the inclusion of the open primes into all primes, a closed embedding with image
  `V(I)`, and the preimage of the basic open `D(f)` of `Spec A` is the basic open `D(f)` of `Spf A`;
* on global sections it is the identity of `A`;
* on the stalks at an open prime `𝔭` it is the canonical map `A_𝔭 → 𝒪_{Spf A, 𝔭}`
  (`TauCeti.FormalScheme.Spf.localizationToStalk`), which is bijective modulo every power of `I`,
  and flat for noetherian `A`. So `i` is then a flat morphism of ringed spaces.

The inverse image along `i` turns quasi-coherent modules on `Spec A` into modules on `Spf A`.

## Main definitions and results

* `TauCeti.FormalScheme.ofSpfToSpec A`: the canonical morphism `Spf A ⟶ Spec A`.
* `TauCeti.FormalScheme.ofSpfToSpec_base_apply`, `TauCeti.FormalScheme.range_ofSpfToSpec`,
  `TauCeti.FormalScheme.isClosedEmbedding_ofSpfToSpec`,
  `TauCeti.FormalScheme.opensMap_ofSpfToSpec_basicOpen`: its effect on points and basic opens.
* `TauCeti.FormalScheme.ofSpfToSpec_c_app_top`: its effect on global sections.
* `TauCeti.FormalScheme.ofSpfMap_comp_ofSpfToSpec`: it is natural in `A`.
* `TauCeti.FormalScheme.stalkMap_ofSpfToSpec_toStalk`,
  `TauCeti.FormalScheme.flat_stalkMap_ofSpfToSpec`,
  `TauCeti.FormalScheme.quotientMap_stalkMap_ofSpfToSpec_bijective`: its stalk maps.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.8.4–10.8.9
  (the completion of a scheme along a closed subset) and 10.10.1.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The canonical morphism `Spf A ⟶ Spec A` of formal schemes, for an adic ring `A`. It is the
morphism of locally ringed spaces into the affine scheme `Spec A` that corresponds to the
identification of `A` with the global functions of `Spf A`
(`TauCeti.FormalScheme.Spf.topSectionsIso`). -/
noncomputable def ofSpfToSpec : ofSpf A ⟶ (Spec (.of A)).toFormalScheme :=
  InducedCategory.homMk
    ((Spf A).toΓSpec ≫ Spec.toLocallyRingedSpace.map (Spf.topSectionsIso A).inv.op)

variable {A}

/-- On points, `Spf A ⟶ Spec A` is the inclusion of the open primes into all primes. -/
@[simp]
theorem ofSpfToSpec_base_apply (p : Spf.carrier A) :
    (ofSpfToSpec A).hom.base p = (p : PrimeSpectrum A) := by
  -- The global functions of `Spf A` are the value of `LocallyRingedSpace.Γ` at `Spf A`.
  let i : CommRingCat.of A ⟶ LocallyRingedSpace.Γ.obj (op (Spf A)) := (Spf.topSectionsIso A).inv
  refine ((Spf A).toΓSpec_comp_locallyRingedSpaceMap_base_apply i p).trans
    (PrimeSpectrum.ext (Ideal.ext fun a ↦ not_iff_not.mp ?_))
  -- `a` avoids the image of `p` exactly when `p` lies in the basic open of the global function `a`
  have h := Set.ext_iff.mp ((Spf A).toΓSpec_preimage_basicOpen_eq (i a)) p
  -- `basicOpen_topSectionsIso_inv` is stated for the underlying ringed space of `Spf A`, which is
  -- `(Spf A).toRingedSpace` only after unfolding, so its left-hand side is restated here
  rw [show (Spf A).toRingedSpace.basicOpen (i a) = _ from Spf.basicOpen_topSectionsIso_inv a] at h
  exact h.trans Spf.mem_basicOpen

/-- The image of `Spf A ⟶ Spec A` is the closed subset `V(I)`, for an ideal of definition `I`. -/
theorem range_ofSpfToSpec {I : Ideal A} (hI : IsAdic I) :
    Set.range (ofSpfToSpec A).hom.base = PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [← Spf.carrier_eq_zeroLocus hI, ← Subtype.range_coe (s := Spf.carrier A)]
  exact congrArg Set.range (funext ofSpfToSpec_base_apply)

/-- The continuous map of `Spf A ⟶ Spec A` is a closed embedding. -/
theorem isClosedEmbedding_ofSpfToSpec :
    Topology.IsClosedEmbedding (ofSpfToSpec A).hom.base := by
  have h : ⇑(ofSpfToSpec A).hom.base = (Subtype.val : Spf.carrier A → PrimeSpectrum A) :=
    funext ofSpfToSpec_base_apply
  rw [h]
  exact (Spf.isClosed_carrier (IsAdicRing.ideal_spec A).2.1).isClosedEmbedding_subtypeVal

/-- The preimage in `Spf A` of the basic open `D(f)` of `Spec A` is the basic open `D(f)` of
`Spf A`. -/
@[simp]
theorem opensMap_ofSpfToSpec_basicOpen (f : A) :
    (Opens.map (ofSpfToSpec A).hom.base).obj (PrimeSpectrum.basicOpen f) = Spf.basicOpen f := by
  ext p
  exact (congrArg (· ∈ PrimeSpectrum.basicOpen f) (ofSpfToSpec_base_apply p)).to_iff.trans
    Spf.mem_basicOpen.symm

/-- On global sections, `Spf A ⟶ Spec A` is the identity of `A`, under the identifications of `A`
with the global functions of `Spec A` and of `Spf A`. -/
-- This is not a `simp` lemma, since `simp` rewrites the preimage of `⊤` in the type of the
-- left-hand side.
theorem ofSpfToSpec_c_app_top (a : A) :
    (ofSpfToSpec A).hom.c.app (op ⊤) ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Spf.topSectionsIso A).inv a := by
  -- The global functions of `Spf A` are the value of `LocallyRingedSpace.Γ` at `Spf A`.
  let i : CommRingCat.of A ⟶ LocallyRingedSpace.Γ.obj (op (Spf A)) := (Spf.topSectionsIso A).inv
  -- By definition, `ofSpfToSpec A` is `(Spf A).toΓSpec ≫ Spec.locallyRingedSpaceMap i`, `Γ.map` of
  -- a morphism is its component at `⊤`, and `(ΓSpecIso _).inv` is `toSpecΓ`.
  exact ConcreteCategory.congr_hom ((Spf A).Γ_map_toΓSpec_comp i) a

/-- The canonical morphisms `Spf A ⟶ Spec A` are natural in the adic ring `A`. -/
@[reassoc]
theorem ofSpfMap_comp_ofSpfToSpec {B : Type u} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsAdicRing B] (φ : A →+* B) (hφ : Continuous φ) :
    ofSpfMap φ hφ ≫ ofSpfToSpec A =
      ofSpfToSpec B ≫ ofScheme.map (Spec.map (CommRingCat.ofHom φ)) := by
  -- a morphism into an affine scheme is determined by its effect on global sections
  refine InducedCategory.hom_ext (LocallyRingedSpace.hom_ext_of_toSpecΓ_comp_Γ_map_eq
    (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)))
  -- Both composites send `a` to the global function `φ a` of `Spf B`. Here `Γ.map` of a morphism is
  -- by definition its component at `⊤`, and `toSpecΓ` is `(ΓSpecIso _).inv`.
  have hs : Spf.sectionsHom (ofSpfMap φ hφ).hom = φ :=
    (congrArg _ (forgetToLocallyRingedSpace_map_ofSpfMap φ hφ)).trans (Spf.sectionsHom_map φ hφ)
  have h1 : (ofSpfMap φ hφ).hom.c.app (op ⊤) ((ofSpfToSpec A).hom.c.app (op ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv a)) = (Spf.topSectionsIso B).inv (φ a) := by
    have h := ConcreteCategory.congr_hom
      (Spf.topSectionsIso_inv_comp_c_app_top (ofSpfMap φ hφ).hom) a
    rw [hs] at h
    exact (congrArg _ (ofSpfToSpec_c_app_top a)).trans h
  have h2 : (ofSpfToSpec B).hom.c.app (op ⊤) ((Spec.map (CommRingCat.ofHom φ)).appTop
      ((Scheme.ΓSpecIso (.of A)).inv a)) = (Spf.topSectionsIso B).inv (φ a) :=
    (congrArg _ (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a).symm).trans
        (ofSpfToSpec_c_app_top (φ a))
  exact h1.trans h2.symm

section Stalk

variable (p : Spf.carrier A)

/-- The `A`-algebra structure `TauCeti.FormalScheme.Spf.stalkAlgebra` of the stalks of `Spf A`, for
`Spf A` as a formal scheme. Instance search does not unfold `ofSpf A` to `Spf A`. -/
noncomputable instance stalkAlgebraOfSpf : Algebra A ((ofSpf A).presheaf.stalk p) :=
  Spf.stalkAlgebra p

/-- The structure map `A → 𝒪_{Spf A, 𝔭}` factors through the canonical map
`A_𝔭 → 𝒪_{Spf A, 𝔭}`. This is `TauCeti.FormalScheme.Spf.algebraMap_stalk` for `Spf A` as a formal
scheme. -/
@[simp]
theorem algebraMap_stalk_ofSpf (a : A) : algebraMap A ((ofSpf A).presheaf.stalk p) a =
    Spf.localizationToStalk p (algebraMap A _ a) :=
  Spf.algebraMap_stalk p a

/-- The stalk map of `Spf A ⟶ Spec A` at an open prime `𝔭` sends the germ of `a ∈ A` to the image
of `a` under the canonical map `A_𝔭 → 𝒪_{Spf A, 𝔭}`. Since the stalk of `Spec A` is a localisation
of `A`, this determines the stalk map. -/
@[simp]
theorem stalkMap_ofSpfToSpec_toStalk (a : A) :
    (ofSpfToSpec A).hom.stalkMap p (StructureSheaf.toStalk A ((ofSpfToSpec A).hom.base p) a) =
      Spf.localizationToStalk p (algebraMap A _ a) := by
  let f : Spf.BasicNeighbourhood p :=
    ⟨1, by simpa using (Ideal.ne_top_iff_one _).mp (p : PrimeSpectrum A).isPrime.ne_top⟩
  rw [Spf.localizationToStalk_algebraMap p f]
  have h := ConcreteCategory.congr_hom (Spf.algebraMap_comp_basicOpenSectionsIso_inv f.elem) a
  refine Eq.trans ?_ (congrArg ((Spf A).presheaf.germ (Spf.basicOpen f.elem) p
    (Spf.mem_basicOpen.mpr f.notMem)) h.symm)
  refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply (Spf A).presheaf _ p _ _).symm
  -- as in `ofSpfToSpec_c_app_top`; moreover `Γgerm` is by definition the germ of a section over `⊤`
  exact (LocallyRingedSpace.stalkMap_toStalk_apply (R := .of A) (ofSpfToSpec A).hom p a).trans
    (congrArg ((Spf A).presheaf.germ ⊤ p trivial) (ofSpfToSpec_c_app_top a))

/-- The stalk map of `Spf A ⟶ Spec A` at `𝔭` is `A_𝔭 → 𝒪_{Spf A, 𝔭}`, after the identification of
the stalk of `Spec A` at `𝔭` with `A_𝔭`. -/
private theorem exists_stalkMap_ofSpfToSpec_eq :
    ∃ e : (Spec.structureSheaf A).presheaf.stalk ((ofSpfToSpec A).hom.base p) ≃+*
        Localization.AtPrime (p : PrimeSpectrum A).asIdeal,
      (∀ a, e (StructureSheaf.toStalk A ((ofSpfToSpec A).hom.base p) a) = algebraMap A _ a) ∧
        ((ofSpfToSpec A).hom.stalkMap p).hom =
          (Spf.localizationToStalk p).comp e.toRingHom := by
  let S := (Spec.structureSheaf A).presheaf.stalk ((ofSpfToSpec A).hom.base p)
  let : Algebra A S := StructureSheaf.stalkAlgebra A ((ofSpfToSpec A).hom.base p)
  have hS : IsLocalization.AtPrime S (p : PrimeSpectrum A).asIdeal := by
    rw [← ofSpfToSpec_base_apply p]
    exact StructureSheaf.IsLocalization.to_stalk A ((ofSpfToSpec A).hom.base p)
  let e : S ≃ₐ[A] Localization.AtPrime (p : PrimeSpectrum A).asIdeal :=
    IsLocalization.algEquiv (p : PrimeSpectrum A).asIdeal.primeCompl _ _
  refine ⟨e.toRingEquiv, e.commutes, IsLocalization.ringHom_ext (R := A) (S := S)
    (p : PrimeSpectrum A).asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)⟩
  exact (stalkMap_ofSpfToSpec_toStalk p a).trans
    (congrArg (Spf.localizationToStalk p) (e.commutes a).symm)

/-- For a noetherian adic ring `A`, the morphism `Spf A ⟶ Spec A` is flat: its stalk maps are the
flat maps `A_𝔭 → 𝒪_{Spf A, 𝔭}`. -/
theorem flat_stalkMap_ofSpfToSpec [IsNoetherianRing A] :
    ((ofSpfToSpec A).hom.stalkMap p).hom.Flat := by
  obtain ⟨e, -, h⟩ := exists_stalkMap_ofSpfToSpec_eq p
  rw [h]
  exact (RingHom.Flat.of_bijective e.bijective).comp (Spf.flat_localizationToStalk p)

/-- The stalk maps of `Spf A ⟶ Spec A` are bijective modulo every ideal `K` of the stalk of `Spec A`
containing a power of the ideal of definition `I`. -/
theorem quotientMap_stalkMap_ofSpfToSpec_bijective
    {K : Ideal ((Spec.structureSheaf A).presheaf.stalk ((ofSpfToSpec A).hom.base p))} {n : ℕ}
    (hK : (IsAdicRing.ideal A).map
      (StructureSheaf.toStalk A ((ofSpfToSpec A).hom.base p)).hom ^ n ≤ K) :
    letI φ : (Spec.structureSheaf A).presheaf.stalk ((ofSpfToSpec A).hom.base p) →+*
      (Spf A).presheaf.stalk p := ((ofSpfToSpec A).hom.stalkMap p).hom
    Function.Bijective (Ideal.quotientMap (K.map φ) φ Ideal.le_comap_map) := by
  let φ : (Spec.structureSheaf A).presheaf.stalk ((ofSpfToSpec A).hom.base p) →+*
    (Spf A).presheaf.stalk p := ((ofSpfToSpec A).hom.stalkMap p).hom
  obtain ⟨e, he, h⟩ := exists_stalkMap_ofSpfToSpec_eq p
  have h : φ = (Spf.localizationToStalk p).comp e.toRingHom := h
  have hI : ((IsAdicRing.ideal A).map
      (StructureSheaf.toStalk A ((ofSpfToSpec A).hom.base p)).hom).map e.toRingHom =
        (IsAdicRing.ideal A).map (algebraMap A _) :=
    (Ideal.map_map _ _).trans (congrArg (Ideal.map · _) (RingHom.ext he))
  have hK' : (IsAdicRing.ideal A).map (algebraMap A _) ^ n ≤ K.map e.toRingHom :=
    ((Ideal.map_pow _ _ n).trans (congrArg (· ^ n) hI)).ge.trans (Ideal.map_mono hK)
  have hb := Spf.quotientMap_localizationToStalk_bijective p hK'
  -- `φ` modulo `K` is the identification `e` modulo `K`, followed by the bijection `hb`
  exact Ideal.quotientMap_bijective_congr h.symm
    (Ideal.quotientMap_comp_bijective hb (Ideal.quotientEquiv K _ e rfl).bijective)

end Stalk

end TauCeti.FormalScheme
