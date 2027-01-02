/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.TopCoinvariants.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.Coinvariants.Restriction

/-!
# Functoriality of the top homology of the complex of frames

A homomorphism `f : R →+* S` of commutative rings sends unimodular frames of `Rⁿ` to unimodular
frames of `Sⁿ`, and tuples in general position to tuples in general position, by applying `f` to the
entries. So it induces a map of the complexes of frames, a map
`TauCeti.topFrameHomologyMap k f n` of their homology in degree `n`, equivariant along
`GL_n(R) → GL_n(S)`, and a map `TauCeti.topFrameCoinvariantsMap k f n` of the coinvariants, which
for `k = ℤ` is the map `Sₙ(R) → Sₙ(S)` of Suslin's groups. The last one sends `⟨a₁, …, aₙ⟩` to
`⟨f a₁, …, f aₙ⟩`.

## Main definitions

* `TauCeti.topFrameHomologyMap k f n`: the map on the top homology of the complexes of frames.
* `TauCeti.topFrameCoinvariantsMap k f n`: the map on its coinvariants.

## Main results

* `TauCeti.topFrameHomologyMap_comp_topFrameHomologyι`: on cycles the map on the top homology
  applies `f` to the entries; `TauCeti.topFrameHomologyι_topFrameHomologyMap` is the form for
  elements.
* `TauCeti.topFrameHomologyMap_topFrameBoundary_single`: the value of the map on the top homology on
  the class of a tuple in general position.
* `TauCeti.topFrameCoinvariantsMap_H0Iso_hom`: the map on the coinvariants is the map on `H₀`.
* `TauCeti.topFrameCoinvariantsMap_topFrameClass`: the value on the classes `⟨a₁, …, aₙ⟩`.
* `TauCeti.topFrameHomologyMap_id_hom_apply`, `TauCeti.topFrameHomologyMap_comp_hom_apply`,
  `TauCeti.topFrameCoinvariantsMap_id`, `TauCeti.topFrameCoinvariantsMap_comp`: functoriality.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix

namespace TauCeti

universe u w

section HomologyMap

variable (k : Type w) [Ring k] {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)

/-- The map on the top homology of the complexes of frames induced by a ring homomorphism
`f : R →+* S`, which applies `f` to the entries of the frames. It is equivariant along
`GL_n(R) → GL_n(S)`. -/
def topFrameHomologyMap : topFrameHomology k R n ⟶
    Rep.res (GeneralLinearGroup.map f) (topFrameHomology k S n) :=
  HomologicalComplex.homologyMap ((frameSystem_mapsTo f).chainComplexMap k) n ≫
    ((Rep.resFunctor.{max w u} (k := k)
      (GeneralLinearGroup.map f)).mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app _

/-- The map on the top homology in terms of the chain map which applies `f` to the entries. -/
theorem topFrameHomologyMap_def : topFrameHomologyMap k f n =
    HomologicalComplex.homologyMap ((frameSystem_mapsTo f).chainComplexMap k) n ≫
      ((Rep.resFunctor.{max w u} (k := k)
        (GeneralLinearGroup.map f)).mapHomologicalComplexCompHomologyFunctorIso
          (.down ℕ) n).hom.app _ :=
  (rfl)

/-- The map on the top homology applies `f` to the entries of the cycles. -/
@[reassoc]
theorem topFrameHomologyMap_comp_topFrameHomologyι [Nontrivial R] [Nontrivial S] :
    topFrameHomologyMap k f n ≫
        (Rep.resFunctor (GeneralLinearGroup.map f)).map (topFrameHomologyι k S n) =
      topFrameHomologyι k R n ≫ ((generalPositionSystem_mapsTo f).map n).toRepRes := by
  let K := (frameSystem R (Fin n)).chainComplex k
  let L := (frameSystem S (Fin n)).chainComplex k
  let r := Rep.resFunctor.{max w u} (k := k) (GeneralLinearGroup.map (n := Fin n) f)
  let Φ := (frameSystem_mapsTo (m := Fin n) f).chainComplexMap k
  have h1 : K.homologyπ n ≫ topFrameHomologyMap k f n =
      HomologicalComplex.cyclesMap Φ n ≫ ((L.sc n).mapCyclesIso r).hom ≫ r.map (L.homologyπ n) := by
    rw [topFrameHomologyMap, HomologicalComplex.homologyπ_naturality_assoc]
    exact congrArg _
      (r.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app (.down ℕ) n L)
  have h2 : r.map (L.homologyπ n) ≫ r.map (topFrameHomologyι k S n) =
      r.map (L.iCycles n) ≫ r.map (((frameSystem S (Fin n)).chainComplexXIso k n).hom) ≫
        r.map (ColumnSystem.inclusionHom k
          (frameSystem_carrier_subset_generalPositionSystem_carrier (R := S) (m := Fin n)) n) := by
    rw [← Functor.map_comp, homologyπ_comp_topFrameHomologyι, Functor.map_comp, Functor.map_comp]
  have h3 : r.map ((frameSystem S (Fin n)).chainComplexXIso k n).inv ≫
      r.map ((frameSystem S (Fin n)).chainComplexXIso k n).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  -- applying `f` to the entries commutes with regarding frames as vectors in general position
  have h4 : ((frameSystem_mapsTo f).map n).toRepRes ≫ r.map (ColumnSystem.inclusionHom k
      (frameSystem_carrier_subset_generalPositionSystem_carrier (R := S) (m := Fin n)) n) =
        ColumnSystem.inclusionHom k
          (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n)) n ≫
            ((generalPositionSystem_mapsTo f).map n).toRepRes := by
    refine Rep.ofMulAction_hom_ext fun A ↦ ?_
    rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply, MulActionHom.coe_toRepRes_hom,
      MulActionHom.coe_toRepRes_hom, MonoidAlgebra.mapDomain_single,
      ColumnSystem.inclusionHom_hom_single, MonoidAlgebra.mapDomain_single]
    refine (Rep.resMap_hom_apply ..).trans <| (ColumnSystem.inclusionHom_hom_single ..).trans <|
      congrArg (MonoidAlgebra.single · 1) ?_
    exact Subtype.ext (by simp)
  rw [← cancel_epi (K.homologyπ n), reassoc_of% h1, h2, homologyπ_comp_topFrameHomologyι_assoc,
    ← h4, r.mapCyclesIso_hom_comp_map_iCycles_assoc (.down ℕ) n L,
    HomologicalComplex.cyclesMap_i_assoc, ColumnSystem.MapsTo.chainComplexMap_f]
  simp only [Category.assoc]
  rw [reassoc_of% h3]

/-- The cycle of the image of `x` under the map on the top homology is obtained from that of `x` by
applying `f` to the entries. -/
theorem topFrameHomologyι_topFrameHomologyMap [Nontrivial R] [Nontrivial S]
    (x : topFrameHomology k R n) :
    (topFrameHomologyι k S n).hom ((topFrameHomologyMap k f n).hom x) =
      ((generalPositionSystem_mapsTo f).map n).toRepRes.hom ((topFrameHomologyι k R n).hom x) := by
  have h := congr(($(topFrameHomologyMap_comp_topFrameHomologyι k f n)).hom x)
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply] at h
  exact (Rep.resMap_hom_apply ..).symm.trans h

/-- The map on the top homology sends the class of a tuple in general position to that of the tuple
obtained by applying `f` to the entries. -/
@[simp]
theorem topFrameHomologyMap_topFrameBoundary_single
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) (r : k) :
    (topFrameHomologyMap k f n).hom ((topFrameBoundary k R n).hom (MonoidAlgebra.single A r)) =
      (topFrameBoundary k S n).hom
        (MonoidAlgebra.single ((generalPositionSystem_mapsTo f).map (n + 1) A) r) := by
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim (α := topFrameHomology k S n) _ _
  have := f.domain_nontrivial
  refine (Rep.mono_iff_injective (topFrameHomologyι k S n)).1 inferInstance ?_
  rw [topFrameHomologyι_topFrameHomologyMap, topFrameHomologyι_topFrameBoundary_single,
    topFrameHomologyι_topFrameBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, MulActionHom.coe_toRepRes_hom, MonoidAlgebra.mapDomain_single,
    ColumnSystem.MapsTo.face_map]

/-- The identity of `R` induces the identity on the top homology. -/
@[simp]
theorem topFrameHomologyMap_id_hom_apply (x : topFrameHomology k R n) :
    (topFrameHomologyMap k (RingHom.id R) n).hom x = x := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim (α := topFrameHomology k R n) _ _
  refine (Rep.mono_iff_injective (topFrameHomologyι k R n)).1 inferInstance ?_
  rw [topFrameHomologyι_topFrameHomologyMap, MulActionHom.coe_toRepRes_hom,
    ColumnSystem.MapsTo.map_id, MonoidAlgebra.mapDomain_id]

/-- The maps on the top homology are compatible with composition. -/
theorem topFrameHomologyMap_comp_hom_apply {T : Type u} [CommRing T] (g : S →+* T)
    (x : topFrameHomology k R n) :
    (topFrameHomologyMap k (g.comp f) n).hom x =
      (topFrameHomologyMap k g n).hom ((topFrameHomologyMap k f n).hom x) := by
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim (α := topFrameHomology k T n) _ _
  have := g.domain_nontrivial
  have := f.domain_nontrivial
  refine (Rep.mono_iff_injective (topFrameHomologyι k T n)).1 inferInstance ?_
  rw [topFrameHomologyι_topFrameHomologyMap, topFrameHomologyι_topFrameHomologyMap,
    topFrameHomologyι_topFrameHomologyMap, MulActionHom.coe_toRepRes_hom,
    MulActionHom.coe_toRepRes_hom, MulActionHom.coe_toRepRes_hom, MonoidAlgebra.mapDomain_mapDomain,
    (generalPositionSystem_mapsTo f).map_comp (generalPositionSystem_mapsTo g)]

end HomologyMap

section CoinvariantsMap

variable (k : Type w) [CommRing k] {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  (f : R →+* S) (n : ℕ)

/-- The map on the coinvariants `Sₙ(R) → Sₙ(S)` of the top homology of the complexes of frames
induced by a ring homomorphism `f : R →+* S`. -/
def topFrameCoinvariantsMap : topFrameCoinvariants k R n →ₗ[k] topFrameCoinvariants k S n :=
  Representation.Coinvariants.compMap (topFrameHomology k S n).ρ (GeneralLinearGroup.map f) rfl ∘ₗ
    Representation.Coinvariants.map _ _ (topFrameHomologyMap k f n).hom

/-- The map on the coinvariants sends the class of `x` to that of the image of `x`. -/
@[simp]
theorem topFrameCoinvariantsMap_mk (x : topFrameHomology k R n) :
    topFrameCoinvariantsMap k f n (Representation.Coinvariants.mk _ x) =
      Representation.Coinvariants.mk _ ((topFrameHomologyMap k f n).hom x) := by
  rw [topFrameCoinvariantsMap, LinearMap.comp_apply, Representation.Coinvariants.map_mk]
  exact Representation.Coinvariants.compMap_mk _ _ _ _

open groupHomology in
/-- The maps on `Sₙ` and on `H₀(GL_n, -)` induced by `f` correspond to each other. -/
theorem topFrameCoinvariantsMap_H0Iso_hom (k : Type u) [CommRing k]
    (x : H0 (topFrameHomology k R n)) :
    topFrameCoinvariantsMap k f n ((H0Iso (topFrameHomology k R n)).hom x) =
      (H0Iso (topFrameHomology k S n)).hom
        (map (GeneralLinearGroup.map f) (topFrameHomologyMap k f n) 0 x) := by
  induction x using H0_induction_on with | h x => ?_
  rw [H0π_comp_map_apply, H0π_comp_H0Iso_hom_apply, H0π_comp_H0Iso_hom_apply]
  exact topFrameCoinvariantsMap_mk k f n x

/-- The map on the coinvariants sends `⟨a₁, …, aₙ⟩` to `⟨f a₁, …, f aₙ⟩`. -/
@[simp]
theorem topFrameCoinvariantsMap_topFrameClass (a : Fin n → Rˣ) :
    topFrameCoinvariantsMap k f n (topFrameClass k a) =
      topFrameClass k fun i ↦ Units.map (f : R →* S) (a i) := by
  have hA : (generalPositionSystem_mapsTo f).map (n + 1) (standardGeneralPosition a) =
      standardGeneralPosition fun i ↦ Units.map (f : R →* S) (a i) := Subtype.ext <| by
    ext i j
    rw [ColumnSystem.MapsTo.coe_map_apply, coe_standardGeneralPosition,
      coe_standardGeneralPosition, map_apply]
    induction j using Fin.lastCases <;> simp [Matrix.one_apply, apply_ite f]
  have h {Q : Type u} [CommRing Q] (b : Fin n → Qˣ) : topFrameClass k b =
      Representation.Coinvariants.mk (topFrameHomology k Q n).ρ
        ((topFrameBoundary k Q n).hom (MonoidAlgebra.single (standardGeneralPosition b) 1)) := by
    simp
  rw [h, h, topFrameCoinvariantsMap_mk, topFrameHomologyMap_topFrameBoundary_single, hA]

/-- The identity of `R` induces the identity on the coinvariants. -/
@[simp]
theorem topFrameCoinvariantsMap_id :
    topFrameCoinvariantsMap k (RingHom.id R) n = LinearMap.id :=
  Representation.Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, topFrameCoinvariantsMap_mk,
      topFrameHomologyMap_id_hom_apply, LinearMap.id_apply]

/-- The maps on the coinvariants are compatible with composition. -/
theorem topFrameCoinvariantsMap_comp (g : S →+* T) :
    topFrameCoinvariantsMap k (g.comp f) n =
      topFrameCoinvariantsMap k g n ∘ₗ topFrameCoinvariantsMap k f n :=
  Representation.Coinvariants.hom_ext <| LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      topFrameCoinvariantsMap_mk, topFrameCoinvariantsMap_mk, topFrameCoinvariantsMap_mk,
      topFrameHomologyMap_comp_hom_apply]

end CoinvariantsMap

end TauCeti
