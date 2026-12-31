/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection
public import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Gluing
import all TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection
import TauCeti.CategoryTheory.Sites.Hypercover.Zero.IsMonHom

/-!
# Gluing homomorphisms of finite locally free commutative group schemes

We specialize group scheme gluing on locally directed open covers to finite locally free
commutative group schemes. For affine opens and affine pairs over a morphism, agreement
on basic open refinements suffices.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

variable {G H : FiniteFlatCommGroupScheme X}

/-- Homomorphisms are determined on a zero hypercover for any precoverage
generating a subcanonical topology. -/
theorem _root_.CategoryTheory.Precoverage.ZeroHypercover.finiteFlat_hom_ext
    {J : Precoverage Scheme.{u}} [J.toGrothendieck.Subcanonical]
    (𝒰 : J.ZeroHypercover.{v} X) {a b : G ⟶ H}
    (h : ∀ i, (baseChangeFunctor (𝒰.f i)).map a = (baseChangeFunctor (𝒰.f i)).map b) :
    a = b :=
  hom_ext _ _ (𝒰.grp_hom_ext fun i ↦ by rw [← map_grp, ← map_grp, h i])

/-- Homomorphisms agreeing on all refinements of a locally directed open cover glue. -/
theorem _root_.AlgebraicGeometry.Scheme.OpenCover.exists_finiteFlat_hom
    (𝒰 : X.OpenCover) [Category* 𝒰.I₀] [𝒰.LocallyDirected]
    (p : ∀ i, G.baseChange (𝒰.f i) ⟶ H.baseChange (𝒰.f i))
    (hp : ∀ {i j : 𝒰.I₀}, (i ⟶ j) →
      ∀ k : (G.baseChange (𝒰.f i)).carrier ⟶ (G.baseChange (𝒰.f j)).carrier,
        k ≫ G.baseChangeπ (𝒰.f j) = G.baseChangeπ (𝒰.f i) →
        k ≫ (p j).hom.hom.hom.left ≫ H.baseChangeπ (𝒰.f j) =
          (p i).hom.hom.hom.left ≫ H.baseChangeπ (𝒰.f i)) :
    ∃ a : G ⟶ H, ∀ i, (baseChangeFunctor (𝒰.f i)).map a = p i := by
  obtain ⟨a, ha⟩ := 𝒰.exists_grp_hom (G := Grp.mk G.toOver) (H := Grp.mk H.toOver)
    (fun i ↦ (p i).hom) (by
      -- The carriers are the chosen pullbacks, also in the dependent type of k.
      intro i j e
      simpa only [baseChangeπ_eq_fst] using! hp e)
  refine ⟨homMk a, fun i ↦ hom_ext _ _ ?_⟩
  rw [map_grp, homMk_hom, ha]

/-- A zero hypercover detects invertibility when the precoverage is stable under
base change and isomorphisms are local at the target. -/
theorem _root_.CategoryTheory.Precoverage.ZeroHypercover.isIso_of_finiteFlat_baseChange
    {J : Precoverage Scheme.{u}} [J.IsStableUnderBaseChange]
    [(MorphismProperty.isomorphisms Scheme.{u}).IsLocalAtTarget J]
    (𝒰 : J.ZeroHypercover.{v} X) (a : G ⟶ H)
    (h : ∀ i, IsIso ((baseChangeFunctor (𝒰.f i)).map a)) : IsIso a := by
  refine (isIso_hom_iff a).mp (𝒰.isIso_of_mapGrp_pullback a.hom fun i ↦ ?_)
  rw [← map_grp]
  exact (isIso_hom_iff _).mpr (h i)

/-- Isomorphisms compatible on refinements of a locally directed open cover glue. -/
theorem _root_.AlgebraicGeometry.Scheme.OpenCover.exists_finiteFlat_iso
    {Z : Scheme.{u}} (𝒰 : Z.OpenCover)
    [Category* 𝒰.I₀] [𝒰.LocallyDirected] {G H : FiniteFlatCommGroupScheme Z}
    (p : ∀ i, G.baseChange (𝒰.f i) ≅ H.baseChange (𝒰.f i))
    (hp : ∀ {i j : 𝒰.I₀}, (i ⟶ j) →
      ∀ k : (G.baseChange (𝒰.f i)).carrier ⟶ (G.baseChange (𝒰.f j)).carrier,
        k ≫ G.baseChangeπ (𝒰.f j) = G.baseChangeπ (𝒰.f i) →
        k ≫ (p j).hom.hom.hom.hom.left ≫ H.baseChangeπ (𝒰.f j) =
          (p i).hom.hom.hom.hom.left ≫ H.baseChangeπ (𝒰.f i)) :
    ∃ a : G ≅ H, ∀ i, (baseChangeFunctor (𝒰.f i)).map a.hom = (p i).hom := by
  obtain ⟨a, ha⟩ := 𝒰.exists_grp_iso (G := Grp.mk G.toOver) (H := Grp.mk H.toOver)
    (fun i ↦ (toGrp _).mapIso (p i)) (by
      -- The carriers are the chosen pullbacks, also in the dependent type of k.
      intro i j e
      simpa only [baseChangeπ_eq_fst, Functor.mapIso_hom, toGrp_map] using! hp e)
  refine ⟨isoMk a, fun i ↦ hom_ext _ _ ?_⟩
  rw [map_grp, isoMk_hom, homMk_hom, ha, Functor.mapIso_hom, toGrp_map]

/-- Homomorphisms agree if they agree on all affine opens of the base. -/
theorem hom_ext_of_affineOpens {a b : G ⟶ H}
    (h : ∀ U : X.affineOpens, (baseChangeFunctor U.property.fromSpec).map a =
      (baseChangeFunctor U.property.fromSpec).map b) : a = b := by
  refine (𝟙 X : X ⟶ X).affinePairCover.openCover.finiteFlat_hom_ext fun i ↦ ?_
  rw [Scheme.Hom.affinePairCover_openCover_f]
  exact h i.val.1

/-- Homomorphisms on the spectra of affine opens glue over the base if they agree
on basic open refinements. -/
theorem exists_hom_of_affineOpens
    (p : ∀ U : X.affineOpens, G.baseChange U.property.fromSpec ⟶ H.baseChange U.property.fromSpec)
    (hp : ∀ {V U : X.AffineZariskiSite}, V ≤ U →
      ∀ k : (G.baseChange V.property.fromSpec).carrier ⟶ (G.baseChange U.property.fromSpec).carrier,
        k ≫ G.baseChangeπ U.property.fromSpec = G.baseChangeπ V.property.fromSpec →
        k ≫ (p U).hom.hom.hom.left ≫ H.baseChangeπ U.property.fromSpec =
          (p V).hom.hom.hom.left ≫ H.baseChangeπ V.property.fromSpec) :
    ∃ b : G ⟶ H, ∀ U : X.affineOpens, (baseChangeFunctor U.property.fromSpec).map b = p U := by
  have glue := (𝟙 X : X ⟶ X).affinePairCover.openCover.exists_finiteFlat_hom (G := G) (H := H)
  rw [Scheme.Hom.affinePairCover_openCover_f] at glue
  exact (glue (fun i ↦ p i.val.1)
    (fun {_ _} e ↦ hp (((𝟙 X : X ⟶ X).affinePairCover_le_iff).mp (leOfHom e)).1)).imp
      fun _ hb U ↦ hb ⟨(U, U), (Scheme.Hom.id_preimage U.val).ge⟩

/-- Isomorphisms indexed by affine pairs over a base map glue if they agree on
simultaneous basic open refinements of the two opens. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_finiteFlat_iso_of_affinePairs
    {A B : FiniteFlatCommGroupScheme Y}
    (p : ∀ {V : Y.affineOpens} {U : X.affineOpens}, V.val ≤ f ⁻¹ᵁ U.val →
      (A.baseChange V.property.fromSpec ≅ B.baseChange V.property.fromSpec))
    (hp : ∀ {V W : Y.AffineZariskiSite} {U T : X.AffineZariskiSite}
      (h : V.val ≤ f ⁻¹ᵁ U.val) (l : W.val ≤ f ⁻¹ᵁ T.val), W ≤ V → T ≤ U →
      ∀ k : (A.baseChange W.property.fromSpec).carrier ⟶ (A.baseChange V.property.fromSpec).carrier,
        k ≫ A.baseChangeπ V.property.fromSpec = A.baseChangeπ W.property.fromSpec →
        k ≫ (p h).hom.hom.hom.hom.left ≫ B.baseChangeπ V.property.fromSpec =
          (p l).hom.hom.hom.hom.left ≫ B.baseChangeπ W.property.fromSpec) :
    ∃ a : A ≅ B, ∀ {V : Y.affineOpens} {U : X.affineOpens} (h : V.val ≤ f ⁻¹ᵁ U.val),
      (baseChangeFunctor V.property.fromSpec).map a.hom = (p h).hom := by
  have glue := f.affinePairCover.openCover.exists_finiteFlat_iso (G := A) (H := B)
  rw [Scheme.Hom.affinePairCover_openCover_f] at glue
  exact (glue (fun i ↦ p (U := i.val.2) (V := i.val.1) i.property)
    (fun {i j} a ↦ (f.affinePairCover_le_iff.mp (leOfHom a)).elim (hp j.property i.property))).imp
      fun _ ha {V U} h ↦ ha ⟨(V, U), h⟩

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
