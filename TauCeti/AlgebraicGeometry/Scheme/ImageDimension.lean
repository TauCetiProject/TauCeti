/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.RingTheory.KrullDimension.TranscendenceDegree
public import TauCeti.Topology.KrullDimension.Image
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Dimensions of image closures over a field

Over a field, the dimension of a point closure in an arbitrary scheme is bounded by the
transcendence degree of its residue field. A morphism from a locally finite type scheme cannot
increase the dimension of a point closure. The same bound holds for the closure of an image
when the original closure has finitely many irreducible components. This includes every subset
of a finite-type source.

The dimension of a closed subset is also preserved when pulling it back along a field extension.
The proof uses the reduced closed subscheme on that subset.
-/

public section

open CategoryTheory Limits Set TopologicalSpace AlgebraicGeometry Topology Order

universe u

namespace TauCeti.AlgebraicGeometry

private theorem topologicalKrullDim_preimage_closure_singleton_le (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {R : CommRingCat.{u}} (g : Spec R ⟶ X) [IsOpenImmersion g] (x : X) :
    topologicalKrullDim (g ⁻¹' closure ({x} : Set X)) ≤
      ((Algebra.trdeg k (X.residueField x)).toENat : WithBot ℕ∞) := by
  rw [g.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage g.continuous]
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    rw [← Set.image_singleton, g.isOpenEmbedding.injective.preimage_image]
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ X ↘ Spec (.of k))
    let := φ.hom.toAlgebra
    have := y.isPrime
    have e := g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y
    have heq : topologicalKrullDim (closure ({y} : Set (Spec R))) =
        ringKrullDim (R ⧸ y.asIdeal) :=
      (congrArg (fun s : Set (PrimeSpectrum R) ↦ topologicalKrullDim s)
        (PrimeSpectrum.closure_singleton y)).trans (Ideal.topologicalKrullDim_zeroLocus _)
    rw [heq, e.trdeg_eq]
    refine (ringKrullDim_le_toENat_trdeg k (R ⧸ y.asIdeal)).trans
      (WithBot.coe_le_coe.mpr (Cardinal.toENat.monotone' ?_))
    exact trdeg_le_of_injective (IsScalarTower.toAlgHom k (R ⧸ y.asIdeal) y.asIdeal.ResidueField)
      (IsFractionRing.injective (R ⧸ y.asIdeal) y.asIdeal.ResidueField)
  · have hem : g ⁻¹' ({x} : Set X) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun t ht ↦ hx ⟨t, ht⟩
    rw [hem, closure_empty]
    exact (topologicalKrullDim_zero_of_discreteTopology _).trans (by simp)

/-- In any scheme over a field, the dimension of the closure of a point is bounded by
the transcendence degree of its residue field. -/
theorem topologicalKrullDim_closure_singleton_le_toENat_trdeg_residueField
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] (x : X) :
    topologicalKrullDim (closure ({x} : Set X)) ≤
      ((Algebra.trdeg k (X.residueField x)).toENat : WithBot ℕ∞) := by
  let C := closure ({x} : Set X)
  let 𝒰 := X.affineOpenCover
  let V (i : 𝒰.I₀) : Set C := Subtype.val ⁻¹' Set.range (𝒰.f i)
  have hV (i) : IsOpen (V i) :=
    (𝒰.f i).isOpenEmbedding.isOpen_range.preimage continuous_subtypeVal
  have hcov (p : C) : ∃ i, p ∈ Set.range (Subtype.val : V i → C) := by
    obtain ⟨i, q, hq⟩ := 𝒰.openCover.exists_eq p.val
    exact ⟨i, ⟨p, q, hq⟩, rfl⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
    (fun i ↦ (Subtype.val : V i → C)) (fun i ↦ (hV i).isOpenEmbedding_subtypeVal) hcov]
  refine iSup_le fun i ↦ ?_
  have he := (IsEmbedding.subtypeVal (p := (· ∈ C))).topologicalKrullDim_preimage
    (Set.range (𝒰.f i))
  rw [Subtype.range_val, Set.inter_comm,
    ← (𝒰.f i).isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage] at he
  exact he.le.trans (topologicalKrullDim_preimage_closure_singleton_le k (𝒰.f i) x)

/-- A scheme morphism over k cannot increase the dimension of a point closure if its
source alone is locally of finite type. -/
theorem height_apply_le_of_locallyOfFiniteType_source (k : Type u) [Field k]
    {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) :
    height (f x) ≤ height x := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  have hd := trdeg_le_of_injective
    (IsScalarTower.toAlgHom k (Y.residueField (f x)) (X.residueField x))
    (algebraMap (Y.residueField (f x)) (X.residueField x)).injective
  have hh := topologicalKrullDim_closure_singleton_le_toENat_trdeg_residueField k (f x)
  rw [← height_eq_topologicalKrullDim_closure_singleton] at hh
  have hfin := trdeg_residueField_lt_aleph0 k x
  rw [height_eq_toNat_trdeg_residueField k x]
  refine (WithBot.coe_le_coe.mp hh).trans ((Cardinal.toENat.monotone' hd).trans_eq ?_)
  generalize hcard : Algebra.trdeg k (X.residueField x) = c at hfin ⊢
  lift c to ℕ using hfin
  simp

/-- For a morphism from a scheme locally of finite type over a field, the dimension of the image
closure is at most that of the original closure if the latter has finitely many components. -/
theorem topologicalKrullDim_closure_image_le (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (A : Set X)
    (hA : (irreducibleComponents ↥(closure A)).Finite := by
      exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents) :
    topologicalKrullDim (closure (f '' A)) ≤ topologicalKrullDim (closure A) := by
  apply topologicalKrullDim_closure_image_le_of_singleton f.continuous A hA
  intro x _
  rw [← height_eq_topologicalKrullDim_closure_singleton,
    ← height_eq_topologicalKrullDim_closure_singleton, WithBot.coe_le_coe]
  exact height_apply_le_of_locallyOfFiniteType_source k f x

variable {k : Type u} [Field k]

/-- The dimension of an arbitrary closed subset of a scheme locally of finite type over
a field is unchanged by pullback to any field extension. -/
theorem topologicalKrullDim_preimage_closed_of_field (K : Type u) [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) [LocallyOfFiniteType G.hom] (Z : Closeds G.left) :
    topologicalKrullDim (pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      ⁻¹' (Z : Set G.left)) = topologicalKrullDim Z := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let H := Over.mk (I.subschemeι ≫ G.hom)
  let i : H ⟶ G := Over.homMk I.subschemeι
  have hr : Set.range i.left = (Z : Set G.left) := by
    rw [show i.left = I.subschemeι from rfl, I.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hp := Over.isPullback_pullback_map_left φ i
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : IsClosedImmersion ((Over.pullback φ).map i).left :=
    MorphismProperty.of_isPullback hp.flip inferInstance
  have : LocallyOfFiniteType H.hom := inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ G.hom))
  change topologicalKrullDim (pullback.fst G.hom φ ⁻¹' (Z : Set G.left)) = _
  rw [← hr, ← Scheme.Pullback.range_fst_of_isPullback hp,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion]
  exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
    (L := K) H.hom).trans
    ((TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion i.left).symm.trans
      (congrArg (fun s : Set G.left ↦ topologicalKrullDim s) hr))

end TauCeti.AlgebraicGeometry
