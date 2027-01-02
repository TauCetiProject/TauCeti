/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.LocalLattice
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Gluing

/-!
# Modifying a rational difference connection

A rational change of bundle transports the connection by the gauge formula.
Two changes give the same regular model up to a unique isomorphism inducing the
prescribed comparison exactly when their lattices in the original generic fiber agree.

On an integral curve with Noetherian underlying space every finite change of free
full lattices at codimension-one points occurs. The regular horizontal maps over
the fixed generic fiber correspond to pointwise inclusions of these lattices.

The four criteria for arbitrary rational identifications are in `CategoryTheory.Iso`.
For dot notation on the first identification, supply `(σ := _)` so that Lean skips the
implicit scheme automorphism, which is itself an isomorphism. For example, use
`e.existsUnique_toWithRationalHom_map_eq_iff_forall_modifiedLattice_le (σ := _) f`.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*,
  [Definition 1.7 and Remark 1.8, equation (1.3)](https://arxiv.org/abs/1506.06718v2).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory.Iso

open TauCeti.AlgebraicGeometry
open FiniteLocallyFreeSheaf RationalDifferenceConnection
open RationalDifferenceConnection.WithRationalHom

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X} {A B C : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B)
    (f : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj C)

/-- The rational comparison extends to a unique regular horizontal
map exactly when the first lattice lies in the second at every point. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_modifiedLattice_le :
    (∃! φ : B ⟶ C, (toWithRationalHom σ).map φ = (e.symm ≪≫ f).hom) ↔
      ∀ p : X, modifiedLattice (fiberIso e) p ≤
        modifiedLattice (fiberIso f) p := by
  rw [existsUnique_toWithRationalHom_map_eq_iff_existsUnique_genericFiber_map_eq,
    ← fiberIso_hom, fiberIso_trans, fiberIso_symm, Iso.trans_hom, Iso.symm_hom]
  exact (fiberIso e).existsUnique_genericFiber_map_eq_iff_forall_modifiedLattice_le (fiberIso f)

/-- The rational comparison extends to a unique regular horizontal
isomorphism exactly when the lattices agree at every point. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq :
    (∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f) ↔
      ∀ p : X, modifiedLattice (fiberIso e) p =
        modifiedLattice (fiberIso f) p := by
  rw [existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq,
    fiberIso_trans, fiberIso_symm]
  exact existsUnique_genericFiber_mapIso_eq_iff_forall_modifiedLattice_eq
    _ _

/-- In dimension at most one, the rational comparison extends to a unique regular horizontal
map exactly when the first lattice lies in the second at every codimension-one point. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_codimensionOnePoint_modifiedLattice_le
    (hX : ∀ y : X, Order.coheight y ≤ 1) :
    (∃! φ : B ⟶ C, (toWithRationalHom σ).map φ = (e.symm ≪≫ f).hom) ↔
      ∀ p : CodimensionOnePoint X, modifiedLattice (fiberIso e) p ≤
        modifiedLattice (fiberIso f) p := by
  rw [existsUnique_toWithRationalHom_map_eq_iff_existsUnique_genericFiber_map_eq,
    ← fiberIso_hom, fiberIso_trans, fiberIso_symm, Iso.trans_hom, Iso.symm_hom]
  exact existsUnique_genericFiber_map_eq_iff_forall_codimensionOnePoint_modifiedLattice_le
    (fiberIso e) (fiberIso f) hX

/-- In dimension at most one, the rational comparison extends to a unique regular horizontal
isomorphism exactly when the lattices agree at every codimension-one point. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_codimensionOnePoint_modifiedLattice_eq
    (hX : ∀ y : X, Order.coheight y ≤ 1) :
    (∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f) ↔
      ∀ p : CodimensionOnePoint X, modifiedLattice (fiberIso e) p =
        modifiedLattice (fiberIso f) p := by
  rw [existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq,
    fiberIso_trans, fiberIso_symm]
  exact existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint_modifiedLattice_eq
    _ _ hX

end CategoryTheory.Iso

namespace TauCeti.AlgebraicGeometry

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

namespace RationalDifferenceConnection

open FiniteLocallyFreeSheaf

variable {σ : X ≅ X} (E : RationalDifferenceConnection σ)
    {F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj F)

/-- Modify the underlying bundle by a rational isomorphism, transporting
the connection by the gauge formula `(σ* g) A g⁻¹`. -/
@[expose] def modify : RationalDifferenceConnection σ :=
  mk F (g.symm ≪≫ E.connectionIso ≪≫ pullbackGenericIso σ.hom g)

@[simp] theorem modify_bundle : (E.modify g).bundle = F := rfl

@[simp] theorem modify_connectionIso :
    (E.modify g).connectionIso = g.symm ≪≫ E.connectionIso ≪≫ pullbackGenericIso σ.hom g :=
  mk_connectionIso _ _

/-- The modifying map is a rational horizontal isomorphism. -/
def modifyIso : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj (E.modify g) :=
  WithRationalHom.isoMk (E := (toWithRationalHom σ).obj E)
    (F := (toWithRationalHom σ).obj (E.modify g)) g (by
      -- The rationalization functor preserves both objects definitionally.
      change E.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom g.hom =
        g.hom.hom ≫ (E.modify g).connectionIso.hom.hom
      rw [modify_connectionIso]
      simp)

/-- Identity transport preserves the original connection. -/
@[simp] theorem modify_refl : E.modify (Iso.refl _) = E := by
  rw [modify]
  conv_rhs => rw [← mk_bundle_connectionIso E]
  apply congrArg (mk E.bundle)
  rw [pullbackGenericIso_refl]
  simp

/-- Two successive transports agree with transport along the composite. -/
theorem modify_trans (h : (genericFiber X).obj F ≅ (genericFiber X).obj H) :
    (E.modify g).modify h = E.modify (g ≪≫ h) := by
  -- Only unfold the outer transport so the source of h remains the bundle F.
  change mk H (h.symm ≪≫ (E.modify g).connectionIso ≪≫ pullbackGenericIso σ.hom h) = _
  rw [modify_connectionIso]
  apply congrArg (mk H)
  rw [pullbackGenericIso_trans]
  apply Iso.ext
  simp

/-- Transport along the inverse recovers the original connection. -/
@[simp] theorem modify_modify_symm : (E.modify g).modify g.symm = E := by
  rw [modify_trans, Iso.self_symm_id, modify_refl]

@[simp] theorem fiberMap_modifyIso_hom :
    WithRationalHom.fiberMap (E.modifyIso g).hom = g.hom :=
  WithRationalHom.fiberMap_isoMk_hom _ _

@[simp] theorem fiberMap_modifyIso_inv :
    WithRationalHom.fiberMap (E.modifyIso g).inv = g.inv :=
  WithRationalHom.fiberMap_isoMk_inv _ _

@[simp] theorem fiberIso_modifyIso : WithRationalHom.fiberIso (E.modifyIso g) = g := by
  apply Iso.ext
  rw [WithRationalHom.fiberIso_hom, fiberMap_modifyIso_hom]

/-- Transport by the generic fiber of a rational horizontal isomorphism recovers
its target connection. -/
@[simp] theorem modify_fiberIso {E F' : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F') :
    E.modify (WithRationalHom.fiberIso e) = F' := by
  rw [modify]
  conv_rhs => rw [← mk_bundle_connectionIso F']
  apply congrArg (mk F'.bundle)
  apply Iso.ext
  apply (cancel_epi (WithRationalHom.fiberIso e).hom).mp
  rw [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.trans_hom]
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackGenericIso_hom_hom,
    WithRationalHom.fiberIso_hom]
  exact WithRationalHom.comm e.hom

/-- The comparison of modifications has the expected generic isomorphism. -/
theorem fiberIso_modifyIso_symm_trans
    (h : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj H) :
    WithRationalHom.fiberIso ((E.modifyIso g).symm ≪≫ E.modifyIso h) = g.symm ≪≫ h := by
  rw [WithRationalHom.fiberIso_trans, WithRationalHom.fiberIso_symm]
  exact congrArg₂ (fun a b ↦ a.symm ≪≫ b) (E.fiberIso_modifyIso g) (E.fiberIso_modifyIso h)

section Realization

open TopologicalSpace WithRationalHom

variable (A : RationalDifferenceConnection σ)

/-- On an integral scheme with Noetherian underlying space of dimension at most one,
rationally marked models realize exactly the free full lattices at codimension-one points
that differ from those of the given connection at only finitely many points. -/
theorem exists_forall_codimensionOnePoint_modifiedLattice_fiberIso_eq_iff [NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1)
    (L : ∀ p : CodimensionOnePoint X,
      Submodule (X.stalkSubring p) ((genericFiber X).obj A.bundle).obj) :
    (∃ (B : RationalDifferenceConnection σ)
        (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      ∀ p : CodimensionOnePoint X, modifiedLattice (fiberIso e) p = L p) ↔
      (∀ p : CodimensionOnePoint X, Module.Free (X.stalkSubring p) (L p)) ∧
      (∀ p, (L p).IsFullLattice X.functionField) ∧ {p | L p ≠ A.bundle.localLattice p}.Finite := by
  rw [← A.bundle.exists_forall_codimensionOnePoint_modifiedLattice_eq_iff L hX]
  constructor
  · rintro ⟨B, e, he⟩
    exact ⟨B.bundle, fiberIso e, he⟩
  · rintro ⟨F, g, hg⟩
    exact ⟨A.modify g, A.modifyIso g, by rwa [fiberIso_modifyIso]⟩

/-- On a Noetherian integral scheme of dimension at most one, a free full lattice at
one point can be realized by a rational change leaving all other lattices unchanged. -/
theorem exists_modifiedLattice_eq_of_isFullLattice [NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) (a : X)
    (M : Submodule (X.stalkSubring a) ((genericFiber X).obj A.bundle).obj)
    [Module.Free (X.stalkSubring a) M] [M.IsFullLattice X.functionField] :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      modifiedLattice (WithRationalHom.fiberIso e) a = M ∧
      ∀ x ≠ a, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x := by
  obtain ⟨F, g, hg⟩ := A.bundle.exists_modifiedLattice_eq_of_isFullLattice hX a M
  exact ⟨A.modify g, A.modifyIso g, by rwa [fiberIso_modifyIso]⟩

end Realization

/-- The rational comparison extends uniquely exactly when the two modifications
prescribe the same lattices inside the original generic fiber. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq
    (h : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj H) :
    (∃! φ : E.modify g ≅ E.modify h,
      (toWithRationalHom σ).mapIso φ = (E.modifyIso g).symm ≪≫ E.modifyIso h) ↔
      ∀ x : X, modifiedLattice g x = modifiedLattice h x := by
  rw [Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq,
    fiberIso_modifyIso, fiberIso_modifyIso]
  -- The underlying bundles of the two modifications reduce to F and H.
  rfl

/-- In dimension at most one the rational comparison extends to a unique regular
horizontal isomorphism iff the modified lattices agree at codimension-one points. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_codimensionOnePoint_modifiedLattice_eq
    (h : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj H)
    (hX : ∀ y : X, Order.coheight y ≤ 1) :
    (∃! φ : E.modify g ≅ E.modify h,
      (toWithRationalHom σ).mapIso φ = (E.modifyIso g).symm ≪≫ E.modifyIso h) ↔
      ∀ p : CodimensionOnePoint X, modifiedLattice g p = modifiedLattice h p := by
  rw [Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_codimensionOnePoint_modifiedLattice_eq
      _ _ hX,
    fiberIso_modifyIso, fiberIso_modifyIso]
  -- The underlying bundles of the two modifications reduce to F and H.
  rfl

/-- Changes supported on disjoint sets commute up to the unique regular isomorphism
inducing the rational comparison. The hypotheses describe the two orders of replacement
in the fixed generic fiber, for any choices of bundles realizing those replacements. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_of_disjoint
    (h : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj H)
    {S T : Set X} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (hd : Disjoint S T)
    (L M : ∀ x : X, Submodule (X.stalkSubring x) ((genericFiber X).obj E.bundle).obj)
    (hg : ∀ x, modifiedLattice g x =
      if x ∈ T then M x else if x ∈ S then L x else E.bundle.localLattice x)
    (hh : ∀ x, modifiedLattice h x =
      if x ∈ S then L x else if x ∈ T then M x else E.bundle.localLattice x) :
    ∃! φ : E.modify g ≅ E.modify h,
      (toWithRationalHom σ).mapIso φ = (E.modifyIso g).symm ≪≫ E.modifyIso h := by
  rw [existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq,
    fiberIso_modifyIso_symm_trans]
  exact existsUnique_genericFiber_mapIso_eq_of_disjoint g h hd L M hg hh

end RationalDifferenceConnection

end

end TauCeti.AlgebraicGeometry
