/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.MapAlgHom
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.IsoSheaf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf

/-!
# Gluing isomorphisms of polarized chains of modules

Let `M` and `N` be polarized chains of modules over an `O`-algebra `R`, for a PEL datum. The
isomorphisms `A ⊗ M ≃ A ⊗ N` of polarized chains, for commutative `R`-algebras `A`, are functorial
in `A` through `TauCeti.PELDatum.PolarizedModuleChain.Iso.mapAlgHom`. This file shows that they glue
uniquely along fpqc covering sieves: this is the sheaf condition, for the fpqc topology, of the
presheaf `A ↦ Isom(A ⊗ M, A ⊗ N)` on the affine site of `R`.

The isomorphisms of the chains glue by
`TauCeti.ELDatum.PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`, and the
isomorphisms `A ⊗ L ≃ A ⊗ L'` of the lines, the similitude factors, glue by
`TauCeti.CommAlgCat.existsUnique_linearEquiv_mapValue_eq_of_mem_fpqcTopology`. The glued
isomorphisms carry one polarization to the other because they do so locally and the modules
`A ⊗ L'` form an fpqc sheaf.

An algebra `A` over the `O`-algebra `R` is regarded as an algebra over `O` through
`CommAlgCat.baseAlgebra`, which this file activates as a local instance.

## Main results

* `TauCeti.PELDatum.Polarization.baseChange_pairing_equiv_of_mem_fpqcTopology`: an isomorphism which
  carries one polarization to the other along an fpqc covering sieve does so globally.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`:
  compatible families of isomorphisms of polarized chains glue uniquely along an fpqc covering
  sieve.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4 and
  Corollary 21.6.6.
-/

public section

noncomputable section

open CategoryTheory Opposite TensorProduct

universe u w w'

namespace TauCeti.PELDatum

open ELDatum ELDatum.PeriodicSystem

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section Descent

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

variable {X : (CommAlgCat.{u} R)ᵒᵖ} {W : Sieve X} (hW : W ∈ CommAlgCat.fpqcTopology R X)
include hW

/-- **An isomorphism which preserves polarizations locally preserves them.** Let `e` be an
isomorphism `A ⊗ P ≃ A ⊗ Q` of periodic systems and `u : A ⊗ L ≃ A ⊗ L'`. If along every map of an
fpqc covering sieve of `A` the extensions of scalars of `e` and `u` carry the extension of scalars
of `ψ` to that of `φ`, then `e` and `u` carry the extension of scalars of `ψ` to that of `φ`. -/
theorem Polarization.baseChange_pairing_equiv_of_mem_fpqcTopology
    {P : PeriodicSystem.{u, w} D.toELDatum R} {Q : PeriodicSystem.{u, w'} D.toELDatum R}
    [∀ Λ, Module.Finite R (P.obj Λ)] [∀ Λ, Module.Projective R (P.obj Λ)]
    [∀ Λ, Module.Finite R (Q.obj Λ)] [∀ Λ, Module.Projective R (Q.obj Λ)]
    {L : Type*} {L' : Type u} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (ψ : D.Polarization P L) (φ : D.Polarization Q L')
    {e : (P.baseChange X.unop).Iso (Q.baseChange X.unop)}
    {c : X.unop ⊗[R] L ≃ₗ[X.unop] X.unop ⊗[R] L'}
    (h : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f → ∀ Λ m n,
      (φ.baseChange Y.unop).pairing Λ ((e.mapAlgHom f.unop.hom).equiv Λ m)
          ((e.mapAlgHom f.unop.hom).equiv (D.dual Λ) n) =
        c.mapValue f.unop.hom ((ψ.baseChange Y.unop).pairing Λ m n))
    (Λ : D.Lattice) (m : (P.baseChange X.unop).obj Λ) (n : (P.baseChange X.unop).obj (D.dual Λ)) :
    (φ.baseChange X.unop).pairing Λ (e.equiv Λ m) (e.equiv (D.dual Λ) n) =
      c ((ψ.baseChange X.unop).pairing Λ m n) :=
  CommAlgCat.rTensor_unop_ext_of_mem_fpqcTopology hW fun Y f hf ↦ by
    -- move `f ⊗ id` inside the pairing and the isomorphisms, and apply the hypothesis on `Y`
    rw [← baseChange_pairing_baseChangeMap, ← Iso.mapAlgHom_equiv_baseChangeMap,
      ← Iso.mapAlgHom_equiv_baseChangeMap, h f hf]
    simp

/-- **Isomorphisms of polarized chains glue** along an fpqc covering sieve. -/
theorem PolarizedModuleChain.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology
    [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]
    {M N : PolarizedModuleChain.{u, u, u} D R}
    (a : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f →
      (M.baseChange Y.unop).Iso (N.baseChange Y.unop))
    (ha : ∀ ⦃Y Z : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : W f),
      a (g ≫ f) (W.downward_closed hf g) = (a f hf).mapAlgHom g.unop.hom) :
    ∃! c : (M.baseChange X.unop).Iso (N.baseChange X.unop),
      ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (hf : W f), c.mapAlgHom f.unop.hom = a f hf := by
  -- Glue the isomorphisms of the chains and of the lines. The lines of the extended chains are
  -- tensor products by definition (`baseChange_line`), and the polarization of an extended chain
  -- is the extension of scalars of the polarization by definition (`baseChange_polarization`):
  -- both `(a f hf).pairing_equiv` and the glued isomorphism `⟨e, l, hpairing⟩` use this.
  obtain ⟨e, he, hue⟩ := PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW
    (fun Y f hf ↦ (a f hf).toIso) fun Y Z f g hf ↦
      (congrArg Iso.toIso (ha f g hf)).trans (Iso.toIso_mapAlgHom _ _)
  obtain ⟨l, hl, hul⟩ := CommAlgCat.existsUnique_linearEquiv_mapValue_eq_of_mem_fpqcTopology
    hW (M := M.line) (N := N.line) (fun Y f hf ↦ (a f hf).lineEquiv)
      fun Y Z f g hf ↦ (congrArg Iso.lineEquiv (ha f g hf)).trans (Iso.lineEquiv_mapAlgHom _ _)
  -- The glued isomorphisms carry one polarization to the other because the restrictions do.
  have hpairing := M.polarization.baseChange_pairing_equiv_of_mem_fpqcTopology hW N.polarization
    (e := e) (c := l) fun Y f hf ↦ by
      rw [he f hf, hl f hf]
      exact (a f hf).pairing_equiv
  refine ⟨⟨e, l, hpairing⟩, fun Y f hf ↦ Iso.ext_toIso ((Iso.toIso_mapAlgHom _ _).trans (he f hf))
    ((Iso.lineEquiv_mapAlgHom _ _).trans (hl f hf)), fun d hd ↦ ?_⟩
  exact Iso.ext_toIso
    (hue d.toIso fun Y f hf ↦ (Iso.toIso_mapAlgHom _ _).symm.trans (congrArg Iso.toIso (hd f hf)))
    (hul d.lineEquiv fun Y f hf ↦
      (Iso.lineEquiv_mapAlgHom _ _).symm.trans (congrArg Iso.lineEquiv (hd f hf)))

end Descent

end TauCeti.PELDatum
