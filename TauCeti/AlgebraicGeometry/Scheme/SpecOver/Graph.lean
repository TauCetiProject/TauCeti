/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Graphs of affine points

In tensor-product coordinates the graph of an affine point is the spectrum of its
evaluation map.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

universe u

/-- In tensor-product coordinates, the graph of an affine point is the spectrum of
the ring map `z ⊗ a ↦ z * φ a`. -/
theorem graphSection_specOverMap_comp_pullbackSpecIso_hom
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) :
    graphSection (specOverMap φ) ≫ (pullbackSpecIso R B A).hom =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.productMap (AlgHom.id R B) φ).toRingHom) := by
  rw [← Iso.eq_comp_inv]
  refine pullback.hom_ext (f := Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (g := Spec.map (CommRingCat.ofHom (algebraMap R A))) ?_ ?_
  · rw [Category.assoc, pullbackSpecIso_inv_fst]
    refine (graphSection_fst (specOverMap φ)).trans ?_
    simp only [Over.mk_left]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id, ← CommRingCat.ofHom_id]
    congr 2
    have h := congrArg (fun f : B →ₐ[R] B ↦ (f : B →+* B))
      (Algebra.TensorProduct.productMap_left (AlgHom.id R B) φ)
    simp only [AlgHom.comp_toRingHom, AlgHom.id_toRingHom] at h
    exact h.symm
  · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine (graphSection_snd (specOverMap φ)).trans ?_
    rw [specOverMap_left]
    congr 2
    have h := congrArg (fun f : A →ₐ[R] B ↦ (f : A →+* B))
      (Algebra.TensorProduct.productMap_right (AlgHom.id R B) φ)
    simp only [AlgHom.comp_toRingHom] at h
    exact h.symm

end TauCeti.AlgebraicGeometry
