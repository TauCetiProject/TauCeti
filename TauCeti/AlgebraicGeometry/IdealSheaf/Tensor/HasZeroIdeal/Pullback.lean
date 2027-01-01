/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.HasZeroIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Pullback of zero ideals

Pullback preserves the zero ideal of a morphism of modules when the comparison from the
module pullback of the ideal to the inverse-image ideal is an isomorphism. Consequently, if `K` is
the ideal sheaf of an effective Cartier divisor and `N ⊗ K ⟶ N` is a monomorphism, for instance
because `N` is a vector bundle, the inclusion `M ⊗ K ⟶ M` can be cancelled from morphisms to `N`
after a flat pullback
(`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eq_of_pullback_map_tensorSheafι_comp_eq`).

The pullback law is adapted from
Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X Y : Scheme.{u}} {A B : X.Modules} {I : X.IdealSheafData}

/-- Pullback along `f` pulls back the zero ideal if it commutes with the ideal. This holds if `f` is
flat, and if the ideal is effective Cartier and its inverse image is too. -/
lemma HasZeroIdeal.pullback_map {u : A ⟶ B} (hu : u.HasZeroIdeal I) (f : Y ⟶ X)
    [IsIso (I.pullbackSheafHom f)] :
    HasZeroIdeal ((Scheme.Modules.pullback f).map u) (I.comap f) := by
  obtain ⟨i, rfl⟩ := hasZeroIdeal_iff.mp hu
  refine hasZeroIdeal_iff.mpr ⟨(Scheme.Modules.pullback f).mapIso i ≪≫
    (Functor.Monoidal.μIso (Scheme.Modules.pullback f) B I.sheaf).symm ≪≫
      whiskerLeftIso _ (asIso (I.pullbackSheafHom f)), ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom, asIso_hom, Functor.map_comp]
  simp only [Category.assoc, ← Scheme.IdealSheafData.μ_pullback_map_tensorSheafι,
    Iso.symm_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.δ_μ_assoc]

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- Functions in the ideal sheaf `K` of an effective Cartier divisor can be cancelled: if `j` is
flat and `N ⊗ K ⟶ N` is a monomorphism, two morphisms `j^* M ⟶ j^* N` agree if their products with
functions in `K` do. -/
theorem IsEffectiveCartier.eq_of_pullback_map_tensorSheafι_comp_eq {K : X.IdealSheafData}
    (hK : K.IsEffectiveCartier) {j : Y ⟶ X} [Flat j] {M N : X.Modules} [Mono (K.tensorSheafι N)]
    {φ ψ : (Modules.pullback j).obj M ⟶ (Modules.pullback j).obj N}
    (h : (Modules.pullback j).map (K.tensorSheafι M) ≫ φ =
      (Modules.pullback j).map (K.tensorSheafι M) ≫ ψ) : φ = ψ := by
  obtain ⟨i, hi⟩ := Modules.Hom.hasZeroIdeal_iff.mp
    ((K.hasZeroIdeal_tensorSheafι M).pullback_map j)
  have := (hK.comap j).isEquivalence_tensorRight
  have := K.mono_tensorSheafι_pullback_of_flat j N
  rw [← hi, Category.assoc, Category.assoc, cancel_epi, ← tensorSheafι_naturality,
    ← tensorSheafι_naturality, cancel_mono] at h
  exact (tensorRight (K.comap j).sheaf).map_injective h

end AlgebraicGeometry.Scheme.IdealSheafData
