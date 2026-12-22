/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Product

/-!
# Induction from the kernel of a quotient with a regular section

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups with a regular section of
`G → Q`. If the coordinate algebra of `G` is flat, induction from `N` to `G` preserves epimorphisms.
-/

public section

open CategoryTheory

universe u v y

namespace TauCeti

namespace CommHopfAlgCat.IsShortExact

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- For a short exact sequence `1 → N → G → Q → 1` with flat coordinate algebra of `G` and a
regular section `s` of `G → Q`, induction from `N` to `G` preserves epimorphisms. -/
theorem preservesEpimorphisms_inducedFunctor [Module.Flat R G]
    (h : IsShortExact p i) (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    (ComoduleCat.inducedFunctor.{u, v, v, y} i.hom.toCoalgHom).PreservesEpimorphisms := by
  -- The linear map `(i ⊗ s) ∘ Δ` underlies the bijective algebra map `sectionProductAlgHom i s`.
  have hmap : (i.hom.toCoalgHom : G →ₗ[R] N).mapComul s.toLinearMap =
      (sectionProductAlgHom i s).toLinearMap := by
    ext x
    simp [sectionProductAlgHom_def, LinearMap.mapComul_apply,
      TensorProduct.AlgebraTensorModule.map_eq, AlgHom.toLinearMap_eq_coe i.hom.toAlgHom,
      BialgHom.toAlgHom_toLinearMap, BialgHom.toCoalgHom_toLinearMap]
  apply ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective (g := s.toLinearMap)
  rw [hmap, AlgHom.coe_toLinearMap]
  exact h.sectionProductAlgHom_bijective s hs

end CommHopfAlgCat.IsShortExact

end TauCeti
