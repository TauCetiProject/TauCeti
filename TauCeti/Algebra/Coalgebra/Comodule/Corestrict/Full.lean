/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import TauCeti.Algebra.Coalgebra.Comodule.Descent

/-!
# Corestriction along a split coalgebra map is fully faithful

Let `f : C → D` be a map of coalgebras over a commutative ring. Corestriction from `C`-comodules to
`D`-comodules is additive and faithful. If `f` has a linear retraction, it is also full, and every
`D`-comodule `V` whose coaction takes values in `V ⊗ f(C)` lies in its essential image. No flatness
of the coalgebras or of the comodules is needed.

## Main results

* `TauCeti.ComoduleCat.full_corestrict_of_leftInverse`: corestriction is full.
* `TauCeti.ComoduleCat.exists_corestrict_iso_of_leftInverse`: a sufficient condition for a comodule
  to lie in the essential image.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, corestriction of comodules.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w x

section CommRing

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D] (f : C →ₗc[R] D)

/-- Corestriction preserves addition of comodule morphisms. -/
instance : (corestrict.{u, v, w, x} f).Additive where
  -- By definition, corestriction keeps the underlying linear map of a morphism
  -- (`corestrict_map_toLinearMap`), and morphisms are added on underlying linear maps.
  map_add := rfl

end CommRing

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D] (f : C →ₗc[R] D)

/-- Corestriction does not change the underlying map of a morphism, so it is faithful. -/
instance : (corestrict.{u, v, w, x} f).Faithful where
  map_injective {_ _ g g'} h := hom_ext _ _ fun m ↦
    (corestrict_map_apply f g m).symm.trans
      ((DFunLike.congr_fun h m).trans (corestrict_map_apply f g' m))

variable {f} {r : D →ₗ[R] C}

/-- Corestriction along a coalgebra map with a linear retraction is full. -/
theorem full_corestrict_of_leftInverse (hr : Function.LeftInverse r f) :
    (corestrict.{u, v, w, x} f).Full where
  map_surjective {M N} g := by
    let l : M →ₗ[R] N := g.toLinearMap
    have hrf : r ∘ₗ f.toLinearMap = .id := LinearMap.ext hr
    have hl : TensorProduct.map l LinearMap.id ∘ₗ Comodule.coact (R := R) (C := C) =
        Comodule.coact (R := R) (C := C) ∘ₗ l := by
      ext m
      -- Both coactions over `D` are, by definition, those over `C` followed by `id ⊗ f`.
      have h : TensorProduct.map LinearMap.id r (TensorProduct.map l LinearMap.id
            (TensorProduct.map LinearMap.id f.toLinearMap (Comodule.coact (R := R) (C := C) m))) =
          TensorProduct.map LinearMap.id r
            (TensorProduct.map LinearMap.id f.toLinearMap
              (Comodule.coact (R := R) (C := C) (l m))) :=
        congrArg _ (g.map_coact_apply m)
      simpa only [TensorProduct.map_map, hrf, LinearMap.id_comp, LinearMap.comp_id,
        TensorProduct.map_id, LinearMap.id_apply, LinearMap.comp_apply] using h
    exact ⟨⟨l, hl⟩, hom_ext _ _ fun m ↦ corestrict_map_apply f _ m⟩

/-- Let `f : C → D` be a coalgebra map with a linear retraction. A `D`-comodule `V` whose coaction
takes values in `V ⊗ f(C)` is isomorphic to the corestriction of a `C`-comodule. -/
theorem exists_corestrict_iso_of_leftInverse (hr : Function.LeftInverse r f)
    (V : ComoduleCat.{u, w, x} R D)
    (h : ∀ v : V, Comodule.coact (R := R) (C := D) v ∈
      LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ W : ComoduleCat.{u, v, x} R C, Nonempty ((corestrict.{u, v, w, x} f).obj W ≅ V) := by
  obtain ⟨X, τ⟩ := V
  obtain ⟨σ, hσ⟩ := f.exists_corestrict_eq_of_leftInverse hr h
  -- The corestriction of `(X, σ)` has carrier `X` and comodule structure `Corestrict f = τ`.
  have hX : (corestrict f).obj ⟨X, σ⟩ = ⟨X, τ⟩ := congrArg (ComoduleCat.mk X) hσ
  exact ⟨⟨X, σ⟩, ⟨eqToIso hX⟩⟩

end TauCeti.ComoduleCat
