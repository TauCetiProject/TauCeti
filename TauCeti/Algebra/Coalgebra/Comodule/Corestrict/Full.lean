/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Descent
import TauCeti.LinearAlgebra.TensorProduct.Colinear
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Corestriction along a split coalgebra map is fully faithful

Let `f : C → D` be a map of coalgebras over a commutative semiring. Corestriction from `C`-comodules
to `D`-comodules is always faithful. It is full if `N ⊗ f` is injective for every module `N`. A
`D`-comodule `V` whose coaction takes values in `V ⊗ f(C)` lies in the essential image if
`V ⊗ f ⊗ f` is injective. Both conditions hold if `f` has a linear retraction, and then no flatness
of the coalgebras or of the comodules is needed.

## Main results

* `TauCeti.ComoduleCat.full_corestrict_of_lTensor_injective`: corestriction is full if `N ⊗ f` is
  injective for every `N`.
* `TauCeti.ComoduleCat.full_corestrict_of_leftInverse`: the case of a map with a linear retraction.
* `TauCeti.ComoduleCat.exists_corestrict_iso_of_map_injective`,
  `TauCeti.ComoduleCat.exists_corestrict_iso_of_leftInverse`: sufficient conditions for a comodule
  to lie in the essential image.
* `CoalgHom.corestrictCoact_mem_range_lTensor`: conversely, the coaction of the corestriction of `M`
  takes values in `M ⊗ f(C)`.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, corestriction of comodules.
-/

public section

open CategoryTheory
open scoped TensorProduct

/-- The corestriction of a coaction along a coalgebra map `f : C → D` takes values in the image of
`M ⊗ g`, for every linear map `g : P → D` whose image contains the image of `f`. -/
theorem CoalgHom.corestrictCoact_mem_range_lTensor {R C D P M : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]
    [AddCommMonoid P] [Module R P] [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]
    (f : C →ₗc[R] D) {g : P →ₗ[R] D}
    (h : LinearMap.range f.toLinearMap ≤ LinearMap.range g) (m : M) :
    TauCeti.Comodule.corestrictCoact f m ∈ LinearMap.range (g.lTensor M) :=
  TensorProduct.range_map_mono le_rfl h
    (LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor f).symm m ▸
      LinearMap.mem_range_self _ _)

namespace TauCeti.ComoduleCat

universe u v w x

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D] {f : C →ₗc[R] D}
  {r : D →ₗ[R] C}

/-- Corestriction along a coalgebra map `f` is full if `N ⊗ f` is injective for every module `N`,
for instance if `f` has a linear retraction (`full_corestrict_of_leftInverse`). -/
theorem full_corestrict_of_lTensor_injective
    (hf : ∀ (N : Type x) [AddCommMonoid N] [Module R N],
      Function.Injective (f.toLinearMap.lTensor N)) :
    (corestrict.{u, v, w, x} f).Full where
  map_surjective {M N} g := by
    let l : M →ₗ[R] N := g.toLinearMap
    have hl : l.rTensor C ∘ₗ Comodule.coact (R := R) (C := C) =
        Comodule.coact (R := R) (C := C) ∘ₗ l := by
      refine ((LinearMap.lTensor_comp_comp_eq_rTensor_comp_iff (hf N)).1 ?_).symm
      rw [← Comodule.corestrictCoact_eq_lTensor, ← Comodule.corestrictCoact_eq_lTensor]
      -- The coaction of the corestriction along `f` is `Comodule.corestrictCoact f` by definition
      -- (`Comodule.corestrict_coact`), on the same carrier.
      exact LinearMap.ext fun m ↦ (g.map_coact_apply m).symm
    -- `LinearMap.rTensor_def` gives the form of `Comodule.Hom.map_coact`.
    exact ⟨⟨l, by rwa [LinearMap.rTensor_def] at hl⟩,
      hom_ext _ _ fun m ↦ corestrict_map_apply f _ m⟩

/-- Corestriction along a coalgebra map with a linear retraction is full. -/
theorem full_corestrict_of_leftInverse (hr : Function.LeftInverse r f) :
    (corestrict.{u, v, w, x} f).Full :=
  full_corestrict_of_lTensor_injective fun N _ _ ↦ by
    rw [LinearMap.lTensor_def]
    exact (TensorProduct.leftInverse_map (f := .id) (g := .id) (fun _ ↦ rfl) hr).injective

/-- Let `f : C → D` be a coalgebra map and `V` a `D`-comodule such that `V ⊗ f ⊗ f` is injective. If
the coaction of `V` takes values in `V ⊗ f(C)`, then `V` is isomorphic to the corestriction of a
`C`-comodule. -/
theorem exists_corestrict_iso_of_map_injective (V : ComoduleCat.{u, w, x} R D)
    (hf : Function.Injective (TensorProduct.map (LinearMap.id : V →ₗ[R] V)
      (TensorProduct.map f.toLinearMap f.toLinearMap)))
    (h : ∀ v : V, Comodule.coact (R := R) (C := D) v ∈
      LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ W : ComoduleCat.{u, v, x} R C, Nonempty ((corestrict.{u, v, w, x} f).obj W ≅ V) := by
  obtain ⟨X, τ⟩ := V
  obtain ⟨σ, hσ⟩ := f.exists_corestrict_eq_of_map_injective hf h
  -- The corestriction of `(X, σ)` has carrier `X` and comodule structure `Corestrict f = τ`.
  have hX : (corestrict f).obj ⟨X, σ⟩ = ⟨X, τ⟩ := congrArg (ComoduleCat.mk X) hσ
  exact ⟨⟨X, σ⟩, ⟨eqToIso hX⟩⟩

/-- Let `f : C → D` be a coalgebra map with a linear retraction. A `D`-comodule `V` whose coaction
takes values in `V ⊗ f(C)` is isomorphic to the corestriction of a `C`-comodule. -/
theorem exists_corestrict_iso_of_leftInverse (hr : Function.LeftInverse r f)
    (V : ComoduleCat.{u, w, x} R D)
    (h : ∀ v : V, Comodule.coact (R := R) (C := D) v ∈
      LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ W : ComoduleCat.{u, v, x} R C, Nonempty ((corestrict.{u, v, w, x} f).obj W ≅ V) :=
  exists_corestrict_iso_of_map_injective V
    (TensorProduct.leftInverse_map (f := .id) (g := .id) (fun _ ↦ rfl)
      (TensorProduct.leftInverse_map hr hr)).injective h

end TauCeti.ComoduleCat
