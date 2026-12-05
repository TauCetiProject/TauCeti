/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear exterior algebra maps on bases

For a ring homomorphism `a : R →+* R'` between commutative rings and an `a`-semilinear map
`f : M →ₛₗ[a] M'`, this file records the compatibility of `ExteriorAlgebra.semilinearMap f` with
`ExteriorAlgebra.ιMulti` and with exterior-power bases `Module.Basis.ExteriorAlgebra`:

* `ExteriorAlgebra.semilinearMap_ιMulti`: `semilinearMap f` commutes with `ExteriorAlgebra.ιMulti`.
* `ExteriorAlgebra.semilinearMap_basis`: if `f` sends a basis `b` along an order embedding `j` into
  a basis `b'`, then `semilinearMap f` maps the exterior basis element `b.ExteriorAlgebra s` to
  `b'.ExteriorAlgebra (s.map j.toEmbedding)`.
* `ExteriorAlgebra.repr_semilinearMap_apply`: if `f` sends a basis `b` to a basis `b'` with the same
  linearly ordered index set, then `semilinearMap f` transforms exterior-basis coordinates by `a`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.exteriorMap_formBasis`, `New.Variety.HodgeTest.repr_withIndex_map`).
-/

public section

namespace ExteriorAlgebra

universe u₁ u₂ v₁ v₂

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R' M'] {a : R →+* R'}

/-- `ExteriorAlgebra.semilinearMap f` commutes with `ExteriorAlgebra.ιMulti`. -/
@[simp]
theorem semilinearMap_ιMulti (f : M →ₛₗ[a] M') (n : ℕ) (v : Fin n → M) :
    semilinearMap f (ιMulti R n v) = ιMulti R' n (f ∘ v) := by
  simp only [ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def, semilinearMap_ι]

/-- A semilinear map sending a basis `b` along an order embedding `j` into a basis `b'` maps the
exterior basis wedge form of `s` to the exterior basis wedge form of `s.map j`. -/
theorem semilinearMap_basis {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (f : M →ₛₗ[a] M') (b : Module.Basis ι R M) (b' : Module.Basis κ R' M')
    (j : ι ↪o κ) (h_basis : ∀ i : ι, f (b i) = b' (j i)) (s : Finset ι) :
    semilinearMap f (b.ExteriorAlgebra s) = b'.ExteriorAlgebra (s.map j.toEmbedding) := by
  have h_card : (s.map j.toEmbedding).card = s.card := Finset.card_map _
  have h_enum : (s.orderEmbOfFin rfl).trans j = (s.map j.toEmbedding).orderEmbOfFin h_card :=
    Finset.orderEmbOfFin_unique' h_card (by simp)
  rw [ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.basis_apply_ofCard _ h_card,
    semilinearMap_ιMulti]
  congr 1
  ext t
  have h_val : ((s.map j.toEmbedding).orderEmbOfFin h_card) t = j ((s.orderEmbOfFin rfl) t) := by
    rw [← h_enum, RelEmbedding.trans_apply]
  simp only [Function.comp_apply, h_basis,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.ofCard, h_val]

/-- If a semilinear map `f : M →ₛₗ[a] M'` carries a basis `b` to a basis `b'` with the same
linearly ordered index set, then `ExteriorAlgebra.semilinearMap f` acts on exterior-basis
coordinates by applying `a`. -/
theorem repr_semilinearMap_apply {ι : Type*} [LinearOrder ι]
    (f : M →ₛₗ[a] M') (b : Module.Basis ι R M) (b' : Module.Basis ι R' M')
    (h_basis : ∀ i : ι, f (b i) = b' i) (x : ExteriorAlgebra R M) (s : Finset ι) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) s = a (b.ExteriorAlgebra.repr x s) := by
  let F : ExteriorAlgebra R M →ₛₗ[a] ExteriorAlgebra R' M' :=
    { toFun := semilinearMap f
      map_add' := map_add (semilinearMap f)
      map_smul' := semilinearMap_smul f }
  have hF : F = b.ExteriorAlgebra.semilinearMap a b'.ExteriorAlgebra :=
    b.ExteriorAlgebra.ext fun t ↦ by
      have h_form : semilinearMap f (b.ExteriorAlgebra t) = b'.ExteriorAlgebra t :=
        (semilinearMap_basis f b b' (RelEmbedding.refl _) h_basis t).trans
          (congrArg _ Finset.map_refl)
      exact h_form.trans (Module.Basis.semilinearMap_apply_self a b.ExteriorAlgebra
        b'.ExteriorAlgebra t).symm
  exact (congrFun (congrArg DFunLike.coe (congrArg b'.ExteriorAlgebra.repr
    (DFunLike.congr_fun hF x))) s).trans
    (Module.Basis.repr_semilinearMap_apply a b.ExteriorAlgebra b'.ExteriorAlgebra x s)

end ExteriorAlgebra
