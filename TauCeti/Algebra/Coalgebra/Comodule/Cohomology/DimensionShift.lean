/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Dimension shifting for the cohomology of comodules

Let `H` be a flat bialgebra over a commutative ring `R`, for example the coordinate ring of a flat
affine group scheme `G`, and let `V` be an `H`-comodule. The coaction is an injective morphism from
`V` into the cofree comodule `V ⊗ H`, which has no cohomology in positive degrees. Let
`cosyzygy V` be the cokernel. The long exact sequence gives isomorphisms
`Hⁿ⁺¹(H, cosyzygy V) ≅ Hⁿ⁺²(H, V)`.

So if the cohomology of all comodules vanishes in one degree `n + 1`, then it vanishes in all
degrees `m ≥ n + 1`. Thus the cohomological dimension of `G` is at most `n` if and only if
`Hⁿ⁺¹(G, V) = 0` for all representations `V`.

## Main definitions

* `TauCeti.ComoduleCat.cosyzygy`: the cokernel of the coaction `V → V ⊗ H`.
* `TauCeti.ComoduleCat.cohomologyCosyzygyIso`: the dimension shifting isomorphism.

## Main results

* `TauCeti.ComoduleCat.shortExact_cosyzygySequence`: the sequence `0 → V → V ⊗ H → cosyzygy V → 0`
  is exact.
* `TauCeti.ComoduleCat.isZero_cohomology_of_le`: vanishing in one positive degree for all comodules
  gives vanishing in all higher degrees.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.
-/

public section

open CategoryTheory Limits

universe u v w

namespace TauCeti.ComoduleCat

open Comodule Comodule.Cohomology

attribute [local instance] Comodule.cofree

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Bialgebra R H] [Module.Flat R H]
variable (V : ComoduleCat.{u, v, max v w} R H)

/-- The coaction `V → V ⊗ H`, as a morphism into the cofree comodule on `V`. -/
noncomputable def toCofree : V ⟶ cofree R H (ModuleCat.of R V) :=
  ofHom (R := R) (C := H) (Comodule.Hom.cofreeUnit (R := R) (C := H) V)

instance : Mono (toCofree V) := (forget₂ _ (ModuleCat.{max v w} R)).mono_of_mono_map
  ((ModuleCat.mono_iff_injective _).2
    (by exact Comodule.coact_injective (R := R) (C := H) (M := V)))

omit [Module.Flat R H] in
/-- The morphism `toCofree V` is the coaction of `V`. -/
theorem toCofree_apply (x : V) : toCofree V x = coact (R := R) (C := H) x :=
  (rfl)

/-- The cokernel `(V ⊗ H) / V` of the coaction `V → V ⊗ H`. -/
-- Expose the definition, because `cosyzygySequence` uses the projection to the cokernel.
@[expose]
noncomputable def cosyzygy : ComoduleCat.{u, v, max v w} R H := cokernel (toCofree V)

/-- The sequence `0 → V → V ⊗ H → cosyzygy V → 0`. -/
noncomputable abbrev cosyzygySequence : ShortComplex (ComoduleCat.{u, v, max v w} R H) :=
  ShortComplex.mk (X₃ := cosyzygy V) (toCofree V) (cokernel.π (toCofree V))
    (cokernel.condition (toCofree V))

/-- The sequence `0 → V → V ⊗ H → cosyzygy V → 0` is exact. -/
theorem shortExact_cosyzygySequence : (cosyzygySequence V).ShortExact :=
  cokernelSequence_shortExact (toCofree V)

/-- **Dimension shifting**: the connecting map `Hⁿ⁺¹(H, cosyzygy V) ≅ Hⁿ⁺²(H, V)` of the sequence
`0 → V → V ⊗ H → cosyzygy V → 0` is an isomorphism. -/
noncomputable def cohomologyCosyzygyIso (n : ℕ) :
    cohomology.{u, v, max v w} R H (cosyzygy V) (n + 1) ≅
      cohomology.{u, v, max v w} R H V (n + 2) :=
  @asIso _ _ _ _ (δ.{u, v, w} (shortExact_cosyzygySequence V) (n + 1) (n + 2) rfl)
    (isIso_δ_of_isZero.{u, v, w} (shortExact_cosyzygySequence V) (n + 1)
      (isZero_cohomology_succ_cofree.{u, v, w} R H V n)
      (isZero_cohomology_succ_cofree.{u, v, w} R H V (n + 1)))

/-- The forward map of `cohomologyCosyzygyIso` is the connecting map. -/
@[simp]
theorem cohomologyCosyzygyIso_hom (n : ℕ) : (cohomologyCosyzygyIso.{u, v, w} V n).hom =
    δ.{u, v, w} (shortExact_cosyzygySequence V) (n + 1) (n + 2) rfl :=
  (rfl)

/-- If `Hⁿ⁺¹(H, V) = 0` for all comodules `V`, then `Hᵐ(H, V) = 0` for all comodules `V` and all
`m ≥ n + 1`. -/
theorem isZero_cohomology_of_le {n : ℕ}
    (h : ∀ V : ComoduleCat.{u, v, max v w} R H, IsZero (cohomology.{u, v, max v w} R H V (n + 1)))
    {m : ℕ} (hm : n + 1 ≤ m) : IsZero (cohomology.{u, v, max v w} R H V m) := by
  induction m, hm using Nat.le_induction generalizing V with
  | base => exact h V
  | succ m hm ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact (ih (cosyzygy V)).of_iso (cohomologyCosyzygyIso V _).symm

end TauCeti.ComoduleCat
