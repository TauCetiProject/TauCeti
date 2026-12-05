/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Action of semilinear exterior algebra maps on exterior bases

When `M` and `M'` carry bases `b : Module.Basis ι R M` and `b' : Module.Basis κ R' M'` indexed by
linearly ordered types with `f (b i) = b' (j i)` for an order embedding `j : ι ↪o κ`,
`ExteriorAlgebra.semilinearMap f` maps `b.ExteriorAlgebra s` to
`b'.ExteriorAlgebra (s.map j.toEmbedding)` (`ExteriorAlgebra.semilinearMap_basis`), has explicit
coordinate formula (`ExteriorAlgebra.basis_repr_semilinearMap`), acts on
coordinates by `a` inside the range of `Finset.map j.toEmbedding`
(`ExteriorAlgebra.basis_repr_semilinearMap_map`), and vanishes outside it
(`ExteriorAlgebra.basis_repr_semilinearMap_of_notMem_range`). Without any order assumptions on
the index types, `semilinearMap f` inherits injectivity from injectivity of `a` whenever `f` sends
`b` into `b'` along an embedding `j : ι ↪ κ` (`ExteriorAlgebra.semilinearMap_injective_of_basis`),
and surjectivity from surjectivity of `a` whenever every basis vector of `b'` lies in the range
of `f` (`ExteriorAlgebra.semilinearMap_surjective_of_basis`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC) and `leanprover-community/riemann-hypothesis` (commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`), file `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.exteriorMap_formBasis` and `New.Variety.HodgeTest.repr_withIndex_map`).
-/

public section

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace ExteriorAlgebra

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

section Basis

variable {ι : Type w₁} {κ : Type w₂} [LinearOrder ι] [LinearOrder κ] (f : M →ₛₗ[a] M')
  (b : Module.Basis ι R M)

/-- If `f` sends `b` into `b'` along an order embedding `j : ι ↪o κ`, then `semilinearMap f` sends
`b.ExteriorAlgebra s` to `b'.ExteriorAlgebra (s.map j.toEmbedding)`. -/
theorem semilinearMap_basis (b' : Module.Basis κ R' M') (j : ι ↪o κ)
    (h : ∀ i, f (b i) = b' (j i)) (s : Finset ι) :
    semilinearMap f (b.ExteriorAlgebra s) = b'.ExteriorAlgebra (s.map j.toEmbedding) := by
  have hcard : (s.map j.toEmbedding).card = s.card := Finset.card_map _
  have henum : (s.orderEmbOfFin rfl).trans j = (s.map j.toEmbedding).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard (by simp)
  rw [basis_apply_ofCard b rfl, basis_apply_ofCard b' hcard, ιMulti_family, ιMulti_family,
    semilinearMap_ιMulti]
  congr 1; ext k
  simpa [Set.powersetCard.ofFinEmbEquiv_symm_apply, ← henum] using h (s.orderEmbOfFin rfl k)

/-- If `f (b i) = b' i`, `semilinearMap f` maps `b.ExteriorAlgebra s` to `b'.ExteriorAlgebra s`. -/
theorem semilinearMap_basis_self (b' : Module.Basis ι R' M') (h : ∀ i, f (b i) = b' i)
    (s : Finset ι) : semilinearMap f (b.ExteriorAlgebra s) = b'.ExteriorAlgebra s := by
  have hs : s.map (OrderIso.refl ι).toOrderEmbedding.toEmbedding = s := by ext; simp
  simpa [hs] using semilinearMap_basis f b b' (OrderIso.refl ι).toOrderEmbedding h s

/-- If `f (b i) = b' (j i)` for an order embedding `j`, the representation of `semilinearMap f x`
in `b'.ExteriorAlgebra` is obtained by applying `a` to the coordinates of `b.ExteriorAlgebra.repr x`
and embedding their indices along `Finset.map j.toEmbedding`. -/
theorem basis_repr_semilinearMap (b' : Module.Basis κ R' M') (j : ι ↪o κ)
    (h : ∀ i, f (b i) = b' (j i)) (x : ExteriorAlgebra R M) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) =
      Finsupp.embDomain (Finset.mapEmbedding j.toEmbedding).toEmbedding
        (Finsupp.mapRange a (map_zero a) (b.ExteriorAlgebra.repr x)) := by
  ext t
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [← b.ExteriorAlgebra.linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  simp only [semilinearMap_smul, semilinearMap_basis f b b' j h, map_sum, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_boole]
  by_cases ht : ∃ s : Finset ι, s.map j.toEmbedding = t
  · rcases ht with ⟨s, rfl⟩
    rw [Finset.sum_eq_single s]
    · simpa [Finset.mapEmbedding_apply] using
        (Finsupp.embDomain_apply_self (Finset.mapEmbedding j.toEmbedding).toEmbedding
          (Finsupp.mapRange a (map_zero a) (b.ExteriorAlgebra.repr x)) s).symm
    · exact fun _ _ hts ↦ ite_eq_right fun hmap ↦
        (hts (Finset.map_injective j.toEmbedding hmap)).elim
    · exact fun hs ↦ by simp [Finsupp.notMem_support_iff.mp hs]
  · rw [Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun hmap ↦ (ht ⟨s, hmap⟩).elim]
    exact (Finsupp.embDomain_of_notMem_range _ _ _
      (by simpa [Finset.mapEmbedding_apply] using ht)).symm

/-- If `f (b i) = b' (j i)` for an order embedding `j`, the `(s.map j.toEmbedding)`-coordinate of
`semilinearMap f x` in `b'.ExteriorAlgebra` is `a` applied to the `s`-coordinate of `x`. -/
theorem basis_repr_semilinearMap_map (b' : Module.Basis κ R' M') (j : ι ↪o κ)
    (h : ∀ i, f (b i) = b' (j i)) (x : ExteriorAlgebra R M) (s : Finset ι) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) (s.map j.toEmbedding) =
      a (b.ExteriorAlgebra.repr x s) := by
  rw [basis_repr_semilinearMap f b b' j h]
  simpa [Finset.mapEmbedding_apply] using
    Finsupp.embDomain_apply_self (Finset.mapEmbedding j.toEmbedding).toEmbedding
      (Finsupp.mapRange a (map_zero a) (b.ExteriorAlgebra.repr x)) s

/-- If `f (b i) = b' (j i)` for an order embedding `j`, `semilinearMap f x` has zero coordinate in
`b'.ExteriorAlgebra` at every `t ∉ Set.range (Finset.map j.toEmbedding)`. -/
theorem basis_repr_semilinearMap_of_notMem_range (b' : Module.Basis κ R' M') (j : ι ↪o κ)
    (h : ∀ i, f (b i) = b' (j i)) (x : ExteriorAlgebra R M) {t : Finset κ}
    (ht : t ∉ Set.range (Finset.map j.toEmbedding)) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) t = 0 := by
  rw [basis_repr_semilinearMap f b b' j h]
  exact Finsupp.embDomain_of_notMem_range _ _ _ (by simpa [Finset.mapEmbedding_apply] using ht)

/-- If `f (b i) = b' i` for all `i`, `semilinearMap f` acts coordinatewise by `a`. -/
theorem basis_repr_semilinearMap_self (b' : Module.Basis ι R' M') (h : ∀ i, f (b i) = b' i)
    (x : ExteriorAlgebra R M) (s : Finset ι) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) s = a (b.ExteriorAlgebra.repr x s) := by
  have hs : s.map (OrderIso.refl ι).toOrderEmbedding.toEmbedding = s := by ext; simp
  simpa [hs] using basis_repr_semilinearMap_map f b b' (OrderIso.refl ι).toOrderEmbedding h x s

end Basis

section BasisProperties

/-- If `a` is injective and `f (b i) = b' (j i)` for an embedding `j : ι ↪ κ`, then
`semilinearMap f` is injective. -/
theorem semilinearMap_injective_of_basis {ι : Type w₁} {κ : Type w₂} (f : M →ₛₗ[a] M')
    (b : Module.Basis ι R M) (b' : Module.Basis κ R' M') (j : ι ↪ κ)
    (h : ∀ i, f (b i) = b' (j i)) (ha : Function.Injective a) :
    Function.Injective (semilinearMap f) := by
  classical
  -- `Module.Basis.ExteriorAlgebra` requires linear orders on the index types, whereas the
  -- conclusion is order-independent; choose a well-order on `κ` and pull it back along `j`.
  let : LinearOrder κ := WellOrderingRel.isWellOrder.linearOrder
  let : LinearOrder ι := LinearOrder.lift' j j.injective
  -- `j i₁ ≤ j i₂ ↔ i₁ ≤ i₂` holds by definition of `LinearOrder.lift'`.
  let j' : ι ↪o κ := OrderEmbedding.ofMapLEIff j (fun _ _ ↦ Iff.rfl)
  intro x y hxy
  apply b.ExteriorAlgebra.repr.injective; ext s; apply ha
  rw [← basis_repr_semilinearMap_map f b b' j' h x s,
    ← basis_repr_semilinearMap_map f b b' j' h y s, hxy]

/-- If `a` is surjective and every basis vector `b' k` lies in the range of `f`, then
`semilinearMap f` is surjective. -/
theorem semilinearMap_surjective_of_basis {κ : Type w₂} (f : M →ₛₗ[a] M')
    (b' : Module.Basis κ R' M') (h : ∀ k, b' k ∈ Set.range f) (ha : Function.Surjective a) :
    Function.Surjective (semilinearMap f) := by
  have : RingHomSurjective a := ⟨ha⟩
  exact semilinearMap_surjective f ha (f.surjective_of_span_range_eq_top b'.span_eq h)

end BasisProperties

end ExteriorAlgebra
