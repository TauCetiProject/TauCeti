/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic

/-!
# Action of semilinear exterior algebra maps on exterior powers and bases

For a ring homomorphism `a : R →+* R'` between commutative rings and an `a`-semilinear map
`f : M →ₛₗ[a] M'`, `ExteriorAlgebra.semilinearMap f : ⋀[R] M →+* ⋀[R'] M'` maps wedge products
`ιMulti R d v` to `ιMulti R' d (f ∘ v)` (`ExteriorAlgebra.semilinearMap_ιMulti`), hence preserves
`⋀[R]^d M` (`ExteriorAlgebra.semilinearMap_mem_exteriorPower`) and induces an `a`-semilinear map
`ExteriorAlgebra.semilinearMapExteriorPower f d`.

When `M` and `M'` carry bases `b : Module.Basis ι R M` and `b' : Module.Basis κ R' M'` indexed by
linearly ordered types with `f (b i) = b' (j i)` for an order embedding `j : ι ↪o κ`,
`semilinearMap f` maps `b.ExteriorAlgebra s` to `b'.ExteriorAlgebra (s.map j.toEmbedding)`
(`ExteriorAlgebra.semilinearMap_basis`), acts on coordinates by `a` inside the range of
`Finset.map j.toEmbedding` (`ExteriorAlgebra.basis_repr_semilinearMap_map`), and vanishes outside it
(`ExteriorAlgebra.basis_repr_semilinearMap_of_notMem_range`). Consequently, `semilinearMap f`
inherits injectivity from `a`, and surjectivity and bijectivity when `j` is an order isomorphism.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC) and `leanprover-community/riemann-hypothesis` (commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`), file `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.exteriorMap_iotaMulti`, `New.Variety.exteriorMap_formBasis`, and
`New.Variety.HodgeTest.repr_withIndex_map`).
-/

public section

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace ExteriorAlgebra

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

section ExteriorPower

/-- `semilinearMap f` sends the `d`-fold wedge `ιMulti R d v` to `ιMulti R' d (f ∘ v)`. -/
@[simp]
theorem semilinearMap_ιMulti (f : M →ₛₗ[a] M') {d : ℕ} (v : Fin d → M) :
    semilinearMap f (ιMulti R d v) = ιMulti R' d (f ∘ v) := by
  simp [ιMulti_apply, map_list_prod, Function.comp_def]

/-- `semilinearMap f` maps the `d`-th exterior power `⋀[R]^d M` into `⋀[R']^d M'`. -/
theorem semilinearMap_mem_exteriorPower (f : M →ₛₗ[a] M') {d : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^d M) : semilinearMap f x ∈ ⋀[R']^d M' := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r _ _ hu ↦ by rw [semilinearMap_smul]; exact Submodule.smul_mem _ (a r) hu) hx
  rintro _ ⟨v, rfl⟩
  rw [semilinearMap_ιMulti]
  exact Submodule.subset_span ⟨f ∘ v, rfl⟩

/-- The `a`-semilinear map `(⋀[R]^d M) →ₛₗ[a] (⋀[R']^d M')` induced by `f : M →ₛₗ[a] M'`. -/
noncomputable def semilinearMapExteriorPower (f : M →ₛₗ[a] M') (d : ℕ) :
    (⋀[R]^d M) →ₛₗ[a] (⋀[R']^d M') where
  toFun x := ⟨semilinearMap f x.val, semilinearMap_mem_exteriorPower f x.property⟩
  map_add' x y := Subtype.ext (map_add (semilinearMap f) x.val y.val)
  map_smul' r x := Subtype.ext (semilinearMap_smul f r x.val)

/-- Evaluating `semilinearMapExteriorPower f d` commutes with coercion to `ExteriorAlgebra`. -/
@[simp]
theorem coe_semilinearMapExteriorPower (f : M →ₛₗ[a] M') (d : ℕ) (x : ⋀[R]^d M) :
    (semilinearMapExteriorPower f d x : ExteriorAlgebra R' M') = semilinearMap f x.val := by rfl

/-- `semilinearMapExteriorPower f d` sends `exteriorPower.ιMulti R d v` to
`exteriorPower.ιMulti R' d (f ∘ v)`. -/
@[simp]
theorem semilinearMapExteriorPower_ιMulti (f : M →ₛₗ[a] M') (d : ℕ) (v : Fin d → M) :
    semilinearMapExteriorPower f d (exteriorPower.ιMulti R d v) =
      exteriorPower.ιMulti R' d (f ∘ v) := by exact Subtype.ext (semilinearMap_ιMulti f v)

end ExteriorPower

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
  simpa [Set.powersetCard.ofFinEmbEquiv, ← henum] using h (s.orderEmbOfFin rfl k)

/-- If `f (b i) = b' i`, `semilinearMap f` maps `b.ExteriorAlgebra s` to `b'.ExteriorAlgebra s`. -/
theorem semilinearMap_basis_self (b' : Module.Basis ι R' M') (h : ∀ i, f (b i) = b' i)
    (s : Finset ι) : semilinearMap f (b.ExteriorAlgebra s) = b'.ExteriorAlgebra s := by
  have hs : s.map (OrderIso.refl ι).toOrderEmbedding.toEmbedding = s := by ext; simp
  simpa [hs] using semilinearMap_basis f b b' (OrderIso.refl ι).toOrderEmbedding h s

/-- If `f (b i) = b' (j i)` for an order embedding `j`, the `(s.map j.toEmbedding)`-coordinate of
`semilinearMap f x` in `b'.ExteriorAlgebra` is `a` applied to the `s`-coordinate of `x`. -/
theorem basis_repr_semilinearMap_map (b' : Module.Basis κ R' M') (j : ι ↪o κ)
    (h : ∀ i, f (b i) = b' (j i)) (x : ExteriorAlgebra R M) (s : Finset ι) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) (s.map j.toEmbedding) =
      a (b.ExteriorAlgebra.repr x s) := by
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [← b.ExteriorAlgebra.linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  simp only [semilinearMap_smul, semilinearMap_basis f b b' j h, map_sum, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_boole]
  rw [Finset.sum_eq_single s]
  · simp
  · exact fun _ _ hts ↦ ite_eq_right fun hmap ↦ (hts (Finset.map_injective j.toEmbedding hmap)).elim
  · exact fun hs ↦ by simp [Finsupp.notMem_support_iff.mp hs]

/-- If `f (b i) = b' (j i)` for an order embedding `j`, `semilinearMap f x` has zero coordinate in
`b'.ExteriorAlgebra` at every `t ∉ Set.range (Finset.map j.toEmbedding)`. -/
theorem basis_repr_semilinearMap_of_notMem_range (b' : Module.Basis κ R' M') (j : ι ↪o κ)
    (h : ∀ i, f (b i) = b' (j i)) (x : ExteriorAlgebra R M) {t : Finset κ}
    (ht : t ∉ Set.range (Finset.map j.toEmbedding)) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) t = 0 := by
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [← b.ExteriorAlgebra.linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  simp only [semilinearMap_smul, semilinearMap_basis f b b' j h, map_sum, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_boole]
  exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun hmap ↦ (ht ⟨s, hmap⟩).elim

/-- If `f (b i) = b' i` for all `i`, `semilinearMap f` acts coordinatewise by `a`. -/
theorem basis_repr_semilinearMap_self (b' : Module.Basis ι R' M') (h : ∀ i, f (b i) = b' i)
    (x : ExteriorAlgebra R M) (s : Finset ι) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) s = a (b.ExteriorAlgebra.repr x s) := by
  have hs : s.map (OrderIso.refl ι).toOrderEmbedding.toEmbedding = s := by ext; simp
  simpa [hs] using basis_repr_semilinearMap_map f b b' (OrderIso.refl ι).toOrderEmbedding h x s

/-- If `a` is injective and `f (b i) = b' (j i)`, `semilinearMap f` is injective. -/
theorem semilinearMap_injective_of_basis (b' : Module.Basis κ R' M') (j : ι ↪o κ)
    (h : ∀ i, f (b i) = b' (j i)) (ha : Function.Injective a) :
    Function.Injective (semilinearMap f) := by
  intro x y hxy
  apply b.ExteriorAlgebra.repr.injective; ext s; apply ha
  rw [← basis_repr_semilinearMap_map f b b' j h x s,
    ← basis_repr_semilinearMap_map f b b' j h y s, hxy]

/-- If `a` is surjective and `f (b i) = b' (j i)` for `j : ι ≃o κ`, `semilinearMap f` is onto. -/
theorem semilinearMap_surjective_of_basis (b' : Module.Basis κ R' M') (j : ι ≃o κ)
    (h : ∀ i, f (b i) = b' (j i)) (ha : Function.Surjective a) :
    Function.Surjective (semilinearMap f) := by
  intro y
  rw [← b'.ExteriorAlgebra.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Subring.sum_mem (semilinearMap f).range fun t _ ↦ ?_
  obtain ⟨r, hr⟩ := ha (b'.ExteriorAlgebra.repr y t)
  refine ⟨r • b.ExteriorAlgebra (t.map j.symm.toEmbedding), ?_⟩
  rw [semilinearMap_smul, semilinearMap_basis f b b' j.toOrderEmbedding h, hr, Finset.map_map]
  have hcomp :
      j.symm.toEmbedding.trans j.toOrderEmbedding.toEmbedding = Function.Embedding.refl κ :=
    Function.Embedding.ext fun k ↦ j.apply_symm_apply k
  rw [hcomp, Finset.map_refl]

/-- If `a` is bijective and `f (b i) = b' (j i)` (`j : ι ≃o κ`), `semilinearMap f` is bijective. -/
theorem semilinearMap_bijective_of_basis (b' : Module.Basis κ R' M') (j : ι ≃o κ)
    (h : ∀ i, f (b i) = b' (j i)) (ha : Function.Bijective a) :
    Function.Bijective (semilinearMap f) :=
  ⟨semilinearMap_injective_of_basis f b b' j.toOrderEmbedding h ha.injective,
    semilinearMap_surjective_of_basis f b b' j h ha.surjective⟩

end Basis

end ExteriorAlgebra
