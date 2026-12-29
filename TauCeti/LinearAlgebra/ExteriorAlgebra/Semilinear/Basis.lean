/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Semilinear exterior algebra maps on bases

For a ring homomorphism `a : R →+* R'` between commutative rings and an `a`-semilinear map
`f : M →ₛₗ[a] M'`, this file records the compatibility of `ExteriorAlgebra.semilinearMap f` with
exterior-power bases `Module.Basis.ExteriorAlgebra`:

* `ExteriorAlgebra.semilinearMap_basis`: if `f` sends a basis `b` along an order embedding `j` into
  a basis `b'`, then `semilinearMap f` maps the exterior basis element `b.ExteriorAlgebra s` to
  `b'.ExteriorAlgebra (s.map j.toEmbedding)`.
* `ExteriorAlgebra.repr_semilinearMap_apply`: if `f` sends a basis `b` to a basis `b'` with the same
  linearly ordered index set, then `semilinearMap f` transforms exterior-basis coordinates by `a`.
* `ExteriorAlgebra.repr_semilinearMap_apply_of_orderEmbedding`: the same if `f` sends some members
  of the basis `b` to `b'` and the others to zero.

As an application, `ExteriorAlgebra.semilinearMap_injective_of_linearIndependent` shows that
`semilinearMap f` is injective if `a` is injective, `R'` is a domain and `f` maps a spanning family
of `M` to a linearly independent family.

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
  have hF : semilinearMapLinear f = b.ExteriorAlgebra.semilinearMap a b'.ExteriorAlgebra :=
    b.ExteriorAlgebra.ext fun t ↦ by
      have h_form : semilinearMap f (b.ExteriorAlgebra t) = b'.ExteriorAlgebra t :=
        (semilinearMap_basis f b b' (RelEmbedding.refl _) h_basis t).trans
          (congrArg _ Finset.map_refl)
      rw [semilinearMapLinear_apply]
      exact h_form.trans (Module.Basis.semilinearMap_apply_self a b.ExteriorAlgebra
        b'.ExteriorAlgebra t).symm
  rw [← semilinearMapLinear_apply f x, hF,
    Module.Basis.repr_semilinearMap_apply a b.ExteriorAlgebra b'.ExteriorAlgebra x s]

/-- Suppose that a semilinear map `f : M →ₛₗ[a] M'` carries the members of a basis `b` with index in
the range of an order embedding `e` to a basis `b'`, and the other members to zero. Then the
exterior-basis coordinates of `ExteriorAlgebra.semilinearMap f x` are the images under `a` of the
coordinates of `x` at the subsets of the range of `e`. -/
theorem repr_semilinearMap_apply_of_orderEmbedding {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (f : M →ₛₗ[a] M') (b : Module.Basis ι R M) (b' : Module.Basis κ R' M') (e : κ ↪o ι)
    (h_basis : ∀ i, f (b (e i)) = b' i) (h_zero : ∀ j ∉ Set.range e, f (b j) = 0)
    (x : ExteriorAlgebra R M) (s : Finset κ) :
    b'.ExteriorAlgebra.repr (semilinearMap f x) s =
      a (b.ExteriorAlgebra.repr x (s.map e.toEmbedding)) := by
  classical
  obtain ⟨c, rfl⟩ := b.ExteriorAlgebra.repr.symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, _root_.add_apply, hc, hd]
  | single t r =>
    rw [b.ExteriorAlgebra.repr_symm_single, semilinearMap_smul, map_smul, _root_.smul_apply]
    by_cases ht : (t : Set ι) ⊆ Set.range e
    · obtain ⟨t, rfl⟩ : ∃ t' : Finset κ, t'.map e.toEmbedding = t := by
        refine ⟨t.preimage e e.injective.injOn, Finset.coe_injective ?_⟩
        rw [Finset.coe_map, Finset.coe_preimage]
        exact Set.image_preimage_eq_of_subset ht
      have h : semilinearMap f (b.ExteriorAlgebra (t.map e.toEmbedding)) =
          b'.ExteriorAlgebra t := by
        rw [b.exteriorAlgebra_eq_prod_map_sort, b'.exteriorAlgebra_eq_prod_map_sort, map_list_prod,
          ← StrictMonoOn.map_finsetSort (f := e.toEmbedding) t (e.strictMono.strictMonoOn _)]
        simp only [List.map_map]
        exact congrArg List.prod (List.map_congr_left fun i _ ↦ by simp [h_basis])
      rw [h, b'.ExteriorAlgebra.repr_self]
      by_cases hts : t = s <;> simp [hts]
    · obtain ⟨j, hj, hje⟩ := Set.not_subset.1 ht
      have h : semilinearMap f (b.ExteriorAlgebra t) = 0 := by
        rw [b.exteriorAlgebra_eq_prod_map_sort, map_list_prod]
        simp only [List.map_map]
        exact List.prod_eq_zero (List.mem_map.2 ⟨j, by simpa using hj, by simp [h_zero j hje]⟩)
      have hts : t ≠ s.map e.toEmbedding := by
        rintro rfl
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hj)
        exact hje ⟨i, rfl⟩
      simp [h, hts]

/-- The case of `ExteriorAlgebra.semilinearMap_injective_of_linearIndependent` where the target is a
vector space. -/
private theorem semilinearMap_injective_of_field {R K N N' ι : Type*} [CommRing R] [Field K]
    [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module K N'] {σ : R →+* K}
    (hσ : Function.Injective σ) (f : N →ₛₗ[σ] N') {v : ι → N}
    (hv : Submodule.span R (Set.range v) = ⊤) (h : LinearIndependent K (f ∘ v)) :
    Function.Injective (semilinearMap f) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hli : LinearIndependent R v := by
    refine linearIndependent_iff.2 fun c hc ↦ Finsupp.ext fun i ↦ hσ ?_
    have h0 : Finsupp.linearCombination K (f ∘ v) (c.mapRange σ (map_zero σ)) = 0 := by
      rw [← map_zero f, ← hc, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
      simp
    simpa using DFunLike.congr_fun (linearIndependent_iff.1 h _ h0) i
  -- A retraction of the span of the images reduces to a map sending a basis to a basis.
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K (f ∘ v)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h)
  have hgf (i : ι) : (g ∘ₛₗ f) (Module.Basis.mk hli hv.ge i) = Finsupp.basisSingleOne i := by
    simpa using LinearMap.congr_fun hg (Finsupp.single i 1)
  refine Function.Injective.of_comp (f := semilinearMap g) fun x y hxy ↦ ?_
  simp only [Function.comp_apply, ← semilinearMap_comp_apply] at hxy
  refine (Module.Basis.mk hli hv.ge).ExteriorAlgebra.repr.injective (Finsupp.ext fun s ↦ hσ ?_)
  rw [← repr_semilinearMap_apply _ _ _ hgf, hxy, repr_semilinearMap_apply _ _ _ hgf]

/-- Let `σ : R → R'` be an injective homomorphism into a domain and `f : N → N'` a `σ`-semilinear
map. If the images under `f` of a spanning family of `N` are linearly independent over `R'`, then
the induced map of exterior algebras is injective. -/
theorem semilinearMap_injective_of_linearIndependent {R R' N N' ι : Type*} [CommRing R]
    [CommRing R'] [IsDomain R'] [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module R' N']
    {σ : R →+* R'} (hσ : Function.Injective σ) (f : N →ₛₗ[σ] N') {v : ι → N}
    (hv : Submodule.span R (Set.range v) = ⊤) (h : LinearIndependent R' (f ∘ v)) :
    Function.Injective (semilinearMap f) := by
  let l := LocalizedModule.mkLinearMap (nonZeroDivisors R') N'
  let τ := algebraMap R' (FractionRing R')
  let g : N' →ₛₗ[τ] LocalizedModule (nonZeroDivisors R') N' :=
    { toFun := l
      map_add' := map_add l
      map_smul' r x := by rw [map_smul, algebraMap_smul] }
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  have hli : LinearIndependent (FractionRing R') (l ∘ (f ∘ v)) :=
    h.of_isLocalizedModule (FractionRing R') (nonZeroDivisors R') l
  have hτ : Function.Injective τ := IsFractionRing.injective R' (FractionRing R')
  have hτσ : Function.Injective (τ.comp σ) := fun _ _ h ↦ hσ (hτ h)
  have hg := semilinearMap_injective_of_field hτσ (g.comp f) hv hli
  refine Function.Injective.of_comp (f := semilinearMap g) fun x y hxy ↦ hg ?_
  simpa only [Function.comp_apply, ← semilinearMap_comp_apply] using hxy

end ExteriorAlgebra
