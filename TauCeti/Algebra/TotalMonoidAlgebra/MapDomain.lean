/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TotalMonoidAlgebra.Basic

/-!
# Changing the exponents of formal series

A map with finite fibres pushes a series forward by summing its coefficients over each fibre.
For a monoid homomorphism between monoids with finite decompositions this respects convolution.
In particular, extending by zero along a submonoid inclusion embeds the smaller series algebra,
and presenting an exponent monoid by a surjection with finite fibres presents its series algebra
as a quotient. No grading or support bound is required.

* `TotalMonoidAlgebra.mapDomain` is the fibre sum, following `MonoidAlgebra.mapDomain`.
* `TotalMonoidAlgebra.mapDomainAlgHom` bundles it as an algebra homomorphism.
* `TotalMonoidAlgebra.domCongr` transports series along an isomorphism of exponents.

The additive versions live in `TotalAddMonoidAlgebra`.
-/

public section

open Finset Function

namespace TotalMonoidAlgebra

variable {R S T M N P : Type*} [Semiring S]

section Function

variable (f : M → N) (hf : ∀ n, (f ⁻¹' {n}).Finite)

/-- Push a series forward by adding the coefficients in each fibre. -/
@[to_additive /-- Push a series forward by adding the coefficients in each fibre. -/]
noncomputable def mapDomain (x : S⟦M⟧) : S⟦N⟧ :=
  ofCoeff fun n ↦ ∑ m ∈ (hf n).toFinset, x.coeff m

@[to_additive (attr := simp)]
theorem coeff_mapDomain (x : S⟦M⟧) (n : N) :
    (mapDomain f hf x).coeff n = ∑ m ∈ (hf n).toFinset, x.coeff m := (rfl)

@[to_additive (attr := simp)]
theorem mapDomain_zero : mapDomain f hf (0 : S⟦M⟧) = 0 := by
  ext
  simp

@[to_additive]
theorem mapDomain_add (x y : S⟦M⟧) :
    mapDomain f hf (x + y) = mapDomain f hf x + mapDomain f hf y := by
  ext
  simp [sum_add_distrib]

@[to_additive (attr := simp)]
theorem mapDomain_single [DecidableEq M] [DecidableEq N] (m : M) (s : S) :
    mapDomain f hf (single m s) = single (f m) s := by
  ext n
  simp [coeff_single, Pi.single_apply, eq_comm]

/-- Outside the image all coefficients vanish. -/
@[to_additive /-- Outside the image all coefficients vanish. -/]
theorem coeff_mapDomain_of_notMem_range (x : S⟦M⟧) {n : N} (hn : n ∉ Set.range f) :
    (mapDomain f hf x).coeff n = 0 := by
  rw [coeff_mapDomain]
  exact sum_eq_zero fun m hm ↦ (hn ⟨m, (hf n).mem_toFinset.mp hm⟩).elim

/-- An injective exponent map preserves every coefficient at its image. -/
@[to_additive /-- An injective exponent map preserves every coefficient at its image. -/]
theorem coeff_mapDomain_of_injective (hi : Injective f) (x : S⟦M⟧) (m : M) :
    (mapDomain f hf x).coeff (f m) = x.coeff m := by
  rw [coeff_mapDomain, sum_eq_single_of_mem m (by simp)]
  exact fun a ha hne ↦ (hne (hi ((hf _).mem_toFinset.mp ha))).elim

/-- Extension by zero is injective. -/
@[to_additive /-- Extension by zero is injective. -/]
theorem mapDomain_injective (hi : Injective f) :
    Injective (mapDomain f hf : S⟦M⟧ → S⟦N⟧) := by
  intro x y h
  ext m
  rw [← coeff_mapDomain_of_injective f hf hi, h, coeff_mapDomain_of_injective f hf hi]

/-- A series lifts along a surjection by placing each coefficient on a chosen representative. -/
@[to_additive /-- A series lifts along a surjection by placing each coefficient on a chosen
representative. -/]
theorem mapDomain_surjective (hs : Surjective f) :
    Surjective (mapDomain f hf : S⟦M⟧ → S⟦N⟧) := by
  classical
  obtain ⟨g, hg⟩ := hs.hasRightInverse
  intro y
  refine ⟨ofCoeff fun m ↦ if g (f m) = m then y.coeff (f m) else 0, ?_⟩
  ext n
  rw [coeff_mapDomain, sum_eq_single_of_mem (g n) (by simp [hg n])]
  · simp [hg n]
  · intro m hm hne
    have h : f m = n := (hf n).mem_toFinset.mp hm
    simp [h, Ne.symm hne]

@[to_additive (attr := simp)]
theorem mapDomain_id (x : S⟦M⟧) :
    mapDomain id (fun m ↦ Set.finite_singleton m) x = x := by
  ext m
  exact coeff_mapDomain_of_injective id _ injective_id x m

/-- Successive fibre sums agree with summation over the composite fibre. -/
@[to_additive /-- Successive fibre sums agree with summation over the composite fibre. -/]
theorem mapDomain_mapDomain (g : N → P) (hg : ∀ p, (g ⁻¹' {p}).Finite) (x : S⟦M⟧) :
    mapDomain g hg (mapDomain f hf x) =
      mapDomain (g ∘ f) (fun p ↦ (hg p).preimage' fun n _ ↦ hf n) x := by
  ext p
  simp only [coeff_mapDomain, sum_sigma']
  refine sum_bij' (fun a _ ↦ a.2) (fun m _ ↦ ⟨f m, m⟩) ?_ ?_ ?_ (by intros; rfl)
    (by intros; rfl)
  · rintro ⟨n, m⟩ h
    simp only [mem_sigma, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff] at h ⊢
    exact (congrArg g h.2).trans h.1
  · simp
  · rintro ⟨n, m⟩ h
    have hm : f m = n := (hf n).mem_toFinset.mp (mem_sigma.mp h).2
    simp [hm]

/-- Coefficient change commutes with finite fibre sums. -/
@[to_additive /-- Coefficient change commutes with finite fibre sums. -/]
theorem map_mapDomain [Semiring T] (ρ : S →+ T) (x : S⟦M⟧) :
    map ρ (mapDomain f hf x) = mapDomain f hf (map ρ x) := by
  ext
  simp [map_sum]

end Function

section Multiplication

variable [Mul M] [Mul N] [HasMulAntidiagonal M] [HasMulAntidiagonal N]

/-- Pushing forward commutes with convolution. Each pair of source exponents contributes once,
grouped either by its product or by the pair of its images. -/
@[to_additive (dont_translate := S) mapDomain_mul
/-- Pushing forward commutes with convolution. Each pair of source exponents
contributes once, grouped either by its sum or by the pair of its images. -/]
theorem mapDomain_mul {F : Type*} [FunLike F M N] [MulHomClass F M N]
    (f : F) (hf : ∀ n, (f ⁻¹' {n}).Finite) (x y : S⟦M⟧) :
    mapDomain f hf (x * y) = mapDomain f hf x * mapDomain f hf y := by
  ext n
  simp only [coeff_mul, coeff_mapDomain, sum_mul_sum]
  simp_rw [← sum_product']
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ ↦ ⟨(f a.2.1, f a.2.2), a.2⟩)
    (fun b _ ↦ ⟨b.2.1 * b.2.2, b.2⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals
    rintro ⟨a, b, c⟩ h
    simp only [mem_sigma, mem_product, mem_mulAntidiagonal, Set.Finite.mem_toFinset,
      Set.mem_preimage, Set.mem_singleton_iff] at h ⊢
    grind

end Multiplication

section Algebra

variable [Monoid M] [Monoid N] [Monoid P] [HasMulAntidiagonal M] [HasMulAntidiagonal N]
  [HasMulAntidiagonal P] [DecidableEq M] [DecidableEq N] [DecidableEq P]
  (f : M →* N) (hf : ∀ n, (f ⁻¹' {n}).Finite)

/-- On finitely supported series, pushing forward agrees with the monoid algebra map. -/
@[to_additive (attr := simp) (dont_translate := S)
/-- On finitely supported series, pushing forward agrees with the additive monoid algebra map. -/]
theorem mapDomain_ofMonoidAlgebraRingHom (f : M → N) (hf : ∀ n, (f ⁻¹' {n}).Finite)
    (x : MonoidAlgebra S M) :
    mapDomain f hf (ofMonoidAlgebraRingHom x) =
      ofMonoidAlgebraRingHom (MonoidAlgebra.mapDomain f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mapDomain_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single m s => simp

variable (R) [CommSemiring R] [Algebra R S]

/-- The algebra homomorphism summing series coefficients along a monoid homomorphism with
finite fibres. -/
@[to_additive (dont_translate := R S)
/-- The algebra homomorphism summing series coefficients along an additive monoid homomorphism
with finite fibres. -/]
noncomputable def mapDomainAlgHom : S⟦M⟧ →ₐ[R] S⟦N⟧ where
  toFun := mapDomain f hf
  map_zero' := mapDomain_zero f hf
  map_add' := mapDomain_add f hf
  map_one' := by simp [one_def]
  map_mul' := mapDomain_mul f hf
  commutes' r := by simp

@[to_additive (dont_translate := R S)]
theorem coe_mapDomainAlgHom :
    ⇑(mapDomainAlgHom R f hf : S⟦M⟧ →ₐ[R] S⟦N⟧) = mapDomain f hf := (rfl)

@[to_additive (attr := simp) (dont_translate := R S)]
theorem coeff_mapDomainAlgHom (x : S⟦M⟧) (n : N) :
    (mapDomainAlgHom R f hf x).coeff n = ∑ m ∈ (hf n).toFinset, x.coeff m := by
  rw [coe_mapDomainAlgHom, coeff_mapDomain]

@[to_additive (attr := simp) (dont_translate := R S)]
theorem mapDomainAlgHom_single (m : M) (s : S) :
    mapDomainAlgHom R f hf (single m s) = single (f m) s := by
  rw [coe_mapDomainAlgHom, mapDomain_single]

@[to_additive (attr := simp) (dont_translate := R S)]
theorem mapDomainAlgHom_id :
    mapDomainAlgHom R (MonoidHom.id M) (fun m ↦ Set.finite_singleton m) =
      AlgHom.id R S⟦M⟧ := by
  apply AlgHom.ext
  intro x
  simp only [coe_mapDomainAlgHom, AlgHom.id_apply, MonoidHom.coe_id, mapDomain_id]

@[to_additive (dont_translate := R S)]
theorem mapDomainAlgHom_comp (g : N →* P) (hg : ∀ p, (g ⁻¹' {p}).Finite) :
    mapDomainAlgHom R (g.comp f) (fun p ↦ (hg p).preimage' fun n _ ↦ hf n) =
      (mapDomainAlgHom R g hg).comp (mapDomainAlgHom R f hf : S⟦M⟧ →ₐ[R] S⟦N⟧) := by
  apply AlgHom.ext
  intro x
  simp only [AlgHom.comp_apply, coe_mapDomainAlgHom, MonoidHom.coe_comp, mapDomain_mapDomain]

variable (e : M ≃* N)

/-- Reindex formal series along a monoid isomorphism. -/
@[to_additive (dont_translate := R S)
/-- Reindex formal series along an additive monoid isomorphism. -/]
noncomputable def domCongr : S⟦M⟧ ≃ₐ[R] S⟦N⟧ :=
  AlgEquiv.ofAlgHom
    (mapDomainAlgHom R e.toMonoidHom fun n ↦
      (Set.finite_singleton n).preimage e.injective.injOn)
    (mapDomainAlgHom R e.symm.toMonoidHom fun m ↦
      (Set.finite_singleton m).preimage e.symm.injective.injOn)
    (by simp [← mapDomainAlgHom_comp]) (by simp [← mapDomainAlgHom_comp])

@[to_additive (dont_translate := R S)]
theorem domCongr_apply (x : S⟦M⟧) :
    domCongr R e x = mapDomain e
      (fun n ↦ (Set.finite_singleton n).preimage e.injective.injOn) x := (rfl)

@[to_additive (dont_translate := R S)]
theorem domCongr_symm : (domCongr R e : S⟦M⟧ ≃ₐ[R] S⟦N⟧).symm = domCongr R e.symm :=
  (rfl)

/-- After reindexing, read coefficients at the inverse image. -/
@[to_additive (attr := simp) (dont_translate := R S)
/-- After reindexing, read coefficients at the inverse image. -/]
theorem coeff_domCongr (x : S⟦M⟧) (n : N) :
    (domCongr R e x).coeff n = x.coeff (e.symm n) := by
  rw [domCongr_apply]
  simpa only [e.apply_symm_apply] using
    coeff_mapDomain_of_injective e (fun n ↦ (Set.finite_singleton n).preimage e.injective.injOn)
      e.injective x (e.symm n)

@[to_additive (attr := simp) (dont_translate := R S)]
theorem coeff_domCongr_symm (x : S⟦N⟧) (m : M) :
    ((domCongr R e).symm x).coeff m = x.coeff (e m) := by
  rw [domCongr_symm, coeff_domCongr, MulEquiv.symm_symm]

@[to_additive (attr := simp) (dont_translate := R S)]
theorem domCongr_single (m : M) (s : S) :
    domCongr R e (single m s) = single (e m) s := by
  rw [domCongr_apply, mapDomain_single]

end Algebra

end TotalMonoidAlgebra
