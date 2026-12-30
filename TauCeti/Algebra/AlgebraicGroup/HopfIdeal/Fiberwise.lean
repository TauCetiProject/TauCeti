/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.FiniteType.EqualizerIdeal

/-!
# Trivial closed subgroups, fibre by fibre

Let `N = Spec (H / J)` be a closed subgroup, of finite type over the base ring `R`, of an affine
group scheme `Spec H`. If every fibre of `N` over a point of `Spec R` is trivial, then `N` is
trivial. No flatness of `N` or of `H` is assumed.

The augmentation ideal `I` of `H / J` is finitely generated, because `N` is of finite type. The
projection `x ↦ x - ε(x)` onto `I` shows that the fibre of `I` at a point of `N` lying over `p` is a
quotient of the augmentation ideal of the fibre `N_p`, so it vanishes, and `I = 0` by Nakayama's
lemma.

Triviality of a fibre passes to larger residue fields, so over a discrete valuation ring it is
enough to look at the generic fibre and at the special fibre.

## Main results

* `TauCeti.HopfIdeal.eq_augmentation_of_forall_residueField`: a closed subgroup of finite type with
  trivial fibres is trivial.
* `TauCeti.HopfIdeal.eq_augmentation_of_isDiscreteValuationRing`: over a discrete valuation ring it
  is enough that the generic fibre and the special fibre are trivial.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* IV₄, Proposition 17.2.6
  (monomorphisms locally of finite type, fibre by fibre).
-/

public section

open TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- **A closed subgroup of finite type with trivial fibres is trivial.** Here `Spec (H / J)` is a
closed subgroup of finite type, not necessarily flat, of an affine group scheme over any commutative
ring. -/
theorem eq_augmentation_of_forall_residueField (J : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ J.toIdeal)]
    (h : ∀ p : PrimeSpectrum R, baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J =
      augmentation p.asIdeal.ResidueField (baseChange (K := p.asIdeal.ResidueField) H)) :
    J = augmentation R H := by
  let N := H ⧸ J.toIdeal
  let I : Ideal N := RingHom.ker (Bialgebra.counitAlgHom R N : N →+* R)
  have : Module.Finite N I :=
    Module.Finite.iff_fg.mpr (AlgHom.fg_ker_of_finiteType (Bialgebra.counitAlgHom R N))
  suffices hsub : Subsingleton I by
    refine le_antisymm (le_augmentation R H J) fun x hx ↦ ?_
    have hxI : Ideal.Quotient.mk J.toIdeal x ∈ I := (mem_augmentation (R := R) (H := H)).mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (congrArg Subtype.val (Subsingleton.elim (⟨_, hxI⟩ : I) 0))
  rw [← Module.support_eq_empty_iff (R := N), Set.eq_empty_iff_forall_notMem]
  intro q
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  let κ := q.asIdeal.ResidueField
  -- By Nakayama's lemma it is enough that the fibres `κ ⊗ I` vanish. Consider the projection
  -- `x ↦ x - ε(x)` of `N` onto its augmentation ideal, tensored with `κ`.
  let ρ : N →ₗ[R] I := LinearMap.codRestrict (I.restrictScalars R)
    (LinearMap.id - Algebra.linearMap R N ∘ₗ Coalgebra.counit) fun x ↦ by
      simp [I, RingHom.mem_ker]
  let g : κ ⊗[R] N →ₗ[R] κ ⊗[N] I := TensorProduct.lift
    (((TensorProduct.mk N κ I).restrictScalars₁₂ R R).compl₂ ρ)
  have hg (x : I) : (1 : κ) ⊗ₜ[N] x = 0 := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    let p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R N) q
    -- The counit of `N = H / J` is by definition induced by the counit of `H`.
    have hy' : Coalgebra.counit (R := R) y = 0 := hx
    have h1 : (1 : p.asIdeal.ResidueField) ⊗ₜ[R] y ∈
        baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J := by
      rw [h p, mem_augmentation, TensorProduct.counit_tmul, hy', zero_smul]
    have h2 := (mem_baseChangeHopfIdeal_iff _ _).mp <| map_mem_baseChangeHopfIdeal J
      (Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R N) rfl) h1
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply,
      baseChangeMap_apply_tmul] at h2
    have h3 : g (1 ⊗ₜ Ideal.Quotient.mk J.toIdeal y) = 0 := (congrArg g h2).trans (map_zero g)
    have h4 : ρ (Ideal.Quotient.mk J.toIdeal y) = ⟨Ideal.Quotient.mk J.toIdeal y, hx⟩ :=
      Subtype.ext <| show Ideal.Quotient.mk J.toIdeal y - algebraMap R N _ = _ by
        rw [show Coalgebra.counit (R := R) (Ideal.Quotient.mk J.toIdeal y) = 0 from hx, map_zero,
          sub_zero]
    -- By definition `g (1 ⊗ n) = 1 ⊗ ρ n`.
    rw [← h4]
    exact h3
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul a x => rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', hg, smul_zero]

/-- If the base change of a closed subgroup to `K₁` is trivial, so is its base change to every
`R`-algebra `K₂` that receives a homomorphism from `K₁`. -/
theorem baseChangeHopfIdeal_eq_augmentation_of_algHom {J : HopfIdeal R H} {K₁ K₂ : Type*}
    [CommRing K₁] [Algebra R K₁] [CommRing K₂] [Algebra R K₂] (φ : K₁ →ₐ[R] K₂)
    (h : baseChangeHopfIdeal (K := K₁) J = augmentation K₁ (baseChange (K := K₁) H)) :
    baseChangeHopfIdeal (K := K₂) J = augmentation K₂ (baseChange (K := K₂) H) := by
  refine le_antisymm (le_augmentation _ _ _) ?_
  rw [← baseChangeHopfIdeal_augmentation, ← toIdeal_le_toIdeal, baseChangeHopfIdeal_toIdeal,
    Ideal.map_le_iff_le_comap]
  intro x hx
  have hx₁ : (1 : K₁) ⊗ₜ[R] x ∈ baseChangeHopfIdeal (K := K₁) J := by
    rw [h, ← baseChangeHopfIdeal_augmentation]
    exact one_tmul_mem_baseChangeHopfIdeal (mem_toIdeal.mp hx)
  have hx₂ := map_mem_baseChangeHopfIdeal J φ hx₁
  rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply] at hx₂
  exact mem_toIdeal.mpr hx₂

/-- **A closed subgroup over a discrete valuation ring with trivial generic and special fibres is
trivial.** The subgroup is of finite type but need not be flat. -/
theorem eq_augmentation_of_isDiscreteValuationRing [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (J : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ J.toIdeal)]
    (hK : baseChangeHopfIdeal (K := K) J = augmentation K (baseChange (K := K) H))
    (hκ : baseChangeHopfIdeal (K := IsLocalRing.ResidueField R) J =
      augmentation (IsLocalRing.ResidueField R) (baseChange (K := IsLocalRing.ResidueField R) H)) :
    J = augmentation R H := by
  refine J.eq_augmentation_of_forall_residueField fun p ↦ ?_
  by_cases hp : p.asIdeal = ⊥
  · have hinj : Function.Injective (Algebra.ofId R p.asIdeal.ResidueField) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have := Ideal.algebraMap_residueField_eq_zero.mp hx
      rwa [hp, Ideal.mem_bot] at this
    exact baseChangeHopfIdeal_eq_augmentation_of_algHom (IsFractionRing.liftAlgHom hinj) hK
  · have hm : p.asIdeal = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hp)
    exact baseChangeHopfIdeal_eq_augmentation_of_algHom
      (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal R) (Algebra.ofId R p.asIdeal.ResidueField)
        fun x hx ↦ Ideal.algebraMap_residueField_eq_zero.mpr (hm ▸ hx)) hκ

end TauCeti.HopfIdeal
