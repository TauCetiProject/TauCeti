/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
import TauCeti.RingTheory.Valuation.Center
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

/-!
# Galois action on Kummer roots of `S`-units

Let `E` be a number field, `T` a set of finite places of `E` and `q ≠ 0`. This file studies how
`G_E = Gal(Eᵃˡᵍ/E)` acts on the `q`-th roots of the `T`-units:

* the inertia groups above places off `T` at which `q` is a unit fix every such root, hence so does
  the normal closure of their union;
* if `T` is finite, the elements fixing a `q`-th root of every `T`-unit and a primitive `q`-th
  root of unity contain an open neighbourhood of each of their members, since the `T`-units are
  finitely generated and it suffices to fix chosen roots of generators.

## Main results

* `TauCeti.GaloisRep.apply_eq_self_of_mem_normalClosure_inertiaAbove`: the normal closure of the
  inertia above places off `T` and prime to `q` fixes the `q`-th roots of the `T`-units.
* `TauCeti.GaloisRep.exists_pow_eq_apply_eq_self_of_closure_eq_top`: fixing roots of generators
  of the `T`-units suffices.
* `TauCeti.GaloisRep.exists_isOpen_forall_apply_eq_self`: fixing `q`-th roots of the `T`-units
  is an open condition.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/AuxiliaryPrimes.lean`:
`New.Selmer.mem_ker_inf_stabilizer_of_mem_normalClosure` and the part of
`New.Selmer.exists_isAuxPrimeDataAt` that fixes roots of generators. There the modulus is a power
of a fixed prime `ℓ` and the statement is about the kernel of the cyclotomic character meet the
stabilisers of chosen roots; here the modulus is any `q ≠ 0` and the subgroup is the one fixing
all `q`-th roots of `T`-units.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E]

/-- **Roots of `T`-units fixed by inertia.** Let `R'` be a set of places off `T` at which `q` is a
unit. Every element of the normal closure of the inertia above `R'` fixes every `q`-th root of
every `T`-unit: the elements with this property form a normal subgroup, which contains the inertia
groups above `R'` by `ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq`. -/
theorem apply_eq_self_of_mem_normalClosure_inertiaAbove {q : ℕ}
    {T R' : Set (HeightOneSpectrum (𝓞 E))} (hR'T : ∀ w ∈ R', w ∉ T)
    (hR'q : ∀ w ∈ R', (q : 𝓞 E) ∉ w.asIdeal) {z : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hz : z ∈ Subgroup.normalClosure (inertiaAbove E (AlgebraicClosure E) R')) {x : Eˣ}
    (hx : x ∈ T.unit E) {t : AlgebraicClosure E} (ht : t ^ q = algebraMap E _ (x : E)) :
    z t = t := by
  let U : Subgroup (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    { carrier := {g | ∀ x ∈ T.unit E, ∀ t : AlgebraicClosure E,
        t ^ q = algebraMap E _ (x : E) → g t = t}
      one_mem' := fun _ _ _ _ ↦ rfl
      mul_mem' := fun ha hb x hx t ht ↦ by
        simp only [AlgEquiv.mul_apply, hb x hx t ht, ha x hx t ht]
      inv_mem' := fun ha x hx t ht ↦ by
        simp only [AlgEquiv.aut_inv]
        exact (AlgEquiv.symm_apply_eq _).2 (ha x hx t ht).symm }
  have hUn : U.Normal := ⟨fun g hg b x hx t ht ↦ by
    have ht' : (b⁻¹ t) ^ q = algebraMap E _ (x : E) := by rw [← map_pow, ht, AlgEquiv.commutes]
    -- `b * g * b⁻¹` acts on `t` as `b (g (b⁻¹ t))`
    change b (g (b⁻¹ t)) = t
    rw [hg x hx _ ht', AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]⟩
  have hIU : inertiaAbove E (AlgebraicClosure E) R' ⊆ U := by
    intro g hg x hx t ht
    obtain ⟨w, hw, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
    have hqA : A.valuation (q : AlgebraicClosure E) = 1 :=
      (hA.valuation_natCast_eq_one_iff q).mpr (hR'q w hw)
    have hxA :=
      (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff A hA _).mpr (hx w (hR'T w hw))
    -- `q` is a unit at `w ∈ R'`, so `q ≠ 0`
    have hq : q ≠ 0 := fun h ↦ hR'q w hw (by simp [h])
    have htA : A.valuation t = 1 := (pow_eq_one_iff_left hq).mp (by rw [← map_pow, ht, hxA])
    exact ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq _ A
      ((ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup A).ge hgA) hqA htA
      (by rw [AlgEquiv.smul_def, ht, AlgEquiv.commutes])
  exact Subgroup.normalClosure_le_normal hIU hz x hx t ht

/-- **Fixed roots of generators.** If the `T`-units are generated by `s` and `σ` fixes a `q`-th
root `y u` of each `u ∈ s`, then `σ` fixes a `q`-th root of every `T`-unit: the units with a fixed
`q`-th root form a subgroup. -/
theorem exists_pow_eq_apply_eq_self_of_closure_eq_top {T : Set (HeightOneSpectrum (𝓞 E))}
    {s : Set (T.unit E)} (hs : Subgroup.closure s = ⊤) {q : ℕ} {y : E → AlgebraicClosure E}
    (hy : ∀ x, y x ^ q = algebraMap E _ x) {σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hσ : ∀ u ∈ s, σ (y ((u : Eˣ) : E)) = y ((u : Eˣ) : E)) (x : Eˣ) (hx : x ∈ T.unit E) :
    ∃ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) ∧ σ t = t := by
  let H : Subgroup Eˣ :=
    { carrier := {x | ∃ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) ∧ σ t = t}
      one_mem' := ⟨1, by simp, map_one _⟩
      mul_mem' := fun ⟨t₁, h₁, f₁⟩ ⟨t₂, h₂, f₂⟩ ↦
        ⟨t₁ * t₂, by simp [mul_pow, h₁, h₂], by rw [map_mul, f₁, f₂]⟩
      inv_mem' := fun ⟨t, h, f⟩ ↦ ⟨t⁻¹, by simp [inv_pow, h], by rw [map_inv₀, f]⟩ }
  have hcl : Subgroup.closure s ≤ H.comap (T.unit E).subtype :=
    (Subgroup.closure_le _).2 fun u hu ↦ ⟨y ((u : Eˣ) : E), hy _, hσ u hu⟩
  exact hcl (hs ▸ Subgroup.mem_top (⟨x, hx⟩ : T.unit E))

/-- **Fixing Kummer roots is an open condition.** Let `T` be a finite set of finite places and
`q ≠ 0`. If `z ∈ G_E` fixes every `q`-th root of every `T`-unit, there are a primitive `q`-th root
of unity `ζ` and an open neighbourhood `O` of `z` all of whose elements fix `ζ` and some `q`-th
root of every `T`-unit: the `T`-units are finitely generated, and it suffices to fix chosen roots
of finitely many generators. -/
theorem exists_isOpen_forall_apply_eq_self {q : ℕ} (hq : q ≠ 0)
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : T.Finite) {z : Field.absoluteGaloisGroup E}
    (hz : ∀ x ∈ T.unit E, ∀ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) →
      DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) z t = t) :
    ∃ ζ : AlgebraicClosure E, IsPrimitiveRoot ζ q ∧ ∃ O : Set (Field.absoluteGaloisGroup E),
      IsOpen O ∧ z ∈ O ∧ ∀ σ ∈ O,
        DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) σ ζ = ζ ∧
        ∀ x ∈ T.unit E, ∃ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) ∧
          DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) σ t = t := by
  have : Finite T := hT.to_subtype
  have : NeZero q := ⟨hq⟩
  obtain ⟨s, hs, hsfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG (T.unit E))
  choose y hy using fun x : E ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap E (AlgebraicClosure E) x) (Nat.pos_of_ne_zero hq)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) q
  refine ⟨ζ, hζ,
    {g | DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) g ζ = ζ} ∩
      ⋂ x ∈ s, {g | DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) g
        (y ((x : Eˣ) : E)) = y ((x : Eˣ) : E)},
    (stabilizer_isOpen_of_isIntegral (K := E) ζ).inter
      (hsfin.isOpen_biInter fun x _ ↦ stabilizer_isOpen_of_isIntegral (K := E) _),
    ⟨hz 1 (one_mem _) ζ (by simp [hζ.pow_eq_one]),
      Set.mem_iInter₂.2 fun x _ ↦ hz _ (SetLike.coe_mem _) _ (hy _)⟩,
    fun σ ⟨hσζ, hσy⟩ ↦ ⟨hσζ, exists_pow_eq_apply_eq_self_of_closure_eq_top hs hy
      fun u hu ↦ Set.mem_iInter₂.1 hσy u hu⟩⟩

end TauCeti.GaloisRep
