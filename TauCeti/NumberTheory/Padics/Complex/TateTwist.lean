/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RepresentationTheory.Continuous.BanachRep.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.UnitsCharacter
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# Tate twists of `ℂ_p` and their Galois invariants

For an arbitrary intermediate field `K` of `PadicAlgCl p / ℚ_p`, this file defines the
continuous cyclotomic character on the native Galois group `Gal(PadicAlgCl p / K)` and the
Tate twists `ℂ_p(i)` as continuous representations on the fixed carrier `ℂ_p` and as bundled
Banach representations. The invariants are computed for `K/ℚ_p` finite, by two steps which also
apply to other fields: a criterion for the vanishing over a field `E`, and the descent of the
vanishing from a field `k` to its finite extensions.

Let `K` be a finite extension of `ℚ_p` inside `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)`
act on `ℂ_p` by continuity, and let `χ : G_K → ℤ_pˣ` be the cyclotomic character (Mathlib's
`cyclotomicCharacter` of the underlying ring automorphism). For `i ∈ ℤ` the Tate twist `ℂ_p(i)` is
`ℂ_p` with `σ` acting by `x ↦ χ(σ) ^ i σ(x)`. **Tate's theorem** computes its invariants: they are
`K` for `i = 0`, which is the Ax–Sen–Tate theorem, and `0` for `i ≠ 0`.

The vanishing is first proved for the whole group `G_{ℚ_p}`. Let `T` be the normalized trace to
`ℚ_p` and `F = ℚ_p(μ_{p^∞})`, on which `‖T z‖ ≤ p ‖z‖`
(`PadicAlgCl.norm_normalizedTrace_le`). The elements of `ℂ_p` fixed by the kernel of `χ` form the
closure of `F` (Ax–Sen–Tate). For `σ ∈ G_{ℚ_p}` and `w ∈ F` the element `1 - (σ w - w)` of `F`
has normalized trace `1`, so `1 ≤ p ‖1 - (σ z - z)‖` for every `z` in the closure of `F`. If
`σ y = χ(σ) ^ (-i) y` for all `σ` and `w ∈ F`, choose `γ` fixing `w` with `b = χ(γ) ^ (-i) ≠ 1`;
then `z = (b - 1)⁻¹ y w` is fixed by the kernel of `χ` and `γ z - z = y w`, so
`1 ≤ p ‖1 - y w‖`. By continuity this holds for `w` in the closure of `F`, which contains `y⁻¹`
if `y ≠ 0`; at `w = y⁻¹` it reads `1 ≤ 0`. The argument works over every field `E` between `ℚ_p`
and `PadicAlgCl p` with `χ(G_E) = ℤ_pˣ` and `1 ≤ C ‖1 - (σ w - w)‖` for `σ ∈ G_E` and
`w ∈ E(μ_{p^∞})`, for some constant `C`.

The vanishing descends to `G_K` by a twisted trace. For `a ∈ K` the sum over the embeddings
`φ : K → PadicAlgCl p`, with extensions `g_φ ∈ G_{ℚ_p}`, of `χ(g_φ) ^ i g_φ(a y)` is invariant
in `ℂ_p(i)` under all of `G_{ℚ_p}`, hence zero. It equals `∑_φ φ(a) χ(g_φ) ^ i g_φ(y)`, and the
embeddings are linearly independent characters of `K` (Dedekind), so `y = 0`. In the same way the
vanishing descends from any field between `ℚ_p` and `PadicAlgCl p` to its finite extensions.

Every neighbourhood of `1` in `G_{ℚ_p}` contains `G_K` for some finite `K`, so the vanishing also
holds for a twisted relation that is only known near `1`: if `u ≠ v` and
`χ(σ) ^ u σ(x) = χ(σ) ^ v x` for all `σ` near `1`, for instance for all `σ` in an open subgroup,
then `x = 0`.

## Main definitions

* `TauCeti.padicAlgClContinuousCyclotomicCharacter`: the continuous cyclotomic character on
  the native Galois group `Gal(PadicAlgCl p / K)`.
* `TauCeti.GaloisRep.cyclotomicCharacterComp`: the cyclotomic character `χ ∘ j` of a monoid `Γ`
  with a homomorphism `j` to `Gal(PadicAlgCl p / ℚ_[p])`.
* `TauCeti.GaloisRep.cyclotomicRep`: `O(1)`, the action of such a `Γ` on a `ℤ_[p]`-algebra `O` by
  the cyclotomic character.
* `TauCeti.padicComplexTateTwistContinuousRep`: the twist on the fixed carrier `ℂ_p`.
* `TauCeti.padicComplexTateTwist`: the associated bundled Banach representation.
* `PadicComplex.twist i σ`: the scalar `χ(σ) ^ i ∈ ℂ_p` by which `σ` is twisted in `ℂ_p(i)`.
* `PadicComplex.tateCharacter K`: the weight-one character with values in `ℂ_[p]ˣ`.
* `PadicComplex.cyclotomicUnit ι σ`: the value `χ(σ)`, as a unit of a ring `R` receiving a
  homomorphism `ι : PadicAlgCl p →+* R`.
* `PadicComplex.twistSpace j m`: the `PadicAlgCl p`-subspace of elements `c : ℂ_[p]` satisfying
  `j g • c = χ(j g) ^ m · c` near `1`, together with `PadicComplex.twistSpaceEquivOfMem`.

## Main results

* `TauCeti.padicAlgClContinuousCyclotomicCharacter_apply` and
  `TauCeti.padicComplexTateTwistContinuousRep_apply`: the character and action equations for
  arbitrary `K`.
* `PadicComplex.map_cyclotomicCharacter_zpow` and `PadicComplex.map_cyclotomicCharacter`: a ring
  homomorphism `θ : R →+* ℂ_p` with section `ι : PadicAlgCl p →+* R` maps `ι (χ(σ) ^ n)` to
  `twist n σ`.
* `PadicComplex.eq_zero_of_forall_twist_mul_smul_eq_of_one_le_mul_norm`: the criterion for
  `ℂ_p(i)` to have no nonzero `G_E`-invariants for `i ≠ 0`.
* `PadicComplex.eq_zero_of_forall_twist_mul_smul_eq_of_finiteDimensional`: the descent of the
  vanishing to a finite extension.
* `PadicComplex.eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq_ratPadic`: `ℂ_p(i)` has
  no nonzero `G_{ℚ_p}`-invariants for `i ≠ 0`.
* `PadicComplex.eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq`: `ℂ_p(i)` has no nonzero
  `G_K`-invariants for `i ≠ 0` and `K` finite over `ℚ_p`.
* `PadicComplex.eq_zero_of_eventually_twist_mul_smul_eq` and
  `PadicComplex.eq_zero_of_eventually_cyclotomicCharacter_zpow_mul_smul_eq`: no nonzero `x ∈ ℂ_p`
  has `χ(σ) ^ u σ(x) = χ(σ) ^ v x` for all `σ` near `1` when `u ≠ v`.
* `PadicComplex.forall_cyclotomicCharacter_zpow_mul_smul_eq_iff`: the `G_K`-invariants of
  `ℂ_p(i)` are `K` for `i = 0` and `0` otherwise: Tate's computation of `H⁰(G_K, ℂ_p(i))`.
* `PadicComplex.mul_mem_twistSpace`, `PadicComplex.inv_mem_twistSpace`,
  `PadicComplex.nonempty_twistSpace_equiv_neg`, and `PadicComplex.finrank_twistSpace_neg`: weight
  additivity, inversion, and dimension symmetry for `PadicComplex.twistSpace`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.3, Theorem 2.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), Theorem 2.2.7
  and §14.1.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.3.5,
  Proposition 4.46.

The proof over `G_{ℚ_p}` and the descent through linearly independent characters are adapted from
`New.Period.eq_zero_of_smul_eq_cyclotomicGp_zpow_smul`,
`New.Period.tate_eq_zero_of_cyclotomicGp_twist`
(`src/Lib/PadicHodge/TateSen.lean`) and `New.Period.mem_span_fixed`
(`src/Lib/ClassField/GaloisCohomology/KummerCyclicClasses.lean`) of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open UniformSpace.Completion IntermediateField Topology

namespace PadicComplex

variable {p : ℕ} [hp : Fact p.Prime]

/-- The scalar `χ(σ) ^ i ∈ ℂ_p` by which `σ` is twisted in `ℂ_p(i)`. -/
noncomputable def twist (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] (((cyclotomicCharacter (PadicAlgCl p) p σ ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])

theorem twist_def (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist i σ =
      algebraMap ℚ_[p] ℂ_[p] (((cyclotomicCharacter (PadicAlgCl p) p σ ^ i : ℤ_[p]ˣ) : ℤ_[p]) :
        ℚ_[p]) :=
  (rfl)

@[simp]
theorem twist_zero (σ : PadicAlgCl p ≃+* PadicAlgCl p) : twist 0 σ = 1 := by
  simp [twist]

theorem twist_mul (i : ℤ) (σ τ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist i (σ * τ) = twist i σ * twist i τ := by
  simp [twist, mul_zpow]

/-- `twist_mul` for automorphisms over a subfield: the product of algebra automorphisms has the
product of the underlying ring automorphisms as its underlying ring automorphism. -/
theorem twist_algEquiv_mul {K : Type*} [Field K] [Algebra K (PadicAlgCl p)] (i : ℤ)
    (σ τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    twist i (σ * τ).toRingEquiv = twist i σ.toRingEquiv * twist i τ.toRingEquiv :=
  twist_mul i σ.toRingEquiv τ.toRingEquiv

@[simp]
theorem twist_ne_zero (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) : twist i σ ≠ 0 := by
  simp [twist]

/-- The twist scalars lie in `ℚ_p`, so they are fixed by every automorphism over a subfield `K`
containing `ℚ_p`. -/
theorem smul_twist {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] K (PadicAlgCl p)] (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (i : ℤ)
    (τ : PadicAlgCl p ≃+* PadicAlgCl p) : σ • twist i τ = twist i τ := by
  rw [twist, ← algEquiv_restrictScalars_smul (R := ℚ_[p])]
  exact smul_algebraMap (R := ℚ_[p]) (A := ℂ_[p]) (AlgEquiv.restrictScalars ℚ_[p] σ) _

/-- The image in `Rˣ` of the value at `σ` of the `p`-adic cyclotomic character, along a ring
homomorphism `ι : PadicAlgCl p →+* R`. -/
noncomputable def cyclotomicUnit {R : Type*} [Semiring R]
    (ι : PadicAlgCl p →+* R) (σ : PadicAlgCl p ≃+* PadicAlgCl p) : Rˣ :=
  Units.map ((ι.comp (algebraMap ℚ_[p] (PadicAlgCl p))).comp (algebraMap ℤ_[p] ℚ_[p])).toMonoidHom
    (cyclotomicCharacter (PadicAlgCl p) p σ)

/-- The underlying element of `cyclotomicUnit ι σ` is the image under `ι` of the value at `σ` of
the cyclotomic character. -/
@[simp]
theorem coe_cyclotomicUnit {R : Type*} [Semiring R]
    (ι : PadicAlgCl p →+* R) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    (cyclotomicUnit ι σ : R) =
      ι (algebraMap ℚ_[p] (PadicAlgCl p)
        ((cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]) : ℚ_[p])) := by
  rw [cyclotomicUnit, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp,
    Function.comp_apply, PadicInt.algebraMap_apply]

/-- The underlying element of `cyclotomicUnit ι σ ^ k` is the image under `ι` of the `k`-th power of
the value at `σ` of the cyclotomic character. -/
@[simp low]
theorem coe_cyclotomicUnit_zpow {R : Type*} [Semiring R]
    (ι : PadicAlgCl p →+* R) (σ : PadicAlgCl p ≃+* PadicAlgCl p) (k : ℤ) :
    ((cyclotomicUnit ι σ ^ k : Rˣ) : R) =
      ι (algebraMap ℚ_[p] (PadicAlgCl p)
        (((cyclotomicCharacter (PadicAlgCl p) p σ ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) := by
  rw [cyclotomicUnit, ← map_zpow, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp,
    Function.comp_apply, PadicInt.algebraMap_apply]

/-- If `ι : PadicAlgCl p →+* R` is a section of `θ : R →+* ℂ_p` over `PadicAlgCl p`, then `θ` maps
the image under `ι` of the `n`-th power of the value at `σ` of the cyclotomic character to
`twist n σ`. -/
theorem map_cyclotomicCharacter_zpow {R : Type*} [Semiring R]
    (θ : R →+* ℂ_[p]) (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
    (σ : PadicAlgCl p ≃+* PadicAlgCl p) (n : ℤ) :
    θ (ι (algebraMap ℚ_[p] (PadicAlgCl p)
      (((cyclotomicCharacter (PadicAlgCl p) p σ ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))) =
      twist n σ := by
  rw [hθ_ι, twist_def, coe_eq, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]

/-- If `ι : PadicAlgCl p →+* R` is a section of `θ : R →+* ℂ_p` over `PadicAlgCl p`, then `θ` maps
the image under `ι` of the value at `σ` of the cyclotomic character to `twist 1 σ`. -/
theorem map_cyclotomicCharacter {R : Type*} [Semiring R]
    (θ : R →+* ℂ_[p]) (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
    (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    θ (ι (algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]) : ℚ_[p]))) =
      twist 1 σ := by
  simpa only [zpow_one] using map_cyclotomicCharacter_zpow θ ι hθ_ι σ 1

/-- The full cyclotomic extension `ℚ_p(μ_{p^∞})` inside `PadicAlgCl p`. -/
local notation "𝔽" => TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)

section Criterion

variable {E : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- An element of `ℂ_p` fixed by every `σ ∈ G_E` with trivial cyclotomic character lies in
the closure of `E(μ_{p^∞})`, by the Ax–Sen–Tate theorem. -/
private theorem mem_closure_of_forall_smul_eq {x : ℂ_[p]}
    (hx : ∀ σ ∈ E.fixingSubgroup,
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv = 1 → σ • x = x) :
    x ∈ closure (Set.range fun w : ↥(E ⊔ 𝔽) ↦ ((w : PadicAlgCl p) : ℂ_[p])) := by
  rw [← fixedPoints_algEquiv_eq_closure]
  intro σ
  rw [← algEquiv_restrictScalars_smul (R := ℚ_[p])]
  have hσ : ∀ w ∈ E ⊔ 𝔽, σ.restrictScalars ℚ_[p] w = w := fun w hw ↦ σ.commutes ⟨w, hw⟩
  refine hx _ ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun w hw ↦
    hσ w (le_sup_left (a := E) hw))
    ((TauCeti.mem_fixingSubgroup_adjoin_iff_cyclotomicCharacter_eq_one p).mp ?_)
  rw [← TauCeti.cyclotomicTower_def, IntermediateField.mem_fixingSubgroup_iff]
  exact fun w hw ↦ hσ w (le_sup_right (a := E) hw)

/-- An automorphism over `E` with trivial cyclotomic character fixes `E(μ_{p^∞})`. -/
private theorem apply_eq_of_mem_sup {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ E.fixingSubgroup) (h : cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv = 1)
    {w : PadicAlgCl p} (hw : w ∈ E ⊔ 𝔽) : σ w = w := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ σ).mp ?_ w hw
  rw [IntermediateField.fixingSubgroup_sup]
  exact ⟨hσ, (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr
    fun _ ↦ TauCeti.apply_eq_of_cyclotomicCharacter_eq_one h⟩

/-- **The trace estimate.** For `σ ∈ G_{ℚ_p}` and `w ∈ ℚ_p(μ_{p^∞})`, `1 ≤ p ‖1 - (σ w - w)‖`:
the element `1 - (σ w - w)` has normalized trace `1`, and Tate's bound applies. -/
private theorem one_le_mul_norm_one_sub (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    {w : PadicAlgCl p} (hw : w ∈ 𝔽) : 1 ≤ p * ‖1 - (σ w - w)‖ := by
  set T := Algebra.normalizedTrace ℚ_[p] (PadicAlgCl p)
  have h_trace : T (1 - (σ w - w)) = 1 := by
    have h1 : T 1 = 1 := by
      simpa using Algebra.normalizedTrace_algebraMap_apply ℚ_[p] ℚ_[p] (PadicAlgCl p) 1
    -- The normalized trace is invariant under `σ`.
    have hσ : T (σ w) = T w := by
      simpa only [T, AlgEquiv.coe_toAlgHom] using
        Algebra.normalizedTrace_map ℚ_[p] (PadicAlgCl p) σ.toAlgHom w
    rw [map_sub, map_sub, h1, hσ, sub_self, sub_zero]
  have h_mem : 1 - (σ w - w) ∈ 𝔽 :=
    sub_mem (one_mem _) (sub_mem (TauCeti.apply_mem_cyclotomicTower σ hw) hw)
  have h := PadicAlgCl.norm_normalizedTrace_le h_mem
  rwa [h_trace, norm_one] at h

/-- A lower bound for the distance of Galois differences from one on `L` holds on its closure
in `ℂ_p`. -/
private theorem one_le_mul_norm_one_sub_of_mem_closure
    {L : IntermediateField ℚ_[p] (PadicAlgCl p)} {C : ℝ}
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hC : ∀ w ∈ L, 1 ≤ C * ‖1 - (σ w - w)‖) {z : ℂ_[p]}
    (hz : z ∈ closure (Set.range fun w : L ↦ ((w : PadicAlgCl p) : ℂ_[p]))) :
    1 ≤ C * ‖1 - (σ • z - z)‖ := by
  exact closure_minimal (t := {x : ℂ_[p] | 1 ≤ C * ‖1 - (σ • x - x)‖})
    (Set.range_subset_iff.mpr fun w ↦ by
      simpa [Set.mem_ofPred_eq, algEquiv_smul_coe, ← coe_one, ← coe_sub]
        using hC w w.property)
    (isClosed_le continuous_const (by fun_prop)) hz

/-- On the fixed field of the cyclotomic kernel, a Galois difference cannot equal one. -/
theorem smul_sub_ne_one_of_forall_smul_eq_ratPadic
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {z : ℂ_[p]}
    (hz : ∀ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      cyclotomicCharacter (PadicAlgCl p) p τ.toRingEquiv = 1 → τ • z = z) :
    σ • z - z ≠ 1 := by
  intro h
  have hz' := mem_closure_of_forall_smul_eq (E := ⊥) (x := z) fun τ _ ↦ hz τ
  rw [bot_sup_eq] at hz'
  have hb := one_le_mul_norm_one_sub_of_mem_closure σ
    (fun _ hw ↦ one_le_mul_norm_one_sub σ hw) hz'
  rw [h, sub_self, norm_zero, mul_zero] at hb
  exact one_pos.not_ge hb

/-- Suppose that the cyclotomic character is surjective on `G_E`. Then every `w ∈ E(μ_{p^∞})` is
fixed by some `γ ∈ G_E` with `χ(γ) ^ i ≠ 1`, for `i ≠ 0`: if `w ∈ E(μ_{p^N})`, take
`χ(γ) = 1 + p ^ (N + 1)`, which is not a root of unity. -/
private theorem exists_apply_eq_and_cyclotomicCharacter_zpow_ne_one
    (hχ : ∀ u : ℤ_[p]ˣ, ∃ σ ∈ E.fixingSubgroup,
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv = u) {i : ℤ} (hi : i ≠ 0)
    {w : PadicAlgCl p} (hw : w ∈ E ⊔ 𝔽) :
    ∃ γ ∈ E.fixingSubgroup, γ w = w ∧
      cyclotomicCharacter (PadicAlgCl p) p γ.toRingEquiv ^ i ≠ 1 := by
  rw [← TauCeti.restrictScalars_cyclotomicTower_eq_sup, IntermediateField.mem_restrictScalars] at hw
  obtain ⟨N, hN⟩ := TauCeti.mem_cyclotomicTower_iff.mp hw
  have hcop : p.Coprime (1 + p ^ N * p) :=
    (Nat.coprime_add_mul_right_right p 1 (p ^ N)).mpr (Nat.coprime_one_right p)
  rw [← pow_succ] at hcop
  have hu : IsUnit ((1 + p ^ (N + 1) : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  obtain ⟨γ, hγE, hγ⟩ := hχ hu.unit
  -- `γ` as an automorphism over `E`; `γ • w = w` is `γ w = w` by `AlgEquiv.smul_def`
  refine ⟨γ, hγE, (forall_mem_adjoin_smul_eq_self_iff E
    (M := PadicAlgCl p ≃ₐ[E] PadicAlgCl p) (E.fixingSubgroupEquiv ⟨γ, hγE⟩)).2
    (fun s (hs : s ^ p ^ N = 1) ↦ ?_) w hN, fun h ↦ ?_⟩
  · have h1 : PadicInt.toZModPow N ((1 + p ^ (N + 1) : ℕ) : ℤ_[p]) = 1 := by
      have h0 : ((p ^ (N + 1) : ℕ) : ZMod (p ^ N)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p N.le_succ)
      rw [map_natCast, Nat.cast_add, Nat.cast_one, h0, add_zero]
    have := cyclotomicCharacter.spec p γ.toRingEquiv s hs
    rwa [hγ, IsUnit.unit_spec, h1, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hs, pow_one] at this
  · rw [hγ] at h
    exact TauCeti.zpow_ne_one_of_coe_eq_one_add_pow (f := N) (by simp) hi h

/-- The key estimate in Tate's argument. Suppose that the cyclotomic character is surjective on
`G_E` and that `1 ≤ C ‖1 - (σ w - w)‖` for `σ ∈ G_E` and `w ∈ E(μ_{p^∞})`. If `y` is `G_E`-invariant
in `ℂ_p(i)`, `i ≠ 0`, then `1 ≤ C ‖1 - y w‖` for every `w ∈ E(μ_{p^∞})`. -/
private theorem one_le_mul_norm_one_sub_mul {C : ℝ}
    (hC : ∀ σ ∈ E.fixingSubgroup, ∀ w ∈ E ⊔ 𝔽, 1 ≤ C * ‖1 - (σ w - w)‖)
    (hχ : ∀ u : ℤ_[p]ˣ, ∃ σ ∈ E.fixingSubgroup,
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv = u) {i : ℤ} (hi : i ≠ 0) {y : ℂ_[p]}
    (hy : ∀ σ ∈ E.fixingSubgroup, twist i σ.toRingEquiv * σ • y = y)
    {w : PadicAlgCl p} (hw : w ∈ E ⊔ 𝔽) : 1 ≤ C * ‖1 - y * (w : ℂ_[p])‖ := by
  obtain ⟨γ, hγE, hγw, hγ⟩ := exists_apply_eq_and_cyclotomicCharacter_zpow_ne_one hχ hi hw
  -- `γ` multiplies `y` by `c = χ(γ) ^ (-i) ≠ 1`.
  set c := (twist i γ.toRingEquiv)⁻¹
  have hc : c - 1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ hγ (Units.ext (PadicInt.ext ?_))
    simpa [c, twist, inv_eq_one] using h
  have hγy : γ • y = c * y := by
    rw [eq_inv_mul_iff_mul_eq₀ (twist_ne_zero i _), hy γ hγE]
  have hσc (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : σ • (c - 1)⁻¹ = (c - 1)⁻¹ := by
    rw [algEquiv_smul_inv, algEquiv_smul_sub, algEquiv_smul_one, algEquiv_smul_inv, smul_twist]
  -- `z = (c - 1)⁻¹ y w` is fixed by the kernel of `χ` on `G_E`, and `γ z - z = y w`.
  have hz : (c - 1)⁻¹ * (y * (w : ℂ_[p])) ∈
      closure (Set.range fun w : ↥(E ⊔ 𝔽) ↦ ((w : PadicAlgCl p) : ℂ_[p])) := by
    refine mem_closure_of_forall_smul_eq fun σ hσE hσ ↦ ?_
    have hσy : σ • y = y := by simpa [twist, hσ] using hy σ hσE
    rw [algEquiv_smul_mul, algEquiv_smul_mul, hσc, hσy, algEquiv_smul_coe,
      apply_eq_of_mem_sup hσE hσ hw]
  have h_diff : γ • ((c - 1)⁻¹ * (y * (w : ℂ_[p]))) - (c - 1)⁻¹ * (y * (w : ℂ_[p])) =
      y * w := by
    rw [algEquiv_smul_mul, algEquiv_smul_mul, hσc, hγy, algEquiv_smul_coe, hγw]
    field_simp
  simpa only [h_diff] using one_le_mul_norm_one_sub_of_mem_closure γ (hC γ hγE) hz

/-- **Tate's vanishing criterion.** Let `E` be an intermediate field of `PadicAlgCl p / ℚ_p` such
that the cyclotomic character is surjective on `G_E` and `1 ≤ C ‖1 - (σ w - w)‖` for all `σ ∈ G_E`
and `w ∈ E(μ_{p^∞})`, for some constant `C`. Then for `i ≠ 0` the Tate twist `ℂ_p(i)` has no
nonzero `G_E`-invariants. -/
theorem eq_zero_of_forall_twist_mul_smul_eq_of_one_le_mul_norm {C : ℝ}
    (hC : ∀ σ ∈ E.fixingSubgroup, ∀ w ∈ E ⊔ TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p),
      1 ≤ C * ‖1 - (σ w - w)‖)
    (hχ : ∀ u : ℤ_[p]ˣ, ∃ σ ∈ E.fixingSubgroup,
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv = u) {i : ℤ} (hi : i ≠ 0) {y : ℂ_[p]}
    (hy : ∀ σ ∈ E.fixingSubgroup, twist i σ.toRingEquiv * σ • y = y) : y = 0 := by
  by_contra hy0
  -- `y⁻¹` is fixed by the kernel of `χ` on `G_E`, so it lies in the closure of `E(μ_{p^∞})`, where
  -- the continuous function `x ↦ C ‖1 - y x‖` is at least `1`; but it vanishes at `y⁻¹`.
  have h_inv : y⁻¹ ∈ closure (Set.range fun w : ↥(E ⊔ 𝔽) ↦ ((w : PadicAlgCl p) : ℂ_[p])) := by
    refine mem_closure_of_forall_smul_eq fun σ hσE hσ ↦ ?_
    have hσy : σ • y = y := by simpa [twist, hσ] using hy σ hσE
    rw [algEquiv_smul_inv, hσy]
  have h := closure_minimal (t := {x : ℂ_[p] | 1 ≤ C * ‖1 - y * x‖})
    (Set.range_subset_iff.mpr fun w ↦ one_le_mul_norm_one_sub_mul hC hχ hi hy w.property)
    (isClosed_le continuous_const (by fun_prop)) h_inv
  simp [mul_inv_cancel₀ hy0] at h
  linarith

end Criterion

/-- **Tate's theorem for `G_{ℚ_p}`.** For `i ≠ 0`, the only element `y ∈ ℂ_p` with
`χ(σ) ^ i σ(y) = y` for every `σ ∈ Gal(PadicAlgCl p / ℚ_p)` is `0`: the Tate twist `ℂ_p(i)` has no
nonzero Galois invariants. -/
theorem eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq_ratPadic {i : ℤ} (hi : i ≠ 0)
    {y : ℂ_[p]} (hy : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      algebraMap ℚ_[p] ℂ_[p]
          (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        σ • y = y) : y = 0 := by
  simp only [← twist_def] at hy
  refine eq_zero_of_forall_twist_mul_smul_eq_of_one_le_mul_norm (E := ⊥)
    (fun σ _ w hw ↦ one_le_mul_norm_one_sub σ (bot_sup_eq 𝔽 ▸ hw)) (fun u ↦ ?_) hi fun σ _ ↦ hy σ
  obtain ⟨σ, hσ⟩ := TauCeti.surjective_localCyclotomicCharacter_ratPadic p u
  rw [TauCeti.localCyclotomicCharacter_apply] at hσ
  exact ⟨σ, (IntermediateField.fixingSubgroup_bot (F := ℚ_[p]) (E := PadicAlgCl p)).ge
    (Subgroup.mem_top σ), hσ⟩

section Descent

/- Descent from a field `k` to a finite extension `K` of `k`, both between `ℚ_p` and
`PadicAlgCl p`. -/
variable {k : Type*} [Field k] [Algebra k (PadicAlgCl p)] {K : IntermediateField k (PadicAlgCl p)}

/-- Invariance in `ℂ_p(i)` under `G_K` implies invariance under every element of `G_k` fixing
`K`. -/
theorem twist_mul_smul_eq_of_forall_apply_eq {i : ℤ} {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, twist i σ.toRingEquiv * σ • y = y)
    {σ : PadicAlgCl p ≃ₐ[k] PadicAlgCl p} (hσ : ∀ a : K, σ a = a) :
    twist i σ.toRingEquiv * σ • y = y := by
  -- `σ` as an automorphism over `K`.
  set σK := K.fixingSubgroupEquiv ⟨σ, (mem_fixingSubgroup_iff _ σ).2 fun a ha ↦ hσ ⟨a, ha⟩⟩
  have hσK : σK.restrictScalars k = σ :=
    AlgEquiv.ext fun x ↦ congrFun (coe_fixingSubgroupEquiv_apply K _) x
  have h := hy σK
  rwa [← algEquiv_restrictScalars_smul (R := k), hσK] at h

variable [Algebra ℚ_[p] k] [IsScalarTower ℚ_[p] k (PadicAlgCl p)]

/-- If `y` is invariant in `ℂ_p(i)` under `G_K`, then for `a ∈ K` the twisted conjugate
`χ(g) ^ i g(a y)`, `g ∈ G_k`, only depends on the restriction of `g` to `K`. -/
private theorem twist_mul_smul_eq_of_apply_eq {i : ℤ} {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, twist i σ.toRingEquiv * σ • y = y)
    {g g' : PadicAlgCl p ≃ₐ[k] PadicAlgCl p} (hgg' : ∀ a : K, g a = g' a) (a : K) :
    twist i g.toRingEquiv * g • ((a : PadicAlgCl p) * y : ℂ_[p]) =
      twist i g'.toRingEquiv * g' • ((a : PadicAlgCl p) * y : ℂ_[p]) := by
  -- `g = g' u` with `u` fixing `K`.
  set u := g'⁻¹ * g
  have hu : ∀ b : K, u b = b := fun b ↦ by
    simp [u, AlgEquiv.mul_apply, hgg' b]
  have hg : g = g' * u := by simp [u]
  have hu_y := twist_mul_smul_eq_of_forall_apply_eq hy hu
  rw [hg]
  calc twist i (g' * u).toRingEquiv * (g' * u) • ((a : PadicAlgCl p) * y : ℂ_[p])
      = twist i g'.toRingEquiv *
          g' • (twist i u.toRingEquiv * u • ((a : PadicAlgCl p) * y : ℂ_[p])) := by
        rw [twist_algEquiv_mul,
          algEquiv_mul_smul, algEquiv_smul_mul g', smul_twist, mul_assoc]
    _ = twist i g'.toRingEquiv * g' • ((a : PadicAlgCl p) * y : ℂ_[p]) := by
        rw [algEquiv_smul_mul u, algEquiv_smul_coe, hu, mul_left_comm, hu_y]

/-- **Descent of Tate's vanishing along a finite extension.** Let `K` be a finite extension of `k`,
both between `ℚ_p` and `PadicAlgCl p`. If the Tate twist `ℂ_p(i)` has no nonzero `G_k`-invariants,
then it has no nonzero `G_K`-invariants. -/
theorem eq_zero_of_forall_twist_mul_smul_eq_of_finiteDimensional [FiniteDimensional k K] {i : ℤ}
    (hk : ∀ y : ℂ_[p], (∀ σ : PadicAlgCl p ≃ₐ[k] PadicAlgCl p,
      twist i σ.toRingEquiv * σ • y = y) → y = 0) {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, twist i σ.toRingEquiv * σ • y = y) : y = 0 := by
  classical
  -- Every embedding `φ` of `K` extends to an automorphism `g φ`.
  choose g hgφ using MulAction.exists_smul_eq (PadicAlgCl p ≃ₐ[k] PadicAlgCl p) K.val
  have hg (φ : K →ₐ[k] PadicAlgCl p) (a : K) : g φ a = φ a := by
    simpa using DFunLike.congr_fun (hgφ φ) a
  -- The twisted conjugates of `y` by the extensions `g φ` of the embeddings `φ` of `K`.
  set c : (K →ₐ[k] PadicAlgCl p) → ℂ_[p] := fun φ ↦ twist i (g φ).toRingEquiv * g φ • y
  -- For `a ∈ K`, the twisted trace `∑_φ φ(a) c(φ)` of `a y` is invariant in `ℂ_p(i)`, so it is `0`.
  have hsum (a : K) : ∑ φ, ((φ a : PadicAlgCl p) : ℂ_[p]) * c φ = 0 := by
    have h_eq : ∑ φ, ((φ a : PadicAlgCl p) : ℂ_[p]) * c φ =
        ∑ φ, twist i (g φ).toRingEquiv * g φ • ((a : PadicAlgCl p) * y : ℂ_[p]) := by
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [algEquiv_smul_mul, algEquiv_smul_coe, hg, mul_left_comm]
    rw [h_eq]
    refine hk _ fun h ↦ ?_
    rw [algEquiv_smul_sum, Finset.mul_sum]
    -- Composition with `h` permutes the embeddings.
    refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun φ ↦ ?_
    rw [algEquiv_smul_mul, smul_twist, ← mul_assoc, ← twist_algEquiv_mul, ← algEquiv_mul_smul]
    refine twist_mul_smul_eq_of_apply_eq hy (fun b ↦ ?_) a
    rw [AlgEquiv.mul_apply, hg, hg, MulAction.toPerm_apply, AlgEquiv.smul_algHom_apply]
  -- The embeddings are linearly independent characters of `K` (Dedekind), so each `c φ` is `0`.
  have hc := Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_algebraMap_comp_algHom (R₀ := k) (R := K) (K := PadicAlgCl p)
      (L := ℂ_[p])) c (funext fun a ↦ by simpa [mul_comm, PadicComplex.coe_eq] using hsum a) K.val
  simpa [c, twist_ne_zero, algEquiv_smul_eq_zero_iff] using hc

end Descent

/-- **Tate's theorem.** Let `K` be a finite extension of `ℚ_p` inside `PadicAlgCl p`. For `i ≠ 0`,
the only element `y ∈ ℂ_p` with `χ(σ) ^ i σ(y) = y` for every `σ ∈ Gal(PadicAlgCl p / K)` is `0`:
the Tate twist `ℂ_p(i)` has no nonzero `G_K`-invariants. -/
theorem eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
    {i : ℤ} (hi : i ≠ 0) {y : ℂ_[p]} (hy : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      algebraMap ℚ_[p] ℂ_[p]
          (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        σ • y = y) : y = 0 := by
  simp only [← twist_def] at hy
  exact eq_zero_of_forall_twist_mul_smul_eq_of_finiteDimensional
    (fun _ h ↦ eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq_ratPadic hi
      (by simpa only [twist_def] using h)) hy

theorem twist_add (i j : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist (i + j) σ = twist i σ * twist j σ := by
  simp [twist, zpow_add]

/-- `i ↦ χ(σ) ^ i` as a monoid hom from `Multiplicative ℤ`, so that the exponent laws below
follow from `map_pow` and `map_prod`. -/
private noncomputable def twistHom (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    Multiplicative ℤ →* ℂ_[p] where
  toFun i := twist i.toAdd σ
  map_one' := twist_zero σ
  map_mul' i j := twist_add i.toAdd j.toAdd σ

/-- `χ(σ) ^ (n • i)` is the `n`-th power of `χ(σ) ^ i`. -/
theorem twist_nsmul (n : ℕ) (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist (n • i) σ = twist i σ ^ n := by
  simpa only [twistHom, MonoidHom.coe_mk, OneHom.coe_mk, ← ofAdd_nsmul, toAdd_ofAdd] using
    map_pow (twistHom σ) (Multiplicative.ofAdd i) n


/-- `χ(σ) ^ (∑ a, f a)` is the product of the `χ(σ) ^ f a`. -/
theorem twist_sum {α : Type*} (s : Finset α) (f : α → ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist (∑ a ∈ s, f a) σ = ∏ a ∈ s, twist (f a) σ := by
  simpa only [twistHom, MonoidHom.coe_mk, OneHom.coe_mk, ← ofAdd_sum, toAdd_ofAdd] using
    map_prod (twistHom σ) (fun a ↦ Multiplicative.ofAdd (f a)) s

/-- The identity automorphism is not twisted. -/
@[simp]
theorem twist_one (i : ℤ) : twist i (1 : PadicAlgCl p ≃+* PadicAlgCl p) = 1 := by
  simp only [twist, map_one, one_zpow, Units.val_one, PadicInt.coe_one]

/-- The inverse of an automorphism is twisted by the opposite power. -/
@[simp]
theorem twist_inv (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) : twist i σ⁻¹ = twist (-i) σ := by
  simp only [twist, map_inv, inv_zpow', zpow_neg]

/-- `twist_one` for the identity algebra automorphism over a subfield `K`. -/
theorem twist_algEquiv_one {K : Type*} [Field K] [Algebra K (PadicAlgCl p)] (i : ℤ) :
    twist i (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p).toRingEquiv = 1 :=
  twist_one i

section TateCharacter

variable (K : Type*) [Field K] [Algebra K (PadicAlgCl p)]

/-- The cyclotomic character with values in the units of `ℂ_[p]`. -/
noncomputable def tateCharacter : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* ℂ_[p]ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun g => twist 1 g.toRingEquiv
    map_one' := twist_algEquiv_one 1
    map_mul' := twist_algEquiv_mul 1 }

/-- The Tate character acts by the weight-one Tate scalar. -/
@[simp] theorem tateCharacter_apply (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    (tateCharacter K g : ℂ_[p]) = twist 1 g.toRingEquiv := by
  simp only [tateCharacter, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]

variable [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The Tate character takes values fixed by the Galois action. -/
theorem smul_tateCharacter (g h : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    g • (tateCharacter K h : ℂ_[p]) = (tateCharacter K h : ℂ_[p]) := by
  rw [tateCharacter_apply, smul_twist]

end TateCharacter

/-- `twist_inv` for algebra automorphisms over a subfield `K`. -/
@[simp]
theorem twist_algEquiv_inv {K : Type*} [Field K] [Algebra K (PadicAlgCl p)] (i : ℤ)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    twist i σ⁻¹.toRingEquiv = twist (-i) σ.toRingEquiv :=
  twist_inv i σ.toRingEquiv

/-- Twisting by `i` and by `-i` are multiplicative inverses. -/
@[simp]
theorem twist_mul_twist_neg (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist i σ * twist (-i) σ = 1 := by
  rw [← twist_add, add_neg_cancel, twist_zero]

/-- Applying the twisted action of `σ` cancels the twisted action of `σ⁻¹`. -/
theorem twist_mul_smul_twist_inv_mul_inv_smul {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] (i : ℤ)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : ℂ_[p]) :
    twist i σ.toRingEquiv * σ • (twist i σ⁻¹.toRingEquiv * σ⁻¹ • x) = x := by
  rw [twist_algEquiv_inv, algEquiv_smul_mul, smul_twist, algEquiv_smul_inv_smul, ← mul_assoc,
    twist_mul_twist_neg, one_mul]

/-- Twisting by `-i` and by `i` are multiplicative inverses. -/
@[simp]
theorem twist_neg_mul_twist (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist (-i) σ * twist i σ = 1 := by
  rw [← twist_add, neg_add_cancel, twist_zero]

/-- Twisting by `-i` is the multiplicative inverse of twisting by `i`. -/
theorem twist_neg (i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist (-i) σ = (twist i σ)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (twist_mul_twist_neg i σ)).symm

/-- `χ(σ) ^ (n • i)` is the `n`-th integer power of `χ(σ) ^ i`. -/
theorem twist_zsmul (n i : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    twist (n • i) σ = twist i σ ^ n := by
  simpa only [twistHom, MonoidHom.coe_mk, OneHom.coe_mk, ← ofAdd_zsmul, toAdd_ofAdd] using
    map_zpow (twistHom σ) (Multiplicative.ofAdd i) n

/-- `χ(σ) ^ u y = χ(σ) ^ v x` exactly when `χ(σ) ^ (u - v) y = x`. -/
private theorem twist_mul_eq_twist_mul_iff (u v : ℤ) (σ : PadicAlgCl p ≃+* PadicAlgCl p)
    (x y : ℂ_[p]) : twist u σ * y = twist v σ * x ↔ twist (u - v) σ * y = x := by
  have h : twist u σ = twist v σ * twist (u - v) σ := by rw [← twist_add, add_sub_cancel]
  rw [h, mul_assoc, mul_right_inj' (twist_ne_zero v σ)]

/-- **Tate's theorem near `1`.** If `u ≠ v` are integers and `x ∈ ℂ_p` satisfies
`χ(σ) ^ u σ(x) = χ(σ) ^ v x` for every `σ` in some neighbourhood of `1` in
`Gal(PadicAlgCl p / ℚ_p)`, for instance for every `σ` in an open subgroup, then `x = 0`. -/
theorem eq_zero_of_eventually_twist_mul_smul_eq {u v : ℤ} (huv : u ≠ v) {x : ℂ_[p]}
    (hx : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      twist u σ.toRingEquiv * σ • x = twist v σ.toRingEquiv * x) : x = 0 := by
  -- The relation holds on `Gal(PadicAlgCl p / E)` for some finite extension `E` of `ℚ_p`.
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp hx
  refine eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq (K := E) (sub_ne_zero.mpr huv)
    fun σ ↦ ?_
  have h := hE ((E.mem_fixingSubgroup_iff (σ.restrictScalars ℚ_[p])).2
    fun a ha ↦ σ.commutes ⟨a, ha⟩)
  rw [← twist_def, ← twist_mul_eq_twist_mul_iff, ← algEquiv_restrictScalars_smul (R := ℚ_[p])]
  exact h

/-- **Tate's theorem near `1`**, with the twist scalars `χ(σ) ^ u`, `χ(σ) ^ v` written out: see
`eq_zero_of_eventually_twist_mul_smul_eq`. -/
theorem eq_zero_of_eventually_cyclotomicCharacter_zpow_mul_smul_eq {u v : ℤ} (huv : u ≠ v)
    {x : ℂ_[p]} (hx : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      algebraMap ℚ_[p] ℂ_[p]
          (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ u : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        σ • x =
      algebraMap ℚ_[p] ℂ_[p]
          (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ v : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        x) : x = 0 :=
  eq_zero_of_eventually_twist_mul_smul_eq huv (by simpa only [← twist_def] using hx)

/-- **Tate's calculation of `H⁰(G_K, ℂ_p(i))`.** Let `K` be a finite extension of `ℚ_p` inside
`PadicAlgCl p`. The elements of `ℂ_p` with `χ(σ) ^ i σ(x) = x` for every
`σ ∈ Gal(PadicAlgCl p / K)` are those of `K` for `i = 0` (the Ax–Sen–Tate theorem) and only `0`
for `i ≠ 0`. -/
theorem forall_cyclotomicCharacter_zpow_mul_smul_eq_iff
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] (i : ℤ) (x : ℂ_[p]) :
    (∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      algebraMap ℚ_[p] ℂ_[p]
          (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        σ • x = x) ↔
      if i = 0 then x ∈ Set.range fun a : K ↦ ((a : PadicAlgCl p) : ℂ_[p]) else x = 0 := by
  split_ifs with hi
  · subst hi
    simp only [zpow_zero, Units.val_one, PadicInt.coe_one, map_one, one_mul]
    rw [← fixedPoints_algEquiv_eq_range]
    exact Iff.rfl
  · exact ⟨eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq hi, by
      rintro rfl σ
      rw [algEquiv_smul_zero, mul_zero]⟩

section TwistSpace

open Filter Module

variable {Γ : Type*} [Monoid Γ]

/-- The `PadicAlgCl p`-subspace of elements `c : ℂ_[p]` transforming by the `m`-th power of the
cyclotomic character near `1` along `j`: `j g • c = twist m (j g).toRingEquiv * c` for `g` in
`comap j (𝓝 1)`. -/
noncomputable def twistSpace (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℤ) :
    Submodule (PadicAlgCl p) ℂ_[p] where
  carrier := {c | ∀ᶠ g in comap j (𝓝 1), j g • c = twist m (j g).toRingEquiv * c}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ha, hb] with g ha hb
    rw [algEquiv_smul_add, ha, hb, mul_add]
  smul_mem' a x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    filter_upwards [hx, (eventually_smul_comm a x).comap j] with g hx ha
    rw [ha, hx, mul_smul_comm]

/-- Membership characterization of `twistSpace j m`. -/
theorem mem_twistSpace {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {m : ℤ} {c : ℂ_[p]} :
    c ∈ twistSpace j m ↔ ∀ᶠ g in comap j (𝓝 1), j g • c = twist m (j g).toRingEquiv * c :=
  Iff.rfl

/-- The product of elements in `twistSpace j m` and `twistSpace j n` lies in
`twistSpace j (m + n)`. -/
theorem mul_mem_twistSpace {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {m n : ℤ}
    {c d : ℂ_[p]} (hc : c ∈ twistSpace j m) (hd : d ∈ twistSpace j n) :
    c * d ∈ twistSpace j (m + n) := by
  rw [mem_twistSpace] at hc hd ⊢
  filter_upwards [hc, hd] with g hgc hgd
  rw [algEquiv_smul_mul, hgc, hgd, twist_add]
  ring

/-- The inverse of an element in `twistSpace j m` lies in `twistSpace j (-m)`. -/
theorem inv_mem_twistSpace {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {m : ℤ} {c : ℂ_[p]}
    (hc : c ∈ twistSpace j m) : c⁻¹ ∈ twistSpace j (-m) := by
  rw [mem_twistSpace] at hc ⊢
  filter_upwards [hc] with g hg
  rw [algEquiv_smul_inv, hg, mul_inv, ← twist_neg]

/-- Given a chosen nonzero element `d ∈ twistSpace j n`, multiplication by `d` defines a
`PadicAlgCl p`-linear equivalence `twistSpace j m ≃ₗ[PadicAlgCl p] twistSpace j (m + n)`,
with inverse given by multiplication by `d⁻¹`. The equivalence depends on the choice of `d`. -/
noncomputable def twistSpaceEquivOfMem
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {n : ℤ} {d : ℂ_[p]}
    (m : ℤ) (hd : d ≠ 0) (hmem : d ∈ twistSpace j n) :
    twistSpace j m ≃ₗ[PadicAlgCl p] twistSpace j (m + n) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨x.val * d, mul_mem_twistSpace x.property hmem⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x.val y.val d)
      map_smul' := fun a x ↦ Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
    { toFun := fun y ↦ ⟨y.val * d⁻¹, by
        simpa only [add_neg_cancel_right] using
          mul_mem_twistSpace y.property (inv_mem_twistSpace hmem)⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x.val y.val d⁻¹)
      map_smul' := fun a x ↦ Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
    (by ext y; simp [hd]) (by ext x; simp [hd])

@[simp]
theorem twistSpaceEquivOfMem_apply
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {m n : ℤ} {d : ℂ_[p]}
    (hd : d ≠ 0) (hmem : d ∈ twistSpace j n) (x : twistSpace j m) :
    ((twistSpaceEquivOfMem m hd hmem x : twistSpace j (m + n)) : ℂ_[p]) = x.val * d := by
  rfl

@[simp]
theorem twistSpaceEquivOfMem_symm_apply
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {m n : ℤ} {d : ℂ_[p]}
    (hd : d ≠ 0) (hmem : d ∈ twistSpace j n) (y : twistSpace j (m + n)) :
    (((twistSpaceEquivOfMem m hd hmem).symm y : twistSpace j m) : ℂ_[p]) = y.val * d⁻¹ := by
  rfl

/-- For every weight `m : ℤ`, `twistSpace j m` and `twistSpace j (-m)` are isomorphic as
`PadicAlgCl p`-vector spaces. -/
theorem nonempty_twistSpace_equiv_neg
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℤ) :
    Nonempty (twistSpace j m ≃ₗ[PadicAlgCl p] twistSpace j (-m)) := by
  by_cases hne : ∃ c₀ : ℂ_[p], c₀ ≠ 0 ∧ c₀ ∈ twistSpace j m
  · obtain ⟨c₀, hc₀, hmem⟩ := hne
    have hinv : c₀⁻¹ ∈ twistSpace j (-m) := inv_mem_twistSpace hmem
    refine ⟨(twistSpaceEquivOfMem m (mul_ne_zero (inv_ne_zero hc₀) (inv_ne_zero hc₀))
      (mul_mem_twistSpace hinv hinv)).trans (LinearEquiv.ofEq _ _ ?_)⟩
    congr 1
    ring
  · have hbot1 : twistSpace j m = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun c hc ↦ by_contra fun hne0 ↦ hne ⟨c, hne0, hc⟩
    have hbot2 : twistSpace j (-m) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun c hc ↦ by_contra fun hne0 ↦
        hne ⟨c⁻¹, inv_ne_zero hne0, by simpa only [neg_neg] using inv_mem_twistSpace hc⟩
    exact ⟨(LinearEquiv.ofEq _ _ hbot1).trans (LinearEquiv.ofEq _ _ hbot2).symm⟩

/-- For every weight `m : ℤ`, `twistSpace j (-m)` and `twistSpace j m` have the same
`PadicAlgCl p`-dimension. -/
theorem finrank_twistSpace_neg
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℤ) :
    finrank (PadicAlgCl p) (twistSpace j (-m)) = finrank (PadicAlgCl p) (twistSpace j m) :=
  let ⟨e⟩ := nonempty_twistSpace_equiv_neg j m
  e.symm.finrank_eq

end TwistSpace

end PadicComplex

namespace TauCeti

section CyclotomicCharacter

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra K (PadicAlgCl p)]

/-- The continuous cyclotomic character on the native Galois group `Gal(PadicAlgCl p / K)`. -/
noncomputable def padicAlgClContinuousCyclotomicCharacter :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →ₜ* ℤ_[p]ˣ :=
  ⟨(cyclotomicCharacter (PadicAlgCl p) p).comp
    (MulSemiringAction.toRingAut (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (PadicAlgCl p)),
    cyclotomicCharacter.continuous p K (PadicAlgCl p)⟩

/-- The continuous cyclotomic character is Mathlib's character of the underlying automorphism. -/
@[simp]
theorem padicAlgClContinuousCyclotomicCharacter_apply
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClContinuousCyclotomicCharacter p K σ =
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv := by
  simp [padicAlgClContinuousCyclotomicCharacter]

end CyclotomicCharacter

namespace GaloisRep

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommSemiring O] [Algebra ℤ_[p] O]
  {Γ : Type*} [Monoid Γ]

/-- The cyclotomic character `χ ∘ j` of `Γ`. -/
noncomputable def cyclotomicCharacterComp (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    Γ →* ℤ_[p]ˣ :=
  (padicAlgClContinuousCyclotomicCharacter p ℚ_[p]).toMonoidHom.comp j

/-- The cyclotomic character of `Γ` at `γ` is that of `j γ`. -/
theorem cyclotomicCharacterComp_apply (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (γ : Γ) :
    cyclotomicCharacterComp j γ =
      _root_.cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv := by
  rw [cyclotomicCharacterComp, MonoidHom.comp_apply]
  -- the monoid hom underlying a continuous monoid hom has the same values
  exact padicAlgClContinuousCyclotomicCharacter_apply (p := p) (K := ℚ_[p]) (j γ)

variable (O) in
/-- `O(1)`: the action of `Γ` on `O` by the cyclotomic character. -/
noncomputable def cyclotomicRep (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    Representation O Γ O :=
  Representation.ofLinearCharacter
    ((Units.map (algebraMap ℤ_[p] O).toMonoidHom).comp (cyclotomicCharacterComp j))

/-- `γ` acts on `O(1)` by multiplication by `χ(j γ)`. -/
@[simp]
theorem cyclotomicRep_apply (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (γ : Γ) (x : O) :
    GaloisRep.cyclotomicRep O j γ x = (cyclotomicCharacterComp j γ : ℤ_[p]) • x := by
  rw [cyclotomicRep, Representation.ofLinearCharacter_apply, Algebra.smul_def, MonoidHom.comp_apply,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

end GaloisRep

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The Tate twist `ℂ_p(i)` as a continuous representation on the fixed carrier `ℂ_p`. -/
noncomputable def padicComplexTateTwistContinuousRep (i : ℤ) :
    ContinuousRep (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℚ_[p] ℂ_[p] :=
  (ContinuousRep.ofDistribMulAction _ ℚ_[p] ℂ_[p]).twist
    ((padicIntUnitsInclusion p).comp (padicAlgClContinuousCyclotomicCharacter p K ^ i))

/-- The action on the fixed carrier `ℂ_p` is the Galois action multiplied by `χ(σ)^i`. -/
@[simp]
theorem padicComplexTateTwistContinuousRep_apply (i : ℤ)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : ℂ_[p]) :
    padicComplexTateTwistContinuousRep p K i σ x =
      (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]) :
        ℚ_[p]) • (σ • x) := by
  simp only [padicComplexTateTwistContinuousRep, ContinuousRep.twist_apply,
    ContinuousRep.ofDistribMulAction_apply, ContinuousMonoidHom.comp_toFun,
    ContinuousMonoidHom.zpow_apply, coe_padicIntUnitsInclusion_apply,
    padicAlgClContinuousCyclotomicCharacter_apply]

/-- The Tate twist `ℂ_p(i)` as a Banach representation of `G_K` over `ℚ_p`.
Its action is computed by `padicComplexTateTwistContinuousRep_apply`. -/
noncomputable abbrev padicComplexTateTwist (i : ℤ) :
    BanachRep.{0} ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :=
  BanachRep.of (padicComplexTateTwistContinuousRep p K i)

end TauCeti

/-- The Tate-twist scalar `τ ↦ PadicComplex.twist i τ.toRingEquiv` is continuous on
`Gal(PadicAlgCl p / K)`. -/
@[fun_prop]
theorem PadicComplex.continuous_twist (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [Algebra K (PadicAlgCl p)] (i : ℤ) :
    Continuous fun τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p ↦
      PadicComplex.twist i τ.toRingEquiv := by
  have hcont : Continuous fun τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p ↦
      algebraMap ℚ_[p] ℂ_[p]
        (((TauCeti.padicIntUnitsInclusion p).comp
          (TauCeti.padicAlgClContinuousCyclotomicCharacter p K ^ i) τ : ℚ_[p]ˣ) : ℚ_[p]) :=
    (continuous_algebraMap ℚ_[p] ℂ_[p]).comp <| Units.continuous_val.comp
      ((TauCeti.padicIntUnitsInclusion p).comp
        (TauCeti.padicAlgClContinuousCyclotomicCharacter p K ^ i)).continuous
  refine hcont.congr fun τ ↦ ?_
  simp only [PadicComplex.twist_def, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.zpow_apply,
    TauCeti.coe_padicIntUnitsInclusion_apply, TauCeti.padicAlgClContinuousCyclotomicCharacter_apply]
