/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.MonoidAlgebra.Torsion
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# The Zariski closure of the powers of a point

Let `G = Spec H` be an affine group over a field `k` and `γ ∈ G(k)` a rational point. The Zariski
closure `S` of the cyclic subgroup `{γⁿ : n ∈ ℤ}` is the closed subgroup cut out by
`TauCeti.HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)`: its coordinate ring is the Hopf quotient
`O(S) = H ⧸ I` (`CommHopfAlgCat.quotient`), where `I` consists of the functions vanishing at
every power of `γ` (`TauCeti.HopfIdeal.mem_vanishingIdeal_zpowers_iff`).

The **eigenvalue group** `Λ_γ = TauCeti.HopfAlgebra.eigenvalueSubgroup γ ≤ kˣ` consists of the units
`z` for which some function `f ∈ H` satisfies `f(γⁿ) = zⁿ` for every `n ∈ ℤ`. Such an `f` restricts
to a character of `S` whose value at `γ` is `z`, so `Λ_γ` is the group of values at `γ` of the
characters of `S`. By `TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup`,
`Λ_γ` is the set of eigenvalues in `k` of `γ` on the finite-dimensional representations of `G`,
and `γ` is neat exactly when `Λ_γ` is torsion free
(`TauCeti.HopfAlgebra.isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup`).

Sending `z ∈ Λ_γ` to the class of a function realizing it defines an injective algebra map
`k[Λ_γ] → O(S)` (`TauCeti.HopfAlgebra.eigenvalueSubgroupAlgHom`): distinct characters `n ↦ zⁿ`
of `ℤ` are linearly independent. When `k` is algebraically closed and `γ` is semisimple, `γ` acts
diagonalizably on every finite-dimensional representation, so every function on `S` is a linear
combination of such characters and the map is an isomorphism
`k[Λ_γ] ≃ O(S)` (`TauCeti.HopfAlgebra.eigenvalueSubgroupAlgEquiv`). This file only proves that this
is an isomorphism of algebras; its compatibility with the Hopf structures, which would identify `S`
with the diagonalizable group with character group `Λ_γ`, is not formalized here.

The consequence is the characterization of neat semisimple points by their cyclic closures
(`TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint`):
over an algebraically closed field, the Zariski closure of the powers of a semisimple point is
(geometrically) connected exactly when the point is neat. A connected closure always forces
neatness (`TauCeti.HopfAlgebra.isNeatPoint_of_connectedSpace`), since a torsion element of `Λ_γ`
gives a nontrivial idempotent of `k[Λ_γ] ⊆ O(S)`. For the converse, `k[Λ_γ]` is a domain after any
extension of scalars when `Λ_γ` is torsion free.

Both hypotheses of the converse are needed. Over `k` of characteristic `p > 0`, the unipotent
point `γ = !![1, 1; 0, 1]` of `GL₂` is neat (its only eigenvalue is `1`), but `γᵖ = 1`, so its
closure is a finite group of order `p` and is disconnected. Over `ℝ`, a rotation of order `3` in
`SO₂` is semisimple and neat (its only real eigenvalue on any representation is `1`), but its
closure is the constant group `ℤ/3ℤ` (three real points), which is disconnected, while
`ℝ[Λ_γ] = ℝ`. In the other direction, the closure of `-1 ∈ 𝔾ₘ` is `μ₂`, which is disconnected,
and indeed `-1` is not neat. In characteristic zero, a nontrivial unipotent point has trivial
eigenvalue group but closure `𝔾ₐ`, so `k[Λ_γ] → O(S)` is not surjective without semisimplicity.

## Main declarations

* `TauCeti.HopfAlgebra.eigenvalueSubgroupAlgHom`: the injective algebra map `k[Λ_γ] → O(S)`.
* `TauCeti.HopfAlgebra.eigenvalueSubgroupAlgEquiv`: for semisimple `γ` over an algebraically closed
  field, `k[Λ_γ] ≃ O(S)`.
* `TauCeti.HopfAlgebra.isNeatPoint_of_connectedSpace`: if `S` is connected, then `γ` is neat.
* `TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers`: for neat
  semisimple `γ` over an algebraically closed field, `S` is geometrically connected.
* `TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint`:
  for semisimple `γ` over an algebraically closed field, `S` is geometrically connected exactly
  when `γ` is neat.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.1.8.
* A. Borel, *Linear Algebraic Groups*, second edition, Springer (1991), §8.4 and §8.7.
* J. S. Milne, *Algebraic Groups* (2017), §§12.a and 12.c.
-/

public section

open WithConv Module
open scoped TensorProduct

namespace TauCeti

namespace HopfAlgebra

universe u v

section Closure

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- Two functions on the closure `S` of the powers of `γ` are equal when they agree at every power
`γⁿ`: `TauCeti.HopfIdeal.eq_zero_of_forall_liftQuotientPoint_apply_eq_zero` applied to their
difference. -/
private theorem eq_of_forall_liftQuotientPoint_zpow_apply_eq {γ : WithConv (H →ₐ[k] k)}
    {x y : CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))}
    (h : ∀ n : ℤ, (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) (γ ^ n)
        fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n).ofConv x =
      (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) (γ ^ n)
        fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n).ofConv y) :
    x = y := by
  refine sub_eq_zero.mp (HopfIdeal.eq_zero_of_forall_liftQuotientPoint_apply_eq_zero _ _ ?_)
  rintro ⟨_, n, rfl⟩
  rw [map_sub, sub_eq_zero]
  exact h n

/-- The class in `O(S)` of a function realizing an element of the eigenvalue group, as a monoid
homomorphism: it is the character of the closure with the given value at `γ`. -/
private noncomputable def eigenvalueSubgroupMonoidHom (γ : WithConv (H →ₐ[k] k)) :
    eigenvalueSubgroup γ →* CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) where
  toFun z := Ideal.Quotient.mk _ (mem_eigenvalueSubgroup_iff.mp z.property).choose
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _)]
    refine eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_
    rw [CommHopfAlgCat.liftQuotientPoint_mk, CommHopfAlgCat.liftQuotientPoint_mk,
      (mem_eigenvalueSubgroup_iff.mp (eigenvalueSubgroup γ).one_mem).choose_spec, map_one,
      one_zpow, Units.val_one]
  map_mul' z w := by
    rw [← map_mul]
    refine eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_
    rw [CommHopfAlgCat.liftQuotientPoint_mk, CommHopfAlgCat.liftQuotientPoint_mk, map_mul,
      (mem_eigenvalueSubgroup_iff.mp (z * w).property).choose_spec,
      (mem_eigenvalueSubgroup_iff.mp z.property).choose_spec,
      (mem_eigenvalueSubgroup_iff.mp w.property).choose_spec,
      Subgroup.coe_mul, mul_zpow, Units.val_mul]

/-- The monoid homomorphism `Λ_γ → O(S)` sends `z` to the class of the chosen function realizing
it. -/
private theorem eigenvalueSubgroupMonoidHom_apply (γ : WithConv (H →ₐ[k] k))
    (z : eigenvalueSubgroup γ) :
    eigenvalueSubgroupMonoidHom γ z =
      Ideal.Quotient.mk _ (mem_eigenvalueSubgroup_iff.mp z.property).choose :=
  rfl

/-- The algebra map `k[Λ_γ] → O(S)` from the group algebra of the eigenvalue group of `γ` to the
coordinate ring of the Zariski closure `S` of the powers of `γ`, sending `z` to the class of any
function `f` with `f(γⁿ) = zⁿ` (`TauCeti.HopfAlgebra.eigenvalueSubgroupAlgHom_single_one`). It is
injective (`TauCeti.HopfAlgebra.eigenvalueSubgroupAlgHom_injective`), and bijective for semisimple
`γ` over an algebraically closed field
(`TauCeti.HopfAlgebra.eigenvalueSubgroupAlgHom_surjective`). -/
noncomputable def eigenvalueSubgroupAlgHom (γ : WithConv (H →ₐ[k] k)) :
    MonoidAlgebra k (eigenvalueSubgroup γ) →ₐ[k]
      CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) :=
  MonoidAlgebra.lift k _ (eigenvalueSubgroup γ) (eigenvalueSubgroupMonoidHom γ)

/-- The algebra map `k[Λ_γ] → O(S)` sends `z ∈ Λ_γ` to the class of any function `f` with
`f(γⁿ) = zⁿ` for every `n`. -/
theorem eigenvalueSubgroupAlgHom_single_one {γ : WithConv (H →ₐ[k] k)}
    (z : eigenvalueSubgroup γ) {f : H}
    (hf : ∀ n : ℤ, (γ ^ n).ofConv f = (((z : kˣ) ^ n : kˣ) : k)) :
    eigenvalueSubgroupAlgHom γ (MonoidAlgebra.single z 1) =
      Ideal.Quotient.mk (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal f := by
  rw [eigenvalueSubgroupAlgHom, MonoidAlgebra.lift_single, one_smul,
    eigenvalueSubgroupMonoidHom_apply]
  refine eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_
  rw [CommHopfAlgCat.liftQuotientPoint_mk, CommHopfAlgCat.liftQuotientPoint_mk,
    (mem_eigenvalueSubgroup_iff.mp z.property).choose_spec, hf]

/-- Evaluating the image of `p ∈ k[Λ_γ]` at `γⁿ` gives `∑ p(z) zⁿ`. -/
private theorem liftQuotientPoint_eigenvalueSubgroupAlgHom (γ : WithConv (H →ₐ[k] k))
    (p : MonoidAlgebra k (eigenvalueSubgroup γ)) (n : ℤ) :
    (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) (γ ^ n)
        fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n).ofConv
        (eigenvalueSubgroupAlgHom γ p) =
      p.coeff.sum fun z c ↦ c * (((z : kˣ) ^ n : kˣ) : k) := by
  rw [eigenvalueSubgroupAlgHom, MonoidAlgebra.lift_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun z _ ↦ ?_
  rw [map_smul, smul_eq_mul, eigenvalueSubgroupMonoidHom_apply,
    CommHopfAlgCat.liftQuotientPoint_mk, (mem_eigenvalueSubgroup_iff.mp z.property).choose_spec]

/-- **The characters of the closure are linearly independent.** The algebra map `k[Λ_γ] → O(S)` is
injective: the characters `n ↦ zⁿ` of `ℤ` attached to distinct `z` are linearly independent. -/
theorem eigenvalueSubgroupAlgHom_injective (γ : WithConv (H →ₐ[k] k)) :
    Function.Injective (eigenvalueSubgroupAlgHom γ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  -- The character `ofAdd n ↦ zⁿ` of `Multiplicative ℤ` attached to `z`.
  let χ : eigenvalueSubgroup γ → Multiplicative ℤ →* k := fun z ↦
    (Units.coeHom k).comp (zpowersHom kˣ (z : kˣ))
  have hχ_apply (z : eigenvalueSubgroup γ) (x : Multiplicative ℤ) :
      χ z x = (((z : kˣ) ^ Multiplicative.toAdd x : kˣ) : k) := by
    rw [MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply]
  have hχ : Function.Injective χ := by
    intro z w h
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    rw [hχ_apply, hχ_apply, toAdd_ofAdd, zpow_one, zpow_one] at h1
    exact Subtype.ext (Units.ext h1)
  have hli := (linearIndependent_monoidHom (Multiplicative ℤ) k).comp χ hχ
  rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_zero]
  refine linearIndependent_iff.mp hli p.coeff (funext fun x ↦ ?_)
  have h := congrArg (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
    (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k)
    (γ ^ Multiplicative.toAdd x) fun f hf ↦
      (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf _).ofConv hp
  rw [liftQuotientPoint_eigenvalueSubgroupAlgHom, map_zero] at h
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply, ← h,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hχ_apply]

end Closure

section Connected

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- For a semisimple point over an algebraically closed field, every function on the closure of
its powers is, on those powers, a linear combination of characters `n ↦ zⁿ` with `z` in the
eigenvalue group. -/
private theorem exists_eigenvalueSubgroupAlgHom_eq [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) (f : H) :
    ∃ p : MonoidAlgebra k (eigenvalueSubgroup γ),
      ∀ n : ℤ, (p.coeff.sum fun z c ↦ c * (((z : kˣ) ^ n : kˣ) : k)) = (γ ^ n).ofConv f := by
  obtain ⟨N, hN, hfN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) f
  have : Module.Finite k N := Module.Finite.equiv N.toSubmoduleEquiv.symm
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) N
  set φ : Module.Dual k N := Coalgebra.counit ∘ₗ SMulMemClass.subtype N
  -- `γ` acts on `N` diagonalizably, and the claim is additive in the vector of `N`.
  have htop := Module.End.IsSemisimple.iSup_eigenspace_eq_top
    (hγ.isSemisimple_basePointsRepresentation (M := N))
  have key : ∀ x : N, ∃ p : MonoidAlgebra k (eigenvalueSubgroup γ),
      ∀ n : ℤ, (p.coeff.sum fun z c ↦ c * (((z : kˣ) ^ n : kˣ) : k)) = φ (ρ (γ ^ n) x) := by
    intro x
    have hx : x ∈ ⨆ μ : k, (ρ γ).eigenspace μ := htop ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, fun n ↦ by simp⟩
      have hev : (ρ γ).HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩
      have hμ : μ ≠ 0 := Comodule.ne_zero_of_hasEigenvalue_endOfPoint γ
        ((Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation γ μ).mpr hev)
      have hxz : x ∈ (ρ γ).eigenspace ((Units.mk0 μ hμ : kˣ) : k) := by rwa [Units.val_mk0]
      refine ⟨MonoidAlgebra.single ⟨Units.mk0 μ hμ, mem_eigenvalueSubgroup_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hxz, hx0⟩)⟩ (φ x), fun n ↦ ?_⟩
      rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
        MonoidHom.zpow_apply_of_mem_eigenspace _ hxz, map_smul, smul_eq_mul, mul_comm]
    | zero => exact ⟨0, fun n ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      refine ⟨p + q, fun n ↦ ?_⟩
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ zero_mul _)
        (fun _ _ _ ↦ add_mul _ _ _), hp, hq, map_add, map_add]
  obtain ⟨p, hp⟩ := key ⟨f, hfN⟩
  refine ⟨p, fun n ↦ ?_⟩
  rw [hp, ← Comodule.apply_matrixCoefficient, Comodule.matrixCoefficient_counit_comp_subtype]

/-- **Functions on the closure of a semisimple point are spanned by characters.** Over an
algebraically closed field, for semisimple `γ` the algebra map `k[Λ_γ] → O(S)` is surjective. -/
theorem eigenvalueSubgroupAlgHom_surjective [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) : Function.Surjective (eigenvalueSubgroupAlgHom γ) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hp⟩ := exists_eigenvalueSubgroupAlgHom_eq hγ f
  refine ⟨p, eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_⟩
  rw [liftQuotientPoint_eigenvalueSubgroupAlgHom, hp, CommHopfAlgCat.liftQuotientPoint_mk]

/-- **The coordinate ring of the closure of the powers of a semisimple point.** Over an
algebraically closed field, the Zariski closure `S` of the powers of a semisimple point `γ` has
coordinate ring `O(S) ≃ k[Λ_γ]`, the group algebra of the eigenvalue group of `γ`. -/
noncomputable def eigenvalueSubgroupAlgEquiv [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) :
    MonoidAlgebra k (eigenvalueSubgroup γ) ≃ₐ[k]
      CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) :=
  AlgEquiv.ofBijective (eigenvalueSubgroupAlgHom γ)
    ⟨eigenvalueSubgroupAlgHom_injective γ, eigenvalueSubgroupAlgHom_surjective hγ⟩

/-- The equivalence `k[Λ_γ] ≃ O(S)` is the algebra map
`TauCeti.HopfAlgebra.eigenvalueSubgroupAlgHom`. -/
@[simp]
theorem coe_eigenvalueSubgroupAlgEquiv [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) :
    ⇑(eigenvalueSubgroupAlgEquiv hγ) = eigenvalueSubgroupAlgHom γ :=
  AlgEquiv.coe_ofBijective _ _

end Connected

section ConnectedSpace

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- **A connected cyclic closure forces neatness.** If the Zariski closure of the powers of `γ` is
connected, then `γ` is neat. No semisimplicity is needed: a torsion element of the eigenvalue
group would give a nontrivial idempotent of `k[Λ_γ]`, which embeds in the reduced coordinate ring
of the closure. -/
theorem isNeatPoint_of_connectedSpace {γ : WithConv (H →ₐ[k] k)}
    [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))))] :
    IsNeatPoint γ := by
  have hinj := eigenvalueSubgroupAlgHom_injective γ
  have : ConnectedSpace (PrimeSpectrum (MonoidAlgebra k (eigenvalueSubgroup γ))) :=
    (eigenvalueSubgroupAlgHom γ).toRingHom.connectedSpace_primeSpectrum_of_injective hinj
  have : IsReduced (MonoidAlgebra k (eigenvalueSubgroup γ)) :=
    isReduced_of_injective (eigenvalueSubgroupAlgHom γ) hinj
  exact isNeatPoint_of_isMulTorsionFree_eigenvalueSubgroup
    (isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace k _)

end ConnectedSpace

section GeometricallyConnected

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- **A neat semisimple point has a geometrically connected cyclic closure.** Over an
algebraically closed field, the Zariski closure of the powers of a neat semisimple point is
geometrically connected. -/
theorem geometricallyConnected_quotient_vanishingIdeal_zpowers [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) (hneat : IsNeatPoint γ) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) := by
  -- The coordinate ring is `k[Λ_γ]`, which remains a domain after every extension of scalars
  -- since `Λ_γ` is torsion free.
  have : IsMulTorsionFree (eigenvalueSubgroup γ) :=
    (isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup γ).mp hneat
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  let e := ((Algebra.TensorProduct.congr (eigenvalueSubgroupAlgEquiv hγ).symm AlgEquiv.refl).trans
    (Algebra.TensorProduct.comm k _ K)).toRingEquiv.trans
      (MonoidAlgebra.scalarTensorEquiv k K).toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mpr inferInstance

/-- **Neat semisimple points are those with connected cyclic closure.** Over an algebraically
closed field, the Zariski closure of the powers of a semisimple point `γ` is geometrically
connected exactly when `γ` is neat. -/
theorem geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) :
    geometricallyConnectedCommHopfAlgProperty k
        (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
          (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) ↔
      IsNeatPoint γ := by
  refine ⟨fun h ↦ ?_, geometricallyConnected_quotient_vanishingIdeal_zpowers hγ⟩
  have := h.connectedSpace
  exact isNeatPoint_of_connectedSpace

end GeometricallyConnected

end HopfAlgebra

end TauCeti
