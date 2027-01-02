/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Arens.Basic
public import TauCeti.Analysis.Normed.Module.Dual.ArensRegular
public import TauCeti.Analysis.Normed.Ring.Quotient.Basic

/-!
# Arens regular algebras

A normed algebra `A` is *Arens regular* if its two Arens products on the bidual agree, that is, if
its multiplication is an Arens regular bilinear map: `(ContinuousLinearMap.mul 𝕜 A).IsArensRegular`.
This file translates the theory of Arens regular bilinear maps to the products `TauCeti.arensMul`
and `TauCeti.arensMulRev`.

* `TauCeti.isArensRegular_mul_iff`: regularity is the equality of the two products.
* `TauCeti.isArensRegular_mul_iff_forall_tendsto`: `A` is Arens regular iff for all bounded
  sequences `a`, `b` and every functional `f` the iterated limits of `f (a m * b n)` are equal
  whenever they exist. By `ContinuousLinearMap.isArensRegular_iff_isWeaklyCompact`, this holds iff
  all the operators `a ↦ (b ↦ f (a * b))` are weakly compact.
* `ContinuousLinearMap.not_isArensRegular_mul_of_forall_lt`: if `f (a m * b n)` takes one value for
  `m < n` and another for `n < m`, for some bounded sequences `a` and `b`, then `A` is not Arens
  regular.
* The topological center for the first product consists of the `F` for which left multiplication by
  `F` is weak-star continuous for `TauCeti.arensMul`, and the one for the second product of the `G`
  for which right multiplication by `G` is weak-star continuous for `TauCeti.arensMulRev`. In
  either case these are the elements at which the two products agree
  (`TauCeti.mem_arensTopologicalCenter_mul_iff`,
  `TauCeti.mem_arensTopologicalCenter_mul_flip_iff`), and they are closed under the corresponding
  product.
* A functional `f` is weakly almost periodic iff the two products of any `F` and `G` agree at `f`
  (`TauCeti.mem_weaklyAlmostPeriodic_mul_iff`), and iff the iterated limits of `f (a m * b n)` are
  equal whenever they exist (`TauCeti.mem_weaklyAlmostPeriodic_mul_iff_forall_tendsto`).
* `NonUnitalSubalgebra.isArensRegular_mul` and `ContinuousLinearMap.IsArensRegular.quotient`:
  subalgebras and quotients of Arens regular algebras are Arens regular. More generally, regularity
  is inherited along continuous homomorphisms that are bounded below
  (`ContinuousLinearMap.IsArensRegular.mul_of_norm_le_mul_norm`) or open
  (`ContinuousLinearMap.IsArensRegular.mul_of_isOpenMap`).

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.6 and Theorem 2.6.17.
-/

public section

open Bornology ContinuousLinearMap Filter Function NormedSpace Set
open scoped NNReal Topology

-- Shorten instance search for the iterated duals, as in the basic Arens construction.
attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup ContinuousLinearMap.strongBidualNormedSpace

namespace TauCeti

section TopologicalCenter

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {F G : StrongDual 𝕜 (StrongDual 𝕜 A)}

/-- The multiplication of a normed algebra is Arens regular iff the two Arens products agree. -/
theorem isArensRegular_mul_iff :
    (ContinuousLinearMap.mul 𝕜 A).IsArensRegular ↔ arensMul 𝕜 A = arensMulRev 𝕜 A := by
  rw [isArensRegular_def, arensExtension_mul, arensExtension_mul_flip,
    ContinuousLinearMap.flip_flip]

/-- The topological center for the first Arens product consists of the elements `F` for which
`G ↦ arensMul 𝕜 A F G` is weak-star continuous. -/
theorem mem_arensTopologicalCenter_mul_iff_continuous :
    F ∈ (ContinuousLinearMap.mul 𝕜 A).arensTopologicalCenter ↔
      Continuous fun G : WeakDual 𝕜 (StrongDual 𝕜 A) ↦
        StrongDual.toWeakDual (arensMul 𝕜 A F G.toStrongDual) := by
  rw [mem_arensTopologicalCenter_iff_continuous, arensExtension_mul]

/-- The topological center for the second Arens product consists of the elements `G` for which
`F ↦ arensMulRev 𝕜 A F G` is weak-star continuous. -/
theorem mem_arensTopologicalCenter_mul_flip_iff_continuous :
    G ∈ (ContinuousLinearMap.mul 𝕜 A).flip.arensTopologicalCenter ↔
      Continuous fun F : WeakDual 𝕜 (StrongDual 𝕜 A) ↦
        StrongDual.toWeakDual (arensMulRev 𝕜 A F.toStrongDual G) := by
  simp only [mem_arensTopologicalCenter_iff_continuous, arensExtension_mul_flip, flip_apply]

/-- The topological center for the first Arens product is closed under that product. -/
theorem arensMul_mem_arensTopologicalCenter
    (hF : F ∈ (ContinuousLinearMap.mul 𝕜 A).arensTopologicalCenter)
    (hG : G ∈ (ContinuousLinearMap.mul 𝕜 A).arensTopologicalCenter) :
    arensMul 𝕜 A F G ∈ (ContinuousLinearMap.mul 𝕜 A).arensTopologicalCenter := by
  rw [mem_arensTopologicalCenter_mul_iff_continuous] at *
  simpa [comp_def, arensMul_assoc] using hF.comp hG

/-- The topological center for the second Arens product is closed under that product. -/
theorem arensMulRev_mem_arensTopologicalCenter
    (hF : F ∈ (ContinuousLinearMap.mul 𝕜 A).flip.arensTopologicalCenter)
    (hG : G ∈ (ContinuousLinearMap.mul 𝕜 A).flip.arensTopologicalCenter) :
    arensMulRev 𝕜 A F G ∈ (ContinuousLinearMap.mul 𝕜 A).flip.arensTopologicalCenter := by
  rw [mem_arensTopologicalCenter_mul_flip_iff_continuous] at *
  simpa [comp_def, arensMulRev_assoc] using hG.comp hF

/-- An element `F` lies in the topological center for the first Arens product iff the two products
of `F` and `G` agree for every `G`. -/
theorem mem_arensTopologicalCenter_mul_iff :
    F ∈ (ContinuousLinearMap.mul 𝕜 A).arensTopologicalCenter ↔
      ∀ G, arensMul 𝕜 A F G = arensMulRev 𝕜 A F G := by
  simp only [mem_arensTopologicalCenter_iff, arensExtension_mul, arensExtension_mul_flip,
    flip_apply]

/-- An element `G` lies in the topological center for the second Arens product iff the two products
of `F` and `G` agree for every `F`. -/
theorem mem_arensTopologicalCenter_mul_flip_iff :
    G ∈ (ContinuousLinearMap.mul 𝕜 A).flip.arensTopologicalCenter ↔
      ∀ F, arensMul 𝕜 A F G = arensMulRev 𝕜 A F G := by
  simp only [mem_arensTopologicalCenter_iff, ContinuousLinearMap.flip_flip, arensExtension_mul,
    arensExtension_mul_flip, flip_apply, eq_comm]

end TopologicalCenter

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalSeminormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- **The double-limit criterion for Arens regularity** of a normed algebra: `A` is Arens regular
iff for all bounded sequences `a` and `b` and every continuous functional `f` the iterated limits
of `f (a m * b n)` are equal whenever they exist. -/
theorem isArensRegular_mul_iff_forall_tendsto :
    (ContinuousLinearMap.mul 𝕜 A).IsArensRegular ↔
      ∀ (f : StrongDual 𝕜 A) (a b : ℕ → A),
        IsBounded (range a) → IsBounded (range b) → ∀ (p q : ℕ → 𝕜) (α β : 𝕜),
          (∀ m, Tendsto (fun n ↦ f (a m * b n)) atTop (𝓝 (p m))) → Tendsto p atTop (𝓝 α) →
          (∀ n, Tendsto (fun m ↦ f (a m * b n)) atTop (𝓝 (q n))) → Tendsto q atTop (𝓝 β) →
          α = β := by
  simp only [isArensRegular_iff_forall_tendsto, mul_apply']

section WeaklyAlmostPeriodic

variable {f : StrongDual 𝕜 A}

/-- A functional `f` on a normed algebra is weakly almost periodic iff the two Arens products of
any two elements of the bidual agree at `f`. -/
theorem mem_weaklyAlmostPeriodic_mul_iff :
    f ∈ (ContinuousLinearMap.mul 𝕜 A).weaklyAlmostPeriodic ↔
      ∀ F G, arensMul 𝕜 A F G f = arensMulRev 𝕜 A F G f := by
  simp only [mem_weaklyAlmostPeriodic_iff, arensExtension_mul, arensExtension_mul_flip, flip_apply]

/-- A functional `f` on a normed algebra is weakly almost periodic iff for all bounded sequences
`a` and `b` the iterated limits of `f (a m * b n)` are equal whenever they exist. -/
theorem mem_weaklyAlmostPeriodic_mul_iff_forall_tendsto :
    f ∈ (ContinuousLinearMap.mul 𝕜 A).weaklyAlmostPeriodic ↔
      ∀ a b : ℕ → A, IsBounded (range a) → IsBounded (range b) → ∀ (p q : ℕ → 𝕜) (α β : 𝕜),
        (∀ m, Tendsto (fun n ↦ f (a m * b n)) atTop (𝓝 (p m))) → Tendsto p atTop (𝓝 α) →
        (∀ n, Tendsto (fun m ↦ f (a m * b n)) atTop (𝓝 (q n))) → Tendsto q atTop (𝓝 β) →
        α = β := by
  simp only [mem_weaklyAlmostPeriodic_iff_forall_tendsto, mul_apply']

end WeaklyAlmostPeriodic

end TauCeti

namespace ContinuousLinearMap

section DoubleLimit

variable {𝕜 A : Type*} [RCLike 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- An obstruction to Arens regularity: if for some functional `f` and bounded sequences `a` and `b`
the value `f (a m * b n)` is `α` for `m < n` and `β ≠ α` for `n < m`, then `A` is not Arens
regular. -/
theorem not_isArensRegular_mul_of_forall_lt (f : StrongDual 𝕜 A) {a b : ℕ → A}
    (ha : IsBounded (range a)) (hb : IsBounded (range b)) {α β : 𝕜} (hαβ : α ≠ β)
    (hα : ∀ m n, m < n → f (a m * b n) = α) (hβ : ∀ m n, n < m → f (a m * b n) = β) :
    ¬ (mul 𝕜 A).IsArensRegular :=
  not_isArensRegular_of_forall_lt f ha hb hαβ (by simpa only [mul_apply'] using hα)
    (by simpa only [mul_apply'] using hβ)

end DoubleLimit

variable {𝕜 A B : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

/-- Arens regularity passes to subalgebras: an algebra with a continuous homomorphism, bounded
below, into an Arens regular algebra is Arens regular. -/
theorem IsArensRegular.mul_of_norm_le_mul_norm (hB : (mul 𝕜 B).IsArensRegular) (θ : A →ₙₐ[𝕜] B)
    (hθ : Continuous θ) {K : ℝ≥0} (hK : ∀ a, ‖a‖ ≤ K * ‖θ a‖) : (mul 𝕜 A).IsArensRegular :=
  let T : A →L[𝕜] B := ⟨(θ : A →ₗ[𝕜] B), hθ⟩
  -- `T` is `θ` as a continuous linear map, so the two have the same underlying function.
  have hT a : T a = θ a := rfl
  hB.of_norm_le_mul_norm T T T (fun a b ↦ by simp only [mul_apply', hT, map_mul])
    (by simpa only [hT] using hK)

/-- Arens regularity passes to quotients: the target of an open continuous homomorphism from an
Arens regular algebra is Arens regular. -/
theorem IsArensRegular.mul_of_isOpenMap (hA : (mul 𝕜 A).IsArensRegular) (θ : A →ₙₐ[𝕜] B)
    (hθ : Continuous θ) (hθ' : IsOpenMap θ) : (mul 𝕜 B).IsArensRegular :=
  let T : A →L[𝕜] B := ⟨(θ : A →ₗ[𝕜] B), hθ⟩
  -- `T` is `θ` as a continuous linear map, so the two have the same underlying function.
  have hT : ⇑T = θ := rfl
  hA.of_isOpenMap T T T (fun a b ↦ by simp only [mul_apply', hT, map_mul]) (hT ▸ hθ') (hT ▸ hθ')

/-- The quotient of an Arens regular unital normed algebra by a two-sided ideal is Arens regular.
The ideal need not be closed, in which case the quotient norm is only a seminorm. -/
theorem IsArensRegular.quotient {R : Type*} [SeminormedRing R] [NormedAlgebra 𝕜 R]
    (hR : (mul 𝕜 R).IsArensRegular) (I : Ideal R) [I.IsTwoSided] :
    (mul 𝕜 (R ⧸ I)).IsArensRegular :=
  hR.mul_of_isOpenMap (Ideal.Quotient.mkA 𝕜 I : R →ₐ[𝕜] R ⧸ I)
    (by simpa only [AlgHom.coe_toNonUnitalAlgHom, ContinuousAlgHom.coe_coe] using
      (Ideal.Quotient.mkA 𝕜 I).continuous)
    (by simpa only [AlgHom.coe_toNonUnitalAlgHom, ContinuousAlgHom.coe_coe,
      Ideal.Quotient.coe_mkA, Ideal.Quotient.coe_mk, Submodule.coe_mkQ] using
      Submodule.isOpenMap_mkQ I)

end ContinuousLinearMap

/-- Every subalgebra of an Arens regular normed algebra is Arens regular. -/
theorem NonUnitalSubalgebra.isArensRegular_mul {𝕜 A : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (S : NonUnitalSubalgebra 𝕜 A)
    (hA : (ContinuousLinearMap.mul 𝕜 A).IsArensRegular) :
    (ContinuousLinearMap.mul 𝕜 S).IsArensRegular :=
  hA.mul_of_norm_le_mul_norm (NonUnitalSubalgebraClass.subtype S)
    (by simpa using continuous_subtypeVal) (K := 1) (by simp)
