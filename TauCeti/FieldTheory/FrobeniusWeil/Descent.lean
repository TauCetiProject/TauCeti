/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FrobeniusWeil.Specialization
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.FieldTheory.FrobeniusWeil.Drinfeld
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.RepresentationTheory.Continuous.StableLattice.OpenNormal

/-!
# Descent of representations of the Frobenius–Weil group

Let `(F i)` be a finite family of infinite fields over a finite field `k`, let `κ` be an
algebraically closed field over `k`, let `Q` be the fraction field of `(⨂[k] i, F i) ⊗[k] κ`, and
let `Ω` be an algebraic closure of `Q`. Let `A` be a field with the topology of a valuation, for
example a nonarchimedean local field or an algebraic closure of one, and let `V` be a
finite-dimensional vector space over `A` with an `A`-linear action of the Frobenius–Weil group. If
the action of the geometric Galois group `Gal(Ω / Q)` is continuous, then the action factors
uniquely through the product of the Weil groups of the `F i`, along the specialization map
`TauCeti.frobeniusWeilGroup.toWeilGroup`.

Continuity is only assumed on the geometric Galois group, and `V` need not contain a lattice that
is stable under the Frobenius–Weil group: with one factor, the unramified character that sends a
Frobenius to a nonzero non-unit of the valuation ring of `A` has none. The proof uses instead that
`Gal(Ω / Q)` has enough open subgroups that are normal in the Frobenius–Weil group
(`Representation.apply_eq_one_of_forall_isOpen_normal_map`). By Drinfeld's lemma they all contain
the kernel of the specialization map.

## Main results

* `TauCeti.frobeniusWeilGroup.ker_toWeilGroup_le_ker`: the kernel of the specialization map acts
  trivially on `V`.
* `TauCeti.frobeniusWeilGroup.existsUnique_comp_toWeilGroup_eq`: the action on `V` factors uniquely
  through the product of the Weil groups.

## References

* C. Xue, *Smoothness of cohomology sheaves of stacks of shtukas*, Section 1.2.9 and Lemma 1.2.10.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Section 8, Remark 8.18.
* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
-/

public section

open PiTensorProduct
open scoped TensorProduct

namespace TauCeti.frobeniusWeilGroup

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {k : Type*} [Field k] [Fintype k] {ι : Type*} [DecidableEq ι] [Finite ι] {F : ι → Type*}
  [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {κ Q Ω : Type*} [Field κ] [Algebra k κ] [Field Q]
  [Algebra ((⨂[k] i, F i) ⊗[k] κ) Q] [IsFractionRing ((⨂[k] i, F i) ⊗[k] κ) Q] [Algebra κ Q]
  [IsScalarTower κ ((⨂[k] i, F i) ⊗[k] κ) Q] [Field Ω] [Algebra Q Ω] [Algebra κ Ω]
  [IsScalarTower κ Q Ω] [IsAlgClosed κ] [IsAlgClosed Ω] [Algebra.IsAlgebraic Q Ω]
  {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Algebra (F i) (E i)] [∀ i, Normal (F i) (E i)]
  [∀ i, Algebra k (E i)] [∀ i, IsScalarTower k (F i) (E i)] [∀ i, IsAlgClosed (E i)]
  [∀ i, Infinite (F i)]
  {A V : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A] [IsValuativeTopology A]
  [AddCommGroup V] [Module A V] [FiniteDimensional A V] [TopologicalSpace V] [IsModuleTopology A V]

/-- **The kernel of the specialization map acts trivially** on every finite-dimensional
representation of the Frobenius–Weil group, over a field with the topology of a valuation, on which
the geometric Galois group acts continuously. -/
theorem ker_toWeilGroup_le_ker (L : CoordinateLift k F κ Q Ω E)
    (ρ : Representation A (frobeniusWeilGroup k F κ Q Ω) V)
    (hρ : ∀ v, Continuous fun τ : Ω ≃ₐ[Q] Ω ↦ ρ (ofGeometric k F κ Q Ω τ) v) :
    (toWeilGroup L).ker ≤ MonoidHom.ker ρ := by
  have : IsAlgClosure Q Ω := ⟨inferInstance, inferInstance⟩
  have : Normal Q Ω := IsAlgClosure.normal Q Ω
  have : (ofGeometric k F κ Q Ω).range.Normal := range_ofGeometric k F κ Q Ω ▸ inferInstance
  intro σ hσ
  obtain ⟨τ, -, rfl⟩ := ker_toWeilGroup_le_map_ofGeometric L (U := ⊤) isOpen_univ
    (hN := by rwa [← MonoidHom.range_eq_map]) hσ
  refine ρ.apply_eq_one_of_forall_isOpen_normal_map hρ fun U hU hN ↦ ?_
  obtain ⟨u, hu, h⟩ := ker_toWeilGroup_le_map_ofGeometric L hU hσ
  rwa [← ofGeometric_injective k F κ Q Ω h]

/-- **Rational descent along the Frobenius–Weil group.** Let `ρ` be a finite-dimensional
representation of the Frobenius–Weil group over a field `A` with the topology of a valuation, whose
restriction to the geometric Galois group is continuous. Then `ρ` factors uniquely through the
specialization map to the product of the Weil groups. -/
theorem existsUnique_comp_toWeilGroup_eq (L : CoordinateLift k F κ Q Ω E)
    (ρ : Representation A (frobeniusWeilGroup k F κ Q Ω) V)
    (hρ : ∀ v, Continuous fun τ : Ω ≃ₐ[Q] Ω ↦ ρ (ofGeometric k F κ Q Ω τ) v) :
    ∃! ρ' : Representation A (∀ i, weilGroup k (F i) (E i)) V, ρ'.comp (toWeilGroup L) = ρ := by
  have hsurj := toWeilGroup_surjective L
  let e := QuotientGroup.quotientKerEquivOfSurjective _ hsurj
  have h : ((QuotientGroup.lift _ ρ (ker_toWeilGroup_le_ker L ρ hρ)).comp e.symm.toMonoidHom).comp
      (toWeilGroup L) = ρ := MonoidHom.ext fun σ ↦ by
    have he : e.symm (toWeilGroup L σ) = QuotientGroup.mk σ := e.symm_apply_eq.2 rfl
    simp [he]
  exact ⟨_, h, fun ρ' h' ↦ (MonoidHom.cancel_right hsurj).1 (h'.trans h.symm)⟩

end TauCeti.frobeniusWeilGroup
