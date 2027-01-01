/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.SpreadingOut
import TauCeti.Algebra.AlgebraicGroup.Parabolic.FieldExtension
import TauCeti.RingTheory.Smooth.GeometricallyIntegral
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The Iwasawa decomposition over almost all discrete valuation rings

Let `G` be a smooth affine group over a domain `A` with fraction field `K`, for example the ring of
`S`-integers of a number field, and let `λ` be a cocharacter of `G`. Suppose that the generic fibre
`G_K` is connected and that `P(λ)` is a parabolic subgroup of `G_K`. Then for some nonzero `a : A`
the Iwasawa decomposition `G(E) = G(O) P(λ)(E)` holds for every henselian discrete valuation ring
`O` over `A` with finite residue field and fraction field `E` in which `a` is a unit
(`TauCeti.Cocharacter.exists_ne_zero_forall_exists_mapValue_mul_eq`).

The hypothesis on `P(λ)` concerns only the field `K`. It is not necessary to know that `P(λ)` is a
parabolic subgroup of the fibres of `G` over the residue fields: the decomposition over `O` is
deduced from a separating parabolic semi-invariant function
(`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.exists_mapValue_ofId_mul_eq`), and such a
function on `G_K` spreads out to `G_O` for almost all `O`
(`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.exists_ne_zero_forall_baseChange`).

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3 and §3.9.
-/

public section

open scoped TensorProduct
open WithConv IsLocalRing

universe u

namespace TauCeti.Cocharacter

variable {A : Type u} [CommRing A] {H : Type u} [CommRing H] [HopfAlgebra A H]
  {l : H →ₐc[A] LaurentPolynomial A}

/-- **The Iwasawa decomposition spreads out.** Let `G` be a smooth affine group over a domain `A`
with fraction field `K`, with connected generic fibre, and let `λ` be a cocharacter of `G` such that
`P(λ)` is a parabolic subgroup of `G_K`. There is a nonzero `a : A` such that `G(E) = G(O) P(λ)(E)`
for every henselian discrete valuation ring `O` over `A` with finite residue field and fraction
field `E` in which `a` is a unit. -/
theorem exists_ne_zero_forall_exists_mapValue_mul_eq [Algebra.Smooth A H] (K : Type u) [Field K]
    [Algebra A K] [IsFractionRing A K] [ConnectedSpace (PrimeSpectrum (K ⊗[A] H))]
    (hl : HopfIdeal.IsParabolic K (.of K (K ⊗[A] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter K))) :
    ∃ a : A, a ≠ 0 ∧ ∀ (O E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [HenselianLocalRing O] [Finite (ResidueField O)] [Field E] [Algebra O E] [IsFractionRing O E]
      [Algebra A O] [Algebra A E] [IsScalarTower A O E], IsUnit (algebraMap A O a) →
        ∀ g : WithConv (H →ₐ[A] E), ∃ w : WithConv (H →ₐ[A] O), ∃ q ∈ parabolic E l,
          AlgHom.mapValue (IsScalarTower.toAlgHom A O E) w * q = g := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain
  let L := AlgebraicClosure K
  have : FaithfulSMul A L := .trans A K L
  have : IsDomain (L ⊗[A] H) := by
    have hc := geometricallyConnectedCommHopfAlgProperty.of_connectedSpace K
      (.of K (K ⊗[A] H))
    have : ConnectedSpace (PrimeSpectrum (L ⊗[A] H)) :=
      (PrimeSpectrum.homeomorphOfRingEquiv
        (Algebra.TensorProduct.cancelBaseChange A K L L H).toRingEquiv).connectedSpace_iff.mp
        (geometricallyConnectedCommHopfAlgProperty.baseChange K L _ hc).connectedSpace
    have : IsReduced (L ⊗[A] H) := isReduced_of_smooth L _
    exact CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace L (.of L (L ⊗[A] H))
  obtain ⟨a₁, ha₁, hdom⟩ := exists_ne_zero_forall_isDomain_tensorProduct.{u} (A := A) (B := H) L
  obtain ⟨f, hf⟩ := exists_isSeparatingParabolicSemiInvariant _ hl.isParabolicOver
  obtain ⟨a₂, ha₂, hsep⟩ := hf.exists_ne_zero_forall_baseChange
  refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, fun O E _ _ _ _ _ _ _ _ _ _ _ ha g ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at ha
  obtain ⟨f', hf'⟩ := hsep O ha.2
  -- The fibres of `G` over `O` are connected.
  have hconn {k : Type u} [Field k] [Algebra O k] :
      ConnectedSpace (PrimeSpectrum (k ⊗[O] (O ⊗[A] H))) := by
    let _ : Algebra A k := ((algebraMap O k).comp (algebraMap A O)).toAlgebra
    have : IsScalarTower A O k := .of_algebraMap_eq fun _ ↦ rfl
    have := hdom k (by
      rw [IsScalarTower.algebraMap_apply A O k]
      exact (ha.1.map _).ne_zero)
    have := (Algebra.TensorProduct.cancelBaseChange A O k k H).toMulEquiv.isDomain
    infer_instance
  have := hconn (k := E)
  have := hconn (k := ResidueField O)
  obtain ⟨w, q, hq, hwq⟩ := hf'.exists_mapValue_ofId_mul_eq
    (AlgHom.baseChangePointsMulEquiv (k := A) (K := O) g)
  obtain ⟨w, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := A) (K := O)).surjective w
  obtain ⟨q, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := A) (K := O)).surjective q
  refine ⟨w, q, (baseChangePointsMulEquiv_mem_parabolic_iff l q).mp hq,
    (AlgHom.baseChangePointsMulEquiv (k := A) (K := O)).injective ?_⟩
  have h : (Algebra.ofId O E).restrictScalars A = IsScalarTower.toAlgHom A O E := by ext; simp
  rw [← hwq, map_mul, AlgHom.mapValue_baseChangePointsMulEquiv, h]

end TauCeti.Cocharacter
