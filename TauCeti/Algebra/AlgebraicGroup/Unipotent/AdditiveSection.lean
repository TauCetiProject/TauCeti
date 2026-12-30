/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Primitive
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Exponential
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CoordinateRing
import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent

/-!
# Sections of homomorphisms from unipotent groups to the additive group

Let `U` be a unipotent affine group over a field `k` of characteristic zero, with coordinate Hopf
algebra `H`. A homomorphism `f : U → 𝔾ₐ` is a primitive element of `H`. If `f ≠ 0`, then `f` has a
section: a homomorphism `φ : 𝔾ₐ → U` with `f (φ t) = t`. Indeed `H` is a domain, so `f` has nonzero
differential at the identity, and `φ` is the exponential `t ↦ exp (t d)` of a tangent vector `d`
with `d(f) = 1`. In characteristic `p` this fails: the Frobenius of `𝔾ₐ` has no section.

A unipotent algebraic group has a central series `U = U₀ ⊇ U₁ ⊇ ⋯ ⊇ 1` in which `Uₘ₊₁` is the kernel
of a homomorphism `x : Uₘ → 𝔾ₐ`
(`TauCeti.unipotentCommHopfAlgProperty.exists_isDescendingCentralSeries`). The section `φ` splits
off the coordinate `x`: every point `g` of `Uₘ`, with values in any commutative `k`-algebra, is
`φ(s) g' φ(t)` with `g'` in `Uₘ₊₁` whenever `s + t = x(g)`. This is the inductive step in proofs by
dévissage to the additive group.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.exists_bialgHom_apply_eq_ι_one`: a nonzero homomorphism from
  a unipotent group to `𝔾ₐ` has a section.
* `TauCeti.unipotentCommHopfAlgProperty.exists_bialgHom_forall_inv_mul_mul_inv_mem`: the step of the
  dévissage, for points with values in an arbitrary commutative algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.21 and §14.d.
-/

public section

open SymmetricAlgebra WithConv TauCeti.AdditiveGroup TauCeti.CommHopfAlgCat

namespace TauCeti.unipotentCommHopfAlgProperty

universe u v w

variable {k : Type u} [Field k] [CharZero k]

/-- **Homomorphisms from unipotent groups to the additive group split** in characteristic zero: a
nonzero homomorphism `f : U → 𝔾ₐ`, that is, a nonzero primitive element of the coordinate ring of
`U`, has a section `φ : 𝔾ₐ → U`. -/
theorem exists_bialgHom_apply_eq_ι_one {H : Type v} [CommRing H] [HopfAlgebra k H]
    (hH : unipotentCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H)) {f : H}
    (hf : Bialgebra.IsPrimitiveElem k f) (h0 : f ≠ 0) :
    ∃ φ : H →ₐc[k] SymmetricAlgebra k k, φ f = ι k k 1 := by
  -- The coordinate ring is a domain, since it is a symmetric algebra.
  have : IsDomain H := hH.expCoordinateAlgEquiv.toMulEquiv.isDomain _
  let : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
  -- The differential of `f` is not zero, so some tangent vector takes the value `1` on `f`.
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k (hf.cotangentMap_ne_zero h0)
  refine ⟨Bialgebra.expPointBialgHom (Derivation.cotangentLinearEquiv l)
    (hH.exists_iterate_leftInvariantDerivation_eq_zero _), ?_⟩
  rw [hf.expPointBialgHom_apply, Derivation.algEquivSelf_cotangentLinearEquiv_apply, hl]

/-- **Splitting off an additive coordinate.** Let `V(I)` be a unipotent closed subgroup of an affine
group over a field of characteristic zero, let `x` be a function whose restriction to `V(I)` is a
homomorphism `V(I) → 𝔾ₐ`, and let `V(J)` be a closed subgroup containing the kernel of that
homomorphism, for instance the kernel itself. There is a homomorphism `φ : 𝔾ₐ → V(I)` such that, for
every point `g` of `V(I)` and all `s`, `t` with `s + t = x(g)`, the point `φ(s)⁻¹ g φ(t)⁻¹` lies in
`V(J)`. -/
theorem exists_bialgHom_forall_inv_mul_mul_inv_mem {H : _root_.CommHopfAlgCat.{v} k}
    {I J : HopfIdeal k H} (hI : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    {x : H} (hx : Bialgebra.IsPrimitiveElem k (Ideal.Quotient.mk I.toIdeal x))
    (hJ : J.toIdeal ≤ I.toIdeal ⊔ Ideal.span {x}) :
    ∃ φ : H →ₐc[k] SymmetricAlgebra k k, (∀ a ∈ I, φ a = 0) ∧
      ∀ (A : Type w) [CommRing A] [Algebra k A],
        ∀ g ∈ quotientPointsSubgroup H I (CommAlgCat.of k A), ∀ s t : A, s + t = g.ofConv x →
          (BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd s)))⁻¹ * g *
              (BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd t)))⁻¹ ∈
            quotientPointsSubgroup H J (CommAlgCat.of k A) := by
  -- A point of `V(I)` at which `x` vanishes lies in `V(J)`.
  have hmem {A : Type w} [CommRing A] [Algebra k A] {g : WithConv (H →ₐ[k] A)}
      (hg : g ∈ quotientPointsSubgroup H I (CommAlgCat.of k A)) (hgx : g.ofConv x = 0) :
      g ∈ quotientPointsSubgroup H J (CommAlgCat.of k A) := by
    rw [mem_quotientPointsSubgroup_iff_toIdeal_le_ker] at hg ⊢
    exact hJ.trans <| sup_le hg <|
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hgx)
  by_cases hxI : x ∈ I
  · -- The homomorphism `x` is trivial, and the trivial homomorphism `φ` will do.
    refine ⟨(Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H),
      fun a ha ↦ ?_, fun A _ _ g hg s t _ ↦ ?_⟩
    · rw [BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, I.counit_eq_zero ha, map_zero]
    · have h1 (p : WithConv (SymmetricAlgebra k k →ₐ[k] A)) : BialgHom.mapDomain
          ((Bialgebra.unitBialgHom k (SymmetricAlgebra k k)).comp
            (Bialgebra.counitBialgHom k H)) p = 1 := by
        ext a
        simp
      rw [h1, h1, inv_one, one_mul, mul_one]
      exact hmem hg ((mem_quotientPointsSubgroup_iff H I _ g).mp hg x hxI)
  · obtain ⟨φ, hφ⟩ := hI.exists_bialgHom_apply_eq_ι_one hx
      (mt Ideal.Quotient.eq_zero_iff_mem.mp (mt HopfIdeal.mem_toIdeal.mp hxI))
    let π := (CommHopfAlgCat.mkQuotient H I).hom
    have hπx : π x = Ideal.Quotient.mk I.toIdeal x := by
      rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine ⟨φ.comp π, fun a ha ↦ by
      rw [BialgHom.comp_apply, (CommHopfAlgCat.mkQuotient_eq_zero_iff H I a).mpr ha, map_zero],
      fun A _ _ g hg s t hst ↦ ?_⟩
    -- The points of `V(I)` are the images under `π` of the points `q` of its coordinate ring.
    have hmemI (g : WithConv (H →ₐ[k] A)) : g ∈ quotientPointsSubgroup H I (CommAlgCat.of k A) ↔
        g ∈ Set.range (BialgHom.mapDomain π) := by
      rw [CommHopfAlgCat.range_mapDomain_mkQuotient, SetLike.mem_coe]
    obtain ⟨q, rfl⟩ := (hmemI g).mp hg
    rw [BialgHom.mapDomain_apply_apply, hπx] at hst
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ← map_inv (BialgHom.mapDomain (A := A) π), ← map_inv (BialgHom.mapDomain (A := A) π),
      ← map_mul, ← map_mul]
    refine hmem ((hmemI _).mpr (Set.mem_range_self _)) ?_
    -- On points of `V(I)` the function `x` is a homomorphism, and `x (φ a) = a`.
    have hc (a : A) : (BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd a))).ofConv
        (Ideal.Quotient.mk I.toIdeal x) = a := by
      rw [BialgHom.mapDomain_apply_apply, hφ, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd]
    rw [BialgHom.mapDomain_apply_apply, hπx]
    apply Multiplicative.ofAdd.injective
    rw [← gaPointsMulEquiv_mapDomain_ofPrimitiveElem hx]
    simp only [map_mul, map_inv, gaPointsMulEquiv_mapDomain_ofPrimitiveElem, hc]
    rw [← hst, ofAdd_add, ofAdd_zero, inv_mul_cancel_left, mul_inv_cancel]

end TauCeti.unipotentCommHopfAlgProperty
