/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Flat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.LinearlyReductive
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Exact
import TauCeti.Algebra.HopfAlgebra.Integral.Sweedler

/-!
# Subgroups with an affine quotient are linearly reductive

Let `G = Spec H` be a linearly reductive affine group over a field `k`, let `N` be the closed
subgroup cut out by a Hopf ideal `I`, and let `B = H^{co H/I}` be the algebra of functions on `G`
invariant under right translation by `N`. Suppose that `G → Spec B` is an `N`-torsor in the
following sense: `H` is faithfully flat over `B`, and the canonical map

```text
H ⊗[B] H → H ⊗[k] (H ⧸ I),    a ⊗ b ↦ (a ⊗ 1) (id ⊗ π)(Δ b)
```

is injective, hence bijective. Then `N` is linearly reductive. This is the direction of Matsushima's
criterion that goes from an affine quotient to the subgroup, with linear reductivity in place of
reductivity. No finite-type, smoothness or characteristic hypothesis is made.

The other direction is `TauCeti.HopfIdeal.faithfullyFlat_coinvariants_of_isLinearlyReductive`
together with `TauCeti.HopfIdeal.canonicalMap_bijective_of_isLinearlyReductive`. The first of
these assumes that `G` is geometrically reduced and of finite type. For such a `G` the two
directions give an equivalence.

The invariant integral of `G` is a mean value for functions on the torsor `G → Spec B`, so the
theorem is a case of `TauCeti.ComoduleAlgebra.isLinearlyReductive_of_bijective_galoisMap`.

## Main results

* `TauCeti.HopfIdeal.isLinearlyReductive_quotient_of_faithfullyFlat_coinvariants`: if `G` is
  linearly reductive and `G → Spec B` is an `N`-torsor, then `N` is linearly reductive.
* `TauCeti.HopfIdeal.isLinearlyReductive_quotient_iff`: for a linearly reductive `G` that is
  geometrically reduced and of finite type, `N` is linearly reductive if and only if `G → Spec B` is
  an `N`-torsor.

## References

* E. Cline, B. Parshall, L. Scott, *Induced modules and affine quotients*, Math. Ann. **230**
  (1977), 1–14.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.5.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 12, for linearly reductive groups.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v

/-- **A closed subgroup with an affine quotient is linearly reductive.** Let `G = Spec H` be a
linearly reductive group over a field, and let `N` be the closed subgroup cut out by `I`. If `H` is
faithfully flat over the algebra `B` of functions invariant under right translation by `N`, and if
the canonical map `H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective, then `N` is linearly reductive. -/
theorem isLinearlyReductive_quotient_of_faithfullyFlat_coinvariants {k : Type u} {H : Type v}
    [Field k] [CommRing H] [HopfAlgebra k H] (I : HopfIdeal k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)
    (hflat : I.coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective I.canonicalMap) :
    Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal) := by
  -- The subgroup acts on `G` by right translation.
  let : ComoduleAlgebra k (H ⧸ I.toIdeal) H := ComoduleAlgebra.Corestrict (R := k) (A := H)
    (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)
  have hcoact (h : H) : Comodule.coact (R := k) (C := H ⧸ I.toIdeal) h =
      Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k I.toIdeal)
        (Coalgebra.comul (R := k) h) := by
    simp only [← ComoduleAlgebra.coactAlgHom_apply, ComoduleAlgebra.corestrict_coactAlgHom,
      ComoduleAlgebra.coactAlgHom_self, AlgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom,
      Bialgebra.comulAlgHom_apply]
  have hB (b : I.coinvariants) :
      algebraMap I.coinvariants H b ∈ ComoduleAlgebra.coinvariants k (H ⧸ I.toIdeal) H :=
    ComoduleAlgebra.mem_coinvariants.2 ((hcoact b).trans (mem_coinvariants_iff.1 b.property))
  -- The Galois map of this action is the canonical map.
  have hgal : ComoduleAlgebra.galoisMap I.coinvariants hB = I.canonicalMap :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      rw [ComoduleAlgebra.galoisMap_tmul, canonicalMap_tmul, hcoact]
  have hbij : Function.Bijective (ComoduleAlgebra.galoisMap I.coinvariants hB) := by
    rw [hgal]
    exact ⟨hcan, I.canonicalMap_surjective⟩
  have : Module.FaithfullyFlat I.coinvariants H := RingHom.faithfullyFlat_algebraMap_iff.1 hflat
  -- The invariant integral of `G` is invariant under the subgroup.
  obtain ⟨l, ⟨-, hl, hl1⟩, -⟩ :=
    hH.existsUnique_isLeftInvariantIntegral_and_isRightInvariantIntegral_and_map_one
  refine ComoduleAlgebra.isLinearlyReductive_of_bijective_galoisMap hbij l (fun a ↦ ?_) hl1
  have hπ (y : H ⊗[k] H) : l.rTensor (H ⧸ I.toIdeal)
      (Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k I.toIdeal) y) =
        (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap.lTensor k (l.rTensor H y) := by
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a b => simp
  have hla : l.rTensor H (Coalgebra.comul (R := k) a) = l a ⊗ₜ[k] 1 :=
    (TensorProduct.lid k H).injective
      ((LinearMap.isRightInvariantIntegral_iff.1 hl a).trans (TensorProduct.lid_tmul _ _).symm)
  rw [hcoact, hπ, hla, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one]

/-- **Linearly reductive subgroups are the subgroups with an affine quotient.** Let `G = Spec H` be
a linearly reductive group over a field that is geometrically reduced and of finite type, and let
`N` be the closed subgroup cut out by `I`. Then `N` is linearly reductive if and only if `H` is
faithfully flat over the algebra `B` of functions invariant under right translation by `N` and the
canonical map `H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective. -/
theorem isLinearlyReductive_quotient_iff {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H] (I : HopfIdeal k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    Coalgebra.IsLinearlyReductive.{u, u, u} k (H ⧸ I.toIdeal) ↔
      I.coinvariants.val.toRingHom.FaithfullyFlat ∧ Function.Injective I.canonicalMap :=
  ⟨fun hI ↦ ⟨I.faithfullyFlat_coinvariants_of_isLinearlyReductive hI,
      (I.canonicalMap_bijective_of_isLinearlyReductive hI).1⟩,
    fun h ↦ I.isLinearlyReductive_quotient_of_faithfullyFlat_coinvariants hH h.1 h.2⟩

end TauCeti.HopfIdeal
