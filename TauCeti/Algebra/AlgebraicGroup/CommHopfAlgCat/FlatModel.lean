/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.SchematicClosure

/-!
# Flat models of affine algebraic groups over a Dedekind domain

Let `O` be a Dedekind domain with fraction field `K` and let `G = Spec H` be an affine algebraic
group over `K`. Then `G` is the generic fibre of a flat affine group scheme of finite presentation
over `O`: embed `G` as a closed subgroup of some `GLₙ` over `K` and take the schematic closure of
`G` in `GLₙ` over `O`. Its coordinate ring is the image of `O(GLₙ)` in `H`; it is torsion-free,
hence flat over the Dedekind domain `O`, and the Hopf algebra operations restrict to it.

No place of `O` has to be inverted, in contrast with spreading out
(`TauCeti.CommHopfAlgCat.exists_finset_bialgEquiv_baseChange`), which gives a model over the
`S`-integers for all sufficiently large `S`. In exchange nothing is said about the special fibres
beyond flatness: the closure need not be smooth, even when `G` is.

## Main results

* `TauCeti.CommHopfAlgCat.exists_flat_bialgEquiv_baseChange`: a commutative Hopf algebra of finite
  type over `K` is the base change of a flat, finitely presented commutative Hopf algebra over `O`.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60
  (1984), 1.2.6–1.2.7.
-/

public section

open CategoryTheory TensorProduct
open scoped nonZeroDivisors

namespace TauCeti.CommHopfAlgCat

universe u

/-- **Flat models over a Dedekind domain.** Let `O` be a Dedekind domain with fraction field `K`.
Every commutative Hopf algebra `H` of finite type over `K` is, as a bialgebra, the base change of
a flat commutative Hopf algebra of finite presentation over `O`: the coordinate ring of the
schematic closure of `Spec H` in a general linear group over `O`. -/
theorem exists_flat_bialgEquiv_baseChange (O K H : Type u) [CommRing O] [IsDedekindDomain O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing H] [HopfAlgebra K H]
    [Algebra.FiniteType K H] :
    ∃ 𝓗 : CommHopfAlgCat.{u} O, Module.Flat O 𝓗 ∧ Algebra.FinitePresentation O 𝓗 ∧
      Nonempty (K ⊗[O] 𝓗 ≃ₐc[K] H) := by
  obtain ⟨M, n, b, hb⟩ := Comodule.exists_coordinateBialgHom_surjective (k := K) (H := H)
  -- The surjection `K ⊗ O(GLₙ) → H` of a closed embedding `Spec H → GLₙ` over `K`.
  let e := GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv O K n
  let φ : K ⊗[O] GeneralLinear.coordinateHopfAlgebra O n →ₐc[K] H :=
    (Comodule.coordinateBialgHom (H := H) b).comp e.toBialgHom
  have hφ : Function.Surjective φ := hb.comp e.surjective
  let I : HopfIdeal K (K ⊗[O] GeneralLinear.coordinateHopfAlgebra O n) :=
    HopfIdeal.kerOfSurjective φ hφ
  let J : HopfIdeal O (GeneralLinear.coordinateHopfAlgebra O n) := HopfIdeal.schematicClosure I
  -- The closure ideal generates the ideal of `Spec H` in the generic fibre.
  have hJ : baseChangeHopfIdeal (K := K) J = I := by
    ext x
    rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal, baseChangeHopfIdeal_toIdeal,
      HopfIdeal.schematicClosure_toIdeal]
    refine SetLike.ext_iff.mp ?_ x
    exact SchematicClosure.map_closureIdeal O⁰ I.toIdeal
  have hflat : Module.Flat O (GeneralLinear.coordinateHopfAlgebra O n ⧸ J.toIdeal) := by
    rw [HopfIdeal.schematicClosure_toIdeal]
    exact SchematicClosure.flat_closure I.toIdeal
  have hft : Algebra.FiniteType O (GeneralLinear.coordinateHopfAlgebra O n ⧸ J.toIdeal) :=
    inferInstance
  refine ⟨_root_.CommHopfAlgCat.of O (GeneralLinear.coordinateHopfAlgebra O n ⧸ J.toIdeal),
    hflat, Algebra.FinitePresentation.of_finiteType.mp hft, ⟨?_⟩⟩
  have i := (quotientBaseChangeIso (K := K) J).symm
  rw [hJ] at i
  exact (_root_.CommHopfAlgCat.ofIso i).trans (HopfIdeal.kerLiftBialgEquiv φ hφ)

end TauCeti.CommHopfAlgCat
