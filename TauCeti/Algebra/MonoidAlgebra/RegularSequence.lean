/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# A regular sequence in the group algebra of a free abelian group

Let `G` be a commutative group, written multiplicatively, with a `ℤ`-basis `γ`. In the group
algebra `k[G]` over a commutative ring `k`, the differences `γ i - 1` form a weakly regular
sequence, in any order. This makes the Koszul complex of the family `γ i - 1` exact in positive
degrees when the basis is finite.

## Main results

* `Module.Basis.flat_aeval_single_sub_one`: the map `k[Xᵢ] → k[G]` with `Xᵢ ↦ γ i - 1` is flat.
* `Module.Basis.isWeaklyRegular_map_single_sub_one`: the elements `γ i - 1`, for `i` in a list
  without repetitions, form a weakly regular sequence in `k[G]`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), arXiv:1602.03148, Section 7.
-/

public section

open MonoidAlgebra TauCeti

namespace Module.Basis

variable (k : Type*) {G ι : Type*} [CommRing k] [CommGroup G] (b : Module.Basis ι ℤ (Additive G))

/-- For a `ℤ`-basis `b` of a commutative group `G`, the algebra map `k[Xᵢ] → k[G]` that sends `Xᵢ`
to `b i - 1` is flat. -/
theorem flat_aeval_single_sub_one :
    (MvPolynomial.aeval (R := k) fun i ↦ single (b i).toMul (1 : k) - 1 :
      MvPolynomial ι k →ₐ[k] MonoidAlgebra k G).toRingHom.Flat := by
  -- The map is the translation `Xᵢ ↦ Xᵢ - 1`, followed by the localization `k[Xᵢ] → k[Xᵢ^±1]`
  -- and by the isomorphism `k[Xᵢ^±1] ≃ k[G]` given by the basis.
  let t : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k := MvPolynomial.taylorEquiv fun _ ↦ -1
  let e : LaurentRing k ι ≃ₐ[k] MonoidAlgebra k G :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (ι →₀ ℤ)).trans
      (MonoidAlgebra.domCongr k k (AddEquiv.toMultiplicativeLeft b.repr.symm.toAddEquiv))
  have he : (MvPolynomial.aeval (R := k) fun i ↦ single (b i).toMul (1 : k) - 1) =
      (e.toAlgHom.comp MvPolynomial.toLaurent).comp t.toAlgHom :=
    MvPolynomial.algHom_ext fun i ↦ by simp [t, e, LaurentRing.X_def, sub_eq_add_neg]
  have hloc : (algebraMap (MvPolynomial ι k) (LaurentRing k ι)).Flat :=
    RingHom.flat_algebraMap_iff.mpr <| IsLocalization.flat _
      (Submonoid.closure (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)))
  rw [he]
  exact (RingHom.Flat.of_bijective t.bijective).comp
    (hloc.comp (RingHom.Flat.of_bijective e.bijective))

/-- For a `ℤ`-basis `b` of a commutative group `G`, the elements `b i - 1` of the group algebra
`k[G]`, for `i` in a list without repetitions, form a weakly regular sequence. -/
theorem isWeaklyRegular_map_single_sub_one {l : List ι} (hl : l.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular (MonoidAlgebra k G)
      (l.map fun i ↦ single (b i).toMul (1 : k) - 1) := by
  let f : MvPolynomial ι k →ₐ[k] MonoidAlgebra k G :=
    MvPolynomial.aeval fun i ↦ single (b i).toMul (1 : k) - 1
  let := f.toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial ι k) (MonoidAlgebra k G) := b.flat_aeval_single_sub_one k
  have h := (MvPolynomial.isWeaklyRegular_map_X (R := k) l hl).of_flat (S := MonoidAlgebra k G)
  have hf (i : ι) : algebraMap (MvPolynomial ι k) (MonoidAlgebra k G) (MvPolynomial.X i) =
      single (b i).toMul (1 : k) - 1 := MvPolynomial.aeval_X _ i
  simpa only [List.map_map, Function.comp_def, hf] using h

end Module.Basis
