/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.AlgebraicGeometry.Scheme.NormalBaseChange
public import TauCeti.FieldTheory.Separable.GeometricallyReduced
public import TauCeti.RingTheory.Normal.TranscendentalSeparable
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Checks for geometrically normal algebras

`Algebra.IsGeometricallyNormal k A` asks that `K ⊗[k] A` be a normal ring, every localization at a
prime an integrally closed domain, for every field extension `K / k`.

* `ℚ(i)` is geometrically normal over `ℚ`, as every extension of the perfect field `ℚ` is
  separable (`isGeometricallyNormal_rat_adjoin_I`), but for `K = ℚ(i)` the ring `K ⊗[ℚ] ℚ(i)` is not
  a domain (`not_isDomain_tensorProduct_rat_adjoin_I`): a definition demanding integrally closed
  domains would exclude this separable extension.
* For every field `k`, the purely transcendental extension `k(s)` is geometrically normal, though
  not algebraic (`isGeometricallyNormal_fractionRing_polynomial`).
* The zero ring is geometrically normal (`isGeometricallyNormal_punit`).
* Over a field `k` of characteristic `p`, a field `A ⊇ k` containing an element `a ∉ k` with
  `a ^ p ∈ k`, such as `k(t ^ (1 / p))` over `𝔽_p(t)`, is normal but not geometrically normal:
  `A ⊗[k] A` has the nonzero nilpotent `a ⊗ 1 - 1 ⊗ a`
  (`not_isGeometricallyNormal_of_pow_char_mem_range`). So the separability hypothesis of
  `TauCeti.isGeometricallyNormal_of_isTranscendentalSeparable` cannot be dropped.
-/

public section

open IntermediateField TensorProduct

universe u

namespace TauCeti.GeometricallyNormalExample

/-- **Check.** `ℚ(i)` is geometrically normal over `ℚ`. -/
theorem isGeometricallyNormal_rat_adjoin_I :
    Algebra.IsGeometricallyNormal ℚ ℚ⟮Complex.I⟯ :=
  isGeometricallyNormal_of_isTranscendentalSeparable

/-- **Check.** `ℚ(i) ⊗[ℚ] ℚ(i)` is not a domain, though it is normal by
`isGeometricallyNormal_rat_adjoin_I`. -/
theorem not_isDomain_tensorProduct_rat_adjoin_I :
    ¬ IsDomain (ℚ⟮Complex.I⟯ ⊗[ℚ] ℚ⟮Complex.I⟯) :=
  not_isDomain_tensorProduct_of_mul_self_mem_range
    NormalBaseChangeExample.gen_rat_adjoin_I_notMem_range_algebraMap ⟨-1, Subtype.ext (by simp)⟩

/-- **Check.** For every field `k`, `k(s)` is geometrically normal over `k`. -/
theorem isGeometricallyNormal_fractionRing_polynomial (k : Type u) [Field k] :
    Algebra.IsGeometricallyNormal k (FractionRing (Polynomial k)) :=
  isGeometricallyNormal_of_isTranscendentalSeparable

/-- **Check.** The zero ring is geometrically normal. -/
theorem isGeometricallyNormal_punit (k : Type u) [Field k] :
    Algebra.IsGeometricallyNormal k PUnit :=
  .of_subsingleton

/-- **Check.** In characteristic `p`, a field `A ⊇ k` with an element `a ∉ k` such that
`a ^ p ∈ k` is not geometrically normal: for `K = A`, the ring `A ⊗[k] A` is not reduced. -/
theorem not_isGeometricallyNormal_of_pow_char_mem_range {k A : Type u} [Field k] [Field A]
    [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p] {a : A}
    (ha : a ∉ Set.range (algebraMap k A)) (hap : a ^ p ∈ Set.range (algebraMap k A)) :
    ¬ Algebra.IsGeometricallyNormal k A := fun _ ↦
  not_isReduced_tensorProduct_of_pow_char_mem_range p ha hap
    (Algebra.IsGeometricallyNormal.isReduced_tensorProduct A)

end TauCeti.GeometricallyNormalExample
