/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.RingHom.Basic
import TauCeti.NumberTheory.LocalField.Units.ContinuousHom
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Valuations of algebraic characters on local points

For a point `x` of an affine group over a nonarchimedean local field, the normalized
valuations of `χ(x)` form an integral functional on the character group. A uniformizer
has value `+1`, written `Multiplicative.ofAdd 1`. The functional vanishes on compact subgroups.
Extending the field of values scales the functional by the ramification index.

Applied to the torus projection of a Borel point over a splitting field, this is the
pairing of the valuation cocharacter with every character. Its vanishing on compact
subgroups is used for the independence of the choice of Iwasawa decomposition.
-/

public noncomputable section

open ValuativeRel WithConv

namespace TauCeti

variable {k H L : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Field L]
  [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra k L]

variable (k H L) in
/-- The integral functional on characters sending `χ` to the normalized valuation of
`χ(x)`, with integers written multiplicatively. -/
def characterValuation : WithConv (H →ₐ[k] L) →* (_root_.GroupLike k H →* Multiplicative ℤ) :=
  MonoidHom.mk' (fun x ↦ MonoidHom.mk'
    (fun χ : _root_.GroupLike k H ↦ normalizedValuation L (χ.characterValue L x))
    (fun χ ψ ↦ by rw [_root_.GroupLike.characterValue_mul, map_mul]))
    fun x y ↦ MonoidHom.ext fun χ ↦ by simp

@[simp]
theorem characterValuation_apply (x : WithConv (H →ₐ[k] L)) (χ : _root_.GroupLike k H) :
    characterValuation k H L x χ = normalizedValuation L (χ.characterValue L x) :=
  (rfl)

/-- The functional vanishes exactly when all character values are units of the integer ring. -/
theorem characterValuation_eq_one_iff (x : WithConv (H →ₐ[k] L)) :
    characterValuation k H L x = 1 ↔ ∀ χ : _root_.GroupLike k H,
      valuation L (χ.characterValue L x : L) = 1 := by
  simp only [DFunLike.ext_iff, characterValuation_apply, one_apply,
    normalizedValuation_eq_one_iff]

open scoped TauCeti.PointTopology

/-- A point coming from a compact monoid has valuation zero on every character. -/
theorem _root_.ContinuousMonoidHom.characterValuation_apply_eq_one_of_compactSpace
    {M : Type*} [Monoid M]
    [TopologicalSpace M] [CompactSpace M] (f : M →ₜ* WithConv (H →ₐ[k] L)) (x : M) :
    characterValuation k H L (f x) = 1 := by
  refine MonoidHom.ext fun χ ↦ ?_
  let g : WithConv (H →ₐ[k] L) →ₜ* Lˣ := ⟨χ.characterValue L, χ.continuous_characterValue⟩
  rw [characterValuation_apply, one_apply]
  exact (g.comp f).normalizedValuation_apply_eq_one_of_compactSpace x

/-- Every element of a compact subgroup has valuation zero against every character. -/
theorem _root_.IsCompact.characterValuation_eq_one {U : Subgroup (WithConv (H →ₐ[k] L))}
    (hU : IsCompact (U : Set (WithConv (H →ₐ[k] L)))) {x : WithConv (H →ₐ[k] L)}
    (hx : x ∈ U) : characterValuation k H L x = 1 := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  exact (ContinuousMonoidHom.subgroupSubtype U).characterValuation_apply_eq_one_of_compactSpace
    ⟨x, hx⟩

/-- A homomorphism of groups acts on the functional by pullback of characters. -/
theorem _root_.BialgHom.characterValuation_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra k H']
    (φ : H' →ₐc[k] H) (x : WithConv (H →ₐ[k] L)) :
    characterValuation k H' L (φ.mapDomain x) =
      (characterValuation k H L x).comp φ.mapGroupLike := by
  ext χ
  rw [MonoidHom.comp_apply, characterValuation_apply, characterValuation_apply,
    _root_.GroupLike.characterValue_mapDomain]

variable {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra k M] [Algebra L M] [IsScalarTower k L M]

/-- On the original characters, extending the field of values raises the multiplicatively
written functional to the ramification index. Continuity of the embedding of local fields
ensures that their valuations are compatible. -/
theorem characterValuation_mapValue (x : WithConv (H →ₐ[k] L)) :
    characterValuation k H M (_root_.AlgHom.mapValue (IsScalarTower.toAlgHom k L M) x) =
      characterValuation k H L x ^ ramificationIndex L M := by
  ext χ
  rw [characterValuation_apply, pow_apply, characterValuation_apply,
    _root_.GroupLike.characterValue_mapValue]
  have : ValuativeExtension L M :=
    .of_continuous_algebraMap (algebraMap L M).continuous_of_isNonarchimedeanLocalField
  exact normalizedValuation_algebraMap _

end TauCeti
