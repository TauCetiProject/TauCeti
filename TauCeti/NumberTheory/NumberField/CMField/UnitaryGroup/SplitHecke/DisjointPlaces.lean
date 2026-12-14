/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic

/-!
# Commutation of Hecke operators on disjoint split pairs

The split-place operator uses two adelic components, one at the place and one at its
conjugate. Operators attached to disjoint pairs commute, even on the ambient representation
rather than just the spherical vectors. They also preserve the weight spaces of subgroups
supported away from their pair, so taking such a level does not obstruct the commutation.
Moreover, `T_{w, i}` commutes with any local Hecke operator `heckeOperator (ρ.comp a) L₀ f`
whose function's support maps under `a` into elements supported off `{w, conj w}`
(`Representation.commute_splitHeckeOperator_heckeOperator_of_mem_supportedOn`).

The double-coset convention is that of Shimura, *Introduction to the arithmetic theory of
automorphic functions*, §3.2, as implemented by `Representation.splitHeckeOperator`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
  {w v : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- A split-place Hecke operator preserves the weight space of a subgroup supported off the
split pair. This includes fixed vectors of that subgroup, by taking the trivial character. -/
theorem mapsTo_splitHeckeOperator_weightSpace_of_le_supportedOn
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ : J ≤ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (χ : J →* A) (j : ℕ) :
    Set.MapsTo (ρ.splitHeckeOperator w hw j) (weightSpace (ρ.comp J.subtype) χ)
      (weightSpace (ρ.comp J.subtype) χ) := by
  intro x hx
  refine map_mem_weightSpace_of_commute hx fun g ↦ ?_
  rw [commute_iff_eq]
  exact LinearMap.ext (splitHeckeOperator_apply_comm hw (hJ g.property) j)

/-- Split-place Hecke operators at disjoint conjugate pairs commute on the ambient representation,
without any spherical-vector hypothesis. -/
theorem commute_splitHeckeOperator_of_disjoint (hv : v.conjPlace ≠ v)
    (h : Disjoint ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) {v, v.conjPlace})
    (i j : ℕ) : Commute (ρ.splitHeckeOperator w hw i) (ρ.splitHeckeOperator v hv j) := by
  rw [commute_iff_eq]
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp]
  apply map_splitHeckeOperator_apply hv
  intro g y
  exact (splitHeckeOperator_apply_comm hw
    (supportedOn_mono (Set.subset_compl_iff_disjoint_left.mpr h)
      (ofSplitPlace_mem_supportedOn hv g)) i y).symm

/-- A split-place Hecke operator at `w` commutes with any local Hecke operator along `a` whose
function's support maps into elements supported off `{w, w.conjPlace}`. -/
theorem commute_splitHeckeOperator_heckeOperator_of_mem_supportedOn
    {H : Type*} [Group H] {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {L₀ : Subgroup H} {f : H → A}
    (ha : ∀ h : H, f h ≠ 0 →
      a h ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (i : ℕ) :
    Commute (ρ.splitHeckeOperator w hw i) (heckeOperator (ρ.comp a) L₀ f) := by
  obtain ⟨_, π, _, _, hT⟩ := ρ.exists_splitHeckeOperator_eq hw
  rw [hT i, doubleCosetOperator_def]
  exact commute_heckeOperator_comp fun g _ h hh ↦ (commute_ofSplitPlace hw (ha h hh) g).symm

end Representation
