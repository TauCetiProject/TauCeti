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
theorem mapsTo_weightSpace_splitHeckeOperator_of_le_supportedOn
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ : J ≤ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (χ : J →* A) (j : ℕ) :
    Set.MapsTo (ρ.splitHeckeOperator w hw j) (weightSpace (ρ.comp J.subtype) χ)
      (weightSpace (ρ.comp J.subtype) χ) := by
  intro x hx
  simp only [SetLike.mem_coe, mem_weightSpace, MonoidHom.comp_apply, Subgroup.coe_subtype] at hx ⊢
  intro g
  rw [splitHeckeOperator_apply_comm hw (hJ g.property), hx g, map_smul]

/-- Split-place Hecke operators commute when their two conjugate pairs are disjoint. No
spherical-vector hypothesis is required: each operator intertwines every local translate
appearing in the construction of the other. -/
theorem commute_splitHeckeOperator_of_disjoint (hv : v.conjPlace ≠ v)
    (h : Disjoint ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) {v, v.conjPlace})
    (i j : ℕ) : Commute (ρ.splitHeckeOperator w hw i) (ρ.splitHeckeOperator v hv j) := by
  rw [commute_iff_eq]
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp]
  apply map_splitHeckeOperator_apply hv
  intro g y
  have hg : ofSplitPlace E (Fin n) v hv g ∈
      supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
    refine mem_supportedOn_iff.2 fun u hu ↦ ?_
    have hu' := h.notMem_of_mem_left (Set.notMem_compl_iff.mp hu)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu'
    exact proj_ofSplitPlace_of_ne hv hu'.1 hu'.2 g
  exact (splitHeckeOperator_apply_comm hw hg i y).symm

end Representation
