/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cointegral
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.Algebra.Coalgebra.Subcomodule.Projection
public import TauCeti.Algebra.HopfAlgebra.Integral.Sweedler
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# The Reynolds operator of a linearly reductive bialgebra

Let `H` be a linearly reductive bialgebra over a field `k`, for instance the coordinate Hopf
algebra of a linearly reductive affine group `G`, and let `M` be a right `H`-comodule, that is, a
rational representation of `G`. Every comodule over `H` is a sum of simple subcomodules, and a
simple subcomodule is either contained in the invariants `M^G` or meets them trivially. So `M` is
the direct sum of `M^G` and the sum of the simple subcomodules on which `G` acts nontrivially.
The **Reynolds operator** `M → M` is the projection onto `M^G` along this complement.

It is constructed here by averaging the coaction against Sweedler's normalized invariant integral
`TauCeti.sweedlerIntegral`, which gives the formula `m ↦ ∑ I(m₁) m₀` and makes the operator a
comodule endomorphism that is natural in `M`. The description of its kernel then identifies it
with the projection along the nontrivial simple subcomodules. It is the only comodule
endomorphism of `M` that is a projection onto the invariants.

For a monoid algebra `k[G]`, whose comodules are the `G`-graded vector spaces, the Reynolds
operator is the projection onto the component of weight `1`.

The Reynolds operator of a comodule algebra, which is linear over the invariants and not
multiplicative, is treated in `TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Reynolds`.

## Main declarations

* `TauCeti.Coalgebra.IsLinearlyReductive.reynolds`: the Reynolds operator, as a comodule
  endomorphism.
* `TauCeti.Coalgebra.IsLinearlyReductive.isProj_reynolds`: it is a projection onto the fixed
  subcomodule.
* `TauCeti.Coalgebra.IsLinearlyReductive.map_reynolds`: it commutes with every comodule
  morphism; in particular it preserves every subcomodule
  (`TauCeti.Coalgebra.IsLinearlyReductive.reynolds_mem`).
* `TauCeti.Coalgebra.IsLinearlyReductive.eq_reynolds`: a comodule endomorphism that is a
  projection onto the fixed subcomodule is the Reynolds operator.
* `TauCeti.Coalgebra.IsLinearlyReductive.ker_reynolds`: its kernel is the sum of the simple
  subcomodules that are not fixed.
* `TauCeti.Coalgebra.IsLinearlyReductive.isCompl_fixedSubcomodule_sSup_isAtom_not_le` and
  `TauCeti.Coalgebra.IsLinearlyReductive.reynolds_eq_projection`: the fixed subcomodule and the
  sum of the simple subcomodules that are not fixed are complementary, and the Reynolds operator
  is the projection onto the first along the second.
* `TauCeti.Coalgebra.IsLinearlyReductive.reynolds_toLinearMap_monoidAlgebra` and
  `TauCeti.Coalgebra.IsLinearlyReductive.reynolds_apply_monoidAlgebra`: over a monoid algebra,
  the Reynolds operator is the projection onto the vectors of weight `1`, and on the monoid
  algebra itself it takes the coefficient at the identity.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
* D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, third edition, Chapter 1,
  §1, Definition 1.5.
* M. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter XIV.
-/

public section

open scoped TensorProduct

namespace TauCeti.Coalgebra.IsLinearlyReductive

open Comodule

universe u v w x

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  (hH : IsLinearlyReductive.{u, v, u} k H)

section AddCommMonoid

variable (M : Type w) [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The **Reynolds operator** of a comodule `M` over a linearly reductive bialgebra `H`: the
average `m ↦ ∑ I(m₁) m₀` of the coaction against Sweedler's normalized invariant integral `I`.
It is a comodule endomorphism of `M` and a projection onto the invariants
(`TauCeti.Coalgebra.IsLinearlyReductive.isProj_reynolds`), along the sum of the simple
subcomodules that are not fixed (`TauCeti.Coalgebra.IsLinearlyReductive.ker_reynolds`). -/
noncomputable def reynolds : Hom k H M M where
  toLinearMap := coactComponent (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
  map_coact := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_def]
    exact (IsLeftCointegral.coact_coactComponent_eq_rTensor
      (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
        (isLeftInvariantIntegral_sweedlerIntegral _))
      (LinearMap.isRightInvariantIntegral_iff_isRightCointegral.mp
        (isRightInvariantIntegral_sweedlerIntegral _)) m).symm

/-- The linear map underlying the Reynolds operator is the average of the coaction against
Sweedler's invariant integral. -/
theorem reynolds_toLinearMap :
    (hH.reynolds M).toLinearMap =
      coactComponent (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top) :=
  (rfl)

/-- The Reynolds operator is a projection onto the fixed subcomodule. -/
theorem isProj_reynolds :
    LinearMap.IsProj (fixedSubcomodule k H M).toSubmodule (hH.reynolds M).toLinearMap :=
  (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
    (isLeftInvariantIntegral_sweedlerIntegral _)).isProj_coactComponent (sweedlerIntegral_one _) M

variable {M}

/-- The Reynolds operator averages the coaction against Sweedler's invariant integral. -/
theorem reynolds_apply (m : M) :
    hH.reynolds M m =
      coactComponent (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top) m :=
  (rfl)

/-- The Reynolds operator takes values in the invariants. -/
theorem reynolds_mem_fixedSubcomodule (m : M) : hH.reynolds M m ∈ fixedSubcomodule k H M :=
  (hH.isProj_reynolds M).map_mem m

/-- The coaction on a value of the Reynolds operator is trivial. This is
`reynolds_mem_fixedSubcomodule` in the `simp` normal form of membership in the fixed
subcomodule. -/
@[simp]
theorem coact_reynolds (m : M) :
    coact (R := k) (C := H) (hH.reynolds M m) = hH.reynolds M m ⊗ₜ[k] (1 : H) :=
  mem_fixedSubcomodule.mp (hH.reynolds_mem_fixedSubcomodule m)

/-- The Reynolds operator fixes the invariants. -/
theorem reynolds_apply_of_mem_fixedSubcomodule {m : M} (hm : m ∈ fixedSubcomodule k H M) :
    hH.reynolds M m = m :=
  (hH.isProj_reynolds M).map_id m hm

/-- A vector is invariant exactly when the Reynolds operator fixes it. -/
theorem reynolds_eq_self_iff {m : M} : hH.reynolds M m = m ↔ m ∈ fixedSubcomodule k H M :=
  (hH.isProj_reynolds M).mem_iff_map_id.symm

/-- The Reynolds operator is idempotent. -/
@[simp]
theorem reynolds_reynolds (m : M) : hH.reynolds M (hH.reynolds M m) = hH.reynolds M m :=
  hH.reynolds_apply_of_mem_fixedSubcomodule (hH.reynolds_mem_fixedSubcomodule m)

/-- The image of the Reynolds operator is the fixed subcomodule. -/
@[simp]
theorem range_reynolds : (hH.reynolds M).range = fixedSubcomodule k H M :=
  Subcomodule.ext fun m ↦ by
    rw [← Subcomodule.mem_toSubmodule, Hom.range_toSubmodule, (hH.isProj_reynolds M).range,
      Subcomodule.mem_toSubmodule]

variable {N : Type x} [AddCommMonoid N] [Module k N] [Comodule k H N]

/-- **Naturality of the Reynolds operator**: it commutes with every comodule morphism. -/
theorem map_reynolds (f : Hom k H M N) (m : M) : f (hH.reynolds M m) = hH.reynolds N (f m) :=
  f.map_coactComponent _ m

/-- Naturality of the Reynolds operator, as an equality of comodule morphisms. -/
theorem comp_reynolds (f : Hom k H M N) : f.comp (hH.reynolds M) = (hH.reynolds N).comp f :=
  Hom.ext (hH.map_reynolds f)

/-- The Reynolds operator preserves every subcomodule. -/
theorem reynolds_mem (N : Subcomodule k H M) {m : M} (hm : m ∈ N) : hH.reynolds M m ∈ N := by
  have h := hH.map_reynolds (Subcomodule.subtype N) ⟨m, hm⟩
  rw [Subcomodule.subtype_apply, Subcomodule.subtype_apply] at h
  exact h ▸ (hH.reynolds N ⟨m, hm⟩).property

/-- **Uniqueness of the Reynolds operator**: a comodule endomorphism that is a projection onto
the invariants is the Reynolds operator. -/
theorem eq_reynolds {P : Hom k H M M}
    (hP : LinearMap.IsProj (fixedSubcomodule k H M).toSubmodule P.toLinearMap) :
    P = hH.reynolds M :=
  Hom.ext fun m ↦ calc
    P m = hH.reynolds M (P m) :=
      (hH.reynolds_apply_of_mem_fixedSubcomodule (hP.map_mem m)).symm
    _ = P (hH.reynolds M m) := (hH.map_reynolds P m).symm
    _ = hH.reynolds M m := hP.map_id _ (hH.reynolds_mem_fixedSubcomodule m)

/-- The Reynolds operator vanishes on every simple subcomodule that is not fixed. -/
theorem reynolds_apply_eq_zero_of_isAtom_of_not_le {S : Subcomodule k H M} (hS : IsAtom S)
    (hSF : ¬ S ≤ fixedSubcomodule k H M) {m : M} (hm : m ∈ S) : hH.reynolds M m = 0 := by
  have hle : S.map (hH.reynolds M) ≤ S := Subcomodule.map_le_iff.mpr fun x hx ↦ by
    rw [reynolds_apply, coactComponent_apply, LinearMap.tensorComponent_def]
    exact S.rid_lTensor_coact_mem _ hx
  rcases hS.le_iff.mp hle with h | h
  · exact Subcomodule.mem_bot.mp (h ▸ Subcomodule.mem_map_of_mem _ hm)
  · refine absurd (Subcomodule.le_def.mpr fun x hx ↦ ?_) hSF
    rw [← h] at hx
    obtain ⟨y, -, rfl⟩ := Subcomodule.mem_map.mp hx
    exact hH.reynolds_mem_fixedSubcomodule y

/-- **The Reynolds operator projects along the nontrivial simple subcomodules**: its kernel is
the sum of the simple subcomodules that are not fixed. -/
theorem ker_reynolds :
    (hH.reynolds M).ker =
      sSup {S : Subcomodule k H M | IsAtom S ∧ ¬ S ≤ fixedSubcomodule k H M} := by
  have hle : sSup {S : Subcomodule k H M | IsAtom S ∧ ¬ S ≤ fixedSubcomodule k H M} ≤
      (hH.reynolds M).ker :=
    sSup_le fun S hS ↦ Hom.le_ker_iff.mpr fun m hm ↦
      hH.reynolds_apply_eq_zero_of_isAtom_of_not_le hS.1 hS.2 hm
  refine le_antisymm (Subcomodule.le_def.mpr fun m hm ↦ ?_) hle
  -- Every simple subcomodule is fixed or not, so the two summands span `M`.
  have htop : (⊤ : Subcomodule k H M) ≤ fixedSubcomodule k H M ⊔
      sSup {S : Subcomodule k H M | IsAtom S ∧ ¬ S ≤ fixedSubcomodule k H M} := by
    rw [← hH.sSup_atoms_eq_top]
    refine sSup_le fun S hS ↦ ?_
    by_cases hSF : S ≤ fixedSubcomodule k H M
    · exact le_sup_of_le_left hSF
    · exact le_sup_of_le_right (le_sSup ⟨hS, hSF⟩)
  obtain ⟨f, hf, n, hn, rfl⟩ := Subcomodule.mem_sup.mp (htop (Subcomodule.mem_top m))
  have hf0 : f = 0 := by
    have h := Hom.mem_ker.mp hm
    rwa [map_add, hH.reynolds_apply_of_mem_fixedSubcomodule hf, Hom.mem_ker.mp (hle hn),
      add_zero] at h
  rwa [hf0, zero_add]

end AddCommMonoid

section AddCommGroup

variable (M : Type w) [AddCommGroup M] [Module k M] [Comodule k H M]

include hH in
/-- Over a linearly reductive bialgebra, the invariants of a comodule and the sum of its simple
subcomodules that are not fixed are complementary. -/
theorem isCompl_fixedSubcomodule_sSup_isAtom_not_le :
    IsCompl (fixedSubcomodule k H M).toSubmodule
      (sSup {S : Subcomodule k H M | IsAtom S ∧ ¬ S ≤ fixedSubcomodule k H M}).toSubmodule := by
  rw [← hH.ker_reynolds, Hom.ker_toSubmodule]
  exact (hH.isProj_reynolds M).isCompl

/-- The Reynolds operator is the projection onto the invariants along the sum of the simple
subcomodules that are not fixed. -/
theorem reynolds_eq_projection :
    hH.reynolds M = Subcomodule.projection (fixedSubcomodule k H M)
      (sSup {S : Subcomodule k H M | IsAtom S ∧ ¬ S ≤ fixedSubcomodule k H M})
      (hH.isCompl_fixedSubcomodule_sSup_isAtom_not_le M) :=
  (hH.eq_reynolds ⟨fun m ↦ Subcomodule.projection_apply_mem _ m,
    fun _ hm ↦ Subcomodule.projection_apply_of_mem_left _ hm⟩).symm

end AddCommGroup

section MonoidAlgebra

variable {G : Type v} [Monoid G] (hG : IsLinearlyReductive.{u, max u v, u} k (MonoidAlgebra k G))

/-- On a comodule over a monoid algebra `k[G]`, the Reynolds operator is the projection onto the
vectors of weight `1`. -/
theorem reynolds_toLinearMap_monoidAlgebra (M : Type w) [AddCommMonoid M] [Module k M]
    [Comodule k (MonoidAlgebra k G) M] :
    (hG.reynolds M).toLinearMap = weightProj k G M 1 := by
  have h := (isLeftCointegral_monoidAlgebra_iff_eq_smul
    (sweedlerIntegral hG.sSup_simpleCoefficientSubmodules_eq_top)).mp
      (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
        (isLeftInvariantIntegral_sweedlerIntegral _))
  have hcoord : (MonoidAlgebra.basis G k).coord 1 = monoidCoeff k G 1 :=
    LinearMap.ext fun x ↦ by simp [MonoidAlgebra.basis]
  rw [sweedlerIntegral_one, one_smul, hcoord] at h
  refine LinearMap.ext fun m ↦ ?_
  rw [reynolds_toLinearMap, h, weightProj_apply, coactComponent_apply]

/-- On the regular comodule of a monoid algebra `k[G]`, the Reynolds operator takes the
coefficient at the identity of `G`. -/
theorem reynolds_apply_monoidAlgebra (x : MonoidAlgebra k G) :
    hG.reynolds (MonoidAlgebra k G) x = MonoidAlgebra.single 1 (x.coeff 1) := by
  rw [← Hom.coe_toLinearMap, reynolds_toLinearMap_monoidAlgebra, weightProj_apply]
  simp

end MonoidAlgebra

end TauCeti.Coalgebra.IsLinearlyReductive
