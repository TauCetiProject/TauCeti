/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Basic
public import Mathlib.RingTheory.Length

/-!
# Composition factors of the last-strand restriction

Over a field, restrict the coinvariant module on `n + 1` strands to `NHₙ ⊗ NH₁`.
The powers of the last dot give its composition series. Every successive quotient
is isomorphic, as an ungraded module, to the head, and the composition length is `n + 1`.
The isomorphisms are induced by multiplication by powers of the last variable.

These statements describe the multiplicity in the last-strand case of Kato's restriction
theorem. They do not identify the head with the outer tensor product of smaller
coinvariant modules, or specify the grading shifts.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open scoped TensorProduct

variable {K : Type*} [CommRing K] {n : ℕ}

variable (K n) in
/-- The layer `xₙᵗ L / xₙᵗ⁺¹ L` of the last-strand restriction, as a module over
`NHₙ ⊗ NH₁`. The denominator is pulled back to the submodule `xₙᵗ L`. -/
abbrev LastDotLayer (t : ℕ) :=
  lastDotPowSubmodule K n t ⧸
    (lastDotPowSubmodule K n (t + 1)).comap (lastDotPowSubmodule K n t).subtype

private def lastDotLayerMap (t : ℕ) :
    lastDotPowSubmodule K n 0 →ₗ[NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K 1]
      lastDotPowSubmodule K n t :=
  (lastDotPowMap K n t).restrict fun q _ ↦ by
    rw [← range_lastDotPowMap]
    exact LinearMap.mem_range_self _ q

@[simp]
private theorem coe_lastDotLayerMap (t : ℕ) (q : lastDotPowSubmodule K n 0) :
    (lastDotLayerMap t q : PolynomialCoinvariant K (Fin (n + 1))) =
      mk K (Fin (n + 1)) (X (Fin.last n)) ^ t * q.val := by
  simp only [lastDotLayerMap, LinearMap.coe_restrict_apply, lastDotPowMap_apply]

private theorem lastDotLayerMap_surjective (t : ℕ) :
    Function.Surjective (lastDotLayerMap (K := K) (n := n) t) := by
  rw [← LinearMap.range_eq_top, lastDotLayerMap, LinearMap.range_restrict,
    lastDotPowSubmodule_zero, Submodule.map_top, range_lastDotPowMap]
  exact Submodule.comap_subtype_eq_top.mpr le_rfl

variable (K n) in
/-- Multiplication by `xₙᵗ` induces a map from the zeroth layer to the `t`-th layer
of the last-dot filtration. -/
def lastDotLayerQuotientMap (t : ℕ) :
    LastDotLayer K n 0 →ₗ[NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K 1]
      LastDotLayer K n t :=
  Submodule.mapQ _ _ (lastDotLayerMap t) fun q hq ↦ by
    have hq' : q.val ∈ Ideal.span {mk K (Fin (n + 1)) (X (Fin.last n)) ^ (0 + 1)} :=
      mem_lastDotPowSubmodule.mp hq
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hq'
    simp only [Submodule.mem_comap, Submodule.coe_subtype, coe_lastDotLayerMap,
      mem_lastDotPowSubmodule]
    exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← hc]; ring⟩

/-- On representatives, the layer map multiplies by the indicated power of the last dot. -/
@[simp]
theorem lastDotLayerQuotientMap_mk (t : ℕ) (q : lastDotPowSubmodule K n 0) :
    lastDotLayerQuotientMap K n t (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk
        (⟨mk K (Fin (n + 1)) (X (Fin.last n)) ^ t * q.val,
          mem_lastDotPowSubmodule.mpr
            (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))⟩ :
          lastDotPowSubmodule K n t) := by
  rw [lastDotLayerQuotientMap, Submodule.mapQ_apply]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact coe_lastDotLayerMap t q

/-- The layer map is surjective, including for layers beyond the nilpotence index. -/
theorem lastDotLayerQuotientMap_surjective (t : ℕ) :
    Function.Surjective (lastDotLayerQuotientMap K n t) := by
  rintro ⟨q⟩
  obtain ⟨p, rfl⟩ := lastDotLayerMap_surjective t q
  exact ⟨Submodule.Quotient.mk p, rfl⟩

section Field

variable {F : Type*} [Field F]

/-- For `t ≤ n`, `xₙᵗ⁺¹ L` is covered by `xₙᵗ L`: consecutive nonzero powers of the last dot
are adjacent submodules in the restriction. -/
theorem lastDotPowSubmodule_covBy {t : ℕ} (ht : t ≤ n) :
    lastDotPowSubmodule F n (t + 1) ⋖ lastDotPowSubmodule F n t := by
  refine ⟨lastDotPowSubmodule_strictAntiOn (by simp; omega) (by simp; omega) (by omega), ?_⟩
  intro M hlow hhigh
  obtain ⟨s, _, rfl⟩ := exists_eq_lastDotPowSubmodule M
  have hst : t < s := by
    by_contra _h
    exact (not_lt_of_ge (lastDotPowSubmodule_antitone (by omega))) hhigh
  have hts : s < t + 1 := by
    by_contra _h
    exact (not_lt_of_ge (lastDotPowSubmodule_antitone (by omega))) hlow
  omega

/-- Every nonzero layer in the last-dot filtration is simple. -/
theorem isSimpleModule_lastDotLayer {t : ℕ} (ht : t ≤ n) :
    IsSimpleModule (NilHeckeAlgebra F n ⊗[F] NilHeckeAlgebra F 1) (LastDotLayer F n t) :=
  (covBy_iff_quot_is_simple (lastDotPowSubmodule_antitone (by omega))).mp
    (lastDotPowSubmodule_covBy ht)

/-- All composition factors of the last-strand restriction are isomorphic as ungraded
modules. The equivalence from the zeroth layer to the `t`-th layer is multiplication by
`xₙᵗ`. -/
def lastDotLayerEquiv (F : Type*) [Field F] (n t : ℕ) (ht : t ≤ n) :
    LastDotLayer F n 0 ≃ₗ[NilHeckeAlgebra F n ⊗[F] NilHeckeAlgebra F 1]
      LastDotLayer F n t := by
  letI := isSimpleModule_lastDotLayer (F := F) (n := n) (t := 0) (by omega)
  letI := isSimpleModule_lastDotLayer (F := F) ht
  letI := IsSimpleModule.nontrivial
    (NilHeckeAlgebra F n ⊗[F] NilHeckeAlgebra F 1) (LastDotLayer F n t)
  exact LinearEquiv.ofBijective (lastDotLayerQuotientMap F n t)
    ⟨LinearMap.injective_of_ne_zero
      (LinearMap.ne_zero_of_surjective (lastDotLayerQuotientMap_surjective t)),
      lastDotLayerQuotientMap_surjective t⟩

/-- The layer equivalence has the multiplication map as its underlying linear map. -/
@[simp]
theorem lastDotLayerEquiv_toLinearMap (t : ℕ) (ht : t ≤ n) :
    (lastDotLayerEquiv F n t ht).toLinearMap = lastDotLayerQuotientMap F n t := (rfl)

/-- The layer equivalence applies the multiplication map. -/
@[simp]
theorem lastDotLayerEquiv_apply (t : ℕ) (ht : t ≤ n) (x : LastDotLayer F n 0) :
    lastDotLayerEquiv F n t ht x = lastDotLayerQuotientMap F n t x := (rfl)

/-- The composition series of the last-strand restriction, ordered from zero to the
whole module. Its `j`-th term is `xₙ^(n + 1 - j) L`. -/
def lastDotCompositionSeries (F : Type*) [Field F] (n : ℕ) :
    CompositionSeries (Submodule (NilHeckeAlgebra F n ⊗[F] NilHeckeAlgebra F 1)
      (PolynomialCoinvariant F (Fin (n + 1)))) where
  length := n + 1
  toFun j := lastDotPowSubmodule F n (n + 1 - j)
  step j := by
    have hj : n + 1 - (j : ℕ) = (n + 1 - (j + 1)) + 1 := by omega
    simpa only [Fin.val_castSucc, Fin.val_succ, hj, Set.mem_ofPred_eq,
      JordanHolderLattice.IsMaximal] using
      (lastDotPowSubmodule_covBy (F := F) (n := n) (t := n + 1 - (j + 1)) (by omega))

/-- The last-dot composition series has `n + 1` factors. -/
@[simp]
theorem lastDotCompositionSeries_length : (lastDotCompositionSeries F n).length = n + 1 :=
  (rfl)

/-- The terms of the composition series are the powers of the last dot, in reverse order. -/
@[simp]
theorem lastDotCompositionSeries_apply (j : Fin ((lastDotCompositionSeries F n).length + 1)) :
    lastDotCompositionSeries F n j = lastDotPowSubmodule F n (n + 1 - j) := (rfl)

/-- The last-dot composition series starts at zero. -/
@[simp]
theorem lastDotCompositionSeries_head : (lastDotCompositionSeries F n).head = ⊥ := by
  simp [RelSeries.head, lastDotCompositionSeries, lastDotPowSubmodule_eq_bot le_rfl]

/-- The last-dot composition series ends at the whole restricted module. -/
@[simp]
theorem lastDotCompositionSeries_last : (lastDotCompositionSeries F n).last = ⊤ := by
  simp [RelSeries.last, lastDotCompositionSeries]

/-- The coinvariant module on `n + 1` strands has length `n + 1` when restricted to
`NHₙ ⊗ NH₁`. -/
theorem length_coinvariant_lastStrand :
    Module.length (NilHeckeAlgebra F n ⊗[F] NilHeckeAlgebra F 1)
      (PolynomialCoinvariant F (Fin (n + 1))) = n + 1 := by
  simpa only [lastDotCompositionSeries_length, Nat.cast_add, Nat.cast_one] using
    (Module.length_compositionSeries (lastDotCompositionSeries F n)
      lastDotCompositionSeries_head lastDotCompositionSeries_last).symm

end Field

end TauCeti.NilHeckeAlgebra
