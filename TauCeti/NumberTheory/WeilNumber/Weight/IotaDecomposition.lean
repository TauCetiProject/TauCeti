/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.LinearAlgebra.Eigenspace.RootsFactor
public import TauCeti.LinearAlgebra.Eigenspace.Weight.Filtration
public import TauCeti.NumberTheory.WeilNumber.Weight.Decomposition
public import TauCeti.NumberTheory.WeilNumber.Weight.Spectrum

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Decomposition of a Frobenius module by real `ι`-weights

Let `Ω` be a field with a field embedding `ι : Ω →+* ℂ`, `q` a real number, and `F` an
endomorphism of a finite-dimensional `Ω`-vector space `V`. Every nonzero `α : Ω` has a real
`ι`-weight `2 log_q |ια|` (`TauCeti.iotaWeight`). Following Deligne, `V` splits according to the
`ι`-weights of the eigenvalues of `F`; unlike the decomposition by Weil weights
(`TauCeti.isInternal_weightPart`), this needs no algebraicity, and the weights are arbitrary real
numbers. The decomposition takes place over `Ω` itself once `F` is invertible and its
characteristic polynomial splits there. For an endomorphism defined over a smaller field `K`, the
summands exist in general only after extending coefficients to such a field `Ω`, for instance an
algebraic closure of `K`; for `K = ℚ_ℓ` the embedding `ι` may be taken to be an isomorphism
(`TauCeti.Padic.nonempty_ringEquiv_complex`).

The *`ι`-weight-`β` part* `TauCeti.iotaWeightPart ι q β F` is the kernel of `P(F)`, where `P` is
the product of the linear factors `X - α` over the characteristic roots `α` of `F` in `Ω` that are
`ι`-pure of weight `β`, with multiplicity (`Polynomial.rootsFactor`). Most of its properties are
those of the kernel cut out by an arbitrary predicate on eigenvalues
(`TauCeti.LinearAlgebra.Eigenspace.RootsFactor`). It is the sum of the maximal
generalized eigenspaces of `F` at the eigenvalues of `ι`-weight `β`, it is `F`-stable, the
restriction of `F` to it has `P` as characteristic polynomial, so all its
eigenvalues are `ι`-pure of weight `β`, and its dimension is the number of characteristic roots
of weight `β`. The parts are independent, and when `F` is invertible with split characteristic
polynomial they form an internal direct sum `V = ⊕_β V_β`, and the characteristic polynomial of
`F` is the product of the factors defining the parts. The decomposition is functorial: a
linear map intertwining `F` with an endomorphism `G` carries the `ι`-weight-`β` part of `F` into
that of `G`. No semisimplicity is assumed.

## Main definitions

* `TauCeti.iotaWeightPart ι q β F`: the `ι`-weight-`β` part of an endomorphism `F`.

## Main results

* `TauCeti.iotaWeightPart_eq_iSup_maxGenEigenspace`: the `ι`-weight-`β` part is the sum of the
  maximal generalized eigenspaces at the eigenvalues of `ι`-weight `β`.
* `TauCeti.charpoly_restrict_iotaWeightPart`, `TauCeti.finrank_iotaWeightPart`: the restriction
  of `F` to its `ι`-weight-`β` part.
* `TauCeti.prod_rootsFactor_isIotaPure`, `TauCeti.prod_charpoly_restrict_iotaWeightPart`: a split
  monic polynomial not vanishing at `0`, for instance the characteristic polynomial of an
  invertible endomorphism, is the product of the factors `rootsFactor (IsIotaPure ι q β)` over
  the `ι`-weights `β` of its roots.
* `TauCeti.isInternal_iotaWeightPart`: an invertible endomorphism with split characteristic
  polynomial decomposes the space as the internal direct sum of its `ι`-weight parts.
* `TauCeti.isInternal_iotaWeightPart_baseChange`: the same after extending the coefficients of an
  invertible endomorphism to a field over which its characteristic polynomial splits.
* `TauCeti.weightFiltration_iotaWeight_eq_biSup`: the steps of the filtration of `F` by `ι`-weights
  are sums of `ι`-weight parts.
* `LinearMap.map_iotaWeightPart_le`: equivariant maps preserve `ι`-weight parts.
* `TauCeti.le_iotaWeightPart`: the `ι`-weight-`β` part contains every `F`-stable subspace on
  which the characteristic polynomial of `F` splits and all its eigenvalues are `ι`-pure of
  weight `β`.
* `TauCeti.mem_iotaWeightPart_neg_two_of_apply_eq_inv_smul`: a vector on which `F` acts by `q⁻¹`
  has `ι`-weight `-2`.
* `TauCeti.exists_isIotaPure_of_hasEigenvalue`: if the parts at given `ι`-weights span the space,
  every eigenvalue has one of these `ι`-weights.
* `TauCeti.isIotaPure_of_mem_iotaWeightPart`: the eigenvalue of a nonzero eigenvector in the
  `ι`-weight-`β` part is `ι`-pure of weight `β`.
* `TauCeti.weightPart_le_iotaWeightPart`: if the characteristic polynomial of `F` splits, the
  weight-`n` part in the sense of Weil numbers lies in the `ι`-weight-`n` part, for every `ι`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.1)–(1.2.4).
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §1, proof of
  (1.7) ⇒ (1.6).
-/

public section

open Module Polynomial

namespace TauCeti

variable {Ω : Type*} [Field Ω] (ι : Ω →+* ℂ) {q β : ℝ}

/-! ### The `ι`-weight parts of an endomorphism -/

section IotaWeightPart

variable {V : Type*} [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V]

open scoped Classical in
/-- The *`ι`-weight-`β` part* of an endomorphism `F`, relative to `q`: the kernel of `P(F)`, where
`P` is the product of the linear factors `X - α` over the characteristic roots `α` of `F` that
are `ι`-pure of weight `β`, with multiplicity. It is the sum of the maximal generalized
eigenspaces of `F` at its eigenvalues of `ι`-weight `β`
(`TauCeti.iotaWeightPart_eq_iSup_maxGenEigenspace`). -/
noncomputable def iotaWeightPart (q β : ℝ) (F : End Ω V) : Submodule Ω V :=
  LinearMap.ker (aeval F (rootsFactor (IsIotaPure ι q β) F.charpoly))

variable {ι} {F : End Ω V}

open scoped Classical in
/-- A vector lies in the `ι`-weight-`β` part of `F` exactly when it is killed by the product of
the factors `F - α` over the characteristic roots `α` of `ι`-weight `β`, with multiplicity. -/
theorem mem_iotaWeightPart {x : V} :
    x ∈ iotaWeightPart ι q β F ↔ aeval F (rootsFactor (IsIotaPure ι q β) F.charpoly) x = 0 :=
  LinearMap.mem_ker

/-- The `ι`-weight-`β` part of `F` is `F`-stable. -/
theorem iotaWeightPart_le_comap : iotaWeightPart ι q β F ≤ (iotaWeightPart ι q β F).comap F :=
  Module.End.mapsTo_ker_aeval F _

open scoped Classical in
/-- The characteristic polynomial of the restriction of `F` to its `ι`-weight-`β` part is the
product of the linear factors `X - α` over the characteristic roots `α` of `F` of `ι`-weight `β`,
with multiplicity. -/
@[simp]
theorem charpoly_restrict_iotaWeightPart :
    (F.restrict (iotaWeightPart_le_comap (ι := ι) (q := q) (β := β))).charpoly =
      rootsFactor (IsIotaPure ι q β) F.charpoly :=
  Module.End.charpoly_restrict_ker_aeval_rootsFactor

/-- Every eigenvalue of the restriction of `F` to its `ι`-weight-`β` part is `ι`-pure of
weight `β`. -/
theorem isIotaPure_of_mem_roots_charpoly_restrict_iotaWeightPart {α : Ω}
    (hα : α ∈ (F.restrict (iotaWeightPart_le_comap (ι := ι) (q := q) (β := β))).charpoly.roots) :
    IsIotaPure ι q β α := by
  classical
  rw [charpoly_restrict_iotaWeightPart, roots_rootsFactor] at hα
  exact (Multiset.mem_filter.1 hα).2

/-- The dimension of the `ι`-weight-`β` part of `F` is the number of characteristic roots of `F`
in `Ω` that are `ι`-pure of weight `β`, counted with multiplicity. -/
@[simp]
theorem finrank_iotaWeightPart [DecidablePred (IsIotaPure ι q β)] :
    finrank Ω (iotaWeightPart ι q β F) = F.charpoly.roots.countP (IsIotaPure ι q β) := by
  rw [iotaWeightPart]
  convert Module.End.finrank_ker_aeval_rootsFactor

/-- The `ι`-weight-`β` part of `F` is zero exactly when no characteristic root of `F` in `Ω` is
`ι`-pure of weight `β`. -/
theorem iotaWeightPart_eq_bot_iff :
    iotaWeightPart ι q β F = ⊥ ↔ ∀ α ∈ F.charpoly.roots, ¬IsIotaPure ι q β α := by
  classical exact Module.End.ker_aeval_rootsFactor_eq_bot_iff

/-- If the characteristic polynomial of `F` splits, the `ι`-weight-`β` part of `F` is the whole
space exactly when every characteristic root of `F` is `ι`-pure of weight `β`. -/
theorem iotaWeightPart_eq_top_iff (hs : F.charpoly.Splits) :
    iotaWeightPart ι q β F = ⊤ ↔ ∀ α ∈ F.charpoly.roots, IsIotaPure ι q β α := by
  classical exact Module.End.ker_aeval_rootsFactor_eq_top_iff hs

/-- The `ι`-weight-`β` part of `F` is the sum of the maximal generalized eigenspaces of `F` at the
eigenvalues `α` that are `ι`-pure of weight `β`. -/
theorem iotaWeightPart_eq_iSup_maxGenEigenspace :
    iotaWeightPart ι q β F = ⨆ (α : Ω) (_ : IsIotaPure ι q β α), F.maxGenEigenspace α := by
  classical exact Module.End.ker_aeval_rootsFactor_eq_iSup_maxGenEigenspace

/-- An eigenvector of `F` whose eigenvalue is `ι`-pure of weight `β` lies in the `ι`-weight-`β` part
of `F`. -/
theorem mem_iotaWeightPart_of_apply_eq_smul {α : Ω} (hα : IsIotaPure ι q β α) {x : V}
    (hx : F x = α • x) : x ∈ iotaWeightPart ι q β F := by
  rw [iotaWeightPart_eq_iSup_maxGenEigenspace]
  exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα
    (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 hx)))

/-- Let `q ≠ 1` be a natural number. A vector on which an injective `F` acts by `q⁻¹` lies in the
`ι`-weight-`-2` part of `F`. The weight is written as an integer, as in a grading by integral
`ι`-weights. -/
theorem mem_iotaWeightPart_neg_two_of_apply_eq_inv_smul {q : ℕ} (hq : q ≠ 1)
    (hF : Function.Injective F) {x : V} (hx : F x = (q : Ω)⁻¹ • x) :
    x ∈ iotaWeightPart ι q (-2 : ℤ) F := by
  rcases q.eq_zero_or_pos with rfl | hq₀
  · -- For `q = 0` the vector `x` is zero.
    rw [Nat.cast_zero, inv_zero, zero_smul, map_eq_zero_iff _ hF] at hx
    exact hx ▸ zero_mem _
  refine mem_iotaWeightPart_of_apply_eq_smul ?_ hx
  simpa using isIotaPure_ratCast_self_zpow (ι := ι) (q := (q : ℚ)) (by exact_mod_cast hq₀)
    (by exact_mod_cast hq) (-1)

/-- If the `ι`-weight parts of `F` at the weights `b k` span the space, then every eigenvalue of `F`
is `ι`-pure of weight `b k` for some `k`. -/
theorem exists_isIotaPure_of_hasEigenvalue {κ : Type*} {b : κ → ℝ}
    (h : ⨆ k, iotaWeightPart ι q (b k) F = ⊤) {α : Ω} (hα : F.HasEigenvalue α) :
    ∃ k, IsIotaPure ι q (b k) α := by
  refine F.mem_of_hasEigenvalue_of_iSup_maxGenEigenspace_eq_top
    (S := {α | ∃ k, IsIotaPure ι q (b k) α}) (top_le_iff.1 (h.ge.trans (iSup_le fun k ↦ ?_))) hα
  exact iotaWeightPart_eq_iSup_maxGenEigenspace.trans_le (biSup_mono fun _ hμ ↦ ⟨k, hμ⟩)

/-- An eigenvalue of `F` with a nonzero eigenvector in the `ι`-weight-`β` part of `F` is `ι`-pure of
weight `β`. -/
theorem isIotaPure_of_mem_iotaWeightPart {α : Ω} {x : V} (hx : x ∈ iotaWeightPart ι q β F)
    (hx0 : x ≠ 0) (hα : F x = α • x) : IsIotaPure ι q β α := by
  refine isIotaPure_of_mem_roots_charpoly_restrict_iotaWeightPart (F := F) ?_
  rw [mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨x, hx⟩)
    ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext hα), fun h ↦ hx0 congr(($h).val)⟩

/-- The `ι`-weight parts of an endomorphism are independent. -/
theorem iSupIndep_iotaWeightPart : iSupIndep fun β ↦ iotaWeightPart ι q β F := by
  classical
  exact Module.End.iSupIndep_ker_aeval_rootsFactor fun _ _ h _ _ hβ hγ ↦ h (hβ.unique hγ)

/-- Each nonzero root of `p` is `ι`-pure of exactly one of the `ι`-weights of the roots of `p`. -/
private theorem existsUnique_isIotaPure {p : Ω[X]} (h0 : (0 : Ω) ∉ p.roots) :
    ∀ α ∈ p.roots, ∃! β, β ∈ (p.roots.map (iotaWeight ι q)).toFinset ∧ IsIotaPure ι q β α :=
  fun α hα ↦ ⟨iotaWeight ι q α, ⟨Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hα),
    isIotaPure_iotaWeight fun h ↦ h0 (h ▸ hα)⟩, fun _ ⟨_, hβ⟩ ↦ hβ.iotaWeight_eq.symm⟩

open scoped Classical in
/-- A monic polynomial that splits and does not vanish at `0` is the product, over the
`ι`-weights `β` of its roots, of the products of the linear factors `X - α` over its roots `α` of
`ι`-weight `β`, with multiplicity. -/
theorem prod_rootsFactor_isIotaPure {p : Ω[X]} (hp : p.Monic) (hs : p.Splits)
    (h0 : (0 : Ω) ∉ p.roots) :
    ∏ β ∈ (p.roots.map (iotaWeight ι q)).toFinset, rootsFactor (IsIotaPure ι q β) p = p :=
  prod_rootsFactor hp hs (existsUnique_isIotaPure h0)

/-- If `F` is invertible and its characteristic polynomial splits, the characteristic polynomial
of `F` is the product of the characteristic polynomials of the restrictions of `F` to its
`ι`-weight parts, over the `ι`-weights of its eigenvalues. -/
theorem prod_charpoly_restrict_iotaWeightPart (hF : IsUnit F) (hs : F.charpoly.Splits) :
    ∏ β ∈ ι.iotaWeights q F,
      (F.restrict (iotaWeightPart_le_comap (ι := ι) (q := q) (β := β))).charpoly = F.charpoly := by
  classical
  rw [iotaWeights_def, aroots_def, Algebra.algebraMap_self, Polynomial.map_id]
  simp only [charpoly_restrict_iotaWeightPart]
  exact prod_rootsFactor_isIotaPure F.charpoly_monic hs
    (by simpa using LinearMap.zero_notMem_aroots_charpoly hF Ω)

/-- If `F` is invertible and its characteristic polynomial splits, the `ι`-weight parts of `F`
span the whole space. -/
theorem iSup_iotaWeightPart_eq_top (hF : IsUnit F) (hs : F.charpoly.Splits) :
    ⨆ β, iotaWeightPart ι q β F = ⊤ := by
  classical
  have h0 : (0 : Ω) ∉ F.charpoly.roots := by
    simpa using LinearMap.zero_notMem_aroots_charpoly hF Ω
  exact Module.End.iSup_ker_aeval_rootsFactor_eq_top hs fun α hα ↦
    ⟨iotaWeight ι q α, isIotaPure_iotaWeight fun h ↦ h0 (h ▸ hα)⟩

/-- If `0` is not an eigenvalue of `F`, the filtration of `F` by the `ι`-weights of its eigenvalues
has as step at `r` the sum of the `ι`-weight-`β` parts for `β ≤ r`. The condition is needed: the
generalized eigenspace for `0` lies in no `ι`-weight part, but by the convention
`iotaWeight ι q 0 = 0` it lies in the steps at `r ≥ 0`. -/
theorem weightFiltration_iotaWeight_eq_biSup (hF : ¬F.HasEigenvalue 0) (r : ℝ) :
    F.weightFiltration (iotaWeight ι q) r = ⨆ β ≤ r, iotaWeightPart ι q β F := by
  refine le_antisymm (End.weightFiltration_le_iff.2 fun μ hμ ↦ ?_) (iSup₂_le fun β hβ ↦ ?_)
  · rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [not_ne_iff.1 fun h ↦ hF (End.maxGenEigenspace_ne_bot_iff.1 h)]
      exact bot_le
    · refine le_iSup₂_of_le _ hμ ?_
      rw [iotaWeightPart_eq_iSup_maxGenEigenspace]
      exact le_iSup₂_of_le μ (isIotaPure_iotaWeight hμ0) le_rfl
  · rw [iotaWeightPart_eq_iSup_maxGenEigenspace]
    exact iSup₂_le fun μ hμ ↦
      End.maxGenEigenspace_le_weightFiltration (hμ.iotaWeight_eq.trans_le hβ)

/-- **Decomposition by `ι`-weights.** If `F` is invertible and its characteristic polynomial
splits, `V` is the internal direct sum of the `ι`-weight parts of `F`. Each part is `F`-stable
(`TauCeti.iotaWeightPart_le_comap`), and all eigenvalues of `F` on the `ι`-weight-`β` part are
`ι`-pure of weight `β` (`TauCeti.isIotaPure_of_mem_roots_charpoly_restrict_iotaWeightPart`). -/
theorem isInternal_iotaWeightPart (hF : IsUnit F) (hs : F.charpoly.Splits) :
    DirectSum.IsInternal fun β ↦ iotaWeightPart ι q β F :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_iotaWeightPart
    (iSup_iotaWeightPart_eq_top hF hs)

/-- **Functoriality of the `ι`-weight decomposition.** A linear map intertwining `F` and `G`
carries the `ι`-weight-`β` part of `F` into the `ι`-weight-`β` part of `G`. -/
theorem _root_.LinearMap.map_iotaWeightPart_le {W : Type*} [AddCommGroup W] [Module Ω W]
    [FiniteDimensional Ω W] (u : V →ₗ[Ω] W) {F : End Ω V} {G : End Ω W} (hu : G ∘ₗ u = u ∘ₗ F) :
    (iotaWeightPart ι q β F).map u ≤ iotaWeightPart ι q β G := by
  classical exact u.map_ker_aeval_rootsFactor_le hu

/-- An `F`-stable subspace `U` such that every eigenvalue of `F` on `U` is `ι`-pure of weight `β`,
and on which the characteristic polynomial of `F` splits, lies in the `ι`-weight-`β` part of
`F`. -/
theorem le_iotaWeightPart {U : Submodule Ω V} (hU : U ≤ U.comap F)
    (hs : (F.restrict hU).charpoly.Splits)
    (h : ∀ α ∈ (F.restrict hU).charpoly.roots, IsIotaPure ι q β α) :
    U ≤ iotaWeightPart ι q β F := by
  classical exact Module.End.le_ker_aeval_rootsFactor hU hs h

/-- If the characteristic polynomial of `F` splits, the weight-`n` part of `F`, on which the
eigenvalues are Weil `q`-numbers of weight `n`, lies in the `ι`-weight-`n` part of `F`, for every
`ι`. -/
theorem weightPart_le_iotaWeightPart [Algebra ℚ Ω] (hs : F.charpoly.Splits) (n : ℤ) :
    weightPart q n F ≤ iotaWeightPart ι q n F := by
  refine le_iotaWeightPart weightPart_le_comap ?_ fun α hα ↦ ?_
  · rw [charpoly_restrict_weightPart]
    exact hs.of_dvd F.charpoly_monic.ne_zero weightFactor_dvd
  have h : IsWeilNumber q n α :=
    (isPure_restrict_weightPart (F := F)).isWeilNumber_of_mem_aroots (by simpa using hα)
  exact h.isIotaPure ι

end IotaWeightPart

/-! ### Extension of coefficients -/

section BaseChange

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Algebra K Ω] {ι} {F : End K V}

/-- After extending coefficients to `Ω`, the dimension of the `ι`-weight-`β` part of `F` is the
number of characteristic roots of `F` in `Ω` that are `ι`-pure of weight `β`, counted with
multiplicity. -/
theorem finrank_iotaWeightPart_baseChange [DecidablePred (IsIotaPure ι q β)] :
    finrank Ω (iotaWeightPart ι q β (F.baseChange Ω)) =
      (F.charpoly.aroots Ω).countP (IsIotaPure ι q β) := by
  rw [finrank_iotaWeightPart, LinearMap.charpoly_baseChange, aroots_def]

/-- **Decomposition by `ι`-weights after extending coefficients.** If `F` is invertible and its
characteristic polynomial splits over `Ω`, for instance if `Ω` is algebraically closed, then
`Ω ⊗ V` is the internal direct sum of the `ι`-weight parts of the base change of `F`. -/
theorem isInternal_iotaWeightPart_baseChange (hF : IsUnit F)
    (hs : (F.charpoly.map (algebraMap K Ω)).Splits) :
    DirectSum.IsInternal fun β ↦ iotaWeightPart ι q β (F.baseChange Ω) :=
  isInternal_iotaWeightPart ((LinearMap.isUnit_baseChange_iff _ _).2 hF)
    (LinearMap.charpoly_baseChange F Ω ▸ hs)

end BaseChange

end TauCeti
