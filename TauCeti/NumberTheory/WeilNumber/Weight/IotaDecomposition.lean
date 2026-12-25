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
public import TauCeti.NumberTheory.WeilNumber.IotaWeight

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Decomposition of a Frobenius module by real `ι`-weights

Let `Ω` be a field with a field embedding `ι : Ω →+* ℂ`, `q` a real number, and `F` an
endomorphism of a finite-dimensional `Ω`-vector space `V`. Every nonzero `α : Ω` has a real
`ι`-weight `2 log_q |ια|` (`TauCeti.iotaWeight`). Following Deligne, `V` splits according to the
`ι`-weights of the eigenvalues of `F`; unlike the decomposition by Weil weights
(`TauCeti.isInternal_weightPart`), this needs no algebraicity, and the weights are arbitrary real
numbers. The decomposition takes place over `Ω` itself once the characteristic polynomial of `F`
splits there. For an endomorphism defined over a smaller field `K`, the summands exist in general
only after extending coefficients to such a field `Ω`, for instance an algebraic closure of `K`;
for `K = ℚ_ℓ` the embedding `ι` may be taken to be an isomorphism
(`TauCeti.Padic.nonempty_ringEquiv_complex`).

The *`ι`-weight-`β` part* `TauCeti.iotaWeightPart ι q β F` is the kernel of `P(F)`, where `P` is
the product of the linear factors `X - α` over the characteristic roots `α` of `F` in `Ω` that are
`ι`-pure of weight `β`, with multiplicity (`Polynomial.rootsFactor`). It is the sum of the maximal
generalized eigenspaces of `F` at the eigenvalues of `ι`-weight `β`, it is `F`-stable, the
restriction of `F` to it has `P` as characteristic polynomial, so all its
eigenvalues are `ι`-pure of weight `β`, and its dimension is the number of characteristic roots
of weight `β`. The parts are independent, and when `F` is invertible with split characteristic
polynomial they form an internal direct sum `V = ⊕_β V_β`. The decomposition is functorial: a
linear map intertwining `F` with an endomorphism `G` carries the `ι`-weight-`β` part of `F` into
that of `G`. No semisimplicity is assumed.

## Main definitions

* `TauCeti.iotaWeightPart ι q β F`: the `ι`-weight-`β` part of an endomorphism `F`.

## Main results

* `TauCeti.iotaWeightPart_eq_iSup_maxGenEigenspace`: the `ι`-weight-`β` part is the sum of the
  maximal generalized eigenspaces at the eigenvalues of `ι`-weight `β`.
* `TauCeti.charpoly_restrict_iotaWeightPart`, `TauCeti.finrank_iotaWeightPart`: the restriction
  of `F` to its `ι`-weight-`β` part.
* `TauCeti.isInternal_iotaWeightPart`: an invertible endomorphism with split characteristic
  polynomial decomposes the space as the internal direct sum of its `ι`-weight parts.
* `TauCeti.isInternal_iotaWeightPart_baseChange`: the same after extending the coefficients of an
  invertible endomorphism to a field over which its characteristic polynomial splits.
* `LinearMap.map_iotaWeightPart_le`: equivariant maps preserve `ι`-weight parts.
* `TauCeti.le_iotaWeightPart`: the `ι`-weight-`β` part contains every `F`-stable subspace on
  which all eigenvalues of `F` are `ι`-pure of weight `β`.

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
/-- The characteristic polynomial of `F` is the product of the factor defining the
`ι`-weight-`β` part and a complementary factor coprime to the corresponding factor of every
polynomial. -/
private theorem exists_charpoly_eq_rootsFactor_mul :
    ∃ B, F.charpoly = rootsFactor (IsIotaPure ι q β) F.charpoly * B ∧
      ∀ P : Ω[X], IsCoprime (rootsFactor (IsIotaPure ι q β) P) B := by
  obtain ⟨B, hB⟩ := rootsFactor_dvd (IsIotaPure ι q β) F.charpoly
  exact ⟨B, hB, isCoprime_rootsFactor_of_eq_mul F.charpoly_monic.ne_zero hB⟩

open scoped Classical in
/-- The characteristic polynomial of the restriction of `F` to its `ι`-weight-`β` part is the
product of the linear factors `X - α` over the characteristic roots `α` of `F` of `ι`-weight `β`,
with multiplicity. -/
@[simp]
theorem charpoly_restrict_iotaWeightPart :
    (F.restrict (iotaWeightPart_le_comap (ι := ι) (q := q) (β := β))).charpoly =
      rootsFactor (IsIotaPure ι q β) F.charpoly := by
  obtain ⟨B, hB, hc⟩ := exists_charpoly_eq_rootsFactor_mul (ι := ι) (q := q) (β := β) (F := F)
  exact LinearMap.charpoly_restrict_ker_aeval hB (hc _) (monic_rootsFactor _ _)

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
  classical
  rw [← LinearMap.charpoly_natDegree (F.restrict iotaWeightPart_le_comap),
    charpoly_restrict_iotaWeightPart, natDegree_rootsFactor, Multiset.countP_eq_card_filter]
  congr

/-- The `ι`-weight-`β` part of `F` is zero exactly when no characteristic root of `F` in `Ω` is
`ι`-pure of weight `β`. -/
theorem iotaWeightPart_eq_bot_iff :
    iotaWeightPart ι q β F = ⊥ ↔ ∀ α ∈ F.charpoly.roots, ¬IsIotaPure ι q β α := by
  classical
  rw [← Submodule.finrank_eq_zero, finrank_iotaWeightPart, Multiset.countP_eq_zero]

/-- If the characteristic polynomial of `F` splits, the `ι`-weight-`β` part of `F` is the whole
space exactly when every characteristic root of `F` is `ι`-pure of weight `β`. -/
theorem iotaWeightPart_eq_top_iff (hs : F.charpoly.Splits) :
    iotaWeightPart ι q β F = ⊤ ↔ ∀ α ∈ F.charpoly.roots, IsIotaPure ι q β α := by
  classical
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · have h0 : aeval F (rootsFactor (IsIotaPure ι q β) F.charpoly) = 0 := LinearMap.ker_eq_top.1 h
    have hα' : α ∈ (rootsFactor (IsIotaPure ι q β) F.charpoly).roots := by
      refine (mem_roots (rootsFactor_ne_zero _ _)).2 ?_
      simpa using LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero F h0 (S := Ω)
        (by simpa using hα)
    rw [roots_rootsFactor] at hα'
    exact (Multiset.mem_filter.1 hα').2
  · rw [iotaWeightPart, rootsFactor_eq_self F.charpoly_monic hs h, LinearMap.aeval_self_charpoly,
      LinearMap.ker_zero]

/-- The `ι`-weight-`β` part of `F` is the sum of the maximal generalized eigenspaces of `F` at the
eigenvalues `α` that are `ι`-pure of weight `β`. -/
theorem iotaWeightPart_eq_iSup_maxGenEigenspace :
    iotaWeightPart ι q β F = ⨆ (α : Ω) (_ : IsIotaPure ι q β α), F.maxGenEigenspace α := by
  classical
  have hker (α : Ω) (k : ℕ) : LinearMap.ker (aeval F ((X - C α) ^ k)) = F.genEigenspace α k := by
    simp [Module.End.genEigenspace_nat, Algebra.algebraMap_eq_smul_one]
  refine le_antisymm ?_ (iSup₂_le fun α hα ↦ ?_)
  · -- The factor is the product of the powers `(X - C α) ^ m` over its distinct roots `α`, which
    -- are pairwise coprime, so its kernel is spanned by generalized eigenspaces.
    rw [iotaWeightPart, rootsFactor_def, Finset.prod_multiset_map_count,
      ← Module.End.iSup_ker_aeval_eq_ker_aeval_prod F fun α _ α' _ h ↦
        (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit).pow]
    refine iSup₂_le fun α hα ↦ ?_
    rw [hker]
    exact (F.genEigenspace_le_maximal α _).trans
      (le_iSup₂_of_le α (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hα)).2 le_rfl)
  · -- The complementary factor `B` does not vanish at `α`, so `(X - C α) ^ n` is coprime to it.
    obtain ⟨B, hB⟩ := rootsFactor_dvd (IsIotaPure ι q β) F.charpoly
    rw [F.maxGenEigenspace_eq_genEigenspace_finrank, ← hker]
    exact Module.End.ker_aeval_le_ker_aeval_of_isCoprime (hB ▸ F.aeval_self_charpoly)
      (((isCoprime_X_sub_C_iff_isUnit_eval _).2 (isUnit_iff_ne_zero.2
        (eval_ne_zero_of_eq_rootsFactor_mul F.charpoly_monic.ne_zero hB hα))).pow_left)

/-- The `ι`-weight parts of an endomorphism are independent. -/
theorem iSupIndep_iotaWeightPart : iSupIndep fun β ↦ iotaWeightPart ι q β F := by
  classical
  exact Module.End.iSupIndep_ker_aeval F fun β γ h ↦ isCoprime_rootsFactor_of_disjoint
    (fun _ (hβ : IsIotaPure ι q β _) hγ ↦ h (hβ.unique hγ)) _ _

/-- If `F` is invertible and its characteristic polynomial splits, the `ι`-weight parts of `F`
span the whole space. -/
theorem iSup_iotaWeightPart_eq_top (hF : IsUnit F) (hs : F.charpoly.Splits) :
    ⨆ β, iotaWeightPart ι q β F = ⊤ := by
  classical
  -- Collect the finitely many weights that occur; each root has exactly one of them.
  set S := (F.charpoly.roots.map (iotaWeight ι q)).toFinset
  have hS : ∀ α ∈ F.charpoly.roots, ∃! β, β ∈ S ∧ IsIotaPure ι q β α := fun α hα ↦
    ⟨iotaWeight ι q α, ⟨Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hα),
      isIotaPure_iotaWeight fun h ↦ LinearMap.zero_notMem_aroots_charpoly hF Ω
        (by simpa [h] using hα)⟩, fun _ ⟨_, hβ⟩ ↦ hβ.iotaWeight_eq.symm⟩
  refine eq_top_iff.2 ?_
  calc ⊤ = LinearMap.ker (aeval F (∏ β ∈ S, rootsFactor (IsIotaPure ι q β) F.charpoly)) := by
        rw [prod_rootsFactor F.charpoly_monic hs hS, LinearMap.aeval_self_charpoly,
          LinearMap.ker_zero]
    _ = ⨆ β ∈ S, iotaWeightPart ι q β F := (Module.End.iSup_ker_aeval_eq_ker_aeval_prod F
        (Pairwise.set_pairwise (fun β γ h ↦ isCoprime_rootsFactor_of_disjoint
          (fun _ (hβ : IsIotaPure ι q β _) hγ ↦ h (hβ.unique hγ)) _ _) _)).symm
    _ ≤ ⨆ β, iotaWeightPart ι q β F := iSup₂_le_iSup _ _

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
  obtain ⟨B, hB, hc⟩ := exists_charpoly_eq_rootsFactor_mul (ι := ι) (q := q) (β := β) (F := G)
  exact Module.End.map_ker_aeval_le_ker_aeval_of_isCoprime hu
    (hB ▸ LinearMap.aeval_self_charpoly G) (hc F.charpoly)

/-- An `F`-stable subspace `U` such that every eigenvalue of `F` on `U` is `ι`-pure of weight `β`,
and on which the characteristic polynomial of `F` splits, lies in the `ι`-weight-`β` part of
`F`. -/
theorem le_iotaWeightPart {U : Submodule Ω V} (hU : U ≤ U.comap F)
    (hs : (F.restrict hU).charpoly.Splits)
    (h : ∀ α ∈ (F.restrict hU).charpoly.roots, IsIotaPure ι q β α) :
    U ≤ iotaWeightPart ι q β F := by
  have := U.subtype.map_iotaWeightPart_le (ι := ι) (q := q) (β := β) (F := F.restrict hU) (G := F)
    (by ext; simp)
  rwa [(iotaWeightPart_eq_top_iff hs).2 h, Submodule.map_top, Submodule.range_subtype] at this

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
