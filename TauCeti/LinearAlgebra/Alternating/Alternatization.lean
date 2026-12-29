/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Multilinear.DFinsupp
import TauCeti.GroupTheory.Perm.Basic

/-!
# Alternatization: reindexing, interior products and surjectivity on projective modules

Alternatizing a multilinear map commutes with reindexing its arguments along an equivalence
`e : ι ≃ ι'`: `(m.domDomCongr e).alternatization = m.alternatization.domDomCongr e`. This is how
a wedge product defined by alternatizing over `Fin (k + l)` is compared with
`AlternatingMap.domCoprod`, which lives on `Fin k ⊕ Fin l`.

Inserting `x` as the first argument of the alternatization of `f` gives the alternatization of
`∑ i, (-1) ^ i • f.curryMid i x`, the signed sum of the insertions of `x` into each argument of `f`
(`MultilinearMap.curryLeft_alternatization`).

On a projective module over any semiring, every alternating map is the alternatization of some
multilinear map (`MultilinearMap.alternatization_surjective`). Thus identities between alternating
maps that are compatible with pullbacks can be reduced to the case of alternatizations via a
presentation by a free module.
-/

public section

namespace MultilinearMap

section Semiring

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι]

/-- Alternatization commutes with reindexing the arguments along an equivalence. -/
@[simp]
theorem alternatization_domDomCongr {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (m : (ι → M) →ₘₗ[R] N) :
    (m.domDomCongr e).alternatization = m.alternatization.domDomCongr e := by
  ext v
  simp only [alternatization_apply, AlternatingMap.domDomCongr_apply, domDomCongr_apply]
  exact (Fintype.sum_equiv e.permCongr _ _ fun σ ↦ by
    simp [Equiv.Perm.sign_permCongr, Equiv.permCongr_apply]).symm

/-- On a projective module, every alternating map is the alternatization of some multilinear
map. -/
theorem alternatization_surjective [Module.Projective R M] :
    Function.Surjective (alternatization : ((ι → M) →ₘₗ[R] N) →+ M [⋀^ι]→ₗ[R] N) := by
  classical
  intro a
  let e := Fintype.equivFin ι
  obtain ⟨s, hs⟩ := ‹Module.Projective R M›
  let p := Finsupp.linearCombination R (id : M → M) ∘ₗ (finsuppLequivDFinsupp R).symm.toLinearMap
  let s' := (finsuppLequivDFinsupp R).toLinearMap ∘ₗ s
  have hps (x : M) : p (s' x) = x := by simpa [p, s'] using hs x
  let a' := (a.domDomCongr e).compLinearMap p
  -- Order `M` and keep the part of `a'` supported on strictly increasing tuples of generators.
  let : LinearOrder M := linearOrderOfSTO WellOrderingRel
  let g (q : Fin (Fintype.card ι) → M) : (Fin (Fintype.card ι) → R) →ₘₗ[R] N :=
    if StrictMono q then
      a'.toMultilinearMap.compLinearMap fun j ↦ DFinsupp.lsingle (R := R) (M := fun _ : M ↦ R) (q j)
    else 0
  let f' : (Fin (Fintype.card ι) → Π₀ _ : M, R) →ₘₗ[R] N :=
    (DFinsupp.lsum ℕ fun _ ↦ (LinearMap.id : N →ₗ[R] N)).compMultilinearMap (dfinsuppFamily g)
  have hf' : alternatization f' = a' := by
    refine AlternatingMap.coe_multilinearMap_injective <| dfinsupp_ext fun q ↦ ?_
    ext r
    simp only [AlternatingMap.coe_multilinearMap, compLinearMap_apply, DFinsupp.lsingle_apply,
      alternatization_apply, domDomCongr_apply, f', g, LinearMap.compMultilinearMap_apply,
      dfinsuppFamily_single, DFinsupp.lsum_single, LinearMap.id_apply]
    by_cases hq : Function.Injective q
    · rw [Finset.sum_eq_single (Tuple.sort q)]
      · have hs : StrictMono (fun j ↦ q (Tuple.sort q j)) :=
          (Tuple.monotone_sort q).strictMono_of_injective (hq.comp (Tuple.sort q).injective)
        have hperm := a'.map_perm (fun j ↦ DFinsupp.single (q j) (r j)) (Tuple.sort q)
        simpa [hs, Function.comp_def, smul_smul] using
          congr(Equiv.Perm.sign (Tuple.sort q) • $hperm)
      · intro σ _ hσ
        have hns : ¬StrictMono (fun j ↦ q (σ j)) := fun hmono ↦ hσ <| Equiv.ext fun j ↦
          hq (congrFun (Tuple.unique_monotone (f := q) hmono.monotone (Tuple.monotone_sort q)) j)
        simp [hns]
      · simp
    · have hns (σ : Equiv.Perm (Fin (Fintype.card ι))) : ¬StrictMono (fun j ↦ q (σ j)) :=
        fun hmono ↦ hq <| by simpa [Function.comp_def] using hmono.injective.comp σ.symm.injective
      obtain ⟨i, j, hqij, hij⟩ : ∃ i j, q i = q j ∧ i ≠ j := by simpa [Function.Injective] using hq
      set v : Fin (Fintype.card ι) → Π₀ _ : M, R := fun l ↦ DFinsupp.single (q l) (r l)
      have hv (l) : v l = r l • DFinsupp.single (q l) (1 : R) := by
        simp [v, ← DFinsupp.single_smul]
      simp only [hns, ↓reduceIte, zero_apply, smul_zero, Finset.sum_const_zero]
      exact Eq.symm <| by
        rw [← Function.update_eq_self j v, hv j, a'.map_update_smul,
          ← Function.update_eq_self i (Function.update v j _), Function.update_of_ne hij, hv i,
          hqij, a'.map_update_smul, a'.map_update_update _ hij.symm, smul_zero, smul_zero]
  refine ⟨(f'.compLinearMap fun _ ↦ s').domDomCongr e.symm, ?_⟩
  ext v
  simpa [alternatization_apply, a', Function.comp_def, hps] using congr($hf' (s' ∘ v ∘ e.symm))

end Semiring

section CommSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- Inserting `x` as the first argument of an alternatization gives the alternatization of the
signed sum of the insertions of `x` into each argument. -/
theorem curryLeft_alternatization {n : ℕ} (f : (Fin (n + 1) → M) →ₘₗ[R] N) (x : M) :
    (alternatization f).curryLeft x =
      alternatization (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f.curryMid i x) := by
  ext w
  rw [AlternatingMap.curryLeft_apply_apply, alternatization_apply, alternatization_apply]
  simp only [domDomCongr_apply]
  have h := TauCeti.sum_sign_smul_cons_comp_eq_sum_insertNth (fun v ↦ f v) x w
  simp only [Function.comp_def] at h
  rw [Matrix.vecCons, h]
  simp only [_root_.sum_apply, _root_.smul_apply, curryMid_apply_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

end CommSemiring

end MultilinearMap
