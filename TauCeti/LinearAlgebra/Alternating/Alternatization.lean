/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.GroupTheory.Perm.Basic

/-!
# Alternatization: reindexing, interior products and surjectivity on bases

Alternatizing a multilinear map commutes with reindexing its arguments along an equivalence
`e : ι ≃ ι'`: `(m.domDomCongr e).alternatization = m.alternatization.domDomCongr e`. The two
signed permutation sums are matched by conjugating permutations of `ι` by `e`, which preserves
their signs. This is how a wedge product defined by alternatizing over `Fin (k + l)` is compared
with `AlternatingMap.domCoprod`, which lives on `Fin k ⊕ Fin l`.

Inserting `x` as the first argument of the alternatization of `f` gives the alternatization of
`∑ i, (-1) ^ i • f.curryMid i x`, the signed sum of the insertions of `x` into each argument of `f`
(`MultilinearMap.curryLeft_alternatization`).

On a module with a finite basis, every alternating map is an alternatization
(`Module.Basis.exists_alternatization_eq`): ordering the basis, it is the alternatization of the
multilinear map that agrees with it on increasing families of basis vectors and vanishes on all
other families of basis vectors. This holds over every commutative semiring, so identities between
alternating maps that are compatible with pullbacks can be checked on alternatizations.
-/

public section

namespace MultilinearMap

variable {R M N ι ι' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Alternatization commutes with reindexing the arguments along an equivalence. -/
theorem alternatization_domDomCongr (e : ι ≃ ι') (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M)
    N) :
    (m.domDomCongr e).alternatization = m.alternatization.domDomCongr e := by
  ext v
  simp only [alternatization_apply, AlternatingMap.domDomCongr_apply, domDomCongr_apply]
  exact (Fintype.sum_equiv e.permCongr _ _ fun σ ↦ by
    simp [Equiv.Perm.sign_permCongr, Equiv.permCongr_apply]).symm

end MultilinearMap

section CommSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N]

open Equiv

/-- Inserting `x` as the first argument of an alternatization gives the alternatization of the
signed sum of the insertions of `x` into each argument. -/
theorem MultilinearMap.curryLeft_alternatization {n : ℕ} (f : (Fin (n + 1) → M) →ₘₗ[R] N)
    (x : M) :
    (alternatization f).curryLeft x =
      alternatization (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f.curryMid i x) := by
  ext w
  rw [AlternatingMap.curryLeft_apply_apply, alternatization_apply, alternatization_apply]
  simp only [domDomCongr_apply]
  have h := TauCeti.sum_sign_smul_cons_comp_eq_sum_insertNth (fun v ↦ f v) x w
  simp only [Function.comp_def] at h
  rw [show (Matrix.vecCons x w : Fin (n + 1) → M) = Fin.cons x w from rfl, h]
  simp only [_root_.sum_apply, _root_.smul_apply, curryMid_apply_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm]

open MultilinearMap in
/-- On a module with a finite basis, every alternating map is an alternatization. For a linear
order on the basis, the multilinear map `f` takes the value of `a` on increasing families of basis
vectors and vanishes on all other families of basis vectors. -/
theorem Module.Basis.exists_alternatization_eq {ι : Type*} [Finite ι] (b : Module.Basis ι R M)
    {k : ℕ} (a : M [⋀^Fin k]→ₗ[R] N) :
    ∃ f : (Fin k → M) →ₘₗ[R] N, alternatization f = a := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let : LinearOrder ι := LinearOrder.lift' e e.injective
  let c : (Fin k → ι) → (Fin k → M) →ₘₗ[R] N := fun s ↦
    (MultilinearMap.mkPiRing R (Fin k) (a fun j ↦ b (s j))).compLinearMap
      fun j ↦ b.coord (s j)
  have hc (s t : Fin k → ι) :
      c s (fun j ↦ b (t j)) = if t = s then a fun j ↦ b (s j) else 0 := by
    simp only [c, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.prod_boole]
    simp [funext_iff, eq_comm]
  refine ⟨∑ s ∈ Finset.univ.filter fun s : Fin k → ι ↦ StrictMono s, c s, ?_⟩
  refine b.ext_alternating fun v hv ↦ ?_
  rw [alternatization_apply]
  simp only [MultilinearMap.domDomCongr_apply, _root_.sum_apply, hc, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hperm (σ : Perm (Fin k)) : (a fun j ↦ b (v (σ j))) = Perm.sign σ • a fun j ↦ b (v j) :=
    a.map_perm (fun j ↦ b (v j)) σ
  -- Only the sorting permutation of `v` makes `v ∘ σ` increasing.
  rw [Finset.sum_eq_single (Tuple.sort v)]
  · have hs : StrictMono fun j ↦ v (Tuple.sort v j) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
    simp only [hs, ↓reduceIte, hperm, smul_smul, Int.units_mul_self, one_smul]
  · intro σ _ hσ
    have hns : ¬StrictMono fun j ↦ v (σ j) := by
      intro hmono
      apply hσ
      have h := Tuple.unique_monotone (f := v) hmono.monotone (Tuple.monotone_sort v)
      ext j
      exact congrArg Fin.val (hv (congrFun h j))
    simp only [hns, ↓reduceIte, smul_zero]
  · simp

end CommSemiring
