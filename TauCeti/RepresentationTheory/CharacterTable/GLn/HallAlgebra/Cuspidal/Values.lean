/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import TauCeti.LinearAlgebra.End.AdjoinRoot
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.Nilpotent.Basic
import TauCeti.LinearAlgebra.Lagrange

/-!
# Values of Green's cuspidal functions at primary classes

Let `k` be a finite field with `q` elements, `K ⊇ k` a field and `η : K → ℂ`. At the class of an
endomorphism `g`, Green's cuspidal function `C_η = TauCeti.HallAlgebra.greenCuspidal K η` is the sum
of `β_η(g|_W) μ(g|_W)` over the `g`-invariant subspaces `W`, and `μ(g|_W) = 0` unless `g|_W` is
semisimple. If `f(g)` is nilpotent for a polynomial `f`, every invariant subspace on which `g` is
semisimple lies in the kernel of `f(g)`, so `C_η(g) = C_η(g|_{ker f(g)})`.

Let `f` be irreducible of degree `d`, so that `g` is *primary*: its characteristic polynomial is a
power of the monic associate of `f`. On `ker f(g)` the map `g` is multiplication by a root of `f`
on a vector space of some dimension `ℓ` over the field `k[X]/(f)` with `q ^ d` elements, where
`TauCeti.HallAlgebra.greenCuspidal_ofEnd_lsmul` computes `C_η`. When `V` is nonzero, this gives
Green's formula

`C_η(g) = -(∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α η(α)`, with `ℓ = dim_k ker f(g) / d`,

the sum running over the roots `α` of `f` in `K`, with multiplicity. The values of Green's cuspidal
functions `τ_P` that follow from it are in
`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Values`.

## Main results

* `TauCeti.HallAlgebra.greenCuspidal_ofEnd_invtRestrict_of_ker_le`: if `f(g)` is nilpotent, then
  `C_η(g) = C_η(g|_U)` for every `g`-invariant subspace `U` containing `ker f(g)`.
* `TauCeti.HallAlgebra.greenCuspidal_ofEnd_of_isNilpotent_aeval`: Green's formula for `C_η(g)` when
  `f(g)` is nilpotent for an irreducible `f`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* The `AEval'`/`AdjoinRoot` construction in `greenCuspidal_ofEnd_of_aeval_eq_zero`
  (`Module.AEval'.adjoinRootModule`) is that of `Module.End.exists_conj_lmul_eq_of_aeval_eq_zero`,
  itself from grh-lean's `New.exists_conj_mulLeft_eq`.
-/

public section

open Module Polynomial TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {V : Type*} [AddCommGroup V] [Module k V]
  [Module.Finite k V] (K : Type*) [Field K] [Algebra k K] (η : K → ℂ)

/-- If `f(g)` is nilpotent, Green's cuspidal function `C_η` takes the same value at `g` and at the
restriction of `g` to any invariant subspace `U` containing the kernel of `f(g)`. -/
theorem greenCuspidal_ofEnd_invtRestrict_of_ker_le {g : End k V} {f : k[X]}
    (hf : IsNilpotent (aeval g f)) {U : Submodule k V} (hU : U ∈ g.invtSubmodule)
    (hker : LinearMap.ker (aeval g f) ≤ U) :
    greenCuspidal K η (ofEnd (g.invtRestrict hU)) = greenCuspidal K η (ofEnd g) := by
  classical
  have := Fintype.ofFinite g.invtSubmodule
  have := Fintype.ofFinite (g.invtRestrict hU).invtSubmodule
  rw [greenCuspidal_ofEnd, greenCuspidal_ofEnd, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  -- The invariant subspaces of `g|_U` are the invariant subspaces of `g` inside `U`.
  rw [← Finset.filter_true_of_mem (s := Finset.univ)
      (p := fun W ↦ LinearMap.ker U.subtype ≤ W.val) (by simp),
    LinearMap.sum_invtSubmodule_comap U.subtype (g.coe_invtRestrict_apply hU)]
  simp only [Submodule.range_subtype]
  rw [Finset.sum_congr rfl fun W hW ↦ by
    rw [ofEnd_invtRestrict_comap _ (g.coe_invtRestrict_apply hU) U.injective_subtype W.prop
      (by simpa using (Finset.mem_filter.1 hW).2)]]
  refine Finset.sum_filter_of_ne fun W _ hW ↦ le_trans ?_ hker
  -- A nonzero term has `μ(g|_W) ≠ 0`, so `g|_W` is semisimple, and then `f(g|_W)` is both
  -- semisimple and nilpotent, hence zero.
  have hs := Module.End.isSemisimple_of_moebius_ne_zero _ (right_ne_zero_of_mul hW)
  have hmaps := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g).1 W.prop
  rw [Module.End.invtRestrict_def] at hs
  have hnil : IsNilpotent (aeval (g.restrict hmaps) f) :=
    Module.End.isNilpotent_of_comp_eq_comp W.val.injective_subtype
      (LinearMap.ext fun x ↦ Module.End.coe_aeval_restrict_apply g hmaps f x) hf
  exact (Module.End.aeval_restrict_eq_zero_iff g hmaps f).1
    (Module.End.eq_zero_of_isNilpotent_isSemisimple hnil (hs.aeval f))

/-- Green's formula at a semisimple primary class: if `f` is irreducible of degree `d` and
`f(g) = 0` on a nonzero space, then `C_η(g) = -(∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α η(α)` with
`ℓ = dim_k V / d`. -/
private theorem greenCuspidal_ofEnd_of_aeval_eq_zero [Nontrivial V] {g : End k V} {f : k[X]}
    (hf : Irreducible f) (hg : aeval g f = 0) :
    greenCuspidal K η (ofEnd g) =
      -(∏ i ∈ Finset.Ico 1 (finrank k V / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i))) * ((f.aroots K).map η).sum := by
  -- Make `V` a vector space over `F = k[X]/(f)`, on which `g` is multiplication by the root
  -- (as in `Module.End.exists_conj_lmul_eq_of_aeval_eq_zero`).
  let V' : Type _ := AEval' g
  let e₀ : V ≃ₗ[k] V' := AEval'.of g
  have : Fact (Irreducible f) := ⟨hf⟩
  let _ : Module (AdjoinRoot f) V' := AEval'.adjoinRootModule hg
  have : IsScalarTower k (AdjoinRoot f) V' := AEval'.isScalarTower_adjoinRoot hg
  have : Module.Finite k V' := Module.Finite.equiv e₀
  have : Module.Finite k (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : Module.Finite (AdjoinRoot f) V' := .of_restrictScalars_finite k _ _
  have hclass : ofEnd g = ofEnd (Algebra.lsmul k k V' (AdjoinRoot.root f)) :=
    ofEnd_eq_of_apply_eq e₀ fun w ↦ by
      rw [Algebra.lsmul_apply]
      exact (AEval'.root_smul_of hg w).symm
  rw [hclass, greenCuspidal_ofEnd_lsmul (K := K) AdjoinRoot.adjoinRoot_eq_top η,
    AdjoinRoot.minpoly_root hf.ne_zero, mul_comm f, aroots_C_mul _ (inv_ne_zero
      (leadingCoeff_ne_zero.2 hf.ne_zero))]
  -- Compare the dimensions over `F` and over `k`, and the cardinality of `F`.
  -- `AdjoinRoot f` is `k[X] ⧸ (f)`, so Mathlib's dimension formula for such a quotient applies.
  have hdeg : finrank k (AdjoinRoot f) = f.natDegree := finrank_quotient_span_eq_natDegree
  have hdim : finrank (AdjoinRoot f) V' = finrank k V / f.natDegree := by
    rw [e₀.finrank_eq, ← hdeg,
      Module.finrank_div_finrank_cancel_left_of_nontrivial k (AdjoinRoot f) V']
  have hcard : (Nat.card (AdjoinRoot f) : ℂ) = (Nat.card k : ℂ) ^ f.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := k), hdeg, Nat.cast_pow]
  have hpos : finrank (AdjoinRoot f) V' ≠ 0 := by
    have : Nontrivial V' := e₀.symm.nontrivial
    exact Module.finrank_pos.ne'
  -- `N'(1) = ∏_{1 ≤ i < ℓ} (1 - Q ^ i)` for `N = ∏_{0 ≤ i < ℓ} (X - Q ^ i)`, `Q = q ^ d`, `ℓ ≥ 1`.
  have hprod : (Lagrange.nodal (Finset.range (finrank (AdjoinRoot f) V'))
      fun i ↦ (Nat.card (AdjoinRoot f) : ℂ) ^ i).derivative.eval 1 =
        ∏ i ∈ Finset.Ico 1 (finrank k V / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i)) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hpos
    rw [← hdim, hn, Lagrange.eval_derivative_nodal_range_pow_at_one,
      Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, hcard,
      show ((-1 : ℂ) ^ n) = ∏ _i ∈ Finset.range n, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_mul]; ring
  rw [hprod, mul_comm]

/-- **Green's formula for the values of a cuspidal function.** Let `f` be irreducible of degree
`d` and `g` an endomorphism of a nonzero space with `f(g)` nilpotent, so that the characteristic
polynomial of `g` is a power of the monic associate of `f`. Then
`C_η(g) = -(∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α η(α)`, where `ℓ = dim_k ker f(g) / d` and `α` runs
over the roots of `f` in `K`, with multiplicity. -/
theorem greenCuspidal_ofEnd_of_isNilpotent_aeval [Nontrivial V] {g : End k V} {f : k[X]}
    (hf : Irreducible f) (hg : IsNilpotent (aeval g f)) :
    greenCuspidal K η (ofEnd g) =
      -(∏ i ∈ Finset.Ico 1 (finrank k (LinearMap.ker (aeval g f)) / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i))) * ((f.aroots K).map η).sum := by
  set U := LinearMap.ker (aeval g f)
  have hU : U ∈ g.invtSubmodule :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g).2 (Module.End.mapsTo_ker_aeval g f)
  -- `f(g)` is nilpotent on a nonzero space, so its kernel is nonzero.
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 fun h ↦
    hg.not_isUnit ((LinearMap.isUnit_iff_ker_eq_bot _).2 h)
  rw [← greenCuspidal_ofEnd_invtRestrict_of_ker_le K η hg hU le_rfl,
    greenCuspidal_ofEnd_of_aeval_eq_zero K η hf
      (by rw [Module.End.invtRestrict_def]; exact Module.End.aeval_restrict_ker_aeval g f)]

end TauCeti.HallAlgebra
