/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.Algebra.Polynomial.Module.Torsion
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
* `TauCeti.HallAlgebra.greenCuspidal_ofEnd_of_linearEquiv_quotient`: if the `k[X]`-module of `g` is
  `k[X] ⧸ (f ^ e)` for an irreducible `f`, then `C_η(g) = -∑_α η(α)`.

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
  -- `C_η = (β_η · μ) ∗ 𝟙`, so `C_η(g|_U)` is the part of the sum `C_η(g)` over the invariant
  -- subspaces of `g` inside `U`.
  rw [greenCuspidal_eq_mul_constOne K η (F := fun c ↦ eigenvalueSum K η c * moebius c) fun _ ↦ rfl,
    mul_ofEnd_invtRestrict _ _ g ⟨U, hU⟩, mul_ofEnd_eq_sum]
  simp only [constOne_apply, mul_one]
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
      Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, hcard]
    simpa only [Finset.card_range, neg_sub, pow_mul, Nat.add_comm 1] using
      (Finset.prod_neg (s := Finset.range n)
        fun i ↦ ((Nat.card k : ℂ) ^ f.natDegree) ^ (i + 1) - 1).symm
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

/-- **Green's formula at an indecomposable class.** If the `k[X]`-module defined by `g` is
`k[X] ⧸ (f ^ e)` for an irreducible `f` and `e ≠ 0`, then `C_η(g) = -∑_α η(α)`, the sum over the
roots `α` of `f` in `K`, with multiplicity. -/
theorem greenCuspidal_ofEnd_of_linearEquiv_quotient {g : End k V} {f : k[X]} (hf : Irreducible f)
    {e : ℕ} (he : e ≠ 0) (φ : AEval' g ≃ₗ[k[X]] k[X] ⧸ Ideal.span {f ^ e}) :
    greenCuspidal K η (ofEnd g) = -((f.aroots K).map η).sum := by
  classical
  have hker : finrank k (LinearMap.ker (aeval g f)) = f.natDegree := by
    rw [Module.End.finrank_ker_aeval_eq_finrank_torsionBy φ,
      finrank_torsionBy_quotient_span_singleton (pow_ne_zero e hf.ne_zero)]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd
      (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.dvd_gcd (dvd_pow_self f he) dvd_rfl)))
  have hnil : IsNilpotent (aeval g f) := by
    refine ⟨e, LinearMap.ext fun v ↦ (AEval'.of g).injective (φ.injective ?_)⟩
    rw [← map_pow, ← Module.End.smul_def, AEval.of_aeval_smul, map_smul, LinearMap.zero_apply,
      map_zero, map_zero]
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ (AEval'.of g v))
    rw [← hq, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Nontrivial V := by
    have : Nontrivial (LinearMap.ker (aeval g f)) :=
      nontrivial_of_finrank_pos (R := k) (hker ▸ hf.natDegree_pos)
    exact (Submodule.subtype_injective (LinearMap.ker (aeval g f))).nontrivial
  rw [greenCuspidal_ofEnd_of_isNilpotent_aeval K η hf hnil, hker, Nat.div_self hf.natDegree_pos]
  simp

end TauCeti.HallAlgebra
