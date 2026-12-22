/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic
import TauCeti.FieldTheory.Separable.SimpleRoot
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
power of the monic associate of `f`. On `ker f(g)` the map `g` is multiplication by a root of `f` on a vector space of
some dimension `ℓ` over the field `k[X]/(f)` with `q ^ d` elements, where
`TauCeti.HallAlgebra.greenCuspidal_ofEnd_lsmul` computes `C_η`. When `V` is nonzero, this gives
Green's formula

`C_η(g) = -(∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α η(α)`, with `ℓ = dim_k ker f(g) / d`,

the sum running over the roots `α` of `f` in `K`, with multiplicity. When `g = s u` is the Jordan
decomposition of an automorphism, with `f(s) = 0`, the kernel of `f(g)` is the fixed space of the
unipotent part `u` (`Polynomial.Separable.ker_aeval_mul_eq_ker_sub_one`), and `ℓ` is the number of
Jordan blocks of `u` in the centraliser `GL_{n/d}(𝔽_{q ^ d})` of `s`, where `n = dim_k V`.

For Green's cuspidal function `τ_P = TauCeti.HallAlgebra.greenTau T P` of an irreducible `P` of
degree `n` with a root `x ∈ K`, and `θ = T.thetaChar (q ^ n - 1) x`, this gives the values of `τ_P`
on `GL_n(k)`: `τ_P(s u) = (-1) ^ (n - 1) (∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α θ(α)` whenever the
semisimple part `s` is annihilated by an irreducible `f` of degree `d`. At the other classes `τ_P`
vanishes, being cuspidal (`TauCeti.HallAlgebra.IsCuspidal.exists_charpoly_eq_pow`). The roots `α`
of `f` in `K` are the `z ^ (q ^ j)`, `j < d`, for any one root `z`
(`TauCeti.FiniteField.aroots_eq_map_pow_card_pow`).

## Main results

* `TauCeti.HallAlgebra.greenCuspidal_ofEnd_invtRestrict_of_ker_le`: if `f(g)` is nilpotent, then
  `C_η(g) = C_η(g|_U)` for every `g`-invariant subspace `U` containing `ker f(g)`.
* `TauCeti.HallAlgebra.greenCuspidal_ofEnd_of_isNilpotent`: Green's formula for `C_η(g)` when
  `f(g)` is nilpotent for an irreducible `f`.
* `TauCeti.HallAlgebra.greenTau_ofEnd_of_isNilpotent`: the same formula for `τ_P`.
* `TauCeti.HallAlgebra.greenTau_ofEnd_mul`: the value of `τ_P` at `s u`, for `s` invertible and
  annihilated by an irreducible polynomial and `u` unipotent commuting with `s`, through the fixed
  space of `u`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. 103 (1976), 103–161, for these values as those of `(-1) ^ (n - 1) R_T^G(θ)` for the Coxeter
  torus `T`.
* The `AEval'`/`AdjoinRoot` construction in `greenCuspidal_ofEnd_of_aeval_eq_zero` adapts that of
  `Module.End.exists_conj_lmul_eq_of_aeval_eq_zero`, itself from grh-lean's
  `New.exists_conj_mulLeft_eq`.
-/

public section

open Module Polynomial TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {V : Type*} [AddCommGroup V] [Module k V]
  [Module.Finite k V] (K : Type*) [Field K] [Algebra k K] (η : K → ℂ)

/-- If `f(g)` is nilpotent, Green's cuspidal function `C_η` takes the same value at `g` and at the
restriction of `g` to any invariant subspace `U` containing the kernel of `f(g)`: the invariant
subspaces on which `g` is semisimple, the only ones that contribute to `C_η(g)`, lie in `U`. -/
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
`ℓ = dim_k V / d`. Here `g` is multiplication by a root of `f` on a vector space over `k[X]/(f)`. -/
private theorem greenCuspidal_ofEnd_of_aeval_eq_zero [Nontrivial V] {g : End k V} {f : k[X]}
    (hf : Irreducible f) (hg : aeval g f = 0) :
    greenCuspidal K η (ofEnd g) =
      -(∏ i ∈ Finset.Ico 1 (finrank k V / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i))) * ((f.aroots K).map η).sum := by
  -- Make `V` a vector space over `F = k[X]/(f)`, on which `g` is multiplication by the root
  -- (adapting `Module.End.exists_conj_lmul_eq_of_aeval_eq_zero`).
  let V' : Type _ := AEval' g
  let e₀ : V ≃ₗ[k] V' := AEval'.of g
  have : Fact (Irreducible f) := ⟨hf⟩
  have htor : IsTorsionBy k[X] V' f := LinearMap.congr_fun hg
  let _ : Module (AdjoinRoot f) V' := htor.module
  have : IsScalarTower k (AdjoinRoot f) V' := IsTorsionBySet.isScalarTower _
  have : Module.Finite k V' := Module.Finite.equiv e₀
  have : Module.Finite k (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : Module.Finite (AdjoinRoot f) V' := .of_restrictScalars_finite k _ _
  have hclass : ofEnd g = ofEnd (Algebra.lsmul k k V' (AdjoinRoot.root f)) :=
    ofEnd_eq_of_apply_eq e₀ fun w ↦ by
      -- `root f • v = X • v`, the action of `F` being induced by that of `k[X]`.
      rw [Algebra.lsmul_apply, ← AdjoinRoot.mk_X]
      exact ((htor.mk_smul X (e₀ w)).trans (AEval'.X_smul_of g w)).symm
  rw [hclass, greenCuspidal_ofEnd_lsmul (K := K) AdjoinRoot.adjoinRoot_eq_top η,
    AdjoinRoot.minpoly_root hf.ne_zero, mul_comm f, aroots_C_mul _ (inv_ne_zero
      (leadingCoeff_ne_zero.2 hf.ne_zero))]
  -- Compare the dimensions over `F` and over `k`, and the cardinality of `F`.
  have hdeg : finrank k (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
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
theorem greenCuspidal_ofEnd_of_isNilpotent [Nontrivial V] {g : End k V} {f : k[X]}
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

/-- Green's formula for `τ_P`. Let `P` be irreducible with a root `x ∈ K`, of degree `n = dim_k V`,
let `f` be irreducible of degree `d`, and let `g` be an endomorphism of `V` with `f(g)` nilpotent.
Then `τ_P(g) = (-1) ^ (n - 1) (∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α θ(α)`, where
`θ = T.thetaChar (q ^ n - 1) x`, `ℓ = dim_k ker f(g) / d` and `α` runs over the roots of `f` in
`K`, with multiplicity. -/
theorem greenTau_ofEnd_of_isNilpotent (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) (hV : finrank k V = P.natDegree) {g : End k V} {f : k[X]}
    (hf : Irreducible f) (hg : IsNilpotent (aeval g f)) :
    greenTau T P (ofEnd g) = (-1) ^ (P.natDegree - 1) *
      (∏ i ∈ Finset.Ico 1 (finrank k (LinearMap.ker (aeval g f)) / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i))) *
        ((f.aroots K).map (T.thetaChar (Nat.card k ^ P.natDegree - 1) x)).sum := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hV ▸ hP.natDegree_pos)
  have hdim : (ofEnd g).dim = P.natDegree := by rw [dim_ofEnd, hV]
  rw [greenTau_eq T hP hx, smul_apply, rankPart_apply, ite_eq_left_iff.2 fun h ↦ (h hdim).elim,
    greenCuspidal_ofEnd_of_isNilpotent K _ hf hg]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hP.natDegree_pos.ne'
  rw [hn, Nat.add_sub_cancel, pow_succ]
  ring

/-- **The values of Green's cuspidal function `τ_P`.** Let `P` be irreducible with a root `x ∈ K`, of
degree `n = dim_k V`, and `θ = T.thetaChar (q ^ n - 1) x`. Let `s` be an automorphism annihilated by
an irreducible `f` of degree `d`, and `u` a unipotent endomorphism commuting with `s`. Then
`τ_P(s u) = (-1) ^ (n - 1) (∏_{1 ≤ i < ℓ} (1 - q ^ (d i))) ∑_α θ(α)`, where
`ℓ = dim_k ker (u - 1) / d` is the number of Jordan blocks of `u` over `k[X]/(f)` and `α` runs
over the roots of `f` in `K`. -/
theorem greenTau_ofEnd_mul (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) (hV : finrank k V = P.natDegree) {f : k[X]} (hf : Irreducible f)
    {s u : End k V} (hsu : Commute s u) (hs : IsUnit s) (hfs : aeval s f = 0)
    (hu : IsNilpotent (u - 1)) :
    greenTau T P (ofEnd (s * u)) = (-1) ^ (P.natDegree - 1) *
      (∏ i ∈ Finset.Ico 1 (finrank k (LinearMap.ker (u - 1)) / f.natDegree),
          (1 - (Nat.card k : ℂ) ^ (f.natDegree * i))) *
        ((f.aroots K).map (T.thetaChar (Nat.card k ^ P.natDegree - 1) x)).sum := by
  have hsep : f.Separable := PerfectField.separable_of_irreducible hf
  rw [greenTau_ofEnd_of_isNilpotent K T hP hx hV hf (isNilpotent_aeval_mul hsu hfs hu),
    hsep.ker_aeval_mul_eq_ker_sub_one hsu hs hfs hu]

end TauCeti.HallAlgebra
