/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Polynomial.Monic.Divisors
import Mathlib.Data.FunLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.LinearAlgebra.Charpoly.Extension
import TauCeti.LinearAlgebra.End.AdjoinRoot
import TauCeti.LinearAlgebra.LinearMap.InjectionCount
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.AdjoinRoot.Charpoly
import TauCeti.SetTheory.Cardinal.Finite

/-!
# A recursion for the number of matrices with a given characteristic polynomial

Let `K` be a field with `q` elements and let `A(r)`, for a monic polynomial `r` of degree `k`, be
the number of `k × k` matrices over `K` with characteristic polynomial `r`, divided by `|GL_k(K)|`.
This file proves `q ^ deg p * A(p) = ∑_{r ∣ p} A(r)`, the sum over the monic divisors of `p`.

The left side is the number of pairs `(g, v)` of an endomorphism `g` of `K ^ deg p` with
characteristic polynomial `p` and a vector `v`, divided by `|GL_{deg p}(K)|`. Group the pairs by
the monic generator `m` of the annihilator of `v` in `K[X]`, acting through `g`. The pair gives an
injective map `K[X]/(m) → K ^ deg p` that intertwines multiplication by `X` with `g`, so `g` extends
a fixed endomorphism with characteristic polynomial `m`. In a basis adapted to the image, `g` is
block triangular, with an arbitrary off-diagonal block and a diagonal block with characteristic
polynomial `p / m`. The number of pairs with a given `m`, divided by `|GL_{deg p}(K)|`, is
`A(p / m)`.

`TauCeti.LinearAlgebra.Matrix.Charpoly.Card` solves the recursion.

## Main results

* `Function.Injective.natCard_comp_eq_and_charpoly_eq`: the number of extensions of an endomorphism
  along an injective map with prescribed characteristic polynomial.
* `TauCeti.natCard_charpoly_eq_natCard_matrix`: endomorphisms of a free module of rank `n` and
  `n × n` matrices with a given characteristic polynomial are equally many.
* `Polynomial.Monic.natCard_pow_mul_natCard_charpoly_div_natCard_GL`: the recursion.
-/

public section

open Module Polynomial

namespace TauCeti

section Extension

variable {K W C V : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup C] [Module K C]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [FiniteDimensional K W]
  [FiniteDimensional K C]

/-- **Extensions of an endomorphism with prescribed characteristic polynomial.** Over a field with
`q` elements, let `φ : W → V` be injective, `a` an endomorphism of `W` and `r` a polynomial. The
endomorphisms of `V` that extend `a` along `φ` and have characteristic polynomial `χ_a r` number
`q ^ (dim W * dim C)` times the endomorphisms of `C` with characteristic polynomial `r`, where `C`
has dimension `dim V - dim W`. -/
theorem _root_.Function.Injective.natCard_comp_eq_and_charpoly_eq {φ : W →ₗ[K] V}
    (hφ : Function.Injective φ) (a : Module.End K W) (r : K[X])
    (hC : finrank K W + finrank K C = finrank K V) :
    Nat.card {g : Module.End K V // g ∘ₗ φ = φ ∘ₗ a ∧ g.charpoly = a.charpoly * r} =
      Nat.card K ^ (finrank K W * finrank K C) *
        Nat.card {h : Module.End K C // h.charpoly = r} := by
  obtain ⟨U, hU⟩ := (LinearMap.range φ).exists_isCompl
  have hUC : finrank K C = finrank K U := by
    have h := Submodule.finrank_add_eq_of_isCompl hU
    rw [LinearMap.finrank_range_of_inj hφ] at h
    omega
  let e : (W × C) ≃ₗ[K] V := ((LinearEquiv.ofInjective φ hφ).prodCongr
    (LinearEquiv.ofFinrankEq C U hUC)).trans (Submodule.prodEquivOfIsCompl _ _ hU)
  have hφe : φ = e.toLinearMap ∘ₗ LinearMap.inl K W C := by ext; simp [e]
  have ha : a.charpoly ≠ 0 := a.charpoly_monic.ne_zero
  calc
    _ = Nat.card {b : (C →ₗ[K] W) × Module.End K C // b.2.charpoly = r} := by
      rw [hφe]
      refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
        ((e.endExtensionEquiv a).subtypeEquiv fun b ↦ ?_).symm)
      rw [e.charpoly_endExtensionEquiv, mul_right_inj' ha]
    _ = Nat.card ((C →ₗ[K] W) × {h : Module.End K C // h.charpoly = r}) :=
      Nat.card_congr ((Equiv.subtypeProdEquivSigmaSubtype
        fun _ (h : Module.End K C) ↦ h.charpoly = r).trans (Equiv.sigmaEquivProd _ _))
    _ = _ := by
      rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K), finrank_linearMap,
        mul_comm (finrank K C)]

end Extension

section CyclicVector

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The triples `(m, φ, g)`, with `m` a monic divisor of `p`, `φ : K[X]/(m) → V` an injective linear
map and `g` an endomorphism of `V` with characteristic polynomial `p` that extends multiplication by
the root along `φ`, correspond to the pairs `(g, v)`, by `v = φ(1)`. -/
private theorem natCard_charpoly_eq_prod [FiniteDimensional K V] [Finite K] {p : K[X]}
    (hp : p.Monic) :
    Nat.card ({g : Module.End K V // g.charpoly = p} × V) =
      ∑ m ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset,
        Nat.card (Σ φ : {φ : AdjoinRoot m →ₗ[K] V // Function.Injective φ},
          {g : Module.End K V // g ∘ₗ φ.val =
            φ.val ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m) ∧ g.charpoly = p}) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (Module.End K V) := FunLike.finite _
  have hfin (m : (finite_setOf_monic_dvd hp.ne_zero).toFinset) :
      Finite (AdjoinRoot m.val →ₗ[K] V) := by
    have := ((Set.Finite.mem_toFinset _).mp m.property).1.finite_adjoinRoot
    have : Finite (AdjoinRoot m.val) := Module.finite_of_finite K
    exact FunLike.finite _
  rw [← Finset.sum_coe_sort, ← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x ↦ (⟨x.2.2.val, x.2.2.property.2⟩, x.2.1.val 1)) ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨m, hm⟩, ⟨φ, hφ⟩, g, hg, hgp⟩ ⟨⟨m', hm'⟩, ⟨φ', hφ'⟩, g', hg', hgp'⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, h1⟩ := h
    have hdvd (f : K[X]) : m ∣ f ↔ m' ∣ f := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero, ← map_eq_zero_iff φ hφ,
        ← map_eq_zero_iff φ' hφ', apply_mk_eq_aeval_apply hg, apply_mk_eq_aeval_apply hg', h1]
    obtain rfl : m = m' := eq_of_monic_of_associated ((Set.Finite.mem_toFinset _).mp hm).1
      ((Set.Finite.mem_toFinset _).mp hm').1
      (associated_of_dvd_dvd ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl))
    obtain rfl : φ = φ' := by
      ext x
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [apply_mk_eq_aeval_apply hg, apply_mk_eq_aeval_apply hg', h1]
    rfl
  · rintro ⟨⟨g, hg⟩, v⟩
    obtain ⟨m, hm, hmv⟩ := g.exists_monic_aeval_apply_eq_zero_iff v
    obtain ⟨φ, hinj, hφ, hφ1⟩ := exists_linearMap_adjoinRoot hmv
    have hdvd : m ∣ p := by
      rw [← hmv, ← hg, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    exact ⟨⟨⟨m, (Set.Finite.mem_toFinset _).mpr ⟨hm, hdvd⟩⟩, ⟨φ, hinj⟩, g, hφ, hg⟩,
      Prod.ext rfl hφ1⟩

end CyclicVector

/-- The endomorphisms of an `n`-dimensional space with a given characteristic polynomial are as many
as the `n × n` matrices with that characteristic polynomial. -/
theorem natCard_charpoly_eq_natCard_matrix {R M : Type*} [CommRing R]
    [Nontrivial R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {n : ℕ}
    (hn : finrank R M = n) (p : R[X]) :
    Nat.card {g : Module.End R M // g.charpoly = p} =
      Nat.card {A : Matrix (Fin n) (Fin n) R // A.charpoly = p} := by
  let b := finBasisOfFinrankEq R M hn
  exact Nat.card_congr ((LinearMap.toMatrix b b).toEquiv.subtypeEquiv fun g ↦ by
    rw [LinearEquiv.coe_toEquiv, LinearMap.charpoly_toMatrix])

section Recursion

variable {K : Type*} [Field K] [Finite K]

/-- The matrices of characteristic polynomial `m r`, together with a vector whose annihilator is
generated by `m`. -/
private theorem natCard_sigma_injective {m r : K[X]} (hm : m.Monic) (hr : r.Monic) :
    Nat.card (Σ φ : {φ : AdjoinRoot m →ₗ[K] (Fin (m * r).natDegree → K) // Function.Injective φ},
      {g : Module.End K (Fin (m * r).natDegree → K) // g ∘ₗ φ.val =
        φ.val ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m) ∧ g.charpoly = m * r}) *
        Nat.card (GL (Fin r.natDegree) K) =
      Nat.card (GL (Fin (m * r).natDegree) K) *
        Nat.card {A : Matrix (Fin r.natDegree) (Fin r.natDegree) K // A.charpoly = r} := by
  have := hm.finite_adjoinRoot
  have hj : finrank K (AdjoinRoot m) = m.natDegree :=
    (AdjoinRoot.powerBasis' hm).finrank.trans (AdjoinRoot.powerBasis'_dim hm)
  have hfib (φ : {φ : AdjoinRoot m →ₗ[K] (Fin (m * r).natDegree → K) // Function.Injective φ}) :
      Nat.card {g : Module.End K (Fin (m * r).natDegree → K) // g ∘ₗ φ.val =
        φ.val ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m) ∧ g.charpoly = m * r} =
      Nat.card K ^ (m.natDegree * r.natDegree) *
        Nat.card {A : Matrix (Fin r.natDegree) (Fin r.natDegree) K // A.charpoly = r} := by
    have h := φ.property.natCard_comp_eq_and_charpoly_eq (C := Fin r.natDegree → K)
      (Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m)) r (by
        rw [hj, finrank_fin_fun, finrank_fin_fun, hm.natDegree_mul hr])
    rwa [AdjoinRoot.charpoly_lmul_root hm, hj, finrank_fin_fun,
      natCard_charpoly_eq_natCard_matrix (finrank_fin_fun K)] at h
  have hinj := natCard_linearMap_injective K (AdjoinRoot m) (Fin (m * r).natDegree → K)
  rw [hj, finrank_fin_fun] at hinj
  rw [Nat.card_sigma_of_forall_card_eq hfib, hinj, hm.natDegree_mul hr, natCard_GL_fin_add]
  ring

/-- A sum over the monic divisors of a monic polynomial can be taken over the complementary
divisors: `m ↦ p / m` is an involution on the monic divisors of `p`. -/
private theorem sum_monic_dvd_divByMonic {R M : Type*} [CommRing R] {p : R[X]}
    (hp : p.Monic) (hfin : {m : R[X] | m.Monic ∧ m ∣ p}.Finite) [AddCommMonoid M] (F : R[X] → M) :
    ∑ m ∈ hfin.toFinset, F (p /ₘ m) = ∑ r ∈ hfin.toFinset, F r := by
  have hcof {m : R[X]} (hm : m ∈ hfin.toFinset) :
      p /ₘ m ∈ hfin.toFinset ∧ p /ₘ (p /ₘ m) = m := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm ⊢
    obtain ⟨hm, r, rfl⟩ := hm
    have hr := hm.of_mul_monic_left hp
    rw [mul_divByMonic_cancel_left _ hm]
    exact ⟨⟨hr, dvd_mul_left r m⟩, by rw [mul_comm, mul_divByMonic_cancel_left _ hr]⟩
  exact Finset.sum_nbij' (p /ₘ ·) (p /ₘ ·) (fun m hm ↦ (hcof hm).1) (fun r hr ↦ (hcof hr).1)
    (fun m hm ↦ (hcof hm).2) (fun r hr ↦ (hcof hr).2) fun _ _ ↦ rfl

/-- **The recursion for the number of matrices with a given characteristic polynomial.** Over a
field with `q` elements let `A(r)`, for `r` monic of degree `k`, be the number of `k × k` matrices
with characteristic polynomial `r`, divided by `|GL_k|`. Then `q ^ deg p * A(p) = ∑_{r ∣ p} A(r)`,
the sum over the monic divisors `r` of `p`. The term `r = p / m` is the number of pairs of a matrix
`M` with characteristic polynomial `p` and a vector whose annihilator in `K[X]`, acting through `M`,
is generated by `m`, divided by `|GL_{deg p}|`. -/
theorem _root_.Polynomial.Monic.natCard_pow_mul_natCard_charpoly_div_natCard_GL {p : K[X]}
    (hp : p.Monic) :
    (Nat.card K : ℚ) ^ p.natDegree *
        (Nat.card {A : Matrix (Fin p.natDegree) (Fin p.natDegree) K // A.charpoly = p} /
          Nat.card (GL (Fin p.natDegree) K)) =
      ∑ r ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset,
        (Nat.card {A : Matrix (Fin r.natDegree) (Fin r.natDegree) K // A.charpoly = r} /
          Nat.card (GL (Fin r.natDegree) K) : ℚ) := by
  have hGL (n : ℕ) : (Nat.card (GL (Fin n) K) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := natCard_charpoly_eq_prod (V := Fin p.natDegree → K) hp
  rw [Nat.card_prod, natCard_charpoly_eq_natCard_matrix (finrank_fin_fun K),
    Module.natCard_eq_pow_finrank (K := K) (V := Fin p.natDegree → K), finrank_fin_fun] at h
  rw [← mul_div_assoc, mul_comm, div_eq_iff (hGL _), Finset.sum_mul]
  have h' := congrArg (Nat.cast (R := ℚ)) h
  push_cast at h'
  rw [h']
  refine .trans (Finset.sum_congr rfl fun m hmp ↦ ?_)
    (sum_monic_dvd_divByMonic hp (finite_setOf_monic_dvd hp.ne_zero) _)
  obtain ⟨hm, r, rfl⟩ := (Set.Finite.mem_toFinset _).mp hmp
  rw [mul_divByMonic_cancel_left _ hm]
  have := natCard_sigma_injective hm (hm.of_mul_monic_left hp)
  rw [div_mul_eq_mul_div, eq_div_iff (hGL _), mul_comm (Nat.card {A // _} : ℚ)]
  exact_mod_cast this

end Recursion

end TauCeti
