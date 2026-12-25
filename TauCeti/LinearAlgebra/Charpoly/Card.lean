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
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.LinearIndependent.Card

/-!
# A recursion for the number of matrices with a given characteristic polynomial

Let `K` be a field with `q` elements and let `A(r)`, for a monic polynomial `r` of degree `k`, be
the number of `k × k` matrices over `K` with characteristic polynomial `r`, divided by `|GL_k(K)|`.
This file proves `q ^ deg p * A(p) = ∑_{r ∣ p} A(r)`, the sum over the monic divisors of `p`.

The left side counts the pairs `(g, v)` of an endomorphism `g` of `K ^ deg p` with characteristic
polynomial `p` and a vector `v`. Group them by the monic generator `m` of the annihilator of `v` in
`K[X]`, acting through `g`. The pair gives an injective map `K[X]/(m) → K ^ deg p` that intertwines
multiplication by `X` with `g`, so `g` extends a fixed endomorphism with characteristic polynomial
`m`. In a basis adapted to the image, `g` is block triangular, with an arbitrary off-diagonal block
and a diagonal block with characteristic polynomial `p / m`.

`TauCeti.LinearAlgebra.Matrix.Charpoly.CycleIndex` solves the recursion.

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
  [AddCommGroup V] [Module K V]

/-- The endomorphisms `g` of `V ≃ W × C` that extend the endomorphism `a` of the summand `W`
correspond to their blocks `C → W` and `C → C`. -/
private noncomputable def extensionEquiv (e : (W × C) ≃ₗ[K] V) (a : Module.End K W) :
    ((C →ₗ[K] W) × Module.End K C) ≃
      {g : Module.End K V // g ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl K W C =
        (e.toLinearMap ∘ₗ LinearMap.inl K W C) ∘ₗ a} where
  toFun b := ⟨e.conj ((LinearMap.inl K W C ∘ₗ a).coprod (b.1.prod b.2)), by ext; simp⟩
  invFun g := (.fst K W C ∘ₗ e.symm.conj g.val ∘ₗ .inr K W C,
    .snd K W C ∘ₗ e.symm.conj g.val ∘ₗ .inr K W C)
  left_inv b := by ext <;> simp
  right_inv g := by
    refine Subtype.ext (e.symm.conj.injective ?_)
    ext x
    · simpa using congr((e.symm ($(g.property) x)).1).symm
    · simpa using congr((e.symm ($(g.property) x)).2).symm
    · simp
    · simp

variable [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K C]

private theorem charpoly_extensionEquiv (e : (W × C) ≃ₗ[K] V) (a : Module.End K W)
    (b : (C →ₗ[K] W) × Module.End K C) :
    (extensionEquiv e a b).val.charpoly = a.charpoly * b.2.charpoly := by
  have hi : Function.Injective (e.toLinearMap ∘ₗ LinearMap.inl K W C) :=
    e.injective.comp (LinearMap.inl_injective (R := K) (M₂ := C))
  have hπ : Function.Surjective (LinearMap.snd K W C ∘ₗ e.symm.toLinearMap) :=
    (LinearMap.snd_surjective (R := K) (M := W)).comp e.symm.surjective
  refine LinearMap.charpoly_eq_mul_of_exact hi hπ (fun v ↦ ?_) (extensionEquiv e a b).property ?_
  · obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    simp [eq_comm]
  · refine LinearMap.ext fun v ↦ ?_
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    simp [extensionEquiv]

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
        ((extensionEquiv e a).subtypeEquiv fun b ↦ ?_).symm)
      rw [charpoly_extensionEquiv, mul_right_inj' ha]
    _ = Nat.card ((C →ₗ[K] W) × {h : Module.End K C // h.charpoly = r}) :=
      Nat.card_congr
        { toFun b := (b.val.1, ⟨b.val.2, b.property⟩)
          invFun b := ⟨(b.1, b.2.val), b.2.property⟩ }
    _ = _ := by
      rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K), finrank_linearMap,
        mul_comm (finrank K C)]

end Extension

section CyclicVector

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Multiplication by the root of a monic polynomial `m` on `K[X]/(m)` has characteristic
polynomial `m`. -/
private theorem charpoly_lmul_root {m : K[X]} (hm : m.Monic)
    [Module.Finite K (AdjoinRoot m)] :
    (Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m)).charpoly = m := by
  let b := AdjoinRoot.powerBasis hm.ne_zero
  rw [← LinearMap.charpoly_toMatrix _ b.basis, ← Algebra.leftMulMatrix_apply,
    ← AdjoinRoot.powerBasis_gen hm.ne_zero, charpoly_leftMulMatrix,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]

/-- A linear map from `K[X]/(m)` that intertwines multiplication by the root with `g` sends the
class of `f` to `f(g) v`, with `v` the image of `1`. -/
private theorem apply_mk_eq_aeval_apply {m : K[X]} {φ : AdjoinRoot m →ₗ[K] V} {g : Module.End K V}
    (h : g ∘ₗ φ = φ ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m)) (f : K[X]) :
    φ (AdjoinRoot.mk m f) = aeval g f (φ 1) := by
  have h' := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq h f) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h'
  rw [h', ← AdjoinRoot.aeval_eq, Polynomial.aeval_algHom_apply]
  simp

/-- The polynomials `f` with `f(g) v = 0` are the multiples of a monic polynomial. -/
private theorem exists_monic_aeval_apply_eq_zero_iff [FiniteDimensional K V] (g : Module.End K V)
    (v : V) : ∃ m : K[X], m.Monic ∧ ∀ f : K[X], aeval g f v = 0 ↔ m ∣ f := by
  classical
  let I : Ideal K[X] := Ideal.torsionOf K[X] (AEval' g) (AEval'.of g v)
  have hI (f : K[X]) : f ∈ I ↔ aeval g f v = 0 := by
    rw [Ideal.mem_torsionOf_iff, ← AEval.of_aeval_smul, Module.End.smul_def, map_eq_zero_iff]
    exact (AEval'.of g).injective
  have h0 : Submodule.IsPrincipal.generator I ≠ 0 := by
    rw [Ne, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero]
    refine fun h ↦ g.charpoly_monic.ne_zero ((Submodule.mem_bot K[X]).mp (h ▸ (hI _).mpr ?_))
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  refine ⟨normalize (Submodule.IsPrincipal.generator I), monic_normalize h0, fun f ↦ ?_⟩
  rw [normalize_dvd_iff, ← hI, Submodule.IsPrincipal.mem_iff_generator_dvd]

/-- If the polynomials `f` with `f(g) v = 0` are the multiples of `m`, then `f ↦ f(g) v` induces an
injective linear map `K[X]/(m) → V` that intertwines multiplication by the root with `g` and sends
`1` to `v`. -/
private theorem exists_linearMap_adjoinRoot {g : Module.End K V} {v : V} {m : K[X]}
    (hmv : ∀ f : K[X], aeval g f v = 0 ↔ m ∣ f) :
    ∃ φ : AdjoinRoot m →ₗ[K] V, Function.Injective φ ∧
      g ∘ₗ φ = φ ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m) ∧ φ 1 = v := by
  let π : K[X] →ₗ[K] AdjoinRoot m := (AdjoinRoot.mkₐ m).toLinearMap
  have hπ : Function.Surjective π := AdjoinRoot.mk_surjective
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let φ : AdjoinRoot m →ₗ[K] V := LinearMap.applyₗ v ∘ₗ (aeval g).toLinearMap ∘ₗ s
  have hφ (f : K[X]) : φ (AdjoinRoot.mk m f) = aeval g f v := by
    have hsf : AdjoinRoot.mk m (s (AdjoinRoot.mk m f)) = AdjoinRoot.mk m f :=
      LinearMap.congr_fun hs _
    rw [AdjoinRoot.mk_eq_mk, ← hmv, map_sub, LinearMap.sub_apply, sub_eq_zero] at hsf
    exact hsf
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rwa [AdjoinRoot.mk_eq_zero, ← hmv, ← hφ]
  refine ⟨φ, hinj, LinearMap.ext fun x ↦ ?_, by simpa using hφ 1⟩
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [LinearMap.comp_apply g φ, LinearMap.comp_apply φ, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply_apply, ← AdjoinRoot.mk_X, ← map_mul, hφ, hφ, map_mul, aeval_X,
    mul_apply_eq_comp]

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
    obtain ⟨m, hm, hmv⟩ := exists_monic_aeval_apply_eq_zero_iff g v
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

/-- The order of `GLₙ` through the injective maps from a `j`-dimensional space:
`|GL_{j+k}| = (∏_{i<j} (q ^ (j + k) - q ^ i)) q ^ (j k) |GL_k|`. -/
private theorem natCard_GL_add (j k : ℕ) :
    Nat.card (GL (Fin (j + k)) K) =
      (∏ i : Fin j, (Nat.card K ^ (j + k) - Nat.card K ^ i.val)) *
        Nat.card K ^ (j * k) * Nat.card (GL (Fin k) K) := by
  let := Fintype.ofFinite K
  rw [Matrix.card_GL_field, Matrix.card_GL_field, Fin.prod_univ_add, mul_assoc,
    Nat.card_eq_fintype_card]
  congr 1
  have h (i : Fin k) : Fintype.card K ^ (j + k) - Fintype.card K ^ (Fin.natAdd j i).val =
      Fintype.card K ^ j * (Fintype.card K ^ k - Fintype.card K ^ i.val) := by
    rw [Fin.val_natAdd, pow_add, pow_add, Nat.mul_sub]
  rw [Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_mul]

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
  have : Finite (AdjoinRoot m) := Module.finite_of_finite K
  have : Finite (AdjoinRoot m →ₗ[K] (Fin (m * r).natDegree → K)) := FunLike.finite _
  have : Finite (Module.End K (Fin (m * r).natDegree → K)) := FunLike.finite _
  let := Fintype.ofFinite
    {φ : AdjoinRoot m →ₗ[K] (Fin (m * r).natDegree → K) // Function.Injective φ}
  have hj : finrank K (AdjoinRoot m) = m.natDegree := by
    rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfib (φ : {φ : AdjoinRoot m →ₗ[K] (Fin (m * r).natDegree → K) // Function.Injective φ}) :
      Nat.card {g : Module.End K (Fin (m * r).natDegree → K) // g ∘ₗ φ.val =
        φ.val ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m) ∧ g.charpoly = m * r} =
      Nat.card K ^ (m.natDegree * r.natDegree) *
        Nat.card {A : Matrix (Fin r.natDegree) (Fin r.natDegree) K // A.charpoly = r} := by
    have h := φ.property.natCard_comp_eq_and_charpoly_eq (C := Fin r.natDegree → K)
      (Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m)) r (by
        rw [hj, finrank_fin_fun, finrank_fin_fun, hm.natDegree_mul hr])
    rwa [charpoly_lmul_root hm, hj, finrank_fin_fun,
      natCard_charpoly_eq_natCard_matrix (finrank_fin_fun K)] at h
  rw [Nat.card_sigma, Finset.sum_congr rfl fun φ _ ↦ hfib φ, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, natCard_linearMap_injective, hj, finrank_fin_fun, smul_eq_mul,
    hm.natDegree_mul hr, natCard_GL_add]
  ring

/-- **The recursion for the number of matrices with a given characteristic polynomial.** Over a
field with `q` elements let `A(r)`, for `r` monic of degree `k`, be the number of `k × k` matrices
with characteristic polynomial `r`, divided by `|GL_k|`. Then `q ^ deg p * A(p) = ∑_{r ∣ p} A(r)`,
the sum over the monic divisors `r` of `p`. The term `r = p / m` counts the pairs of a matrix `M`
with characteristic polynomial `p` and a vector whose annihilator in `K[X]`, acting through `M`, is
generated by `m`. -/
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
  have hmem {r : K[X]} : r ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset ↔ r.Monic ∧ r ∣ p :=
    Set.Finite.mem_toFinset _
  -- The cofactor of a monic divisor is again a monic divisor.
  have hcof {m : K[X]} (hm : m.Monic ∧ m ∣ p) : (p /ₘ m).Monic ∧ m * (p /ₘ m) = p := by
    obtain ⟨hm, r, rfl⟩ := hm
    rw [mul_divByMonic_cancel_left _ hm]
    exact ⟨hm.of_mul_monic_left hp, rfl⟩
  have hinv {m : K[X]} (hm : m.Monic ∧ m ∣ p) : p /ₘ (p /ₘ m) = m := by
    obtain ⟨hr, hmr⟩ := hcof hm
    nth_rw 1 [← hmr]
    rw [mul_comm, mul_divByMonic_cancel_left _ hr]
  refine Finset.sum_nbij' (p /ₘ ·) (p /ₘ ·) (fun m hm ↦ ?_) (fun r hr ↦ ?_)
    (fun m hm ↦ hinv (hmem.mp hm)) (fun r hr ↦ hinv (hmem.mp hr)) fun m hm ↦ ?_
  · exact hmem.mpr ⟨(hcof (hmem.mp hm)).1, Dvd.intro_left _ (hcof (hmem.mp hm)).2⟩
  · exact hmem.mpr ⟨(hcof (hmem.mp hr)).1, Dvd.intro_left _ (hcof (hmem.mp hr)).2⟩
  · obtain ⟨hr, hmr⟩ := hcof (hmem.mp hm)
    generalize p /ₘ m = r at hr hmr
    subst hmr
    have := natCard_sigma_injective (hmem.mp hm).1 hr
    rw [div_mul_eq_mul_div, eq_div_iff (hGL _), mul_comm (Nat.card {A // _} : ℚ)]
    exact_mod_cast this

end Recursion

end TauCeti
