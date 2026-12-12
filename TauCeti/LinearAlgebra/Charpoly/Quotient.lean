/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Algebra.Bilinear
public import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
public import TauCeti.LinearAlgebra.End.Invariant

/-!
# The characteristic polynomial on an invariant submodule and its quotient

An endomorphism `f` of a module `V` that preserves a submodule `W` restricts to an endomorphism
`f.restrict _` of `W` and induces an endomorphism `Submodule.mapQ W W f _` of `V ⧸ W`. When `W` and
`V ⧸ W` are free of finite rank, the characteristic polynomial of `f` is the product of those of
the two induced endomorphisms. In a basis of `V` made of a basis of `W` and a lift of a basis of
`V ⧸ W` (`Module.Basis.sumQuot`), the matrix of `f` is block upper triangular with these two
endomorphisms on the diagonal. This is the characteristic-polynomial analogue of Mathlib's
`LinearMap.det_eq_det_mul_det`, and its proof is the same.

No complement of `W` is chosen, so `W` need not be a direct summand stable under `f`: over a field
this computes the characteristic polynomial of `f` on `W` from those of `f` on `V` and on `V ⧸ W`
in every characteristic.

The same statement for an endomorphism of a short exact sequence `0 → N → M → Q → 0` of finite
free modules, with `N` identified with its image and `Q` with the quotient by it, is the
multiplicative counterpart of the additivity of the trace `LinearMap.trace_eq_add_of_exact`.

## Main results

* `Module.End.charpoly_invtRestrict_mul_charpoly_invtQuot`:
  `LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ` restated, through
  `Module.End.invtRestrict_def` and `Module.End.invtQuot_def`, for the endomorphisms
  `Module.End.invtRestrict` and `Module.End.invtQuot` induced on an invariant subspace and its
  quotient.

* `LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp`: the characteristic polynomial of an
  endomorphism divides that of any endomorphism containing it through an injective intertwiner.
* `LinearMap.charpoly_dvd_of_surjective_of_comp_eq_comp`: the characteristic polynomial of an
  endomorphism of a finite free module divides that of any endomorphism mapping onto it through a
  surjective intertwiner.

* `LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`: the characteristic polynomial of
  `f` is the product of those of its restriction to `W` and of the endomorphism it induces on
  `V ⧸ W`.

* `LinearMap.charpoly_eq_mul_of_exact`: the characteristic polynomial of the middle endomorphism
  of a short exact sequence of finite free modules is the product of those of the outer ones.

* `LinearMap.not_irreducible_charpoly_of_le_comap`: over a field, an endomorphism preserving a
  subspace other than `⊥` and `⊤` has a characteristic polynomial that is not irreducible.

* `LinearMap.charpoly_eq_charpoly_of_sub_mem`: if `g` preserves `W`, an endomorphism `f` equal to
  `g` on `W` and congruent to `g` modulo `W` has the same characteristic polynomial.

* `LinearMap.charpoly_comp_eq_charpoly`: `g ∘ u` and `g` have the same characteristic polynomial
  when `g` preserves `W` and `W'`, `u - 1` maps `V` into `W'` and `W'` into `W`, and `u` fixes `W`
  pointwise (as an element of the unipotent radical of the stabiliser of a flag does). The
  inclusion `W ≤ W'` is not needed: the proof works with `W ⊓ W'` inside `W'`.

* `IsIdempotentElem.eq_zero_or_eq_one_of_irreducible_charpoly`: over a field, an idempotent matrix
  whose column space is preserved by a matrix with irreducible characteristic polynomial is `0` or
  `1`.

* `IsIdempotentElem.exists_trace_mul_notMem_of_irreducible_charpoly`: modulo a maximal ideal `𝔭`,
  for `b` with irreducible characteristic polynomial and an idempotent `e` whose reduction is
  neither `0` nor `1`, some trace `tr ((1 - e) * b * e * Y)` lies outside `𝔭`.

* `Submodule.charpoly_lsmul_eq_mul_quotient`: for an algebra `A` over a field `k` and an
  `A`-submodule `P` of a finite-dimensional `A`-module `M`, the characteristic polynomial of
  `a : A` on `M` is the product of those on `P` and on `M ⧸ P`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, first edition (1996), Chapter I, §5,
  p.21, for the characteristic-polynomial product on an invariant subspace and its quotient.
-/

public section

open Module Module.Basis

namespace LinearMap

/-- The characteristic polynomial factors over two invariant complementary submodules. -/
theorem charpoly_eq_mul_restrict_of_isCompl
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (f : End R V) {U W : Submodule R V}
    [Module.Free R U] [Module.Finite R U] [Module.Free R W] [Module.Finite R W]
    (hUW : IsCompl U W)
    (hU : ∀ x ∈ U, f x ∈ U) (hW : ∀ x ∈ W, f x ∈ W) :
    f.charpoly = (f.restrict hU).charpoly * (f.restrict hW).charpoly := by
  let e := Submodule.prodEquivOfIsCompl U W hUW
  have he : e.conj ((f.restrict hU).prodMap (f.restrict hW)) = f := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply,
      LinearMap.coe_restrict_apply, map_add]
  calc
    f.charpoly = (e.conj ((f.restrict hU).prodMap (f.restrict hW))).charpoly :=
      congrArg LinearMap.charpoly he.symm
    _ = _ := by rw [LinearEquiv.charpoly_conj, charpoly_prodMap]

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] (W : Submodule R V) [Module.Free R W] [Module.Finite R W]
  [Module.Free R (V ⧸ W)] [Module.Finite R (V ⧸ W)]

/-- **The characteristic polynomial is multiplicative on an invariant submodule and its
quotient.** If `f` preserves `W`, then the characteristic polynomial of `f` is the product of the
characteristic polynomials of the restriction of `f` to `W` and of the endomorphism of `V ⧸ W`
induced by `f`. -/
theorem charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (f : V →ₗ[R] V) (hf : W ≤ W.comap f) :
    f.charpoly = (f.restrict hf).charpoly * (W.mapQ W f hf).charpoly := by
  classical
  let bW := Module.Free.chooseBasis R W
  let bQ := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let B := Matrix.of fun i l ↦ (b.repr (f (b (Sum.inr l)))) (Sum.inl i)
  suffices toMatrix b b f =
      Matrix.fromBlocks (toMatrix bW bW (f.restrict hf)) B 0 (toMatrix bQ bQ (W.mapQ W f hf)) by
    rw [← charpoly_toMatrix f b, this, Matrix.charpoly_fromBlocks_zero₂₁, charpoly_toMatrix,
      charpoly_toMatrix]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (f (bW k)) = 0 by simp [toMatrix_apply, b, this]
      rw [← mem_ker, Submodule.ker_mkQ]
      exact hf (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [toMatrix_apply, sumQuot_repr_inr, Matrix.fromBlocks_apply₂₂, b]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply, Submodule.mkQ_apply]

end LinearMap

namespace LinearMap

variable {R M N Q : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
  [AddCommGroup Q] [Module R Q] [Module.Free R Q] [Module.Finite R Q]

/-- **The characteristic polynomial is multiplicative along a short exact sequence.** If
`0 → N --i--> M --π--> Q → 0` is exact and the endomorphisms `fN`, `f`, `fQ` commute with `i` and
`π`, then the characteristic polynomial of `f` is the product of those of `fN` and `fQ`. -/
theorem charpoly_eq_mul_of_exact {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    {f : M →ₗ[R] M} {fN : N →ₗ[R] N} {fQ : Q →ₗ[R] Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π) :
    f.charpoly = fN.charpoly * fQ.charpoly := by
  have hW : range i ≤ (range i).comap f := by
    rintro _ ⟨n, rfl⟩
    exact ⟨fN n, congr($hN n).symm⟩
  let eN : N ≃ₗ[R] range i := LinearEquiv.ofInjective i hi
  let eQ : (M ⧸ range i) ≃ₗ[R] Q := hex.linearEquivOfSurjective hπ
  have : Module.Free R (range i) := .of_equiv eN
  have : Module.Finite R (range i) := .equiv eN
  have : Module.Free R (M ⧸ range i) := .of_equiv eQ.symm
  have : Module.Finite R (M ⧸ range i) := .equiv eQ.symm
  have hN' : eN.conj fN = f.restrict hW := by
    refine ext fun x ↦ ?_
    obtain ⟨n, rfl⟩ := eN.surjective x
    refine Subtype.ext ?_
    simp only [eN, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, restrict_apply,
      LinearEquiv.ofInjective_apply]
    exact congr($hN n).symm
  have hQ' : eQ.conj ((range i).mapQ (range i) f hW) = fQ := by
    refine ext fun q ↦ ?_
    obtain ⟨m, rfl⟩ := hπ q
    rw [LinearEquiv.conj_apply_apply, hex.linearEquivOfSurjective_symm_apply hπ m,
      Submodule.mapQ_apply, hex.linearEquivOfSurjective_apply hπ]
    exact (Submodule.liftQ_apply _ _ _).trans congr($hQ m)
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (range i) f hW, ← hN', ← hQ',
    LinearEquiv.charpoly_conj, LinearEquiv.charpoly_conj]

open Polynomial in
/-- If a surjective linear map `p` between finite free modules satisfies `p.comp g = f.comp p`,
the characteristic polynomial of `f` divides that of `g`. -/
theorem charpoly_dvd_of_surjective_of_comp_eq_comp (f : Q →ₗ[R] Q) (g : M →ₗ[R] M)
    (p : M →ₗ[R] Q) (hp : Function.Surjective p) (h : p.comp g = f.comp p) :
    f.charpoly ∣ g.charpoly := by
  -- `ker p` need not be free, but `ker p × Q ≃ M` is. For every `k`, the factorization along
  -- `0 → ker p × Q → M × Q → Q → 0` gives `f.charpoly ∣ g.charpoly * k.charpoly`; taking
  -- `k = 0` and `k = 1`, whose characteristic polynomials `X ^ n` and `(X - 1) ^ n` are coprime,
  -- gives the result.
  classical
  have hW : ker p ≤ (ker p).comap g := fun x hx ↦ by
    simp_all [mem_ker, ← comp_apply]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let e := ((exact_subtype_ker_map p).splitSurjectiveEquiv (ker p).injective_subtype ⟨s, hs⟩).val
  have : Module.Free R (ker p × Q) := .of_equiv e
  have : Module.Finite R (ker p × Q) := .equiv e
  have hex : Function.Exact ((ker p).subtype.prodMap (LinearMap.id : Q →ₗ[R] Q))
      (p ∘ₗ fst R M Q) := by
    rintro ⟨x, y⟩
    refine ⟨fun hx ↦ ⟨(⟨x, mem_ker.mpr (by simpa using hx)⟩, y), by simp⟩, ?_⟩
    rintro ⟨⟨⟨x', hx'⟩, y'⟩, hxy⟩
    simpa [← hxy] using mem_ker.mp hx'
  have key (k : Q →ₗ[R] Q) : f.charpoly ∣ g.charpoly * k.charpoly := by
    refine ⟨((g.restrict hW).prodMap k).charpoly, ?_⟩
    rw [← charpoly_prodMap, charpoly_eq_mul_of_exact (π := p ∘ₗ fst R M Q) (f := g.prodMap k)
      (fN := (g.restrict hW).prodMap k) (fQ := f)
      ((ker p).injective_subtype.prodMap Function.injective_id)
      (fun y ↦ let ⟨x, hx⟩ := hp y; ⟨(x, (0 : Q)), hx⟩) hex
      (LinearMap.ext fun _ ↦ by simp [restrict_apply]) (LinearMap.ext fun x ↦ congr($h x.fst)),
      mul_comm]
  let n := Fintype.card (Free.ChooseBasisIndex R Q)
  have h0 : (0 : Q →ₗ[R] Q).charpoly = X ^ n := by simp [n, charpoly]
  have h1 : (1 : Q →ₗ[R] Q).charpoly = (X - 1) ^ n := by simp [n, charpoly, Matrix.charpoly_one]
  have hk0 : f.charpoly ∣ g.charpoly * X ^ n := by rw [← h0]; exact key 0
  have hk1 : f.charpoly ∣ g.charpoly * (X - 1) ^ n := by rw [← h1]; exact key 1
  have hcop : IsCoprime (X : R[X]) (X - 1) := ⟨1, -1, by ring⟩
  obtain ⟨u, v, huv⟩ := hcop.pow (m := n) (n := n)
  calc f.charpoly ∣ u * (g.charpoly * X ^ n) + v * (g.charpoly * (X - 1) ^ n) :=
        dvd_add (dvd_mul_of_dvd_right hk0 u) (dvd_mul_of_dvd_right hk1 v)
    _ = g.charpoly * (u * X ^ n + v * (X - 1) ^ n) := by ring
    _ = g.charpoly := by rw [huv, mul_one]

end LinearMap

namespace LinearMap

variable {K V U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- If an injective linear map `j` satisfies `j.comp f = g.comp j`, the characteristic polynomial
of `f` divides that of `g`. -/
theorem charpoly_dvd_of_injective_of_comp_eq_comp (f : V →ₗ[K] V) (g : U →ₗ[K] U)
    (j : V →ₗ[K] U) (hj : Function.Injective j) (h : j.comp f = g.comp j) :
    f.charpoly ∣ g.charpoly := by
  let W := j.range
  have hW : W ≤ W.comap g := by
    rintro y ⟨x, rfl⟩
    exact ⟨f x, DFunLike.congr_fun h x⟩
  let e : V ≃ₗ[K] W := LinearEquiv.ofInjective j hj
  have he : e.conj f = g.restrict hW := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    dsimp only [e]
    simp only [LinearEquiv.conj_apply_apply, LinearMap.restrict_apply]
    exact (DFunLike.congr_fun h (e.symm x)).trans
      (congrArg g (LinearEquiv.ofInjective_symm_apply j x))
  refine ⟨(W.mapQ W g hW).charpoly, ?_⟩
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W g hW, ← he, e.charpoly_conj]

open Polynomial in
/-- An endomorphism of a finite-dimensional vector space that preserves a subspace `W` other than
`⊥` and `⊤` has a characteristic polynomial that is not irreducible: it is the product of the
characteristic polynomials on `W` and on `V ⧸ W`, both of positive degree. -/
theorem not_irreducible_charpoly_of_le_comap (f : V →ₗ[K] V) {W : Submodule K V}
    (hf : W ≤ W.comap f) (hbot : W ≠ ⊥) (htop : W ≠ ⊤) : ¬ Irreducible f.charpoly := by
  intro h
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hf] at h
  rcases h.isUnit_or_isUnit rfl with h | h
  · have h1 := congrArg natDegree ((charpoly_monic _).isUnit_iff.mp h)
    rw [charpoly_natDegree, natDegree_one, Submodule.finrank_eq_zero] at h1
    exact hbot h1
  · have h1 := congrArg natDegree ((charpoly_monic _).isUnit_iff.mp h)
    rw [charpoly_natDegree, natDegree_one, Module.finrank_zero_iff,
      Submodule.Quotient.subsingleton_iff] at h1
    exact htop h1

/-- If `g` preserves a subspace `W`, and `f` agrees with `g` on `W` and differs from `g` by a map
with values in `W`, then `f` and `g` have the same characteristic polynomial: `f` also preserves
`W`, and they induce the same endomorphisms of `W` and of `V ⧸ W`. -/
theorem charpoly_eq_charpoly_of_sub_mem {f g : V →ₗ[K] V} {W : Submodule K V}
    (hg : W ≤ W.comap g) (hW : ∀ x ∈ W, f x = g x) (hV : ∀ x, f x - g x ∈ W) :
    f.charpoly = g.charpoly := by
  have hf : W ≤ W.comap f := fun x hx ↦ by simpa [hW x hx] using hg hx
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hf,
    charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W g hg]
  congr 2
  · ext x
    simp [hW x x.property]
  · ext x
    simpa [Submodule.Quotient.eq] using hV x

/-- **The characteristic polynomial is unchanged by a unipotent element of the stabiliser of a
flag.** If `g` preserves `W` and `W'`, and `u` satisfies `u x - x ∈ W'` for all `x`,
`u x - x ∈ W` for `x ∈ W'` and `u x = x` for `x ∈ W`, then `g ∘ u` and `g` have the same
characteristic polynomial. -/
theorem charpoly_comp_eq_charpoly {g u : V →ₗ[K] V} {W W' : Submodule K V}
    (hgW : W ≤ W.comap g) (hgW' : W' ≤ W'.comap g) (hu : ∀ x, u x - x ∈ W')
    (hu' : ∀ x ∈ W', u x - x ∈ W) (hu'' : ∀ x ∈ W, u x = x) :
    (g ∘ₗ u).charpoly = g.charpoly := by
  have hfW' : W' ≤ W'.comap (g ∘ₗ u) := fun x hx ↦ by
    simpa using hgW' (by simpa using W'.add_mem (hu x) hx)
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W' _ hfW',
    charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W' g hgW']
  congr 1
  · refine charpoly_eq_charpoly_of_sub_mem (W := W.comap W'.subtype) (fun x hx ↦ hgW hx)
      (fun x hx ↦ ?_) (fun x ↦ ?_)
    · exact Subtype.ext (by simp [hu'' x hx])
    · simpa [← map_sub] using hgW (hu' x x.property)
  · congr 1
    ext x
    simpa [Submodule.Quotient.eq, ← map_sub] using hgW' (hu x)

end LinearMap

namespace IsIdempotentElem

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invariant idempotents of a matrix with irreducible characteristic polynomial.** Over a field,
an idempotent `e` with `(1 - e) * b * e = 0`, whose column space `b` preserves, is `0` or `1` when
the characteristic polynomial of `b` is irreducible. -/
theorem eq_zero_or_eq_one_of_irreducible_charpoly {k : Type*} [Field k] {b e : Matrix n n k}
    (hb : Irreducible b.charpoly) (he : IsIdempotentElem e) (h : (1 - e) * b * e = 0) :
    e = 0 ∨ e = 1 := by
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  have hW : LinearMap.range e.mulVecLin ≤ (LinearMap.range e.mulVecLin).comap b.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(b * e) *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← h]⟩
  by_contra! hne
  refine b.mulVecLin.not_irreducible_charpoly_of_le_comap hW (fun h0 ↦ hne.1 ?_)
    (fun h1 ↦ hne.2 ?_) (by rwa [charpoly_mulVecLin])
  · exact mulVecLin_injective (by rw [LinearMap.range_eq_bot.mp h0, mulVecLin_zero])
  · refine mulVecLin_injective (LinearMap.ext fun v ↦ ?_)
    obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.mp h1 v
    rw [mulVecLin_one, LinearMap.id_apply, ← LinearMap.comp_apply, ← mulVecLin_mul, he.eq]

/-- **Idempotents modulo a maximal ideal.** If `b` has irreducible characteristic polynomial
modulo a maximal ideal `𝔭` and the reduction of an idempotent `e` is neither `0` nor `1`, then
`(1 - e) * b * e` does not vanish modulo `𝔭`, so some trace `tr ((1 - e) * b * e * Y)` lies
outside `𝔭`. -/
theorem exists_trace_mul_notMem_of_irreducible_charpoly {R : Type*} [CommRing R] {𝔭 : Ideal R}
    [𝔭.IsMaximal] {b e : Matrix n n R} (hb : Irreducible (b.map (Ideal.Quotient.mk 𝔭)).charpoly)
    (he : IsIdempotentElem e) (h₀ : e.map (Ideal.Quotient.mk 𝔭) ≠ 0)
    (h₁ : e.map (Ideal.Quotient.mk 𝔭) ≠ 1) :
    ∃ Y : Matrix n n R, ((1 - e) * b * e * Y).trace ∉ 𝔭 := by
  let := Ideal.Quotient.field 𝔭
  by_contra! h
  have hz : (Ideal.Quotient.mk 𝔭).mapMatrix ((1 - e) * b * e) = 0 := by
    ext i j
    simpa [trace_mul_single, Ideal.Quotient.eq_zero_iff_mem] using h (single j i 1)
  have he' : IsIdempotentElem (e.map (Ideal.Quotient.mk 𝔭)) := by
    simpa only [RingHom.mapMatrix_apply] using he.map (Ideal.Quotient.mk 𝔭).mapMatrix
  simp only [map_mul, map_sub, map_one, RingHom.mapMatrix_apply] at hz
  exact (he'.eq_zero_or_eq_one_of_irreducible_charpoly hb hz).elim h₀ h₁

end IsIdempotentElem

namespace Submodule

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M]
  [Module k M] [IsScalarTower k A M] [FiniteDimensional k M]

/-- The characteristic polynomial of `a` on `M` is the product of those on an `A`-submodule `P`
and on `M ⧸ P`. -/
theorem charpoly_lsmul_eq_mul_quotient (P : Submodule A M) (a : A) :
    (Algebra.lsmul k k M a).charpoly =
      (Algebra.lsmul k k P a).charpoly * (Algebra.lsmul k k (M ⧸ P) a).charpoly := by
  let W := P.restrictScalars k
  have hW : W ≤ W.comap (Algebra.lsmul k k M a) := fun x hx ↦ by
    simpa [W] using P.smul_mem a hx
  let eW := (P.restrictScalarsEquiv k A M).restrictScalars k
  let eQ := Submodule.Quotient.restrictScalarsEquiv k P
  -- `Submodule.restrictScalarsEquiv` is the identity on elements, and Mathlib's
  -- `Submodule.restrictScalarsEquiv_apply` is stated through this same definitional equality,
  -- so `simp` cannot use it here: both sides send `x` to `a • x`.
  have hP : eW.conj ((Algebra.lsmul k k M a).restrict hW) = Algebra.lsmul k k P a :=
    LinearMap.ext fun _ ↦ rfl
  have hQ : eQ.conj (W.mapQ W _ hW) = Algebra.lsmul k k (M ⧸ P) a := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    simp [eQ, LinearEquiv.conj_apply, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
      Submodule.Quotient.restrictScalarsEquiv_mk, Submodule.mapQ_apply]
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W _ hW, ← hP, ← hQ,
    LinearEquiv.charpoly_conj, LinearEquiv.charpoly_conj]

end Submodule

/-- The characteristic polynomial of `g` is the product of those of `g` on an invariant subspace
and on the quotient. -/
theorem Module.End.charpoly_invtRestrict_mul_charpoly_invtQuot {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] {g : Module.End k V} {U : Submodule k V}
    (hU : U ∈ g.invtSubmodule) :
    (g.invtRestrict hU).charpoly * (g.invtQuot hU).charpoly = g.charpoly := by
  rw [Module.End.invtRestrict_def, Module.End.invtQuot_def]
  exact (LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U g _).symm
