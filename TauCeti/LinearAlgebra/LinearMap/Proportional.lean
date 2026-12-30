/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Semilinear maps that are pointwise proportional

Let `f : V →ₛₗ[σ] W` and `g : V →ₛₗ[σ'] W` be semilinear maps between vector spaces over division
rings, such that `g` sends every vector to a scalar multiple of its image under `f`. This file
shows that one scalar then works for every vector, under the hypotheses of the uniqueness half of
the fundamental theorem of projective geometry (Artin, *Geometric Algebra*, Chapter II).

* `AddMonoidHom.apply_eq_smul_of_linearIndependent`: for additive maps `f, g` with `g x` always a
  scalar multiple of `f x`, if `f v, f w` are linearly independent, a scalar relating `g v` to
  `f v` also relates `g w` to `f w`.
* `LinearMap.apply_eq_smul_of_linearIndependent`: the semilinear specialization.
* `LinearMap.apply_eq_smul_of_forall_exists_smul`: if `f` is injective, `σ` is surjective and
  `1 < Module.rank K V`, a scalar relating `g` to `f` at one nonzero vector relates them at
  every vector.
* `LinearMap.exists_smul_eq_of_forall_exists_smul`: under the same hypotheses, a single scalar
  `c` satisfies `g v = c • f v` for every `v`.

Compare Mathlib's `LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent`, which treats
endomorphisms of free modules over a commutative domain, in any rank.
-/

public section

namespace AddMonoidHom

/-- If an additive map `g` sends every element to a scalar multiple of its image under an
additive map `f`, and `f v`, `f w` are linearly independent, then a scalar relating `g v` to
`f v` also relates `g w` to `f w`. -/
theorem apply_eq_smul_of_linearIndependent {L V W : Type*} [Semiring L] [AddMonoid V]
    [AddCommMonoid W] [Module L W] {f g : V →+ W} (hfg : ∀ x, ∃ d : L, g x = d • f x)
    {v w : V} (hvw : LinearIndependent L ![f v, f w]) {c : L} (hc : g v = c • f v) :
    g w = c • f w := by
  obtain ⟨b, hb⟩ := hfg w
  obtain ⟨d, hd⟩ := hfg (v + w)
  have h : c • f v + b • f w = d • f v + d • f w := by
    rw [← hc, ← hb, ← map_add, hd, map_add, smul_add]
  obtain ⟨hcd, hbd⟩ := hvw.eq_of_pair h
  rw [hb, hbd, ← hcd]

end AddMonoidHom

namespace LinearMap

/-- If `g` sends every vector to a scalar multiple of its image under `f`, and `f` keeps the
linearly independent pair `v, w` independent, then a scalar relating `g v` to `f v` also
relates `g w` to `f w`. -/
theorem apply_eq_smul_of_linearIndependent {K L V W : Type*} [Semiring K] [Semiring L]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module L W] {σ σ' : K →+* L}
    {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W}
    (hfg : ∀ x, ∃ d : L, g x = d • f x) {v w : V} (hvw : LinearIndependent L ![f v, f w])
    {c : L} (hc : g v = c • f v) : g w = c • f w :=
  AddMonoidHom.apply_eq_smul_of_linearIndependent
    (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) hfg hvw hc

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {σ σ' : K →+* L}

/-- Let `f` be injective over a surjective `σ`, on a space of rank at least two, and let `g` send
every vector to a scalar multiple of its image under `f`. Then a scalar relating `g v₀` to `f v₀`
at one nonzero vector `v₀` relates `g v` to `f v` for every `v`. -/
theorem apply_eq_smul_of_forall_exists_smul [RingHomSurjective σ] (hV : 1 < Module.rank K V)
    {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W} (hf : Function.Injective f)
    (hfg : ∀ x, ∃ d : L, g x = d • f x) {v₀ : V} (hv₀ : v₀ ≠ 0) {c : L}
    (hc : g v₀ = c • f v₀) (v : V) : g v = c • f v := by
  -- Since `σ` is surjective, `f` keeps linearly independent pairs independent.
  have hfind {v w : V} (hvw : LinearIndependent K ![v, w]) : LinearIndependent L ![f v, f w] := by
    convert hvw.map_of_surjective_injectiveₛ σ f.toAddMonoidHom σ.surjective hf (map_smulₛₗ f)
      using 1
    ext i
    fin_cases i <;> simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- The scalar `c` propagates first to vectors independent of `v₀`, then through such a vector
  -- to the nonzero multiples of `v₀`.
  by_cases hind : LinearIndependent K ![v₀, v]
  · exact apply_eq_smul_of_linearIndependent hfg (hfind hind) hc
  obtain ⟨u, hu⟩ := exists_linearIndependent_pair_of_one_lt_rank hV hv₀
  have hgu := apply_eq_smul_of_linearIndependent hfg (hfind hu) hc
  obtain ⟨a, rfl⟩ : ∃ a : K, a • v₀ = v := by
    by_contra! hne
    exact hind ((LinearIndependent.pair_iff' hv₀).2 hne)
  have ha : a ≠ 0 := by
    rintro rfl
    exact hv (zero_smul K v₀)
  have huv : LinearIndependent K ![u, a • v₀] := by
    simpa using (LinearIndependent.pair_smul_smul_iff isUnit_one ha.isUnit).2
      (LinearIndependent.pair_symm_iff.1 hu)
  exact apply_eq_smul_of_linearIndependent hfg (hfind huv) hgu

/-- Let `f` be injective over a surjective `σ`, on a space of rank at least two, and let `g` send
every vector to a scalar multiple of its image under `f`. Then a single scalar `c` satisfies
`g v = c • f v` for every `v`. -/
theorem exists_smul_eq_of_forall_exists_smul [RingHomSurjective σ] (hV : 1 < Module.rank K V)
    {f : V →ₛₗ[σ] W} {g : V →ₛₗ[σ'] W} (hf : Function.Injective f)
    (hfg : ∀ x, ∃ d : L, g x = d • f x) : ∃ c : L, ∀ v, g v = c • f v := by
  have : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hV)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨c, hc⟩ := hfg v₀
  exact ⟨c, apply_eq_smul_of_forall_exists_smul hV hf hfg hv₀ hc⟩

end LinearMap
