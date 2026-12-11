/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.InformationTheory.Coding.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tanner codes

A `D`-regular bipartite multigraph with left vertices `U`, right vertices `V` and `D` ports `P` at
every vertex is given by a map `R : V × P → U × P`: the edge at port `j` of the right vertex `v`
is `R (v, j) = (u, i)`, the edge at port `i` of the left vertex `u`. The edges are the elements of
`U × P`. Given an inner code `C₀` of length `D` (indexed by the ports), the *Tanner code* consists
of the words `x : U × P → F` on the edges such that the word read along the ports of every left
vertex, `i ↦ x (u, i)`, and of every right vertex, `j ↦ x (R (v, j))`, lies in `C₀`.

For bijective `R`, the Tanner code is cut out by `2 n` copies of the `D - k₀` checks of `C₀`,
where `n = |U|` and `k₀ = dim C₀`, so it has dimension at least `2 k₀ n - D n`: its rate is at
least `2 r₀ - 1`, with `r₀ = k₀ / D` the rate of `C₀`.

## Main definitions

* `TauCeti.tannerCode R C₀`: the Tanner code of `R` with inner code `C₀`.

## Main results

* `TauCeti.mem_tannerCode`: membership in the Tanner code.
* `TauCeti.tannerCode_top`, `TauCeti.tannerCode_bot`: the Tanner code of the whole space is the
  whole space, and that of the zero code is zero.
* `TauCeti.two_mul_finrank_mul_card_le`: for bijective `R`,
  `2 k₀ n ≤ dim (tannerCode R C₀) + D n`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, Yale lecture notes, 2019, Chapter 29,
  §29.2, p. 238, and §29.3, p. 238; the notes of §29.6, pp. 241–242.
-/

public section

open Module

namespace TauCeti

variable {F U V P : Type*}

/-- The Tanner code of `R : V × P → U × P` with inner code `C₀`: the words `x : U × P → F` on the
edges such that, at every left vertex `u` and at every right vertex `v`, the word read along the
ports, `i ↦ x (u, i)` and `j ↦ x (R (v, j))`, lies in `C₀` (Spielman, §29.2). -/
def tannerCode [Semiring F] (R : V × P → U × P) (C₀ : LinearCode F P) : LinearCode F (U × P) :=
  (⨅ u : U, C₀.comap (LinearMap.funLeft F F fun i : P ↦ (u, i))) ⊓
    ⨅ v : V, C₀.comap (LinearMap.funLeft F F fun j : P ↦ R (v, j))

/-- A word lies in the Tanner code exactly when its restriction to the ports of every left vertex
and of every right vertex lies in the inner code. -/
@[simp]
theorem mem_tannerCode [Semiring F] {R : V × P → U × P} {C₀ : LinearCode F P}
    {x : U × P → F} :
    x ∈ tannerCode R C₀ ↔
      (∀ u : U, (fun i : P ↦ x (u, i)) ∈ C₀) ∧ ∀ v : V, (fun j : P ↦ x (R (v, j))) ∈ C₀ := by
  -- `funLeft` reads a word along a port map
  have hfl (f : P → U × P) : LinearMap.funLeft F F f x = fun i ↦ x (f i) :=
    funext fun _ ↦ by rw [LinearMap.funLeft_apply]
  simp only [tannerCode, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, hfl]

/-- The Tanner code with the whole space as inner code is the whole space. -/
@[simp]
theorem tannerCode_top [Semiring F] (R : V × P → U × P) :
    tannerCode R (⊤ : LinearCode F P) = ⊤ := by
  simp [tannerCode]

/-- The Tanner code with the zero code as inner code is zero: every edge `(u, i)` is read at the
port `i` of its left vertex `u`. -/
@[simp]
theorem tannerCode_bot [Semiring F] (R : V × P → U × P) :
    tannerCode R (⊥ : LinearCode F P) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ funext fun e ↦ ?_
  exact congrFun ((Submodule.mem_bot F).mp ((mem_tannerCode.mp hx).1 e.1)) e.2

/-- The check map of the Tanner code: a word goes to the classes, modulo `C₀`, of its
restrictions to the ports of all left and right vertices. -/
private def tannerCheckMap [Ring F] (R : V × P → U × P) (C₀ : LinearCode F P) :
    (U × P → F) →ₗ[F] U ⊕ V → (P → F) ⧸ C₀ :=
  LinearMap.pi (Sum.elim
    (fun u : U ↦ C₀.mkQ ∘ₗ LinearMap.funLeft F F fun i : P ↦ (u, i))
    (fun v : V ↦ C₀.mkQ ∘ₗ LinearMap.funLeft F F fun j : P ↦ R (v, j)))

/-- The Tanner code is the kernel of its check map. -/
private theorem tannerCode_eq_ker [Ring F] (R : V × P → U × P) (C₀ : LinearCode F P) :
    tannerCode R C₀ = LinearMap.ker (tannerCheckMap R C₀) := by
  ext x
  -- `funLeft` reads a word along a port map
  have hfl (f : P → U × P) : LinearMap.funLeft F F f x = fun i ↦ x (f i) :=
    funext fun _ ↦ by rw [LinearMap.funLeft_apply]
  rw [mem_tannerCode, LinearMap.mem_ker, funext_iff, Sum.forall]
  simp only [tannerCheckMap, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_comp,
    Function.comp_apply, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, hfl]

variable [Fintype U] [Fintype P]

/-- **The rate bound for Tanner codes** (Spielman, §29.2): for bijective `R : V × P → U × P`,
with `n = |U|` left vertices, `D = |P|` ports and an inner code of dimension `k₀`, the Tanner code
has dimension at least `2 k₀ n - D n`, so rate at least `2 r₀ - 1`. -/
theorem two_mul_finrank_mul_card_le [DivisionRing F] (R : V × P → U × P)
    (hR : Function.Bijective R) (C₀ : LinearCode F P) :
    2 * finrank F C₀ * Fintype.card U ≤
      finrank F (tannerCode R C₀) + Fintype.card P * Fintype.card U := by
  have hk : finrank F C₀ ≤ Fintype.card P := by
    simpa using Submodule.finrank_le C₀
  rcases isEmpty_or_nonempty P with hP | ⟨⟨p⟩⟩
  · have h0 : finrank F C₀ = 0 := by
      rw [Fintype.card_eq_zero (α := P)] at hk
      omega
    simp [h0]
  have : Finite V := Finite.of_injective (fun v ↦ R (v, p)) fun a b h ↦
    congrArg Prod.fst (hR.injective h)
  have := Fintype.ofFinite V
  have hV : Fintype.card V = Fintype.card U := by
    have h := Fintype.card_congr (Equiv.ofBijective R hR)
    rw [Fintype.card_prod, Fintype.card_prod] at h
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨p⟩) h
  have hq : finrank F ((P → F) ⧸ C₀) = Fintype.card P - finrank F C₀ := by
    have h := C₀.finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    omega
  set Φ := tannerCheckMap R C₀
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange : finrank F (LinearMap.range Φ) ≤
      (Fintype.card U + Fintype.card V) * (Fintype.card P - finrank F C₀) := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      smul_eq_mul, hq]
  rw [← tannerCode_eq_ker, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at hrn
  rw [hV] at hrange
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card P = finrank F C₀ + m := ⟨_, (Nat.add_sub_of_le hk).symm⟩
  rw [hm, Nat.add_sub_cancel_left] at hrange
  rw [hm] at hrn ⊢
  nlinarith

end TauCeti
