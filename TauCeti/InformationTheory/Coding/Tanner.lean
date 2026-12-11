/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.InformationTheory.Coding.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi

/-!
# Tanner codes

Let `U` be a set of left vertices, `V` a set of right vertices and `P` a set of `D` ports. The
coordinates are the left ports `U × P`. A map `R : V × P → U × P` tells which coordinates each
right vertex reads: port `j` of the right vertex `v` reads the coordinate `R (v, j)`. An arbitrary
map `R` can let several right ports read one coordinate, or let no right port read it. When `R`
is bijective, it identifies the left ports with the right ports, and these ports are the edges
of a bipartite multigraph: the edge `R (v, j) = (u, i)` joins port `i` of `u` and port `j` of
`v`. Given an inner code `C₀` on the ports, the Tanner code consists of the words on `U × P`
whose restriction to the `D` coordinates at every vertex, read along the ports, lies in `C₀`.

Let `n` be the number of left vertices. When `R` is injective, there are at most `n` right
vertices (for `D ≥ 1`), the Tanner code has length `D n`, and each vertex imposes at most
`D - k₀` independent conditions, where `k₀` is the dimension of `C₀`. This gives the dimension
bound `2 k₀ n ≤ dim + D n` in all cases, that is, the dimension of the Tanner code is at least
`2 k₀ n - D n`. When `D n > 0`, its rate is therefore at least `2 r₀ - 1` with `r₀ = k₀ / D`.

## Main definitions

* `TauCeti.tannerCode R C₀`: the Tanner code of `R` with inner code `C₀`.

## Main statements

* `TauCeti.mem_tannerCode`: a word lies in the Tanner code exactly when its restrictions at all
  left and all right vertices lie in `C₀`.
* `TauCeti.finrank_quotient_tannerCode_le`: the codimension of the Tanner code is at most
  `|U| + |V|` times the codimension of `C₀`, for every `R`.
* `TauCeti.two_mul_finrank_mul_card_le_finrank_tannerCode_add_card_mul_card`: the rate bound
  `2 k₀ n ≤ dim (tannerCode R C₀) + D n` for injective `R`.

## References

* Daniel A. Spielman, *Spectral and Algebraic Graph Theory*, incomplete draft dated April 2,
  2025, Sections 29.2 and 29.3 (p. 238) and Section 29.6 (pp. 241-242).
-/

public section

namespace TauCeti

variable {F U V P : Type*}

section Semiring

variable [Semiring F]

/-- The Tanner code of `R : V × P → U × P` with inner code `C₀`: the words `x : U × P → F` on
the left ports such that, at every left vertex `u` and at every right vertex `v`, the word read
along the ports, `i ↦ x (u, i)` and `j ↦ x (R (v, j))`, lies in `C₀`. -/
def tannerCode (R : V × P → U × P) (C₀ : LinearCode F P) : LinearCode F (U × P) :=
  (⨅ u : U, C₀.comap (LinearMap.funLeft F F fun i : P ↦ (u, i))) ⊓
    ⨅ v : V, C₀.comap (LinearMap.funLeft F F fun j : P ↦ R (v, j))

/-- A word lies in the Tanner code exactly when the word read along the ports at every left
vertex and at every right vertex lies in the inner code. -/
@[simp]
theorem mem_tannerCode {R : V × P → U × P} {C₀ : LinearCode F P} {x : U × P → F} :
    x ∈ tannerCode R C₀ ↔
      (∀ u, (fun i ↦ x (u, i)) ∈ C₀) ∧ ∀ v, (fun j ↦ x (R (v, j))) ∈ C₀ := by
  have h (f : P → U × P) : LinearMap.funLeft F F f x = fun i ↦ x (f i) :=
    funext fun i ↦ LinearMap.funLeft_apply F F f x i
  simp only [tannerCode, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, h]

/-- The Tanner code with the whole space as inner code is the whole space. -/
@[simp]
theorem tannerCode_top (R : V × P → U × P) : tannerCode R (⊤ : LinearCode F P) = ⊤ := by
  simp [tannerCode]

/-- The Tanner code with the zero code as inner code is the zero code. -/
@[simp]
theorem tannerCode_bot (R : V × P → U × P) : tannerCode R (⊥ : LinearCode F P) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ funext fun e ↦ ?_
  exact congr_fun ((Submodule.mem_bot F).1 ((mem_tannerCode.1 hx).1 e.1)) e.2

/-- The Tanner code is monotone in the inner code. -/
theorem tannerCode_mono (R : V × P → U × P) : Monotone (tannerCode (F := F) R) :=
  fun _ _ h ↦ inf_le_inf (iInf_mono fun _ ↦ Submodule.comap_mono h)
    (iInf_mono fun _ ↦ Submodule.comap_mono h)

end Semiring

section DivisionRing

variable [DivisionRing F]

/-- The Tanner code is the kernel of the map that sends a word to the classes modulo `C₀` of
the words read along the ports at all left and all right vertices. -/
private theorem ker_pi_mkQ_comp_funLeft (R : V × P → U × P) (C₀ : LinearCode F P) :
    LinearMap.ker (LinearMap.pi fun w : U ⊕ V ↦ C₀.mkQ ∘ₗ LinearMap.funLeft F F
      (Sum.elim (fun u i ↦ (u, i)) (fun v j ↦ R (v, j)) w)) = tannerCode R C₀ := by
  simp only [LinearMap.ker_pi, LinearMap.ker_comp, Submodule.ker_mkQ, iInf_sum, Sum.elim_inl,
    Sum.elim_inr, tannerCode]

/-- If the inner code has infinite codimension, the codimension of the Tanner code has `finrank`
equal to `0`: it is infinite as well when there is a left vertex, and `0` otherwise. -/
private theorem finrank_quotient_tannerCode_eq_zero (R : V × P → U × P) (C₀ : LinearCode F P)
    (hQ : ¬Module.Finite F ((P → F) ⧸ C₀)) :
    Module.finrank F ((U × P → F) ⧸ tannerCode R C₀) = 0 := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have := (Submodule.mkQ_surjective (tannerCode R C₀)).subsingleton
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨u⟩ := hU
  refine Module.finrank_of_not_finite fun h ↦ hQ ?_
  let f := C₀.mkQ ∘ₗ LinearMap.funLeft F F fun i : P ↦ (u, i)
  have hle : tannerCode R C₀ ≤ LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact inf_le_left.trans (iInf_le _ u)
  have hf : Function.Surjective f := (Submodule.mkQ_surjective C₀).comp
    (LinearMap.funLeft_surjective_of_injective F F _ (Prod.mk_right_injective u))
  refine Module.Finite.of_surjective ((tannerCode R C₀).liftQ f hle)
    (Function.Surjective.of_comp (g := (tannerCode R C₀).mkQ) ?_)
  rwa [← LinearMap.coe_comp, Submodule.liftQ_mkQ]

/-- The codimension of the Tanner code is at most `|U| + |V|` times the codimension of the
inner code: every vertex imposes the conditions that cut out `C₀`. -/
theorem finrank_quotient_tannerCode_le [Fintype U] [Fintype V]
    (R : V × P → U × P) (C₀ : LinearCode F P) :
    Module.finrank F ((U × P → F) ⧸ tannerCode R C₀) ≤
      (Fintype.card U + Fintype.card V) * Module.finrank F ((P → F) ⧸ C₀) := by
  by_cases hQ : Module.Finite F ((P → F) ⧸ C₀)
  swap
  · rw [finrank_quotient_tannerCode_eq_zero R C₀ hQ]
    exact Nat.zero_le _
  rw [← ker_pi_mkQ_comp_funLeft, (LinearMap.quotKerEquivRange _).finrank_eq]
  refine (Submodule.finrank_le _).trans_eq ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    smul_eq_mul]

/-- The rate bound for Tanner codes: for injective `R` with `n` left vertices and `D` ports, and
an inner code `C₀` of dimension `k₀`, the Tanner code satisfies `2 k₀ n ≤ dim + D n`. So its
dimension is at least `2 k₀ n - D n`. When `D n > 0`, its rate is at least `2 r₀ - 1` with
`r₀ = k₀ / D`. -/
theorem two_mul_finrank_mul_card_le_finrank_tannerCode_add_card_mul_card [Fintype U] [Fintype P]
    {R : V × P → U × P} (hR : Function.Injective R) (C₀ : LinearCode F P) :
    2 * Module.finrank F C₀ * Fintype.card U ≤
      Module.finrank F (tannerCode R C₀) + Fintype.card P * Fintype.card U := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hk := Submodule.finrank_le C₀
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero] at hk
    simp [Nat.le_zero.mp hk]
  have : Finite (V × P) := Finite.of_injective R hR
  have : Finite V := Finite.prod_left P
  let _ : Fintype V := Fintype.ofFinite V
  have hV : Fintype.card V ≤ Fintype.card U := by
    have h := Fintype.card_le_of_injective R hR
    rw [Fintype.card_prod, Fintype.card_prod] at h
    exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
  have h₁ := finrank_quotient_tannerCode_le R C₀
  have h₂ := Submodule.finrank_quotient_add_finrank (tannerCode R C₀)
  have h₃ := Submodule.finrank_quotient_add_finrank C₀
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h₂
  rw [Module.finrank_fintype_fun_eq_card] at h₃
  have h₄ := Nat.mul_le_mul_right (Module.finrank F ((P → F) ⧸ C₀)) hV
  rw [← h₃] at h₂ ⊢
  nlinarith

end DivisionRing

end TauCeti
