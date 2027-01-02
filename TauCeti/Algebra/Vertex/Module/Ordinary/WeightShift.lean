/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
import TauCeti.Algebra.Vertex.Module.Identities

/-!
# Modes shift the weights of a weak module

Let `V` be a vertex operator algebra and `M` a weak `V`-module with Virasoro operator
`L(0) = ω₍₁₎`. The commutator formula with `ω₍₁₎`, together with `ω₍₀₎ u = T u` and the
translation law `(T u)₍ₙ₎ = -n u₍ₙ₋₁₎` on `M`, gives
`[L(0), u₍ₙ₎] = (L(0)u)₍ₙ₎ - (n + 1)u₍ₙ₎`. For a homogeneous state `u ∈ V_d`, this becomes
`[L(0), u₍ₙ₎] = (d - n - 1) u₍ₙ₎`. Hence `u₍ₙ₎` maps the weight space `M_α` into
`M_{α + d - n - 1}`.

As a consequence, if `M` has no weight `h - (p + 1)` for `p ∈ ℕ` (for instance if every weight of
`M` lies in `h + ℕ`), every mode of negative degree kills the weight space `M_h`: for `w ∈ M_h`,
`u ∈ V_d` and `p ∈ ℕ`, `u₍d + p₎ w` has weight `h - (p + 1)`. No finiteness or ordinary-module
hypothesis is needed.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.L_zero_ncoeff_field_apply` gives the general
  commutator formula, while `L_zero_ncoeff_field_apply_of_mem_grading` specializes it to
  `L(0) u₍ₙ₎ x = u₍ₙ₎ L(0) x + (d - n - 1) u₍ₙ₎ x` for `u ∈ V_d`.
* `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_apply_mem_weightSpace`:
  `u₍ₙ₎ M_α ⊆ M_{α + d - n - 1}`.
* `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_add_apply_eq_zero_of_mem_weightSpace`: if
  `M` has no weight `h - (p + 1)`, then `u₍d + p₎ w = 0` for `w ∈ M_h`, `u ∈ V_d`, `p ∈ ℕ`;
  `TauCeti.FormalVertexAxioms.WeakModule.weightSpace_sub_add_one_eq_bot` supplies the hypothesis
  when every weight of `M` lies in `h + ℕ`.

* `TauCeti.FormalVertexAxioms.WeakModule.mode_mapsTo_genEigenspace`: every fixed generalized
  depth is preserved, without an ordinary-module hypothesis.

## References

* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, §3: the degree of `v(m)` is `wt v - m - 1`, and the proof of
  Proposition 3.3 uses that `L(0)` separates the graded pieces of a module.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] {A : VertexOperatorAlgebraAxioms K V} (B : A.WeakModule M)

/-- The bracket of `L(0)` with a mode:
`L(0) (u₍ₙ₎ x) = (L(0)u)₍ₙ₎ x + u₍ₙ₎ L(0)x - (n + 1)u₍ₙ₎ x`. -/
theorem L_zero_ncoeff_field_apply (u : V) (n : ℤ) (x : M) :
    B.L 0 (((B.field u)[[n]]) x) =
      ((B.field (A.L 0 u))[[n]]) x + ((B.field u)[[n]]) (B.L 0 x) -
        ((n + 1 : ℤ) : K) • ((B.field u)[[n]]) x := by
  have hT : ((A.field A.conformalVector)[[0]]) u = A.translation u := by
    rw [← A.L_neg_one_eq_translation, A.L_def, neg_add_cancel]
  have hL : ((A.field A.conformalVector)[[1]]) u = A.L 0 u := by
    rw [A.L_def, zero_add]
  have h := LinearMap.congr_fun (B.lie_ncoeff_one_field A.conformalVector u n) x
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.add_apply, hT, hL, B.ncoeff_field_translation, add_sub_cancel_left,
    LinearMap.smul_apply] at h
  rw [L_def, zero_add, sub_eq_iff_eq_add'.1 h, ← Int.cast_smul_eq_zsmul K]
  push_cast
  module

/-- **The weight of a mode**: for `u ∈ V_d`,
`L(0) u₍ₙ₎ x = u₍ₙ₎ L(0) x + (d - n - 1) u₍ₙ₎ x`. -/
theorem L_zero_ncoeff_field_apply_of_mem_grading {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (n : ℤ) (x : M) :
    B.L 0 (((B.field u)[[n]]) x) =
      ((B.field u)[[n]]) (B.L 0 x) + ((d - n - 1 : ℤ) : K) • ((B.field u)[[n]]) x := by
  rw [B.L_zero_ncoeff_field_apply, A.L_zero_apply hu]
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]
  push_cast
  module

/-- Every fixed generalized depth is preserved by a homogeneous native mode.
The source and target are the actual generalized eigenspaces of the same L(0). -/
theorem mode_mapsTo_genEigenspace {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (h : K) (k : ℕ∞) :
    Set.MapsTo ((B.field u)[[n]]) ((B.L 0).genEigenspace h k)
      ((B.L 0).genEigenspace (h + (d - n - 1 : ℤ)) k) := by
  let T := (B.field u)[[n]]
  let δ : K := (d - n - 1 : ℤ)
  have hc : (B.L 0 - δ • 1).comp T = T.comp (B.L 0) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    dsimp only [T, δ]
    rw [B.L_zero_ncoeff_field_apply_of_mem_grading hu]
    module
  have hs := Module.End.mapsTo_genEigenspace_of_comp T hc h k
  have he : (B.L 0 - δ • 1) - h • 1 = B.L 0 - (h + δ) • 1 := by module
  simpa only [Module.End.genEigenspace_apply, he] using hs

/-- **Modes shift weights**: for `u ∈ V_d`, `u₍ₙ₎` maps `M_α` into `M_{α + d - n - 1}`. -/
theorem ncoeff_field_apply_mem_weightSpace {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ)
    {α : K} {x : M} (hx : x ∈ B.weightSpace α) :
    ((B.field u)[[n]]) x ∈ B.weightSpace (α + (d - n - 1 : ℤ)) := by
  rw [weightSpace_def] at hx ⊢
  exact B.mode_mapsTo_genEigenspace hu n α 1 hx

/-- **Negative-degree modes kill a lowest weight space.** If `M` has no weight `h - (p + 1)`,
then `u₍d + p₎ w = 0` for `w ∈ M_h` and `u ∈ V_d`: the vector has weight `h - (p + 1)`. -/
theorem ncoeff_field_add_apply_eq_zero_of_mem_weightSpace {h : K} {p : ℕ}
    (hbot : B.weightSpace (h - (p + 1)) = ⊥) {w : M} (hw : w ∈ B.weightSpace h)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) :
    ((B.field u)[[d + p]]) w = 0 := by
  have hmem := B.ncoeff_field_apply_mem_weightSpace hu (d + p) hw
  rwa [show h + ((d - (d + p) - 1 : ℤ) : K) = h - (p + 1) by push_cast; ring, hbot,
    Submodule.mem_bot] at hmem

/-- If every weight of `M` lies in `h + ℕ`, then `M` has no weight `h - (p + 1)`. -/
theorem weightSpace_sub_add_one_eq_bot {h : K}
    (hsupp : ∀ α : K, B.weightSpace α ≠ ⊥ → ∃ n : ℕ, α = h + n) (p : ℕ) :
    B.weightSpace (h - (p + 1)) = ⊥ := by
  by_contra hne
  obtain ⟨n, hn⟩ := hsupp _ hne
  have h' : ((n + p + 1 : ℕ) : K) = 0 := by
    push_cast
    linear_combination -hn
  exact absurd (Nat.cast_eq_zero.1 h') (by omega)


end TauCeti.FormalVertexAxioms.WeakModule
