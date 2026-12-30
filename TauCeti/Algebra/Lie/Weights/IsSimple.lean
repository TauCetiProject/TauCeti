/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.IsSimple
import TauCeti.Algebra.Lie.Killing.Basic

/-!
# Ideals and roots of semisimple Lie algebras

Let `L` be a Lie algebra over a field with nondegenerate Killing form, hence finite-dimensional, and
let `H` be a Cartan subalgebra. An ideal `J` of `L` meeting `H` trivially is zero: `L` is the direct
sum of `J` and its orthogonal complement `J'`, and for `x + x' ∈ H` the component `x ∈ J`
centralizes `H`, so it lies in `H ∩ J = 0`. Hence `H` is contained in `J'`, so `J` centralizes `H`
and lies in `H`.

If the field has characteristic zero, `H` is splitting and `L` is simple, the root system
`LieAlgebra.IsKilling.rootSystem H` is irreducible, so its weight space `H^*` is nontrivial; since
the roots span `H^*`, there is at least one root.

## Main results

* `LieIdeal.eq_bot_of_disjoint_cartan`: an ideal of `L` that meets `H` trivially is zero.
* `TauCeti.LieAlgebra.IsKilling.nonempty_root_of_isSimple`: the type `H.root` of roots is
  nonempty.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieModule

/-- An ideal of a Lie algebra over a field with nondegenerate Killing form that meets a Cartan
subalgebra trivially is zero. -/
theorem LieIdeal.eq_bot_of_disjoint_cartan {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] {J : LieIdeal K L}
    (hJ : Disjoint J.toSubmodule H.toSubmodule) : J = ⊥ := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  -- A vector centralizing `H` normalizes `H`, so it lies in `H`.
  have hself {x : L} (hx : ∀ y ∈ H, ⁅x, y⁆ = 0) : x ∈ H := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff]
    exact fun y hy ↦ by rw [hx y hy]; exact H.zero_mem
  have hcompl := J.isCompl_killingCompl
  have hbracket {x y : L} (hx : x ∈ J) (hy : y ∈ J.killingCompl) : ⁅x, y⁆ = 0 := by
    have : ⁅x, y⁆ ∈ J ⊓ J.killingCompl := ⟨lie_mem_left K L J x y hx, lie_mem_right K L _ x y hy⟩
    rwa [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at this
  have hdecomp (x : L) : ∃ y ∈ J, ∃ z ∈ J.killingCompl, y + z = x :=
    LieSubmodule.mem_sup _ _ x |>.1 (hcompl.sup_eq_top ▸ LieSubmodule.mem_top x)
  have hle {x : L} (hx : x ∈ H) : x ∈ J.killingCompl := by
    obtain ⟨y, hy, z, hz, rfl⟩ := hdecomp x
    have hyH : y ∈ H := hself fun w hw ↦ by
      obtain ⟨y', hy', z', hz', rfl⟩ := hdecomp w
      have h0 : ⁅y + z, y' + z'⁆ = 0 :=
        congrArg Subtype.val (trivial_lie_zero H H ⟨_, hx⟩ ⟨_, hw⟩)
      have hzy : ⁅z, y'⁆ = 0 := by rw [← lie_skew, hbracket hy' hz, neg_zero]
      rw [add_lie, lie_add, lie_add, hbracket hy hz', hzy, add_zero, zero_add] at h0
      have hmem : ⁅y, y'⁆ ∈ J ⊓ J.killingCompl :=
        ⟨lie_mem_left K L J y y' hy, by
          rw [eq_neg_of_add_eq_zero_left h0]
          exact neg_mem (lie_mem_left K L _ z z' hz)⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hmem
      rw [lie_add, hbracket hy hz', hmem, add_zero]
    rwa [Submodule.disjoint_def.1 hJ y hy hyH, zero_add]
  rw [LieSubmodule.eq_bot_iff]
  exact fun x hx ↦ Submodule.disjoint_def.1 hJ x hx (hself fun y hy ↦ hbracket hx (hle hy))

namespace TauCeti.LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- **A simple Lie algebra has a root** with respect to every splitting Cartan subalgebra: its root
system is irreducible, so its weight space `H^*` is nontrivial and spanned by the roots. -/
instance nonempty_root_of_isSimple [IsSimple K L] : Nonempty H.root := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := RootPairing.IsIrreducible.nontrivial (P := rootSystem H)
  have hspan := RootPairing.IsRootSystem.span_root_eq_top (P := rootSystem H)
  rw [Set.range_eq_empty, Submodule.span_empty] at hspan
  exact bot_ne_top hspan

end TauCeti.LieAlgebra.IsKilling
