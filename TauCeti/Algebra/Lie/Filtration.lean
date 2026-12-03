/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian

/-!
# Descending Lie algebra filtrations

A `TauCeti.LieFiltration` is a descending family of submodules with additive bracket degrees,
as in Green–Tao–Ziegler, *An inverse theorem for the Gowers U^{s+1}[N]-norm*,
Definition 6.8.
`TauCeti.LieFiltration.layerLieIdeal` identifies each layer as a `LieIdeal`
when degree zero is full.
For natural-number indices, `TauCeti.LieFiltration.lie_mem_succ` gives the successor bound,
`TauCeti.LieFiltration.top_central` puts a layer with zero successor in `LieAlgebra.center`
when degree one is full.
-/

public section

namespace TauCeti

/-- An indexed family of submodules, antitone in the index, whose bracket adds indices.
No layer is required to be the whole Lie algebra. -/
structure LieFiltration (I R L : Type*) [Preorder I] [Add I] [CommRing R] [LieRing L]
    [LieAlgebra R L] where
  /-- The submodule at each index. -/
  layer : I → Submodule R L
  /-- A larger index gives a smaller layer. -/
  antitone : Antitone layer
  /-- The bracket of elements from two layers belongs to the layer at the sum of the indices. -/
  lie_mem : ∀ {i j : I} {x y : L}, x ∈ layer i → y ∈ layer j → ⁅x, y⁆ ∈ layer (i + j)

namespace LieFiltration

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Each layer underlies a `LieIdeal` when the term at degree zero is the whole algebra. -/
theorem isLieIdeal {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) (h0 : F.layer 0 = ⊤) (i : I) :
    ∃ J : LieIdeal R L, J.toSubmodule = F.layer i := by
  apply (Submodule.exists_lieSubmodule_coe_eq_iff (L := L) (F.layer i)).mpr
  intro x y hy
  have hx : x ∈ F.layer 0 := h0.symm ▸ Submodule.mem_top
  have hxy : ⁅x, y⁆ ∈ F.layer (0 + i) := F.lie_mem hx hy
  rwa [zero_add] at hxy

/-- The ideal with underlying submodule `F.layer i` when the degree-zero layer
is the whole algebra. -/
noncomputable def layerLieIdeal {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) (h0 : F.layer 0 = ⊤) (i : I) : LieIdeal R L :=
  Classical.choose (F.isLieIdeal h0 i)

/-- The underlying submodule of `layerLieIdeal` is the corresponding filtration layer. -/
@[simp] theorem layerLieIdeal_toSubmodule {I : Type*} [Preorder I] [AddZeroClass I]
    (F : LieFiltration I R L) (h0 : F.layer 0 = ⊤) (i : I) :
    (F.layerLieIdeal h0 i).toSubmodule = F.layer i :=
  Classical.choose_spec (F.isLieIdeal h0 i)

/-- When the degree-one term is the whole algebra, the Lie bracket `⁅x, y⁆` with any `x`
sends each layer into its successor. -/
theorem lie_mem_succ (F : LieFiltration ℕ R L) (h1 : F.layer 1 = ⊤)
    {i : ℕ} (x : L) {y : L} (hy : y ∈ F.layer i) : ⁅x, y⁆ ∈ F.layer (i + 1) := by
  have hx : x ∈ F.layer 1 := h1.symm ▸ Submodule.mem_top
  have hxy : ⁅x, y⁆ ∈ F.layer (1 + i) := F.lie_mem hx hy
  rwa [Nat.add_comm] at hxy

/-- When the degree-one term is the whole algebra, a layer whose successor is zero lies in
`LieAlgebra.center`. In particular this applies at any bound on the degree. -/
theorem top_central (F : LieFiltration ℕ R L) (h1 : F.layer 1 = ⊤)
    {s : ℕ} (hs : F.layer (s + 1) = ⊥) : F.layer s ≤ (LieAlgebra.center R L).toSubmodule := by
  intro y hy
  apply (LieModule.mem_maxTrivSubmodule R L L y).mpr
  intro x
  have hxy : ⁅x, y⁆ ∈ F.layer (s + 1) := F.lie_mem_succ h1 x hy
  rw [hs, Submodule.mem_bot] at hxy
  exact hxy

end LieFiltration

end TauCeti
