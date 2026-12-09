/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic

import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact

/-!
# Dimension shifting for `Tor` over a ring

Let `0 → N₁ → N₂ → N₃ → 0` be a short exact sequence of left modules over a ring `A` and `M` a
right `A`-module. If `Tor_{n+1}^A(M, N₂)` vanishes and `Tor_n^A(M, N₁ → N₂)` is zero, then the
connecting map of the long exact sequence of `Tor` in the left module identifies
`Tor_{n+1}^A(M, N₃)` with `Tor_n^A(M, N₁)` as abelian groups
(`CategoryTheory.ShortComplex.ShortExact.nonempty_balancedTorSuccAddEquiv`). When `N₂` is
projective, both hypotheses hold in every degree `n ≥ 1`, so `Tor` can be computed one step at a
time along a periodic resolution, as over the dual numbers `k[ε] = k[x] ⧸ (x²)`.

The statement is the one-object case of the corresponding fact for modules over a preadditive
category (`CategoryTheory.ShortComplex.ShortExact.isIso_torConnectingObj`), transported along the
comparison `TauCeti.balancedTorForgetIso` of `BalancedTor` with `TauCeti.ModCat.tor` over
`SingleObj Aᵐᵒᵖ`, which identifies the underlying abelian groups.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u t

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti

variable {R : Type t} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]
  {S : ShortComplex (ModuleCat.{v} A)}

/-- **Dimension shifting for `Tor` over a ring.** For a short exact sequence `S` of left modules,
if `Tor_{n+1}^A(M, S.X₂)` vanishes and `Tor_n^A(M, S.f)` is zero, then `Tor_{n+1}^A(M, S.X₃)` and
`Tor_n^A(M, S.X₁)` are isomorphic abelian groups, through the connecting map of the long exact
sequence of `Tor` in the left module. -/
theorem nonempty_balancedTorSuccAddEquiv (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    Nonempty ((((BalancedTor R A (n + 1)).obj M).obj S.X₃) ≃+
      (((BalancedTor R A n).obj M).obj S.X₁)) := by
  let V := (moduleCatEquivModCat.{v} A).functor
  let G := (moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M
  let e (m : ℕ) := (balancedTorForgetIso R A m).app M
  have hS' : (S.map V).ShortExact := hS.map_of_exact V
  have h₂' : IsZero (((ModCat.tor (n + 1)).obj G).obj (V.obj S.X₂)) :=
    (isZero_balancedTor_obj_obj_iff R A (n + 1) M S.X₂).1 h₂
  -- The comparison `e n` is natural in the left module, so it carries `hf` to `ModCat.tor`.
  have hf' : ((ModCat.tor n).obj G).map (V.map S.f) = 0 := by
    have h : (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map
        (((BalancedTor R A n).obj M).map S.f) ≫ (e n).hom.app S.X₂ =
          (e n).hom.app S.X₁ ≫ ((ModCat.tor n).obj G).map (V.map S.f) :=
      (e n).hom.naturality S.f
    rw [hf, Functor.map_zero, zero_comp] at h
    rw [← cancel_epi ((e n).hom.app S.X₁), ← h, comp_zero]
  have := hS'.isIso_torConnectingObj G n h₂' hf'
  exact ⟨((e (n + 1)).app S.X₃ ≪≫ asIso (hS'.torConnectingObj G n) ≪≫
    ((e n).app S.X₁).symm).addCommGroupIsoToAddEquiv⟩

end CategoryTheory.ShortComplex.ShortExact
