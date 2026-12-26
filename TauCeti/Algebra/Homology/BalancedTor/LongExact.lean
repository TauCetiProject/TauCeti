/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact

import Mathlib.Algebra.Category.Grp.Zero

/-!
# Dimension shifting for `Tor` over a ring

Let `0 → N₁ → N₂ → N₃ → 0` be a short exact sequence of left modules over a ring `A` and `M` a
right `A`-module. If `Tor_{n+1}^A(M, N₂)` vanishes and `Tor_n^A(M, N₁ → N₂)` is zero, then the
connecting map of the long exact sequence of `Tor` in the left module identifies the underlying
abelian groups of `Tor_{n+1}^A(M, N₃)` and `Tor_n^A(M, N₁)`
(`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso`, whose underlying map is described by
`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso_hom`). When `N₂` is projective, both
hypotheses hold in every degree `n ≥ 1`, so `Tor` can be computed one step at a time along a
periodic resolution, as over the dual numbers `k[ε] = k[x] ⧸ (x²)`.

Two consequences of the long exact sequence only involve the vanishing of terms. If
`Tor_{n+1}^A(M, N₂)` and `Tor_n^A(M, N₁)` vanish, then so does `Tor_{n+1}^A(M, N₃)`
(`CategoryTheory.ShortComplex.ShortExact.isZero_balancedTor_succ_X₃`). If `Tor_n^A(M, N₁)`
vanishes, and `Tor_{n-1}^A(M, N₁)` as well if `n > 0`, then `N₂ → N₃` induces an isomorphism on
`Tor_n^A(M, -)`
(`CategoryTheory.ShortComplex.ShortExact.isIso_balancedTor_map_g`).

The connecting map is the one of the corresponding long exact sequence for modules over a
preadditive category (`CategoryTheory.ShortComplex.ShortExact.torConnectingObj`, an isomorphism by
`CategoryTheory.ShortComplex.ShortExact.isIso_torConnectingObj`), transported along the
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

/-- Under the hypotheses of `balancedTorSuccIso`, the connecting map of `Tor` for the image of `S`
in modules over `SingleObj Aᵐᵒᵖ` is an isomorphism. -/
private theorem isIso_torConnectingObj_map (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    IsIso ((hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
      ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n) := by
  let V := (moduleCatEquivModCat.{v} A).functor
  let G := (moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M
  have h₂' : IsZero (((ModCat.tor (n + 1)).obj G).obj (V.obj S.X₂)) :=
    (isZero_balancedTor_obj_obj_iff R A (n + 1) M S.X₂).1 h₂
  -- The comparison is natural in the left module, so it carries `hf` to `ModCat.tor`.
  have hf' : ((ModCat.tor n).obj G).map (V.map S.f) = 0 := by
    refine (NatIso.naturality_1 ((balancedTorForgetIso R A n).app M) S.f).symm.trans ?_
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map, hf,
      Functor.map_zero, zero_comp, comp_zero]
  exact (hS.map_of_exact V).isIso_torConnectingObj G n h₂' hf'

/-- **Dimension shifting for `Tor` over a ring.** For a short exact sequence `S` of left modules,
if `Tor_{n+1}^A(M, S.X₂)` vanishes and `Tor_n^A(M, S.f)` is zero, then the connecting map of the
long exact sequence of `Tor` in the left module is an isomorphism of the underlying abelian groups
of `Tor_{n+1}^A(M, S.X₃)` and `Tor_n^A(M, S.X₁)`. The connecting map is the one for modules over
`SingleObj Aᵐᵒᵖ`, read through the comparison `TauCeti.balancedTorForgetIso`
(`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso_hom`). -/
def balancedTorSuccIso (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (((BalancedTor R A (n + 1)).obj M).obj S.X₃) ≅
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (((BalancedTor R A n).obj M).obj S.X₁) :=
  haveI := isIso_torConnectingObj_map hS M n h₂ hf
  ((balancedTorForgetIso R A (n + 1)).app M).app S.X₃ ≪≫
    asIso ((hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
      ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n) ≪≫
    (((balancedTorForgetIso R A n).app M).app S.X₁).symm

/-- The isomorphism `balancedTorSuccIso` is the connecting map of `Tor` over `SingleObj Aᵐᵒᵖ`,
conjugated by the comparisons `TauCeti.balancedTorForgetIso` in degrees `n + 1` and `n`. -/
theorem balancedTorSuccIso_hom (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    (hS.balancedTorSuccIso M n h₂ hf).hom =
      ((balancedTorForgetIso R A (n + 1)).hom.app M).app S.X₃ ≫
        (hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
          ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n ≫
        ((balancedTorForgetIso R A n).inv.app M).app S.X₁ :=
  (rfl)

/-- For a short exact sequence `S` of left modules, if `Tor_{n+1}^A(M, S.X₂)` and `Tor_n^A(M, S.X₁)`
vanish, then so does `Tor_{n+1}^A(M, S.X₃)`. -/
theorem isZero_balancedTor_succ_X₃ (hS : S.ShortExact) {M : ModuleCat.{v} Aᵐᵒᵖ} {n : ℕ}
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (h₁ : IsZero (((BalancedTor R A n).obj M).obj S.X₁)) :
    IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₃) := by
  have h := ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map_isZero h₁).of_iso
    (hS.balancedTorSuccIso M n h₂ (h₁.eq_of_src _ _))
  exact @ModuleCat.isZero_of_subsingleton _ _ _ (AddCommGrpCat.subsingleton_of_isZero h)

/-- Let `S` be a short exact sequence of left modules. If `Tor_k^A(M, S.X₁)` vanishes for `k = n` and
for `k = n - 1`, the latter only if `n > 0`, then `S.g` induces an isomorphism from
`Tor_n^A(M, S.X₂)` to `Tor_n^A(M, S.X₃)`. -/
theorem isIso_balancedTor_map_g (hS : S.ShortExact) {M : ModuleCat.{v} Aᵐᵒᵖ} {n : ℕ}
    (h : ∀ k ≤ n, n ≤ k + 1 → IsZero (((BalancedTor R A k).obj M).obj S.X₁)) :
    IsIso (((BalancedTor R A n).obj M).map S.g) := by
  let V := (moduleCatEquivModCat.{v} A).functor
  let G := (moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M
  have hE := (hS.map_of_exact V).tor_obj_exact G
  have h' (k : ℕ) (hk : k ≤ n) (hn : n ≤ k + 1) :
      IsZero (((ModCat.tor k).obj G).obj (V.obj S.X₁)) :=
    (isZero_balancedTor_obj_obj_iff R A k M S.X₁).1 (h k hk hn)
  cases n with
  | succ n =>
    rw [← isIso_iff_of_reflects_iso _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
    exact (NatIso.isIso_map_iff ((balancedTorForgetIso R A (n + 1)).app M) S.g).2
      ((hE n).isIso_map' 0 (by decide) ((h' (n + 1) (by lia) (by lia)).eq_of_src _ _)
        ((h' n (by lia) (by lia)).eq_of_tgt _ _))
  | zero =>
    -- In degree zero, `Tor` is the tensor product, which is right exact.
    have := hS.epi_g
    have : Epi (((BalancedTor R A 0).obj M).map S.g) := by
      have h := (asIso (fromBalancedTorZero.{v} R A)).app M
      rw [← NatIso.naturality_2 h S.g]
      infer_instance
    have : Mono ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map
        (((BalancedTor R A 0).obj M).map S.g)) := by
      have hg : Mono (((ModCat.tor 0).obj G).map (V.map S.g)) :=
        ((hE 0).exact 3).mono_g ((h' 0 le_rfl (by lia)).eq_of_src _ _)
      refine ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
        (((Functor.mapArrowFunctor _ _).mapIso ((balancedTorForgetIso R A 0).app M)).app
          (Arrow.mk S.g))).2 hg
    have := (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mono_of_mono_map this
    exact isIso_of_mono_of_epi _

end CategoryTheory.ShortComplex.ShortExact
