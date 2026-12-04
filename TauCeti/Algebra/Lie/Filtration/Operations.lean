/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Order.Floor.Div
public import TauCeti.Algebra.Lie.BaseChange.Basic
public import TauCeti.Algebra.Lie.Filtration.Basic
public import TauCeti.Algebra.Lie.Pi.Basic

/-!
# Constructions of Lie algebra filtrations

This file builds new `TauCeti.LieFiltration`s from old ones, following the constructions of
filtered groups in Green–Tao–Ziegler, *An inverse theorem for the Gowers U^{s+1}[N]-norm*,
Examples 6.13 and 6.14, transposed to Lie algebras.

* `TauCeti.LieFiltration.comap`: the pullback `f⁻¹(F_i)` along a Lie algebra homomorphism `f`.
  Restriction to a Lie subalgebra `S` is the pullback along `LieSubalgebra.incl S`.
* `TauCeti.LieFiltration.map`: the pushforward `f(F_i)` along a Lie algebra homomorphism `f`.
  It keeps a full layer full when `f` is surjective; the quotient by a Lie ideal `I` is the
  pushforward along `LieIdeal.mkQ I`, whose layers pull back to `F_i ⊔ I`.
* `TauCeti.LieFiltration.prod` and `TauCeti.LieFiltration.pi`: the layerwise product
  filtrations on `L × L'` and on `∀ k, L k`.
* `TauCeti.LieFiltration.baseChange`: the layerwise base change `A ⊗[R] F_i` to an
  `R`-algebra `A`, a filtration of the Lie algebra `A ⊗[R] L` over `A`.
* `TauCeti.LieFiltration.rescale`: for a natural-number filtration and `m : ℕ`, the
  filtration `i ↦ F_{⌈i / m⌉}`; for `m ≥ 1` it keeps a full degree-one layer and takes
  degree at most `s` to degree at most `m * s`.
* `TauCeti.LieFiltration.mapIndex`: for an additive map of indices `ν : I → J`, the filtration
  `n ↦ ⨆_{n ≤ ν i} F_i`, which turns a multidegree filtration into its total-degree or
  weighted-degree filtration.

Each construction comes with the evaluation of its layers and with what it does to full and to
vanishing layers, which is what records the degree of the new filtration.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace LieFiltration

variable {I R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L']

section Functoriality

variable [Preorder I] [Add I]

/-- The pullback of a filtration along a Lie algebra homomorphism: layer `i` is the preimage of
`F.layer i`. -/
def comap (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L') : LieFiltration I R L where
  layer i := (F.layer i).comap (f : L →ₗ[R] L')
  antitone _ _ hij := Submodule.comap_mono (F.antitone hij)
  lie_mem {_ _ x y} hx hy := by
    rw [Submodule.mem_comap, LieHom.coe_toLinearMap, LieHom.map_lie]
    exact F.lie_mem hx hy

/-- The layers of a pullback filtration are preimages of the original layers. -/
@[simp] theorem comap_layer (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L') (i : I) :
    (F.comap f).layer i = (F.layer i).comap (f : L →ₗ[R] L') := (rfl)

/-- Pulling back along the identity does nothing. -/
@[simp] theorem comap_id (F : LieFiltration I R L) : F.comap LieHom.id = F := by
  ext i x : 3
  simp

/-- Pulling back along a composite is pulling back twice. -/
theorem comap_comp {L'' : Type*} [LieRing L''] [LieAlgebra R L''] (g : L' →ₗ⁅R⁆ L'')
    (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L'') : F.comap (g.comp f) = (F.comap g).comap f := by
  ext i : 2
  rw [comap_layer, comap_layer, comap_layer, LieHom.toLinearMap_comp, Submodule.comap_comp]

/-- Pulling back along an injective homomorphism keeps a vanishing layer zero. -/
theorem comap_layer_eq_bot (f : L →ₗ⁅R⁆ L') (hf : Function.Injective f)
    (F : LieFiltration I R L') {i : I} (hi : F.layer i = ⊥) : (F.comap f).layer i = ⊥ := by
  rw [comap_layer, hi, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot_of_injective hf

/-- Pulling back keeps a full layer full. -/
theorem comap_layer_eq_top (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L') {i : I}
    (hi : F.layer i = ⊤) : (F.comap f).layer i = ⊤ := by
  rw [comap_layer, hi, Submodule.comap_top]

/-- The pushforward of a filtration along a Lie algebra homomorphism: layer `i` is the image of
`F.layer i`. -/
def map (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L) : LieFiltration I R L' where
  layer i := (F.layer i).map (f : L →ₗ[R] L')
  antitone _ _ hij := Submodule.map_mono (F.antitone hij)
  lie_mem {_ _ _ _} hx hy := by
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨⁅x, y⁆, F.lie_mem hx hy, LieHom.map_lie f x y⟩

/-- The layers of a pushforward filtration are images of the original layers. -/
@[simp] theorem map_layer (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L) (i : I) :
    (F.map f).layer i = (F.layer i).map (f : L →ₗ[R] L') := (rfl)

/-- Pushing forward along the identity does nothing. -/
@[simp] theorem map_id (F : LieFiltration I R L) : F.map LieHom.id = F := by
  ext i x : 3
  simp

/-- Pushing forward along a composite is pushing forward twice. -/
theorem map_comp {L'' : Type*} [LieRing L''] [LieAlgebra R L''] (g : L' →ₗ⁅R⁆ L'')
    (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L) : F.map (g.comp f) = (F.map f).map g := by
  ext i : 2
  rw [map_layer, map_layer, map_layer, LieHom.toLinearMap_comp, Submodule.map_comp]

/-- Pushing forward keeps a vanishing layer zero. -/
theorem map_layer_eq_bot (f : L →ₗ⁅R⁆ L') (F : LieFiltration I R L) {i : I}
    (hi : F.layer i = ⊥) : (F.map f).layer i = ⊥ := by
  rw [map_layer, hi, Submodule.map_bot]

/-- Pushing forward along a surjective homomorphism keeps a full layer full. -/
theorem map_layer_eq_top (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f)
    (F : LieFiltration I R L) {i : I} (hi : F.layer i = ⊤) : (F.map f).layer i = ⊤ := by
  rw [map_layer, hi, Submodule.map_top]
  exact LinearMap.range_eq_top_of_surjective _ hf

/-- The layers of the quotient filtration `F.map J.mkQ` by a Lie ideal `J` pull back to
`F.layer i ⊔ J`: they are the images `(F_i + J) / J`. -/
theorem comap_mkQ_map_mkQ_layer (F : LieFiltration I R L) (J : LieIdeal R L) (i : I) :
    ((F.map J.mkQ).layer i).comap (J.mkQ : L →ₗ[R] L ⧸ J) = F.layer i ⊔ J.toSubmodule := by
  rw [map_layer, Submodule.comap_map_eq, ← LieHom.ker_toSubmodule, LieIdeal.mkQ_ker]

end Functoriality

section Prod

variable [Preorder I] [Add I]

/-- The product of two filtrations indexed by the same ordering: layer `i` of `L × L'` is the
product of the two layers `i`. -/
def prod (F : LieFiltration I R L) (G : LieFiltration I R L') : LieFiltration I R (L × L') where
  layer i := (F.layer i).prod (G.layer i)
  antitone _ _ hij := Submodule.prod_mono (F.antitone hij) (G.antitone hij)
  lie_mem hx hy := ⟨F.lie_mem hx.1 hy.1, G.lie_mem hx.2 hy.2⟩

/-- The layers of a product filtration are products of layers. -/
@[simp] theorem prod_layer (F : LieFiltration I R L) (G : LieFiltration I R L') (i : I) :
    (F.prod G).layer i = (F.layer i).prod (G.layer i) := (rfl)

/-- A layer of a product filtration vanishes exactly when both factor layers vanish. -/
theorem prod_layer_eq_bot_iff (F : LieFiltration I R L) (G : LieFiltration I R L') {i : I} :
    (F.prod G).layer i = ⊥ ↔ F.layer i = ⊥ ∧ G.layer i = ⊥ := by
  rw [prod_layer, Submodule.prod_eq_bot_iff]

/-- A layer of a product filtration is full exactly when both factor layers are full. -/
theorem prod_layer_eq_top_iff (F : LieFiltration I R L) (G : LieFiltration I R L') {i : I} :
    (F.prod G).layer i = ⊤ ↔ F.layer i = ⊤ ∧ G.layer i = ⊤ := by
  rw [prod_layer, Submodule.prod_eq_top_iff]

/-- The product of a family of filtrations indexed by the same ordering: layer `i` of
`∀ k, L k` consists of the families whose `k`-th entry lies in layer `i` of the `k`-th
filtration. -/
def pi {κ : Type*} {L : κ → Type*} [∀ k, LieRing (L k)] [∀ k, LieAlgebra R (L k)]
    (F : ∀ k, LieFiltration I R (L k)) : LieFiltration I R (∀ k, L k) where
  layer i := Submodule.pi Set.univ fun k ↦ (F k).layer i
  antitone _ _ hij := Submodule.pi_mono fun k _ ↦ (F k).antitone hij
  lie_mem hx hy k _ := (F k).lie_mem (hx k trivial) (hy k trivial)

/-- The layers of a product filtration of a family are products of layers. -/
@[simp] theorem pi_layer {κ : Type*} {L : κ → Type*} [∀ k, LieRing (L k)]
    [∀ k, LieAlgebra R (L k)] (F : ∀ k, LieFiltration I R (L k)) (i : I) :
    (pi F).layer i = Submodule.pi Set.univ fun k ↦ (F k).layer i := (rfl)

/-- A layer of the product of a family vanishes when every factor layer vanishes. -/
theorem pi_layer_eq_bot {κ : Type*} {L : κ → Type*} [∀ k, LieRing (L k)]
    [∀ k, LieAlgebra R (L k)] (F : ∀ k, LieFiltration I R (L k)) {i : I}
    (hi : ∀ k, (F k).layer i = ⊥) : (pi F).layer i = ⊥ := by
  simp only [pi_layer, hi, Submodule.pi_univ_bot]

/-- A layer of the product of a family is full when every factor layer is full. -/
theorem pi_layer_eq_top {κ : Type*} {L : κ → Type*} [∀ k, LieRing (L k)]
    [∀ k, LieAlgebra R (L k)] (F : ∀ k, LieFiltration I R (L k)) {i : I}
    (hi : ∀ k, (F k).layer i = ⊤) : (pi F).layer i = ⊤ := by
  simp only [pi_layer, hi, Submodule.pi_top]

end Prod

section BaseChange

variable [Preorder I] [Add I] (A : Type*) [CommRing A] [Algebra R A]

/-- The base change of a filtration to an `R`-algebra `A`: layer `i` of the Lie algebra
`A ⊗[R] L` over `A` is `A ⊗[R] F.layer i`. -/
def baseChange (F : LieFiltration I R L) : LieFiltration I A (A ⊗[R] L) where
  layer i := (F.layer i).baseChange A
  antitone _ _ hij := Submodule.baseChange_mono A (F.antitone hij)
  lie_mem hx hy := Submodule.lie_mem_baseChange F.lie_mem hx hy

/-- The layers of a base-changed filtration are base changes of layers. -/
@[simp] theorem baseChange_layer (F : LieFiltration I R L) (i : I) :
    (F.baseChange A).layer i = (F.layer i).baseChange A := (rfl)

/-- Base change keeps a vanishing layer zero. -/
theorem baseChange_layer_eq_bot (F : LieFiltration I R L) {i : I} (hi : F.layer i = ⊥) :
    (F.baseChange A).layer i = ⊥ := by
  rw [baseChange_layer, hi, Submodule.baseChange_bot]

/-- Base change keeps a full layer full. -/
theorem baseChange_layer_eq_top (F : LieFiltration I R L) {i : I} (hi : F.layer i = ⊤) :
    (F.baseChange A).layer i = ⊤ := by
  rw [baseChange_layer, hi, Submodule.baseChange_top]

end BaseChange

section Rescale

/-- Rounded-up division by `m` is subadditive. -/
private theorem add_ceilDiv_le (i j m : ℕ) : (i + j) ⌈/⌉ m ≤ i ⌈/⌉ m + j ⌈/⌉ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [ceilDiv_le_iff_le_mul hm, mul_add]
  exact add_le_add (le_smul_ceilDiv hm) (le_smul_ceilDiv hm)

/-- The rescaling of a natural-number filtration by `m`: layer `i` is `F.layer ⌈i / m⌉`. For
`m = 0` every layer is `F.layer 0`. -/
def rescale (m : ℕ) (F : LieFiltration ℕ R L) : LieFiltration ℕ R L where
  layer i := F.layer (i ⌈/⌉ m)
  antitone i j hij := by
    refine F.antitone ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    exact (gc_mul_ceilDiv hm).monotone_l hij
  lie_mem {i j _ _} hx hy := F.antitone (add_ceilDiv_le i j m) (F.lie_mem hx hy)

/-- Layer `i` of the rescaled filtration is layer `⌈i / m⌉` of the original one. -/
@[simp] theorem rescale_layer (m : ℕ) (F : LieFiltration ℕ R L) (i : ℕ) :
    (F.rescale m).layer i = F.layer (i ⌈/⌉ m) := (rfl)

/-- Rescaling by `1` does nothing. -/
@[simp] theorem rescale_one (F : LieFiltration ℕ R L) : F.rescale 1 = F := by
  ext i : 2
  rw [rescale_layer, ceilDiv_one]

/-- For `m ≥ 1`, layer `m * k` of the rescaled filtration is layer `k` of the original one. -/
theorem rescale_layer_mul {m : ℕ} (hm : 0 < m) (F : LieFiltration ℕ R L) (k : ℕ) :
    (F.rescale m).layer (m * k) = F.layer k := by
  rw [rescale_layer, ← smul_eq_mul, smul_ceilDiv hm]

/-- For `m ≥ 1`, rescaling keeps the degree-one layer. -/
theorem rescale_layer_one {m : ℕ} (hm : 0 < m) (F : LieFiltration ℕ R L) :
    (F.rescale m).layer 1 = F.layer 1 := by
  rw [rescale_layer, Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel_left, Nat.div_self hm]

/-- For `m ≥ 1`, rescaling a filtration of degree at most `s` by `m` gives a filtration of degree
at most `m * s`. -/
theorem rescale_layer_mul_add_one_eq_bot {m : ℕ} (hm : 0 < m) (F : LieFiltration ℕ R L)
    {s : ℕ} (hs : F.layer (s + 1) = ⊥) : (F.rescale m).layer (m * s + 1) = ⊥ := by
  have hceil : (m * s + 1) ⌈/⌉ m = s + 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div, show m * s + 1 + m - 1 = m * s + m by omega,
      ← Nat.mul_succ, Nat.mul_div_cancel_left _ hm]
  rw [rescale_layer, hceil, hs]

end Rescale

section MapIndex

variable {J : Type*} [Preorder I] [Add I] [Preorder J] [Add J] [AddLeftMono J] [AddRightMono J]

/-- Reindexing a filtration along an additive map `ν : I → J`: layer `n` is the supremum of the
layers `F.layer i` with `n ≤ ν i`. With `ν` the total degree, or a weighted degree, of a
multidegree this is the total-degree, or weighted-degree, filtration. -/
def mapIndex (ν : I →ₙ+ J) (F : LieFiltration I R L) : LieFiltration J R L where
  layer n := ⨆ (i : I) (_ : n ≤ ν i), F.layer i
  antitone _ _ hmn := iSup₂_mono' fun i hi ↦ ⟨i, hmn.trans hi, le_rfl⟩
  lie_mem {m n x y} hx hy := by
    induction hx using Submodule.iSup_induction' with
    | mem i x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hi x hx =>
        induction hy using Submodule.iSup_induction' with
        | mem j y hy =>
          induction hy using Submodule.iSup_induction' with
          | mem hj y hy =>
            refine Submodule.mem_iSup_of_mem (i + j) (Submodule.mem_iSup_of_mem ?_ ?_)
            · rw [map_add]
              exact add_le_add hi hj
            · exact F.lie_mem hx hy
          | zero => simp
          | add _ _ _ _ h₁ h₂ => simpa only [lie_add] using add_mem h₁ h₂
        | zero => simp
        | add _ _ _ _ h₁ h₂ => simpa only [lie_add] using add_mem h₁ h₂
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simpa only [add_lie] using add_mem h₁ h₂
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simpa only [add_lie] using add_mem h₁ h₂

/-- Layer `n` of a reindexed filtration is the supremum of the layers `i` with `n ≤ ν i`. -/
@[simp] theorem mapIndex_layer (ν : I →ₙ+ J) (F : LieFiltration I R L) (n : J) :
    (F.mapIndex ν).layer n = ⨆ (i : I) (_ : n ≤ ν i), F.layer i := (rfl)

/-- Each layer `i` lies in every layer `n ≤ ν i` of the reindexed filtration. -/
theorem layer_le_mapIndex_layer (ν : I →ₙ+ J) (F : LieFiltration I R L) {i : I} {n : J}
    (h : n ≤ ν i) : F.layer i ≤ (F.mapIndex ν).layer n :=
  le_iSup₂_of_le i h le_rfl

/-- A layer of the reindexed filtration vanishes exactly when every layer it collects does. -/
theorem mapIndex_layer_eq_bot_iff (ν : I →ₙ+ J) (F : LieFiltration I R L) {n : J} :
    (F.mapIndex ν).layer n = ⊥ ↔ ∀ i, n ≤ ν i → F.layer i = ⊥ := by
  simp only [mapIndex_layer, iSup_eq_bot]

end MapIndex

end LieFiltration

end TauCeti
