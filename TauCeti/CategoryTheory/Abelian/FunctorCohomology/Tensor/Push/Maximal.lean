/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push.BaseChange
public import TauCeti.RingTheory.Localization.EventuallyOne
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Flat.Localization

/-!
# Maximal divisibility relations preserving a cohomology class

Let `A` be a perfect `S`-algebra. A map of `S`-algebras `ψ : A → B` induces a relation on `A`,
`x ≼ y` when `ψ x` divides `ψ y`. Given a nonzero class in `Ext` with coefficients tensored with
`A`, for a functor with flat base change, consider the maps to perfect `S`-algebras along which the
pushed class stays nonzero. Every chain of such relations is realized by one map, into a reduced
product of the targets, so Zorn's lemma gives a map preserving the class whose relation is
maximal. This is the first step of the proof of almost descent for perfect algebras, where
maximality is then used to show that divisibility in the image is total.

* `TauCeti.exists_maximal_tensorPush_ne_zero`: a maximal divisibility relation among the maps that
  preserve a nonzero class.

## Provenance

Adapted from `New.Variety.exists_tensorPush_ne_zero_of_isChain` and
`New.Variety.exists_maximal_tensorPush_ne_zero` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe t u v

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor
open TauCeti.Abelian Filter TensorProduct
open scoped ChangeOfRings

namespace TauCeti

variable {C : Type v} [Category C] [HasExt.{t} (C ⥤ AddCommGrpCat.{u})]
  {S A : Type u} [CommRing S] [CommRing A] [Algebra S A]
  (K : C ⥤ AddCommGrpCat.{u}) (Φ : C ⥤ ModuleCat.{u} S) (n : ℕ)

/-- Transport from the `Ext` group with its scalar action to the group with explicit tensor
coefficients carries scalar multiplication to tensor pushforward along multiplication. -/
private theorem tensorPush_mulLeft {V : Type u} [CommRing V] [Algebra S V]
    (s : V) (x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) K n) :
    tensorPush K Φ n (LinearMap.mulLeft S s)
      ((ExtWithAction.toExt _ x).comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom) (add_zero n)) =
    (ExtWithAction.toExt _ (s • x)).comp
      (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom) (add_zero n) := by
  -- Both sides are `extBaseChange` of `s ⊗ₜ x = 1 ⊗ₜ (s • x)` with coefficients `V`.
  have hs : (LinearMap.toSpanSingleton V V s).restrictScalars S = LinearMap.mulLeft S s :=
    LinearMap.ext fun v ↦ by simp [mul_comm]
  have h₁ : (LinearMap.toSpanSingleton V V (1 : V)).restrictScalars S = LinearMap.id :=
    LinearMap.ext fun v ↦ by simp
  have hst : s ⊗ₜ[V] x = (1 : V) ⊗ₜ[V] (s • x) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [← hs, ← extBaseChange_tmul_comp_scalarExtensionTensorLeftForgetIso.{t} K Φ V (M := V) n s x,
    hst, extBaseChange_tmul_comp_scalarExtensionTensorLeftForgetIso, h₁, tensorPush_id]

/-- If every relabeling in a chain of divisibility relations preserves a cohomology class,
the reduced product preserves it and realizes every relation in the chain. -/
private theorem exists_tensorPush_ne_zero_of_isChain (p : ℕ)
    (hK : HasFlatBaseChange.{t} K) (z : Ext.{t} K (tensorCoeff Φ A) n)
    {c : Set (A → A → Prop)} (hc : IsChain (· ≤ ·) c) (hc₀ : c.Nonempty)
    {B : c → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, PerfectRing (B i) p]
    (ψ : ∀ i, A →ₐ[S] B i) (hψ : ∀ i, tensorPush K Φ n (ψ i).toLinearMap z ≠ 0)
    (heq : ∀ i : c, (i : A → A → Prop) = fun x y ↦ ψ i x ∣ ψ i y) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra S L) (_ : PerfectRing L p)
      (χ : A →ₐ[S] L), tensorPush K Φ n χ.toLinearMap z ≠ 0 ∧
      ∀ s ∈ c, s ≤ fun x y ↦ χ x ∣ χ y := by
  let V := ∀ i, B i
  let l : Filter c := atTop
  let M := Submonoid.eventuallyOne l B
  let L := Localization M
  let Ψ : A →ₐ[S] V := AlgHom.pi ψ
  let χ : A →ₐ[S] L := (IsScalarTower.toAlgHom S V L).comp Ψ
  let x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) K n :=
    (ExtWithAction.toExt _).symm
      ((tensorPush K Φ n Ψ.toLinearMap z).comp
        (Ext.mk₀ (scalarExtensionForgetIso Φ V).inv) (add_zero n))
  have hx : (ExtWithAction.toExt _ x).comp
      (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom) (add_zero n) =
      tensorPush K Φ n Ψ.toLinearMap z := by
    simp [x, Ext.mk₀_comp_mk₀]
  have : l.NeBot := atTop_neBot_iff.mpr ⟨hc₀.to_subtype, hc.directedOn.isDirectedOrder⟩
  refine ⟨L, inferInstance, inferInstance, IsLocalization.eventuallyOne_perfectRing l B L p, χ,
    ?_, ?_⟩
  · intro hχ
    have hzero : (1 : L) ⊗ₜ[V] x = 0 :=
      one_tmul_eq_zero_of_tensorPush_algebraMap
        (hK.bijective V L (Φ.scalarExtension V) n).injective (by
          rw [hx, ← tensorPush_comp]
          exact hχ)
    obtain ⟨s, _, ⟨i, hi⟩, hs⟩ :=
      IsLocalization.eventuallyOne_exists_eval_eq_one_of_one_tmul_eq_zero (l := l) hzero
    have hkill : tensorPush K Φ n (LinearMap.mulLeft S s)
        (tensorPush K Φ n Ψ.toLinearMap z) = 0 := by
      rw [← hx, tensorPush_mulLeft, hs, map_zero, Ext.zero_comp]
    have hfactor : (ψ i).toLinearMap =
        LinearMap.proj i ∘ₗ LinearMap.mulLeft S s ∘ₗ Ψ.toLinearMap := by
      ext y
      simp [hi]
      rfl
    exact hψ i (by rw [hfactor, tensorPush_comp, tensorPush_comp, hkill, map_zero])
  · intro s hs x y hxy
    rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    apply (IsLocalization.eventuallyOne_algebraMap_dvd_iff (l := l) (B := B) (L := L)).2
    filter_upwards [eventually_ge_atTop ⟨s, hs⟩] with i hi
    -- `⟨s, hs⟩ ≤ i` in the chain `c` is `s ≤ i` as relations on `A`
    change s ≤ (i : A → A → Prop) at hi
    rw [heq i] at hi
    exact hi x y hxy

/-- Among divisibility relations induced by maps to perfect algebras which preserve a nonzero
class, there is a maximal one. -/
theorem exists_maximal_tensorPush_ne_zero (p : ℕ) [PerfectRing A p]
    (hK : HasFlatBaseChange.{t} K) {z : Ext.{t} K (tensorCoeff Φ A) n} (hz : z ≠ 0) :
    ∃ m : A → A → Prop,
      Maximal (fun s ↦ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra S B) (_ : PerfectRing B p)
        (ψ : A →ₐ[S] B), tensorPush K Φ n ψ.toLinearMap z ≠ 0 ∧
          s = fun x y ↦ ψ x ∣ ψ y) m := by
  let good : Set (A → A → Prop) := {s | ∃ (B : Type u) (_ : CommRing B) (_ : Algebra S B)
    (_ : PerfectRing B p) (ψ : A →ₐ[S] B), tensorPush K Φ n ψ.toLinearMap z ≠ 0 ∧
      s = fun x y ↦ ψ x ∣ ψ y}
  have hchain (c : Set (A → A → Prop)) (hgood : c ⊆ good) (hc : IsChain (· ≤ ·) c)
      (s₀ : A → A → Prop) (hs₀ : s₀ ∈ c) : ∃ ub ∈ good, ∀ s ∈ c, s ≤ ub := by
    choose B hB hAlg hPerf ψ hψ heq using fun i : c ↦ hgood i.property
    let _ : ∀ i, CommRing (B i) := hB
    let _ : ∀ i, Algebra S (B i) := hAlg
    have : ∀ i, PerfectRing (B i) p := hPerf
    obtain ⟨L, hL, hLS, hLp, χ, hχ, hle⟩ :=
      exists_tensorPush_ne_zero_of_isChain K Φ n p hK z hc ⟨s₀, hs₀⟩ ψ hψ heq
    exact ⟨_, ⟨L, hL, hLS, hLp, χ, hχ, rfl⟩, hle⟩
  obtain ⟨m, _, hm⟩ := zorn_le_nonempty₀ good hchain _
    ⟨A, inferInstance, inferInstance, inferInstance, AlgHom.id S A, by simpa using hz, rfl⟩
  exact ⟨m, hm⟩

end TauCeti
