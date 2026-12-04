/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Minimal
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TensorPush
public import TauCeti.RingTheory.Localization.EventuallyOne
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Zorn

/-!
# Maximal divisibility relations preserving a nonzero `tensorPush` class

For `Φ : C ⥤ ModuleCat S` over a commutative ring `S`, an `S`-algebra `A`, and a nonzero class
`z : Extⁿ(K, A ⊗[S] Φ)`, we construct `S`-algebra homomorphisms `ψ : A →ₐ[S] B` maximizing the
divisibility relation `x, y ↦ ψ x ∣ ψ y` while keeping `tensorPush K Φ n ψ.toLinearMap z ≠ 0`, and
deduce total divisibility when two-chart blowup covers are available.

## Main results

* `CategoryTheory.Functor.tensorPush_ne_zero_or_of_prod_exact`: a nonzero class survives along at
  least one projection of a two-chart exact sequence `M → M₁ × M₂ → M₀ → 0`.
* `CategoryTheory.Functor.tensorPush_eventuallyOne_ne_zero`: a class surviving on each `B i`
  survives in `Localization (Submonoid.eventuallyOne l B)` for any nontrivial filter `l`.
* `CategoryTheory.Functor.exists_maximal_dvd_relation_tensorPush_ne_zero`: Zorn existence of a
  maximal divisibility relation preserving a nonzero `tensorPush` class.
* `CategoryTheory.Functor.exists_maximal_dvd_relation_tensorPush_ne_zero_of_perfectRing`:
  specialization to `p`-perfect `S`-algebras via `IsLocalization.eventuallyOne_perfectRing`.
* `CategoryTheory.Functor.exists_tensorPush_ne_zero_and_dvd_total`: existence of `ψ : A →ₐ[S] B`
  preserving a nonzero `tensorPush` class with totally ordered divisibility on its image.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean` (declarations
  `New.Variety.exists_tensorPush_ne_zero_of_isChain`,
  `New.Variety.exists_maximal_tensorPush_ne_zero`,
  `New.Variety.exists_tensorPush_ne_zero_and_dvd_total`).
* O. Gabber and S. Kelly, *Points in algebraic geometry*, J. Pure Appl. Algebra 219 (2015),
  no. 10, 4667–4680.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Section 8.
-/

public section

open CategoryTheory Abelian Filter

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {S : Type w} [CommRing S]
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- If `M → M₁ × M₂ → M₀ → 0` is exact via `i₁.prod i₂` and `g`, `(i₁.prod i₂) ⊗ id` is injective
on `M ⊗[S] Φ(c)` for every `c`, and `Extᵐ(K, M₀ ⊗ Φ)` is subsingleton whenever `m + 1 = n`, then
a nonzero class `x : Extⁿ(K, M ⊗ Φ)` has nonzero push-forward along `i₁` or `i₂`. -/
lemma tensorPush_ne_zero_or_of_prod_exact (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S)
    {n : ℕ} {M M₁ M₂ M₀ : Type w} [AddCommGroup M] [Module S M] [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] [AddCommGroup M₀] [Module S M₀]
    {i₁ : M →ₗ[S] M₁} {i₂ : M →ₗ[S] M₂} {g : M₁ × M₂ →ₗ[S] M₀}
    (h_exact : Function.Exact (i₁.prod i₂) g) (h_surj : Function.Surjective g)
    (h_inj : ∀ c : C, Function.Injective ((i₁.prod i₂).rTensor (Φ.obj c)))
    (h_vanish : ∀ m, m + 1 = n → Subsingleton (Ext.{t} K (tensorCoeff Φ M₀) m))
    {x : Ext.{t} K (tensorCoeff Φ M) n} (hx : x ≠ 0) :
    tensorPush K Φ n i₁ x ≠ 0 ∨ tensorPush K Φ n i₂ x ≠ 0 := by
  refine not_and_or.mp fun ⟨h₁, h₂⟩ ↦
    hx (tensorPush_injective_of_exact K Φ h_exact h_surj h_inj h_vanish ?_)
  have hk : i₁.prod i₂ = LinearMap.inl S M₁ M₂ ∘ₗ i₁ + LinearMap.inr S M₁ M₂ ∘ₗ i₂ := by
    ext <;> simp
  rw [hk, AddMonoidHom.map_add, AddMonoidHom.add_apply, tensorPush_comp, tensorPush_comp,
    h₁, h₂, _root_.map_zero, _root_.map_zero, add_zero, _root_.map_zero]

/-- If `z : Extⁿ(K, A ⊗ Φ)` survives along each `ψ i : A →ₐ[S] B i` and localization kernels of
`tensorPush` are detected by elements of the submonoid, then `z` survives in
`Localization (Submonoid.eventuallyOne l B)` for any nontrivial filter `l`. -/
lemma tensorPush_eventuallyOne_ne_zero (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S)
    {n : ℕ} {A : Type w} [CommRing A] [Algebra S A] {z : Ext.{t} K (tensorCoeff Φ A) n}
    {ι : Type w} (l : Filter ι) [l.NeBot]
    (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)]
    (ψ : ∀ i, A →ₐ[S] B i) (h_ne : ∀ i, tensorPush K Φ n (ψ i).toLinearMap z ≠ 0)
    (hloc : ∀ (V : Type w) [CommRing V] [Algebra S V] (M : Submonoid V)
      (w : Ext.{t} K (tensorCoeff Φ V) n),
      tensorPush K Φ n ((Algebra.linearMap V (Localization M)).restrictScalars S) w = 0 →
        ∃ s : M, tensorPush K Φ n (LinearMap.mulLeft S s.val) w = 0) :
    tensorPush K Φ n (((IsScalarTower.toAlgHom S (∀ i, B i)
      (Localization (Submonoid.eventuallyOne l B))).comp (AlgHom.pi ψ)).toLinearMap) z ≠ 0 := by
  intro h_zero
  have h_comp : tensorPush K Φ n ((Algebra.linearMap (∀ i, B i)
      (Localization (Submonoid.eventuallyOne l B))).restrictScalars S)
      (tensorPush K Φ n (AlgHom.pi ψ).toLinearMap z) = 0 := by
    rw [← tensorPush_comp]; exact h_zero
  obtain ⟨s, hs⟩ := hloc (∀ i, B i) (Submonoid.eventuallyOne l B) _ h_comp
  obtain ⟨i, hi : s.val i = 1⟩ :=
    l.nonempty_of_mem ((Submonoid.mem_eventuallyOne (l := l) (B := B)).mp s.property)
  have h_factor : (ψ i).toLinearMap =
      LinearMap.proj i ∘ₗ LinearMap.mulLeft S s.val ∘ₗ (AlgHom.pi ψ).toLinearMap := by
    ext x; simp [hi]
  apply h_ne i
  rw [h_factor, tensorPush_comp, tensorPush_comp, hs, _root_.map_zero]

/-- Given a nonzero `z : Extⁿ(K, A ⊗ Φ)` and a class `P` of commutative rings containing `A` and
closed under `Submonoid.eventuallyOne` localizations, there is a maximal divisibility relation
`fun x y ↦ ψ x ∣ ψ y` on `A` among `S`-algebra homs `ψ : A →ₐ[S] B` with `P B` keeping `z ≠ 0`. -/
theorem exists_maximal_dvd_relation_tensorPush_ne_zero
    (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) {n : ℕ}
    {A : Type w} [CommRing A] [Algebra S A] {z : Ext.{t} K (tensorCoeff Φ A) n} (hz : z ≠ 0)
    (P : ∀ (B : Type w) [CommRing B], Prop) (hA : P A)
    (hP : ∀ {ι : Type w} (l : Filter ι) [l.NeBot] (B : ι → Type w) [∀ i, CommRing (B i)],
      (∀ i, P (B i)) → P (Localization (Submonoid.eventuallyOne l B)))
    (hloc : ∀ (V : Type w) [CommRing V] [Algebra S V] (M : Submonoid V)
      (w : Ext.{t} K (tensorCoeff Φ V) n),
      tensorPush K Φ n ((Algebra.linearMap V (Localization M)).restrictScalars S) w = 0 →
        ∃ s : M, tensorPush K Φ n (LinearMap.mulLeft S s.val) w = 0) :
    ∃ m : A → A → Prop, Maximal
      (fun s : A → A → Prop ↦ ∃ (B : Type w) (_ : CommRing B) (_ : Algebra S B), P B ∧
        ∃ ψ : A →ₐ[S] B, tensorPush K Φ n ψ.toLinearMap z ≠ 0 ∧ s = fun x y ↦ ψ x ∣ ψ y) m := by
  let good : Set (A → A → Prop) :=
    {s | ∃ (B : Type w) (_ : CommRing B) (_ : Algebra S B), P B ∧
      ∃ ψ : A →ₐ[S] B, tensorPush K Φ n ψ.toLinearMap z ≠ 0 ∧ s = fun x y ↦ ψ x ∣ ψ y}
  have h_chain : ∀ c ⊆ good, IsChain (· ≤ ·) c → ∀ s₀ ∈ c, ∃ ub ∈ good, ∀ s ∈ c, s ≤ ub := by
    intro c hc hc_chain s₀ hs₀; classical
    choose B hR hAlg hPB ψ h_ne h_eq using fun t : c ↦ hc t.property
    let : ∀ t : c, CommRing (B t) := hR; let : ∀ t : c, Algebra S (B t) := hAlg
    have : IsDirectedOrder c := hc_chain.directedOn.isDirectedOrder
    have : Nonempty c := ⟨⟨s₀, hs₀⟩⟩
    let L := Localization (Submonoid.eventuallyOne (atTop : Filter c) B)
    let χ : A →ₐ[S] L := (IsScalarTower.toAlgHom S (∀ t : c, B t) L).comp (AlgHom.pi ψ)
    refine ⟨fun x y ↦ χ x ∣ χ y, ⟨L, inferInstance, inferInstance, hP atTop B hPB, χ,
      tensorPush_eventuallyOne_ne_zero K Φ atTop B ψ h_ne hloc, rfl⟩, fun s hs x y hxy ↦ ?_⟩
    simp only [χ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [IsLocalization.eventuallyOne_algebraMap_dvd_iff (l := (atTop : Filter c)) (B := B) (L := L)]
    exact (eventually_ge_atTop ⟨s, hs⟩).mono fun t ht ↦ by
      have hst : s ≤ (t : A → A → Prop) := ht; rw [h_eq t] at hst; exact hst x y hxy
  obtain ⟨m, -, h_max⟩ := zorn_le_nonempty₀ good h_chain _
    ⟨A, inferInstance, inferInstance, hA, AlgHom.id S A, (tensorPush_id K Φ n z).trans_ne hz, rfl⟩
  exact ⟨m, h_max⟩

/-- Specialization of `exists_maximal_dvd_relation_tensorPush_ne_zero` to `p`-perfect
`S`-algebras, using `IsLocalization.eventuallyOne_perfectRing`. -/
theorem exists_maximal_dvd_relation_tensorPush_ne_zero_of_perfectRing
    (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) {n : ℕ} (p : ℕ)
    {A : Type w} [CommRing A] [Algebra S A] [PerfectRing A p]
    {z : Ext.{t} K (tensorCoeff Φ A) n} (hz : z ≠ 0)
    (hloc : ∀ (V : Type w) [CommRing V] [Algebra S V] (M : Submonoid V)
      (w : Ext.{t} K (tensorCoeff Φ V) n),
      tensorPush K Φ n ((Algebra.linearMap V (Localization M)).restrictScalars S) w = 0 →
        ∃ s : M, tensorPush K Φ n (LinearMap.mulLeft S s.val) w = 0) :
    ∃ m : A → A → Prop, Maximal
      (fun s : A → A → Prop ↦ ∃ (B : Type w) (_ : CommRing B) (_ : Algebra S B), PerfectRing B p ∧
        ∃ ψ : A →ₐ[S] B, tensorPush K Φ n ψ.toLinearMap z ≠ 0 ∧ s = fun x y ↦ ψ x ∣ ψ y) m :=
  exists_maximal_dvd_relation_tensorPush_ne_zero K Φ hz (fun B _ ↦ PerfectRing B p) inferInstance
    (fun l _ B _ hB ↦ by let := hB; exact IsLocalization.eventuallyOne_perfectRing l B _ p) hloc

/-- If every algebra `B` in a localization-closed class `P` admits, for every `f g : B`, two-chart
divisibility covers `B → B₁ × B₂ → M₀ → 0` that remain exact and injective after tensoring with
each `Φ(c)` and satisfy `Extᵐ(K, M₀ ⊗ Φ) = 0` for `m + 1 = n`, then every nonzero class
`z : Extⁿ(K, A ⊗ Φ)` with `P A` survives along some `ψ : A →ₐ[S] B` with `P B` whose image has
totally ordered divisibility. -/
theorem exists_tensorPush_ne_zero_and_dvd_total
    (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) {n : ℕ}
    {A : Type w} [CommRing A] [Algebra S A] {z : Ext.{t} K (tensorCoeff Φ A) n} (hz : z ≠ 0)
    (P : ∀ (B : Type w) [CommRing B], Prop) (hA : P A)
    (hP : ∀ {ι : Type w} (l : Filter ι) [l.NeBot] (B : ι → Type w) [∀ i, CommRing (B i)],
      (∀ i, P (B i)) → P (Localization (Submonoid.eventuallyOne l B)))
    (hloc : ∀ (V : Type w) [CommRing V] [Algebra S V] (M : Submonoid V)
      (w : Ext.{t} K (tensorCoeff Φ V) n),
      tensorPush K Φ n ((Algebra.linearMap V (Localization M)).restrictScalars S) w = 0 →
        ∃ s : M, tensorPush K Φ n (LinearMap.mulLeft S s.val) w = 0)
    (hcharts : ∀ (B : Type w) [CommRing B] [Algebra S B], P B → ∀ f g : B,
      ∃ (B₁ B₂ : Type w) (_ : CommRing B₁) (_ : Algebra S B₁) (_ : CommRing B₂) (_ : Algebra S B₂)
        (M₀ : Type w) (_ : AddCommGroup M₀) (_ : Module S M₀)
        (i₁ : B →ₐ[S] B₁) (i₂ : B →ₐ[S] B₂) (q : B₁ × B₂ →ₗ[S] M₀),
        P B₁ ∧ P B₂ ∧ i₁ g ∣ i₁ f ∧ i₂ f ∣ i₂ g ∧
        Function.Exact (i₁.toLinearMap.prod i₂.toLinearMap) q ∧ Function.Surjective q ∧
        (∀ c : C, Function.Injective ((i₁.toLinearMap.prod i₂.toLinearMap).rTensor (Φ.obj c))) ∧
        (∀ m, m + 1 = n → Subsingleton (Ext.{t} K (tensorCoeff Φ M₀) m))) :
    ∃ (B : Type w) (_ : CommRing B) (_ : Algebra S B), P B ∧
      ∃ ψ : A →ₐ[S] B, tensorPush K Φ n ψ.toLinearMap z ≠ 0 ∧
        ∀ f g : A, ψ f ∣ ψ g ∨ ψ g ∣ ψ f := by
  obtain ⟨_, ⟨B, hR, hAlg, hPB, ψ, hψ, rfl⟩, h_maximal⟩ :=
    exists_maximal_dvd_relation_tensorPush_ne_zero K Φ hz P hA hP hloc
  let : CommRing B := hR; let : Algebra S B := hAlg
  refine ⟨B, hR, hAlg, hPB, ψ, hψ, fun f g ↦ ?_⟩
  obtain ⟨B₁, B₂, hR₁, hAlg₁, hR₂, hAlg₂, M₀, hG₀, hM₀, i₁, i₂, q,
    hP₁, hP₂, h₁, h₂, h_exact, h_surj, h_inj, h_vanish⟩ := hcharts B hPB (ψ f) (ψ g)
  let : CommRing B₁ := hR₁; let : Algebra S B₁ := hAlg₁
  let : CommRing B₂ := hR₂; let : Algebra S B₂ := hAlg₂
  let : AddCommGroup M₀ := hG₀; let : Module S M₀ := hM₀
  have h_or : tensorPush K Φ n (i₁.comp ψ).toLinearMap z ≠ 0 ∨
      tensorPush K Φ n (i₂.comp ψ).toLinearMap z ≠ 0 := by
    simpa only [AlgHom.comp_toLinearMap, tensorPush_comp] using
      tensorPush_ne_zero_or_of_prod_exact K Φ h_exact h_surj h_inj h_vanish hψ
  exact h_or.elim
    (fun h₁_ne ↦ Or.inr <| h_maximal ⟨B₁, hR₁, hAlg₁, hP₁, i₁.comp ψ, h₁_ne, rfl⟩
      (fun _ _ h ↦ map_dvd i₁ h) g f h₁)
    (fun h₂_ne ↦ Or.inl <| h_maximal ⟨B₂, hR₂, hAlg₂, hP₂, i₂.comp ψ, h₂_ne, rfl⟩
      (fun _ _ h ↦ map_dvd i₂ h) f g h₂)

end CategoryTheory.Functor
