/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Basic facts about quotient modules

A surjective linear map `f : M → M₂` sending `p` into `q` induces a surjective map
`M ⧸ p → M₂ ⧸ q`, and the induced map is injective exactly when `f⁻¹(q) ≤ p`. The quotient by a
submodule is torsion-free exactly when the submodule is saturated, that is, contains every element
of which it contains a multiple by a regular scalar. A linear map that vanishes at every `v` with
`Φ v ∈ N` vanishes on the inverse image `Φ⁻¹(N)`, and so descends through the quotient by that
inverse image. A scalar `p` kills the quotient of `V` by `Φ⁻¹(N)` as soon as `Φ` sends every
multiple `p • v` into `N`. When the image of `W` under `d` and `S` span the target and `W` has the
dimension of the quotient by `S`, the onto map `W → N ⧸ S` is injective, so `0` is the only vector
of `W` sent into `S`. Eliminating the first coordinate of an onto map `A : K × E → C` along a
linear form `ℓ` normalizing `A (1, 0)`, then projecting away the line of `A (1, 0)`, leaves an onto
map `E → C'` whose kernel meets any `W₀` on whose product with `K` the map `A` is injective only in
`0`.

## Main results

* `Submodule.mapQ_surjective`: induced maps on quotients preserve surjectivity.
* `Submodule.mapQ_injective_iff`: the map `M ⧸ p → M₂ ⧸ q` induced by `f` is injective exactly
  when `f⁻¹(q) ≤ p`.
* `Submodule.isTorsionFree_quotient_iff`: a submodule has torsion-free quotient if and only if
  it is saturated.
* `Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top`: a linear map restricted to `W`,
  followed by the quotient by `S`, is onto when the image of `W` and `S` span the target.
* `Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq`: if moreover `W` has the dimension of the
  quotient by `S`, then `0` is the only vector of `W` sent into `S`.
* `LinearMap.range_comp_eq_top_and_disjoint_ker`: eliminating the first coordinate of an onto
  map `K × E → C` and projecting away the line of `A (1, 0)` leaves an onto map whose kernel
  meets `W₀` only in `0`.
* `LinearMap.quotientComapEquivOfSupEqTop`: a linear map `f` whose range spans the target together
  with `W` induces an isomorphism `M ⧸ f⁻¹(W) ≃ N ⧸ W`.
* `Submodule.comap_le_ker`: a linear map vanishing at the `v` with `Φ v ∈ N` vanishes on
  `Φ⁻¹(N)`.
* `Submodule.smul_quotient_comap_eq_zero`: if `Φ (p • v) ∈ N` for all `v`, then `p` kills
  `V ⧸ Φ⁻¹(N)`.
-/

public section

namespace Submodule

variable {R M R₂ M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M] [Ring R₂] [AddCommGroup M₂]
  [Module R₂ M₂] {τ₁₂ : R →+* R₂} (p : Submodule R M) (q : Submodule R₂ M₂)

/-- Surjectivity of a linear map implies surjectivity of the map it induces on quotients. -/
theorem mapQ_surjective (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ comap f q) (hf : Function.Surjective f) :
    Function.Surjective (p.mapQ q f h) := by
  rintro ⟨y⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨Quotient.mk x, rfl⟩

/-- The map `M ⧸ p → M₂ ⧸ q` induced by `f` is injective exactly when the inverse image of `q`
under `f` lies in `p`. -/
theorem mapQ_injective_iff (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ comap f q) :
    Function.Injective (p.mapQ q f h) ↔ comap f q ≤ p := by
  rw [← LinearMap.ker_eq_bot, ker_mapQ, ← le_bot_iff, map_le_iff_le_comap, comap_bot, ker_mkQ]

/-- The quotient by a submodule is torsion-free if and only if the submodule contains every
element of which it contains a multiple by a regular scalar. Over a domain the regular scalars
are exactly the nonzero ones, see `isRegular_iff_ne_zero`. -/
theorem isTorsionFree_quotient_iff {S : Submodule R M} :
    Module.IsTorsionFree R (M ⧸ S) ↔ ∀ (c : R) (z : M), IsRegular c → c • z ∈ S → z ∈ S :=
  ⟨fun _ c _ hc ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem S c).mp hc.isSMulRegular _,
    fun hS ↦ ⟨fun c hc ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem S c).mpr (hS c · hc)⟩⟩

/-- A linear map `d` restricted to `W`, followed by the quotient by `S`, is onto when the image of
`W` under `d` and `S` span the target. -/
theorem surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top {N : Type*} [AddCommGroup N]
    [Module R N] {d : M →ₗ[R] N} {W : Submodule R M} {S : Submodule R N} (h : W.map d ⊔ S = ⊤) :
    Function.Surjective (S.mkQ ∘ₗ d ∘ₗ W.subtype) :=
  LinearMap.range_eq_top.1 <| by
    simpa [LinearMap.range_comp, map_mkQ_eq_top, sup_comm] using h

/-- If the image of a finite-dimensional `W` under `d` and `S` span the target, and `W` has the
dimension of the quotient by `S`, then `0` is the only vector of `W` that `d` sends into `S`: the
onto map `W → N ⧸ S` of `surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top` is between spaces of
the same dimension, hence injective. -/
theorem eq_zero_of_map_sup_eq_top_of_finrank_eq {K V N : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup N] [Module K N] {d : V →ₗ[K] N} {W : Submodule K V}
    {S : Submodule K N} [FiniteDimensional K W] (h : W.map d ⊔ S = ⊤)
    (hdim : Module.finrank K W = Module.finrank K (N ⧸ S)) {v : V} (hv : v ∈ W) (hdv : d v ∈ S) :
    v = 0 := by
  have hsurj := surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top h
  have : FiniteDimensional K (N ⧸ S) := Module.Finite.of_surjective _ hsurj
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  have hv0 : (S.mkQ ∘ₗ d ∘ₗ W.subtype) ⟨v, hv⟩ = 0 := by
    simpa [Quotient.mk_eq_zero] using hdv
  exact congrArg Subtype.val (hinj (hv0.trans (map_zero _).symm))

end Submodule

namespace LinearMap

/-- **Eliminating the first coordinate.** Let `A : K × E → C` be onto and injective on `K × W₀`,
`ℓ` a linear form with `ℓ (A (1, 0)) = 1`, and `Q` a surjection whose kernel is the line of
`A (1, 0)`. Then `B v = A (-ℓ (A (0, v)), v)`, the point of the image of `A` over `v` killed by
`ℓ`, composed with `Q` is onto, and its kernel meets `W₀` only in `0`. -/
theorem range_comp_eq_top_and_disjoint_ker {K E C C' : Type*} [Field K] [AddCommGroup E]
    [Module K E] [AddCommGroup C] [Module K C] [AddCommGroup C'] [Module K C']
    (A : K × E →ₗ[K] C) (hA : Function.Surjective A) {W₀ : Submodule K E}
    (hinj : ∀ v ∈ (⊤ : Submodule K K).prod W₀, A v = 0 → v = 0)
    (ℓ : C →ₗ[K] K) (hℓ : ℓ (A (1, 0)) = 1) (Q : C →ₗ[K] C') (hQ : Function.Surjective Q)
    (hQker : ker Q = K ∙ A (1, 0)) (B : E →ₗ[K] C)
    (hB : ∀ v, B v = A (-ℓ (A (0, v)), v)) :
    range (Q ∘ₗ B) = ⊤ ∧ Disjoint (ker (Q ∘ₗ B)) W₀ := by
  -- `B v = A (D v, v)` with `D v = -ℓ (A (0, v))`, which lies in the kernel of `ℓ`.
  have hAσ (v : E) : B v = (-ℓ (A (0, v))) • A (1, 0) + A (0, v) := by
    rw [hB, ← map_smul, ← map_add]
    simp
  have hℓB (v : E) : ℓ (B v) = 0 := by
    simp [hAσ, hℓ]
  have hQ0 : Q (A (1, 0)) = 0 := by
    rw [← mem_ker, hQker]
    exact Submodule.mem_span_singleton_self _
  refine ⟨range_eq_top.2 fun c' ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hQ c'
    obtain ⟨w, rfl⟩ := hA c
    -- `A w = B w.2 + (w.1 + ℓ (A (0, w.2))) • A (1, 0)`, and `Q` kills `A (1, 0)`.
    have hw : A w = B w.2 + (w.1 + ℓ (A (0, w.2))) • A (1, 0) := by
      rw [hB, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    exact ⟨w.2, by simp [hw, hQ0]⟩
  · rw [Submodule.disjoint_def]
    intro v hv hvW
    -- `Q (B v) = 0` puts `B v` on the line of `A (1, 0)`, and `ℓ (B v) = 0` makes it `0`.
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
      (hQker ▸ mem_ker.2 (mem_ker.1 hv) : B v ∈ K ∙ A (1, 0))
    have ht0 : t = 0 := by simpa [← ht, hℓ] using hℓB v
    have h0 := hinj _ (Submodule.mem_prod.2 ⟨trivial, hvW⟩)
      ((hB v).symm.trans (by simp [← ht, ht0]))
    exact congrArg Prod.snd h0

open Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The normal isomorphism of a transverse linear map.** A linear map `f : M → N` whose range
spans `N` together with a submodule `W` induces an isomorphism from `M ⧸ f⁻¹(W)` onto `N ⧸ W`.
For the derivative of a map transverse to a submanifold with tangent space `W`, it identifies
the normal space of the preimage with the normal space of the submanifold. -/
noncomputable def quotientComapEquivOfSupEqTop (f : M →ₗ[R] N) (W : Submodule R N)
    (h : range f ⊔ W = ⊤) : (M ⧸ W.comap f) ≃ₗ[R] N ⧸ W :=
  LinearEquiv.ofBijective ((W.comap f).mapQ W f le_rfl)
    ⟨(mapQ_injective_iff _ _ f le_rfl).2 le_rfl, by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W y
      obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := mem_sup.1 (h.symm ▸ mem_top : y ∈ range f ⊔ W)
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [mapQ_apply, Submodule.Quotient.eq]
      simpa using W.neg_mem hz⟩

@[simp]
theorem quotientComapEquivOfSupEqTop_mk (f : M →ₗ[R] N) (W : Submodule R N)
    (h : range f ⊔ W = ⊤) (x : M) :
    quotientComapEquivOfSupEqTop f W h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) :=
  (rfl)

end LinearMap

namespace Submodule

variable {O R F V : Type*} [CommRing O] [Semiring R] [AddCommMonoid F] [Module O F] [Module R F]
  [SMul O R] [IsScalarTower O R F] [AddCommGroup V] [Module O V] {N : Submodule R F}
  {Φ : V →ₗ[O] F}

/-- A linear map vanishing at the `v` with `Φ v ∈ N` vanishes on `Φ⁻¹(N)`. -/
theorem comap_le_ker {M : Type*} [AddCommGroup M] [Module O M] {Ψ : V →ₗ[O] M}
    (hΨ : ∀ v, Φ v ∈ N → Ψ v = 0) : (N.restrictScalars O).comap Φ ≤ LinearMap.ker Ψ :=
  fun v hv ↦ LinearMap.mem_ker.2 (hΨ v (by simpa using hv))

/-- If `Φ (p • v) ∈ N` for all `v`, then `p` kills `V ⧸ Φ⁻¹(N)`. -/
theorem smul_quotient_comap_eq_zero {p : O} (hpN : ∀ v, Φ (p • v) ∈ N)
    (q : V ⧸ (N.restrictScalars O).comap Φ) : p • q = 0 := by
  obtain ⟨v, rfl⟩ := ((N.restrictScalars O).comap Φ).mkQ_surjective q
  rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero]
  simpa using hpN v

end Submodule
