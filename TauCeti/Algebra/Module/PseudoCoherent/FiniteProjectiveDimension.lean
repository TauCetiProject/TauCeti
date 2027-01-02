/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Module.PseudoCoherent.TwoOutOfThree
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Modules of finite projective dimension

A module `M` over a ring `R` is *`m`-fpd* when it has a resolution
`0 → P_m → ⋯ → P₁ → P₀ → M → 0` of length at most `m` by finitely generated projective modules.
Following Kedlaya–Liu, `TauCeti.Module.IsFPD R M m` states this with a finite free resolution
`⋯ → F₁ → F₀ → M → 0`, exact everywhere, whose `m`-th syzygy is projective: the syzygy is `M`
itself when `m = 0` and the image of `F_m → F_{m-1}` otherwise. Cutting the resolution at that
syzygy gives a finite projective resolution of length `m`. In particular every `m`-fpd module is
pseudocoherent.

The main result identifies the definition with Mathlib's projective dimension: `M` is `m`-fpd
exactly when it is pseudocoherent and `HasProjectiveDimensionLE (ModuleCat.of R M) m`. The proof
is dimension shifting along `0 → ker ε → F₀ → M → 0`, and it shows that the projectivity of the
`m`-th syzygy does not depend on the chosen resolution. From it, `M` is `(m + 1)`-fpd exactly
when the kernel of some, equivalently every, surjection onto `M` from a finitely generated
projective module is `m`-fpd.

## Main definitions

* `TauCeti.Module.IsFPD R M m`: `M` has a finite free resolution, exact everywhere, whose `m`-th
  syzygy is projective.

## Main results

* `TauCeti.Module.IsFPD.of_ringEquiv`: finite projective dimension transports along a semilinear
  equivalence over a ring isomorphism.
* `TauCeti.Module.IsFPD.isPseudoCoherentOver`: an `m`-fpd module is pseudocoherent.
* `TauCeti.Module.IsFPD.zero_iff`: `0`-fpd means finitely generated and projective.
* `TauCeti.Module.IsFPD.mono`: an `m`-fpd module is `m'`-fpd for every `m' ≥ m`.
* `TauCeti.Module.isFPD_iff_hasProjectiveDimensionLE`: `M` is `m`-fpd exactly when it is
  pseudocoherent of projective dimension at most `m`.
* `TauCeti.Module.isNoetherianRing_of_forall_exists_isFPD`: a ring over which every finitely
  generated module is `m`-fpd for some `m` is left Noetherian.
* `TauCeti.Module.isFPD_iff_hasProjectiveDimensionLE_of_isCoherentRing`: over a coherent ring, a
  finitely presented module is `m`-fpd exactly when its projective dimension is at most `m`.
* `TauCeti.Module.exists_isFPD_of_hasProjectiveDimensionLE`: over a Noetherian ring whose finite
  modules have finite projective dimension, every finite module is `m`-fpd for some `m`.
* `TauCeti.Module.IsFPD.succ_iff_ker`: for a surjection `f` onto `M` from a finitely generated
  projective module, `M` is `(m + 1)`-fpd exactly when `ker f` is `m`-fpd.
* `TauCeti.Module.IsFPD.cokernel`: in a short exact sequence `0 → M₁ → M → M₂ → 0` with `M₁`
  `m`-fpd and `M` `(m + 1)`-fpd, `M₂` is `(m + 1)`-fpd.
* `TauCeti.Module.IsFPD.extension`: extensions of `m`-fpd modules are `m`-fpd.
* `TauCeti.Module.IsFPD.prod_iff`: a product of two modules is `m`-fpd exactly when both factors
  are.
* `TauCeti.Module.IsFPD.pi`: a finite product of `m`-fpd modules is `m`-fpd.
* `TauCeti.Module.IsFPD.trans`: when `S` is an `n`-fpd `R`-module, an `m`-fpd `S`-module is
  `(m + n)`-fpd over `R`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*, §1.1,
  Definition 1.1.1.
-/

public section

namespace TauCeti.Module

open LinearMap CategoryTheory

universe u v w

section Definition

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- `M` is *`m`-fpd* over `R`: it has a resolution `0 → P_m → ⋯ → P₀ → M → 0` of length at most
`m` by finitely generated projective modules (Kedlaya–Liu II, Definition 1.1.1). It is stated
with a resolution `⋯ → F₁ → F₀ → M → 0` by finite free modules `Fᵢ = Fin (n i) → R`, exact
everywhere, whose `m`-th syzygy is projective: `M` itself when `m = 0`, and the image of
`d (m - 1) : F_m → F_{m-1}` otherwise. -/
def IsFPD (m : ℕ) : Prop :=
  ∃ (n : ℕ → ℕ) (d : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (ε : (Fin (n 0) → R) →ₗ[R] M),
    Function.Surjective ε ∧ Function.Exact (d 0) ε ∧ (∀ i, Function.Exact (d (i + 1)) (d i)) ∧
      (m = 0 → Module.Projective R M) ∧ ∀ k : ℕ, m = k + 1 → Module.Projective R (range (d k))

/-- `M` is `m`-fpd over `R` if and only if it has a finite free resolution
`⋯ → Fin (n 1) → R → Fin (n 0) → R → M → 0`, exact everywhere, whose `m`-th syzygy is
projective. -/
theorem isFPD_iff (m : ℕ) :
    IsFPD R M m ↔
      ∃ (n : ℕ → ℕ) (d : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
        (ε : (Fin (n 0) → R) →ₗ[R] M),
        Function.Surjective ε ∧ Function.Exact (d 0) ε ∧
          (∀ i, Function.Exact (d (i + 1)) (d i)) ∧
          (m = 0 → Module.Projective R M) ∧
          ∀ k : ℕ, m = k + 1 → Module.Projective R (range (d k)) :=
  Iff.rfl

end Definition

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {m : ℕ}

namespace IsFPD

omit [Module R N] in
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- **Finite projective dimension transports along ring isomorphisms.** If `σ : R ≃+* S` and
`e : M → N` is a `σ`-semilinear equivalence, then `N` is `m`-fpd over `S` when `M` is over `R`. -/
theorem of_ringEquiv {S : Type*} [Ring S] [Module S N] (σ : R ≃+* S)
    (e : M ≃ₛₗ[(σ : R →+* S)] N) (h : IsFPD R M m) : IsFPD S N m := by
  obtain ⟨n, d, ε, hε, h₀, hd, hM, hk⟩ := h
  -- Apply `σ` coordinatewise to the terms of the resolution.
  let c (k : ℕ) : (Fin k → R) ≃ₛₗ[(σ : R →+* S)] (Fin k → S) :=
    LinearEquiv.piCongrRightₛₗ fun _ ↦ σ.toSemilinearEquiv
  let d' (i : ℕ) := (c (n i)).toLinearMap ∘ₛₗ d i ∘ₛₗ (c (n (i + 1))).symm.toLinearMap
  have hrange (i : ℕ) : (range (d i)).map (c (n i)).toLinearMap = range (d' i) := by
    simp [d', range_comp]
  refine ⟨n, d', e.toLinearMap ∘ₛₗ ε ∘ₛₗ (c (n 0)).symm.toLinearMap, ?_,
    h₀.conj_semilinearEquiv _ _ _, fun i ↦ (hd i).conj_semilinearEquiv _ _ _,
    fun hm ↦ have := hM hm; .of_equiv e, fun k hk' ↦ ?_⟩
  · simpa using e.surjective.comp (hε.comp (c (n 0)).symm.surjective)
  · have := hk k hk'
    exact .of_equiv ((c (n k)).ofSubmodules _ _ (hrange k))

/-- Finite projective dimension is invariant under linear equivalence. -/
theorem of_equiv (e : M ≃ₗ[R] N) (h : IsFPD R M m) : IsFPD R N m :=
  of_ringEquiv (.refl R) e h

/-- **A module of finite projective dimension is pseudocoherent.** -/
theorem isPseudoCoherentOver (h : IsFPD R M m) : Huber.IsPseudoCoherentOver R M ⊤ := by
  obtain ⟨n, d, ε, hε, h₀, hd, -⟩ := h
  exact (Huber.isPseudoCoherentOver_iff R M ⊤).mpr ⟨n, d, ε, hε, fun _ ↦ h₀, fun i _ ↦ hd i⟩

/-- **`0`-fpd means finitely generated and projective.** -/
@[simp]
theorem zero_iff : IsFPD R M 0 ↔ Module.Finite R M ∧ Module.Projective R M := by
  refine ⟨fun h ↦ ⟨h.isPseudoCoherentOver.finite, ?_⟩, fun ⟨_, hM⟩ ↦ ?_⟩
  · obtain ⟨-, -, -, -, -, -, hM, -⟩ := h
    exact hM rfl
  · obtain ⟨n, d, ε, hε, h₀, hd⟩ := (Huber.isPseudoCoherentOver_iff R M ⊤).mp .of_projective
    exact ⟨n, d, ε, hε, h₀ le_top, fun i ↦ hd i le_top, fun _ ↦ hM, fun _ h ↦ absurd h.symm
      (Nat.succ_ne_zero _)⟩

/-- **Finitely generated projective modules are `0`-fpd.** -/
theorem of_projective [Module.Finite R M] [Module.Projective R M] : IsFPD R M 0 :=
  zero_iff.mpr ⟨‹_›, ‹_›⟩

/-- An `m`-fpd module is `(m + 1)`-fpd, with the same resolution: if the `m`-th syzygy is
projective, the next syzygy is the kernel of a surjection onto it from a finite free module, hence
a direct summand of that free module. -/
private theorem succ (h : IsFPD R M m) : IsFPD R M (m + 1) := by
  obtain ⟨n, d, ε, hε, h₀, hd, hM, hk⟩ := h
  refine ⟨n, d, ε, hε, h₀, hd, fun h ↦ absurd h (Nat.succ_ne_zero _), fun k hk' ↦ ?_⟩
  obtain rfl := Nat.succ_injective hk'
  rcases m with _ | k
  · have := hM rfl
    have := ε.projective_ker_of_surjective hε
    exact .of_equiv' (LinearEquiv.ofEq _ _ (exact_iff.mp h₀))
  · have := hk k rfl
    have := (d k).rangeRestrict.projective_ker_of_surjective (d k).surjective_rangeRestrict
    exact .of_equiv' (LinearEquiv.ofEq (ker (d k).rangeRestrict) _
      (by rw [ker_rangeRestrict, exact_iff.mp (hd k)]))

/-- **An `m`-fpd module is `m'`-fpd for every `m' ≥ m`.** -/
theorem mono {m' : ℕ} (h : IsFPD R M m) (hm : m ≤ m') : IsFPD R M m' := by
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

end IsFPD

/-! ### Comparison with projective dimension -/

section ProjectiveDimension

variable {R : Type u} [Ring R]

/-- **Finite projective dimension is pseudocoherence with bounded projective dimension.** A module
`M` is `m`-fpd exactly when it is pseudocoherent and
`HasProjectiveDimensionLE (ModuleCat.of R M) m`, that is, `Ext^i(M, -)` vanishes for `i > m`. -/
theorem isFPD_iff_hasProjectiveDimensionLE {M : Type u} [AddCommGroup M] [Module R M] {m : ℕ} :
    IsFPD R M m ↔
      Huber.IsPseudoCoherentOver R M ⊤ ∧ HasProjectiveDimensionLE (ModuleCat.of R M) m := by
  -- Along any exact finite free resolution, the projectivity clauses say exactly that the
  -- projective dimension is at most `m`.
  have key {n : ℕ → ℕ} {d : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R)}
      {ε : (Fin (n 0) → R) →ₗ[R] M} (hε : Function.Surjective ε) (h₀ : Function.Exact (d 0) ε)
      (hd : ∀ i, Function.Exact (d (i + 1)) (d i)) :
      ((m = 0 → Module.Projective R M) ∧ ∀ k : ℕ, m = k + 1 → Module.Projective R (range (d k)))
        ↔ HasProjectiveDimensionLE (ModuleCat.of R M) m := by
    rcases m with _ | k
    · rw [IsProjective.iff_projective, projective_iff_hasProjectiveDimensionLE_zero]
      exact ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, fun k hk ↦ absurd hk.symm k.succ_ne_zero⟩⟩
    · rw [← projective_range_iff_hasProjectiveDimensionLE k (F := fun i ↦ Fin (n i) → R) hε h₀
        hd]
      exact ⟨fun h ↦ h.2 k rfl, fun h ↦ ⟨fun hk ↦ absurd hk k.succ_ne_zero,
        fun _ hk ↦ Nat.succ_injective hk ▸ h⟩⟩
  refine ⟨fun h ↦ ⟨h.isPseudoCoherentOver, ?_⟩, fun ⟨hM, hpd⟩ ↦ ?_⟩
  · obtain ⟨n, d, ε, hε, h₀, hd, hp⟩ := h
    exact (key hε h₀ hd).mp hp
  · obtain ⟨n, d, ε, hε, h₀, hd⟩ := (Huber.isPseudoCoherentOver_iff R M ⊤).mp hM
    exact ⟨n, d, ε, hε, h₀ le_top, fun i ↦ hd i le_top,
      (key hε (h₀ le_top) fun i ↦ hd i le_top).mpr hpd⟩

/-- A ring is left Noetherian if every finite module admits a finite resolution by finite
projectives. It suffices to apply finite presentation to cyclic modules. -/
theorem isNoetherianRing_of_forall_exists_isFPD
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], ∃ n, IsFPD R M n) :
    IsNoetherianRing R := by
  refine isNoetherian_def.mpr fun I ↦ ?_
  obtain ⟨_, hn⟩ := h (R ⧸ I)
  have := (isFPD_iff_hasProjectiveDimensionLE.mp hn).1.finitePresentation le_top
  rw [← I.ker_mkQ]
  exact Module.FinitePresentation.fg_ker I.mkQ I.mkQ_surjective

/-- **Over a coherent ring, finite projective dimension is bounded projective dimension.** A
finitely presented module over a coherent ring is `m`-fpd, that is, it has a resolution of length
at most `m` by finitely generated projective modules, exactly when its projective dimension is at
most `m`. -/
theorem isFPD_iff_hasProjectiveDimensionLE_of_isCoherentRing [IsCoherentRing R] {M : Type u}
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] {m : ℕ} :
    IsFPD R M m ↔ HasProjectiveDimensionLE (ModuleCat.of R M) m := by
  rw [isFPD_iff_hasProjectiveDimensionLE,
    and_iff_right Huber.IsPseudoCoherentOver.of_isCoherentRing]

/-- Over a Noetherian ring, if every finite module has finite projective dimension, then every
finite module has a finite resolution by finitely generated projective modules. -/
theorem exists_isFPD_of_hasProjectiveDimensionLE [IsNoetherianRing R]
    (hR : ∀ M : ModuleCat.{u} R, Module.Finite R M → ∃ n, HasProjectiveDimensionLE M n)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ n, IsFPD R M n := by
  have := Module.finitePresentation_of_finite R M
  obtain ⟨n, hn⟩ := hR (ModuleCat.of R M) inferInstance
  exact ⟨n, isFPD_iff_hasProjectiveDimensionLE_of_isCoherentRing.mpr hn⟩

/-- `IsFPD.succ_iff_ker` for modules in the universe of the ring, through projective dimension. -/
private theorem IsFPD.succ_iff_ker_aux {P M : Type u} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] [AddCommGroup M] [Module R M] {m : ℕ}
    {f : P →ₗ[R] M} (hf : Function.Surjective f) :
    IsFPD R M (m + 1) ↔ IsFPD R (ker f) m := by
  rw [isFPD_iff_hasProjectiveDimensionLE, isFPD_iff_hasProjectiveDimensionLE,
    hasProjectiveDimensionLE_succ_iff_ker hf]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (top_add (1 : ℕ∞) ▸ h).ker_of_projective hf
  · exact Huber.IsPseudoCoherentOver.cokernel (ker f).injective_subtype (exact_subtype_ker_map f)
      hf (fun _ ↦ ENat.top_sub_one ▸ h) .of_projective

end ProjectiveDimension

namespace IsFPD

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] {m : ℕ}

/-- **Finite projective dimension one degree at a time.** For a surjection `f` onto `M` from a
finitely generated projective module, `M` is `(m + 1)`-fpd exactly when `ker f` is `m`-fpd. In
particular the condition on `ker f` does not depend on `f`. -/
theorem succ_iff_ker {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {f : P →ₗ[R] M} (hf : Function.Surjective f) :
    IsFPD R M (m + 1) ↔ IsFPD R (ker f) m := by
  -- Replace `0 → ker f → P → M → 0` by an isomorphic sequence `0 → N → P' → P' ⧸ N → 0` in the
  -- universe of `R`.
  obtain ⟨P', _, _, N, e₁, e, eM, -, -⟩ :=
    (exact_subtype_ker_map f).exists_submodule_equiv (ker f).injective_subtype hf
  have : Module.Finite R P' := .equiv e.symm
  have : Module.Projective R P' := .of_equiv e.symm
  let eK : ker N.mkQ ≃ₗ[R] ker f := (LinearEquiv.ofEq _ _ N.ker_mkQ).trans e₁
  rw [← (show _ ↔ IsFPD R M (m + 1) from ⟨of_equiv eM, of_equiv eM.symm⟩),
    ← (show _ ↔ IsFPD R (ker f) m from ⟨of_equiv eK, of_equiv eK.symm⟩)]
  exact succ_iff_ker_aux (Submodule.mkQ_surjective _)

/-- `IsFPD.cokernel` for a quotient `P ⧸ N` of a module in the universe of the ring, through
projective dimension. -/
private theorem cokernel_aux {P : Type u} [AddCommGroup P] [Module R P] {N : Submodule R P}
    (hN : IsFPD R N m) (hP : IsFPD R P (m + 1)) : IsFPD R (P ⧸ N) (m + 1) := by
  have hK : IsFPD R (ker N.mkQ) m := hN.of_equiv (.ofEq _ _ N.ker_mkQ.symm)
  rw [isFPD_iff_hasProjectiveDimensionLE] at hK hP ⊢
  refine ⟨Huber.IsPseudoCoherentOver.cokernel N.injective_subtype (exact_subtype_mkQ N)
    N.mkQ_surjective (fun _ ↦ ENat.top_sub_one ▸ hN.isPseudoCoherentOver) hP.1, ?_⟩
  exact (N.mkQ.shortExact_shortComplexKer N.mkQ_surjective).hasProjectiveDimensionLT_X₃ (m + 1)
    hK.2 hP.2

/-- **A cokernel of `m`-fpd modules is `(m + 1)`-fpd.** If `0 → M₁ → M → M₂ → 0` is exact, `M₁`
is `m`-fpd and `M` is `(m + 1)`-fpd, then `M₂` is `(m + 1)`-fpd (Kedlaya–Liu II, Lemma 1.1.5). -/
theorem cokernel {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (h₁ : IsFPD R M₁ m)
    (h : IsFPD R M (m + 1)) :
    IsFPD R M₂ (m + 1) := by
  have := h.isPseudoCoherentOver.finite
  obtain ⟨P, _, _, N, e₁, e, e₂, -, -⟩ := hfg.exists_submodule_equiv hf hg
  exact (cokernel_aux (h₁.of_equiv e₁.symm) (h.of_equiv e.symm)).of_equiv e₂

/-- `IsFPD.extension` for a submodule `N` of a module `P` in the universe of the ring, through
projective dimension. -/
private theorem extension_aux {P : Type u} [AddCommGroup P] [Module R P] {N : Submodule R P}
    (hN : IsFPD R N m) (hQ : IsFPD R (P ⧸ N) m) : IsFPD R P m := by
  have hK : IsFPD R (ker N.mkQ) m := hN.of_equiv (.ofEq _ _ N.ker_mkQ.symm)
  rw [isFPD_iff_hasProjectiveDimensionLE] at hK hQ ⊢
  exact ⟨.extension N.injective_subtype (exact_subtype_mkQ N) N.mkQ_surjective
      hN.isPseudoCoherentOver hQ.1,
    (N.mkQ.shortExact_shortComplexKer N.mkQ_surjective).hasProjectiveDimensionLT_X₂ (m + 1)
      hK.2 hQ.2⟩

/-- **Extensions of `m`-fpd modules are `m`-fpd.** If `0 → M₁ → M → M₂ → 0` is exact and `M₁` and
`M₂` are `m`-fpd, so is `M`. -/
theorem extension {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (h₁ : IsFPD R M₁ m)
    (h₂ : IsFPD R M₂ m) : IsFPD R M m := by
  have := h₁.isPseudoCoherentOver.finite
  have := h₂.isPseudoCoherentOver.finite
  have : Module.Finite R M := .of_exact hfg hg
  obtain ⟨P, _, _, N, e₁, e, e₂, -, -⟩ := hfg.exists_submodule_equiv hf hg
  exact (extension_aux (h₁.of_equiv e₁.symm) (h₂.of_equiv e₂.symm)).of_equiv e

/-- One factor of an `m`-fpd product is `m`-fpd, for modules in the universe of the ring, through
projective dimension. -/
private theorem of_prod_aux {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (h : IsFPD R (M × N) m) : IsFPD R M m := by
  rw [isFPD_iff_hasProjectiveDimensionLE] at h ⊢
  have := h.2
  exact ⟨(Huber.IsPseudoCoherentOver.prod_iff.mp h.1).1,
    (Retract.mk (X := ModuleCat.of R M) (Y := ModuleCat.of R (M × N)) (ModuleCat.ofHom (inl R M N))
      (ModuleCat.ofHom (fst R M N)) (by ext; simp)).hasProjectiveDimensionLT (m + 1)⟩

/-- **A product is `m`-fpd exactly when both factors are.** In particular a direct summand of an
`m`-fpd module is `m`-fpd. -/
theorem prod_iff {N : Type*} [AddCommGroup N] [Module R N] :
    IsFPD R (M × N) m ↔ IsFPD R M m ∧ IsFPD R N m := by
  refine ⟨fun h ↦ ?_, fun h ↦ .extension inl_injective .inl_snd snd_surjective h.1 h.2⟩
  -- Replace `M` and `N` by quotients of finite free modules, which lie in the universe of `R`.
  have := h.isPseudoCoherentOver.finite
  have : Module.Finite R M := .of_surjective (fst R M N) fst_surjective
  have : Module.Finite R N := .of_surjective (snd R M N) snd_surjective
  obtain ⟨_, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨_, π', hπ'⟩ := Module.Finite.exists_fin' R N
  let e := π.quotKerEquivOfSurjective hπ
  let e' := π'.quotKerEquivOfSurjective hπ'
  have h' := h.of_equiv (e.symm.prodCongr e'.symm)
  exact ⟨(of_prod_aux h').of_equiv e,
    (of_prod_aux (h'.of_equiv (LinearEquiv.prodComm R _ _))).of_equiv e'⟩

/-- **Finite products of `m`-fpd modules are `m`-fpd.** -/
theorem pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (h : ∀ i, IsFPD R (M i) m) : IsFPD R (∀ i, M i) m :=
  Module.pi_induction' R (fun N _ _ ↦ IsFPD R N m) (fun N _ _ ↦ IsFPD R N m)
    (fun e h ↦ h.of_equiv e) (fun e h ↦ h.of_equiv e) (of_projective.mono m.zero_le)
    (fun h₁ h₂ ↦ prod_iff.mpr ⟨h₁, h₂⟩) M h

/-! ### Restriction of scalars -/

section RestrictScalars

variable {S : Type w} [Ring S] [Module R S] [IsScalarTower R S S] {n : ℕ}

/-- `IsFPD.trans` for modules in the universe of `S`, where the kernels of surjections from
`Fin k → S` live, by induction on the length. -/
private theorem trans_aux (hS : IsFPD R S n) : ∀ (m : ℕ) {K : Type w} [AddCommGroup K] [Module R K]
    [Module S K] [IsScalarTower R S K], IsFPD S K m → IsFPD R K (m + n)
  | 0, K, _, _, _, _, h => by
    -- `K` is a direct summand of a finite free `S`-module `Sᵏ`, and `Sᵏ` is `n`-fpd over `R`.
    obtain ⟨_, _⟩ := zero_iff.mp h
    obtain ⟨k, π, σ, -, -, hσ⟩ := Module.Finite.exists_comp_eq_id_of_projective S K
    let e := ((exact_subtype_ker_map (π.restrictScalars R)).splitSurjectiveEquiv
      (ker _).injective_subtype ⟨σ.restrictScalars R, LinearMap.ext fun x ↦ congr($hσ x)⟩).val
    rw [Nat.zero_add]
    exact (prod_iff.mp ((pi fun _ ↦ hS).of_equiv e)).2
  | m + 1, K, _, _, _, _, h => by
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S K
    -- The kernel of `π` over `R` is `ker π` (`LinearMap.ker_restrictScalars` holds by `rfl`).
    have hK : IsFPD R (ker π) (m + n) := trans_aux hS m ((succ_iff_ker hπ).mp h)
    rw [Nat.add_right_comm]
    exact cokernel (f := (ker π).subtype.restrictScalars R) (g := π.restrictScalars R)
      (ker π).injective_subtype (exact_subtype_ker_map π) hπ hK
      ((pi fun _ ↦ hS).mono (by omega))

/-- **Finite projective dimension adds up along a ring map.** If `S` is `n`-fpd as an `R`-module,
every `m`-fpd `S`-module is `(m + n)`-fpd over `R`. For `S` finitely generated and projective over
`R`, where `n = 0`, a resolution by finitely generated projective `S`-modules is one by finitely
generated projective `R`-modules. -/
theorem trans [Module S M] [IsScalarTower R S M] (h : IsFPD S M m) (hS : IsFPD R S n) :
    IsFPD R M (m + n) := by
  -- Replace `M` by an equivalent quotient of `Sᵏ`, which lies in the universe of `S`.
  have := h.isPseudoCoherentOver.finite
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S M
  let e := π.quotKerEquivOfSurjective hπ
  exact (trans_aux hS m (h.of_equiv e.symm)).of_equiv (e.restrictScalars R)

end RestrictScalars

end IsFPD

end TauCeti.Module
