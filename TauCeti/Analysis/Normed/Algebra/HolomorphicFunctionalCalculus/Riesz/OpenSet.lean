/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Riesz idempotents of the part of the spectrum in an open set

Let `a` be an element of a complex Banach algebra `A`, and let `U` be an open set of complex numbers
whose frontier misses the spectrum `σ(a)`. Then the part of `σ(a)` in `U` is a clopen part of the
spectrum, `TauCeti.spectrumOpenClopens a U`. This file proves that its Riesz idempotent is natural
for continuous homomorphisms of algebras
(`ContinuousAlgHom.map_rieszIdempotent_spectrumOpenClopens`) and, for fixed `U`, depends
continuously on `a` (`TauCeti.continuousAt_rieszIdempotent_spectrumOpenClopens`).

Continuity follows from naturality. A continuous family `f : X → A` over a compact space `X`, such
that the frontier of `U` misses the spectrum of every `f x`, is one element of the Banach algebra
`C(X, A)`, and the frontier of `U` misses its spectrum too. By naturality for the evaluations
`C(X, A) → A`, the Riesz idempotents of the elements `f x` are the values of the Riesz idempotent of
`f`, a continuous function. A convergent sequence with its limit is a family over the compact space
`OnePoint ℕ`.

## Main definitions

* `TauCeti.spectrumOpenClopens`: the part of the spectrum in an open set whose frontier misses it.

## Main statements

* `ContinuousAlgHom.map_rieszIdempotent_spectrumOpenClopens`: naturality of its Riesz idempotent.
* `TauCeti.continuousAt_rieszIdempotent_spectrumOpenClopens` and
  `Continuous.rieszIdempotent_spectrumOpenClopens`: continuity of its Riesz idempotent.
-/

public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TauCeti

section Clopens

variable {A : Type*} [Ring A] [Algebra ℂ A]

open Classical in
/-- The part of the spectrum of `a` in the open set `U`, as a clopen subset of the spectrum. It is
the set of spectral values in `U` when `U` is open and its frontier misses the spectrum
(`TauCeti.mem_spectrumOpenClopens`), and `⊥` otherwise. -/
def spectrumOpenClopens (a : A) (U : Set ℂ) : Clopens (spectrum ℂ a) :=
  if h : IsOpen U ∧ Disjoint (frontier U) (spectrum ℂ a) then
    ⟨Subtype.val ⁻¹' U, isClopen_preimage_val h.1 h.2⟩
  else ⊥

variable {a : A} {U : Set ℂ}

@[simp]
theorem mem_spectrumOpenClopens (hU : IsOpen U) (h : Disjoint (frontier U) (spectrum ℂ a))
    {x : spectrum ℂ a} : x ∈ spectrumOpenClopens a U ↔ (x : ℂ) ∈ U := by
  rw [spectrumOpenClopens, dite_eq_left ⟨hU, h⟩, ← SetLike.mem_coe, Clopens.coe_mk, mem_preimage]

@[simp]
theorem spectrumOpenClopens_eq_bot_of_not_isOpen (hU : ¬IsOpen U) :
    spectrumOpenClopens a U = ⊥ := by
  rw [spectrumOpenClopens, dite_eq_right fun h ↦ hU h.1]

@[simp]
theorem spectrumOpenClopens_eq_bot_of_not_disjoint
    (h : ¬Disjoint (frontier U) (spectrum ℂ a)) : spectrumOpenClopens a U = ⊥ := by
  rw [spectrumOpenClopens, dite_eq_right fun h' ↦ h h'.2]

@[simp]
theorem spectrumOpenClopens_empty (a : A) : spectrumOpenClopens a ∅ = ⊥ := by
  ext x
  simp [mem_spectrumOpenClopens isOpen_empty]

/-- When `U` is open and its frontier misses the spectrum of `a`, the part of the spectrum in `U`,
viewed in `ℂ`, is the set of spectral values in `U`. -/
theorem image_coe_spectrumOpenClopens (hU : IsOpen U)
    (h : Disjoint (frontier U) (spectrum ℂ a)) :
    ((↑) '' (spectrumOpenClopens a U : Set (spectrum ℂ a)) : Set ℂ) = spectrum ℂ a ∩ U := by
  ext z
  simp [mem_spectrumOpenClopens hU h, and_comm]

end Clopens

end TauCeti

open TauCeti

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} {U : Set ℂ}

/-- **Naturality**: when the frontier of `U` misses the spectrum of `a`, continuous homomorphisms of
Banach algebras preserve the Riesz idempotent of the part of the spectrum in `U`. For `U` not open
both idempotents are `0`. -/
theorem ContinuousAlgHom.map_rieszIdempotent_spectrumOpenClopens {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →A[ℂ] B)
    (h : Disjoint (frontier U) (spectrum ℂ a)) :
    φ (rieszIdempotent a (spectrumOpenClopens a U)) =
      rieszIdempotent (φ a) (spectrumOpenClopens (φ a) U) := by
  by_cases hU : IsOpen U
  swap
  · rw [spectrumOpenClopens_eq_bot_of_not_isOpen hU, spectrumOpenClopens_eq_bot_of_not_isOpen hU,
      rieszIdempotent_bot, rieszIdempotent_bot, map_zero]
  exact φ.map_rieszIdempotent a fun x ↦ by
    rw [mem_spectrumOpenClopens hU (h.mono_right (AlgHom.spectrum_apply_subset φ a)),
      mem_spectrumOpenClopens hU h]

namespace TauCeti

/-- Continuity of the Riesz idempotent of the part of the spectrum in `U` in families over a compact
space, by naturality for the evaluations of the Banach algebra `C(X, A)`. -/
private theorem continuous_rieszIdempotent_spectrumOpenClopens_of_compactSpace {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {f : X → A} (hf : Continuous f)
    (h : ∀ x, Disjoint (frontier U) (spectrum ℂ (f x))) :
    Continuous fun x ↦ rieszIdempotent (f x) (spectrumOpenClopens (f x) U) := by
  let F : C(X, A) := ⟨f, hf⟩
  have hF : Disjoint (frontier U) (spectrum ℂ F) := Set.disjoint_left.2 fun μ hμ ↦
    spectrum.notMem_iff.2 <| (ContinuousMap.isUnit_iff_forall_isUnit _).2 fun x ↦
      spectrum.notMem_iff.1 ((h x).notMem_of_mem_left hμ)
  let ev (x : X) : C(X, A) →A[ℂ] A :=
    ⟨AlgHom.ofLinearMap (ContinuousMap.evalCLM ℂ x).toLinearMap rfl fun _ _ ↦ rfl,
      (ContinuousMap.evalCLM ℂ x).continuous⟩
  have hev (x : X) (g : C(X, A)) : ev x g = g x := rfl
  have hFx (x : X) : F x = f x := rfl
  have heval (x : X) : rieszIdempotent (f x) (spectrumOpenClopens (f x) U) =
      rieszIdempotent F (spectrumOpenClopens F U) x := by
    have := (ev x).map_rieszIdempotent_spectrumOpenClopens hF
    rwa [hev, hev, hFx, eq_comm] at this
  simpa only [heval] using (rieszIdempotent F (spectrumOpenClopens F U)).continuous

/-- **Continuity of Riesz idempotents**: when the frontier of `U` misses the spectrum of `a`, the
Riesz idempotent of the part of the spectrum in `U` depends continuously on the element, at `a`. For
`U` not open it is `0` for every element. -/
theorem continuousAt_rieszIdempotent_spectrumOpenClopens
    (h : Disjoint (frontier U) (spectrum ℂ a)) :
    ContinuousAt (fun b ↦ rieszIdempotent b (spectrumOpenClopens b U)) a := by
  -- the frontier of `U` misses the spectra of the elements near `a` too
  have hev : ∀ᶠ b in 𝓝 a, Disjoint (frontier U) (spectrum ℂ b) :=
    spectrum.eventually_disjoint_of_isClosed isClosed_frontier h
  -- a sequence converging to `a`, modified where the frontier meets the spectrum, together with its
  -- limit is a family over the compact space `OnePoint ℕ`
  refine tendsto_nhds_iff_seq_tendsto.2 fun u hu ↦ ?_
  classical
  let v : OnePoint ℕ → A := fun x ↦
    x.elim a fun n ↦ if Disjoint (frontier U) (spectrum ℂ (u n)) then u n else a
  have hvn (n : ℕ) : v n = if Disjoint (frontier U) (spectrum ℂ (u n)) then u n else a := rfl
  have hvu : (fun n : ℕ ↦ v n) =ᶠ[atTop] u := by
    filter_upwards [hu.eventually hev] with n hn
    rw [hvn, ite_eq_left hn]
  have hv : Continuous v := (OnePoint.continuous_iff_from_nat v).2 (hu.congr' hvu.symm)
  have hvU (x : OnePoint ℕ) : Disjoint (frontier U) (spectrum ℂ (v x)) := by
    induction x with
    | infty => exact h
    | coe n =>
      rw [hvn]
      split_ifs with hn
      exacts [hn, h]
  refine ((OnePoint.continuous_iff_from_nat _).1
    (continuous_rieszIdempotent_spectrumOpenClopens_of_compactSpace hv hvU)).congr' ?_
  filter_upwards [hvu] with n hn
  exact congrArg (fun b ↦ rieszIdempotent b (spectrumOpenClopens b U)) hn

end TauCeti

/-- **Continuity of Riesz idempotents** in families: if `f` is continuous and the frontier of
`U` misses the spectrum of every `f x`, then the Riesz idempotents of the parts of the spectra in
`U` form a continuous family. -/
theorem Continuous.rieszIdempotent_spectrumOpenClopens {X : Type*} [TopologicalSpace X] {f : X → A}
    (hf : Continuous f) (h : ∀ x, Disjoint (frontier U) (spectrum ℂ (f x))) :
    Continuous fun x ↦ rieszIdempotent (f x) (spectrumOpenClopens (f x) U) :=
  continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_rieszIdempotent_spectrumOpenClopens (h x)).comp hf.continuousAt

end BanachAlgebra
