/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyPFinite
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Étale coverings with residue degree constraints

Orgogozo's prime-to-ℓ decomposed étale families (Exposé II, §2.1 of *Travaux de Gabber*,
Astérisque 363–364, 2014) form one class of generators of the alteration topology.
We use the same sets of allowed prime factors as for maximal finiteness. Here the lifting
condition applies at **every** point. The two extremes recover Nisnevich and étale covers.

The family interface and composition proof are adapted from `IsNisnevichCovering` in
`TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic` at `60d20a3f9e61779462285003ca03dae654693043`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {ι : Type*} {X : ι → Scheme.{u}} {P Q : Set ℕ}

/-- An étale family with a lift of each point whose residue degree is a `P`-number. -/
structure IsPDecomposedEtaleCovering (P : Set ℕ) (f : ∀ i, X i ⟶ S) : Prop where
  /-- All members are étale. -/
  etale (i : ι) : Etale (f i)
  /-- One lift per point suffices, even if other lifts have forbidden degrees. -/
  exists_isPNumber (s : S) :
    ∃ i, ∃ x : X i, f i x = s ∧ IsPNumber P ((f i).residueDegree x)

variable {f : ∀ i, X i ⟶ S}

namespace IsPDecomposedEtaleCovering

/-- Enlarging the set of allowed prime factors preserves decomposition. -/
theorem mono (hf : IsPDecomposedEtaleCovering P f) (h : P ⊆ Q) :
    IsPDecomposedEtaleCovering Q f where
  etale := hf.etale
  exists_isPNumber s := by
    obtain ⟨i, x, hx, hd⟩ := hf.exists_isPNumber s
    exact ⟨i, x, hx, hd.mono h⟩

/-- Refining each member by a decomposed étale family preserves decomposition. -/
theorem comp (hf : IsPDecomposedEtaleCovering P f) {σ : ι → Type*}
    {Y : ∀ i, σ i → Scheme.{u}} {g : ∀ i j, Y i j ⟶ X i}
    (hg : ∀ i, IsPDecomposedEtaleCovering P (g i)) :
    IsPDecomposedEtaleCovering P (fun p : Σ i, σ i ↦ g p.1 p.2 ≫ f p.1) where
  etale p := have := hf.etale p.1; have := (hg p.1).etale p.2; inferInstance
  exists_isPNumber s := by
    obtain ⟨i, x, rfl, hx⟩ := hf.exists_isPNumber s
    obtain ⟨j, y, rfl, hy⟩ := (hg i).exists_isPNumber x
    refine ⟨⟨i, j⟩, y, by simp, ?_⟩
    rw [Scheme.Hom.residueDegree_comp]
    exact hx.mul hy

/-- Decomposition survives scheme base change if no primes are allowed or at most one
prime is excluded. This includes the prime-to-ℓ, Nisnevich and ordinary étale cases. -/
theorem pullback (hf : IsPDecomposedEtaleCovering P f)
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    {Y : Scheme.{u}} (g : Y ⟶ S) :
    IsPDecomposedEtaleCovering P (fun i ↦ Limits.pullback.snd (f i) g) where
  etale i := have := hf.etale i; inferInstance
  exists_isPNumber y := by
    obtain ⟨i, x, hx, hd⟩ := hf.exists_isPNumber (g y)
    obtain ⟨t, -, ht, hdeg⟩ :=
      Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd hx hP hd
    exact ⟨i, t, ht, hdeg⟩

end IsPDecomposedEtaleCovering

/-- When no prime is allowed, the distinguished lifts induce residue field isomorphisms. -/
@[simp]
theorem isPDecomposedEtaleCovering_empty_iff :
    IsPDecomposedEtaleCovering ∅ f ↔ IsNisnevichCovering f := by
  constructor
  · intro hf
    refine ⟨hf.etale, fun s ↦ ?_⟩
    obtain ⟨i, x, hx, hd⟩ := hf.exists_isPNumber s
    exact ⟨i, x, hx, (ConcreteCategory.isIso_iff_bijective _).mpr
      (((f i).residueDegree_eq_one_iff x).mp (isPNumber_empty_iff.mp hd))⟩
  · intro hf
    refine ⟨hf.etale, fun s ↦ ?_⟩
    obtain ⟨i, x, hx, he⟩ := hf.exists_isIso s
    exact ⟨i, x, hx, isPNumber_empty_iff.mpr (((f i).residueDegree_eq_one_iff x).mpr
      ((ConcreteCategory.isIso_iff_bijective _).mp he))⟩

/-- With every prime allowed, joint surjectivity suffices for an étale family. -/
@[simp]
theorem isPDecomposedEtaleCovering_univ_iff :
    IsPDecomposedEtaleCovering Set.univ f ↔
      (∀ i, Etale (f i)) ∧ ∀ s : S, ∃ i, s ∈ Set.range (f i) := by
  constructor
  · intro hf
    refine ⟨hf.etale, fun s ↦ ?_⟩
    obtain ⟨i, x, hx, -⟩ := hf.exists_isPNumber s
    exact ⟨i, x, hx⟩
  · rintro ⟨he, hs⟩
    refine ⟨he, fun s ↦ ?_⟩
    obtain ⟨i, x, hx⟩ := hs s
    have := he i
    exact ⟨i, x, hx, isPNumber_iff.mpr
      ⟨((f i).residueDegree_pos_iff x).mpr ((f i).finite_residueField x),
        fun _ _ _ ↦ Set.mem_univ _⟩⟩

end TauCeti.AlgebraicGeometry.Scheme
