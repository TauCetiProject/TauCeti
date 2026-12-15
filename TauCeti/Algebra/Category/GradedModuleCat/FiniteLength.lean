/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.CategoryTheory.Simple.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Simple submodules and quotients of finite graded modules

A nonzero graded module finite-dimensional over its scalar field admits a graded surjection
onto a simple object. No finite-dimensionality or positivity assumption on the algebra is
needed. These quotients detect nonzero finite graded modules, in particular the degree
quotients of terms of minimal resolutions. Dually, every nonzero finite-dimensional graded
module contains a simple graded submodule (`TauCeti.GradedModuleCat.exists_simple_submodule`),
which detects nonvanishing of its graded socle.

A finite-dimensional graded module `X` also has only finitely many simple quotients up to
isomorphism: there is a finite family of finite-dimensional simple graded modules such that every
simple graded module receiving a nonzero morphism from `X` is isomorphic to a member
(`TauCeti.GradedModuleCat.exists_fin_family_iso_of_ne_zero_to_simple`). This bounds the simple
graded modules of an algebra by those of a finite-dimensional quotient.

## References

* `TauCeti.span_range_laurentK0_of_eq_top`, for the graded simple-class spanning argument.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Limits

universe uk uA v

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- A nonzero finite-dimensional graded module which is not simple has a proper subobject
and a nonzero cokernel, both finite-dimensional and of strictly smaller dimension. -/
theorem exists_mono_cokernel_finrank_lt (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M]
    (hM : ¬IsZero M) (hs : ¬Simple M) :
    ∃ (Y : GradedModuleCat.{v} 𝒜) (i : Y ⟶ M),
      Mono i ∧ Module.Finite k Y ∧ Module.Finite k (cokernelObj i) ∧
        ¬IsZero (cokernelObj i) ∧ Module.finrank k Y < Module.finrank k M ∧
          Module.finrank k (cokernelObj i) < Module.finrank k M := by
  classical
  obtain ⟨Y, i, hi, hi₀, hiiso⟩ := exists_mono_ne_zero_not_isIso_of_not_simple hM hs
  have : Mono i := hi
  have hinj := (mono_iff_injective i).mp hi
  let Q := cokernelObj i
  have : Module.Finite k Y := FiniteDimensional.of_injective (i.hom.restrictScalars k) hinj
  have hπ : Function.Surjective (cokernelπ i).hom := Submodule.mkQ_surjective _
  have : Module.Finite k Q := Module.Finite.of_surjective
    ((cokernelπ i).hom.restrictScalars k) hπ
  have hQ : ¬IsZero Q := by
    intro hQ
    have : Epi i := Preadditive.epi_of_isZero_cokernel' (cokernelCocone i) (cokernelIsColimit i) hQ
    exact hiiso (isIso_of_mono_of_epi i)
  have : Nontrivial Y := by
    by_contra hY
    rw [not_nontrivial_iff_subsingleton] at hY
    exact hi₀ (hom_ext (LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero]))
  have : Nontrivial Q := by
    by_contra hzero
    rw [not_nontrivial_iff_subsingleton] at hzero
    exact hQ (isZero_of_subsingleton Q)
  have hdim : Module.finrank k Q = Module.finrank k M - Module.finrank k Y := by
    rw [Submodule.finrank_quotient (R := k),
      ← LinearEquiv.finrank_eq ((LinearEquiv.ofInjective i.hom hinj).restrictScalars k)]
  have hYpos := Module.finrank_pos (R := k) (M := Y)
  have hQpos := Module.finrank_pos (R := k) (M := Q)
  have hYdim : Module.finrank k Y < Module.finrank k M := by omega
  have hQdim : Module.finrank k Q < Module.finrank k M := by omega
  exact ⟨Y, i, hi, inferInstance, inferInstance, hQ, hYdim, hQdim⟩

/-- An extension-closed property holding on zero objects and finite-dimensional simple objects
holds on every finite-dimensional graded module. Only extensions with finite-dimensional ends
are needed. -/
theorem finite_induction (X : GradedModuleCat.{v} 𝒜) [Module.Finite k X]
    (P : ObjectProperty (GradedModuleCat.{v} 𝒜))
    (hzero : ∀ M : GradedModuleCat.{v} 𝒜, IsZero M → P M)
    (hsimple : ∀ M : GradedModuleCat.{v} 𝒜, Module.Finite k M → Simple M → P M)
    (hext : ∀ {S : ShortComplex (GradedModuleCat.{v} 𝒜)},
      [Module.Finite k S.X₁] → [Module.Finite k S.X₃] →
      S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂) : P X := by
  classical
  induction hn : Module.finrank k X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hX : IsZero X
    · exact hzero X hX
    by_cases hs : Simple X
    · exact hsimple X inferInstance hs
    obtain ⟨Z, i, hi, hZ, hQ, _, hdimZ, hdimQ⟩ :=
      X.exists_mono_cokernel_finrank_lt hX hs
    have : Module.Finite k Z := hZ
    have : Module.Finite k (cokernelObj i) := hQ
    exact hext (shortExact_cokernelπ i) (ih _ (hn ▸ hdimZ) Z rfl)
      (ih _ (hn ▸ hdimQ) (cokernelObj i) rfl)

/-- Every nonzero finite-dimensional graded module has a simple graded quotient. The quotient
is finite-dimensional over the same field and lies in the same universe as the source. -/
theorem exists_simple_quotient (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M]
    (hM : ¬IsZero M) :
    ∃ (N : GradedModuleCat.{v} 𝒜) (f : M ⟶ N),
      Module.Finite k N ∧ Simple N ∧ Epi f := by
  classical
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hs : Simple M
    · exact ⟨M, 𝟙 M, inferInstance, hs, inferInstance⟩
    obtain ⟨Y, i, _, _, hQfinite, hQ, _, hdim⟩ :=
      M.exists_mono_cokernel_finrank_lt hM hs
    have : Module.Finite k (cokernelObj i) := hQfinite
    obtain ⟨N, f, hN, hsN, hf⟩ := ih _ (hn ▸ hdim) (cokernelObj i) hQ rfl
    have : Epi f := hf
    have : Epi (cokernelπ i) := (epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
    exact ⟨N, cokernelπ i ≫ f, hN, hsN, inferInstance⟩

/-- **A finite-dimensional graded module has finitely many simple targets.** For `X`
finite-dimensional over the field `k`, there is a finite family of finite-dimensional simple graded
modules such that every simple graded module receiving a nonzero morphism from `X`, that is,
every simple quotient of `X`, is isomorphic to a member of the family. (The proof collects the
composition factors of `X`, but the statement only records this coverage of simple quotients.)
No shifts are involved, and nothing is assumed about the algebra. -/
theorem exists_fin_family_iso_of_ne_zero_to_simple (X : GradedModuleCat.{v} 𝒜)
    [Module.Finite k X] :
    ∃ (r : ℕ) (S : Fin r → GradedModuleCat.{v} 𝒜), (∀ i, Module.Finite k (S i) ∧ Simple (S i)) ∧
      ∀ (N : GradedModuleCat.{v} 𝒜) [Simple N] (f : X ⟶ N), f ≠ 0 → ∃ i, Nonempty (N ≅ S i) := by
  refine finite_induction X (fun X ↦ ∃ (r : ℕ) (S : Fin r → GradedModuleCat.{v} 𝒜),
      (∀ i, Module.Finite k (S i) ∧ Simple (S i)) ∧
        ∀ (N : GradedModuleCat.{v} 𝒜) [Simple N] (f : X ⟶ N), f ≠ 0 → ∃ i, Nonempty (N ≅ S i))
    (fun M hM ↦ ⟨0, Fin.elim0, Fin.rec0, fun _ _ f hf ↦ (hf (hM.eq_of_src f 0)).elim⟩)
    (fun M hfin hM ↦ ⟨1, fun _ ↦ M, fun _ ↦ ⟨hfin, hM⟩, fun _ _ f hf ↦
      have := isIso_of_hom_simple hf
      ⟨0, ⟨(asIso f).symm⟩⟩⟩) ?_
  rintro S - - hS ⟨r₁, S₁, h₁, H₁⟩ ⟨r₂, S₂, h₂, H₂⟩
  refine ⟨r₁ + r₂, Fin.append S₁ S₂, Fin.addCases
    (fun i ↦ by rw [Fin.append_left]; exact h₁ i) (fun i ↦ by rw [Fin.append_right]; exact h₂ i),
    fun N _ f hf ↦ ?_⟩
  by_cases h : S.f ≫ f = 0
  · -- `f` vanishes on the subobject, so it factors through the quotient `S.X₃`.
    have := hS.epi_g
    obtain ⟨i, hi⟩ := H₂ N (hS.exact.desc f h) fun h' ↦ hf (by rw [← hS.exact.g_desc f h, h',
      Limits.comp_zero])
    exact ⟨Fin.natAdd r₁ i, by simpa using hi⟩
  · obtain ⟨i, hi⟩ := H₁ N (S.f ≫ f) h
    exact ⟨Fin.castAdd r₂ i, by simpa using hi⟩

/-- Every nonzero finite-dimensional graded module contains a simple graded submodule.
The simple source is finite-dimensional and lies in the same universe as the ambient module. -/
theorem exists_simple_submodule (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M]
    (hM : ¬IsZero M) :
    ∃ (S : GradedModuleCat.{v} 𝒜) (i : S ⟶ M), Simple S ∧ Mono i := by
  classical
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hs : Simple M
    · exact ⟨M, 𝟙 M, hs, inferInstance⟩
    obtain ⟨Y, i, hi, hi₀, hiiso⟩ := exists_mono_ne_zero_not_isIso_of_not_simple hM hs
    have : Mono i := hi
    have hinj := (mono_iff_injective i).1 hi
    have : Module.Finite k Y := FiniteDimensional.of_injective (i.hom.restrictScalars k) hinj
    have hY : ¬IsZero Y := fun h ↦ hi₀ (h.eq_of_src _ _)
    have hdim : Module.finrank k Y < Module.finrank k M := by
      refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective
        (f := i.hom.restrictScalars k) hinj) ?_
      intro heq
      exact hiiso ((isIso_iff_bijective i).2 ⟨hinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := i.hom.restrictScalars k) heq).1 hinj⟩)
    obtain ⟨S, j, hS, hj⟩ := ih _ (hn ▸ hdim) Y hY rfl
    have : Mono j := hj
    exact ⟨S, j ≫ i, hS, inferInstance⟩

end TauCeti.GradedModuleCat
