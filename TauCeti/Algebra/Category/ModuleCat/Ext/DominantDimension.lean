/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.RingTheory.DominantDimension.Basic
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.RingTheory.Artinian.Module

/-!
# The Ext criterion for dominant dimension

Over a left Artinian ring `A` of positive left dominant dimension, a finitely generated module `M`
has dominant dimension at least `n` exactly when `Extⁱ(T, M) = 0` for every `i < n` and every
finitely generated `T` with `Hom(T, A) = 0`. The forward implication holds over any ring and for
every `T` with `Hom(T, A) = 0` (`ModuleCat.subsingleton_ext_of_natCast_le_dominantDimension`). In
degree zero this tests whether `M` embeds into a finite power of a projective-injective module
containing the regular module. The higher degrees follow by dimension shifting along a
projective-injective coresolution.

For the regular module the degree-zero test already holds. The resulting criterion for
projective-injective dominant dimension over a left Artinian ring is an analogue of the
criterion Hoshino uses to prove left-right symmetry for flat dominant dimension.

Along a short exact sequence `0 → X → I → Z → 0` with `I` finitely generated and
projective-injective, the bound `n + 1` for `X` is the bound `n` for `Z`
(`ModuleCat.natCast_add_one_le_dominantDimension_iff_of_shortExact`).

## References

* M. Hoshino, *On dominant dimension of Noetherian rings*, Osaka J. Math. 26 (1989), 275–280,
  Lemma 2.2, for flat dominant dimension over left and right Noetherian rings.
-/

public section

open CategoryTheory CategoryTheory.Abelian TauCeti

universe u v

namespace ModuleCat

variable {A : Type u} [Ring A]

/-- A projective-injective embedding of the regular module lets the degree-zero case of the
Ext criterion detect which finitely generated modules admit a projective-injective embedding. -/
private theorem exists_mono_projective_injective_of_hom [IsArtinianRing A]
    (hA : 1 ≤ TauCeti.dominantDimension A) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hM : ∀ (T : ModuleCat.{u} A) [Module.Finite A T],
      Subsingleton (T →ₗ[A] A) → Subsingleton (T ⟶ M)) :
    ∃ (I : ModuleCat.{u} A) (j : M ⟶ I), Mono j ∧ Module.Finite A I ∧
      Projective I ∧ Injective I := by
  obtain ⟨J, j, hj, hJ, hP, hI⟩ := ObjectProperty.isSyzygy_one_iff.mp
    ((TauCeti.natCast_le_dominantDimension_iff A 1).mp (by simpa using hA))
  have : Module.Injective A J := Module.injective_module_of_injective_object A J
  have : Module.Projective A J := ModuleCat.projective_of_module_projective J
  obtain ⟨k, g, hg⟩ := IsArtinian.exists_injective_linearMap_pi (R := A) (M := M) (E := J)
    fun x hx ↦ by
      let S : Submodule A M := A ∙ x
      let T := ModuleCat.of A S
      have : Module.Finite A T := Module.Finite.span_singleton A x
      let ι : T ⟶ M := ModuleCat.ofHom S.subtype
      let y : S := ⟨x, Submodule.mem_span_singleton_self x⟩
      have hnz : ∃ f : T →ₗ[A] A, f ≠ 0 := by
        by_contra! h
        have hι := (hM T (subsingleton_of_forall_eq 0 h)).elim ι 0
        apply hx
        calc
          x = ι.hom y := rfl
          _ = 0 := by simpa using congrArg (fun g : T ⟶ M ↦ g.hom y) hι
      obtain ⟨f, hf⟩ := hnz
      have hj' := (ModuleCat.mono_iff_injective j).mp hj
      obtain ⟨g, hg⟩ := Module.Injective.extension_property A J S M S.subtype
        S.injective_subtype (j.hom.comp f)
      refine ⟨g, fun hgx ↦ hf ?_⟩
      apply (Submodule.linearMap_eq_zero_iff_of_eq_span f (S := {x}) (rfl : S = A ∙ x)).mpr
      rintro ⟨z, hz⟩
      obtain rfl := Set.mem_singleton_iff.mp hz
      apply hj'
      simpa [hgx, y] using (LinearMap.congr_fun hg y).symm
  exact ⟨ModuleCat.of A (Fin k → J), ModuleCat.ofHom g,
    (ModuleCat.mono_iff_injective _).mpr hg, inferInstance,
    (IsProjective.iff_projective (R := A) _).mp inferInstance,
    Module.injective_object_of_injective_module _ _⟩

/-- **Dominant dimension at least `n` forces Ext vanishing below `n`.** Over any ring, if a module
`M` has dominant dimension at least `n`, then `Extⁱ(T, M) = 0` for every `i < n` and every module
`T` with zero regular-module dual. -/
theorem subsingleton_ext_of_natCast_le_dominantDimension [Small.{v} A] (M : ModuleCat.{v} A)
    {n : ℕ} (h : (n : ℕ∞) ≤ dominantDimension M) (T : ModuleCat.{v} A)
    (hT : Subsingleton (T →ₗ[A] A)) : ∀ i < n, Subsingleton (Ext T M i) := by
  rw [CategoryTheory.natCast_le_dominantDimension_iff,
    hasProjectiveInjectiveCoresolution_iff_isSyzygy] at h
  induction n generalizing M with
  | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    obtain ⟨I, f, hf, ⟨hP, hI⟩, hc⟩ := ObjectProperty.isSyzygy_succ_iff_exists_mono.mp h
    rintro (i | i) hi
    · have := subsingleton_ext_of_projective_of_injective (I := I) hT 0
      exact ⟨fun x y ↦ Ext.postcomp_mk₀_injective_of_mono T f (Subsingleton.elim _ _)⟩
    · exact (subsingleton_ext_cokernel_iff f hT i).mp (ih _ hc i (Nat.lt_of_succ_lt_succ hi))

/-- Over a left Artinian ring of positive dominant dimension, the cutoff `n` for a finitely
generated module is equivalent to Ext vanishing in degrees below `n` against all finitely
generated modules with zero regular-module dual. -/
theorem natCast_le_dominantDimension_iff_forall_subsingleton_ext [IsArtinianRing A]
    (hA : 1 ≤ TauCeti.dominantDimension A) (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) :
    (n : ℕ∞) ≤ dominantDimension M ↔
      ∀ (T : ModuleCat.{u} A) [Module.Finite A T], Subsingleton (T →ₗ[A] A) →
        ∀ i < n, Subsingleton (Ext T M i) := by
  refine ⟨fun h T _ hT ↦ subsingleton_ext_of_natCast_le_dominantDimension M h T hT, ?_⟩
  rw [natCast_le_dominantDimension_iff_of_finite]
  induction n generalizing M with
  | zero => exact fun _ ↦ by simp [ObjectProperty.isSyzygy_zero]
  | succ n ih =>
    intro h
    rw [ObjectProperty.isSyzygy_succ_iff_exists_mono]
    obtain ⟨I, f, hf, hfin, hP, hI⟩ := exists_mono_projective_injective_of_hom hA M
      fun T _ hT ↦ Ext.addEquiv₀.subsingleton_congr.mp (h T hT 0 (Nat.zero_lt_succ n))
    exact ⟨I, f, hf, ⟨hfin, hP, hI⟩, ih _ fun T _ hT i hi ↦
      (subsingleton_ext_cokernel_iff f hT i).mpr (h T hT (i + 1) (Nat.succ_lt_succ hi))⟩

/-- **Dominant dimension along a projective-injective extension.** Over a left Artinian ring `A` of
positive dominant dimension, let `0 → X → I → Z → 0` be short exact with `I` finitely generated,
projective and injective. Then `X` has dominant dimension at least `n + 1` exactly when `Z` has
dominant dimension at least `n`. The backward implication holds over any ring. For the forward
one, `Extⁱ(T, Z) ≅ Extⁱ⁺¹(T, X)` for every `T` with `Hom(T, A) = 0`, since all Ext groups from
such `T` into `I` vanish; the Ext criterion then transfers the bound from `X` to `Z`. -/
theorem natCast_add_one_le_dominantDimension_iff_of_shortExact [IsArtinianRing A]
    (hA : 1 ≤ TauCeti.dominantDimension A) {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) [Projective S.X₂] [Injective S.X₂] [Module.Finite A S.X₂] (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ dominantDimension S.X₁ ↔ (n : ℕ∞) ≤ dominantDimension S.X₃ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Module.Finite A S.X₃ := Module.Finite.of_surjective S.g.hom hS.moduleCat_surjective_g
    rw [natCast_le_dominantDimension_iff_forall_subsingleton_ext hA]
    intro T _ hT i hi
    have h₁ := subsingleton_ext_of_natCast_le_dominantDimension S.X₁ h T hT (i + 1) (by omega)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ T hS x rfl (h₁.elim _ _)
    rw [(subsingleton_ext_of_projective_of_injective (I := S.X₂) hT i).elim y 0, Ext.zero_comp]
  · rw [CategoryTheory.natCast_le_dominantDimension_iff,
      hasProjectiveInjectiveCoresolution_iff_isSyzygy] at h ⊢
    exact (ObjectProperty.isSyzygy_succ_iff _ n S.X₁).2
      ⟨S, hS, ⟨Iso.refl _⟩, ⟨inferInstance, inferInstance⟩, h⟩

end ModuleCat

namespace TauCeti

/-- **Ext criterion for projective-injective dominant dimension.** This is the left Artinian
analogue of Hoshino's Lemma 2.2. If the left dominant dimension is positive, the cutoff `n + 1`
holds exactly when `Extⁱ(T, A)` vanishes for `1 ≤ i ≤ n` and every finitely generated left module
`T` with zero regular-module dual. -/
theorem succ_le_dominantDimension_iff_forall_subsingleton_ext {A : Type u} [Ring A]
    [IsArtinianRing A] (hA : 1 ≤ dominantDimension A) (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ dominantDimension A ↔
      ∀ (T : ModuleCat.{u} A) [Module.Finite A T], Subsingleton (T →ₗ[A] A) →
        ∀ i < n, Subsingleton (Ext T (ModuleCat.of A A) (i + 1)) := by
  rw [dominantDimension_eq_dominantDimension_of]
  refine ⟨fun h T _ hT i hi ↦ ModuleCat.subsingleton_ext_of_natCast_le_dominantDimension _ h T hT
    (i + 1) (Nat.succ_lt_succ hi), ?_⟩
  rw [ModuleCat.natCast_le_dominantDimension_iff_forall_subsingleton_ext hA]
  rintro h T hfin hT (i | i) hi
  · exact Ext.addEquiv₀.subsingleton_congr.mpr
      (ModuleCat.homEquiv.subsingleton_congr.mpr hT)
  · exact h T hT i (Nat.lt_of_succ_lt_succ hi)

end TauCeti
