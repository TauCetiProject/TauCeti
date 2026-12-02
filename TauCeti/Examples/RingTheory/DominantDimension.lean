/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RingTheory.DominantDimension.Basic
import TauCeti.Algebra.Algebra.Frobenius.Basic
import TauCeti.Algebra.DualNumber.Trace
import TauCeti.Examples.RepresentationTheory.ArtinAlgebra.UpperTriangularNakayama
import TauCeti.RingTheory.Morita.Tachikawa.Basic

/-!
# Tests: dominant dimensions of small rings

The dominant dimension `dom.dim Γ` (`TauCeti.dominantDimension`) counts the projective-injective
terms at the start of an injective coresolution of the left regular module. This file computes it
for four rings.

* A left self-injective ring has dominant dimension `⊤`. This applies to the dual numbers `k[ε]`
  over a field, which are a Frobenius algebra, and to the zero ring.
* `dominantDimension ℤ = 0`, since the only projective-injective `ℤ`-module is `0`. The flat
  version of the dominant dimension is `1` for `ℤ`, so the two notions differ outside Artin
  algebras.
* The upper triangular algebra `T₂(k)`, the path algebra of `• → •`, has dominant dimension `1`.
  The second column `P₁` is projective, injective and faithful, so `T₂(k)` embeds into a sum of
  copies of it and `dom.dim T₂(k) ≥ 1`. The cokernel of the injective envelope of the first column
  is the simple module at the second vertex. It is killed by the first diagonal idempotent and by
  the upper matrix unit, and no nonzero element of a projective module is, so this cokernel embeds
  into no projective module and `dom.dim T₂(k) < 2`. Consequently `T₂(k)` is not the
  endomorphism ring of a generator-cogenerator of `mod A` for any Artin algebra `A` (a check of
  the Morita-Tachikawa correspondence).

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), §VI.5.
* C. Xi, *Frobenius bimodules and flat-dominant dimensions*, arXiv:1903.07921v1, §1, for the
  comparison with the flat version.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- *dominantDimension_dualNumber*: the dual numbers over a field are self-injective, as the
coefficient of `ε` is a Frobenius functional, so they have dominant dimension `⊤`. -/
example (k : Type u) [Field k] : dominantDimension (DualNumber k) = ⊤ := by
  have := ((isFrobeniusFunctional_smul_sndHom_iff k 1).2 fun _ h ↦ by simpa using h)
    |>.moduleInjective_self
  exact dominantDimension_eq_top_of_injective _

/-- *dominantDimension_zero_ring*: the zero ring has dominant dimension `⊤`. -/
example (Γ : Type u) [Ring Γ] [Subsingleton Γ] : dominantDimension Γ = ⊤ :=
  dominantDimension_eq_top_of_subsingleton Γ

/-- *dominantDimension_int*: `ℤ` has dominant dimension `0`. -/
example : dominantDimension ℤ = 0 :=
  dominantDimension_int

namespace UpperTriangularTwo

local notation "T₂" k => Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

local notation "P" k => fun i : Fin 2 ↦ (Ideal.span {diagonalUnit k i} : Ideal (T₂ k))

section CommRing

variable (k : Type u) [CommRing k]

/-- In a projective module over `T₂(k)`, an element fixed by the second diagonal idempotent and
killed by the upper matrix unit is zero. In `T₂(k)` itself such an element has zero first row
and zero second row. -/
private theorem eq_zero_of_projective {Q : Type u} [AddCommGroup Q] [Module (T₂ k) Q]
    [Module.Projective (T₂ k) Q] {w : Q} (h₁ : diagonalUnit k 1 • w = w)
    (h₀₁ : upperUnit k • w = 0) : w = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective (T₂ k) Q›
  refine Function.LeftInverse.injective (g := Finsupp.linearCombination (T₂ k) id)
    (LinearMap.congr_fun hs) (?_ : s w = s 0)
  rw [map_zero]
  refine Finsupp.ext fun i ↦ ?_
  have e₁ : diagonalUnit k 1 * s w i = s w i := by
    simpa [h₁] using (congrArg (· i) (s.map_smul (diagonalUnit k 1) w)).symm
  have e₀₁ : upperUnit k * s w i = 0 := by
    simpa [h₀₁] using (congrArg (· i) (s.map_smul (upperUnit k) w)).symm
  refine ext_entry k ?_ ?_ ?_
  · simpa [entry_mul, entry, Matrix.single_apply] using (congrArg (entry k · 0 0) e₁).symm
  · simpa [entry_mul, entry, Matrix.single_apply] using (congrArg (entry k · 0 1) e₁).symm
  · simpa [entry_mul, entry, Matrix.single_apply] using congrArg (entry k · 0 1) e₀₁

/-- **`dom.dim T₂(k) < 2`**: `T₂(k)` has no injective copresentation `0 → T₂(k) → I⁰ → I¹` by
projective-injective modules. This holds over every nontrivial commutative ring `k`. -/
theorem not_two_le_dominantDimension [Nontrivial k] : ¬ 2 ≤ dominantDimension (T₂ k) := by
  rw [two_le_dominantDimension_iff]
  rintro ⟨I₀, I₁, f, g, w, hf, hex, ⟨-, -, hI₀⟩, ⟨-, hI₁, -⟩⟩
  have : Module.Injective (T₂ k) I₀ := Module.injective_module_of_injective_object (T₂ k) I₀
  have : Module.Projective (T₂ k) I₁ := (IsProjective.iff_projective I₁).2 hI₁
  -- Write `e₀₀`, `e₁₁` for the diagonal idempotents and `e₀₁` for the upper matrix unit.
  -- Injectivity of `I⁰` extends the restriction of `f` to the first column along its inclusion
  -- `x ↦ x e₀₁` into the second column. The image `z` of `e₁₁` satisfies `e₁₁ z = z` and
  -- `e₀₁ z = f e₀₀`.
  let φ : (P k) 0 →ₗ[T₂ k] I₀ := f.hom ∘ₗ ((P k) 0).subtype
  obtain ⟨h, hh⟩ := Module.Injective.out (R := T₂ k) (Q := I₀) (X := (P k) 0) (Y := (P k) 1)
    (firstColumnInclusion k) (firstColumnInclusion_injective k) φ
  let g₀ : (P k) 0 := ⟨diagonalUnit k 0, Ideal.subset_span rfl⟩
  let g₁ : (P k) 1 := ⟨diagonalUnit k 1, Ideal.subset_span rfl⟩
  have hg₁ : diagonalUnit k 1 • g₁ = g₁ := Subtype.ext (isIdempotentElem_diagonalUnit k 1).eq
  have hincl : upperUnit k • g₁ = firstColumnInclusion k g₀ := by
    refine Subtype.ext (ext_entry k ?_ ?_ ?_) <;> simp [g₀, g₁, entry_mul, entry]
  have hz₁ : diagonalUnit k 1 • h g₁ = h g₁ := by rw [← map_smul, hg₁]
  have hz₀₁ : upperUnit k • h g₁ = f.hom (diagonalUnit k 0) := by
    rw [← map_smul, hincl, hh, LinearMap.comp_apply, Submodule.subtype_apply]
  -- The image of `z` in the projective module `I¹` is fixed by `e₁₁` and killed by `e₀₁`, so it
  -- is zero, and `z = f t` for some `t` with `e₀₁ t = e₀₀`.
  have hw : g.hom (h g₁) = 0 := by
    refine eq_zero_of_projective k (by rw [← map_smul, hz₁]) ?_
    rw [← map_smul, hz₀₁, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, w, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex _ hw
  have ht' : upperUnit k * t = diagonalUnit k 0 :=
    (ModuleCat.mono_iff_injective f).1 hf <| by
      rw [← smul_eq_mul, map_smul]
      exact (congrArg _ ht).trans hz₀₁
  -- The upper left entry of `e₀₁ t` is zero, while that of `e₀₀` is one.
  simpa [entry_mul, entry, Matrix.single_apply, entry_lower] using congrArg (entry k · 0 0) ht'

end CommRing

variable (k : Type u) [Field k]

/-- **`dom.dim T₂(k) ≥ 1`.** The second column of `T₂(k)` is a faithful projective-injective
module, so `T₂(k)` embeds into a finite sum of copies of it. -/
theorem one_le_dominantDimension : 1 ≤ dominantDimension (T₂ k) := by
  have := (isInjectiveEnvelope_firstColumnInclusion k).moduleInjective
  have : Module.Finite k ((P k) 1) := Module.Finite.of_injective
    ((((P k) 1).subtype).restrictScalars k) Subtype.val_injective
  have : FaithfulSMul (T₂ k) ((P k) 1) := by
    refine ⟨fun {a b} h ↦ ext_entry k ?_ ?_ ?_⟩
    · simpa [entry_mul, entry, Matrix.single_apply] using congrArg (entry k ·.val 0 1)
        (h ⟨_, Ideal.mul_mem_left _ (upperUnit k) (Ideal.subset_span rfl)⟩)
    · simpa [entry_mul, entry, Matrix.single_apply] using congrArg (entry k ·.val 0 1)
        (h ⟨_, Ideal.subset_span rfl⟩)
    · simpa [entry_mul, entry, Matrix.single_apply] using congrArg (entry k ·.val 1 1)
        (h ⟨_, Ideal.subset_span rfl⟩)
  exact one_le_dominantDimension_of_faithfulSMul k (T₂ k) ((P k) 1)

/-- *dominantDimension_upperTriangular*: the upper triangular algebra `T₂(k)`, the path algebra
of `• → •`, has dominant dimension `1`. -/
example : dominantDimension (T₂ k) = 1 := by
  refine le_antisymm (not_lt.1 fun h ↦ not_two_le_dominantDimension k ?_)
    (one_le_dominantDimension k)
  simpa [one_add_one_eq_two] using Order.add_one_le_of_lt h

/-- *not_ringEquiv_end_upperTriangular*: `T₂(k)` is not the endomorphism ring of a
generator-cogenerator of `mod A` for any Artin algebra `A`, since such endomorphism rings have
dominant dimension at least `2` (the forward Morita-Tachikawa direction). -/
example (R : Type*) [CommRing R] [IsArtinianRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A] (M : FGModuleCat.{u} A) (hM : IsGeneratorCogenerator M) :
    IsEmpty (Module.End A M.obj ≃+* (T₂ k)) :=
  ⟨fun e ↦ not_two_le_dominantDimension k
    (e.dominantDimension_eq ▸ two_le_dominantDimension_end R M hM)⟩

end UpperTriangularTwo

end TauCeti
