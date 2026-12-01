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
* C. Xi, *On the finitistic dimension conjecture III*, J. Algebra 319 (2008), §1, for the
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

variable (k : Type u) [Field k]

local notation "T₂" => Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

local notation "P" => fun i : Fin 2 ↦ (Ideal.span {diagonalUnit k i} : Ideal (T₂))

/-- The upper off-diagonal matrix unit of `T₂(k)`. -/
private def upperUnit : T₂ :=
  ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (by decide : (0 : Fin 2) ≤ 1) _⟩

/-- The entries of a product in `T₂(k)`. -/
private theorem mul_apply (a b : T₂) (i j : Fin 2) :
    (a * b : Matrix (Fin 2) (Fin 2) k) i j = a.val i 0 * b.val 0 j + a.val i 1 * b.val 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The lower left entry of an element of `T₂(k)` vanishes. -/
private theorem apply_one_zero (a : T₂) : a.val 1 0 = 0 :=
  a.property (by decide : (0 : Fin 2) < 1)

/-- An element of `T₂(k)` is determined by its three upper entries. -/
private theorem ext_of_entries {a b : T₂} (h₀₀ : a.val 0 0 = b.val 0 0)
    (h₀₁ : a.val 0 1 = b.val 0 1) (h₁₁ : a.val 1 1 = b.val 1 1) : a = b := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact (apply_one_zero k a).trans (apply_one_zero k b).symm
  · exact h₁₁

/-- In a projective module over `T₂(k)`, an element fixed by the second diagonal idempotent and
killed by the upper matrix unit is zero. In `T₂(k)` itself such an element has zero first row
and zero second row. -/
private theorem eq_zero_of_projective {Q : Type u} [AddCommGroup Q] [Module T₂ Q]
    [Module.Projective T₂ Q] {w : Q} (h₁ : diagonalUnit k 1 • w = w)
    (h₀₁ : upperUnit k • w = 0) : w = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective T₂ Q›
  refine Function.LeftInverse.injective (g := Finsupp.linearCombination T₂ id)
    (LinearMap.congr_fun hs) (?_ : s w = s 0)
  rw [map_zero]
  refine Finsupp.ext fun i ↦ ?_
  have e₁ : diagonalUnit k 1 * s w i = s w i := by
    simpa [h₁] using (congrArg (· i) (s.map_smul (diagonalUnit k 1) w)).symm
  have e₀₁ : upperUnit k * s w i = 0 := by
    simpa [h₀₁] using (congrArg (· i) (s.map_smul (upperUnit k) w)).symm
  refine ext_of_entries k ?_ ?_ ?_
  · simpa [mul_apply, Matrix.single_apply] using (congrFun₂ (congrArg Subtype.val e₁) 0 0).symm
  · simpa [mul_apply, Matrix.single_apply] using (congrFun₂ (congrArg Subtype.val e₁) 0 1).symm
  · simpa [mul_apply, upperUnit, Matrix.single_apply] using
      congrFun₂ (congrArg Subtype.val e₀₁) 0 1

/-- **`dom.dim T₂(k) ≥ 1`.** The second column of `T₂(k)` is a faithful projective-injective
module, so `T₂(k)` embeds into a finite sum of copies of it. -/
theorem one_le_dominantDimension : 1 ≤ dominantDimension T₂ := by
  have := (isInjectiveEnvelope_firstColumnInclusion k).moduleInjective
  have : Module.Finite k (P 1) := Module.Finite.of_injective (((P 1).subtype).restrictScalars k)
    Subtype.val_injective
  have : FaithfulSMul T₂ (P 1) := by
    refine ⟨fun {a b} h ↦ ?_⟩
    have h₁ := congrArg (fun x : P 1 ↦ (x : T₂).val) (h ⟨_, Ideal.subset_span rfl⟩)
    have h₀₁ := congrArg (fun x : P 1 ↦ (x : T₂).val)
      (h ⟨_, Ideal.mul_mem_left _ (upperUnit k) (Ideal.subset_span rfl)⟩)
    simp only [Submodule.coe_smul, smul_eq_mul] at h₁ h₀₁
    refine ext_of_entries k ?_ ?_ ?_
    · simpa [mul_apply, upperUnit, Matrix.single_apply] using congrFun₂ h₀₁ 0 1
    · simpa [mul_apply, Matrix.single_apply] using congrFun₂ h₁ 0 1
    · simpa [mul_apply, Matrix.single_apply] using congrFun₂ h₁ 1 1
  exact one_le_dominantDimension_of_faithfulSMul k T₂ (P 1)

/-- **`dom.dim T₂(k) < 2`.** `T₂(k)` has no injective copresentation `0 → T₂(k) → I⁰ → I¹` by
projective-injective modules. Write `e₀₀` and `e₁₁` for the diagonal idempotents and `e₀₁` for
the upper matrix unit. Injectivity of `I⁰` extends the first column along its envelope, the second
column, so there is `z ∈ I⁰` with `e₁₁ z = z` and `e₀₁ z` the image of `e₀₀`. The image of `z` in
the projective module `I¹` is then zero, so `z` is the image of some `t ∈ T₂(k)` with
`e₀₁ t = e₀₀`; but the upper left entry of `e₀₁ t` is zero. -/
theorem not_two_le_dominantDimension : ¬ 2 ≤ dominantDimension T₂ := by
  rw [two_le_dominantDimension_iff]
  rintro ⟨I₀, I₁, f, g, w, hf, hex, ⟨-, -, hI₀⟩, ⟨-, hI₁, -⟩⟩
  have : Module.Injective T₂ I₀ := Module.injective_module_of_injective_object T₂ I₀
  have : Module.Projective T₂ I₁ := (IsProjective.iff_projective I₁).2 hI₁
  -- The restriction of `f` to the first column.
  let φ : P 0 →ₗ[T₂] I₀ :=
    { toFun x := f.hom x.val
      map_add' x y := map_add f.hom x.val y.val
      map_smul' a x := map_smul f.hom a x.val }
  obtain ⟨h, hh⟩ := Module.Injective.out (R := T₂) (Q := I₀) (X := P 0) (Y := P 1)
    (firstColumnInclusion k)
    (isInjectiveEnvelope_firstColumnInclusion k).injective φ
  let g₀ : P 0 := ⟨diagonalUnit k 0, Ideal.subset_span rfl⟩
  let g₁ : P 1 := ⟨diagonalUnit k 1, Ideal.subset_span rfl⟩
  have hg₁ : diagonalUnit k 1 • g₁ = g₁ := Subtype.ext (isIdempotentElem_diagonalUnit k 1).eq
  have hincl : upperUnit k • g₁ = firstColumnInclusion k g₀ := by
    refine Subtype.ext (ext_of_entries k ?_ ?_ ?_) <;>
      simp [g₀, g₁, upperUnit]
  have hz₁ : diagonalUnit k 1 • h g₁ = h g₁ := by rw [← map_smul, hg₁]
  have hz₀₁ : upperUnit k • h g₁ = f.hom (diagonalUnit k 0) := by
    rw [← map_smul, hincl, hh]
    rfl
  have hw : g.hom (h g₁) = 0 := by
    refine eq_zero_of_projective k (by rw [← map_smul, hz₁]) ?_
    rw [← map_smul, hz₀₁, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, w]
    rfl
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex _ hw
  have ht' : upperUnit k * t = diagonalUnit k 0 :=
    (ModuleCat.mono_iff_injective f).1 hf (by
      change f.hom (upperUnit k • t) = _
      rw [map_smul]
      exact (congrArg _ ht).trans hz₀₁)
  simpa [mul_apply, upperUnit, Matrix.single_apply, apply_one_zero] using
    congrFun₂ (congrArg Subtype.val ht') 0 0

/-- *dominantDimension_upperTriangular*: the upper triangular algebra `T₂(k)`, the path algebra
of `• → •`, has dominant dimension `1`. -/
example : dominantDimension T₂ = 1 := by
  refine le_antisymm (not_lt.1 fun h ↦ not_two_le_dominantDimension k ?_)
    (one_le_dominantDimension k)
  simpa [one_add_one_eq_two] using Order.add_one_le_of_lt h

/-- *not_ringEquiv_end_upperTriangular*: `T₂(k)` is not the endomorphism ring of a
generator-cogenerator of `mod A` for any Artin algebra `A`, since such endomorphism rings have
dominant dimension at least `2` (the forward Morita-Tachikawa direction). -/
example (R : Type*) [CommRing R] [IsArtinianRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A] (M : FGModuleCat.{u} A) (hM : IsGeneratorCogenerator M) :
    IsEmpty (Module.End A M.obj ≃+* T₂) :=
  ⟨fun e ↦ not_two_le_dominantDimension k
    (e.dominantDimension_eq ▸ two_le_dominantDimension_end R M hM)⟩

end UpperTriangularTwo

end TauCeti
