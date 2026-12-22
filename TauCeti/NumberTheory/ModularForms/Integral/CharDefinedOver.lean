/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composite
public import TauCeti.NumberTheory.ModularForms.Integral.Rational
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
import TauCeti.RepresentationTheory.GaloisDescent.Coordinatewise

/-!
# Cusp forms with a character, defined over a subfield of `ℂ`

Let `χ` be a character of `(ℤ/N)ˣ` with values in a subfield `K` of `ℂ`. The forms in `S_k(N, χ)`
whose `q`-expansion coefficients at `∞` lie in `K` form a `K`-structure on `S_k(N, χ)`: they are a
finite-dimensional `K`-space whose dimension is that of `S_k(N, χ)` over `ℂ`, and they span it. For
trivial `χ` this applies to every subfield `K`, in particular to `K = ℚ`, and gives the cusp forms
on `Γ₀(N)` with rational coefficients.

The condition on `χ` is needed. The diamond translates `⟨u⟩ f = χ(u) f` of a form with coefficients
in `K` have coefficients in `K`, so if `f ≠ 0` the values `χ(u)` lie in `K`. Conversely, when they
do, every automorphism of `ℂ` fixing `K` fixes `χ`. It then acts on the `q`-expansions of
`S_k(N, χ)`, and descent gives a basis with coefficients in `K`.

For every `χ` the space is stable under every Hecke operator `T_n`, by the divisor-sum formula for
the coefficients of `T_n f`, whose terms involve only values of `χ`, powers of integers and
coefficients of `f`.

## Main definitions

* `TauCeti.CuspForm.charDefinedOver K k χ`: the forms of character `χ` with coefficients in `K`.
* `TauCeti.CuspForm.charDefinedOverInclusion K k χ`: its inclusion into `S_k(N, χ)`.
* `TauCeti.CuspForm.qExpansionCoeffDefinedOverₗ n`: the `n`-th coefficient, with values in `K`.

## Main results

* `TauCeti.CuspForm.apply_mem_of_mem_charDefinedOver`: if such a form is nonzero, `χ` takes its
  values in `K`.
* `TauCeti.CuspForm.span_charDefinedOver`: if `χ` takes its values in `K`, these forms span
  `S_k(N, χ)` over `ℂ`.
* `TauCeti.CuspForm.finrank_charDefinedOver`: their dimension over `K` is then `dim S_k(N, χ)`.
* `TauCeti.CuspForm.heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_charDefinedOver`: they are
  stable under every `T_n`.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §3.5 and §6.2.
-/

public noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 Module

open scoped MatrixGroups

namespace TauCeti.CuspForm

variable {N : ℕ} (K : IntermediateField ℚ ℂ) (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)

/-- The cusp forms of weight `k` and character `χ` on `Γ₁(N)` whose `q`-expansion coefficients at
`∞` all lie in the subfield `K` of `ℂ`, as a `K`-subspace of `S_k(Γ₁(N))`. It is the intersection of
`TauCeti.CuspForm.definedOver K N k` with `S_k(N, χ)`. -/
def charDefinedOver : Submodule K (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  definedOver K N k ⊓ (cuspFormCharSpace k χ).restrictScalars K

variable {K k χ}

/-- Membership in `charDefinedOver`: the form is defined over `K` and has character `χ`. -/
@[simp]
theorem mem_charDefinedOver_iff {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    f ∈ charDefinedOver K k χ ↔ f ∈ definedOver K N k ∧ f ∈ cuspFormCharSpace k χ :=
  Iff.rfl

/-- **The character of a nonzero form defined over `K` takes its values in `K`**: the diamond
translate `⟨u⟩ f = χ(u) f` is again defined over `K`. So `charDefinedOver K k χ` is zero unless `χ`
takes its values in `K`. -/
theorem apply_mem_of_mem_charDefinedOver {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ charDefinedOver K k χ) (hf₀ : f ≠ 0) (u : (ZMod N)ˣ) : (χ u : ℂ) ∈ K := by
  rw [← smul_mem_definedOver_iff hf.1 hf₀,
    ← diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ u hf.2]
  exact diamondOpCusp_mem_definedOver u hf.1

variable (K k χ) in
/-- The inclusion of the forms of character `χ` defined over `K` into `S_k(N, χ)`. -/
def charDefinedOverInclusion : charDefinedOver K k χ →ₗ[K] cuspFormCharSpace k χ :=
  Submodule.inclusion (inf_le_right : _ ≤ (cuspFormCharSpace k χ).restrictScalars K)

/-- The inclusion into `S_k(N, χ)` does not change the underlying cusp form. -/
@[simp]
theorem coe_charDefinedOverInclusion_apply (f : charDefinedOver K k χ) :
    (charDefinedOverInclusion K k χ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) = f :=
  (rfl)

/-- The inclusion into `S_k(N, χ)` is injective. -/
theorem charDefinedOverInclusion_injective :
    Function.Injective (charDefinedOverInclusion K k χ) :=
  Submodule.inclusion_injective _

/-- The `n`-th `q`-expansion coefficient at `∞`, as a `K`-valued `K`-linear functional on the forms
of character `χ` defined over `K`. -/
def qExpansionCoeffDefinedOverₗ (n : ℕ) : charDefinedOver K k χ →ₗ[K] K where
  toFun f := ⟨(qExpansion 1 f.val).coeff n, mem_definedOver_iff.mp f.property.1 n⟩
  map_add' f g := Subtype.ext <| by
    simp [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map N)]
  map_smul' c f := Subtype.ext <| by
    simp [algebra_compatible_smul ℂ c,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N)]

/-- In `ℂ`, the value of `qExpansionCoeffDefinedOverₗ n` is the `n`-th coefficient. -/
@[simp]
theorem coe_qExpansionCoeffDefinedOverₗ_apply (n : ℕ) (f : charDefinedOver K k χ) :
    (qExpansionCoeffDefinedOverₗ n f : ℂ) = (qExpansion 1 f.val).coeff n :=
  (rfl)

variable [NeZero N]

/-- The forms of character `χ` defined over `K` are a finite-dimensional `K`-space, and those
linearly independent over `K` stay so over `ℂ`. This holds for every `χ`, although the space is zero
when `χ` has a value outside `K`. -/
instance isLattice_charDefinedOver : (charDefinedOver K k χ).IsLattice ℂ :=
  inferInstanceAs ((definedOver K N k ⊓ (cuspFormCharSpace k χ).restrictScalars K).IsLattice ℂ)

/-- **The `K`-structure on `S_k(N, χ)`.** If `χ` takes its values in `K`, the forms of character `χ`
defined over `K` span `S_k(N, χ)` over `ℂ`. -/
theorem span_charDefinedOver (hχ : ∀ u, (χ u : ℂ) ∈ K) :
    Submodule.span ℂ (charDefinedOver K k χ : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      cuspFormCharSpace k χ := by
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦ hf.2) ?_
  let φ : cuspFormCharSpace k χ →ₗ[ℂ] ℕ → ℂ := LinearMap.pi fun n ↦
    (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) k n).comp
      (cuspFormCharSpace k χ).subtype
  -- an automorphism of `ℂ` fixing `K` fixes `χ`, so it conjugates forms of character `χ` to forms
  -- of character `χ`
  obtain ⟨b, hb⟩ := φ.exists_basis_apply_mem_range_algebraMap (K := K) fun τ f ↦ by
    obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f.val τ.toRingEquiv
    have hτ : (Units.map (τ.toRingEquiv : ℂ →* ℂ)).comp χ = χ :=
      MonoidHom.ext fun u ↦ Units.ext (τ.commutes ⟨_, hχ u⟩)
    refine ⟨⟨g, hτ ▸ mem_cuspFormCharSpace_of_qExpansion_diamond_eq_map
      (τ.toRingEquiv : ℂ →+* ℂ) f.property hg⟩, funext fun n ↦ ?_⟩
    simp [φ, qExpansion_eq_map_of_diamondOpCusp_eq_map hg]
  rw [← (cuspFormCharSpace k χ).map_subtype_top, ← b.span_eq, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨mem_definedOver_iff.mpr fun n ↦ by simpa [φ] using hb i n, (b i).property⟩

/-- If `χ` takes its values in `K`, the forms of character `χ` defined over `K` have dimension over
`K` the dimension of `S_k(N, χ)` over `ℂ`. -/
theorem finrank_charDefinedOver (hχ : ∀ u, (χ u : ℂ) ∈ K) :
    finrank K (charDefinedOver K k χ) = finrank ℂ (cuspFormCharSpace k χ) := by
  rw [← Submodule.IsLattice.finrank_span_eq_finrank ℂ (charDefinedOver K k χ),
    span_charDefinedOver hχ]

/-- **Hecke stability.** Every operator `T_n`, including those at indices sharing a factor with the
level, preserves the forms of character `χ` defined over `K`. The weight is arbitrary. -/
theorem heckeRingHomCuspCharSpace_heckeTCompositeGamma0_mem_charDefinedOver (n : ℕ)
    {f : cuspFormCharSpace k χ} (hf : f.val ∈ charDefinedOver K k χ) :
    (heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) f).val ∈
      charDefinedOver K k χ := by
  obtain rfl | hn := eq_or_ne n 0
  · simpa using hf
  obtain rfl | hf₀ := eq_or_ne f 0
  · simp
  refine ⟨mem_definedOver_iff.mpr fun m ↦ ?_, Subtype.property _⟩
  rw [qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 hn]
  refine sum_mem fun d _ ↦
    mul_mem (mul_mem ?_ (zpow_mem (natCast_mem K d) _)) (mem_definedOver_iff.mp hf.1 _)
  by_cases hd : IsUnit (d : ZMod N)
  · obtain ⟨u, hu⟩ := hd
    rw [← hu, MulChar.ofUnitHom_coe]
    exact apply_mem_of_mem_charDefinedOver hf (by simpa using hf₀) u
  · rw [MulChar.map_nonunit _ hd]
    exact zero_mem K

end TauCeti.CuspForm
