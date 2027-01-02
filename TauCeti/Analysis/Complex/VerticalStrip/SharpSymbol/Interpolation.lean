/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.SharpSymbol.Basic
public import TauCeti.Analysis.Normed.Module.AffineSpectralLattice
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Complex.VerticalStrip.RapidDecay.Interpolation
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Interpolation by sharp spectral symbols

For lattice translates in a complement to a real subspace, a sharp symbol can be chosen nonzero
on any prescribed finite set of complex points. The proof interpolates on a containing affine
lattice after projecting away the subspace. A finite product enforces the support conditions for
several such families, and a second product over the finite group gives invariance. The finite set
can include points off all the lattice translates.

The construction follows Beuzart-Plessis, Liu, Zhang and Zhu, *Isolation of cuspidal spectrum,
with application to the Gan–Gross–Prasad conjecture*, §2.2, Lemma 2.10 (arXiv:1912.07169v3).
-/

public section

open Matrix TauCeti

variable {ι : Type*} [Fintype ι]
variable {θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))}

/-- If the set of translates is contained in an affine lattice and in a complement to `V`,
a moderate symbol can have finite shifted support for this family and be nonzero on an
arbitrary finite set `A`. -/
theorem IsCompl.exists_mem_moderateSymbols_finite_shiftedSupport
    {V U : Submodule ℝ (ι → ℝ)} {Y : Set (ι → ℝ)} (hVU : IsCompl V U)
    (hYU : Y ⊆ U) {κ : Type*} [Fintype κ] {b : κ → ι → ℂ}
    (hb : LinearIndependent ℂ b) {a : ι → ℂ}
    (hY : (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) '' Y ⊆ affineSpectralLattice a b)
    (A : Finset (ι → ℂ)) :
    ∃ μ ∈ moderateSymbols ι, (shiftedSupport V Y μ).Finite ∧ ∀ z ∈ A, μ z ≠ 0 := by
  classical
  let P := (U.projection V hVU.symm).toMatrix'
  let Pℂ (z : ι → ℂ) := P.map (↑) *ᵥ z
  obtain ⟨ν, hν, hdec, hzero, hA⟩ :=
    hb.exists_hasRapidVerticalDecay_affine_lattice_interpolation a (A.image Pℂ)
  refine ⟨ν ∘ Pℂ, comp_mulVec_mem_moderateSymbols (rapidSymbols_le_moderateSymbols
    (mem_rapidSymbols_iff_hasRapidVerticalDecay.2 ⟨hν, hdec⟩)) P, ?_, ?_⟩
  · have hinj : Function.Injective (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) :=
      fun y y' h ↦ funext fun i ↦ Complex.ofReal_injective (congrFun h i)
    refine ((A.image Pℂ).finite_toSet.preimage hinj.injOn).subset ?_
    intro y hy
    obtain ⟨hyY, α, hre, him, hne⟩ := mem_shiftedSupport_iff.1 hy
    have hα : Pℂ α = 0 := by
      have hproj (x : ι → ℝ) (hx : x ∈ V) : P *ᵥ x = 0 := by
        rw [LinearMap.toMatrix'_mulVec, Submodule.projection_apply_of_mem_right _ hx]
      funext i
      apply Complex.ext
      · simpa only [Pℂ, mulVec_re, Pi.zero_apply, Complex.zero_re] using
          congrFun (hproj _ hre) i
      · simpa only [Pℂ, mulVec_im, Pi.zero_apply, Complex.zero_im] using
          congrFun (hproj _ him) i
    have hPy : P *ᵥ y = y := by
      rw [LinearMap.toMatrix'_mulVec, Submodule.projection_apply_of_mem_left _ (hYU hyY)]
    have htranslate : Pℂ (α + fun i ↦ (y i : ℂ)) = fun i ↦ (y i : ℂ) := by
      simp only [Pℂ, mulVec_add, hα, zero_add, map_ofReal_mulVec, hPy]
    have hlat : (fun i ↦ (y i : ℂ)) ∈ affineSpectralLattice a b :=
      hY (Set.mem_image_of_mem _ hyY)
    by_contra hyA
    apply hne
    rw [Function.comp_apply, htranslate]
    exact hzero _ hlat hyA
  · exact fun z hz ↦ hA _ (Finset.mem_image_of_mem Pℂ hz)

/-- A finite collection of sets of translates, each contained in an affine lattice and in a
complement to its direction subspace, admits a common sharp symbol nonzero on any prescribed
finite set. -/
theorem Set.Finite.exists_mem_sharpSymbols_forall_ne_zero (hθ : θ.Finite)
    (hlat : ∀ VY ∈ θ, ∃ (U : Submodule ℝ (ι → ℝ)) (n : ℕ) (a : ι → ℂ) (b : Fin n → ι → ℂ),
      IsCompl VY.1 U ∧ VY.2 ⊆ U ∧ LinearIndependent ℂ b ∧
      (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) '' VY.2 ⊆ affineSpectralLattice a b)
    (A : Finset (ι → ℂ)) :
    ∃ μ ∈ sharpSymbols θ, ∀ z ∈ A, μ z ≠ 0 := by
  classical
  let : Fintype θ := hθ.fintype
  have hex (p : θ) :
      ∃ μ ∈ moderateSymbols ι, (shiftedSupport p.val.1 p.val.2 μ).Finite ∧
        ∀ z ∈ A, μ z ≠ 0 := by
    obtain ⟨U, n, a, b, hVU, hYU, hb, hY⟩ := hlat p.val p.property
    exact hVU.exists_mem_moderateSymbols_finite_shiftedSupport hYU hb hY A
  choose f hmod hsupp hne using hex
  refine ⟨∏ p, f p, mem_sharpSymbols_iff_mem_moderateSymbols.2
    ⟨Subalgebra.prod_mem _ fun p _ ↦ hmod p, ?_⟩, ?_⟩
  · intro p hp
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨p, hp⟩ : θ))]
    exact (hsupp ⟨p, hp⟩).subset shiftedSupport_mul_subset_right
  · intro z hz
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.2 fun p _ ↦ hne p z hz

/-- **Weyl-invariant sharp interpolation.** If each set of translates in a finite collection is
contained in an affine lattice and in a complement to its direction subspace, there is a sharp
symbol invariant under a finite group of real matrices and nonzero on a prescribed finite set. -/
theorem Subgroup.exists_mem_sharpSymbols_invariant_forall_ne_zero [DecidableEq ι]
    (W : Subgroup (GL ι ℝ)) [Finite W] (hθ : θ.Finite)
    (hlat : ∀ VY ∈ θ, ∃ (U : Submodule ℝ (ι → ℝ)) (n : ℕ) (a : ι → ℂ) (b : Fin n → ι → ℂ),
      IsCompl VY.1 U ∧ VY.2 ⊆ U ∧ LinearIndependent ℂ b ∧
      (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) '' VY.2 ⊆ affineSpectralLattice a b)
    (A : Finset (ι → ℂ)) :
    ∃ μ ∈ sharpSymbols θ ⊓ (invariantFunctions W).toNonUnitalSubalgebra, ∀ z ∈ A, μ z ≠ 0 := by
  classical
  let := Fintype.ofFinite W
  let B := Finset.univ.biUnion fun w : W ↦
    A.image fun z ↦ (((w : GL ι ℝ) : Matrix ι ι ℝ).map (↑) *ᵥ z)
  obtain ⟨μ, hμ, hne⟩ := hθ.exists_mem_sharpSymbols_forall_ne_zero hlat B
  refine ⟨_, prod_comp_mulVec_mem_sharpSymbols W hμ, fun z hz ↦
    (prod_comp_mulVec_ne_zero_iff W μ z).2 fun w ↦ hne _
      (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ w, Finset.mem_image_of_mem _ hz⟩)⟩

/-- A Weyl-invariant sharp symbol can be normalized to take value `1` at a prescribed point. -/
theorem Subgroup.exists_mem_sharpSymbols_invariant_apply_eq_one [DecidableEq ι]
    (W : Subgroup (GL ι ℝ)) [Finite W] (hθ : θ.Finite)
    (hlat : ∀ VY ∈ θ, ∃ (U : Submodule ℝ (ι → ℝ)) (n : ℕ) (a : ι → ℂ) (b : Fin n → ι → ℂ),
      IsCompl VY.1 U ∧ VY.2 ⊆ U ∧ LinearIndependent ℂ b ∧
      (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) '' VY.2 ⊆ affineSpectralLattice a b)
    (z : ι → ℂ) :
    ∃ μ ∈ sharpSymbols θ ⊓ (invariantFunctions W).toNonUnitalSubalgebra, μ z = 1 := by
  obtain ⟨μ, hμ, hne⟩ := W.exists_mem_sharpSymbols_invariant_forall_ne_zero hθ hlat {z}
  have hz := hne z (Finset.mem_singleton_self z)
  exact ⟨(μ z)⁻¹ • μ, SMulMemClass.smul_mem _ hμ,
    by simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hz]⟩
