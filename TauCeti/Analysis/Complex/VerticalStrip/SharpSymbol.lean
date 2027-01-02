/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import TauCeti.Analysis.Complex.VerticalStrip.InvariantSymbol
import Mathlib.Topology.Bornology.Basic
import TauCeti.Analysis.Complex.VerticalStrip.RapidDecay.Interpolation
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Sharp spectral symbols

For a real form of a real reductive group, each involution `ϑ` of its real-form set `θ` gives a
real subspace `h*_ϑ` of the real Cartan dual and a discrete set `Y_ϑ` of translates, and the
spectral symbols are measured on the lattice-translated strips of
`TauCeti.Analysis.Complex.VerticalStrip.ShiftedSymbol`. A symbol `μ` is **sharp** if, in addition
to being moderate on all these strips and on the vertical strips, for each `ϑ ∈ θ` its
restriction `α ↦ μ (α + ϖ)` to the complexification of `h*_ϑ` vanishes identically for all but
finitely many translates `ϖ ∈ Y_ϑ`. This is a condition on restrictions to translated
subspaces, not on the support of `μ` itself. The Weyl-invariant sharp symbols are the
archimedean factors of the multipliers with which Beuzart-Plessis, Liu, Zhang and Zhu isolate
cuspidal spectrum.

As in `TauCeti.Analysis.Complex.VerticalStrip.ShiftedSymbol`, everything is in coordinates
`ι → ℂ`, and an involution enters only through its pair `(V, Y)` of a real subspace
`V ≤ ι → ℝ` and a set `Y ⊆ ι → ℝ`; the trivial involution has the pair `(⊤, {0})`.

The translates `ϖ ∈ Y` at which `μ` does not vanish identically on `V_ℂ + ϖ` form the
*shifted support* `TauCeti.shiftedSupport V Y μ`. The sharp symbols `TauCeti.sharpSymbols θ`
are the moderate symbols for `insert (⊤, {0}) θ` whose shifted supports for `θ` are finite. They
form a non-unital subalgebra: the constant `1` is sharp exactly when every `Y` is finite. On a
translate outside the shifted support a function vanishes, and the finitely many remaining
translates lie in one vertical strip, so a sharp symbol is the same as a moderate symbol on
vertical strips with finite shifted supports
(`TauCeti.mem_sharpSymbols_iff_mem_moderateSymbols`). Consequently the product of a moderate
symbol on vertical strips and a sharp symbol is sharp, which is the module structure of the sharp
symbols over the moderate ones, and the product of the translates of a sharp symbol under a
finite group of real matrices is an invariant sharp symbol. Sharp symbols pull back along the
complexification of a real matrix that maps each pair of one set into a pair of another, provided
it is injective on the translates; in particular an invertible matrix mapping the pairs of `θ` to
pairs of `θ`, such as a Weyl group element, preserves `θ`'s sharp symbols.

## Main definitions

* `TauCeti.shiftedSupport V Y μ`: the translates `ϖ ∈ Y` such that `μ` is not identically zero on
  `V_ℂ + ϖ`.
* `TauCeti.sharpSymbols θ`: the non-unital subalgebra of sharp symbols for a set `θ` of pairs.

## Main results

* `TauCeti.mem_shiftedModerateSymbols_of_mem_moderateSymbols`: a moderate symbol on vertical
  strips with finite shifted supports for `Θ` is moderate on the strips of `Θ`.
* `TauCeti.mem_sharpSymbols_iff_mem_moderateSymbols`: sharp symbols are the moderate symbols on
  vertical strips with finite shifted supports.
* `TauCeti.mul_mem_sharpSymbols`: the product of a moderate symbol and a sharp symbol is sharp.
* `TauCeti.one_mem_sharpSymbols_iff`, `TauCeti.sharpSymbols_eq_of_forall_finite`: `1` is sharp
  exactly when all sets of translates are finite, and then every moderate symbol is sharp.
* `TauCeti.comp_mulVec_mem_sharpSymbols`: pullback of sharp symbols along a real matrix
  compatible with the pairs; `TauCeti.comp_mulVec_mem_sharpSymbols_of_mapsTo` for an
  invertible matrix mapping the pairs of `θ` to pairs of `θ`.
* `TauCeti.prod_comp_mulVec_mem_sharpSymbols`: the product of the translates of a sharp symbol
  under a finite group of real matrices is an invariant sharp symbol.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.2, Definition 2.8(3)
  and Remark 2.9.
-/

public section

open Complex Matrix

namespace TauCeti

variable {ι κ : Type*}

/-! ### Shifted supports -/

/-- The **shifted support** of a function `μ` on `ι → ℂ` for a real subspace `V` of `ι → ℝ` and
a set `Y ⊆ ι → ℝ` of translates: the `ϖ ∈ Y` such that `μ` does not vanish identically on the
translate `V_ℂ + ϖ` of the complexification of `V` (the `α` with real and imaginary parts in
`V`). -/
def shiftedSupport (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (μ : (ι → ℂ) → ℂ) :
    Set (ι → ℝ) :=
  {ϖ ∈ Y | ∃ α : ι → ℂ, (fun i ↦ (α i).re) ∈ V ∧ (fun i ↦ (α i).im) ∈ V ∧
    μ (α + fun i ↦ (ϖ i : ℂ)) ≠ 0}

variable {V V' : Submodule ℝ (ι → ℝ)} {Y Y' : Set (ι → ℝ)} {μ ν : (ι → ℂ) → ℂ} {ϖ : ι → ℝ}

theorem mem_shiftedSupport_iff :
    ϖ ∈ shiftedSupport V Y μ ↔ ϖ ∈ Y ∧ ∃ α : ι → ℂ, (fun i ↦ (α i).re) ∈ V ∧
      (fun i ↦ (α i).im) ∈ V ∧ μ (α + fun i ↦ (ϖ i : ℂ)) ≠ 0 :=
  Iff.rfl

theorem shiftedSupport_subset : shiftedSupport V Y μ ⊆ Y :=
  fun _ h ↦ h.1

/-- On a translate `V_ℂ + ϖ` with `ϖ ∈ Y` outside the shifted support, the function vanishes. -/
theorem apply_add_eq_zero_of_notMem_shiftedSupport (hϖ : ϖ ∈ Y)
    (h : ϖ ∉ shiftedSupport V Y μ) {α : ι → ℂ} (hre : (fun i ↦ (α i).re) ∈ V)
    (him : (fun i ↦ (α i).im) ∈ V) :
    μ (α + fun i ↦ (ϖ i : ℂ)) = 0 :=
  by_contra fun h' ↦ h ⟨hϖ, α, hre, him, h'⟩

/-- The shifted support grows with the subspace and the set of translates. -/
theorem shiftedSupport_mono (hV : V ≤ V') (hY : Y ⊆ Y') :
    shiftedSupport V Y μ ⊆ shiftedSupport V' Y' μ :=
  fun _ ⟨hϖ, α, hre, him, h⟩ ↦ ⟨hY hϖ, α, hV hre, hV him, h⟩

@[simp]
theorem shiftedSupport_zero : shiftedSupport V Y 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, h⟩ ↦ h rfl

/-- Every translate lies in the shifted support of the constant `1`. -/
@[simp]
theorem shiftedSupport_one : shiftedSupport V Y 1 = Y := by
  refine Set.Subset.antisymm shiftedSupport_subset fun ϖ hϖ ↦ ⟨hϖ, 0, ?_, ?_, one_ne_zero⟩ <;>
    simpa [Pi.zero_def] using V.zero_mem

theorem shiftedSupport_add_subset :
    shiftedSupport V Y (μ + ν) ⊆ shiftedSupport V Y μ ∪ shiftedSupport V Y ν := by
  rintro ϖ ⟨hϖ, α, hre, him, h⟩
  by_contra hc
  rw [Set.mem_union, not_or] at hc
  exact h (by rw [Pi.add_apply, apply_add_eq_zero_of_notMem_shiftedSupport hϖ hc.1 hre him,
    apply_add_eq_zero_of_notMem_shiftedSupport hϖ hc.2 hre him, add_zero])

theorem shiftedSupport_mul_subset_left : shiftedSupport V Y (μ * ν) ⊆ shiftedSupport V Y μ :=
  fun _ ⟨hϖ, α, hre, him, h⟩ ↦ ⟨hϖ, α, hre, him, left_ne_zero_of_mul h⟩

theorem shiftedSupport_mul_subset_right : shiftedSupport V Y (μ * ν) ⊆ shiftedSupport V Y ν :=
  fun _ ⟨hϖ, α, hre, him, h⟩ ↦ ⟨hϖ, α, hre, him, right_ne_zero_of_mul h⟩

theorem shiftedSupport_smul_subset (c : ℂ) : shiftedSupport V Y (c • μ) ⊆ shiftedSupport V Y μ :=
  fun _ ⟨hϖ, α, hre, him, h⟩ ↦ ⟨hϖ, α, hre, him,
    right_ne_zero_of_mul (by simpa only [Pi.smul_apply, smul_eq_mul] using h)⟩

variable [Fintype ι]

/-- **Transport of shifted supports.** Let `A` be a real matrix mapping `V` into `V'` and `Y` into
`Y'`. Then the shifted support of `μ` composed with the complexification of `A` is mapped by `A`
into the shifted support of `μ`. -/
theorem shiftedSupport_comp_mulVec_subset {V' : Submodule ℝ (κ → ℝ)} {Y' : Set (κ → ℝ)}
    {μ : (κ → ℂ) → ℂ} {A : Matrix κ ι ℝ} (hV : Set.MapsTo A.mulVec V V')
    (hY : Set.MapsTo A.mulVec Y Y') :
    shiftedSupport V Y (fun z ↦ μ (A.map (↑) *ᵥ z)) ⊆ A.mulVec ⁻¹' shiftedSupport V' Y' μ := by
  rintro ϖ ⟨hϖ, α, hre, him, h⟩
  refine ⟨hY hϖ, A.map (↑) *ᵥ α, ?_, ?_, ?_⟩
  · rw [← mulVec_re]
    exact hV hre
  · rw [← mulVec_im]
    exact hV him
  · simpa only [mulVec_add, map_ofReal_mulVec] using h

/-! ### Moderate symbols with finite shifted supports -/

/-- **Finite shifted supports give moderate growth on translated strips.** A moderate symbol on
vertical strips whose shifted supports for the pairs of `Θ` are finite is a moderate symbol for
`Θ`. -/
theorem mem_shiftedModerateSymbols_of_mem_moderateSymbols
    {Θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))} (hμ : μ ∈ moderateSymbols ι)
    (hΘ : ∀ VY ∈ Θ, (shiftedSupport VY.1 VY.2 μ).Finite) :
    μ ∈ shiftedModerateSymbols Θ := by
  refine mem_shiftedModerateSymbols_iff_exists_norm_le.2
    ⟨differentiable_of_mem_moderateSymbols hμ, fun VY hVY M ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hΘ VY hVY).isBounded
  obtain ⟨C, hC0, k, hC⟩ := exists_norm_le_of_mem_moderateSymbols hμ (M + R)
  refine ⟨C, k, fun z hz ↦ ?_⟩
  obtain ⟨α, hre, him, hM, ϖ, hϖ, rfl⟩ := mem_shiftedStrip_iff.1 hz
  by_cases h : ϖ ∈ shiftedSupport VY.1 VY.2 μ
  · refine hC _ ?_
    have hre' : (fun i ↦ ((α + fun i ↦ (ϖ i : ℂ)) i).re) = (fun i ↦ (α i).re) + ϖ := by
      ext
      simp
    rw [hre']
    exact (norm_add_le _ _).trans (add_le_add hM (hR ϖ h))
  · rw [apply_add_eq_zero_of_notMem_shiftedSupport hϖ h hre him, norm_zero]
    positivity

/-! ### Sharp symbols -/

variable {θ θ' : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))}

/-- The **sharp symbols** for a set `θ` of pairs `(V, Y)`, each a real subspace of `ι → ℝ` and a
set of translates: the moderate symbols for `θ` together with the trivial pair `(⊤, {0})` whose
shifted supports `TauCeti.shiftedSupport V Y μ` are finite for every `(V, Y) ∈ θ`, that is, whose
restrictions to the translates `V_ℂ + ϖ` vanish identically for all but finitely many `ϖ ∈ Y`.
They form a non-unital subalgebra of the functions on `ι → ℂ`, closed under multiplication by
moderate symbols (`TauCeti.mul_mem_sharpSymbols`); it contains `1` only if every `Y` is finite
(`TauCeti.one_mem_sharpSymbols_iff`). -/
def sharpSymbols (θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))) :
    NonUnitalSubalgebra ℂ ((ι → ℂ) → ℂ) where
  carrier := {μ | μ ∈ shiftedModerateSymbols (insert (⊤, {0}) θ) ∧
    ∀ VY ∈ θ, (shiftedSupport VY.1 VY.2 μ).Finite}
  add_mem' hμ hν := ⟨add_mem hμ.1 hν.1, fun VY hVY ↦
    ((hμ.2 VY hVY).union (hν.2 VY hVY)).subset shiftedSupport_add_subset⟩
  zero_mem' := ⟨zero_mem _, fun VY _ ↦ by simp⟩
  mul_mem' hμ hν := ⟨mul_mem hμ.1 hν.1, fun VY hVY ↦
    (hμ.2 VY hVY).subset shiftedSupport_mul_subset_left⟩
  smul_mem' c _ hμ := ⟨Subalgebra.smul_mem _ hμ.1 c, fun VY hVY ↦
    (hμ.2 VY hVY).subset (shiftedSupport_smul_subset c)⟩

theorem mem_sharpSymbols_iff :
    μ ∈ sharpSymbols θ ↔ μ ∈ shiftedModerateSymbols (insert (⊤, {0}) θ) ∧
      ∀ VY ∈ θ, (shiftedSupport VY.1 VY.2 μ).Finite :=
  Iff.rfl

/-- **Sharp symbols are the moderate symbols with finite shifted supports.** Moderate growth on
the translated strips of `θ` is automatic for a moderate symbol on vertical strips whose shifted
supports for `θ` are finite. -/
theorem mem_sharpSymbols_iff_mem_moderateSymbols :
    μ ∈ sharpSymbols θ ↔
      μ ∈ moderateSymbols ι ∧ ∀ VY ∈ θ, (shiftedSupport VY.1 VY.2 μ).Finite := by
  refine ⟨fun h ↦ ⟨shiftedModerateSymbols_le_moderateSymbols (Set.mem_insert _ _) h.1, h.2⟩,
    fun h ↦ ⟨mem_shiftedModerateSymbols_of_mem_moderateSymbols h.1 ?_, h.2⟩⟩
  rintro VY (rfl | hVY)
  · exact (Set.finite_singleton 0).subset shiftedSupport_subset
  · exact h.2 VY hVY

/-- Sharp symbols are moderate symbols for `θ` together with the trivial pair. -/
theorem sharpSymbols_le_shiftedModerateSymbols :
    sharpSymbols θ ≤ (shiftedModerateSymbols (insert (⊤, {0}) θ)).toNonUnitalSubalgebra :=
  fun _ h ↦ h.1

/-- Sharp symbols are moderate symbols on vertical strips. -/
theorem sharpSymbols_le_moderateSymbols :
    sharpSymbols θ ≤ (moderateSymbols ι).toNonUnitalSubalgebra :=
  fun _ h ↦ (mem_sharpSymbols_iff_mem_moderateSymbols.1 h).1

/-- Enlarging `θ` shrinks the sharp symbols. -/
theorem sharpSymbols_anti (h : θ ⊆ θ') : sharpSymbols θ' ≤ sharpSymbols θ := fun _ hμ ↦
  mem_sharpSymbols_iff_mem_moderateSymbols.2
    ⟨(mem_sharpSymbols_iff_mem_moderateSymbols.1 hμ).1, fun VY hVY ↦
      (mem_sharpSymbols_iff_mem_moderateSymbols.1 hμ).2 VY (h hVY)⟩

/-- **Sharp symbols are a module over the moderate symbols.** The product of a moderate symbol on
vertical strips and a sharp symbol is a sharp symbol. -/
theorem mul_mem_sharpSymbols (hμ : μ ∈ moderateSymbols ι) (hν : ν ∈ sharpSymbols θ) :
    μ * ν ∈ sharpSymbols θ := by
  rw [mem_sharpSymbols_iff_mem_moderateSymbols] at hν ⊢
  exact ⟨mul_mem hμ hν.1, fun VY hVY ↦ (hν.2 VY hVY).subset shiftedSupport_mul_subset_right⟩

/-- The constant `1` is a sharp symbol exactly when every set of translates in `θ` is finite; so
the sharp symbols are non-unital as soon as some `Y` is infinite, as for the compact torus. -/
theorem one_mem_sharpSymbols_iff :
    (1 : (ι → ℂ) → ℂ) ∈ sharpSymbols θ ↔ ∀ VY ∈ θ, VY.2.Finite := by
  simp only [mem_sharpSymbols_iff_mem_moderateSymbols, shiftedSupport_one]
  exact and_iff_right (one_mem _)

/-- If every set of translates in `θ` is finite, as for a split torus, sharpness imposes no
condition beyond moderate growth on vertical strips. -/
theorem sharpSymbols_eq_of_forall_finite (hθ : ∀ VY ∈ θ, VY.2.Finite) :
    sharpSymbols θ = (moderateSymbols ι).toNonUnitalSubalgebra :=
  le_antisymm sharpSymbols_le_moderateSymbols fun _ hμ ↦
    mem_sharpSymbols_iff_mem_moderateSymbols.2
      ⟨hμ, fun VY hVY ↦ (hθ VY hVY).subset shiftedSupport_subset⟩

/-! ### Pullback and the Weyl action -/

variable [Fintype κ]

/-- **Pullback of sharp symbols.** Let `A` be a real matrix, viewed as a linear map
`(ι → ℝ) → (κ → ℝ)`, such that every pair `(V, Y)` of `θ` is mapped into some pair `(V', Y')` of
`θ'`, with `A` injective on `Y`. If `μ` is a sharp symbol for `θ'`, then `μ` composed with the
complexification `z ↦ A *ᵥ z` of `A` is a sharp symbol for `θ`. -/
theorem comp_mulVec_mem_sharpSymbols {θ' : Set (Submodule ℝ (κ → ℝ) × Set (κ → ℝ))}
    {μ : (κ → ℂ) → ℂ} (hμ : μ ∈ sharpSymbols θ') {A : Matrix κ ι ℝ}
    (hA : ∀ VY ∈ θ, ∃ VY' ∈ θ', Set.MapsTo A.mulVec VY.1 VY'.1 ∧
      Set.MapsTo A.mulVec VY.2 VY'.2 ∧ Set.InjOn A.mulVec VY.2) :
    (fun z ↦ μ (A.map (↑) *ᵥ z)) ∈ sharpSymbols θ := by
  rw [mem_sharpSymbols_iff_mem_moderateSymbols] at hμ ⊢
  refine ⟨comp_mulVec_mem_moderateSymbols hμ.1 A, fun VY hVY ↦ ?_⟩
  obtain ⟨VY', hVY', hV, hY, hinj⟩ := hA VY hVY
  exact Set.Finite.of_finite_image ((hμ.2 VY' hVY').subset
    (Set.image_subset_iff.2 (shiftedSupport_comp_mulVec_subset hV hY)))
    (hinj.mono shiftedSupport_subset)

/-- **The Weyl action preserves sharp symbols.** If an invertible real matrix `g` maps every pair
`(V, Y)` of `θ` to a pair `(g V, g Y)` of `θ`, as a Weyl group element does for a set of
involutions stable under Weyl conjugation, then `μ ↦ μ ∘ g` preserves the sharp symbols for
`θ`. -/
theorem comp_mulVec_mem_sharpSymbols_of_mapsTo [DecidableEq ι] {g : GL ι ℝ}
    (hθ : Set.MapsTo (fun VY ↦ (VY.1.map (g : Matrix ι ι ℝ).mulVecLin,
      (g : Matrix ι ι ℝ).mulVec '' VY.2)) θ θ)
    (hμ : μ ∈ sharpSymbols θ) :
    (fun z ↦ μ ((g : Matrix ι ι ℝ).map (↑) *ᵥ z)) ∈ sharpSymbols θ :=
  comp_mulVec_mem_sharpSymbols hμ fun _ hVY ↦ ⟨_, hθ hVY,
    fun _ hv ↦ Submodule.mem_map_of_mem hv, Set.mapsTo_image _ _,
    (mulVec_injective_of_isUnit g.isUnit).injOn⟩

/-- **Weyl products of sharp symbols.** For a finite group `W` of real matrices, the product
`∏ w ∈ W, μ (w *ᵥ z)` of the `W`-translates of a sharp symbol `μ` is a `W`-invariant sharp symbol,
whether or not `θ` is stable under `W`. -/
theorem prod_comp_mulVec_mem_sharpSymbols [DecidableEq ι] (W : Subgroup (GL ι ℝ)) [Fintype W]
    (hμ : μ ∈ sharpSymbols θ) :
    (fun z ↦ ∏ w : W, μ (((w : GL ι ℝ) : Matrix ι ι ℝ).map (↑) *ᵥ z)) ∈
      sharpSymbols θ ⊓ (invariantFunctions W).toNonUnitalSubalgebra := by
  classical
  refine ⟨?_, prod_comp_mulVec_mem_invariantFunctions W μ⟩
  have hmod : (fun z ↦ ∏ w ∈ Finset.univ.erase (1 : W),
      μ (((w : GL ι ℝ) : Matrix ι ι ℝ).map (↑) *ᵥ z)) ∈ moderateSymbols ι := by
    rw [← Finset.prod_fn]
    exact Subalgebra.prod_mem _ fun w _ ↦
      comp_mulVec_mem_moderateSymbols (sharpSymbols_le_moderateSymbols hμ) _
  have heq : (fun z ↦ ∏ w : W, μ (((w : GL ι ℝ) : Matrix ι ι ℝ).map (↑) *ᵥ z)) =
      (fun z ↦ ∏ w ∈ Finset.univ.erase (1 : W), μ (((w : GL ι ℝ) : Matrix ι ι ℝ).map (↑) *ᵥ z)) *
        μ := by
    ext z
    rw [Pi.mul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : W))]
    simp
  rw [heq]
  exact mul_mem_sharpSymbols hmod hμ

end TauCeti

/-! ### Examples: the split and the compact torus -/

section Examples

open TauCeti

/-- For a split torus, with the trivial involution only and `Y₁ = {0}`, every moderate symbol is
sharp. -/
example (ι : Type*) [Fintype ι] :
    sharpSymbols {((⊤ : Submodule ℝ (ι → ℝ)), ({0} : Set (ι → ℝ)))} =
      (moderateSymbols ι).toNonUnitalSubalgebra :=
  sharpSymbols_eq_of_forall_finite (by simp)

/-- For the compact torus `U(1)`, with `h*_ϑ = 0` and `Y_ϑ = ℤ`, the constant `1` is not a sharp
symbol. -/
example : (1 : (Fin 1 → ℂ) → ℂ) ∉
    sharpSymbols {(⊥, Set.range fun n : ℤ ↦ fun _ : Fin 1 ↦ (n : ℝ))} := by
  rw [one_mem_sharpSymbols_iff, Set.forall_mem_singleton]
  exact Set.infinite_range_of_injective fun m n h ↦ by exact_mod_cast congrFun h 0

/-- For the compact torus `U(1)`, with `h*_ϑ = 0` and `Y_ϑ = ℤ`, some sharp symbol, a damped
`sin (π z) / (π z)`, is nonzero at `0` and vanishes at every other integer. -/
example : ∃ ν ∈ sharpSymbols {(⊥, Set.range fun n : ℤ ↦ fun _ : Fin 1 ↦ (n : ℝ))},
    ν 0 ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ν (fun _ ↦ n) = 0 := by
  obtain ⟨ν, hν, hdec, hzero, hA⟩ :=
    ((linearIndependent_unique_iff (v := fun _ : Fin 1 ↦ (1 : Fin 1 → ℂ))).2
      one_ne_zero).exists_hasRapidVerticalDecay_affine_lattice_interpolation 0 {0}
  -- The integer points form the affine lattice `0 + ℤ • 1`.
  have hlat (n : ℤ) : (fun _ : Fin 1 ↦ (n : ℂ)) ∈ affineSpectralLattice 0
      (fun _ : Fin 1 ↦ (1 : Fin 1 → ℂ)) :=
    mem_affineSpectralLattice.2 ⟨fun _ ↦ n, by ext; simp⟩
  have hn (n : ℤ) (hn : n ≠ 0) : ν (fun _ ↦ n) = 0 :=
    hzero _ (hlat n) (by simpa [funext_iff] using hn)
  refine ⟨ν, mem_sharpSymbols_iff_mem_moderateSymbols.2
    ⟨rapidSymbols_le_moderateSymbols (mem_rapidSymbols_iff_hasRapidVerticalDecay.2 ⟨hν, hdec⟩),
      ?_⟩, hA 0 (Finset.mem_singleton_self 0), hn⟩
  -- The shifted support is contained in `{0}`.
  rw [Set.forall_mem_singleton]
  refine (Set.finite_singleton 0).subset ?_
  rintro _ ⟨⟨n, rfl⟩, α, hre, him, h⟩
  have hα : α = 0 := by
    ext i
    apply Complex.ext
    · simpa using congrFun ((Submodule.mem_bot ℝ).1 hre) i
    · simpa using congrFun ((Submodule.mem_bot ℝ).1 him) i
  subst hα
  by_contra hn0
  exact h (by simpa using hn n (by rintro rfl; exact hn0 (funext fun _ ↦ by simp)))

end Examples
