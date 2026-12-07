/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.LinearIndependent.Semilinear

/-!
# Leading symbols and filtration descent for linear maps

For a faithful algebra map `B → K` and a unit `w : Kˣ`, scalar multiplication `y ↦ y • (w : K)` is
injective (`FaithfulSMul.smul_unit_injective`), so `LinearEquiv.toSpanSingletonOfInjective`
identifies `B` with the cyclic submodule `B ∙ w`. For any `R₀`-algebra homomorphism
`θ : B →ₐ[R₀] C`, any `R₀`-linear map `f : T →ₗ[R₀] span B {(w : K)}` therefore induces a
*leading symbol* `f.leadingSymbol θ : T →ₛₗ[algebraMap R₀ C] C` sending `x` to `θ y` for the unique
`y : B` with `y • (w : K) = f x`.

In a filtration with consecutive steps `B ∙ (π * w) ⊆ B ∙ w`, where `ker θ` maps into `B ∙ π`, a
vanishing leading symbol forces `f` to take values in the deeper step `B ∙ (π * w)`. A motivating
example is `B = B_dR⁺`, `K = B_dR`, `w = t^(-u)`, and `θ : B_dR⁺ → ℂ_p`, where `f.leadingSymbol θ`
is the Hodge–Tate symbol of a filtered form. We establish the algebraic API (`0`, `+`, `-`, `•`,
`∑`), equivariance under compatible endomorphisms and scalar operators, and filtration descent into
`B ∙ (π * w)`, showing in particular that a finite-rank family `S` of equivariant leading symbols
is spanned modulo `B ∙ (π * w)` by at most `d` of its members, with coefficients from `F` whose
images in `C` are `σC`-fixed.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Kisin/Modules.lean` (`New.Lift.KummerChart.JumpLattice.leadingSymbol`,
  `leadingSymbol_gal`, `leadingSymbol_zeta`, `sub_sum_mem_formsOfType_pred`,
  `exists_span_formsOfType_mod_pred`, `formsOfType_subset_pred_of_notMem`).
-/

public section

open Submodule

namespace LinearMap

section Basic

variable {R₀ B K C T : Type*} [CommSemiring R₀] [CommSemiring B] [Semiring K] [CommSemiring C]
  [Algebra R₀ B] [Algebra R₀ K] [Algebra R₀ C] [Algebra B K] [IsScalarTower R₀ B K]
  [FaithfulSMul B K] [AddCommMonoid T] [Module R₀ T]

/-- The leading symbol of `f : T →ₗ[R₀] span B {(w : K)}`, sending `x` to `θ y` for the unique
`y : B` with `y • (w : K) = f x`. -/
noncomputable def leadingSymbol {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C) :
    T →ₛₗ[algebraMap R₀ C] C where
  toFun x := θ ((LinearEquiv.toSpanSingletonOfInjective (w : K)
    (FaithfulSMul.smul_unit_injective B K w)).symm (f x))
  map_add' x₁ x₂ := by simp
  map_smul' r x := by simp [← algebraMap_smul B, smul_eq_mul]

/-- Evaluation formula for `LinearMap.leadingSymbol`. -/
theorem leadingSymbol_apply {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C) (x : T) :
    f.leadingSymbol θ x = θ ((LinearEquiv.toSpanSingletonOfInjective (w : K)
      (FaithfulSMul.smul_unit_injective B K w)).symm (f x)) := by
  rfl

/-- The leading symbol of `f` at `x` equals `θ y` whenever `y • (w : K) = f x`. -/
theorem leadingSymbol_apply_eq {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C)
    {x : T} {y : B} (hy : y • (w : K) = (f x : K)) :
    f.leadingSymbol θ x = θ y := by
  have h : f x = ⟨y • (w : K), mem_span_singleton.mpr ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
  rw [leadingSymbol_apply, h, LinearEquiv.toSpanSingletonOfInjective_symm_mk_smul]

/-- The leading symbol of the zero linear map is zero. -/
@[simp]
theorem leadingSymbol_zero {w : Kˣ} (θ : B →ₐ[R₀] C) :
    (0 : T →ₗ[R₀] span B {(w : K)}).leadingSymbol θ = 0 := by
  ext x; simp [leadingSymbol_apply]

/-- The leading symbol of a sum of two linear maps is the sum of their leading symbols. -/
@[simp]
theorem leadingSymbol_add {w : Kˣ} (f g : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C) :
    (f + g).leadingSymbol θ = f.leadingSymbol θ + g.leadingSymbol θ := by
  ext x; simp [leadingSymbol_apply]

/-- The leading symbol of a scalar multiple by `a : B` is scaled by `θ a`. -/
@[simp]
theorem leadingSymbol_smul {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C) (a : B) :
    (a • f).leadingSymbol θ = θ a • f.leadingSymbol θ := by
  ext x; simp [leadingSymbol_apply]

/-- The leading symbol of a finite sum of linear maps is the sum of their leading symbols. -/
@[simp]
theorem leadingSymbol_sum {ι : Type*} (s : Finset ι) {w : Kˣ}
    (f : ι → (T →ₗ[R₀] span B {(w : K)})) (θ : B →ₐ[R₀] C) :
    (∑ i ∈ s, f i).leadingSymbol θ = ∑ i ∈ s, (f i).leadingSymbol θ := by
  ext x; simp [leadingSymbol_apply]

/-- If `f` is equivariant under `ρ : T → T` and compatible ring endomorphisms `(σB, σK, σC)` with
`σK w = c • w`, then its leading symbol transforms with twist `θ c`. -/
theorem leadingSymbol_map_of_equivariant {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C)
    {σB : B →+* B} {σK : K →+* K} {σC : C →+* C} {ρ : T → T} {c : B}
    (hBK : ∀ b, σK (algebraMap B K b) = algebraMap B K (σB b)) (hθ : ∀ b, θ (σB b) = σC (θ b))
    (hw : σK (w : K) = c • (w : K)) (hρ : ∀ x, (f (ρ x) : K) = σK (f x : K)) (x : T) :
    f.leadingSymbol θ (ρ x) = θ c * σC (f.leadingSymbol θ x) := by
  obtain ⟨y, hy⟩ := mem_span_singleton.mp (f x).property
  have hmul : (c * σB y) • (w : K) = (f (ρ x) : K) := by
    calc (c * σB y) • (w : K)
        = σB y • (c • (w : K)) := by rw [mul_comm, mul_smul]
      _ = σK (y • (w : K)) := by simp [Algebra.smul_def, hBK, hw]
      _ = (f (ρ x) : K) := by rw [hy, hρ]
  rw [leadingSymbol_apply_eq f θ hmul, leadingSymbol_apply_eq f θ hy, map_mul, hθ]

/-- If `ζ : T → T` satisfies `f (ζ x) = a • f x` for `a : B`, then `ζ` acts on the leading symbol
of `f` by multiplication by `θ a`. -/
theorem leadingSymbol_map_of_smul {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C)
    {ζ : T → T} {a : B} (hζ : ∀ x, (f (ζ x) : K) = a • (f x : K)) (x : T) :
    f.leadingSymbol θ (ζ x) = θ a * f.leadingSymbol θ x := by
  obtain ⟨y, hy⟩ := mem_span_singleton.mp (f x).property
  have hmul : (a * y) • (w : K) = (f (ζ x) : K) := by rw [mul_smul, hy, hζ]
  rw [leadingSymbol_apply_eq f θ hmul, leadingSymbol_apply_eq f θ hy, map_mul]

/-- If `ker θ` maps into `B ∙ π` and `f.leadingSymbol θ x = 0`, then
`(f x : K) ∈ span B {π * (w : K)}`. -/
theorem mem_span_singleton_of_leadingSymbol_eq_zero {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)})
    (θ : B →ₐ[R₀] C) {π : K} (hker : ∀ y : B, θ y = 0 → algebraMap B K y ∈ span B {π})
    {x : T} (h0 : f.leadingSymbol θ x = 0) : (f x : K) ∈ span B {π * (w : K)} := by
  obtain ⟨y, hy⟩ := mem_span_singleton.mp (f x).property
  have hθy : θ y = 0 := by
    rwa [← leadingSymbol_apply_eq f θ hy]
  exact hy ▸ Submodule.smul_mem_span_singleton_of_algebraMap_mem (hker y hθy) (w : K)

end Basic

section Descent

variable {R₀ B K C T : Type*} [CommSemiring R₀] [CommRing B] [Ring K] [CommRing C]
  [Algebra R₀ B] [Algebra R₀ K] [Algebra R₀ C] [Algebra B K] [IsScalarTower R₀ B K]
  [FaithfulSMul B K] [AddCommMonoid T] [Module R₀ T]

/-- The leading symbol of the negation of a linear map is the negation of its leading symbol. -/
@[simp]
theorem leadingSymbol_neg {w : Kˣ} (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C) :
    (-f).leadingSymbol θ = -f.leadingSymbol θ := by
  ext x; simp [leadingSymbol_apply]

/-- The leading symbol of a difference of linear maps is the difference of their leading symbols. -/
@[simp]
theorem leadingSymbol_sub {w : Kˣ} (f g : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C) :
    (f - g).leadingSymbol θ = f.leadingSymbol θ - g.leadingSymbol θ := by
  ext x; simp [leadingSymbol_apply]

/-- If `ker θ` maps into `B ∙ π` and
`∑ m ∈ s, θ (c m) * (g m).leadingSymbol θ x = f.leadingSymbol θ x`, then
`((f - ∑ m ∈ s, c m • g m) x : K) ∈ span B {π * (w : K)}`. -/
theorem sub_sum_mem_span_singleton_of_leadingSymbol_eq {ι : Type*} {w : Kˣ}
    (f : T →ₗ[R₀] span B {(w : K)}) (θ : B →ₐ[R₀] C) {π : K}
    (hker : ∀ y : B, θ y = 0 → algebraMap B K y ∈ span B {π}) {s : Finset ι}
    (g : ι → (T →ₗ[R₀] span B {(w : K)})) {c : ι → B} {x : T}
    (hsym : ∑ m ∈ s, θ (c m) * (g m).leadingSymbol θ x = f.leadingSymbol θ x) :
    ((f - ∑ m ∈ s, c m • g m) x : K) ∈ span B {π * (w : K)} := by
  refine mem_span_singleton_of_leadingSymbol_eq_zero (f - ∑ m ∈ s, c m • g m) θ hker ?_
  simp [hsym]

end Descent

end LinearMap

namespace TauCeti

section FiniteRank

variable {R₀ B K C T : Type*} [CommSemiring R₀] [CommRing B] [Ring K] [Field C]
  [Algebra R₀ B] [Algebra R₀ K] [Algebra R₀ C] [Algebra B K] [IsScalarTower R₀ B K]
  [FaithfulSMul B K] [AddCommMonoid T] [Module R₀ T]

/-- If `ker θ` maps into `B ∙ π`, `θ` is `F`-compatible, and the leading symbols of
`S : Set (T →ₗ[R₀] span B {(w : K)})` transform equivariantly under surjective maps `ρ g : T → T`
and endomorphisms `σC g : C →+* C` whose fixed points descend to `F`, and span a `C`-subspace of
rank `≤ d`, then `r ≤ d` forms in `S` span `S` over `σC`-fixed elements of `F` modulo
`B ∙ (π * w)`. -/
theorem exists_fin_le_sub_sum_mem_span_singleton {F G : Type*} [CommSemiring F]
    [Algebra F B] [Algebra F C] {w : Kˣ}
    (θ : B →ₐ[R₀] C) {π : K}
    (hθF : ∀ a : F, θ (algebraMap F B a) = algebraMap F C a)
    (hker : ∀ y : B, θ y = 0 → algebraMap B K y ∈ span B {π})
    (S : Set (T →ₗ[R₀] span B {(w : K)})) {ρ : G → T → T} (hρ : ∀ g, Function.Surjective (ρ g))
    {σC : G → C →+* C} {χ : G → C}
    (hact : ∀ μ ∈ S, ∀ (g : G) (x : T), μ.leadingSymbol θ (ρ g x) =
      χ g * σC g (μ.leadingSymbol θ x))
    (hfixed : ∀ c : C, (∀ g, σC g c = c) → ∃ a : F, algebraMap F C a = c) {d : ℕ}
    (hrank : Module.rank C (span C (Set.range fun μ : S ↦ μ.val.leadingSymbol θ)) ≤ d) :
    ∃ r ≤ d, ∃ ν : Fin r → S, ∀ μ ∈ S, ∃ c : Fin r → F,
      (∀ m g, σC g (algebraMap F C (c m)) = algebraMap F C (c m)) ∧
      ∀ x, ((μ - ∑ m, algebraMap F B (c m) • (ν m : T →ₗ[R₀] span B {(w : K)})) x : K) ∈
        span B {π * (w : K)} := by
  let sym : S → (T →ₛₗ[algebraMap R₀ C] C) := fun μ ↦ μ.val.leadingSymbol θ
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' C sym
  let b := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have : Module.Free C (span C (Set.range sym)) := Module.Free.of_basis b
  have hfin : Module.Finite C (span C (Set.range sym)) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  have : Finite κ := Module.Finite.finite_basis b
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ d := by
    rw [← finrank_span_eq_card hli, hspan]
    exact Module.finrank_le_of_rank_le hrank
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let ν : Fin (Fintype.card κ) → S := a ∘ e
  have hb_indep : LinearIndependent C (sym ∘ ν) := hli.comp e e.injective
  have hb_span : span C (Set.range (sym ∘ ν)) = span C (Set.range sym) := by
    rw [← hspan]; congr 1
    rw [← Function.comp_assoc, Set.range_comp, e.range_eq_univ, Set.image_univ]
  refine ⟨Fintype.card κ, hcard, ν, fun μ hμ ↦ ?_⟩
  obtain ⟨coeff, hcoeff⟩ :=
    (mem_span_range_iff_exists_fun C).mp (hb_span.ge (subset_span ⟨⟨μ, hμ⟩, rfl⟩))
  have ha_fixed (g : G) (m : Fin (Fintype.card κ)) : σC g (coeff m) = coeff m :=
    hb_indep.map_coeff_eq_of_equivariant hcoeff (hρ g)
      (fun k x ↦ hact (ν k).val (ν k).property g x) (fun x ↦ hact μ hμ g x) m
  choose c hc using fun m ↦ hfixed (coeff m) (fun g ↦ ha_fixed g m)
  refine ⟨c, fun m g ↦ by rw [hc m, ha_fixed g m], fun x ↦ ?_⟩
  exact μ.sub_sum_mem_span_singleton_of_leadingSymbol_eq θ hker (fun m ↦ (ν m).val)
    (c := fun m ↦ algebraMap F B (c m))
    (by simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Function.comp_apply, hθF, hc] using DFunLike.congr_fun hcoeff x)

end FiniteRank

end TauCeti
