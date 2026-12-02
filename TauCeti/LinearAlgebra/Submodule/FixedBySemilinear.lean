/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Filter.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.LinearAlgebra.Pi.Map
import Mathlib.Data.Finsupp.Indicator
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Filter.Finite
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.Finsupp.SupportMinimal
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Closure of submodules spanned by vectors fixed by semilinear maps

Let `ρ g` (`g : G`) be ring endomorphisms of a commutative ring `B` without zero divisors, and
fix a filter `F` on `G`. Assuming every `F`-invariant fraction `b / c` of `B` satisfies `c ∣ b`:

* `TauCeti.exists_smul_eq_of_eventually_mapRange_eq`: an `F`-invariant ratio `w / b` in `ι →₀ B`
  factors as `b • a = w` with `a.support ⊆ w.support`.
* `TauCeti.le_of_fixed_mem_of_saturated`: a saturated, `F`-stable submodule of `ι →₀ B` is
  contained in any submodule holding all its `F`-fixed elements.
* `TauCeti.span_fixed_eq_top_pi`: closure of "spanned by `F`-fixed vectors" under finite products.
* `TauCeti.span_fixed_eq_top_of_saturated_range`: closure of "spanned by `F`-fixed vectors"
  under `F`-eventually equivariant embeddings with saturated range.
* `TauCeti.span_fixed_eq_top_of_retraction`: closure of "spanned by `F`-fixed vectors" under
  retractions into finite products of torsion-free `B`-modules.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), ch. 5.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0 license),
  `Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.fontaine_regularity`,
  `New.Period.le_of_fixed_mem_of_saturated`, `New.Period.IsAdmissible.of_retraction`).
-/

public section

open Module Submodule

namespace TauCeti

section Divisible

variable {G B ι : Type*} [CommSemiring B] {ρ : G → B →+* B} {F : Filter G}

/-- Assuming every `F`-invariant fraction `x / y` (`y ≠ 0`) of `B` satisfies `y ∣ x` (`hfrac`), if
`w : ι →₀ B` and `b ≠ 0` satisfy `b • mapRange (ρ g) w = ρ g b • w` for `F`-almost all `g`, then
`b • a = w` for some `a : ι →₀ B` with `a.support ⊆ w.support`. -/
theorem exists_smul_eq_of_eventually_mapRange_eq
    (hfrac : ∀ ⦃x y : B⦄, y ≠ 0 → (∀ᶠ g in F, ρ g x * y = x * ρ g y) → y ∣ x)
    {b : B} (w : ι →₀ B) (hb : b ≠ 0)
    (hratio : ∀ᶠ g in F, b • Finsupp.mapRange (ρ g) (map_zero _) w = ρ g b • w) :
    ∃ a : ι →₀ B, b • a = w ∧ a.support ⊆ w.support := by
  classical
  have hdvd (i : ι) : b ∣ w i := hfrac hb <| hratio.mono fun g hg ↦ by
    have hgi := DFunLike.congr_fun hg i
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul] at hgi
    rw [mul_comm (ρ g (w i)), hgi, mul_comm]
  choose c hc using hdvd
  let a : ι →₀ B := Finsupp.indicator w.support fun i _ ↦ c i
  refine ⟨a, Finsupp.ext fun i ↦ ?_, Finsupp.support_indicator_subset _ _⟩
  by_cases hi : i ∈ w.support
  · simp only [a, Finsupp.smul_apply, Finsupp.indicator_of_mem hi, smul_eq_mul, ← hc i]
  · simp only [a, Finsupp.smul_apply, Finsupp.indicator_of_notMem hi, smul_eq_mul,
      mul_zero, Finsupp.notMem_support_iff.mp hi]

end Divisible

section Saturated

variable {G B ι : Type*} [CommRing B] [IsCancelMulZero B] {ρ : G → B →+* B} {F : Filter G}

/-- Assuming every `F`-invariant fraction `b / c` (`c ≠ 0`) of `B` satisfies `c ∣ b` (`hfrac`), if
`W : Submodule B (ι →₀ B)` is saturated (`W.saturation (nonZeroDivisors B) = W`) and `F`-stable
under `Finsupp.mapRange (ρ g)`, then any submodule `W'` containing all `F`-fixed elements of `W`
satisfies `W ≤ W'`. -/
theorem le_of_fixed_mem_of_saturated
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    {W W' : Submodule B (ι →₀ B)}
    (hsat : W.saturation (nonZeroDivisors B) = W)
    (hstable : ∀ w ∈ W, ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) w ∈ W)
    (hfixed : ∀ w ∈ W, (∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) w = w) → w ∈ W') :
    W ≤ W' := by
  classical
  intro v hv
  -- Strong induction on the support size `#v.support`.
  induction hn : v.support.card using Nat.strong_induction_on generalizing v with
  | ind n ih =>
  by_cases hv0 : v = 0
  · exact hv0 ▸ W'.zero_mem
  -- Choose a support-minimal `u ∈ W` inside `v.support`.
  obtain ⟨u, hu, husupp⟩ := Submodule.exists_isSupportMinimal_support_subset hv hv0
  obtain ⟨k, hku⟩ := hu.support_nonempty
  have hk : u k ≠ 0 := Finsupp.mem_support_iff.mp hku
  -- Factor `u = u k • a` via `hfrac`; saturation gives `a ∈ W`, `a k = 1`, so support minimality
  -- fixes `a`.
  have hratio : ∀ᶠ g in F, u k • Finsupp.mapRange (ρ g) (map_zero _) u = ρ g (u k) • u :=
    (hstable u hu.mem).mono fun g hg ↦ by
      simpa only [Finsupp.mapRange_apply] using
        hu.smul_eq_smul_of_support_subset hg Finsupp.support_mapRange k
  obtain ⟨a, hua, hasupp⟩ := exists_smul_eq_of_eventually_mapRange_eq hfrac u hk hratio
  have haW : a ∈ W :=
    Submodule.saturation_eq_self_iff.mp hsat _ (mem_nonZeroDivisors_of_ne_zero hk) a
      (hua.symm ▸ hu.mem)
  have hak : a k = 1 := mul_left_cancel₀ hk (by
    simpa only [Finsupp.smul_apply, smul_eq_mul, mul_one] using DFunLike.congr_fun hua k)
  have hafix : ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) a = a :=
    (hstable a haW).mono fun g hg ↦ smul_right_injective (ι →₀ B) hk <| by
      have hga := hu.smul_eq_smul_of_support_subset hg (Finsupp.support_mapRange.trans hasupp) k
      simpa only [Finsupp.mapRange_apply, hak, map_one, one_smul, hua] using hga
  -- Subtracting `v k • a` cancels coordinate `k` inside `v.support`, so the IH applies.
  have hv'supp : (v - v k • a).support ⊆ v.support.erase k := by
    refine (Finsupp.support_sub_subset_erase_of_apply_eq (i := k) (by simp [hak])).trans ?_
    rw [Finset.union_eq_left.mpr (Finsupp.support_smul.trans (hasupp.trans husupp))]
  have hv'W' : v - v k • a ∈ W' :=
    ih _ ((Finset.card_le_card hv'supp).trans_lt (hn ▸ Finset.card_erase_lt_of_mem (husupp hku)))
      (W.sub_mem hv (W.smul_mem _ haW)) rfl
  simpa only [sub_add_cancel] using W'.add_mem hv'W' (W'.smul_mem (v k) (hfixed a haW hafix))

/-- A finite product of `B`-modules spanned by their `F`-fixed vectors is spanned by its
`F`-fixed vectors under the coordinatewise semilinear action `LinearMap.piMapₛₗ`. -/
theorem span_fixed_eq_top_pi {G B κ : Type*} [Semiring B] [Finite κ]
    {ρ : G → B →+* B} {F : Filter G}
    {M : κ → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module B (M i)]
    {τ : ∀ i, (g : G) → M i →ₛₗ[ρ g] M i}
    (hM : ∀ i, span B {x : M i | ∀ᶠ g in F, τ i g x = x} = ⊤) :
    span B {x : ∀ i, M i | ∀ᶠ g in F, LinearMap.piMapₛₗ (fun i ↦ τ i g) x = x} = ⊤ := by
  classical
  cases nonempty_fintype κ
  rw [eq_top_iff]
  intro x _
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ ↦ ?_
  have hle : Submodule.map (LinearMap.single B M i)
      (span B {y : M i | ∀ᶠ g in F, τ i g y = y}) ≤
      span B {z : ∀ j, M j | ∀ᶠ g in F, LinearMap.piMapₛₗ (fun k ↦ τ k g) z = z} := by
    rw [Submodule.map_span]
    refine span_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    refine hy.mono fun g hg ↦ funext fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [hg]
    · simp [hji]
  exact hle ⟨x i, by rw [hM i]; trivial, rfl⟩

/-- **Descent along a saturated embedding.** Assuming every `F`-invariant fraction `b / c` (`c ≠ 0`)
of `B` satisfies `c ∣ b` (`hfrac`), if `M` is a torsion-free `B`-module spanned by its `F`-fixed
vectors and `f : W →ₗ[B] M` is an injective, pointwise `F`-eventually equivariant map with
saturated range, then `W` is spanned by its `F`-fixed vectors. -/
theorem span_fixed_eq_top_of_saturated_range {W M : Type*}
    [AddCommMonoid W] [Module B W] {σ : (g : G) → W →ₛₗ[ρ g] W}
    [AddCommGroup M] [Module B M] [IsTorsionFree B M] {τ : (g : G) → M →ₛₗ[ρ g] M}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hM : span B {x : M | ∀ᶠ g in F, τ g x = x} = ⊤)
    (f : W →ₗ[B] M) (hf_inj : Function.Injective f)
    (hf_sat : (LinearMap.range f).saturation (nonZeroDivisors B) = LinearMap.range f)
    (hf_eq : ∀ x : W, ∀ᶠ g in F, f (σ g x) = τ g (f x)) :
    span B {x : W | ∀ᶠ g in F, σ g x = x} = ⊤ := by
  obtain ⟨s, b, hb⟩ := exists_basis_forall_eventually_apply_eq hfrac hM
  let Θ : W →ₗ[B] s →₀ B := b.repr.toLinearMap ∘ₗ f
  have hΘ (x : W) : Θ x = b.repr (f x) := rfl
  have hΘ_inj : Function.Injective Θ := b.repr.injective.comp hf_inj
  have hΘ_smul (x : W) : ∀ᶠ g in F, Θ (σ g x) = Finsupp.mapRange (ρ g) (map_zero _) (Θ x) := by
    filter_upwards [hf_eq x, b.eventually_repr_apply_eq_mapRange hb (f x)] with g hgf hgr
    rw [hΘ, hgf, hgr, ← hΘ]
  have hstable : ∀ y ∈ LinearMap.range Θ,
      ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) y ∈ LinearMap.range Θ := by
    rintro _ ⟨w, rfl⟩
    exact (hΘ_smul w).mono fun g hg ↦ ⟨σ g w, hg⟩
  have hfixed : ∀ y ∈ LinearMap.range Θ,
      (∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) y = y) →
        y ∈ Submodule.map Θ (span B {x : W | ∀ᶠ g in F, σ g x = x}) := by
    rintro _ ⟨w, rfl⟩ hwf
    refine ⟨w, subset_span ?_, rfl⟩
    exact ((hΘ_smul w).and hwf).mono fun g ⟨hg, hgf⟩ ↦ hΘ_inj (hg.trans hgf)
  have hrange : LinearMap.range Θ = (LinearMap.range f).comap b.repr.symm.toLinearMap := by
    simp only [Θ, LinearMap.range_comp, Submodule.map_equiv_eq_comap_symm]
  have hsat : (LinearMap.range Θ).saturation (nonZeroDivisors B) = LinearMap.range Θ := by
    rw [hrange, ← Submodule.comap_saturation, hf_sat]
  refine top_unique ((Submodule.map_le_map_iff_of_injective hΘ_inj ⊤ _).mp ?_)
  rw [Submodule.map_top]
  exact le_of_fixed_mem_of_saturated hfrac hsat hstable hfixed

/-- **Closure under retractions into finite products.** Assuming every `F`-invariant fraction
`b / c` (`c ≠ 0`) of `B` satisfies `c ∣ b` (`hfrac`), if finitely many torsion-free `B`-modules
`M i` are spanned by their `F`-fixed vectors and `Φ i : W →ₗ[B] M i` are `F`-eventually
equivariant maps whose product `LinearMap.pi Φ` has a `B`-linear left inverse `Ψ`, then `W` is
spanned by its `F`-fixed vectors. -/
theorem span_fixed_eq_top_of_retraction {W κ : Type*} [Finite κ]
    [AddCommMonoid W] [Module B W] {σ : (g : G) → W →ₛₗ[ρ g] W}
    {M : κ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)] [∀ i, IsTorsionFree B (M i)]
    {τ : ∀ i, (g : G) → M i →ₛₗ[ρ g] M i}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hM : ∀ i, span B {x : M i | ∀ᶠ g in F, τ i g x = x} = ⊤)
    (Φ : ∀ i, W →ₗ[B] M i) (hΦ : ∀ i x, ∀ᶠ g in F, Φ i (σ g x) = τ i g (Φ i x))
    (Ψ : (∀ i, M i) →ₗ[B] W) (hΨ : Function.LeftInverse Ψ (LinearMap.pi Φ)) :
    span B {x : W | ∀ᶠ g in F, σ g x = x} = ⊤ :=
  span_fixed_eq_top_of_saturated_range
    (τ := fun g ↦ LinearMap.piMapₛₗ fun i ↦ τ i g)
    hfrac (span_fixed_eq_top_pi hM) (LinearMap.pi Φ) hΨ.injective
    (Submodule.saturation_eq_self_iff.mpr fun _ hr _ hy ↦
      hΨ.mem_range_of_smul_mem_range
        (IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr hr)) hy)
    (fun x ↦ (Filter.eventually_all.mpr fun i ↦ hΦ i x).mono fun _ hg ↦
      funext fun i ↦ by simpa [LinearMap.piMapₛₗ_apply] using hg i)

end Saturated

end TauCeti
