/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Filter.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Filter.Finite
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Closure of submodules spanned by vectors fixed by semilinear maps

Let `ρ g` (`g : G`) be ring endomorphisms of a commutative ring `B` without zero divisors, and
fix a filter `F` on `G`. Assuming every `F`-invariant fraction `b / c` of `B` satisfies `c ∣ b`:

* `TauCeti.exists_smul_eq_of_eventually_mapRange_eq`: an `F`-invariant ratio `w / b` in `ι →₀ B`
  factors as `b • a = w` with `a.support ⊆ w.support`.
* `TauCeti.le_of_fixed_mem_of_saturated`: a saturated, `F`-stable submodule of `ι →₀ B` is
  contained in any submodule holding all its `F`-fixed elements.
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

/-- If `w : ι →₀ B` and `b ≠ 0` satisfy `b • mapRange (ρ g) w = ρ g b • w` for `F`-almost all
`g`, then `b • a = w` for some `a : ι →₀ B` with `a.support ⊆ w.support`. -/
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
  let a : ι →₀ B := Finsupp.onFinset w.support (fun i ↦ if i ∈ w.support then c i else 0)
    fun i hi ↦ by by_contra h; exact hi (by simp [h])
  refine ⟨a, Finsupp.ext fun i ↦ ?_, Finsupp.support_onFinset_subset⟩
  by_cases hi : i ∈ w.support
  · simp only [a, Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul, hi, ↓reduceIte, ← hc i]
  · simp only [a, Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul, hi, ↓reduceIte,
      mul_zero, Finsupp.notMem_support_iff.mp hi]

end Divisible

section Saturated

variable {G B ι : Type*} [CommRing B] [IsCancelMulZero B] {ρ : G → B →+* B} {F : Filter G}

/-- If `W : Submodule B (ι →₀ B)` is saturated (`b • w ∈ W` with `b ≠ 0` implies `w ∈ W`) and
`F`-stable under `Finsupp.mapRange (ρ g)`, then any submodule `W'` containing all `F`-fixed
elements of `W` satisfies `W ≤ W'`. -/
theorem le_of_fixed_mem_of_saturated
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    {W W' : Submodule B (ι →₀ B)}
    (hsat : ∀ ⦃b : B⦄, b ≠ 0 → ∀ ⦃w : ι →₀ B⦄, b • w ∈ W → w ∈ W)
    (hstable : ∀ w ∈ W, ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) w ∈ W)
    (hfixed : ∀ w ∈ W, (∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) w = w) → w ∈ W') :
    W ≤ W' := by
  classical
  intro v hv
  induction hn : v.support.card using Nat.strong_induction_on generalizing v with
  | ind n ih =>
  by_cases hv0 : v = 0
  · exact hv0 ▸ W'.zero_mem
  have hS : ∃ m : ℕ, ∃ u ∈ W, u ≠ 0 ∧ u.support ⊆ v.support ∧ u.support.card = m :=
    ⟨v.support.card, v, hv, hv0, Finset.Subset.rfl, rfl⟩
  obtain ⟨u, huW, hu0, husupp, hucard⟩ := Nat.find_spec hS
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hu0
  have hku : k ∈ u.support := Finsupp.mem_support_iff.mpr hk
  have hprop : ∀ w ∈ W, w.support ⊆ u.support → u k • w = w k • u := fun w hw hwsupp ↦ by
    have hdsupp : (u k • w - w k • u).support ⊆ u.support.erase k := fun i hi ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul] at hi
      refine Finset.mem_erase.mpr ⟨fun hik ↦ hi (by rw [hik, mul_comm, sub_self]), ?_⟩
      by_contra hiu
      exact hi (by simp [Finsupp.notMem_support_iff.mp hiu,
        Finsupp.notMem_support_iff.mp fun h ↦ hiu (hwsupp h)])
    by_contra hne
    exact Nat.find_min hS
      ((Finset.card_le_card hdsupp).trans_lt (hucard ▸ Finset.card_erase_lt_of_mem hku))
      ⟨_, W.sub_mem (W.smul_mem _ hw) (W.smul_mem _ huW), sub_ne_zero.mpr hne,
        hdsupp.trans ((Finset.erase_subset _ _).trans husupp), rfl⟩
  have hratio : ∀ᶠ g in F, u k • Finsupp.mapRange (ρ g) (map_zero _) u = ρ g (u k) • u :=
    (hstable u huW).mono fun g hg ↦ by
      simpa only [Finsupp.mapRange_apply] using hprop _ hg Finsupp.support_mapRange
  obtain ⟨a, hua, hasupp⟩ := exists_smul_eq_of_eventually_mapRange_eq hfrac u hk hratio
  have haW : a ∈ W := hsat hk (hua.symm ▸ huW)
  have hak : a k = 1 := mul_left_cancel₀ hk (by
    simpa only [Finsupp.smul_apply, smul_eq_mul, mul_one] using DFunLike.congr_fun hua k)
  have hafix : ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) a = a :=
    (hstable a haW).mono fun g hg ↦ smul_right_injective (ι →₀ B) hk <| by
      have hga := hprop _ hg (Finsupp.support_mapRange.trans hasupp)
      simpa only [Finsupp.mapRange_apply, hak, map_one, one_smul, hua] using hga
  have hv'supp : (v - v k • a).support ⊆ v.support.erase k := fun i hi ↦ by
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hi
    refine Finset.mem_erase.mpr ⟨fun hik ↦ hi (by rw [hik, hak, mul_one, sub_self]), ?_⟩
    by_contra hiv
    exact hi (by simp [Finsupp.notMem_support_iff.mp hiv,
      Finsupp.notMem_support_iff.mp fun h ↦ hiv (husupp (hasupp h))])
  have hv'W' : v - v k • a ∈ W' :=
    ih _ ((Finset.card_le_card hv'supp).trans_lt (hn ▸ Finset.card_erase_lt_of_mem (husupp hku)))
      (W.sub_mem hv (W.smul_mem _ haW)) rfl
  simpa only [sub_add_cancel] using W'.add_mem hv'W' (W'.smul_mem (v k) (hfixed a haW hafix))

/-- **Closure under retractions into finite products.** If finitely many torsion-free `B`-modules
`M i` are spanned by their `F`-fixed vectors and `Φ i : W →ₗ[B] M i` are `F`-eventually
equivariant maps whose product `LinearMap.pi Φ` has a `B`-linear left inverse `Ψ`, then `W` is
spanned by its `F`-fixed vectors. -/
theorem span_fixed_eq_top_of_retraction {W κ : Type*} [Finite κ]
    [AddCommGroup W] [Module B W] {σ : (g : G) → W →ₛₗ[ρ g] W}
    {M : κ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)] [∀ i, IsTorsionFree B (M i)]
    {τ : ∀ i, (g : G) → M i →ₛₗ[ρ g] M i}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hM : ∀ i, span B {x : M i | ∀ᶠ g in F, τ i g x = x} = ⊤)
    (Φ : ∀ i, W →ₗ[B] M i) (hΦ : ∀ i, ∀ᶠ g in F, ∀ x : W, Φ i (σ g x) = τ i g (Φ i x))
    (Ψ : (∀ i, M i) →ₗ[B] W) (hΨ : Function.LeftInverse Ψ (LinearMap.pi Φ)) :
    span B {x : W | ∀ᶠ g in F, σ g x = x} = ⊤ := by
  cases nonempty_fintype κ
  choose s b hb using fun i ↦ exists_basis_forall_eventually_apply_eq hfrac (hM i)
  let e : Basis (Σ i : κ, s i) B (∀ i, M i) := Pi.basis b
  let Θ : W →ₗ[B] (Σ i : κ, s i) →₀ B := e.repr.toLinearMap ∘ₗ LinearMap.pi Φ
  have hΘ_inj : Function.Injective Θ := e.repr.injective.comp hΨ.injective
  have hΘ_smul (x : W) : ∀ᶠ g in F, Θ (σ g x) = Finsupp.mapRange (ρ g) (map_zero _) (Θ x) := by
    have hfix : ∀ᶠ g in F, ∀ i, ∀ j ∈ ((b i).repr (Φ i x)).support, τ i g (b i j) = b i j :=
      Filter.eventually_all.mpr fun i ↦ (Filter.eventually_all_finset _).mpr fun j _ ↦ hb i j
    filter_upwards [Filter.eventually_all.mpr hΦ, hfix] with g hgΦ hgfix
    ext ⟨i, j⟩
    have hτ : τ i g (Φ i x) = (b i).semilinearMap (ρ g) (b i) (Φ i x) :=
      LinearMap.eqOn_span (s := b i '' ((b i).repr (Φ i x)).support)
        (Set.forall_mem_image.mpr fun l hl ↦ by simp [hgfix i l hl])
        ((b i).mem_span_repr_support (Φ i x))
    simpa [Θ, e, hgΦ i x] using congrArg ((b i).repr · j) hτ
  refine top_unique ((Submodule.map_le_map_iff_of_injective hΘ_inj ⊤ _).mp ?_)
  rw [Submodule.map_top]
  refine le_of_fixed_mem_of_saturated hfrac ?_ (fun _ ⟨w, hw⟩ ↦ hw ▸ (hΘ_smul w).mono
    fun g hg ↦ ⟨σ g w, hg⟩) (fun _ ⟨w, hw⟩ hwf ↦ ⟨w, subset_span
      ((hΘ_smul w).and (hw ▸ hwf) |>.mono fun g ⟨hg, hgf⟩ ↦ hΘ_inj (hg.trans hgf)), hw⟩)
  rintro r hr y ⟨w, hw⟩
  let u : ∀ i, M i := e.repr.symm y
  have hbu : r • u = LinearMap.pi Φ w := e.repr.injective (by simpa [u, Θ] using hw.symm)
  have hΨu : r • LinearMap.pi Φ (Ψ u) = r • u := by
    calc r • LinearMap.pi Φ (Ψ u) = LinearMap.pi Φ (Ψ (r • u)) := by simp [map_smul]
      _ = LinearMap.pi Φ w := by rw [hbu, hΨ w]
      _ = r • u := hbu.symm
  exact ⟨Ψ u, e.repr.symm.injective (by simpa [Θ, u] using smul_right_injective _ hr hΨu)⟩

end Saturated

end TauCeti
