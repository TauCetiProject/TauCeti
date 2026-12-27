/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Sections of high tensor powers are spanned by monomials

Let `L` be an invertible sheaf on a scheme `X` with finitely many global sections `s i`, and let
`c : k →+* Γ(X, ⊤)` be a ring of coefficients. The products of `m` of the sections `s i` are
sections of the tensor power `Lᵐ` (`Scheme.Modules.tensorPowProdSection`), the monomials of
degree `m`. If on the locus where `s j` does not vanish every function is a polynomial over `k`
in the ratios `s l / s j` (`InvertibleSheaf.coordinateRingHom` is surjective, so
`InvertibleSheaf.exists_eq_eval₂_sectionRatio` applies), then every section of `Lᵐ` times a power
of `s j` is a form in the `s l` there (homogenizing with
`TauCeti.pow_mul_aeval_mem_span_range_pow`). Reading this at one point with homogeneous
coordinates `v` and using the saturation of the spans of forms in high degree
(`TauCeti.eventually_mem_span_range_pow_of_mul_pow`) gives one half of Serre's theorem: for a
noetherian ring `k` and a quasi-compact scheme-theoretically dominant point `x : T ⟶ X` whose
coordinates are each zero or a unit, with one a unit, every section of `Lᵐ` is a `k`-linear
combination of the monomials of degree `m` for all large `m`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_mul_pow_mem_span_pow`: in homogeneous
  coordinates, the value of a section of `Lᵐ` at a point of the chart of `s j`, times a power of
  `v j`, is the value of a form.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.eventually_exists_eq_sum_tensorPowProdSection`: for
  all large `m`, the sections of `Lᵐ` are the `k`-linear combinations of the monomials of degree
  `m` in the `s i`.

## Provenance

Adapted from `New.Variety.exists_mul_pow_mem_formSpan_of_isSection`,
`New.Variety.eq_zero_of_apply_eq_zero_of_dominant` and
`New.Variety.eventually_span_coordSection_of_dominant` in
`src/Lib/General/Geometry/SerreTheorem.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), restated for invertible sheaves, sections
and homogeneous coordinates of points instead of line bundles given by transition functions.
-/

public section

open CategoryTheory MonoidalCategory MvPolynomial Submodule Set Filter AlgebraicGeometry
open scoped Pointwise

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {ι : Type u} (s : ι → Γ(L.obj, ⊤))
  {k : Type u} [CommRing k] (c : k →+* Γ(X, ⊤))

variable {L s c}

/-- **Sections in a chart, in homogeneous coordinates.** Let `x : T ⟶ X` be a point with
homogeneous coordinates `v` for the sections `s`, with `v j` a unit, and let the chart where `s j`
does not vanish be polynomial in the section ratios over `k`. For a lift `Ψ` of `x` from the
tensor power `Lᵐ` to the structure sheaf mapping `(s j)ᵐ` to `v j ^ m`, the value of any section
`t` times some power `v j ^ N` is the value at `v` of a form of degree `m + N`. -/
theorem exists_mul_pow_mem_span_pow {T : Scheme.{u}} [Algebra k Γ(T, ⊤)] {x : T ⟶ X}
    (hk : ∀ a, algebraMap k Γ(T, ⊤) a = x.appTop (c a)) {v : ι → Γ(T, ⊤)}
    (h : x.IsHomogeneousCoordinates L.obj s v) {j : ι}
    (hsurj : Function.Surjective (L.coordinateRingHom s c j)) (hvj : IsUnit (v j)) {m : ℕ}
    {Ψ : Γ(TauCeti.tensorPow L.obj m, ⊤) → Γ(T, ⊤)}
    (hΨ : x.IsSectionLift (TauCeti.tensorPow L.obj m) (𝟙_ T.Modules) Ψ)
    (hΨj : Ψ (Scheme.Modules.tensorPowSection (s j) m) = v j ^ m)
    (t : Γ(TauCeti.tensorPow L.obj m, ⊤)) :
    ∃ N : ℕ, Ψ t * v j ^ N ∈ span k (range v) ^ (m + N) := by
  classical
  set U := L.obj.nonvanishingLocus (s j)
  have hU : ⊤ ≤ x ⁻¹ᵁ U := by
    rw [h.preimage_nonvanishingLocus j, T.basicOpen_of_isUnit hvj]
  -- On `U`, the section `t` is a multiple `f • (s j)ᵐ`, as `(s j)ᵐ` generates `Lᵐ` there.
  have he (W : X.Opens) (i : W ⟶ U) : Function.Bijective fun r : Γ(X, W) ↦
      r • L.obj.presheaf.map i.op (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s j)) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    exact (Scheme.Modules.le_nonvanishingLocus_iff (s j) (homOfLE le_top)).mp le_rfl W i
  obtain ⟨f, hf⟩ := (Scheme.Modules.bijective_smul_tensorPowSection _ he m U (𝟙 U)).2
    ((TauCeti.tensorPow L.obj m).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)
  rw [← Scheme.Modules.map_tensorPowSection] at hf
  simp only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hf
  have hΨt : Ψ t = x.appLE U ⊤ hU f * v j ^ m := by
    rw [hΨ.apply_eq_appLE_smul hU hf.symm]
    exact (Scheme.Modules.unit_smul_eq_mul _ _ _ _).trans (by rw [hΨj])
  -- The function `f` is a polynomial `P` in the section ratios.
  obtain ⟨P, rfl⟩ := L.exists_eq_eval₂_sectionRatio s c hsurj f
  -- `y l` is the value at `x` of the ratio of `s l` to `s j`, so `v l = v j * y l`.
  set y : ι → Γ(T, ⊤) := fun l ↦ x.appLE U ⊤ hU (L.sectionRatio s j l)
  have hy : y j = 1 := by simp [y]
  have hvy (l : ι) : v l = v j * y l := by
    have hr := L.sectionRatio_smul s j l
    rw [sectionOnNonvanishing_def, sectionOnNonvanishing_def] at hr
    rw [h.apply_eq_appLE_mul hU hr.symm, mul_comm]
  -- Pulling back the coefficients of `P` along `x` gives their images in `Γ(T, ⊤)`.
  have h₁ : ∀ e, x.appLE ⊤ ⊤ e = x.appTop := fun _ ↦ Scheme.Hom.appLE_eq_app _
  have hcoef : (x.appLE U ⊤ hU).hom.comp ((X.presheaf.map (homOfLE le_top).op).hom.comp c) =
      algebraMap k Γ(T, ⊤) := RingHom.ext fun a ↦ by
    rw [hk, RingHom.comp_apply, RingHom.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.map_appLE, h₁]
  -- Homogenizing `P` gives a form of degree `m + deg P` with value `v j ^ (m + deg P) * P(y)`.
  refine ⟨P.totalDegree, ?_⟩
  have := pow_mul_aeval_mem_span_range_pow (k := k) hy hvy (P := P)
    (D := m + P.totalDegree) (by lia)
  rw [hΨt, MvPolynomial.hom_eval₂ P _ (x.appLE U ⊤ hU).hom, hcoef, ← aeval_def]
  convert this using 1
  ring

/-- The spanning half of Serre's theorem at a point, for coordinates normalized by `v i = 1` and
coefficients mapped to `Γ(T, ⊤)` by a compatible algebra structure. -/
private theorem eventually_exists_eq_sum_tensorPowProdSection_of_eq_one [IsNoetherianRing k]
    [Fintype ι]
    {T : Scheme.{u}} [Algebra k Γ(T, ⊤)] {x : T ⟶ X} [QuasiCompact x]
    [IsSchemeTheoreticallyDominant x] (hk : ∀ a, algebraMap k Γ(T, ⊤) a = x.appTop (c a))
    {v : ι → Γ(T, ⊤)} (h : x.IsHomogeneousCoordinates L.obj s v)
    (hsurj : ∀ j, Function.Surjective (L.coordinateRingHom s c j)) {i : ι} (hvi : v i = 1)
    (hv : ∀ j, v j = 0 ∨ IsUnit (v j)) :
    ∀ᶠ m in atTop, ∀ t : Γ(TauCeti.tensorPow L.obj m, ⊤), ∃ a : (Fin m → ι) → k,
      t = ∑ e, c (a e) • Scheme.Modules.tensorPowProdSection (s ∘ e) := by
  classical
  filter_upwards [eventually_mem_span_range_pow_of_mul_pow (k := k) v
    (subset_span ⟨i, hvi⟩)] with m hsat t
  -- `Ψ` is the evaluation in the coordinates `∏ a, v (e a)` of the monomials.
  have hM := h.tensorPowProdSection m
  have hΨ := hM.isSectionLift_eval
  let Ψ : Γ(TauCeti.tensorPow L.obj m, ⊤) →+ Γ(T, ⊤) := AddMonoidHom.mk' hM.eval hM.eval_add
  have hΨ_apply (t' : Γ(TauCeti.tensorPow L.obj m, ⊤)) : Ψ t' = hM.eval t' := rfl
  have hΨj (j : ι) : hM.eval (Scheme.Modules.tensorPowSection (s j) m) = v j ^ m := by
    simp [← Scheme.Modules.tensorPowProdSection_const, Function.comp_def]
  -- The value of `t` is the value at `v` of a form of degree `m`.
  have hmem : Ψ t ∈ span k (range v) ^ m := hsat (Ψ t) fun j ↦ by
    rcases hv j with h0 | hu
    · exact ⟨1, by simp [h0]⟩
    · exact exists_mul_pow_mem_span_pow hk h (hsurj j) hu hΨ (hΨj j) t
  -- Forms of degree `m` are the combinations of the values of the monomials.
  have hrange : (range v) ^ m = range fun e : Fin m → ι ↦ ∏ a, v (e a) := by
    ext y
    rw [Set.mem_pow_iff_prod]
    constructor
    · rintro ⟨g, hg, rfl⟩
      choose e he using hg
      exact ⟨e, by simp [he]⟩
    · rintro ⟨e, rfl⟩
      exact ⟨fun a ↦ v (e a), fun a ↦ mem_range_self _, rfl⟩
  rw [span_pow, hrange, mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, hΨ.injective ?_⟩
  rw [← hΨ_apply, ← hΨ_apply, map_sum, ← ha]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hΨ_apply, hM.eval_smul, hM.eval_section, ← hk, ← Algebra.smul_def]

/-- **Serre's theorem, spanning half, at a point.** Let `X` carry finitely many sections `s i`
of an invertible sheaf `L` whose charts are polynomial in the section ratios over a noetherian
ring `k`, and let `x : T ⟶ X` be a point with homogeneous coordinates `v` for `s`, where `v i` is
a unit and each `v j` is zero or a unit, and which is quasi-compact and scheme-theoretically
dominant. Then for all large `m`, every section of `Lᵐ` is a `k`-linear combination of the
monomials of degree `m` in the sections `s i`. -/
theorem eventually_exists_eq_sum_tensorPowProdSection [IsNoetherianRing k] [Fintype ι]
    {T : Scheme.{u}} {x : T ⟶ X} [QuasiCompact x] [IsSchemeTheoreticallyDominant x]
    {v : ι → Γ(T, ⊤)} (h : x.IsHomogeneousCoordinates L.obj s v)
    (hsurj : ∀ j, Function.Surjective (L.coordinateRingHom s c j)) {i : ι} (hvi : IsUnit (v i))
    (hv : ∀ j, v j = 0 ∨ IsUnit (v j)) :
    ∀ᶠ m in atTop, ∀ t : Γ(TauCeti.tensorPow L.obj m, ⊤), ∃ a : (Fin m → ι) → k,
      t = ∑ e, c (a e) • Scheme.Modules.tensorPowProdSection (s ∘ e) := by
  -- `k` acts on `Γ(T, ⊤)` through `x`, and dividing by `v i` normalizes it to `1`.
  let _ : Algebra k Γ(T, ⊤) := (x.appTop.hom.comp c).toAlgebra
  refine eventually_exists_eq_sum_tensorPowProdSection_of_eq_one (fun _ ↦ rfl)
    (h.units_mul hvi.unit⁻¹) hsurj (i := i) hvi.val_inv_mul fun j ↦ ?_
  rcases hv j with h0 | hu
  · exact Or.inl (by rw [h0, mul_zero])
  · exact Or.inr ((Units.isUnit _).mul hu)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
