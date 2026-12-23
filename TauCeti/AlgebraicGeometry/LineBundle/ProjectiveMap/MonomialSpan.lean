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
degree `m`. If on the locus where `s j` does not vanish every function is a polynomial over `k` in
the ratios `s l / s j` (`InvertibleSheaf.coordinateRingHom` is surjective), then every section of
`Lᵐ` times a power of `s j` is a form in the `s l` there. Reading this at one point with
homogeneous coordinates `v` and using the saturation of the spans of forms in high degree
(`TauCeti.eventually_mem_span_range_pow_of_mul_pow`) gives one half of Serre's theorem: for a
noetherian ring `k` and a quasi-compact scheme-theoretically dominant point `x : T ⟶ X` whose
coordinates are each zero or a unit, with one equal to `1`, every section of `Lᵐ` is a
`k`-linear combination of the monomials of degree `m` for all large `m`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorPowProdSection`: the product
  `e 0 ⊗ (e 1 ⊗ (⋯ ⊗ 1))` of a family of `m` sections, a section of the tensor power.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.tensorPowProdSection`: the products
  `∏ a, v (e a)` of homogeneous coordinates are homogeneous coordinates for the monomials.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_eq_eval₂_sectionRatio`: on a chart with
  surjective coordinate homomorphism, every function is a polynomial in the section ratios.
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

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules}

/-- The product `e 0 ⊗ (e 1 ⊗ (⋯ ⊗ 1))` of a family of `m` sections of `L` over `U`, a section of
the tensor power `Lᵐ` (nested to the right, as in `Scheme.Modules.tensorPowSection`). -/
noncomputable def tensorPowProdSection {U : X.Opens} : {m : ℕ} → (Fin m → Γ(L, U)) →
    Γ(TauCeti.tensorPow L m, U)
  | 0, _ => (1 : Γ(X, U))
  | _ + 1, e => tmulRight L (tensorPowProdSection (Fin.tail e)) (e 0)

/-- The product of the empty family of sections is the unit section `1` of `𝒪_X`. -/
@[simp]
theorem tensorPowProdSection_zero {U : X.Opens} (e : Fin 0 → Γ(L, U)) :
    tensorPowProdSection e = (1 : Γ(X, U)) :=
  (rfl)

/-- The product of `m + 1` sections is `e 0 ⊗ (e 1 ⊗ ⋯)`. -/
theorem tensorPowProdSection_succ {U : X.Opens} {m : ℕ} (e : Fin (m + 1) → Γ(L, U)) :
    tensorPowProdSection e = tmulRight L (tensorPowProdSection (Fin.tail e)) (e 0) :=
  (rfl)

/-- The product of a constant family of `m` sections is the `m`-th tensor power of the section. -/
@[simp]
theorem tensorPowProdSection_const {U : X.Opens} (e : Γ(L, U)) (m : ℕ) :
    tensorPowProdSection (fun _ : Fin m ↦ e) = tensorPowSection e m := by
  induction m with
  | zero => rw [tensorPowSection_zero, tensorPowProdSection_zero]
  | succ m ih => rw [tensorPowSection_succ, ← ih, tensorPowProdSection_succ]; rfl

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates

variable {T X : Scheme.{u}} {ι : Type*} {x : T ⟶ X} {M : X.Modules} {s : ι → Γ(M, ⊤)}
  {v : ι → Γ(T, ⊤)}

/-- **Homogeneous coordinates of monomials.** If `v` is a vector of homogeneous coordinates of a
point for the sections `s i`, the products `∏ a, v (e a)` are homogeneous coordinates of the point
for the products of the sections `s (e a)`, which are sections of the tensor power `Mᵐ`. -/
theorem tensorPowProdSection (h : x.IsHomogeneousCoordinates M s v) (m : ℕ) :
    x.IsHomogeneousCoordinates (TauCeti.tensorPow M m)
      (fun e : Fin m → ι ↦ Scheme.Modules.tensorPowProdSection (s ∘ e))
      fun e ↦ ∏ a, v (e a) := by
  induction m with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, map_one,
      Scheme.Modules.tensorPowProdSection_zero] using
      isHomogeneousCoordinates_appTop x fun _ : Fin 0 → ι ↦ (1 : Γ(X, ⊤))
  | succ m ih =>
    -- `tensorPow M (m + 1)` is reducibly `M ⊗ tensorPow M m`.
    have := (h.tensorObj ih).comp_sections fun e : Fin (m + 1) → ι ↦ (e 0, Fin.tail e)
    simpa only [Fin.prod_univ_succ, Function.comp_def, Scheme.Modules.tensorPowProdSection_succ,
      Fin.tail_def] using this

end AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {ι : Type u} (s : ι → Γ(L.obj, ⊤))
  {k : Type u} [CommRing k] (c : k →+* Γ(X, ⊤))

/-- On a chart whose coordinate homomorphism is surjective, every function is a polynomial in the
section ratios, with coefficients pulled back from `k`. -/
theorem exists_eq_eval₂_sectionRatio {j : ι}
    (hj : Function.Surjective (L.coordinateRingHom s c j))
    (f : Γ(X, L.obj.nonvanishingLocus (s j))) :
    ∃ P : MvPolynomial ι k,
      f = P.eval₂ ((X.presheaf.map (homOfLE le_top).op).hom.comp c) (L.sectionRatio s j) := by
  obtain ⟨P, hP⟩ := hj ((L.obj.nonvanishingLocus (s j)).topIso.inv f)
  refine ⟨P, ?_⟩
  have := congrArg (L.obj.nonvanishingLocus (s j)).topIso.hom hP
  rw [Iso.inv_hom_id_apply] at this
  rw [← this, coordinateRingHom_def, coe_eval₂Hom]
  change (L.obj.nonvanishingLocus (s j)).topIso.hom.hom (eval₂ _ _ P) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp only [RingHom.comp_apply]
    exact Iso.inv_hom_id_apply _ _
  · funext l
    simp only [Function.comp_apply]
    exact Iso.inv_hom_id_apply _ _

variable {L s c}

/-- **Homogenization.** Let `y j = 1` and `v l = v j * y l` for every `l`. If the polynomial `P`
has total degree at most `D`, then `v j ^ D` times the value of `P` at `y` is the value at `v` of
a form of degree `D`. -/
private theorem pow_mul_aeval_mem_span_range_pow {F : Type*} [CommRing F] [Algebra k F]
    {v y : ι → F} {j : ι} (hy : y j = 1) (hvy : ∀ l, v l = v j * y l)
    {P : MvPolynomial ι k} {D : ℕ} (hD : P.totalDegree ≤ D) :
    v j ^ D * aeval y P ∈ span k (range v) ^ D := by
  have hQ : (P.homogenizeWith (MvPolynomial.X j) D).IsHomogeneous D :=
    isHomogeneous_homogenizeWith (isHomogeneous_X k j)
  have hQv : aeval v (P.homogenizeWith (MvPolynomial.X j) D) = v j ^ D * aeval y P := by
    rw [aeval_def]
    conv_lhs => rw [show v = fun l ↦ v j * y l from funext hvy]
    rw [hQ.eval₂_const_mul, ← aeval_def,
      apply_homogenizeWith_eq_of_map_eq_one (aeval y) (by simp [hy]) hD]
  have := (map_homogeneousSubmodule_aeval_eq_span_range_pow (k := k) v D).le ⟨_, hQ, rfl⟩
  rwa [AlgHom.toLinearMap_apply, hQv] at this

/-- Pulling back along a point a polynomial in functions on an open evaluates the polynomial at
the pulled back functions. -/
private theorem appLE_eval₂ {T : Scheme.{u}} [Algebra k Γ(T, ⊤)] {x : T ⟶ X}
    (hk : ∀ a, algebraMap k Γ(T, ⊤) a = x.appTop (c a)) {U : X.Opens} {hU : ⊤ ≤ x ⁻¹ᵁ U}
    (g : ι → Γ(X, U)) (P : MvPolynomial ι k) :
    x.appLE U ⊤ hU (P.eval₂ ((X.presheaf.map (homOfLE le_top).op).hom.comp c) g) =
      aeval (fun l ↦ x.appLE U ⊤ hU (g l)) P := by
  have hres (r : Γ(X, ⊤)) :
      x.appLE U ⊤ hU (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) = x.appTop r := by
    have h₁ : ∀ e, x.appLE ⊤ ⊤ e = x.appTop := fun _ ↦ Scheme.Hom.appLE_eq_app _
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, h₁]
  change (x.appLE U ⊤ hU).hom (eval₂ _ _ P) = _
  rw [MvPolynomial.eval₂_comp_left, aeval_def]
  congr 1
  ext a
  simp [hres, hk]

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
  -- On `U`, the section `t` is a multiple `f • (s j)ᵐ`.
  have hle : U ≤ (TauCeti.tensorPow L.obj m).nonvanishingLocus
      ((TauCeti.tensorPow L.obj m).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Scheme.Modules.tensorPowSection (s j) m)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    refine le_inf le_rfl ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · -- The zeroth power is the function `1`, which vanishes nowhere.
      rw [Scheme.Modules.tensorPowSection_zero]
      have h1 := Scheme.Modules.nonvanishingLocus_unit (X := X) (1 : Γ(X, ⊤))
      rw [X.basicOpen_of_isUnit isUnit_one] at h1
      exact le_top.trans h1.ge
    · rw [Scheme.Modules.nonvanishingLocus_tensorPowSection _ hm]
  obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hle
    ((TauCeti.tensorPow L.obj m).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)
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
  -- Homogenizing `P` gives a form of degree `m + deg P` with value `v j ^ (m + deg P) * P(y)`.
  refine ⟨P.totalDegree, ?_⟩
  have := pow_mul_aeval_mem_span_range_pow (k := k) hy hvy (P := P)
    (D := m + P.totalDegree) (by lia)
  rw [hΨt, appLE_eval₂ hk]
  convert this using 1
  ring

/-- **Serre's theorem, spanning half, at a point.** Let `X` carry finitely many sections `s i`
of an invertible sheaf `L` whose charts are polynomial in the section ratios over a noetherian
ring `k`, and let `x : T ⟶ X` be a point with homogeneous coordinates `v` for `s`, where
`v i = 1` and each `v j` is zero or a unit, and which is quasi-compact and scheme-theoretically
dominant. Then for all large `m`, every section of `Lᵐ` is a `k`-linear combination of the
monomials of degree `m` in the sections `s i`. -/
theorem eventually_exists_eq_sum_tensorPowProdSection [IsNoetherianRing k] [Fintype ι]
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
  let Ψ : Γ(TauCeti.tensorPow L.obj m, ⊤) →+ Γ(T, ⊤) := AddMonoidHom.mk' hM.eval hΨ.map_add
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
  change Ψ t = Ψ (∑ e, _)
  rw [map_sum, ← ha]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change _ = hM.eval (c (a e) • _)
  rw [hΨ.map_smul_eq_mul, ← hk, ← Algebra.smul_def, hM.eval_section]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
