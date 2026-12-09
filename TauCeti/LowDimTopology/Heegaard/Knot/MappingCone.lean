/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.SurgeryCone
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery

/-!
# The integer surgery mapping cone of a knot and its truncation

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram of a knot `K` in a closed
three-manifold `Y`, with an Alexander grading `A` of its generators. The integer surgery formula
of Ozsváth and Szabó computes the Heegaard Floer homology of the `n`-surgery on `K`, `n > 0`, as
the homology of the mapping cone of

`𝔻 = ∏ v_s + ∏ h_s : ∏_{s ∈ ℤ} A_s → ∏_{s ∈ ℤ} B_s`,

where `A_s = C{max(i, j - s) ≤ 0}` is a subcomplex of `CFK^∞`
(`TauCeti.HeegaardRegionSystem.knotInfinitySurgerySubmodule`), every `B_s` is the minus complex
`CF⁻` of the diagram pointed at `w`, `v_s : A_s → B_s` is the vertical map
(`TauCeti.HeegaardRegionSystem.knotSurgeryVerticalMap`), and `h_s : A_s → B_{s + n}` is the
horizontal map into `CF⁻` of the diagram pointed at `z`
(`TauCeti.HeegaardRegionSystem.knotSurgeryHorizontalMap`) followed by a chain map
`Φ : CF⁻(Σ, α, β, z) → CF⁻(Σ, α, β, w)` inducing an isomorphism on homology. In the surgery
formula `Φ` is the map of a sequence of Heegaard moves relating the two singly pointed diagrams of
`Y`; here `Φ` is any chain map that is a quasi-isomorphism.

This file feeds these knot complexes into the truncation theorem for abstract surgery cones
(`TauCeti.toQuotientHomology_surgeryConeTail_bijective`).

* `TauCeti.HeegaardRegionSystem.knotInfinitySurgeryDifferential` is the differential of `A_s`,
  the restriction of the differential of `CFK^∞`. It squares to zero when the knot differential
  does (`knotInfinitySurgeryDifferential_comp_self`), as do the minus differentials of the diagrams
  pointed at `w` and at `z`, the differentials of the `B_s` and of the source of `Φ`
  (`restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero`, applied to the basepoints
  in either order through `knotDifferential_comp_self_eq_zero_comm`).
* **Large and small `s`.** When `s` is at least every Alexander grading, `v_s` is an isomorphism
  of complexes, so it is a quasi-isomorphism
  (`homologyMap_knotSurgeryVerticalMap_bijective`). When `s` is at most every Alexander grading,
  the horizontal map is an isomorphism of complexes, so `h_s` is a quasi-isomorphism exactly
  because `Φ` is (`homologyMap_comp_knotSurgeryHorizontalMap_bijective`).
* **Truncation.** Hence for `n > 0` and integers `p ≤ q + 1 - n` with
  `p - 1 ≤ A(x) ≤ q + 1` for every generator `x`, the quotient of the mapping cone of `𝔻` by its
  far components, the coordinates `a_s` outside `[p, q]` and `b_t` outside `[p + n, q]`, is a
  quasi-isomorphism (`toQuotientHomology_knotSurgeryConeTail_bijective`). The infinite mapping
  cone thus has the homology of the finite mapping cone of
  `∏_{p ≤ s ≤ q} A_s → ∏_{p + n ≤ t ≤ q} B_t`. Since a diagram has finitely many generators, such
  `p` and `q` exist for every `n > 0` (`exists_toQuotientHomology_knotSurgeryConeTail_bijective`).

As for the other differentials of `TauCeti.HeegaardRegionSystem`, these are counts of domains
rather than of holomorphic disks, so `∂ ∘ ∂ = 0` for the knot differential is a hypothesis, and the
identification of the homology of the cone with `HF⁻` of the surgered manifold is not proved here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.knotInfinitySurgeryDifferential`: the differential of `A_s`.

## Main results

* `TauCeti.HeegaardRegionSystem.homologyMap_knotSurgeryVerticalMap_bijective`: `v_s` is a
  quasi-isomorphism for large `s`.
* `TauCeti.HeegaardRegionSystem.homologyMap_comp_knotSurgeryHorizontalMap_bijective`: `h_s` is a
  quasi-isomorphism for small `s`.
* `TauCeti.HeegaardRegionSystem.toQuotientHomology_knotSurgeryConeTail_bijective`: the truncation
  of the knot surgery mapping cone is a quasi-isomorphism.
* `TauCeti.HeegaardRegionSystem.exists_toQuotientHomology_knotSurgeryConeTail_bijective`: for
  every framing `n > 0` the knot surgery mapping cone truncates to finitely many `s`.

## References

* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 4 (the mapping cone
  of `D_n`, the maps `v_s` and `h_s`, and its truncation to finitely many `s`).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the knot case in the minus convention, with
  the cone formed from direct products).
-/

public section

open LinearMap Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

variable {g : ℕ} {Point Region Basepoint : Type*}
  {H : HeegaardRegionSystem g Point Region Basepoint} {A : H.Generator → ℤ}
  [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {w z : Basepoint}

section Differential

variable (χ) in
/-- The differential of the complex `A_s = C{max(i, j - s) ≤ 0}` of the knot surgery mapping cone:
the differential of `CFK^∞` restricted to `A_s`, for an Alexander grading `A` with
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`. -/
noncomputable def knotInfinitySurgeryDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) (s : ℤ) :
    H.knotInfinitySurgerySubmodule A s →ₗ[ZMod 2] H.knotInfinitySurgerySubmodule A s :=
  ((H.knotInfinityDifferential χ w z).restrict
    (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)).restrict
    (knotInfinitySurgerySubmodule_le_comap_knotInfinityDifferential hA)

variable (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
  A x - A y = D (H.basepoint z) - D (H.basepoint w))

/-- The differential of `A_s` acts on the underlying chains as the infinity knot differential. -/
@[simp]
theorem coe_knotInfinitySurgeryDifferential_apply {s : ℤ}
    (c : H.knotInfinitySurgerySubmodule A s) :
    ((H.knotInfinitySurgeryDifferential χ hA s c : H.knotInfinityAlexanderSubmodule A) :
        H.Generator × ℤ × ℤ →₀ ZMod 2) =
      H.knotInfinityDifferential χ w z ((c : H.knotInfinityAlexanderSubmodule A) :
        H.Generator × ℤ × ℤ →₀ ZMod 2) :=
  (rfl)

/-- **`A_s` squares to zero when the knot differential does.** -/
theorem knotInfinitySurgeryDifferential_comp_self
    (hd : H.knotDifferential χ w z ∘ₗ H.knotDifferential χ w z = 0) (s : ℤ) :
    H.knotInfinitySurgeryDifferential χ hA s ∘ₗ H.knotInfinitySurgeryDifferential χ hA s = 0 :=
  LinearMap.ext fun c => Subtype.ext <| Subtype.ext <| by
    simpa using LinearMap.congr_fun (knotInfinityDifferential_comp_self_eq_zero_iff.mpr hd)
      ((c : H.knotInfinityAlexanderSubmodule A) : H.Generator × ℤ × ℤ →₀ ZMod 2)

variable (χ) in
/-- **The vertical map is a chain map** from `A_s` to `CF⁻` of the diagram pointed at `w`. -/
theorem knotSurgeryVerticalMap_comp_knotInfinitySurgeryDifferential (s : ℤ) :
    H.knotSurgeryVerticalMap A s ∘ₗ H.knotInfinitySurgeryDifferential χ hA s =
      ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ).restrictScalars
          (ZMod 2) ∘ₗ H.knotSurgeryVerticalMap A s :=
  LinearMap.ext <| knotSurgeryVerticalMap_restrict_knotInfinityDifferential hA

variable (χ) in
/-- **The horizontal map is a chain map** from `A_s` to `CF⁻` of the diagram pointed at `z`. -/
theorem knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential (s : ℤ) :
    H.knotSurgeryHorizontalMap A s ∘ₗ H.knotInfinitySurgeryDifferential χ hA s =
      ((H.withBasepoints fun _ : Unit => H.basepoint z).minusDifferential χ).restrictScalars
          (ZMod 2) ∘ₗ H.knotSurgeryHorizontalMap A s :=
  LinearMap.ext <| knotSurgeryHorizontalMap_restrict_knotInfinityDifferential hA

end Differential

section SquareZero

/-- The minus differential of the diagram pointed at `w`, as an `𝔽₂`-linear map, squares to zero
when the knot differential does. This is the differential of the complexes `B_s` of the knot
surgery mapping cone. -/
theorem restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero
    (hd : H.knotDifferential χ w z ∘ₗ H.knotDifferential χ w z = 0) :
    ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ).restrictScalars
        (ZMod 2) ∘ₗ
      ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ).restrictScalars
        (ZMod 2) = 0 := by
  rw [← LinearMap.restrictScalars_comp, minusDifferential_withBasepoints_comp_self_eq_zero hd,
    LinearMap.restrictScalars_zero]

end SquareZero

section QuasiIso

variable (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
  A x - A y = D (H.basepoint z) - D (H.basepoint w))
  (hd : H.knotDifferential χ w z ∘ₗ H.knotDifferential χ w z = 0)

include hd in
/-- **`v_s` is a quasi-isomorphism for large `s`.** When `s` is at least the Alexander grading of
every generator, the vertical map `A_s → CF⁻` induces a bijection on homology. -/
theorem homologyMap_knotSurgeryVerticalMap_bijective {s : ℤ} (hs : ∀ x, A x ≤ s) :
    Function.Bijective (homologyMap (S := ZMod 2) (T := ZMod 2)
      (M := H.knotInfinitySurgerySubmodule A s) (H.knotSurgeryVerticalMap A s)
      (H.knotInfinitySurgeryDifferential_comp_self hA hd s)
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd)
      (H.knotSurgeryVerticalMap_comp_knotInfinitySurgeryDifferential χ hA s)) := by
  -- The vertical map is an isomorphism of complexes.
  have h := LinearEquiv.homologyEquiv (S := ZMod 2) (T := ZMod 2)
    (M := H.knotInfinitySurgerySubmodule A s)
    (LinearEquiv.ofBijective (H.knotSurgeryVerticalMap A s)
      ⟨knotSurgeryVerticalMap_injective, knotSurgeryVerticalMap_surjective_iff.mpr hs⟩)
      (H.knotInfinitySurgeryDifferential_comp_self hA hd s)
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd)
      (H.knotSurgeryVerticalMap_comp_knotInfinitySurgeryDifferential χ hA s) |>.bijective
  -- `erw`: the additive structure of `A_s` reaches `LinearEquiv.coe_homologyEquiv` through
  -- `Submodule.addCommGroupOfSubmodule`, which agrees with `Submodule.addCommMonoid` only after
  -- unfolding instances.
  erw [LinearEquiv.coe_homologyEquiv] at h
  exact h

variable (Φ : (H.Generator →₀ (ZMod 2)[X]) →ₗ[ZMod 2] H.Generator →₀ (ZMod 2)[X])
  (hΦ : Φ ∘ₗ ((H.withBasepoints fun _ : Unit => H.basepoint z).minusDifferential χ).restrictScalars
      (ZMod 2) =
    ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ).restrictScalars
      (ZMod 2) ∘ₗ Φ)

include hΦ in
/-- `h_s = Φ ∘ (horizontal map)` is a chain map from `A_s` to `CF⁻` of the diagram pointed at
`w`. -/
theorem comp_knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential (s : ℤ) :
    (Φ ∘ₗ H.knotSurgeryHorizontalMap A s) ∘ₗ H.knotInfinitySurgeryDifferential χ hA s =
      ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ).restrictScalars
          (ZMod 2) ∘ₗ Φ ∘ₗ H.knotSurgeryHorizontalMap A s := by
  rw [LinearMap.comp_assoc, knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential,
    ← LinearMap.comp_assoc, hΦ, LinearMap.comp_assoc]

include hd in
/-- **`h_s` is a quasi-isomorphism for small `s`.** When `s` is at most the Alexander grading of
every generator, the horizontal map `A_s → CF⁻(Σ, α, β, z)` is an isomorphism of complexes, so
`h_s = Φ ∘ (horizontal map)` induces a bijection on homology exactly when `Φ` does. -/
theorem homologyMap_comp_knotSurgeryHorizontalMap_bijective {s : ℤ} (hs : ∀ x, s ≤ A x) :
    Function.Bijective (homologyMap (S := ZMod 2) (T := ZMod 2)
      (M := H.knotInfinitySurgerySubmodule A s) (Φ ∘ₗ H.knotSurgeryHorizontalMap A s)
      (H.knotInfinitySurgeryDifferential_comp_self hA hd s)
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd)
      (H.comp_knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential hA Φ hΦ s)) ↔
    Function.Bijective (homologyMap (S := ZMod 2) (T := ZMod 2) Φ
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero
        (knotDifferential_comp_self_eq_zero_comm.mpr hd))
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd) hΦ) := by
  -- The horizontal map is an isomorphism of complexes.
  have he := LinearEquiv.homologyEquiv (S := ZMod 2) (T := ZMod 2)
    (M := H.knotInfinitySurgerySubmodule A s)
    (LinearEquiv.ofBijective (H.knotSurgeryHorizontalMap A s)
      ⟨knotSurgeryHorizontalMap_injective, knotSurgeryHorizontalMap_surjective_iff.mpr hs⟩)
      (H.knotInfinitySurgeryDifferential_comp_self hA hd s)
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero
        (knotDifferential_comp_self_eq_zero_comm.mpr hd))
      (H.knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential χ hA s) |>.bijective
  -- `erw`, as in `homologyMap_knotSurgeryVerticalMap_bijective`.
  erw [LinearEquiv.coe_homologyEquiv] at he
  rw [homologyMap_comp _ _ _ _ _
    (H.knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential χ hA s) hΦ, coe_comp]
  exact Function.Bijective.of_comp_iff _ he

end QuasiIso

section Truncation

variable (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
  A x - A y = D (H.basepoint z) - D (H.basepoint w))
  (hd : H.knotDifferential χ w z ∘ₗ H.knotDifferential χ w z = 0)
  (Φ : (H.Generator →₀ (ZMod 2)[X]) →ₗ[ZMod 2] H.Generator →₀ (ZMod 2)[X])
  (hΦ : Φ ∘ₗ ((H.withBasepoints fun _ : Unit => H.basepoint z).minusDifferential χ).restrictScalars
      (ZMod 2) =
    ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ).restrictScalars
      (ZMod 2) ∘ₗ Φ)

/-- **Truncation of the knot surgery mapping cone.** Let `Φ : CF⁻(Σ, α, β, z) → CF⁻(Σ, α, β, w)` be
a chain map inducing a bijection on homology, `n > 0`, and `p + n ≤ q + 1` with
`p - 1 ≤ A(x) ≤ q + 1` for every generator `x`. Then the quotient of the mapping cone of
`𝔻 = ∏ v_s + ∏ (Φ ∘ horizontal map) : ∏_s A_s → ∏_s CF⁻(Σ, α, β, w)` by its far components
`TauCeti.surgeryConeTail` induces a bijection on homology: the infinite mapping cone has the
homology of the finite mapping cone of `∏_{p ≤ s ≤ q} A_s → ∏_{p + n ≤ t ≤ q} B_t`. -/
theorem toQuotientHomology_knotSurgeryConeTail_bijective
    (hΦb : Function.Bijective (homologyMap (S := ZMod 2) (T := ZMod 2) Φ
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero
        (knotDifferential_comp_self_eq_zero_comm.mpr hd))
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd) hΦ))
    {n : ℤ} (hn : 0 < n) {p q : ℤ} (hpq : p + n ≤ q + 1) (hq : ∀ x, A x ≤ q + 1)
    (hp : ∀ x, p ≤ A x + 1) :
    Function.Bijective (toQuotientHomology (S := ZMod 2)
      (M := (Π s, H.knotInfinitySurgerySubmodule A s) × (ℤ → H.Generator →₀ (ZMod 2)[X]))
      (N := surgeryConeTail (ZMod 2) (fun s => H.knotInfinitySurgerySubmodule A s)
        (fun _ => H.Generator →₀ (ZMod 2)[X]) n p q)
      (mappingCone_surgeryConeMap_comp_self (A := fun s => H.knotInfinitySurgerySubmodule A s)
        (B := fun _ => H.Generator →₀ (ZMod 2)[X]) (n := n)
        (H.knotInfinitySurgeryDifferential_comp_self hA hd)
        (fun _ => restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd)
        (H.knotSurgeryVerticalMap_comp_knotInfinitySurgeryDifferential χ hA)
        (H.comp_knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential hA Φ hΦ))
      (surgeryConeTail_le_comap (A := fun s => H.knotInfinitySurgerySubmodule A s)
        (B := fun _ => H.Generator →₀ (ZMod 2)[X])
        (dA := H.knotInfinitySurgeryDifferential χ hA)
        (dB := fun _ => ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential
          χ).restrictScalars (ZMod 2))
        (v := fun s => H.knotSurgeryVerticalMap A s)
        (h := fun s => Φ ∘ₗ H.knotSurgeryHorizontalMap A s) hn.le p q)) :=
  toQuotientHomology_surgeryConeTail_bijective _ _ _ _ hn hpq
    (fun _ hs => homologyMap_knotSurgeryVerticalMap_bijective hA hd fun x => by
      have := hq x
      omega)
    (fun _ hs => (homologyMap_comp_knotSurgeryHorizontalMap_bijective hA hd Φ hΦ fun x => by
      have := hp x
      omega).mpr hΦb)

/-- **The knot surgery mapping cone has the homology of a finite cone.** For every `n > 0` there
are `p ≤ q + 1 - n` such that the quotient of the mapping cone of `𝔻` by its far components
induces a bijection on homology: a diagram has finitely many generators, so their Alexander
gradings are bounded. -/
theorem exists_toQuotientHomology_knotSurgeryConeTail_bijective
    (hΦb : Function.Bijective (homologyMap (S := ZMod 2) (T := ZMod 2) Φ
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero
        (knotDifferential_comp_self_eq_zero_comm.mpr hd))
      (restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd) hΦ))
    {n : ℤ} (hn : 0 < n) :
    ∃ p q : ℤ, p + n ≤ q + 1 ∧ Function.Bijective (toQuotientHomology (S := ZMod 2)
      (M := (Π s, H.knotInfinitySurgerySubmodule A s) × (ℤ → H.Generator →₀ (ZMod 2)[X]))
      (N := surgeryConeTail (ZMod 2) (fun s => H.knotInfinitySurgerySubmodule A s)
        (fun _ => H.Generator →₀ (ZMod 2)[X]) n p q)
      (mappingCone_surgeryConeMap_comp_self (A := fun s => H.knotInfinitySurgerySubmodule A s)
        (B := fun _ => H.Generator →₀ (ZMod 2)[X]) (n := n)
        (H.knotInfinitySurgeryDifferential_comp_self hA hd)
        (fun _ => restrictScalars_minusDifferential_withBasepoints_comp_self_eq_zero hd)
        (H.knotSurgeryVerticalMap_comp_knotInfinitySurgeryDifferential χ hA)
        (H.comp_knotSurgeryHorizontalMap_comp_knotInfinitySurgeryDifferential hA Φ hΦ))
      (surgeryConeTail_le_comap (A := fun s => H.knotInfinitySurgerySubmodule A s)
        (B := fun _ => H.Generator →₀ (ZMod 2)[X])
        (dA := H.knotInfinitySurgeryDifferential χ hA)
        (dB := fun _ => ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential
          χ).restrictScalars (ZMod 2))
        (v := fun s => H.knotSurgeryVerticalMap A s)
        (h := fun s => Φ ∘ₗ H.knotSurgeryHorizontalMap A s) hn.le p q)) := by
  obtain ⟨m, hm⟩ := (Set.finite_range A).bddBelow
  obtain ⟨M, hM⟩ := (Set.finite_range A).bddAbove
  refine ⟨m, max M (m + n), by omega,
    toQuotientHomology_knotSurgeryConeTail_bijective hA hd Φ hΦ hΦb hn (by omega)
      (fun x => ?_) (fun x => ?_)⟩
  · have := hM (Set.mem_range_self x)
    omega
  · have := hm (Set.mem_range_self x)
    omega

end Truncation

end HeegaardRegionSystem

end TauCeti
