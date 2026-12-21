/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.SurgeryCone
public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery.Completed
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.LinkSurgery
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Unknot

/-!
# The completed integer surgery mapping cone of a knot

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram of a knot, with an Alexander grading
`A`. In the completed form of the integer surgery formula, due to Manolescu and Ozsváth, the
Heegaard Floer homology of the `n`-surgery is computed over the power series ring `𝔽₂⟦U⟧` as the
homology of the mapping cone of

`𝔻 = ∏ v_s + ∏ h_s : ∏_{s ∈ ℤ} 𝔄_s → ∏_{s ∈ ℤ} 𝔅_s`.

Here `𝔄_s` is the completion of `A_s = C{max(i, j - s) ≤ 0}`, which for a knot is the completed
generalized Floer complex `𝔄⁻(H, s)` of the knot viewed as a link with one component
(`TauCeti.HeegaardRegionSystem.knotSurgeryEquivLinkSurgery` identifies `A_s` with `A⁻(H, s)`, and
`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery.Completed` completes it). A completed chain is an
arbitrary function from the generators to `𝔽₂⟦U⟧`, with the differential of `A⁻(H, s)` read over
power series. Every `𝔅_s` is the completed minus complex of the diagram pointed at `w`, the map
`v_s` is the completed vertical map, multiplying the coordinate at `x` by `U ^ max(A(x) - s, 0)`
(`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_unit_apply`), and
`h_s : 𝔄_s → 𝔅_{s + n}` is the completed horizontal map, multiplying the coordinate at `x` by
`U ^ max(s - A(x), 0)` (`toMvPowerSeries_linkSurgeryVerticalMap_neg_unit_apply`), into the
completed minus complex of the diagram pointed at `z`, followed by a chain map `Φ` to that of the
diagram pointed at `w`. In the surgery formula `Φ` comes from Heegaard moves relating the two
singly pointed diagrams; here it is any `𝔽₂⟦U⟧`-linear chain map. The map `𝔻` is
`TauCeti.HeegaardRegionSystem.completedKnotSurgeryConeMap`, and every map in it is
`𝔽₂⟦U⟧`-linear, so its mapping cone is a complex of `𝔽₂⟦U⟧`-modules.

* **The cone.** `𝔻` is a chain map
  (`TauCeti.HeegaardRegionSystem.completedKnotSurgeryConeMap_comp_piMap`), and when the completed
  minus differential of the diagram pointed at `w` squares to zero, so do the differentials of the
  `𝔄_s` and the mapping cone of `𝔻`
  (`TauCeti.HeegaardRegionSystem.mappingCone_completedKnotSurgeryConeMap_comp_self`).
* **Large and small `s`.** When `s` is at least every Alexander grading, `v_s` is an isomorphism of
  complexes, so a quasi-isomorphism
  (`TauCeti.HeegaardRegionSystem.homologyMap_toMvPowerSeries_linkSurgeryVerticalMap_bijective`,
  for any number of link components). When `s` is at most every Alexander grading, the horizontal
  map is an isomorphism of complexes, so `h_s` is a quasi-isomorphism exactly when `Φ` is
  (`homologyMap_comp_toMvPowerSeries_linkSurgeryVerticalMap_neg_bijective_iff`).
* **Truncation.** Hence for `n > 0` and `p + n ≤ q + 1` with `p - 1 ≤ A(x) ≤ q + 1` for every
  generator `x`, the quotient of the mapping cone of `𝔻` by its far components is a
  quasi-isomorphism of `𝔽₂⟦U⟧`-modules
  (`TauCeti.HeegaardRegionSystem.toQuotientHomology_completedKnotSurgeryConeTail_bijective`), and
  such `p` and `q` exist
  (`TauCeti.HeegaardRegionSystem.exists_toQuotientHomology_completedKnotSurgeryConeTail_bijective`).
  When `Φ` is a polynomial chain map read over power series, it is a quasi-isomorphism as soon as
  the polynomial map is one (`LinearMap.bijective_homologyMap_toMvPowerSeries`).
* **The unknot.** For the genus-zero diagram of the unknot, with region Euler characteristic `2`,
  no domain is counted, so every completed differential vanishes
  (`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_genusZero`,
  `TauCeti.HeegaardRegionSystem.aevalFullDifferential_genusZero`), both singly pointed diagrams have
  the zero differential, and `Φ` may be the identity. The single generator identifies every `𝔄_s`
  and `𝔅_s` with `𝔽₂⟦U⟧`, and then `𝔻` is the map `TauCeti.unknotSurgeryConeMap` of
  multiplications by `U ^ max(0, -s)` and `U ^ max(0, s)`
  (`TauCeti.HeegaardRegionSystem.completedKnotSurgeryConeMap_genusZero_apply`). So the completed
  surgery cone of the unknot, which `TauCeti.LowDimTopology.Plumbing.Covector.UnknotSurgery`
  identifies with the completed lattice complex of the one-vertex plumbing, is the cone of the knot
  complexes of the genus-zero diagram.

As for the other differentials of `TauCeti.HeegaardRegionSystem`, these are counts of domains
rather than of holomorphic disks, so `∂ ∘ ∂ = 0` for the completed minus complexes of the diagrams
pointed at `w` and at `z` is a hypothesis, and the identification of the homology of the cone with
completed `HF⁻` of the surgered manifold is not proved here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.completedKnotSurgeryConeMap`: the map `𝔻 = ∏ v_s + ∏ h_s` of the
  completed `n`-surgery mapping cone of a knot over `𝔽₂⟦U⟧`.

## Main results

* `TauCeti.HeegaardRegionSystem.mappingCone_completedKnotSurgeryConeMap_comp_self`: the completed
  surgery mapping cone is a complex.
* `TauCeti.HeegaardRegionSystem.toQuotientHomology_completedKnotSurgeryConeTail_bijective`: its
  truncation to finitely many `s` is a quasi-isomorphism.
* `TauCeti.HeegaardRegionSystem.completedKnotSurgeryConeMap_genusZero_apply`: for the unknot, `𝔻`
  is `TauCeti.unknotSurgeryConeMap`.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the completed complexes `𝔄⁻(H, s)` over
  power series, and the knot surgery formula in the completed minus convention).
* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 4 (the
  mapping cone of `D_n`, the maps `v_s` and `h_s`, and its truncation to finitely many `s`).
-/

public section

open LinearMap MvPowerSeries

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {g : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem g Point Region Basepoint} {A : H.Generator → ℤ} {n : ℤ}

/-! ### The completed vertical and horizontal maps of a knot -/

section Maps

/-- For a knot, viewed as a link with one component, the completed vertical map of `𝔄⁻(H, s)`
multiplies the coordinate at `x` by `U ^ max(A(x) - s, 0)`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_unit_apply {s : ℤ}
    (c : H.Generator → MvPowerSeries Unit (ZMod 2)) (x : H.Generator) :
    (H.linkSurgeryVerticalMap (fun _ : Unit => A) (fun _ => s)).toMvPowerSeries c x =
      X () ^ (A x - s).toNat * c x := by
  simp only [toMvPowerSeries_linkSurgeryVerticalMap_apply, linkSurgeryShift_def,
    Fintype.prod_unique, MvPolynomial.coe_pow, MvPolynomial.coe_X]

/-- For a knot, the completed horizontal map of `𝔄⁻(H, s)`, the completed vertical map for `-A`
and `-s`, multiplies the coordinate at `x` by `U ^ max(s - A(x), 0)`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_neg_unit_apply {s : ℤ}
    (c : H.Generator → MvPowerSeries Unit (ZMod 2)) (x : H.Generator) :
    (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)).toMvPowerSeries c x =
      X () ^ (s - A x).toNat * c x := by
  simp only [toMvPowerSeries_linkSurgeryVerticalMap_apply, linkSurgeryShift_neg,
    Fintype.prod_unique, MvPolynomial.coe_pow, MvPolynomial.coe_X]

end Maps

/-! ### The completed surgery map -/

section ConeMap

variable (H) in
/-- **The completed surgery map of a knot.** The map `𝔻 = ∏ v_s + ∏ h_s : ∏_s 𝔄_s → ∏_s 𝔅_s` of
the completed `n`-surgery mapping cone over `𝔽₂⟦U⟧`, for an Alexander grading `A`. Every `𝔄_s` and
`𝔅_s` is the module of functions from the generators to `𝔽₂⟦U⟧`; `v_s` is the completed vertical
map of `𝔄⁻(H, s)`, and `h_s : 𝔄_s → 𝔅_{s + n}` is its completed horizontal map followed by `Φ`. -/
noncomputable def completedKnotSurgeryConeMap (A : H.Generator → ℤ) (n : ℤ)
    (Φ : (H.Generator → MvPowerSeries Unit (ZMod 2)) →ₗ[MvPowerSeries Unit (ZMod 2)]
      H.Generator → MvPowerSeries Unit (ZMod 2)) :
    (ℤ → H.Generator → MvPowerSeries Unit (ZMod 2)) →ₗ[MvPowerSeries Unit (ZMod 2)]
      ℤ → H.Generator → MvPowerSeries Unit (ZMod 2) :=
  surgeryConeMap (A := fun _ : ℤ => H.Generator → MvPowerSeries Unit (ZMod 2))
    (B := fun _ : ℤ => H.Generator → MvPowerSeries Unit (ZMod 2)) (n := n)
    (fun s => (H.linkSurgeryVerticalMap (fun _ : Unit => A) (fun _ => s)).toMvPowerSeries)
    (fun s => Φ ∘ₗ (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)).toMvPowerSeries)

variable (Φ : (H.Generator → MvPowerSeries Unit (ZMod 2)) →ₗ[MvPowerSeries Unit (ZMod 2)]
  H.Generator → MvPowerSeries Unit (ZMod 2))

/-- The completed surgery map of a knot is the surgery map `TauCeti.surgeryConeMap` of the completed
vertical maps and of `Φ` after the completed horizontal maps. -/
theorem completedKnotSurgeryConeMap_def :
    H.completedKnotSurgeryConeMap A n Φ =
      surgeryConeMap (A := fun _ : ℤ => H.Generator → MvPowerSeries Unit (ZMod 2))
        (B := fun _ : ℤ => H.Generator → MvPowerSeries Unit (ZMod 2)) (n := n)
        (fun s => (H.linkSurgeryVerticalMap (fun _ : Unit => A) (fun _ => s)).toMvPowerSeries)
        (fun s =>
          Φ ∘ₗ (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)).toMvPowerSeries) :=
  (rfl)

/-- The coordinate at `t` of `𝔻 a` is `v_t (a_t) + h_{t - n} (a_{t - n})`: at the generator `x`,
`U ^ max(A(x) - t, 0) a_t(x)` plus the coordinate at `x` of `Φ` applied to the chain
`y ↦ U ^ max(t - n - A(y), 0) a_{t - n}(y)`. -/
@[simp]
theorem completedKnotSurgeryConeMap_apply (a : ℤ → H.Generator → MvPowerSeries Unit (ZMod 2))
    (t : ℤ) (x : H.Generator) :
    H.completedKnotSurgeryConeMap A n Φ a t x =
      X () ^ (A x - t).toNat * a t x +
        Φ (fun y => X () ^ (t - n - A y).toNat * a (t - n) y) x := by
  have h := surgeryConeMap_apply_add (A := fun _ : ℤ => H.Generator → MvPowerSeries Unit (ZMod 2))
    (B := fun _ : ℤ => H.Generator → MvPowerSeries Unit (ZMod 2)) (n := n)
    (fun s => (H.linkSurgeryVerticalMap (fun _ : Unit => A) (fun _ => s)).toMvPowerSeries)
    (fun s => Φ ∘ₗ (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)).toMvPowerSeries)
    a (t - n)
  have hh : (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => t - n)).toMvPowerSeries
      (a (t - n)) = fun y => X () ^ (t - n - A y).toNat * a (t - n) y :=
    funext fun y => toMvPowerSeries_linkSurgeryVerticalMap_neg_unit_apply _ y
  rw [sub_add_cancel] at h
  rw [completedKnotSurgeryConeMap_def, h, Pi.add_apply, comp_apply, hh,
    toMvPowerSeries_linkSurgeryVerticalMap_unit_apply]

end ConeMap

/-! ### The completed surgery mapping cone -/

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  [DecidableEq Basepoint] {χ : Region → ℤ} {w z : Basepoint}

section Cone

variable (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
    A x - A y = D (H.basepoint z) - D (H.basepoint w))
  (hdw : (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries ∘ₗ
    (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries = 0)
  (hdz : (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {z})).toMvPowerSeries ∘ₗ
    (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {z})).toMvPowerSeries = 0)
  (Φ : (H.Generator → MvPowerSeries Unit (ZMod 2)) →ₗ[MvPowerSeries Unit (ZMod 2)]
    H.Generator → MvPowerSeries Unit (ZMod 2))
  (hΦ : Φ ∘ₗ (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {z})).toMvPowerSeries =
    (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries ∘ₗ Φ)

include hA hΦ in
/-- `h_s`, the completed horizontal map followed by `Φ`, is a chain map from `𝔄_s` to the completed
minus complex of the diagram pointed at `w`. -/
theorem comp_toMvPowerSeries_linkSurgeryVerticalMap_neg_comp_toMvPowerSeries (s : ℤ) :
    (Φ ∘ₗ (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)).toMvPowerSeries) ∘ₗ
        (H.linkSurgeryDifferential χ (fun _ : Unit => {w}) (fun _ => A)
          (fun _ => s)).toMvPowerSeries =
      (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries ∘ₗ
        Φ ∘ₗ (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)).toMvPowerSeries := by
  rw [comp_assoc, ← toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap_neg
    (sub_eq_componentAlexanderMultiplicity_unit hA), ← comp_assoc, hΦ, comp_assoc]

/-- **`h_s` is a quasi-isomorphism for small `s`.** When `s` is at most the Alexander grading of
every generator, the completed horizontal map is an isomorphism of complexes onto the completed
minus complex of the diagram pointed at `z`, so `h_s` induces a bijection on homology exactly when
`Φ` does. -/
theorem homologyMap_comp_toMvPowerSeries_linkSurgeryVerticalMap_neg_bijective_iff {s : ℤ}
    (hs : ∀ x, s ≤ A x) :
    Function.Bijective (homologyMap
      (Φ ∘ₗ (H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)).toMvPowerSeries)
      ((toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff
        (sub_eq_componentAlexanderMultiplicity_unit hA)).mpr hdw) hdw
      (comp_toMvPowerSeries_linkSurgeryVerticalMap_neg_comp_toMvPowerSeries hA Φ hΦ s)) ↔
    Function.Bijective (homologyMap Φ hdz hdw hΦ) := by
  rw [homologyMap_comp _ _ _ hdz _
    (toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap_neg
      (sub_eq_componentAlexanderMultiplicity_unit hA)).symm hΦ, coe_comp]
  exact Function.Bijective.of_comp_iff _
    (homologyMap_toMvPowerSeries_linkSurgeryVerticalMap_neg_bijective
      (sub_eq_componentAlexanderMultiplicity_unit hA) hdw hdz fun _ x => hs x)

include hA hΦ in
/-- **The completed surgery map is a chain map** from the product of the completed complexes `𝔄_s`
to the product of copies of the completed minus complex of the diagram pointed at `w`. -/
theorem completedKnotSurgeryConeMap_comp_piMap :
    H.completedKnotSurgeryConeMap A n Φ ∘ₗ
        piMap (fun s => (H.linkSurgeryDifferential χ (fun _ : Unit => {w}) (fun _ => A)
          (fun _ => s)).toMvPowerSeries) =
      piMap (fun _ : ℤ =>
          (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries) ∘ₗ
        H.completedKnotSurgeryConeMap A n Φ :=
  surgeryConeMap_comp_piMap
    (fun _ => (toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap
      (sub_eq_componentAlexanderMultiplicity_unit hA)).symm)
    (comp_toMvPowerSeries_linkSurgeryVerticalMap_neg_comp_toMvPowerSeries hA Φ hΦ)

include hA hdw hΦ in
/-- **The completed surgery mapping cone is a complex**: the mapping cone of `𝔻`, with differential
`(a, b) ↦ (-∂ a, 𝔻 a + ∂ b)`, squares to zero. -/
theorem mappingCone_completedKnotSurgeryConeMap_comp_self :
    mappingCone
        (piMap fun s => (H.linkSurgeryDifferential χ (fun _ : Unit => {w}) (fun _ => A)
          (fun _ => s)).toMvPowerSeries)
        (piMap fun _ : ℤ =>
          (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries)
        (H.completedKnotSurgeryConeMap A n Φ) ∘ₗ
      mappingCone
        (piMap fun s => (H.linkSurgeryDifferential χ (fun _ : Unit => {w}) (fun _ => A)
          (fun _ => s)).toMvPowerSeries)
        (piMap fun _ : ℤ =>
          (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries)
        (H.completedKnotSurgeryConeMap A n Φ) = 0 :=
  mappingCone_surgeryConeMap_comp_self
    (fun _ => (toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff
      (sub_eq_componentAlexanderMultiplicity_unit hA)).mpr hdw)
    (fun _ => hdw)
    (fun _ => (toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap
      (sub_eq_componentAlexanderMultiplicity_unit hA)).symm)
    (comp_toMvPowerSeries_linkSurgeryVerticalMap_neg_comp_toMvPowerSeries hA Φ hΦ)

/-- For `n ≥ 0`, the far components `TauCeti.surgeryConeTail`, the elements whose coordinates
`a_s` with `p ≤ s ≤ q` and `b_t` with `p + n ≤ t ≤ q` vanish, form a subcomplex of the completed
surgery mapping cone. -/
theorem surgeryConeTail_le_comap_completedKnotSurgeryConeMap (hn : 0 ≤ n) (p q : ℤ) :
    surgeryConeTail (MvPowerSeries Unit (ZMod 2))
        (fun _ => H.Generator → MvPowerSeries Unit (ZMod 2))
        (fun _ => H.Generator → MvPowerSeries Unit (ZMod 2)) n p q ≤
      (surgeryConeTail (MvPowerSeries Unit (ZMod 2))
        (fun _ => H.Generator → MvPowerSeries Unit (ZMod 2))
        (fun _ => H.Generator → MvPowerSeries Unit (ZMod 2)) n p q).comap
        (mappingCone
          (piMap fun s => (H.linkSurgeryDifferential χ (fun _ : Unit => {w}) (fun _ => A)
            (fun _ => s)).toMvPowerSeries)
          (piMap fun _ : ℤ =>
            (H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})).toMvPowerSeries)
          (H.completedKnotSurgeryConeMap A n Φ)) := by
  rw [completedKnotSurgeryConeMap_def]
  exact surgeryConeTail_le_comap hn p q

/-- **Truncation of the completed knot surgery mapping cone.** Let `Φ` be a chain map from the
completed minus complex of the diagram pointed at `z` to that of the diagram pointed at `w`
inducing a bijection on homology, `n > 0`, and `p + n ≤ q + 1` with `p - 1 ≤ A(x) ≤ q + 1` for
every generator `x`. Then the quotient of the mapping cone of `𝔻` by its far components
`TauCeti.surgeryConeTail`, the coordinates `a_s` outside `[p, q]` and `b_t` outside `[p + n, q]`,
induces a bijection on homology: the completed mapping cone has the homology of the finite mapping
cone of `∏_{p ≤ s ≤ q} 𝔄_s → ∏_{p + n ≤ t ≤ q} 𝔅_t`, as `𝔽₂⟦U⟧`-modules. -/
theorem toQuotientHomology_completedKnotSurgeryConeTail_bijective
    (hΦb : Function.Bijective (homologyMap Φ hdz hdw hΦ))
    (hn : 0 < n) {p q : ℤ} (hpq : p + n ≤ q + 1) (hq : ∀ x, A x ≤ q + 1)
    (hp : ∀ x, p ≤ A x + 1) :
    Function.Bijective (toQuotientHomology (S := MvPowerSeries Unit (ZMod 2))
      (mappingCone_completedKnotSurgeryConeMap_comp_self hA hdw Φ hΦ)
      (surgeryConeTail_le_comap_completedKnotSurgeryConeMap Φ hn.le p q)) :=
  toQuotientHomology_surgeryConeTail_bijective _ _ _ _ hn hpq
    (fun _ hs => homologyMap_toMvPowerSeries_linkSurgeryVerticalMap_bijective
      (sub_eq_componentAlexanderMultiplicity_unit hA) hdw fun _ x => by
        have := hq x
        omega)
    (fun _ hs => (homologyMap_comp_toMvPowerSeries_linkSurgeryVerticalMap_neg_bijective_iff hA hdw
      hdz Φ hΦ fun x => by
        have := hp x
        omega).mpr hΦb)

/-- **The completed knot surgery mapping cone has the homology of a finite cone.** For every
`n > 0` there are `p ≤ q + 1 - n` such that the quotient of the mapping cone of `𝔻` by its far
components induces a bijection on homology: a diagram has finitely many generators, so their
Alexander gradings are bounded. -/
theorem exists_toQuotientHomology_completedKnotSurgeryConeTail_bijective
    (hΦb : Function.Bijective (homologyMap Φ hdz hdw hΦ)) (hn : 0 < n) :
    ∃ p q : ℤ, p + n ≤ q + 1 ∧ Function.Bijective (toQuotientHomology
      (S := MvPowerSeries Unit (ZMod 2))
      (mappingCone_completedKnotSurgeryConeMap_comp_self hA hdw Φ hΦ)
      (surgeryConeTail_le_comap_completedKnotSurgeryConeMap Φ hn.le p q)) := by
  obtain ⟨m, hm⟩ := (Set.finite_range A).bddBelow
  obtain ⟨M, hM⟩ := (Set.finite_range A).bddAbove
  refine ⟨m, max M (m + n), by omega,
    toQuotientHomology_completedKnotSurgeryConeTail_bijective hA hdw hdz Φ hΦ hΦb hn (by omega)
      (fun x => ?_) (fun x => ?_)⟩
  · have := hM (Set.mem_range_self x)
    omega
  · have := hm (Set.mem_range_self x)
    omega

end Cone

/-! ### The unknot -/

section Unknot

variable {B : Type*}

/-- **The differentials of the generalized Floer complexes of the genus-zero diagram vanish**, for
any components and Alexander multigrading: with region Euler characteristic `2`, no domain is
counted. -/
theorem linkSurgeryDifferential_genusZero {K : Type*} [Fintype K] (ws : K → Finset B)
    (A : K → (genusZero B).Generator → ℤ) (s : K → ℤ) :
    (genusZero B).linkSurgeryDifferential (fun _ => 2) ws A s = 0 :=
  Finsupp.lhom_ext fun x a => Finsupp.ext fun y => by
    rw [linkSurgeryDifferential_single_apply, linkSurgeryCoefficient_def, minusDomains_genusZero,
      finsum_mem_empty, mul_zero, LinearMap.zero_apply, _root_.zero_apply]

/-- **The specialized full differentials of the genus-zero diagram vanish**: with region Euler
characteristic `2`, no domain is counted. -/
theorem aevalFullDifferential_genusZero [Fintype B] {S : Type*} [CommRing S] [Algebra (ZMod 2) S]
    (gB : B → S) : (genusZero B).aevalFullDifferential (fun _ => 2) gB = 0 :=
  Finsupp.lhom_ext fun x a => Finsupp.ext fun y => by
    rw [aevalFullDifferential_single_apply, fullCoefficient_def, minusDomains_genusZero,
      finsum_mem_empty, map_zero, mul_zero, LinearMap.zero_apply, _root_.zero_apply]

/-- **The completed surgery map of the unknot.** For the genus-zero diagram, with the Alexander
grading `0` and `Φ` the identity, the coordinate at the single generator of `𝔻 a` is the map
`TauCeti.unknotSurgeryConeMap` of multiplications by `U ^ max(0, -s)` and `U ^ max(0, s)`, applied
to the coordinates of `a` at the single generator. -/
theorem completedKnotSurgeryConeMap_genusZero_apply (n : ℤ)
    (a : ℤ → (genusZero B).Generator → MvPowerSeries Unit (ZMod 2)) (t : ℤ) :
    (genusZero B).completedKnotSurgeryConeMap 0 n LinearMap.id a t default =
      unknotSurgeryConeMap (ZMod 2) n (fun s => a s default) t := by
  rw [completedKnotSurgeryConeMap_apply, unknotSurgeryConeMap_apply, LinearMap.id_apply,
    PowerSeries.X_apply]
  simp only [Pi.zero_apply, zero_sub, sub_zero]

end Unknot

end HeegaardRegionSystem

end TauCeti
