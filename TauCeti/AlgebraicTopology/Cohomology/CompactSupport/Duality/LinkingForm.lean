/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Linking

/-!
# The torsion linking form of a closed oriented manifold

Let `M` be a closed manifold of dimension `n` with a homological orientation and fundamental class
`[M] ∈ Hₙ(M; ℤ)`. Capping with `[M]` is a bijection `Hᵖ(M; ℤ) → H_q(M; ℤ)` for `p + q = n`
(`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`), so it restricts to
an isomorphism of torsion subgroups, `Tors Hᵖ(M; ℤ) ≃ Tors H_q(M; ℤ)`
(`TauCeti.HomologicalOrientation.torsionPoincareDualEquiv`).

For `i + j + 1 = n`, the **linking form** (`TauCeti.HomologicalOrientation.linkingForm`)

`λ : Tors Hᵢ(M; ℤ) × Tors Hⱼ(M; ℤ) → ℚ/ℤ`

transports the torsion linking pairing `TopCat.torsionLinkingPairing` against `[M]` along this
isomorphism: if `x = [M] ⌢ α` and `y = [M] ⌢ β` with `α ∈ Tors H^(j+1)(M; ℤ)` and
`β ∈ Tors H^(i+1)(M; ℤ)`, and `u ∈ Hʲ(M; ℚ/ℤ)` is a lift of `α` along the Bockstein of
`0 → ℤ → ℚ → ℚ/ℤ → 0`, then `λ(x, y) = ⟨u ⌣ β, [M]⟩`
(`TauCeti.HomologicalOrientation.linkingForm_torsionPoincareDualEquiv`,
`TauCeti.HomologicalOrientation.linkingForm_apply`). This is the Bockstein description of the
linking form of Conway–Friedl–Herrmann.

The linking form satisfies the **symmetry law**

`λ(x, y) = (-1)^((i + 1)(j + 1)) λ(y, x)`

(`TauCeti.HomologicalOrientation.linkingForm_symm`), from the symmetry of the torsion linking
pairing (`TopCat.torsionLinkingPairing_symm`). With `j = n - i - 1` the sign is
`(-1)^((i + 1)(n - i))`: on a `3`-manifold the linking form on `Tors H₁` is symmetric, and on a
`5`-manifold the linking form on `Tors H₂` is skew-symmetric.

## Main definitions

* `TauCeti.HomologicalOrientation.torsionPoincareDualEquiv`: Poincaré duality on torsion subgroups.
* `TauCeti.HomologicalOrientation.linkingForm`: the linking form on the torsion of integral
  homology.

## Main results

* `TauCeti.HomologicalOrientation.linkingForm_torsionPoincareDualEquiv`: the linking form of
  Poincaré duals is the torsion linking pairing against `[M]`.
* `TauCeti.HomologicalOrientation.linkingForm_apply`: its value through a Bockstein lift.
* `TauCeti.HomologicalOrientation.linkingForm_symm`: the symmetry law.

## References

* A. Conway, S. Friedl and G. Herrmann, *Linking forms revisited*, Pure Appl. Math. Q. 12 (2016),
  Section 2, equation (2.2) and Lemma 2.6.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.30 (Poincaré duality), and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti.HomologicalOrientation

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- **Poincaré duality on torsion subgroups**: for a closed oriented manifold `M` of dimension
`n = p + q`, capping with the fundamental class `[M]` restricts to an isomorphism
`Tors Hᵖ(M; ℤ) ≃ Tors H_q(M; ℤ)`. -/
def torsionPoincareDualEquiv {p q : ℕ} (h : p + q = n) :
    AddCommGroup.torsion ((TopCat.of M).integralCohomology p) ≃+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :=
  let e := AddEquiv.ofBijective _
    (o.bijective_singularCapAddHom_fundamentalClass hn (ModuleCat.of ℤ ℤ) p q h)
  (e.addSubgroupMap _).trans (AddEquiv.addSubgroupCongr e.map_torsion)

/-- The Poincaré dual of a torsion class `α` is the cap product `[M] ⌢ α`. -/
@[simp]
theorem coe_torsionPoincareDualEquiv_apply {p q : ℕ} (h : p + q = n)
    (α : AddCommGroup.torsion ((TopCat.of M).integralCohomology p)) :
    (o.torsionPoincareDualEquiv hn h α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) =
      (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom h
        (o.fundamentalClass hn) α :=
  (rfl)

/-- **The linking form** of a closed oriented manifold `M` of dimension `n = i + j + 1`: the
biadditive map `Tors Hᵢ(M; ℤ) × Tors Hⱼ(M; ℤ) → ℚ/ℤ` sending `([M] ⌢ α, [M] ⌢ β)` to the torsion
linking pairing of `α ∈ Tors H^(j+1)(M; ℤ)` and `β ∈ Tors H^(i+1)(M; ℤ)` against `[M]`
(`TauCeti.HomologicalOrientation.linkingForm_torsionPoincareDualEquiv`). -/
def linkingForm {i j : ℕ} (h : i + j + 1 = n) :
    AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) →+ AddCircle (1 : ℚ) :=
  (((TopCat.of M).torsionLinkingPairing j (i + 1) n (by omega) (o.fundamentalClass hn)).compl₂
      (o.torsionPoincareDualEquiv hn (p := i + 1) (q := j) (by omega)).symm.toAddMonoidHom).comp
    (o.torsionPoincareDualEquiv hn (p := j + 1) (q := i) (by omega)).symm.toAddMonoidHom

/-- **The linking form of Poincaré duals** is the torsion linking pairing against the fundamental
class: `λ([M] ⌢ α, [M] ⌢ β) = L(α, β)`. -/
@[simp]
theorem linkingForm_torsionPoincareDualEquiv {i j : ℕ} (h : i + j + 1 = n)
    (α : AddCommGroup.torsion ((TopCat.of M).integralCohomology (j + 1)))
    (β : AddCommGroup.torsion ((TopCat.of M).integralCohomology (i + 1))) :
    o.linkingForm hn h (o.torsionPoincareDualEquiv hn (by omega) α)
        (o.torsionPoincareDualEquiv hn (by omega) β) =
      (TopCat.of M).torsionLinkingPairing j (i + 1) n (by omega) (o.fundamentalClass hn) α β := by
  simp only [linkingForm, AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]

/-- **The value of the linking form through a Bockstein lift**: if `x = [M] ⌢ α` and
`y = [M] ⌢ β`, and `u ∈ Hʲ(M; ℚ/ℤ)` has Bockstein `α`, then `λ(x, y) = ⟨u ⌣ β, [M]⟩`. -/
theorem linkingForm_apply {i j : ℕ} (h : i + j + 1 = n)
    (α : AddCommGroup.torsion ((TopCat.of M).integralCohomology (j + 1)))
    (β : AddCommGroup.torsion ((TopCat.of M).integralCohomology (i + 1)))
    (u : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) j)
    (hu : (TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ModuleCat.ratAddCircleShortComplex_shortExact j (j + 1) rfl u = α) :
    o.linkingForm hn h (o.torsionPoincareDualEquiv hn (by omega) α)
        (o.torsionPoincareDualEquiv hn (by omega) β) =
      ((TopCat.of M).singularKronecker ℤ n ((TopCat.of M).singularCup ℤ integralCoeffComul
        (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom j (i + 1) n (by omega) u β)).hom
          (o.fundamentalClass hn) := by
  -- `rw` cannot use `torsionLinkingPairing_apply` here: its homology argument is the fundamental
  -- class, whose type agrees with the expected one only up to unfolding `singularHomologyFunctor`.
  exact (linkingForm_torsionPoincareDualEquiv o hn h α β).trans
    (TopCat.torsionLinkingPairing_apply _ _ _ _ _ _ _ u hu)

/-- **The symmetry law of the linking form**: on a closed oriented manifold of dimension
`n = i + j + 1`, `λ(x, y) = (-1)^((i + 1)(j + 1)) λ(y, x)` for torsion classes `x ∈ Hᵢ(M; ℤ)` and
`y ∈ Hⱼ(M; ℤ)`. -/
theorem linkingForm_symm {i j : ℕ} (h : i + j + 1 = n)
    (x : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)))
    (y : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M))) :
    o.linkingForm hn h x y =
      ((-1 : ℤ) ^ ((i + 1) * (j + 1))) • o.linkingForm hn (by omega : j + i + 1 = n) y x := by
  obtain ⟨α, rfl⟩ := (o.torsionPoincareDualEquiv hn (p := j + 1) (q := i) (by omega)).surjective x
  obtain ⟨β, rfl⟩ := (o.torsionPoincareDualEquiv hn (p := i + 1) (q := j) (by omega)).surjective y
  rw [linkingForm_torsionPoincareDualEquiv o hn h,
    linkingForm_torsionPoincareDualEquiv o hn (by omega), mul_comm]
  -- As in `linkingForm_apply`, the fundamental class only matches the homology argument of
  -- `torsionLinkingPairing_symm` up to unfolding, so `exact` replaces `rw`.
  exact TopCat.torsionLinkingPairing_symm _ _ _ _ _ _ _

end TauCeti.HomologicalOrientation
