/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Chart
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle.Generator

/-!
# The invariant differential line of an elliptic curve

Let `E` be an elliptic curve over a scheme `S`. Over the base of a pointed Weierstrass chart, `E`
is the projective model of a Weierstrass equation `W`, and the invariant differential
`ω_W = dx / (2y + a₁x + a₃)` generates a free line on that base. A change of variables `C` with
`C • W₂ = W₁`, that is `x = u²x' + r` and `y = u³y' + su²x' + t` for the coordinates `(x', y')` of
`W₁`, satisfies `ω_{W₂} = u⁻¹ ω_{W₁}`. The *invariant differential line* `ω_{E/S}` is glued from
the free lines of the charts along these units (Katz–Mazur 2.2).

Two charts `c₁` and `c₂` are compared over every scheme `Y` with morphisms `f₁` and `f₂` to their
bases that agree over `S`. With coefficients extended to `Γ(Y, ⊤)`, both equations present the same
base change of `X` to `Y` (`PointedWeierstrassChart.isPullback_toProjModel`), so they are related
by a unique change of variables over `Γ(Y, ⊤)` (`PointedWeierstrassChart.variableChange`), by the
classification of pointed isomorphisms of projective Weierstrass models over a scheme. It is `1`
for a chart and itself, multiplicative along three charts and compatible with pulling back along
`Y' ⟶ Y`, so its unit `u` is a unit cocycle on the family of chart bases
(`PointedWeierstrassChart.differentialCocycle`): this is the cocycle law of the line.

The bases of the pointed Weierstrass charts of `E` are open immersions covering `S`, hence an
fpqc covering family (`EllipticCurveGeom.ofArrows_baseMap_mem_fpqcTopology`), and the twist of the
trivial descent datum by the cocycle is the descent datum of an invertible sheaf. Gluing along all
charts of `E` gives `ω_{E/S}` (`EllipticCurveGeom.invariantDifferentialLine`) without a choice of
atlas. Under the twist, the generator of the line of `c₁` is `u` times that of `c₂`
(`TauCeti.AlgebraicGeometry.UnitCocycle.pullHom_hom_eq_globalSectionsSmul_comp`), as for
`ω_{W₁} = u ω_{W₂}`. The generator of the line of `c` is thus a free generator `ω_c` of the
restriction of `ω_{E/S}` to the base of `c` (`EllipticCurveGeom.chartDifferential`).

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.differentialCocycle`: the unit of the change
  of variables between two charts, as a unit cocycle on the bases of a family of charts.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.invariantDifferentialLine`: the invariant
  differential line `ω_{E/S}` of an elliptic curve.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.chartDifferential`: the free generator `ω_c` of
  `ω_{E/S}` over the base of a chart `c`.

## Main results

* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.ofArrows_baseMap_mem_fpqcTopology`: the bases
  of a covering family of charts form an fpqc covering family.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.nonempty_toDescentData_invariantDifferentialLine_iso`
  (on the chart bases, the descent datum of `ω_{E/S}` is the twist of that of `𝒪_S`).
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.bigSectionsRestrictLE_chartDifferential`: the
  transition formula `ω_{c₁} = u ω_{c₂}`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, Table 3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry

namespace PointedWeierstrassChart

variable {S X : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}

/-! ### The cocycle of invariant differentials -/

section Cocycle

variable {ι : Type*} (c : ι → PointedWeierstrassChart π zero)

/-- **The cocycle of invariant differentials.** For a family `c` of pointed Weierstrass charts of
`π`, the unit `u` of the change of variables between two charts read over a scheme
(`variableChange`) is a unit cocycle on the family of their bases. Its value on `f₁`, `f₂` is
the factor `u` in `ω_{W₁} = u ω_{W₂}`, for the equations `W₁` and `W₂` of the two charts with
`C • W₂ = W₁`. -/
noncomputable def differentialCocycle : UnitCocycle fun i ↦ (c i).baseMap where
  val Y i₁ i₂ f₁ f₂ h := ((variableChange (c i₁) (c i₂) h).u : Γ(Y, ⊤))
  appTop_val Y' Y g i₁ i₂ f₁ f₂ h := by
    dsimp only
    rw [variableChange_comp (c i₁) (c i₂) h g]
    simp [VariableChange.map_u]
  val_self Y i g := by
    rw [variableChange_self (c i) g]
    simp [VariableChange.one_def]
  val_mul Y i₁ i₂ i₃ f₁ f₂ f₃ h₁₂ h₂₃ := by
    rw [← variableChange_mul (c i₁) (c i₂) (c i₃) h₁₂ h₂₃]
    simp [VariableChange.mul_def, Units.val_mul]

@[simp]
theorem differentialCocycle_val {Y : Scheme.{u}} {i₁ i₂ : ι} (f₁ : Y ⟶ (c i₁).base)
    (f₂ : Y ⟶ (c i₂).base) (h : f₁ ≫ (c i₁).baseMap = f₂ ≫ (c i₂).baseMap) :
    (differentialCocycle c).val f₁ f₂ h = (variableChange (c i₁) (c i₂) h).u :=
  (rfl)

end Cocycle

/-- The bases of a family of pointed Weierstrass charts whose images cover `S` form an fpqc covering
family, since they are open immersions. -/
theorem ofArrows_baseMap_mem_fpqcTopology {ι : Type*} (c : ι → PointedWeierstrassChart π zero)
    (hc : ∀ s : S, ∃ i, s ∈ Set.range (c i).baseMap) :
    Sieve.ofArrows _ (fun i ↦ (c i).baseMap) ∈ Scheme.fpqcTopology S :=
  Scheme.zariskiTopology_le_fpqcTopology _
    (Scheme.Cover.mem_grothendieckTopology (P := @IsOpenImmersion)
      (.mkOfCovers ι (fun i ↦ (c i).base) (fun i ↦ (c i).baseMap) hc))

end PointedWeierstrassChart

/-! ### The invariant differential line -/

namespace EllipticCurveGeom

open Descent MonoidalCategory

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)

/-- The bases of the pointed Weierstrass charts of an elliptic curve form an fpqc covering family:
they are open immersions whose images cover the base. -/
theorem ofArrows_baseMap_mem_fpqcTopology :
    Sieve.ofArrows _ (fun c : PointedWeierstrassChart E.structureMap E.zero ↦ c.baseMap) ∈
      Scheme.fpqcTopology S :=
  PointedWeierstrassChart.ofArrows_baseMap_mem_fpqcTopology _ fun s ↦ by
    obtain ⟨A⟩ := E.localModel
    obtain ⟨i, hi⟩ := A.covers s
    exact ⟨A.chart i, hi⟩

/-- The cocycle of invariant differentials of `E` on the bases of all of its pointed Weierstrass
charts. -/
noncomputable abbrev differentialCocycle :
    UnitCocycle fun c : PointedWeierstrassChart E.structureMap E.zero ↦ c.baseMap :=
  PointedWeierstrassChart.differentialCocycle id

/-- **The invariant differential line** `ω_{E/S}` of an elliptic curve `E` over `S`: the invertible
sheaf glued from the free lines of the pointed Weierstrass charts of `E` along the units `u` of the
changes of variables between them, by `ω_{W₁} = u ω_{W₂}` for `C • W₂ = W₁`. On the bases of the
charts, its descent datum is the twist of the descent datum of `𝒪_S` by
`EllipticCurveGeom.differentialCocycle E`
(`nonempty_toDescentData_invariantDifferentialLine_iso`). -/
noncomputable def invariantDifferentialLine : InvertibleSheaf S :=
  ⟨_, (E.differentialCocycle.exists_isInvertible_iso_twist
    E.ofArrows_baseMap_mem_fpqcTopology).choose_spec.1⟩

/-- **The invariant differential line is glued from the chart lines.** On the bases of the pointed
Weierstrass charts of `E`, the descent datum of `ω_{E/S}` is the twist of the descent datum of
`𝒪_S` by the cocycle of invariant differentials. -/
theorem nonempty_toDescentData_invariantDifferentialLine_iso :
    Nonempty ((qcohPseudofunctor.toDescentData
        fun c : PointedWeierstrassChart E.structureMap E.zero ↦ c.baseMap).obj
          ((InvertibleSheaf.toQuasicoherent S).obj E.invariantDifferentialLine) ≅
      E.differentialCocycle.twist ((qcohPseudofunctor.toDescentData _).obj
        (𝟙_ (QuasicoherentSheaf S)))) :=
  (E.differentialCocycle.exists_isInvertible_iso_twist
    E.ofArrows_baseMap_mem_fpqcTopology).choose_spec.2

/-- **The invariant differential of a chart.** The global section `ω_c` of the restriction of
`ω_{E/S}` to the base of a pointed Weierstrass chart `c` given by the generator of the free line
of `c` in the gluing of `ω_{E/S}`. That generator stands for the invariant differential
`dx / (2y + a₁x + a₃)` of the equation of `c`. It is a free generator
(`isIso_unitHomEquivTop_symm_chartDifferential`), and the generators of two charts are related by
`ω_{c₁} = u ω_{c₂}` (`bigSectionsRestrictLE_chartDifferential`). -/
noncomputable def chartDifferential (c : PointedWeierstrassChart E.structureMap E.zero) :
    Γ((Scheme.Modules.pullback c.baseMap).obj E.invariantDifferentialLine.obj, ⊤) :=
  UnitCocycle.generator E.nonempty_toDescentData_invariantDifferentialLine_iso.some c

/-- The invariant differential of `c` is the generator over the base of `c` of the line glued by the
cocycle of invariant differentials. -/
lemma chartDifferential_def (c : PointedWeierstrassChart E.structureMap E.zero) :
    E.chartDifferential c =
      UnitCocycle.generator E.nonempty_toDescentData_invariantDifferentialLine_iso.some c :=
  (rfl)

/-- The invariant differential of a chart generates the restriction of `ω_{E/S}` freely. -/
theorem isIso_unitHomEquivTop_symm_chartDifferential
    (c : PointedWeierstrassChart E.structureMap E.zero) :
    IsIso (C := c.base.Modules)
      (((Scheme.Modules.pullback c.baseMap).obj
        E.invariantDifferentialLine.obj).unitHomEquivTop.symm (E.chartDifferential c)) := by
  rw [chartDifferential_def]
  exact UnitCocycle.isIso_unitHomEquivTop_symm_generator _ c

/-- **The invariant differentials of two charts.** Over a scheme `Y` with maps `f₁` and `f₂` to the
bases of `c₁` and `c₂` agreeing over `S`, the restrictions of the invariant differentials satisfy
`ω_{c₁} = u ω_{c₂}` for the unit `u` of the change of variables between the charts over `Y`. -/
theorem bigSectionsRestrictLE_chartDifferential
    {c₁ c₂ : PointedWeierstrassChart E.structureMap E.zero} {Y : Scheme.{u}} {q : Y ⟶ S}
    (f₁ : Y ⟶ c₁.base) (f₂ : Y ⟶ c₂.base) (h₁ : f₁ ≫ c₁.baseMap = q) (h₂ : f₂ ≫ c₂.baseMap = q) :
    Scheme.Modules.bigSectionsRestrictLE E.invariantDifferentialLine.obj f₁ h₁ ⊤ ⊤
        f₁.preimage_top.ge (E.chartDifferential c₁) =
      ((PointedWeierstrassChart.variableChange c₁ c₂ (h₁.trans h₂.symm)).u : Γ(Y, ⊤)) •
        Scheme.Modules.bigSectionsRestrictLE E.invariantDifferentialLine.obj f₂ h₂ ⊤ ⊤
          f₂.preimage_top.ge (E.chartDifferential c₂) := by
  rw [chartDifferential_def, chartDifferential_def]
  exact (UnitCocycle.bigSectionsRestrictLE_generator _ f₁ f₂ h₁ h₂).trans
    (congrArg (· • _) (PointedWeierstrassChart.differentialCocycle_val id f₁ f₂ _))

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
