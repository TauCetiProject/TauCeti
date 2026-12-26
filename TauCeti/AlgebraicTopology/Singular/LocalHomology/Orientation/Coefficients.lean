/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-!
# Oriented local homology generators are natural in the coefficients

Let `φ : M ⇀ E` be a chart of a space `M` at a point `x`, into a real inner product space `E` of
dimension `n + 1`, and let `o` be an orientation of `E`. For every coefficient object `R`, the
chart and the orientation identify the local homology `Hₙ₊₁(M, M ∖ {x}; R)` with `R`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation`): through excision onto the chart, the
connecting morphism onto the reduced homology of a sphere about `φ x`, and the generator of that
homology selected by `o`. This identification is natural in the coefficients: a morphism
`ψ : R ⟶ R'` induces on local homology the map corresponding to `ψ`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`).
Equivalently, the inverse identifications `R ≅ Hₙ₊₁(M, M ∖ {x}; R)` and
`R' ≅ Hₙ₊₁(M, M ∖ {x}; R')` carry `ψ` to the coefficient map
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality`): for module
coefficients, the class corresponding to `r : R` goes to the class corresponding to `ψ r`.

The same holds for a chart into a real normed space of dimension `0`, where the identification
`H_0(M, M ∖ {x}; R) ≅ R` is the augmentation
(`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality`,
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality`). Hence for a
finite-dimensional real normed space `F` of every dimension `d`, including `0`, the identification
`H_d(F, F ∖ {0}; R) ≅ R` selected by an orientation of `F` is natural in the coefficients
(`Orientation.localHomologyIso_hom_coefficient_naturality`,
`Orientation.localHomologyIso_inv_coefficient_naturality`).

The integral local orientations of Tau Ceti are generators of local homology with coefficients
`ULift ℤ`, while homology with coefficients in the ring `ℤ` is the setting of cross products and
of the Künneth theorem. The two are compared by `TopPair.uliftIntSingularHomologyIso`, which is the
coefficient map of `TauCeti.uliftIntIso`. By naturality, it carries the local orientation selected
by an oriented chart to the generator selected by the same oriented chart with coefficients `ℤ`
(`OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`), and
the local orientation selected by an orientation of an inner product space to the generator
selected by that orientation in the identity chart
(`Orientation.uliftIntSingularHomologyIso_hom_localOrientation`). So signs computed with
coefficients `ℤ`, for instance for cross products of generators, apply to local orientations.

For a module `N` over `ℤ`, an element `a : N` and an integral class `c` of `Hₖ(M, M ∖ S; ULift ℤ)`
give the class of `Hₖ(M, M ∖ S; N)` obtained by multiplying the chains of `c` by `a`, the image of
`c` under the coefficient map `ℤ ⟶ N`, `1 ↦ a` (`TauCeti.uliftIntHom`). This is the coefficient
extension `N ⊗ Hₖ(M, M ∖ S; ℤ) ⟶ Hₖ(M, M ∖ S; N)` (`TauCeti.localHomologyCoefficientExtension`).
Since the oriented local homology isomorphism is natural in the coefficients, the coefficient
extension is bijective in the top degree of a manifold
(`TauCeti.bijective_localHomologyCoefficientExtension`).

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`: the
  oriented local homology isomorphism is natural in the coefficients.
* `TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality`: the
  augmentation isomorphism of the local homology of a zero-dimensional chart is natural in the
  coefficients.
* `Orientation.localHomologyIso_hom_coefficient_naturality`: the local homology isomorphism
  selected by an orientation of a finite-dimensional real normed space is natural in the
  coefficients, in every dimension.
* `TauCeti.localHomologyIsoOfChart`: the local homology `H_d(M, M ∖ {x}; R) ≅ R` of a manifold of
  dimension `d`, natural in the coefficients
  (`TauCeti.localHomologyIsoOfChart_hom_coefficient_naturality`).
* `OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart`: read
  with coefficients `ℤ`, the local orientation selected by an oriented chart is the generator
  selected by it.
* `Orientation.uliftIntSingularHomologyIso_hom_localOrientation`: read with coefficients `ℤ`, the
  local orientation selected by an orientation of an inner product space is the generator it
  selects in the identity chart.
* `TauCeti.bijective_localHomologyCoefficientExtension`: on a manifold of dimension `d`, the
  coefficient extension `N ⊗ H_d(M, M ∖ {x}; ℤ) ⟶ H_d(M, M ∖ {x}; N)` is bijective.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations, with coefficients in a
  commutative ring).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (ψ : R ⟶ R')

/-- **The generator of the homology of a sphere selected by an orientation is natural in the
coefficients.** -/
@[reassoc]
theorem reducedSingularHomologySphereIsoOfOrientation_hom_coefficient_naturality {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (o : Orientation ℝ E (Fin (n + 1)))
    (hE : finrank ℝ E = n + 1) :
    (reducedSingularHomologyCoefficientMap ψ n).app (TopCat.of (sphere (0 : E) 1)) ≫
        (reducedSingularHomologySphereIsoOfOrientation R' o hE).hom =
      (reducedSingularHomologySphereIsoOfOrientation R o hE).hom ≫ ψ := by
  rw [reducedSingularHomologySphereIsoOfOrientation_eq R o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE),
    reducedSingularHomologySphereIsoOfOrientation_eq R' o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE)]
  exact reducedSingularHomologySphereIso_hom_coefficient_naturality ψ _

variable {M E : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The oriented local homology isomorphism is natural in the coefficients.** For a chart `φ` at
`x` into a real inner product space `E` of dimension `n + 1` with an orientation `o`, the
identification `Hₙ₊₁(M, M ∖ {x}; R) ≅ R` selected by `o` carries the map induced by a morphism of
coefficients `ψ : R ⟶ R'` to `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) ≫
        (singularHomologyComplSingletonIsoOfOrientation R' φ hx o hE).hom =
      (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).hom ≫ ψ := by
  rw [singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIso_hom_coefficient_naturality_assoc, Category.assoc,
    reducedSingularHomologySphereIsoOfOrientation_hom_coefficient_naturality]

/-- **The oriented local generator is natural in the coefficients**: the generator of
`Hₙ₊₁(M, M ∖ {x}; R)` corresponding to an element of `R` goes, under the map induced by a morphism
of coefficients `ψ`, to the generator corresponding to its image under `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) =
      ψ ≫ (singularHomologyComplSingletonIsoOfOrientation R' φ hx o hE).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality]

section NormedSpace

variable {N F : Type w} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The augmentation isomorphism of the local homology of a zero-dimensional chart is natural in
the coefficients**: the class corresponding to `r` goes, under the map induced by a morphism of
coefficients `ψ`, to the class corresponding to `ψ r`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ N = 0) :
    (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 =
      ψ ≫ (singularHomologyComplSingletonIsoOfFinrankEqZero R' φ hx h).inv := by
  rw [singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
    localHomologyPointClass_coefficient_naturality]

/-- **The augmentation isomorphism of the local homology of a zero-dimensional chart is natural in
the coefficients**: the identification `H_0(M, M ∖ {x}; R) ≅ R` carries the map induced by a
morphism of coefficients `ψ : R ⟶ R'` to `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ N = 0) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 ≫
        (singularHomologyComplSingletonIsoOfFinrankEqZero R' φ hx h).hom =
      (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).hom ≫ ψ := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality]

/-- **The local homology isomorphism selected by an orientation is natural in the coefficients.**
For an orientation `ω` of `F` of dimension `d`, the identification `H_d(F, F ∖ {0}; R) ≅ R` selected
by `ω` carries the map induced by a morphism of coefficients `ψ : R ⟶ R'` to `ψ`. -/
@[reassoc]
theorem _root_.Orientation.localHomologyIso_hom_coefficient_naturality {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ d ≫
        (Orientation.localHomologyIso R' ω hF).hom =
      (Orientation.localHomologyIso R ω hF).hom ≫ ψ := by
  match d, ω, hF with
  | 0, ω, hF =>
    -- In dimension `0` both orientations select the augmentation, up to sign.
    have hpos : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ 0 ≫
        (Orientation.localHomologyIso R' positiveOrientation hF).hom =
        (Orientation.localHomologyIso R positiveOrientation hF).hom ≫ ψ := by
      rw [Orientation.localHomologyIso_positiveOrientation,
        Orientation.localHomologyIso_positiveOrientation,
        singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality]
    have hcard : Nat.card (Fin 0) = finrank ℝ F := by simp [hF]
    rcases ω.eq_or_eq_neg positiveOrientation hcard with rfl | rfl
    · exact hpos
    · rw [Orientation.localHomologyIso_neg_hom, Orientation.localHomologyIso_neg_hom,
        Preadditive.comp_neg, Preadditive.neg_comp, hpos]
  | n + 1, ω, hF =>
    let L : F ≃L[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin (n + 1))) :=
      ContinuousLinearEquiv.ofFinrankEq (hF.trans (finrank_euclideanSpace_ulift_fin (n + 1)).symm)
    rw [Orientation.localHomologyIso_eq R ω hF L, Orientation.localHomologyIso_eq R' ω hF L,
      Iso.trans_hom, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
      TopPair.singularHomologyMapIso_hom, Category.assoc,
      ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
      singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality]

/-- The inverse of the local homology isomorphism selected by an orientation is natural in the
coefficients: the class corresponding to `r` goes to the class corresponding to `ψ r`. -/
@[reassoc]
theorem _root_.Orientation.localHomologyIso_inv_coefficient_naturality {d : ℕ}
    (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (Orientation.localHomologyIso R ω hF).inv ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap ψ d =
      ψ ≫ (Orientation.localHomologyIso R' ω hF).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    Orientation.localHomologyIso_hom_coefficient_naturality]

end NormedSpace

section Chart

variable {M E : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **The local homology of a manifold in its dimension, naturally in the coefficients**: the
identification `H_d(M, M ∖ {x}; R) ≅ R` at a point `x` of a space `M` charted on a real normed space
`E` of dimension `d`, read through the chart at `x` and the orientation of a basis of `E`. -/
def localHomologyIsoOfChart (R : C) {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    localHomology R ({x} : Set M) d ≅ R :=
  singularHomologyComplSingletonIsoOfChart R (chartAt E x) (mem_chart_source E x) d ≪≫
    TopPair.singularHomologyMapIso R (TopPair.ofSubsetIso (X := TopCat.of E) (Y := TopCat.of E)
      (B := ({chartAt E x x}ᶜ : Set E)) (B' := ({0}ᶜ : Set E))
      (Homeomorph.subRight (chartAt E x x)) fun y ↦ by simp [sub_eq_zero]) d ≪≫
    Orientation.localHomologyIso R (Module.finBasisOfFinrankEq ℝ E hd).orientation hd

/-- `TauCeti.localHomologyIsoOfChart` is excision onto the chart at `x`, followed by the translation
taking `chartAt E x x` to `0` and by the identification `H_d(E, E ∖ {0}; R) ≅ R` selected by the
orientation of the basis `Module.finBasisOfFinrankEq ℝ E hd`. -/
lemma localHomologyIsoOfChart_def (R : C) {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    localHomologyIsoOfChart R hd x =
      singularHomologyComplSingletonIsoOfChart R (chartAt E x) (mem_chart_source E x) d ≪≫
        TopPair.singularHomologyMapIso R (TopPair.ofSubsetIso (X := TopCat.of E)
          (Y := TopCat.of E) (B := ({chartAt E x x}ᶜ : Set E)) (B' := ({0}ᶜ : Set E))
          (Homeomorph.subRight (chartAt E x x)) fun y ↦ by simp [sub_eq_zero]) d ≪≫
        Orientation.localHomologyIso R (Module.finBasisOfFinrankEq ℝ E hd).orientation hd :=
  (rfl)

/-- The identification `H_d(M, M ∖ {x}; R) ≅ R` of `TauCeti.localHomologyIsoOfChart` is natural in
the coefficients. -/
@[reassoc]
lemma localHomologyIsoOfChart_hom_coefficient_naturality {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ d ≫
        (localHomologyIsoOfChart R' hd x).hom =
      (localHomologyIsoOfChart R hd x).hom ≫ ψ := by
  simp only [localHomologyIsoOfChart_def, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
    Category.assoc]
  rw [singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality_assoc,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    Orientation.localHomologyIso_hom_coefficient_naturality]

end Chart

end TauCeti

namespace TauCeti

variable {M E : Type} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **Local orientations read with coefficients `ℤ`.** The local orientation selected by an
oriented chart, a class of the local homology with coefficients `ULift ℤ`, is carried by the change
of coefficients to `ℤ` to the generator of `Hₙ₊₁(M, M ∖ {x}; ℤ)` selected by the same oriented
chart. -/
theorem _root_.OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom
        (φ.localOrientationOfOrientedChart hx o hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ) φ hx o hE).inv 1 := by
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    TopPair.uliftIntSingularHomologyIso_hom,
    ← ConcreteCategory.comp_apply,
    singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality,
    ConcreteCategory.comp_apply, uliftIntIso_hom_apply, ULift.one_down]

/-- **Local orientations of vector spaces read with coefficients `ℤ`.** For an orientation `ω` of
a real inner product space `E` of dimension `n + 1`, the change of coefficients from `ULift ℤ` to
`ℤ` carries the local orientation `ω.localOrientation` to the generator of
`Hₙ₊₁(E, E ∖ {0}; ℤ)` selected by `ω` in the identity chart. -/
theorem _root_.Orientation.uliftIntSingularHomologyIso_hom_localOrientation {n : ℕ}
    (ω : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (TopPair.uliftIntSingularHomologyIso _ (n + 1)).hom (ω.localOrientation hE).val =
      (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ ℤ)
        (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.mem_refl_source 0) ω hE).inv 1 := by
  rw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl]
  exact OpenPartialHomeomorph.uliftIntSingularHomologyIso_hom_localOrientationOfOrientedChart
    _ _ ω hE

end TauCeti

/-! ### Coefficient extension -/

namespace TauCeti

open scoped TensorProduct

section CoefficientExtension

variable {M : Type u} [TopologicalSpace M] (N : ModuleCat.{u} ℤ) (S : Set M) (k : ℕ)

/-- **Coefficient extension for constant coefficients.** For a module `N` over `ℤ`, the map
`N ⊗ Hₖ(M, M ∖ S; ℤ) ⟶ Hₖ(M, M ∖ S; N)` sending `a ⊗ c` to the image of `c` under the map of
coefficients `ℤ ⟶ N`, `1 ↦ a`: on chains, an integral chain is multiplied by `a`. It is stated as
an additive map, since the two `ℤ`-module structures of a tensor product over `ℤ` are not
definitionally equal. -/
def localHomologyCoefficientExtension :
    N ⊗[ℤ] localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) S k →+
      localHomology (A := ModuleCat.{u} ℤ) N S k :=
  let G : N →+ (localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) S k →+
      localHomology (A := ModuleCat.{u} ℤ) N S k) :=
    AddMonoidHom.mk' (fun a ↦ (TopPair.singularHomologyCoefficientMap (uliftIntHom a)
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) k).hom.toAddMonoidHom) fun a b ↦
        AddMonoidHom.ext fun c ↦ by
          rw [uliftIntHom_add, TopPair.singularHomologyCoefficientMap_add, ModuleCat.hom_add,
            add_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
            LinearMap.toAddMonoidHom_coe, LinearMap.add_apply]
  TensorProduct.liftAddHom G fun r a c ↦ by
    -- `a ↦ G a c` is additive, so it commutes with the action of `ℤ`, and each `G a` is linear.
    have hG (a c) : G a c = (TopPair.singularHomologyCoefficientMap (uliftIntHom a)
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) k).hom c := by
      simp only [G, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe]
    have h := map_intCast_smul ((AddMonoidHom.eval c).comp G) ℤ ℤ r a
    simp only [Int.cast_id, AddMonoidHom.comp_apply, AddMonoidHom.eval_apply_apply] at h
    rw [h, hG, hG]
    exact ((TopPair.singularHomologyCoefficientMap (uliftIntHom a)
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) k).hom.map_smul r c).symm

@[simp]
lemma localHomologyCoefficientExtension_tmul (a : N)
    (c : localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) S k) :
    localHomologyCoefficientExtension N S k (a ⊗ₜ c) =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap
        (uliftIntHom a) k c :=
  -- `TensorProduct.liftAddHom` is its bilinear map on pure tensors by definition.
  (rfl)

variable [T2Space M] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- **Coefficient extension is bijective in the top degree.** On a manifold `M` of dimension `d`,
the local homology `H_d(M, M ∖ {x}; ℤ)` is infinite cyclic, and the coefficient extension
`N ⊗ H_d(M, M ∖ {x}; ℤ) ⟶ H_d(M, M ∖ {x}; N)` is an isomorphism for every module `N` over `ℤ`. -/
theorem bijective_localHomologyCoefficientExtension {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    Function.Bijective (localHomologyCoefficientExtension N ({x} : Set M) d) := by
  let ψ (R : ModuleCat.{u} ℤ) := localHomologyIsoOfChart R hd x
  let e := (TensorProduct.congr (LinearEquiv.refl ℤ N)
      ((ψ (ModuleCat.of ℤ (ULift.{u} ℤ))).toLinearEquiv.trans
        (ULift.moduleEquiv (R := ℤ) (M := ℤ)))).trans
    ((TensorProduct.rid ℤ N).trans (ψ N).toLinearEquiv.symm)
  suffices h : ⇑(localHomologyCoefficientExtension N ({x} : Set M) d) = ⇑e from
    h ▸ e.bijective
  funext t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul a c =>
    rw [localHomologyCoefficientExtension_tmul]
    apply (ψ N).toLinearEquiv.injective
    have hn := ConcreteCategory.congr_hom (localHomologyIsoOfChart_hom_coefficient_naturality
      (uliftIntHom a) hd x) c
    simp only [ConcreteCategory.comp_apply] at hn
    have hψ (z : N) : (ψ N).hom ((ψ N).toLinearEquiv.symm z) = z :=
      (ψ N).toLinearEquiv.apply_symm_apply z
    simp only [Iso.toLinearEquiv_apply, e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.rid_tmul, ULift.moduleEquiv_apply, hψ]
    rw [hn, uliftIntHom_apply]
    exact (Int.cast_smul_eq_zsmul ℤ _ a).symm

end CoefficientExtension

end TauCeti
