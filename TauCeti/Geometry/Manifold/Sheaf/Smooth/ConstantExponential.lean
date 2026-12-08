/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AddCircle
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Exponential
public import TauCeti.Topology.Sheaves.LocallyConstant.ConstantSheaf

/-!
# The constant and the smooth exponential sequences

Let `M` be a smooth manifold and `p > 0`. Besides the smooth exponential sequence
`0 → ℤ_M → C^∞(-, ℝ) → C^∞(-, ℝ/pℤ) → 0`
(`TauCeti.smoothSheafAddCommGroup.exponentialShortComplex`), there is the sequence
`0 → ℤ → ℝ → ℝ/pℤ → 0` of constant sheaves on `M`
(`CategoryTheory.Sheaf.constantAddCircleShortComplex`), whose connecting maps in sheaf cohomology
are the Bockstein maps `δ_const : Hⁿ(M; ℝ/pℤ) → Hⁿ⁺¹(M; ℤ)`. Including constant functions into
smooth functions maps the second sequence to the first, with the identification of the constant
sheaf `ℤ` with the sheaf `ℤ_M` of locally constant integer-valued functions on the left
(`TauCeti.smoothSheafAddCommGroup.constantAddCircleToExponential`). By naturality of connecting
maps, in every degree `n`

`δ_sm ∘ Hⁿ(j) = δ_const : Hⁿ(M; ℝ/pℤ) → Hⁿ⁺¹(M; ℤ_M)`

(`TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_map_ofConstantSheaf`), where `j` is
the inclusion of the constant sheaf `ℝ/pℤ` into the smooth functions and `δ_sm` is the smooth
exponential connecting map. The map `Hⁿ(j)` is not an isomorphism in general: on the sphere `S²`,
`H¹(S²; ℝ/ℤ) = 0` while `H¹(S²; C^∞(-, ℝ/ℤ)) ≅ H²(S²; ℤ) = ℤ`.

On a Hausdorff, `σ`-compact finite-dimensional manifold, where `δ_sm` is an isomorphism in
positive degrees, this computes `Hⁿ(j)` for `n ≥ 1` as `δ_sm⁻¹ ∘ δ_const`
(`TauCeti.smoothSheafAddCommGroup.map_ofConstantSheaf_eq_exponentialδAddEquiv_symm`). In
particular a constant-coefficient class becomes zero in `Hⁿ(M; C^∞(-, ℝ/pℤ))` exactly when its
Bockstein vanishes (`TauCeti.smoothSheafAddCommGroup.map_ofConstantSheaf_eq_zero_iff`), that is,
exactly when it is the reduction modulo `pℤ` of a class in `Hⁿ(M; ℝ)`
(`TauCeti.smoothSheafAddCommGroup.map_ofConstantSheaf_eq_zero_iff_exists`). In degree one, the
classes of `H¹(M; ℝ/ℤ)` are those of flat circle bundles, and the classes of
`H¹(M; C^∞(-, ℝ/ℤ))` are those of smooth circle bundles.

## Main definitions

* `TauCeti.smoothSheafAddCommGroup.ofConstantSheaf`: the inclusion of the constant sheaf with
  value an abelian Lie group `A` into the sheaf of smooth `A`-valued functions.
* `TauCeti.smoothSheafAddCommGroup.constantAddCircleToExponential`: the morphism from the constant
  exponential sequence to the smooth one.

## Main results

* `TauCeti.smoothSheafAddCommGroup.constantSheaf_map_comp_ofConstantSheaf`: the inclusion is
  natural in the coefficient group.
* `TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_map_ofConstantSheaf`:
  `δ_sm ∘ Hⁿ(j) = δ_const`.
* `TauCeti.smoothSheafAddCommGroup.map_ofConstantSheaf_eq_exponentialδAddEquiv_symm`,
  `TauCeti.smoothSheafAddCommGroup.map_ofConstantSheaf_eq_zero_iff` and
  `TauCeti.smoothSheafAddCommGroup.map_ofConstantSheaf_eq_zero_iff_exists`: `Hⁿ(j)` in positive
  degrees, and its kernel.

## References

* Liviu I. Nicolaescu, *Lectures on the Geometry of Manifolds*, third edition, World Scientific,
  2021, Theorem 7.5.28 (naturality of connecting maps) and Remark 8.2.2 (the smooth exponential
  sequence).
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.smoothSheafAddCommGroup

section OfConstantSheaf

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace HM M]
  (A : Type) [AddCommGroup A] [TopologicalSpace A] [ChartedSpace H A] [LieAddGroup I ∞ A]

/-- The map from the constant presheaf with value `A` to the sheaf of smooth `A`-valued functions
on `M`, sending `a` to the constant function `a` on every open set. -/
def constToSmooth :
    (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of A) ⟶
      (smoothSheafAddCommGroup IM I M A).obj where
  app U := AddCommGrpCat.ofHom
    { toFun a := ContMDiffMap.const a
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality _ _ _ := by
    ext
    rfl

variable {IM I M A} in
/-- The component of `constToSmooth` over `U` sends `a` to the constant function `a` on `U`. -/
theorem constToSmooth_app_apply (U : (Opens (TopCat.of M))ᵒᵖ) (a : A) (x : U.unop) :
    @DFunLike.coe (C^∞⟮IM, U.unop; I, A⟯) U.unop (fun _ ↦ A) _
        ((constToSmooth IM I M A).app U a) x = a :=
  (rfl)

/-- The inclusion of the constant sheaf with value `A` into the sheaf of smooth `A`-valued
functions on `M`: the morphism from the sheafification of the constant presheaf induced by
`constToSmooth`, so that it sends the class of `a : A` to the constant function `a`
(`TauCeti.smoothSheafAddCommGroup.toSheafify_comp_ofConstantSheaf_hom`). -/
def ofConstantSheaf :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of A) ⟶ smoothSheafAddCommGroup IM I M A :=
  ⟨sheafifyLift _ (constToSmooth IM I M A) (smoothSheafAddCommGroup IM I M A).property⟩

/-- The inclusion of the constant sheaf sends the class of `a` to the constant function `a`. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_ofConstantSheaf_hom :
    toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((Functor.const _).obj (AddCommGrpCat.of A)) ≫ (ofConstantSheaf IM I M A).hom =
      constToSmooth IM I M A :=
  toSheafify_sheafifyLift _ _ _

/-- On global sections, the inclusion of the constant sheaf sends the image of `a` under the unit
of the constant sheaf adjunction to the constant function `a` on `M`. -/
theorem ofConstantSheaf_hom_app_constantSheafAdj_unit_app (a : A) :
    (ofConstantSheaf IM I M A).hom.app (op ⊤)
        ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}
          isTerminalTop).unit.app (AddCommGrpCat.of A) a) =
      (ContMDiffMap.const a : C^∞⟮IM, (⊤ : Opens (TopCat.of M)); I, A⟯) := by
  rw [constantSheafAdj_unit_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    toSheafify_comp_ofConstantSheaf_hom]
  exact ContMDiffMap.ext fun x ↦ constToSmooth_app_apply _ a x

variable {A} {A' : Type} [AddCommGroup A'] [TopologicalSpace A'] {H' : Type*}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') [ChartedSpace H' A'] [LieAddGroup I' ∞ A']

/-- The inclusion of constant sheaves into smooth function sheaves is natural in the coefficient
group: for a smooth additive map `φ : A →+ A'`, applying `φ` to constants and then including
agrees with including and then composing with `φ`. -/
theorem constantSheaf_map_comp_ofConstantSheaf (φ : A →+ A') (hφ : ContMDiff I I' ∞ φ) :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom φ) ≫ ofConstantSheaf IM I' M A' =
      ofConstantSheaf IM I M A ≫ smoothSheafAddCommGroup.compLeft IM I I' M A A' φ hφ := by
  ext1
  refine sheafify_hom_ext _ _ _ (smoothSheafAddCommGroup IM I' M A').property ?_
  -- `constantSheaf` is the constant presheaf functor followed by sheafification.
  have h : ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom φ)).hom =
        sheafifyMap _ ((Functor.const _).map (AddCommGrpCat.ofHom φ)) := rfl
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, h,
    ← toSheafify_naturality_assoc,
    toSheafify_comp_ofConstantSheaf_hom, toSheafify_comp_ofConstantSheaf_hom_assoc]
  -- Both sides send `a` to the constant function `φ a`.
  ext
  rfl

end OfConstantSheaf

section Exponential

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) (M : Type) [TopologicalSpace M]
  [ChartedSpace HM M] (p : ℝ) [Fact (0 < p)]

omit [Fact (0 < p)] in
/-- On integers, the inclusion of constant into smooth functions is compatible with the maps
`n ↦ n • p`. -/
theorem constantSheafIsoLocallyConstant_hom_comp_ofLocallyConstant :
    (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).hom ≫ ofLocallyConstant IM M p =
      (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).map
          (AddCommGrpCat.ofHom (zmultiplesHom ℝ p)) ≫ ofConstantSheaf IM 𝓘(ℝ) M ℝ := by
  ext1
  refine sheafify_hom_ext _ _ _ (smoothSheafAddCommGroup IM 𝓘(ℝ) M ℝ).property ?_
  -- `constantSheaf` is the constant presheaf functor followed by sheafification.
  have h : ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom (zmultiplesHom ℝ p))).hom =
        sheafifyMap _ ((Functor.const _).map (AddCommGrpCat.ofHom (zmultiplesHom ℝ p))) := rfl
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, h,
    ← toSheafify_naturality_assoc, toSheafify_comp_ofConstantSheaf_hom,
    TopCat.constantSheafIsoLocallyConstant_hom,
    TopCat.toSheafify_comp_constantSheafToLocallyConstant_hom_assoc]
  ext U : 2
  refine AddCommGrpCat.ext fun n ↦ ?_
  refine (ContMDiffMap.ext fun x ↦ ?_ : (_ : C^∞⟮IM, U.unop; 𝓘(ℝ), ℝ⟯) = _)
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, TopCat.constToLocallyConstant_app_apply]
  exact (ofLocallyConstant_app_apply _ x).trans (constToSmooth_app_apply U _ x).symm

/-- **The inclusion of the constant exponential sequence into the smooth one.** The morphism of
short complexes from the sequence `0 → ℤ → ℝ → ℝ/pℤ → 0` of constant sheaves on `M` to the smooth
exponential sequence `0 → ℤ_M → C^∞(-, ℝ) → C^∞(-, ℝ/pℤ) → 0`, given by the identification of the
constant sheaf `ℤ` with `ℤ_M` and by the inclusions of constant into smooth functions. -/
@[expose, simps]
def constantAddCircleToExponential :
    Sheaf.constantAddCircleShortComplex (Opens.grothendieckTopology (TopCat.of M)) p ⟶
      exponentialShortComplex IM M p where
  τ₁ := (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).hom
  τ₂ := ofConstantSheaf IM 𝓘(ℝ) M ℝ
  τ₃ := ofConstantSheaf IM 𝓘(ℝ) M (AddCircle p)
  comm₁₂ := constantSheafIsoLocallyConstant_hom_comp_ofLocallyConstant IM M p
  comm₂₃ := by
    have h : coeAddCircle IM M p = smoothSheafAddCommGroup.compLeft IM 𝓘(ℝ) 𝓘(ℝ) M ℝ
        (AddCircle p) (QuotientAddGroup.mk' _) (AddCircle.contMDiff_coe p ∞) := by
      ext U : 3
      exact AddCommGrpCat.ext fun f ↦ ContMDiffMap.ext fun x ↦ coeAddCircle_app_apply f x
    simp only [exponentialShortComplex_g, h]
    exact (constantSheaf_map_comp_ofConstantSheaf IM 𝓘(ℝ) M 𝓘(ℝ) _ _).symm

/-- **The connecting maps of the constant and smooth exponential sequences agree.** For every
class `x` in `Hⁿ(M; ℝ/pℤ)` with constant coefficients, the smooth exponential connecting map
applied to the image of `x` in `Hⁿ(M; C^∞(-, ℝ/pℤ))` is the constant-coefficient connecting map
(the Bockstein map) applied to `x`, read in `Hⁿ⁺¹(M; ℤ_M)`:
`δ_sm ∘ Hⁿ(j) = δ_const`. -/
theorem δ_exponentialShortComplex_map_ofConstantSheaf (n : ℕ)
    (x : Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (AddCircle p))) n) :
    Sheaf.H.δ (exponentialShortComplex_shortExact IM M p) n (n + 1) rfl
        (Sheaf.H.map (ofConstantSheaf IM 𝓘(ℝ) M (AddCircle p)) n x) =
      Sheaf.H.map (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).hom (n + 1)
        (Sheaf.H.δ (Sheaf.constantAddCircleShortComplex_shortExact _ (Fact.out : 0 < p).ne') n
          (n + 1) rfl x) :=
  Sheaf.H.δ_naturality n (n + 1) rfl _ _ (constantAddCircleToExponential IM M p) x

section Cohomology

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The comparison map in positive degrees through the Bockstein.** On a Hausdorff,
`σ`-compact finite-dimensional manifold and for `n ≥ 1`, the map
`Hⁿ(j) : Hⁿ(M; ℝ/pℤ) → Hⁿ(M; C^∞(-, ℝ/pℤ))` induced by the inclusion of constant into smooth
functions is the constant-coefficient connecting map followed by the inverse of the smooth
exponential connecting isomorphism `exponentialδAddEquiv`. -/
theorem map_ofConstantSheaf_eq_exponentialδAddEquiv_symm {n : ℕ} (hn : 0 < n)
    (x : Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (AddCircle p))) n) :
    Sheaf.H.map (ofConstantSheaf IM 𝓘(ℝ) M (AddCircle p)) n x =
      (exponentialδAddEquiv IM M p hn).symm
        (Sheaf.H.map (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).hom (n + 1)
          (Sheaf.H.δ (Sheaf.constantAddCircleShortComplex_shortExact _ (Fact.out : 0 < p).ne') n
            (n + 1) rfl x)) := by
  rw [AddEquiv.eq_symm_apply, exponentialδAddEquiv_apply,
    δ_exponentialShortComplex_map_ofConstantSheaf]

/-- **The kernel of the comparison map is the kernel of the Bockstein.** On a Hausdorff,
`σ`-compact finite-dimensional manifold and for `n ≥ 1`, a class of `Hⁿ(M; ℝ/pℤ)` with constant
coefficients becomes zero in `Hⁿ(M; C^∞(-, ℝ/pℤ))` exactly when its constant-coefficient
connecting image in `Hⁿ⁺¹(M; ℤ)` vanishes. -/
theorem map_ofConstantSheaf_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (x : Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (AddCircle p))) n) :
    Sheaf.H.map (ofConstantSheaf IM 𝓘(ℝ) M (AddCircle p)) n x = 0 ↔
      Sheaf.H.δ (Sheaf.constantAddCircleShortComplex_shortExact _ (Fact.out : 0 < p).ne') n
        (n + 1) rfl x = 0 := by
  -- `Hⁿ⁺¹` of the isomorphism between the constant sheaf `ℤ` and `ℤ_M` is injective.
  have hinj : Function.Injective
      (Sheaf.H.map (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).hom (n + 1)) :=
    Function.LeftInverse.injective
      (g := Sheaf.H.map (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).inv (n + 1))
      fun y ↦ by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
  have key := δ_exponentialShortComplex_map_ofConstantSheaf IM M p n x
  refine ⟨fun h ↦ hinj ?_, fun h ↦ δ_exponentialShortComplex_injective IM M p hn ?_⟩
  -- The cohomology groups of the smooth sheaves appear both as those of the terms of
  -- `exponentialShortComplex IM M p` and directly; these agree only up to unfolding, so the
  -- final `map_zero` steps are closed by `exact` rather than `rw`.
  · rw [← key, h]
    exact (map_zero _).trans (map_zero _).symm
  · rw [key, h]
    exact (map_zero _).trans (map_zero _).symm

/-- **The kernel of the comparison map consists of the real classes.** On a Hausdorff,
`σ`-compact finite-dimensional manifold and for `n ≥ 1`, a class of `Hⁿ(M; ℝ/pℤ)` with constant
coefficients becomes zero in `Hⁿ(M; C^∞(-, ℝ/pℤ))` exactly when it is the reduction modulo `pℤ`
of a class of `Hⁿ(M; ℝ)` with constant coefficients. -/
theorem map_ofConstantSheaf_eq_zero_iff_exists {n : ℕ} (hn : 0 < n)
    (x : Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (AddCircle p))) n) :
    Sheaf.H.map (ofConstantSheaf IM 𝓘(ℝ) M (AddCircle p)) n x = 0 ↔
      ∃ y : Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M))
          AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℝ)) n,
        Sheaf.H.map ((constantSheaf (Opens.grothendieckTopology (TopCat.of M))
          AddCommGrpCat.{0}).map (AddCommGrpCat.ofHom (QuotientAddGroup.mk' _))) n y = x := by
  have hS := Sheaf.constantAddCircleShortComplex_shortExact
    (Opens.grothendieckTopology (TopCat.of M)) (Fact.out : 0 < p).ne'
  rw [map_ofConstantSheaf_eq_zero_iff IM M p hn]
  refine ⟨fun h ↦ Sheaf.H.longSequence_exact₃ hS x rfl h, ?_⟩
  rintro ⟨y, rfl⟩
  exact congr(AddCommGrpCat.Hom.hom $((Sheaf.H.longSequence_exact hS n (n + 1) rfl).zero 1) y)

end Cohomology

end Exponential

end TauCeti.smoothSheafAddCommGroup
