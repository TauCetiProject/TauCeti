/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Sign.Permutation
public import TauCeti.AlgebraicTopology.Singular.Transfer.PermutationLocalSystem
public import TauCeti.AlgebraicTopology.Singular.Twisted.FlatSection

/-!
# The diagonal section of the permutation local system of a covering

Let `p : E ⟶ B` be a covering map and `R` a ring. The permutation local system `R[p⁻¹ x]` of `p`
(`IsCoveringMap.permutationLocalSystem`) pulls back to `E`, where it has a tautological flat
section: a point `e` of `E` is one of the sheets over `p e`, so `e ↦ e`, the formal sum consisting
of the single sheet `e`, is a section of the fibre `R[p⁻¹(p e)]` over `e`. It is flat because the
monodromy along the image of a path of `E` moves its starting point to its end point
(`IsCoveringMap.monodromy_map`). As a morphism from the constant system `R` on `E` to the pullback
`p*R[p⁻¹ x]`, it is the **diagonal section** `IsCoveringMap.permutationLocalSystemDiagonal`.

Pushing ordinary homology of `E` forward along it
(`TauCeti.LocalCoefficientSystem.sectionHomologyMap`) sends a singular simplex `τ` of `E` to the
simplex `p ∘ τ` of `B` with coefficient the sheet through which `τ` passes over its initial vertex.
This is the identification of the singular homology of `E` with the homology of `B` twisted by the
permutation local system (`IsCoveringMap.singularHomologyPermutationIso`)
(`IsCoveringMap.sectionHomologyMap_permutationLocalSystemDiagonal`).

For an involution `σ` of `E` over `B`, antisymmetrizing the diagonal section gives a flat section of
the pullback of the sign local system of `σ` (`IsCoveringMap.signLocalSystem`): over `e` it is the
function on the fibre whose value at a sheet `e'` is the coefficient of `e'` in the formal
difference `e - σ e` (`IsCoveringMap.signLocalSystemDiagonal`,
`IsCoveringMap.signLocalSystemObjEquiv_signLocalSystemDiagonal_app_apply`). Pushing forward along
this section is the identification with the permutation local system followed by
antisymmetrization
(`IsCoveringMap.sectionHomologyMap_signLocalSystemDiagonal_apply`). When the fibres of `p` are the
pairs `{e, σ e}` with `σ e ≠ e`, this section trivializes the pullback of the sign local system
(`IsCoveringMap.isIso_signLocalSystemDiagonal`).

## Main definitions

* `IsCoveringMap.permutationLocalSystemDiagonal`: the flat section `e ↦ e` of `p*R[p⁻¹ x]`.
* `IsCoveringMap.signLocalSystemDiagonal`: the flat section `e ↦ e - σ e` of the pullback of the
  sign local system of an involution `σ`.

## Main results

* `IsCoveringMap.sectionHomologyMap_permutationLocalSystemDiagonal`: pushing forward along the
  diagonal section is the identification `Hₖ(E; R) ≅ Hₖ(B; R[p⁻¹ x])`.
* `IsCoveringMap.sectionHomologyMap_signLocalSystemDiagonal_apply`: pushing forward along its
  antisymmetrization is that identification followed by antisymmetrization.
* `IsCoveringMap.isIso_signLocalSystemDiagonal`: for a double cover, the antisymmetrized diagonal
  section is an isomorphism from the constant system `R` onto the pullback of the sign local system.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for homology with local coefficients and the local system of a covering space.
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u

namespace IsCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) (R : Type u) [Ring R]

/-- **The diagonal section of the permutation local system**: the flat section of the pullback
`p*R[p⁻¹ x]` to `E` whose value at a point `e` is the formal sum consisting of the single sheet `e`
over `p e`, with coefficient `1`. It is flat because the monodromy along the image of a path of `E`
moves its starting point to its end point. -/
def permutationLocalSystemDiagonal :
    (constantFunctor E).obj (ModuleCat.of R R) ⟶
      (pullback p.hom).obj (hp.permutationLocalSystem R) where
  app x := hp.permutationLocalSystemSingle R ((FundamentalGroupoid.map p.hom).obj x) ⟨x.as, rfl⟩
  naturality x y γ := by
    dsimp only [constantFunctor, Functor.const_obj_map, Functor.const_obj_obj]
    -- The sheets carry membership proofs that rewriting cannot see through, so the naturality
    -- square is assembled in term mode.
    refine (Category.id_comp _).trans (Eq.trans ?_
      (hp.permutationLocalSystemSingle_map R ((FundamentalGroupoid.map p.hom).map γ) _).symm)
    exact congrArg _ (hp.monodromy_map γ).symm

/-- The diagonal section at `e` is the inclusion of the coefficients at the sheet `e`. -/
@[simp]
theorem permutationLocalSystemDiagonal_app (x : FundamentalGroupoid E) :
    (hp.permutationLocalSystemDiagonal R).app x =
      hp.permutationLocalSystemSingle R ((FundamentalGroupoid.map p.hom).obj x) ⟨x.as, rfl⟩ :=
  (rfl)

/-- On singular chains, pushing forward along the diagonal section is the identification of the
singular chains of `E` with the chains of `B` twisted by the permutation local system: both send a
simplex `τ` to the simplex `p ∘ τ` with coefficient the sheet of `τ` over its initial vertex. -/
theorem twistedChainComplexConstantIso_inv_comp_permutationLocalSystemDiagonal :
    (twistedChainComplexConstantIso E (ModuleCat.of R R)).inv ≫
        twistedChainComplexCoefficientMap (hp.permutationLocalSystemDiagonal R) ≫
          twistedChainComplexMap p (hp.permutationLocalSystem R) =
      (hp.singularChainComplexPermutationIso R).hom := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
  have hconst : (TopCat.toSSet.obj E).ιChainComplex τ ≫
      (twistedChainComplexConstantIso E (ModuleCat.of R R)).inv.f k =
        ιTwistedChainComplex ((constantFunctor E).obj (ModuleCat.of R R)) k τ :=
    ι_twistedChainComplexConstantIso_inv_f E _ k τ
  have key : ιTwistedChainComplex ((constantFunctor E).obj (ModuleCat.of R R)) k τ ≫
      (twistedChainComplexCoefficientMap (hp.permutationLocalSystemDiagonal R)).f k ≫
        (twistedChainComplexMap p (hp.permutationLocalSystem R)).f k =
      hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) k ((TopCat.toSSet.map p).app _ τ) := by
    rw [ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc,
      ιTwistedChainComplex_twistedChainComplexMap_f]
    -- The value of the diagonal section at the initial vertex of `τ` is its initial sheet.
    rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ιChainComplex_singularChainComplexPermutationIso_hom_f]
  -- The source of the comparison is only definitionally the singular chain complex of `E`, so
  -- the chain is assembled in term mode rather than by rewriting.
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hconst).trans key)

/-- **Pushing forward along the diagonal section is the identification of the homology of a
covering space with the twisted homology of its base**: for a covering map `p : E ⟶ B`, the map
`Hₖ(E; R) ⟶ Hₖ(B; R[p⁻¹ x])` induced by the diagonal section of `p*R[p⁻¹ x]` is
`IsCoveringMap.singularHomologyPermutationIso`. -/
@[simp]
theorem sectionHomologyMap_permutationLocalSystemDiagonal (k : ℕ) :
    sectionHomologyMap p (hp.permutationLocalSystem R) (hp.permutationLocalSystemDiagonal R) k =
      (hp.singularHomologyPermutationIso R k).hom := by
  have h := congrArg (HomologicalComplex.homologyMap · k)
    (hp.twistedChainComplexConstantIso_inv_comp_permutationLocalSystemDiagonal R)
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [sectionHomologyMap_def, twistedHomologyConstantIso_inv, singularHomologyPermutationIso_hom]
  exact h

variable {σ : C(E, E)} (hσ : ⇑p ∘ ⇑σ = ⇑p) (hσσ : Function.Involutive σ)

/-- **The diagonal section of the sign local system** of an involution `σ` of `E` over `B`: the
antisymmetrization of the diagonal section of the permutation local system, a flat section of the
pullback of the sign local system to `E`. Its value at `e` is the function on the fibre over `p e`
whose value at a sheet `e'` is the coefficient of `e'` in the formal difference `e - σ e`
(`IsCoveringMap.signLocalSystemObjEquiv_signLocalSystemDiagonal_app_apply`). -/
def signLocalSystemDiagonal :
    (constantFunctor E).obj (ModuleCat.of R R) ⟶ (pullback p.hom).obj (hp.signLocalSystem R σ hσ) :=
  hp.permutationLocalSystemDiagonal R ≫
    (pullback p.hom).map (hp.permutationLocalSystemToSign R hσ hσσ)

/-- The diagonal section of the sign local system is the antisymmetrization of the diagonal
section of the permutation local system. -/
theorem signLocalSystemDiagonal_def :
    hp.signLocalSystemDiagonal R hσ hσσ =
      hp.permutationLocalSystemDiagonal R ≫
        (pullback p.hom).map (hp.permutationLocalSystemToSign R hσ hσσ) :=
  (rfl)

/-- The value at `e` of the diagonal section of the sign local system, evaluated at a sheet `e'`
over `p e`, is the coefficient of `e'` in the formal difference `e - σ e`. -/
@[simp]
theorem signLocalSystemObjEquiv_signLocalSystemDiagonal_app_apply (x : FundamentalGroupoid E)
    (r : R) (e : p ⁻¹' {((FundamentalGroupoid.map p.hom).obj x).as}) :
    (hp.signLocalSystemObjEquiv σ hσ ((FundamentalGroupoid.map p.hom).obj x)
        (ModuleCat.Hom.hom (A := ModuleCat.of R R)
          (B := (hp.signLocalSystem R σ hσ).obj ((FundamentalGroupoid.map p.hom).obj x))
          ((hp.signLocalSystemDiagonal R hσ hσσ).app x) r) : _ → R) e =
      Finsupp.single (⟨x.as, rfl⟩ : p ⁻¹' {((FundamentalGroupoid.map p.hom).obj x).as}) r e -
        Finsupp.single (⟨x.as, rfl⟩ : p ⁻¹' {((FundamentalGroupoid.map p.hom).obj x).as}) r
          (Function.fiberMap σ hσ _ e) := by
  have h : ((hp.signLocalSystemDiagonal R hσ hσσ).app x).hom r =
      hp.permutationLocalSystemToSignApp R hσ hσσ ((FundamentalGroupoid.map p.hom).obj x)
        (Finsupp.single ⟨x.as, rfl⟩ r) := by
    rw [signLocalSystemDiagonal_def, NatTrans.comp_app, pullback_map_app,
      permutationLocalSystemDiagonal_app]
    -- The sheet `⟨x.as, rfl⟩` belongs to the fibre only after unfolding `FundamentalGroupoid.map`,
    -- so `rw` cannot rewrite inside the composite: it is evaluated in term mode.
    exact (LinearMap.congr_fun (ModuleCat.hom_comp
        (hp.permutationLocalSystemSingle R ((FundamentalGroupoid.map p.hom).obj x) ⟨x.as, rfl⟩)
        ((hp.permutationLocalSystemToSign R hσ hσσ).app _)) r).trans <|
      (LinearMap.congr_fun (hp.permutationLocalSystemToSign_app_hom R hσ hσσ _) _).trans <|
        congrArg _ (hp.permutationLocalSystemSingle_hom_apply R _ _ r)
  exact (congrArg (fun v ↦ (hp.signLocalSystemObjEquiv σ hσ _ v : _ → R) e) h).trans
    (signLocalSystemObjEquiv_permutationLocalSystemToSignApp_apply hp R hσ hσσ _ _ e)

/-- **Pushing forward along the diagonal section of the sign local system** is pushing forward
along the diagonal section of the permutation local system, followed by antisymmetrization into
the homology of `B` twisted by the sign local system of `σ`. -/
theorem sectionHomologyMap_signLocalSystemDiagonal (k : ℕ) :
    sectionHomologyMap p (hp.signLocalSystem R σ hσ) (hp.signLocalSystemDiagonal R hσ hσσ) k =
      sectionHomologyMap p (hp.permutationLocalSystem R) (hp.permutationLocalSystemDiagonal R) k ≫
        twistedHomologyCoefficientMap (hp.permutationLocalSystemToSign R hσ hσσ) k := by
  rw [sectionHomologyMap_def, sectionHomologyMap_def, signLocalSystemDiagonal_def,
    twistedHomologyCoefficientMap_comp]
  simp only [Category.assoc, twistedHomologyMap_naturality]

/-- Pushing a class of `Hₖ(E; R)` forward along the diagonal section of the sign local system is
antisymmetrizing its image under the identification `Hₖ(E; R) ≅ Hₖ(B; R[p⁻¹ x])`. -/
theorem sectionHomologyMap_signLocalSystemDiagonal_apply {k : ℕ}
    (c : ((TopCat.toSSet.obj E).homology (ModuleCat.of R R) k : ModuleCat.{u} R)) :
    (sectionHomologyMap p (hp.signLocalSystem R σ hσ) (hp.signLocalSystemDiagonal R hσ hσσ) k).hom
        c =
      (twistedHomologyCoefficientMap (hp.permutationLocalSystemToSign R hσ hσσ) k).hom
        ((hp.singularHomologyPermutationIso R k).hom.hom c) :=
  -- The source of `sectionHomologyMap` is only definitionally the singular homology of `E`, so the
  -- two equations are applied to `c` as terms rather than by rewriting.
  (congrArg (fun φ ↦ φ.hom c) (hp.sectionHomologyMap_signLocalSystemDiagonal R hσ hσσ k)).trans
    (congrArg (twistedHomologyCoefficientMap (hp.permutationLocalSystemToSign R hσ hσσ) k).hom
      (congrArg (fun φ ↦ φ.hom c) (hp.sectionHomologyMap_permutationLocalSystemDiagonal R k)))

/-- **The diagonal section of the sign local system of a double cover is an isomorphism.** When the
fibres of `p` are the pairs `{e, σ e}` with `σ e ≠ e`, the diagonal section identifies the constant
system `R` on `E` with the pullback of the sign local system of `σ`: at `e` it sends `r` to the
function on the fibre with value `r` at `e`, and evaluation at `e` identifies that fibre with `R`
(`TauCeti.signFiberEquiv`). -/
theorem isIso_signLocalSystemDiagonal (hfix : ∀ e, σ e ≠ e)
    (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) :
    IsIso (hp.signLocalSystemDiagonal R hσ hσσ) := by
  have (x : FundamentalGroupoid E) : IsIso ((hp.signLocalSystemDiagonal R hσ hσσ).app x) := by
    -- Evaluation at the sheet `x` itself identifies the fibre with `R`.
    let e := (hp.signLocalSystemObjEquiv (R := R) σ hσ
      ((FundamentalGroupoid.map p.hom).obj x)).trans
      (TauCeti.signFiberEquiv hfix hfib ⟨x.as, rfl⟩)
    -- The value of the section at `r`, evaluated at `x`, is `r`.
    have h (r : R) : e (((hp.signLocalSystemDiagonal R hσ hσσ).app x).hom r) = r := by
      refine (TauCeti.signFiberEquiv_apply hfix hfib _ _).trans
        ((signLocalSystemObjEquiv_signLocalSystemDiagonal_app_apply hp R hσ hσσ x r
          ⟨x.as, rfl⟩).trans ?_)
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne, sub_zero]
      intro h
      have h' := congrArg Subtype.val h
      simp only [Function.fiberMap_apply_coe] at h'
      exact hfix x.as h'
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun a b hab ↦ (h a).symm.trans ((congrArg e hab).trans (h b)), fun v ↦ ⟨e v, ?_⟩⟩
    exact e.injective (h (e v))
  exact NatIso.isIso_of_isIso_app _

end IsCoveringMap
