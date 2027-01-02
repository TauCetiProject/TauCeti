/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Covering
public import TauCeti.AlgebraicTopology.Singular.Transfer.Basic
public import TauCeti.AlgebraicTopology.Singular.Transfer.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative

/-!
# Singular chains of a covering space as twisted chains of its base

Let `p : E ⟶ B` be a covering map and `R` a ring. A singular simplex `τ` of `E` is determined by
the simplex `p ∘ τ` of `B` together with the sheet over the initial vertex of `p ∘ τ` through
which `τ` passes, since a singular simplex of `B` lifts uniquely once the lift of one point is
prescribed. Hence the free module on the singular `n`-simplices of `E` is the direct sum, over the
singular `n`-simplices `σ` of `B`, of the free module on the sheets over the initial vertex of
`σ`, which is the fibre of the permutation local system `hp.permutationLocalSystem R` there. This
identification commutes with the boundary maps: passing to a face moves the initial vertex inside
`σ`, which moves the sheet by monodromy along a path inside `σ`, and the lift of that path is the
corresponding path inside `τ`. So the singular chain complex of `E` is isomorphic to the chain
complex of `B` twisted by the permutation local system
(`IsCoveringMap.singularChainComplexPermutationIso`), and the same holds for homology
(`IsCoveringMap.singularHomologyPermutationIso`).

Under this isomorphism the two maps between the chains of `E` and of `B` are induced by maps of
coefficient systems between the permutation local system and the constant system with fibre `R`:

* `p_* : C(E; R) ⟶ C(B; R)` is induced by the augmentation, which adds up the coefficients of all
  sheets (`IsCoveringMap.singularChainComplexPermutationIso_hom_comp_augmentation`);
* when the fibres are finite, the transfer `C(B; R) ⟶ C(E; R)` is induced by the map sending `r`
  to the sum of all sheets with coefficient `r`
  (`IsCoveringMap.transfer_comp_singularChainComplexPermutationIso_inv`);
* for a continuous map `σ : E → E` over the base, `σ_* : C(E; R) ⟶ C(E; R)` is induced by the
  endomorphism moving each sheet by `σ`
  (`IsCoveringMap.chainComplexMap_comp_singularChainComplexPermutationIso_hom`);
* for a continuous section `s` of `p`, `s_* : C(B; R) ⟶ C(E; R)` is induced by the morphism from
  the constant system sending `r` to `r • s x`
  (`IsCoveringMap.chainComplexMap_comp_singularChainComplexPermutationIso_hom_of_section`;
  on homology, read back on `E`,
  `IsCoveringMap.permutationLocalSystemSection_comp_singularHomologyPermutationIso_inv`).

These descriptions do not need the covering to be regular, so they describe the transfer of an
arbitrary finite covering through its permutation local system.

The comparison passes to pairs. For `A ⊆ B`, a simplex of `E` lies in `p⁻¹ A` exactly when its
image in `B` lies in `A`, so the comparison and its inverse carry the chains of `p⁻¹ A` and the
twisted chains of `A` into each other. Hence the relative singular chain complex of
`(E, p⁻¹ A)` is isomorphic to the relative chain complex of `(B, A)` twisted by the permutation
local system (`IsCoveringMap.singularPairChainComplexPermutationIso`), compatibly with the quotient
maps from absolute chains, and the same holds for relative homology
(`IsCoveringMap.singularPairHomologyPermutationIso`,
`IsCoveringMap.singularHomologyπ_comp_singularPairHomologyPermutationIso_hom`,
`IsCoveringMap.twistedHomologyπ_comp_singularPairHomologyPermutationIso_inv`). On relative
chains `p_*` is again induced by the augmentation
(`IsCoveringMap.singularPairChainComplexPermutationIso_inv_comp_singularChainComplexMap`), and for
finite fibres the relative transfer by the transfer of the permutation local system
(`IsCoveringMap.twistedChainComplexConstantIso_hom_comp_singularPairTransfer`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for homology with local coefficients and the local system of a covering space, and
  Section 3.G, for the transfer.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial TauCeti.TopCat TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti.LocalCoefficientSystem

variable {E B : TopCat.{u}} {p : E ⟶ B} {n : SimplexCategoryᵒᵖ}

/-- The point of the fibre of `p` over the initial vertex of `p ∘ τ` through which a singular
simplex `τ` of `E` passes. For a covering map `p`, this is the sheet that determines the lift `τ`
of `p ∘ τ`. -/
abbrev initialSheet (τ : (TopCat.toSSet.obj E).obj n) :
    p ⁻¹' {(initialVertex ((TopCat.toSSet.map p).app n τ)).as} :=
  ⟨simplexMap τ (SimplexCategory.toTopInitialVertex n.unop), rfl⟩

end TauCeti.LocalCoefficientSystem

namespace IsCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) (R : Type u) [Ring R]
  {n : SimplexCategoryᵒᵖ}

/-- Monodromy along a path inside the image `p ∘ τ` of a singular simplex `τ` of `E` moves the
point of `τ` at the start of the path to the point of `τ` at its end. -/
theorem monodromy_pathTransport (τ : (TopCat.toSSet.obj E).obj n)
    (z w : SimplexCategory.toTop.{u}.obj n.unop) :
    hp.monodromy (pathTransport ((TopCat.toSSet.map p).app n τ) z w) ⟨simplexMap τ z, rfl⟩ =
      ⟨simplexMap τ w, rfl⟩ := by
  rw [← map_pathTransport]
  exact hp.monodromy_map _

/-- The lift of a singular simplex `σ` of `B` through the sheet `e` over its initial vertex. -/
private def liftSimplex (σ : (TopCat.toSSet.obj B).obj n)
    (e : p ⁻¹' {(initialVertex σ).as}) : (TopCat.toSSet.map p).app n ⁻¹' {σ} :=
  ((hp.bijOn_simplexMap_apply σ (SimplexCategory.toTopInitialVertex n.unop)).equiv _).symm e

private lemma liftSimplex_initialSheet (τ : (TopCat.toSSet.obj E).obj n) :
    (liftSimplex hp ((TopCat.toSSet.map p).app n τ) (initialSheet τ)).val = τ :=
  -- Evaluating the lift `τ` at the initial vertex gives, by definition, its initial sheet.
  congrArg Subtype.val ((Equiv.symm_apply_eq _).2 rfl :
    liftSimplex hp ((TopCat.toSSet.map p).app n τ) (initialSheet τ) = ⟨τ, rfl⟩)

private lemma simplexMap_liftSimplex (σ : (TopCat.toSSet.obj B).obj n)
    (e : p ⁻¹' {(initialVertex σ).as}) :
    simplexMap (liftSimplex hp σ e).val
        (SimplexCategory.toTopInitialVertex n.unop) = e :=
  congrArg Subtype.val (Equiv.apply_symm_apply
    ((hp.bijOn_simplexMap_apply σ (SimplexCategory.toTopInitialVertex n.unop)).equiv _) e)

/-- The coefficients at the initial sheet of `τ` in the twisted summand of `p ∘ τ` are the
coefficients at the sheet `e` in the twisted summand of `σ`, whenever `p ∘ τ = σ` and `τ` passes
through `e`. -/
lemma single_initialSheet_ιTwistedChainComplex {k : ℕ} {τ : (TopCat.toSSet.obj E) _⦋k⦌}
    {σ : (TopCat.toSSet.obj B) _⦋k⦌} (h : (TopCat.toSSet.map p).app _ τ = σ)
    {e : p ⁻¹' {(initialVertex σ).as}}
    (he : simplexMap τ (SimplexCategory.toTopInitialVertex _) = e) :
    hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) k ((TopCat.toSSet.map p).app _ τ) =
      hp.permutationLocalSystemSingle R _ e ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) k σ := by
  subst h
  obtain rfl : initialSheet τ = e := Subtype.ext he
  rfl

/-- Reindexing a simplex `τ` of `E` along `α` moves its initial sheet by the monodromy along the
vertex transport of `p ∘ τ`. -/
private lemma single_initialSheet_map_vertexTransport {k l : ℕ} (α : ⦋l⦌ ⟶ ⦋k⦌)
    (τ : (TopCat.toSSet.obj E) _⦋k⦌) :
    hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
        (hp.permutationLocalSystem R).map (vertexTransport α.op ((TopCat.toSSet.map p).app _ τ)) ≫
          ιTwistedChainComplex (hp.permutationLocalSystem R) l
            ((TopCat.toSSet.obj B).map α.op ((TopCat.toSSet.map p).app _ τ)) =
      hp.permutationLocalSystemSingle R _ (initialSheet ((TopCat.toSSet.obj E).map α.op τ)) ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) l
          ((TopCat.toSSet.map p).app _ ((TopCat.toSSet.obj E).map α.op τ)) := by
  rw [hp.permutationLocalSystemSingle_map_assoc,
    vertexTransport_eq_mk _ _ (PathConnectedSpace.somePath _ _), ← pathTransport_eq_mk]
  exact (single_initialSheet_ιTwistedChainComplex hp R
    (NatTrans.naturality_apply (TopCat.toSSet.map p) α.op τ)
    (congrArg Subtype.val (hp.monodromy_pathTransport τ _ _)).symm).symm

/-- The component in degree `k` of the comparison: the summand of a simplex `τ` of `E` goes to the
coefficients at the initial sheet of `τ` in the twisted summand of `p ∘ τ`. -/
private def singularChainComplexPermutationHomX (k : ℕ) :
    ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of R R)).X k ⟶
      (twistedChainComplex (hp.permutationLocalSystem R)).X k :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj E).isColimitChainComplexXCofan _ k) fun τ ↦
    hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
      ιTwistedChainComplex (hp.permutationLocalSystem R) k ((TopCat.toSSet.map p).app _ τ)

/-- The summand of a simplex `σ` of `B` in the inverse comparison: the coefficients at a sheet `e`
go to the summand of the lift of `σ` through `e`. -/
private def liftSum {k : ℕ} (σ : (TopCat.toSSet.obj B) _⦋k⦌) :
    (hp.permutationLocalSystem R).obj (initialVertex σ) ⟶
      ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of R R)).X k :=
  ModuleCat.ofHom <| Finsupp.linearCombination R fun e ↦
    ((TopCat.toSSet.obj E).ιChainComplex (R := ModuleCat.of R R) (liftSimplex hp σ e).val).hom 1

private lemma single_liftSum {k : ℕ} (σ : (TopCat.toSSet.obj B) _⦋k⦌)
    (e : p ⁻¹' {(initialVertex σ).as}) :
    hp.permutationLocalSystemSingle R _ e ≫ liftSum hp R σ =
      (TopCat.toSSet.obj E).ιChainComplex (liftSimplex hp σ e).val := by
  ext : 1
  -- Both sides are linear maps out of `R`, the left one `r ↦ linearCombination (single e r)`.
  exact LinearMap.ext_ring <|
    (congrArg (liftSum hp R σ).hom (hp.permutationLocalSystemSingle_hom_apply R _ e 1)).trans
      ((Finsupp.linearCombination_single R 1 e).trans (one_smul R _))

/-- The inverse component in degree `k` of the comparison. -/
private def singularChainComplexPermutationInvX (k : ℕ) :
    (twistedChainComplex (hp.permutationLocalSystem R)).X k ⟶
      ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of R R)).X k :=
  Cofan.IsColimit.desc (isColimitTwistedChainComplexXCofan (hp.permutationLocalSystem R) k)
    (liftSum hp R)

@[reassoc]
private lemma ιChainComplex_singularChainComplexPermutationHomX {k : ℕ}
    (τ : (TopCat.toSSet.obj E) _⦋k⦌) :
    (TopCat.toSSet.obj E).ιChainComplex τ ≫ singularChainComplexPermutationHomX hp R k =
      hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) k ((TopCat.toSSet.map p).app _ τ) :=
  Cofan.IsColimit.fac ((TopCat.toSSet.obj E).isColimitChainComplexXCofan _ k) _ τ

@[reassoc]
private lemma single_ιTwistedChainComplex_singularChainComplexPermutationInvX {k : ℕ}
    (σ : (TopCat.toSSet.obj B) _⦋k⦌) (e : p ⁻¹' {(initialVertex σ).as}) :
    hp.permutationLocalSystemSingle R _ e ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) k σ ≫
          singularChainComplexPermutationInvX hp R k =
      (TopCat.toSSet.obj E).ιChainComplex (liftSimplex hp σ e).val := by
  have h : ιTwistedChainComplex (hp.permutationLocalSystem R) k σ ≫
      singularChainComplexPermutationInvX hp R k = liftSum hp R σ :=
    Cofan.IsColimit.fac (isColimitTwistedChainComplexXCofan (hp.permutationLocalSystem R) k) _ σ
  rw [h, single_liftSum]

/-- The degreewise isomorphism underlying the comparison. -/
private def singularChainComplexPermutationIsoX (k : ℕ) :
    ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of R R)).X k ≅
      (twistedChainComplex (hp.permutationLocalSystem R)).X k where
  hom := singularChainComplexPermutationHomX hp R k
  inv := singularChainComplexPermutationInvX hp R k
  hom_inv_id := SSet.chainComplex_hom_ext fun τ ↦ by
    rw [ιChainComplex_singularChainComplexPermutationHomX_assoc,
      single_ιTwistedChainComplex_singularChainComplexPermutationInvX, liftSimplex_initialSheet]
    exact (Category.comp_id _).symm
  inv_hom_id := twistedChainComplex_hom_ext _ fun σ ↦ hp.permutationLocalSystem_hom_ext R fun e ↦ by
    rw [single_ιTwistedChainComplex_singularChainComplexPermutationInvX_assoc,
      ιChainComplex_singularChainComplexPermutationHomX, Category.comp_id]
    exact single_initialSheet_ιTwistedChainComplex hp R (liftSimplex hp σ e).property
      (simplexMap_liftSimplex hp σ e)

/-- **Singular chains of a covering space as twisted chains of the base**: the singular chain
complex of `E` with coefficients in `R` is isomorphic to the singular chain complex of `B` twisted
by the permutation local system of `p`. In degree `k`, a singular simplex `τ` of `E` corresponds to
the simplex `p ∘ τ` of `B` together with the sheet over its initial vertex through which `τ`
passes. -/
def singularChainComplexPermutationIso :
    (TopCat.toSSet.obj E).chainComplex (ModuleCat.of R R) ≅
      twistedChainComplex (hp.permutationLocalSystem R) :=
  HomologicalComplex.Hom.isoOfComponents (singularChainComplexPermutationIsoX hp R) <| by
    rintro _ k rfl
    refine SSet.chainComplex_hom_ext fun τ ↦ ?_
    -- Taking the faces of `τ` moves its initial sheet by monodromy inside `p ∘ τ`.
    simp only [singularChainComplexPermutationIsoX, SSet.ιChainComplex_d_assoc,
      SimplicialObject.δ, ιChainComplex_singularChainComplexPermutationHomX_assoc,
      ιChainComplex_singularChainComplexPermutationHomX, ιTwistedChainComplex_d,
      Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, single_initialSheet_map_vertexTransport]

/-- The comparison of singular chains of a covering space with twisted chains of the base sends
the summand of a simplex `τ` to the coefficients at the initial sheet of `τ` in the twisted summand
of `p ∘ τ`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_singularChainComplexPermutationIso_hom_f {k : ℕ}
    (τ : (TopCat.toSSet.obj E) _⦋k⦌) :
    (TopCat.toSSet.obj E).ιChainComplex τ ≫ (hp.singularChainComplexPermutationIso R).hom.f k =
      hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) k ((TopCat.toSSet.map p).app _ τ) :=
  ιChainComplex_singularChainComplexPermutationHomX hp R τ

/-- The inverse comparison of singular chains of a covering space with twisted chains of the base
sends the coefficients at the initial sheet of `τ` in the twisted summand of `p ∘ τ` to the summand
of `τ`. -/
@[reassoc (attr := simp)]
lemma single_ιTwistedChainComplex_singularChainComplexPermutationIso_inv_f {k : ℕ}
    (τ : (TopCat.toSSet.obj E) _⦋k⦌) :
    hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
        ιTwistedChainComplex (hp.permutationLocalSystem R) k ((TopCat.toSSet.map p).app _ τ) ≫
          (hp.singularChainComplexPermutationIso R).inv.f k =
      (TopCat.toSSet.obj E).ιChainComplex τ := by
  simp [← ιChainComplex_singularChainComplexPermutationIso_hom_f_assoc]

/-- **Projection as a coefficient map**: under the comparison of singular chains of `E` with
chains of `B` twisted by the permutation local system, `p_* : C(E; R) ⟶ C(B; R)` is induced by the
augmentation of the permutation local system. -/
theorem singularChainComplexPermutationIso_hom_comp_augmentation :
    (hp.singularChainComplexPermutationIso R).hom ≫
        twistedChainComplexCoefficientMap (hp.permutationLocalSystemAugmentation R) ≫
          (twistedChainComplexConstantIso B (ModuleCat.of R R)).hom =
      SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of R R) := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
  simp only [HomologicalComplex.comp_f,
    ιChainComplex_singularChainComplexPermutationIso_hom_f_assoc,
    ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc,
    hp.permutationLocalSystemSingle_augmentation_app_assoc]
  -- The fibre of the constant system is `R` only after unfolding `constantFunctor`, which `simp`
  -- does not do, so the two summand inclusions of `p ∘ τ` are identified explicitly.
  exact (Category.id_comp _).trans <|
    (ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f B _ k _).trans
      (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map p) (ModuleCat.of R R) τ).symm

/-- **The transfer as a coefficient map**: under the comparison of singular chains of `E` with
chains of `B` twisted by the permutation local system, the transfer `C(B; R) ⟶ C(E; R)` of a
covering with finite fibres is induced by the transfer of the permutation local system, which sends
`r` to the sum of all sheets with coefficient `r`. -/
theorem transfer_comp_singularChainComplexPermutationIso_inv (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) :
    (twistedChainComplexConstantIso B (ModuleCat.of R R)).inv ≫
        twistedChainComplexCoefficientMap (hp.permutationLocalSystemTransfer R hfin) ≫
          (hp.singularChainComplexPermutationIso R).inv =
      hp.singularTransfer hfin (ModuleCat.of R R) := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun k ↦ SSet.chainComplex_hom_ext fun σ ↦ ?_
  let := Fintype.ofFinite (p ⁻¹' {(initialVertex σ).as})
  have hconst : (TopCat.toSSet.obj B).ιChainComplex σ ≫
      (twistedChainComplexConstantIso B (ModuleCat.of R R)).inv.f k =
        ιTwistedChainComplex ((constantFunctor B).obj (ModuleCat.of R R)) k σ :=
    ι_twistedChainComplexConstantIso_inv_f B _ k σ
  have key : ιTwistedChainComplex ((constantFunctor B).obj (ModuleCat.of R R)) k σ ≫
      (twistedChainComplexCoefficientMap (hp.permutationLocalSystemTransfer R hfin)).f k ≫
        (hp.singularChainComplexPermutationIso R).inv.f k =
      ∑ τ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset,
        (TopCat.toSSet.obj E).ιChainComplex τ := by
    rw [ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc,
      hp.permutationLocalSystemTransfer_app R hfin]
    refine (Preadditive.sum_comp _ _ _).trans ?_
    -- The sheets over the initial vertex of `σ` correspond to the lifts of `σ`.
    refine Finset.sum_bij (fun e _ ↦ (liftSimplex hp σ e).val) (fun e _ ↦ ?_)
      (fun e₁ _ e₂ _ h ↦ ?_) (fun τ hτ ↦ ?_)
      fun e _ ↦ single_ιTwistedChainComplex_singularChainComplexPermutationInvX hp R σ e
    · exact (Set.Finite.mem_toFinset _).2 (liftSimplex hp σ e).property
    · exact (Equiv.injective _) (Subtype.ext h)
    · refine ⟨_, Finset.mem_univ _, congrArg Subtype.val
        (((hp.bijOn_simplexMap_apply σ _).equiv _).symm_apply_apply ⟨τ, ?_⟩)⟩
      exact (Set.Finite.mem_toFinset _).1 hτ
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιChainComplex_singularTransfer_f]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hconst).trans key)

/-- **Singular homology of a covering space as twisted homology of the base**: the singular
homology of `E` with coefficients in `R` is isomorphic to the singular homology of `B` with
coefficients in the permutation local system of `p`. -/
def singularHomologyPermutationIso (k : ℕ) :
    (TopCat.toSSet.obj E).homology (ModuleCat.of R R) k ≅
      twistedHomology (hp.permutationLocalSystem R) k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (hp.singularChainComplexPermutationIso R)

/-- The comparison of singular homology of a covering space with twisted homology of the base is
induced by the comparison of chain complexes. -/
lemma singularHomologyPermutationIso_hom (k : ℕ) :
    (hp.singularHomologyPermutationIso R k).hom =
      HomologicalComplex.homologyMap (hp.singularChainComplexPermutationIso R).hom k :=
  (rfl)

/-- The inverse comparison of singular homology of a covering space with twisted homology of the
base is induced by the inverse comparison of chain complexes. -/
lemma singularHomologyPermutationIso_inv (k : ℕ) :
    (hp.singularHomologyPermutationIso R k).inv =
      HomologicalComplex.homologyMap (hp.singularChainComplexPermutationIso R).inv k :=
  (rfl)

/-- **Projection as a coefficient map**, on homology: under the comparison of singular homology
of `E` with homology of `B` twisted by the permutation local system, `p_*` is induced by the
augmentation of the permutation local system. -/
theorem singularHomologyPermutationIso_hom_comp_augmentation (k : ℕ) :
    (hp.singularHomologyPermutationIso R k).hom ≫
        twistedHomologyCoefficientMap (hp.permutationLocalSystemAugmentation R) k ≫
          (twistedHomologyConstantIso B (ModuleCat.of R R) k).hom =
      SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) k := by
  have h := congrArg (HomologicalComplex.homologyMap · k)
    (hp.singularChainComplexPermutationIso_hom_comp_augmentation R)
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [singularHomologyPermutationIso_hom, twistedHomologyConstantIso_hom]
  exact h

/-- **The transfer as a coefficient map**, on homology: under the comparison of singular homology
of `E` with homology of `B` twisted by the permutation local system, the transfer of a covering
with finite fibres is induced by the transfer of the permutation local system. -/
theorem transfer_comp_singularHomologyPermutationIso_inv (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (k : ℕ) :
    (twistedHomologyConstantIso B (ModuleCat.of R R) k).inv ≫
        twistedHomologyCoefficientMap (hp.permutationLocalSystemTransfer R hfin) k ≫
          (hp.singularHomologyPermutationIso R k).inv =
      HomologicalComplex.homologyMap (hp.singularTransfer hfin (ModuleCat.of R R)) k := by
  have h := congrArg (HomologicalComplex.homologyMap · k)
    (hp.transfer_comp_singularChainComplexPermutationIso_inv R hfin)
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [singularHomologyPermutationIso_inv, twistedHomologyConstantIso_inv]
  exact h

section FiberMap

variable (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)

/-- **The map of chains induced by a map over the base, as a coefficient map**: under the
comparison of singular chains of `E` with chains of `B` twisted by the permutation local system,
`σ_* : C(E; R) ⟶ C(E; R)` is induced by the endomorphism moving the sheets by `σ`. -/
theorem chainComplexMap_comp_singularChainComplexPermutationIso_hom :
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom σ)) (ModuleCat.of R R) ≫
        (hp.singularChainComplexPermutationIso R).hom =
      (hp.singularChainComplexPermutationIso R).hom ≫
        twistedChainComplexCoefficientMap (hp.permutationLocalSystemFiberMap R σ hσ) := by
  have hσp : TopCat.ofHom σ ≫ p = p := TopCat.hom_ext (ContinuousMap.ext (congrFun hσ))
  refine HomologicalComplex.hom_ext _ _ fun k ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
  simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    ιChainComplex_singularChainComplexPermutationIso_hom_f,
    ιChainComplex_singularChainComplexPermutationIso_hom_f_assoc,
    ιTwistedChainComplex_twistedChainComplexCoefficientMap_f,
    permutationLocalSystemSingle_fiberMap_app_assoc]
  -- Moving `τ` by `σ` does not change `p ∘ τ`, and moves its initial sheet by `σ`.
  exact single_initialSheet_ιTwistedChainComplex hp R
    (by conv_rhs => rw [← hσp]
        rw [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply])
    ((DFunLike.congr_fun (TauCeti.TopCat.simplexMap_app _ τ) _).trans
      (Function.fiberMap_apply_coe σ hσ _ (initialSheet τ)).symm)

/-- **The map on homology induced by a map over the base, as a coefficient map**: under the
comparison of singular homology of `E` with homology of `B` twisted by the permutation local
system, `σ_*` is induced by the endomorphism moving the sheets by `σ`. -/
@[reassoc]
theorem homologyMap_comp_singularHomologyPermutationIso_hom (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom σ)) (ModuleCat.of R R) k ≫
        (hp.singularHomologyPermutationIso R k).hom =
      (hp.singularHomologyPermutationIso R k).hom ≫
        twistedHomologyCoefficientMap (hp.permutationLocalSystemFiberMap R σ hσ) k := by
  rw [singularHomologyPermutationIso_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp,
    chainComplexMap_comp_singularChainComplexPermutationIso_hom]

end FiberMap

section Section

variable (s : C(B, E)) (hs : ∀ b, s b ∈ p ⁻¹' {b})

/-- **The map of chains induced by a section, as a coefficient map**: under the comparison of
singular chains of `E` with chains of `B` twisted by the permutation local system,
`s_* : C(B; R) ⟶ C(E; R)` for a continuous section `s` of `p` is induced by the morphism from the
constant system sending `r` to `r • s x`. The simplex `s ∘ σ` lies over `σ` and passes through the
sheet `s x` over the initial vertex `x` of `σ`. -/
theorem chainComplexMap_comp_singularChainComplexPermutationIso_hom_of_section :
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom s)) (ModuleCat.of R R) ≫
        (hp.singularChainComplexPermutationIso R).hom =
      (twistedChainComplexConstantIso B (ModuleCat.of R R)).inv ≫
        twistedChainComplexCoefficientMap (hp.permutationLocalSystemSection R s hs) := by
  have hsp : TopCat.ofHom s ≫ p = 𝟙 B := TopCat.hom_ext (ContinuousMap.ext hs)
  refine HomologicalComplex.hom_ext _ _ fun k ↦ SSet.chainComplex_hom_ext fun σ ↦ ?_
  have hconst : (TopCat.toSSet.obj B).ιChainComplex σ ≫
      (twistedChainComplexConstantIso B (ModuleCat.of R R)).inv.f k =
        ιTwistedChainComplex ((constantFunctor B).obj (ModuleCat.of R R)) k σ :=
    ι_twistedChainComplexConstantIso_inv_f B _ k σ
  simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    ιChainComplex_singularChainComplexPermutationIso_hom_f]
  -- `s ∘ σ` lies over `σ`, and its initial sheet is the value of `s` at the initial vertex.
  refine (single_initialSheet_ιTwistedChainComplex hp R (σ := σ)
    (e := ⟨s (initialVertex σ).as, hs _⟩) ?_ rfl).trans ?_
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, hsp,
      CategoryTheory.Functor.map_id, NatTrans.id_app, ConcreteCategory.id_apply]
  rw [← permutationLocalSystemSection_app]
  -- The summand inclusion of the constant system is only definitionally the degree-`k` term of
  -- the singular chain complex, so `rw` cannot match the right-hand side; it is reassociated up
  -- to that identification.
  exact (ιTwistedChainComplex_twistedChainComplexCoefficientMap_f _ k σ).symm.trans
    ((congrArg (· ≫ _) hconst.symm).trans (Category.assoc _ _ _))

/-- **The map on homology induced by a section, as a coefficient map**: under the comparison of
singular homology of `E` with homology of `B` twisted by the permutation local system,
`s_* : H(B; R) ⟶ H(E; R)` for a continuous section `s` of `p` is induced by the morphism from the
constant system sending `r` to `r • s x`. -/
@[reassoc]
theorem homologyMap_comp_singularHomologyPermutationIso_hom_of_section (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom s)) (ModuleCat.of R R) k ≫
        (hp.singularHomologyPermutationIso R k).hom =
      (twistedHomologyConstantIso B (ModuleCat.of R R) k).inv ≫
        twistedHomologyCoefficientMap (hp.permutationLocalSystemSection R s hs) k := by
  have h := congrArg (HomologicalComplex.homologyMap · k)
    (hp.chainComplexMap_comp_singularChainComplexPermutationIso_hom_of_section R s hs)
  rw [HomologicalComplex.homologyMap_comp] at h
  rw [singularHomologyPermutationIso_hom, twistedHomologyConstantIso_inv]
  -- The constant comparison is only definitionally a map out of the singular chain complex, so
  -- its composite with the coefficient map is split by `homologyMap_comp` up to that identity.
  exact h.trans (HomologicalComplex.homologyMap_comp _ _ k)

/-- **The map on homology induced by a section, from the coefficient map**: the morphism from the
constant system sending `r` to `r • s x`, read on `E` through the comparison of singular homology
of `E` with homology of `B` twisted by the permutation local system, is
`s_* : H(B; R) ⟶ H(E; R)`. -/
theorem permutationLocalSystemSection_comp_singularHomologyPermutationIso_inv (k : ℕ) :
    (twistedHomologyConstantIso B (ModuleCat.of R R) k).inv ≫
        twistedHomologyCoefficientMap (hp.permutationLocalSystemSection R s hs) k ≫
          (hp.singularHomologyPermutationIso R k).inv =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom s)) (ModuleCat.of R R) k := by
  -- The constant comparison is only definitionally a map out of singular homology, so `rw`
  -- cannot match the composite; it is reassociated up to that identification.
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
    (hp.homologyMap_comp_singularHomologyPermutationIso_hom_of_section R s hs k).symm)

end Section

section Pair

variable (A : Set B)

/-- The comparison of singular chains of `E` with twisted chains of `B` carries the chains of
`p⁻¹ A` into the twisted chains of `A`: followed by the quotient onto the relative twisted chains
of `(B, A)`, it vanishes on the chains of `p⁻¹ A`. -/
private theorem chainComplexMap_comp_singularChainComplexPermutationIso_hom_comp_eq_zero :
    SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset (p ⁻¹' A)).map)
        (ModuleCat.of R R) ≫ (hp.singularChainComplexPermutationIso R).hom ≫
          (TopPair.ofSubset A).twistedChainComplexπ (hp.permutationLocalSystem R) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
  -- The simplex `p ∘ τ` of `B` takes its values in `A`, since `τ` takes its values in `p⁻¹ A`.
  have hτ : Set.range (simplexMap ((TopCat.toSSet.map p).app _
      ((TopCat.toSSet.map (TopPair.ofSubset (p ⁻¹' A)).map).app _ τ))) ⊆
        Set.range (TopPair.ofSubset A).map := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, (simplexMap τ z).property⟩, rfl⟩
  have h0 := (TopPair.ofSubset A).ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset
    (hp.permutationLocalSystem R) _ hτ
  -- The ambient space of the pair `(B, A)` is `B` only after unfolding, so the components of the
  -- composite are assembled by terms rather than by rewriting.
  exact (SSet.ι_chainComplexMap_f_assoc _ _ _ _ _ _).trans <|
    (ιChainComplex_singularChainComplexPermutationIso_hom_f_assoc hp R _ _).trans <|
      ((congrArg (_ ≫ ·) h0).trans comp_zero).trans comp_zero.symm

/-- The inverse comparison of twisted chains of `B` with singular chains of `E` sends the summand
of a simplex of `B` with values in `A` to chains of `p⁻¹ A`: followed by the quotient onto the
relative chains of `(E, p⁻¹ A)`, it vanishes on that summand. -/
private theorem ιTwistedChainComplex_singularChainComplexPermutationIso_inv_f_comp_eq_zero {k : ℕ}
    (σ : (TopCat.toSSet.obj B) _⦋k⦌) (hσ : Set.range (simplexMap σ) ⊆ A) :
    ιTwistedChainComplex (hp.permutationLocalSystem R) k σ ≫
        (hp.singularChainComplexPermutationIso R).inv.f k ≫
          ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R)).f k = 0 := by
  refine hp.permutationLocalSystem_hom_ext R fun e ↦ ?_
  -- The sheet `e` lifts `σ` to a simplex `τ` of `E`, which takes its values in `p⁻¹ A`.
  let τ := (liftSimplex hp σ e).val
  have hτ : (TopCat.toSSet.map p).app _ τ = σ := (liftSimplex hp σ e).property
  have hsub : Set.range (TopCat.toSSetObjEquiv E _ τ) ⊆
      Set.range (TopPair.ofSubset (p ⁻¹' A)).map := by
    rintro _ ⟨z, rfl⟩
    have h := congrArg (fun s ↦ simplexMap s ⟨z⟩) hτ
    simp only [simplexMap_app] at h
    exact ⟨⟨_, Set.mem_preimage.2 (h ▸ hσ ⟨_, rfl⟩)⟩, rfl⟩
  have h0 : (TopCat.toSSet.obj E).ιChainComplex τ ≫
      ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R)).f k = 0 :=
    (TopPair.ofSubset (p ⁻¹' A)).ιChainComplex_comp_singularChainComplexπ_eq_zero
      (ModuleCat.of R R) τ hsub
  have h1 : hp.permutationLocalSystemSingle R _ (initialSheet τ) ≫
      ιTwistedChainComplex (hp.permutationLocalSystem R) k ((TopCat.toSSet.map p).app _ τ) =
        hp.permutationLocalSystemSingle R _ e ≫
          ιTwistedChainComplex (hp.permutationLocalSystem R) k σ :=
    single_initialSheet_ιTwistedChainComplex hp R hτ (simplexMap_liftSimplex hp σ e)
  have h2 := single_ιTwistedChainComplex_singularChainComplexPermutationIso_inv_f_assoc hp R τ
    (((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R)).f k)
  rw [h0, ← Category.assoc, h1, Category.assoc] at h2
  exact h2.trans comp_zero.symm

/-- The inverse comparison of twisted chains of `B` with singular chains of `E` carries the twisted
chains of `A` into the chains of `p⁻¹ A`: followed by the quotient onto the relative chains of
`(E, p⁻¹ A)`, it vanishes on the twisted chains of `A`. -/
private theorem twistedChainComplexMap_comp_singularChainComplexPermutationIso_inv_comp_eq_zero :
    twistedChainComplexMap (TopPair.ofSubset A).map (hp.permutationLocalSystem R) ≫
        (hp.singularChainComplexPermutationIso R).inv ≫
          (TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ twistedChainComplex_hom_ext _ fun σ ↦ ?_
  have hσ : Set.range (simplexMap ((TopCat.toSSet.map (TopPair.ofSubset A).map).app _ σ)) ⊆ A :=
    by rintro _ ⟨z, rfl⟩; exact (simplexMap σ z).property
  exact (ιTwistedChainComplex_twistedChainComplexMap_f_assoc (TopPair.ofSubset A).map
    (hp.permutationLocalSystem R) k σ ((hp.singularChainComplexPermutationIso R).inv.f k ≫
      ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R)).f k)).trans <|
    (ιTwistedChainComplex_singularChainComplexPermutationIso_inv_f_comp_eq_zero hp R A _ hσ).trans
      -- The two zero maps start at the fibre of the pullback system at `σ` and at the fibre of the
      -- permutation system at the image vertex, which agree only definitionally.
      (by simp; rfl)

/-- The relative comparison of chains, as a map out of the cokernel presenting the relative singular
chains of `(E, p⁻¹ A)`. -/
private def singularPairChainComplexPermutationHom :
    (TopPair.ofSubset (p ⁻¹' A)).singularChainComplex (ModuleCat.of R R) ⟶
      (TopPair.ofSubset A).twistedChainComplex (hp.permutationLocalSystem R) :=
  Cofork.IsColimit.desc (TopPair.isColimitCokernelCoforkSingularChainComplex _ _)
    ((hp.singularChainComplexPermutationIso R).hom ≫
      (TopPair.ofSubset A).twistedChainComplexπ (hp.permutationLocalSystem R))
    ((chainComplexMap_comp_singularChainComplexPermutationIso_hom_comp_eq_zero hp R A).trans
      zero_comp.symm)

/-- The relative comparison of chains is induced by the absolute comparison. -/
private theorem singularChainComplexπ_comp_singularPairChainComplexPermutationHom :
    (TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R) ≫
        singularPairChainComplexPermutationHom hp R A =
      (hp.singularChainComplexPermutationIso R).hom ≫
        (TopPair.ofSubset A).twistedChainComplexπ (hp.permutationLocalSystem R) :=
  Cofork.IsColimit.π_desc' (TopPair.isColimitCokernelCoforkSingularChainComplex _
    (ModuleCat.of R R)) _ _

/-- **Relative singular chains of a covering space as relative twisted chains of its base**: for
a covering map `p : E ⟶ B` and a subset `A ⊆ B`, the relative singular chain complex of
`(E, p⁻¹ A)` with coefficients in `R` is isomorphic to the relative chain complex of `(B, A)`
twisted by the permutation local system of `p`. It is induced by the absolute comparison
`IsCoveringMap.singularChainComplexPermutationIso`. -/
def singularPairChainComplexPermutationIso :
    (TopPair.ofSubset (p ⁻¹' A)).singularChainComplex (ModuleCat.of R R) ≅
      (TopPair.ofSubset A).twistedChainComplex (hp.permutationLocalSystem R) where
  hom := singularPairChainComplexPermutationHom hp R A
  inv := (TopPair.ofSubset A).twistedChainComplexDesc _
    ((hp.singularChainComplexPermutationIso R).inv ≫
      (TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R))
    (twistedChainComplexMap_comp_singularChainComplexPermutationIso_inv_comp_eq_zero hp R A)
  -- The ambient space of the pair `(B, A)` is `B` only after unfolding, so the quotient maps and
  -- the absolute comparison are composed by terms rather than by rewriting.
  hom_inv_id := (cancel_epi ((TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ _)).1 <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _)
        (singularChainComplexπ_comp_singularPairChainComplexPermutationHom hp R A)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) ((TopPair.ofSubset A).twistedChainComplexπ_comp_twistedChainComplexDesc
            (hp.permutationLocalSystem R) _ _)).trans <|
            (Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm
  inv_hom_id := (cancel_epi ((TopPair.ofSubset A).twistedChainComplexπ _)).1 <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) ((TopPair.ofSubset A).twistedChainComplexπ_comp_twistedChainComplexDesc
        (hp.permutationLocalSystem R) _ _)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·)
            (singularChainComplexπ_comp_singularPairChainComplexPermutationHom hp R A)).trans <|
            (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm

/-- The relative comparison is induced by the absolute one: it commutes with the quotient maps
from absolute to relative chains. -/
@[reassoc (attr := simp)]
theorem singularChainComplexπ_comp_singularPairChainComplexPermutationIso_hom :
    (TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R) ≫
        (hp.singularPairChainComplexPermutationIso R A).hom =
      (hp.singularChainComplexPermutationIso R).hom ≫
        (TopPair.ofSubset A).twistedChainComplexπ (hp.permutationLocalSystem R) :=
  singularChainComplexπ_comp_singularPairChainComplexPermutationHom hp R A

/-- The inverse relative comparison is induced by the absolute one: it commutes with the quotient
maps from absolute to relative chains. -/
@[reassoc (attr := simp)]
theorem twistedChainComplexπ_comp_singularPairChainComplexPermutationIso_inv :
    (TopPair.ofSubset A).twistedChainComplexπ (hp.permutationLocalSystem R) ≫
        (hp.singularPairChainComplexPermutationIso R A).inv =
      (hp.singularChainComplexPermutationIso R).inv ≫
        (TopPair.ofSubset (p ⁻¹' A)).singularChainComplexπ (ModuleCat.of R R) :=
  (TopPair.ofSubset A).twistedChainComplexπ_comp_twistedChainComplexDesc _ _ _

/-- **The relative transfer as a coefficient map**: for a covering map with finite fibres, the
comparison of relative twisted chains with relative singular chains carries the transfer of the
permutation local system to the relative transfer. -/
theorem twistedChainComplexConstantIso_hom_comp_singularPairTransfer
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) :
    ((TopPair.ofSubset A).twistedChainComplexConstantIso (ModuleCat.of R R)).hom ≫
        hp.singularPairTransfer hfin A (ModuleCat.of R R) =
      (TopPair.ofSubset A).twistedChainComplexCoefficientMap
          (hp.permutationLocalSystemTransfer R hfin) ≫
        (hp.singularPairChainComplexPermutationIso R A).inv := by
  have htr : (TauCeti.LocalCoefficientSystem.twistedChainComplexConstantIso B
        (ModuleCat.of R R)).hom ≫ hp.singularTransfer hfin (ModuleCat.of R R) =
      TauCeti.LocalCoefficientSystem.twistedChainComplexCoefficientMap
          (hp.permutationLocalSystemTransfer R hfin) ≫
        (hp.singularChainComplexPermutationIso R).inv :=
    ((Iso.inv_comp_eq _).1
      (hp.transfer_comp_singularChainComplexPermutationIso_inv R hfin)).symm
  let P := TopPair.ofSubset A
  exact cube_lemma_of_epi (f00x := P.twistedChainComplexπ _)
    (h0xx := (P.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom _).symm)
    (h1xx := (hp.twistedChainComplexπ_comp_singularPairChainComplexPermutationIso_inv R A).symm)
    (hx0x := (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap _).symm)
    (hx1x := (singularChainComplexπ_comp_singularPairTransfer hp hfin A _).symm)
    (hxx0 := htr)

/-- **Relative projection as a coefficient map**: the comparison of relative twisted chains with
relative singular chains carries the augmentation of the permutation local system to `p_*`. -/
theorem singularPairChainComplexPermutationIso_inv_comp_singularChainComplexMap :
    (hp.singularPairChainComplexPermutationIso R A).inv ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A))
          (ModuleCat.of R R) =
      (TopPair.ofSubset A).twistedChainComplexCoefficientMap
          (hp.permutationLocalSystemAugmentation R) ≫
        ((TopPair.ofSubset A).twistedChainComplexConstantIso (ModuleCat.of R R)).hom := by
  have haug : (hp.singularChainComplexPermutationIso R).inv ≫
        SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of R R) =
      TauCeti.LocalCoefficientSystem.twistedChainComplexCoefficientMap
          (hp.permutationLocalSystemAugmentation R) ≫
        (TauCeti.LocalCoefficientSystem.twistedChainComplexConstantIso B
          (ModuleCat.of R R)).hom :=
    (Iso.inv_comp_eq _).2 (hp.singularChainComplexPermutationIso_hom_comp_augmentation R).symm
  let P := TopPair.ofSubset A
  exact cube_lemma_of_epi (f00x := P.twistedChainComplexπ _)
    (h0xx := (hp.twistedChainComplexπ_comp_singularPairChainComplexPermutationIso_inv R A).symm)
    (h1xx := (P.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom _).symm)
    (hx0x := (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap _).symm)
    (hx1x := TopPair.singularChainComplexπ_ofSubsetMap_naturality p (Set.mapsTo_preimage p A)
      (ModuleCat.of R R))
    (hxx0 := haug)

/-- **Relative singular homology of a covering space as relative twisted homology of its base**:
for a covering map `p : E ⟶ B` and a subset `A ⊆ B`, the relative singular homology of
`(E, p⁻¹ A)` with coefficients in `R` is isomorphic to the homology of `(B, A)` with coefficients
in the permutation local system of `p`. -/
def singularPairHomologyPermutationIso (k : ℕ) :
    (TopPair.ofSubset (p ⁻¹' A)).singularHomology (ModuleCat.of R R) k ≅
      (TopPair.ofSubset A).twistedHomology (hp.permutationLocalSystem R) k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (hp.singularPairChainComplexPermutationIso R A)

/-- The relative comparison of homology is induced by the relative comparison of chain complexes. -/
lemma singularPairHomologyPermutationIso_hom (k : ℕ) :
    (hp.singularPairHomologyPermutationIso R A k).hom =
      HomologicalComplex.homologyMap (hp.singularPairChainComplexPermutationIso R A).hom k :=
  (rfl)

/-- The inverse relative comparison of homology is induced by the inverse relative comparison of
chain complexes. -/
lemma singularPairHomologyPermutationIso_inv (k : ℕ) :
    (hp.singularPairHomologyPermutationIso R A k).inv =
      HomologicalComplex.homologyMap (hp.singularPairChainComplexPermutationIso R A).inv k :=
  (rfl)

/-- The relative comparison on homology commutes with the maps from absolute to relative
homology: under the absolute and relative comparisons, the map `H(E; R) ⟶ H(E, p⁻¹ A; R)` from
absolute to relative homology corresponds to the map `H(B; L) ⟶ H(B, A; L)` from absolute to
relative twisted homology, where `L` is the permutation local system `hp.permutationLocalSystem R`.
-/
@[reassoc (attr := simp)]
theorem singularHomologyπ_comp_singularPairHomologyPermutationIso_hom (k : ℕ) :
    (TopPair.ofSubset (p ⁻¹' A)).singularHomologyπ (ModuleCat.of R R) k ≫
        (hp.singularPairHomologyPermutationIso R A k).hom =
      (hp.singularHomologyPermutationIso R k).hom ≫
        (TopPair.ofSubset A).twistedHomologyπ (hp.permutationLocalSystem R) k := by
  rw [singularPairHomologyPermutationIso_hom, singularHomologyPermutationIso_hom]
  -- Both sides are maps induced on homology by composites of chain maps.
  exact (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · k)
      (hp.singularChainComplexπ_comp_singularPairChainComplexPermutationIso_hom R A)).trans
        (HomologicalComplex.homologyMap_comp _ _ k))

/-- The inverse relative comparison on homology commutes with the maps from absolute to relative
homology: under the inverse absolute and relative comparisons, the map `H(B; L) ⟶ H(B, A; L)` from
absolute to relative twisted homology corresponds to the map `H(E; R) ⟶ H(E, p⁻¹ A; R)` from
absolute to relative homology, where `L` is the permutation local system
`hp.permutationLocalSystem R`. -/
@[reassoc (attr := simp)]
theorem twistedHomologyπ_comp_singularPairHomologyPermutationIso_inv (k : ℕ) :
    (TopPair.ofSubset A).twistedHomologyπ (hp.permutationLocalSystem R) k ≫
        (hp.singularPairHomologyPermutationIso R A k).inv =
      (hp.singularHomologyPermutationIso R k).inv ≫
        (TopPair.ofSubset (p ⁻¹' A)).singularHomologyπ (ModuleCat.of R R) k := by
  rw [singularPairHomologyPermutationIso_inv, singularHomologyPermutationIso_inv]
  -- Both sides are maps induced on homology by composites of chain maps.
  exact (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · k)
      (hp.twistedChainComplexπ_comp_singularPairChainComplexPermutationIso_inv R A)).trans
        (HomologicalComplex.homologyMap_comp _ _ k))

end Pair

end IsCoveringMap
