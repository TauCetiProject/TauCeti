/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.Neg
public import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Dual
public import TauCeti.Algebra.Homology.UniversalCoefficient.Basic

/-!
# The universal coefficient sequence for the dual of a cochain complex

Let `K` be a cochain complex of modules over a commutative ring `R`, indexed by an additive
commutative group `α` with a chosen `1`, such as `ZMod 8` or `ℤ`, and let `K^∨` be its dual
chain complex (`HomologicalComplex.dual`), with `(K^∨)ᵢ = Hom(Kⁱ, R)` and the transposed
differential, without signs. A cycle of `K^∨` in degree `i` is a linear form on `Kⁱ` vanishing on
the coboundaries, so it restricts to a linear form on `Hⁱ(K)`. This defines the **Kronecker map**

`CochainComplex.dualKronecker : Hᵢ(K^∨) →ₗ[R] Hom(Hⁱ(K), R)`,

computed on classes by `CochainComplex.dualKronecker_homologyπ_homologyπ`. If the cocycles of `K`
in degree `i + 1` are projective and split off, there is a map
`CochainComplex.extToDualHomology : Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)` such that

`0 ⟶ Ext¹(Hⁱ⁺¹(K), R) ⟶ Hᵢ(K^∨) ⟶ Hom(Hⁱ(K), R)`

is exact (`CochainComplex.extToDualHomology_injective`,
`CochainComplex.exact_extToDualHomology_dualKronecker`), and the Kronecker map is surjective when
the cocycles in degree `i` split off as well (`CochainComplex.dualKronecker_surjective`). Over a
principal ideal domain such as `ℤ` these hypotheses hold for every complex of projective modules,
by instances (`HomologicalComplex.free_cycles_of_isPrincipalIdealRing`,
`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`). So the homology of the dual
complex is the dual of the cohomology only up to the `Ext` term, which carries the torsion of the
next cohomology group: dualizing a complex and taking homology do not commute over `ℤ`.

The sequence is the universal coefficient sequence of
`TauCeti.Algebra.Homology.UniversalCoefficient.Basic`, transported along a reindexing. Negating
the indices (`ComplexShape.embeddingDownUpNeg`) turns `K` into the chain complex `X` with
`Xₙ = K⁻ⁿ`, whose homology in degree `-i` is `Hⁱ(K)`; the cochain complex `Hom(X, R)` is the
restriction of `K^∨` along the same negation, so its cohomology in degree `-i` is `Hᵢ(K^∨)`. The
grading group is arbitrary, so cyclically graded complexes are included.

## Main definitions and results

* `CochainComplex.dualKronecker`: the map `Hᵢ(K^∨) →ₗ[R] Hom(Hⁱ(K), R)`, with
  `CochainComplex.dualKronecker_homologyπ_homologyπ` and
  `CochainComplex.dualKronecker_moduleCatKerHomologyClass`.
* `CochainComplex.extToDualHomology`: the map `Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)`.
* `CochainComplex.extToDualHomology_injective`,
  `CochainComplex.exact_extToDualHomology_dualKronecker`,
  `CochainComplex.dualKronecker_surjective`: the universal coefficient sequence.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 3.6.5.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian

universe w u

namespace CochainComplex

variable {R : Type u} [CommRing R] {α : Type*} [AddCommGroup α] [One α]
  (K : CochainComplex (ModuleCat.{u} R) α)

/-! ### Reindexing by negation -/

/-- The chain complex `X` with `Xₙ = K⁻ⁿ`. -/
private abbrev negChain : ChainComplex (ModuleCat.{u} R) α :=
  K.restriction (ComplexShape.embeddingDownUpNeg α)

/-- The cochain complex `Hom(X, R)` is the restriction of `K^∨` along negation of the indices:
both have `Hom(K⁻ⁿ, R)` in degree `n`, with differential the precomposition with that of `K`. -/
private def linearYonedaObjNegChainIso :
    (negChain K).linearYonedaObj R (ModuleCat.of R R) ≅
      K.dual.restriction (ComplexShape.embeddingDownUpNeg α).op :=
  Hom.isoOfComponents (fun _ ↦ (ModuleCat.homLinearEquiv (S := R)).toModuleIso)
    fun _ _ _ ↦ by ext; rfl

private lemma prev_neg {n i : α} (h : -n = i) :
    (ComplexShape.up α).prev i =
      (ComplexShape.embeddingDownUpNeg α).f ((ComplexShape.down α).prev n) := by
  subst h
  exact (ComplexShape.embeddingDownUpNeg α).prev_f_of_surjective
    (ComplexShape.embeddingDownUpNeg_f_surjective α) n

private lemma next_neg {n i : α} (h : -n = i) :
    (ComplexShape.up α).next i =
      (ComplexShape.embeddingDownUpNeg α).f ((ComplexShape.down α).next n) := by
  subst h
  exact (ComplexShape.embeddingDownUpNeg α).next_f_of_surjective
    (ComplexShape.embeddingDownUpNeg_f_surjective α) n

private lemma prev_neg_op {n i : α} (h : -n = i) :
    (ComplexShape.down α).prev i =
      (ComplexShape.embeddingDownUpNeg α).op.f ((ComplexShape.up α).prev n) := by
  subst h
  exact (ComplexShape.embeddingDownUpNeg α).op.prev_f_of_surjective
    (ComplexShape.embeddingDownUpNeg_f_surjective α) n

private lemma next_neg_op {n i : α} (h : -n = i) :
    (ComplexShape.down α).next i =
      (ComplexShape.embeddingDownUpNeg α).op.f ((ComplexShape.up α).next n) := by
  subst h
  exact (ComplexShape.embeddingDownUpNeg α).op.next_f_of_surjective
    (ComplexShape.embeddingDownUpNeg_f_surjective α) n

/-- `Hₙ(X) ≅ Hⁱ(K)` for `-n = i`. -/
private def negChainHomologyIso (n i : α) (h : -n = i) : (negChain K).homology n ≅ K.homology i :=
  K.restrictionHomologyIso _ _ n _ rfl rfl rfl h rfl (prev_neg h) (next_neg h)

/-- `Hⁿ(Hom(X, R)) ≅ Hᵢ(K^∨)` for `-n = i`. -/
private def linearYonedaObjNegChainHomologyIso (n i : α) (h : -n = i) :
    ((negChain K).linearYonedaObj R (ModuleCat.of R R)).homology n ≅ K.dual.homology i :=
  (homologyFunctor _ _ n).mapIso (linearYonedaObjNegChainIso K) ≪≫
    K.dual.restrictionHomologyIso _ _ n _ rfl rfl rfl h rfl (prev_neg_op h) (next_neg_op h)

variable (R) in
/-- The Kronecker map of `X`, transported to `K`, with the degrees of `X` and of `K` presented
separately so that they can be identified by `subst`. -/
private def dualKroneckerAux (n i : α) (h : -n = i) :
    K.dual.homology i →ₗ[R] Module.Dual R (K.homology i) :=
  (negChainHomologyIso K n i h).toLinearEquiv.symm.dualMap.toLinearMap ∘ₗ
    (ModuleCat.homLinearEquiv (S := R)).toLinearMap ∘ₗ
    TauCeti.ChainComplex.kronecker R (negChain K) (ModuleCat.of R R) n ∘ₗ
    (linearYonedaObjNegChainHomologyIso K n i h).toLinearEquiv.symm.toLinearMap

/-! ### The Kronecker map -/

private lemma negChainHomologyIso_inv_homologyπ (n : α) (z : K.cycles (-n)) :
    (negChainHomologyIso K n (-n) rfl).inv (K.homologyπ (-n) z) =
      (negChain K).homologyπ n
        ((K.restrictionCyclesIso _ n _ rfl rfl rfl (next_neg rfl)).inv z) :=
  ConcreteCategory.congr_hom (homologyπ_restrictionHomologyIso_inv K _ _ n _ rfl rfl rfl rfl rfl
    (prev_neg rfl) (next_neg rfl)) z

private lemma linearYonedaObjNegChainHomologyIso_inv_homologyπ (n : α) (f : K.dual.cycles (-n)) :
    (linearYonedaObjNegChainHomologyIso K n (-n) rfl).inv (K.dual.homologyπ (-n) f) =
      ((negChain K).linearYonedaObj R (ModuleCat.of R R)).homologyπ n
        (cyclesMap (linearYonedaObjNegChainIso K).inv n
          ((K.dual.restrictionCyclesIso _ n _ rfl rfl rfl (next_neg_op rfl)).inv f)) := by
  have key : K.dual.homologyπ (-n) ≫ (linearYonedaObjNegChainHomologyIso K n (-n) rfl).inv =
      (K.dual.restrictionCyclesIso _ n _ rfl rfl rfl (next_neg_op rfl)).inv ≫
        cyclesMap (linearYonedaObjNegChainIso K).inv n ≫ homologyπ _ n := by
    simp only [linearYonedaObjNegChainHomologyIso, Iso.trans_inv, Functor.mapIso_inv,
      homologyFunctor_map]
    -- `erw`: the index `(embeddingDownUpNeg α).op.f n` is `-n` only after unfolding `op`
    erw [homologyπ_restrictionHomologyIso_inv_assoc K.dual _ _ n _ rfl rfl rfl rfl rfl
      (prev_neg_op rfl) (next_neg_op rfl)]
    rw [homologyπ_naturality]
  exact ConcreteCategory.congr_hom key f

private lemma dualKroneckerAux_homologyπ_homologyπ (n i : α) (h : -n = i) (f : K.dual.cycles i)
    (z : K.cycles i) :
    dualKroneckerAux R K n i h (K.dual.homologyπ i f) (K.homologyπ i z) =
      K.dual.iCycles i f (K.iCycles i z) := by
  subst h
  simp only [dualKroneckerAux, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.dualMap_apply, Iso.toLinearEquiv_symm,
    Iso.toLinearEquiv_apply, Iso.symm_hom]
  rw [negChainHomologyIso_inv_homologyπ, linearYonedaObjNegChainHomologyIso_inv_homologyπ,
    ModuleCat.homLinearEquiv_apply]
  -- `erw`: `ModuleCat.Hom.hom` against the `ConcreteCategory.hom` of the lemma
  erw [TauCeti.ChainComplex.kronecker_homologyπ_homologyπ]
  rw [moduleCat_iCycles_cyclesMap_apply]
  have e3 :
      (negChain K).iCycles n ((K.restrictionCyclesIso _ n _ rfl rfl rfl (next_neg rfl)).inv z) =
        K.iCycles (-n) z :=
    ConcreteCategory.congr_hom
      (K.restrictionCyclesIso_inv_iCycles _ n _ rfl rfl rfl (next_neg rfl)) z
  have e4 : (K.dual.restriction (ComplexShape.embeddingDownUpNeg α).op).iCycles n
      ((K.dual.restrictionCyclesIso _ n _ rfl rfl rfl (next_neg_op rfl)).inv f) =
      K.dual.iCycles (-n) f :=
    ConcreteCategory.congr_hom
      (K.dual.restrictionCyclesIso_inv_iCycles _ n _ rfl rfl rfl (next_neg_op rfl)) f
  rw [e3, e4]
  -- the component of `linearYonedaObjNegChainIso.inv` is `ModuleCat.homLinearEquiv.symm`
  rfl

/-- **The Kronecker map of the dual complex** `Hᵢ(K^∨) →ₗ[R] Hom(Hⁱ(K), R)`: the class of a cycle
of `K^∨`, a linear form on `Kⁱ` vanishing on the coboundaries, goes to the linear form it induces
on `Hⁱ(K)` (`CochainComplex.dualKronecker_homologyπ_homologyπ`). -/
def dualKronecker (i : α) : K.dual.homology i →ₗ[R] Module.Dual R (K.homology i) :=
  dualKroneckerAux R K (-i) i (neg_neg i)

/-- **The Kronecker map of the dual complex on classes**: the class of a cycle `f` of `K^∨`,
evaluated on the class of a cocycle `z` of `K`, is `f z`. -/
@[simp]
lemma dualKronecker_homologyπ_homologyπ (i : α) (f : K.dual.cycles i) (z : K.cycles i) :
    K.dualKronecker i (K.dual.homologyπ i f) (K.homologyπ i z) =
      K.dual.iCycles i f (K.iCycles i z) :=
  dualKroneckerAux_homologyπ_homologyπ K (-i) i (neg_neg i) f z

/-- **The Kronecker map of the dual complex on kernel classes**: for a linear form `f` on `Kⁱ`
vanishing on the coboundaries and an element `z` of `Kⁱ` killed by the differential, the class of
`f` evaluated on the class of `z` is `f z`. Not `@[simp]`: `simp` unfolds the differential of
the abbreviation `HomologicalComplex.dual` in the type of `f`. -/
lemma dualKronecker_moduleCatKerHomologyClass {i i' i'' : α}
    (h' : (ComplexShape.down α).next i = i') (h'' : (ComplexShape.up α).next i = i'')
    (f : LinearMap.ker (K.dual.d i i').hom) (z : LinearMap.ker (K.d i i'').hom) :
    K.dualKronecker i (K.dual.moduleCatKerHomologyClass h' f) (K.moduleCatKerHomologyClass h'' z) =
      (f : Module.Dual R (K.X i)) z := by
  rw [moduleCatKerHomologyClass_apply, moduleCatKerHomologyClass_apply,
    dualKronecker_homologyπ_homologyπ, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]

/-! ### The universal coefficient sequence -/

private lemma projective_negChain_cycles {n i : α} (h : -n = i) [Projective (K.cycles i)] :
    Projective ((negChain K).cycles n) :=
  Projective.of_iso (K.restrictionCyclesIso _ n _ rfl h rfl (next_neg h)).symm inferInstance

private lemma isSplitMono_negChain_iCycles {n i : α} (h : -n = i) [IsSplitMono (K.iCycles i)] :
    IsSplitMono ((negChain K).iCycles n) := by
  have e := K.restrictionCyclesIso_inv_iCycles _ n _ rfl h rfl (next_neg h)
  rw [Iso.inv_comp_eq] at e
  rw [show (negChain K).iCycles n = _ from e]
  infer_instance

/-- The Kronecker map of the dual complex is surjective when the cocycles of `K` in degree `i`
split off. -/
theorem dualKronecker_surjective (i : α) [IsSplitMono (K.iCycles i)] :
    Function.Surjective (K.dualKronecker i) := by
  have := isSplitMono_negChain_iCycles K (neg_neg i)
  exact (negChainHomologyIso K (-i) i _).toLinearEquiv.symm.dualMap.surjective.comp
    ((ModuleCat.homLinearEquiv (S := R)).surjective.comp
    ((TauCeti.ChainComplex.kronecker_surjective_of_isSplitMono (k := R) (Y := ModuleCat.of R R)
      (-i)).comp (linearYonedaObjNegChainHomologyIso K (-i) i _).toLinearEquiv.symm.surjective))

variable [HasExt.{w} (ModuleCat.{u} R)]

/-- **The `Ext` term of the universal coefficient sequence of the dual complex**: the map
`Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)`, defined when the cocycles of `K` in degree `i + 1` are
projective and split off. It is injective (`CochainComplex.extToDualHomology_injective`) with
image the kernel of the Kronecker map (`CochainComplex.exact_extToDualHomology_dualKronecker`).
It is the map `TauCeti.ChainComplex.extToHomology` of the chain complex with `K⁻ⁿ` in degree `n`,
transported to `K`. -/
def extToDualHomology (i : α) [Projective (K.cycles (i + 1))] [IsSplitMono (K.iCycles (i + 1))] :
    Ext.{w} (K.homology (i + 1)) (ModuleCat.of R R) 1 →ₗ[R] K.dual.homology i :=
  have := projective_negChain_cycles K (neg_neg (i + 1))
  have := isSplitMono_negChain_iCycles K (neg_neg (i + 1))
  (linearYonedaObjNegChainHomologyIso K (-i) i (neg_neg i)).toLinearEquiv.toLinearMap ∘ₗ
    TauCeti.ChainComplex.extToHomology.{w} R (negChain K) (ModuleCat.of R R) (-i) (-(i + 1)) ∘ₗ
    (TauCeti.extLinearEquivOfIso R (negChainHomologyIso K (-(i + 1)) (i + 1) (neg_neg _)).symm
      (Iso.refl _) 1).toLinearMap

private lemma neg_add_one_add_one (i : α) : -(i + 1) + 1 = -i := by abel

/-- **Injectivity in the universal coefficient sequence of the dual complex**: the map
`Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)` is injective. -/
theorem extToDualHomology_injective (i : α) [Projective (K.cycles (i + 1))]
    [IsSplitMono (K.iCycles (i + 1))] : Function.Injective (K.extToDualHomology.{w} i) := by
  have := projective_negChain_cycles K (neg_neg (i + 1))
  have := isSplitMono_negChain_iCycles K (neg_neg (i + 1))
  exact (linearYonedaObjNegChainHomologyIso K (-i) i _).toLinearEquiv.injective.comp
    ((TauCeti.ChainComplex.extToHomology_injective (neg_add_one_add_one i)).comp
      (TauCeti.extLinearEquivOfIso R (negChainHomologyIso K (-(i + 1)) (i + 1) (neg_neg _)).symm
        (Iso.refl _) 1).injective)

/-- **Exactness in the middle of the universal coefficient sequence of the dual complex**: a class
of `Hᵢ(K^∨)` induces the zero form on `Hⁱ(K)` exactly when it comes from `Ext¹(Hⁱ⁺¹(K), R)`. -/
theorem exact_extToDualHomology_dualKronecker (i : α) [Projective (K.cycles (i + 1))]
    [IsSplitMono (K.iCycles (i + 1))] :
    Function.Exact (K.extToDualHomology.{w} i) (K.dualKronecker i) := by
  have := projective_negChain_cycles K (neg_neg (i + 1))
  have := isSplitMono_negChain_iCycles K (neg_neg (i + 1))
  have hex := TauCeti.ChainComplex.exact_extToHomology_kronecker.{w} (k := R)
    (X := negChain K) (Y := ModuleCat.of R R) (neg_add_one_add_one i)
  -- both maps are those of the chain complex `X` with `Xₙ = K⁻ⁿ`, composed with the
  -- isomorphism `B : Hᵢ(K^∨) ≅ H⁻ⁱ(Hom(X, R))` and its inverse, by their definitions
  set B := (linearYonedaObjNegChainHomologyIso K (-i) i (neg_neg i)).toLinearEquiv
  set A := (negChainHomologyIso K (-i) i (neg_neg i)).toLinearEquiv.symm.dualMap.toLinearMap ∘ₗ
    (ModuleCat.homLinearEquiv (M := (negChain K).homology (-i)) (N := ModuleCat.of R R)
      (S := R)).toLinearMap
  have hA : Function.Injective A :=
    (negChainHomologyIso K (-i) i _).toLinearEquiv.symm.dualMap.injective.comp
      (ModuleCat.homLinearEquiv (S := R)).injective
  have hK : K.dualKronecker i =
      (A ∘ₗ TauCeti.ChainComplex.kronecker R (negChain K) (ModuleCat.of R R) (-i)) ∘ₗ
        B.symm.toLinearMap :=
    rfl
  rw [hK, extToDualHomology, LinearEquiv.conj_exact_iff_exact, hA.comp_exact_iff_exact,
    LinearEquiv.precomp_exact_iff_exact]
  exact hex

end CochainComplex
