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
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# The universal coefficient sequence for the dual of a cochain complex

Let `K` be a homological complex of modules over a commutative ring `R`, of any shape, and let
`K^∨` be its dual complex (`HomologicalComplex.dual`), of the opposite shape, with
`(K^∨)ᵢ = Hom(Kᵢ, R)` and the transposed differential, without signs. A cycle of `K^∨` in degree
`i` is a linear form on `Kᵢ` vanishing on the boundaries of `K`, so it restricts to a linear form
on the homology of `K` in degree `i`. This defines the **Kronecker map**

`HomologicalComplex.dualKronecker : Hᵢ(K^∨) →ₗ[R] Hom(Hᵢ(K), R)`,

computed on classes by `HomologicalComplex.dualKronecker_homologyπ_homologyπ`, and surjective when
the cycles of `K` in degree `i` split off (`HomologicalComplex.dualKronecker_surjective`).

Now let `K` be a cochain complex indexed by an additive commutative group `α` with a chosen `1`,
such as `ZMod 8` or `ℤ`, so that `K^∨` is a chain complex. If the cocycles of `K` in degree
`i + 1` are projective and split off, there is a map
`CochainComplex.extToDualHomology : Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)`, computed on extension classes
by `CochainComplex.extToDualHomology_extClass_comp_mk₀`, such that

`0 ⟶ Ext¹(Hⁱ⁺¹(K), R) ⟶ Hᵢ(K^∨) ⟶ Hom(Hⁱ(K), R)`

is exact (`CochainComplex.extToDualHomology_injective`,
`CochainComplex.exact_extToDualHomology_dualKronecker`), and the Kronecker map is surjective when
the cocycles in degree `i` split off as well. Over a principal ideal domain such as `ℤ` these
hypotheses hold for every complex of projective modules, by instances
(`HomologicalComplex.free_cycles_of_isPrincipalIdealRing`,
`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`). So the homology of the dual
complex is the dual of the cohomology only up to the `Ext` term, which carries the torsion of the
next cohomology group: dualizing a complex and taking homology do not commute over `ℤ`.

The sequence is the universal coefficient sequence of
`TauCeti.Algebra.Homology.UniversalCoefficient.Basic`, transported along a reindexing. Negating
the indices (`ComplexShape.embeddingDownUpNeg`) turns `K` into the chain complex `X` with
`Xₙ = K⁻ⁿ`, whose homology in degree `-i` is `Hⁱ(K)`
(`HomologicalComplex.restrictionHomologyIsoOfSurjective`); the cochain complex `Hom(X, R)` is the
restriction of `K^∨` along the same negation, so its cohomology in degree `-i` is `Hᵢ(K^∨)`. The
Kronecker map of `X` is identified with `HomologicalComplex.dualKronecker` through their values on
classes. The grading group is arbitrary, so cyclically graded complexes are included.

## Main definitions and results

* `HomologicalComplex.dualKronecker`: the map `Hᵢ(K^∨) →ₗ[R] Hom(Hᵢ(K), R)`, with
  `HomologicalComplex.dualKronecker_homologyπ_homologyπ`,
  `HomologicalComplex.dualKronecker_moduleCatKerHomologyClass` and
  `HomologicalComplex.dualKronecker_surjective`.
* `CochainComplex.extToDualHomology`: the map `Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)`, with
  `CochainComplex.extToDualHomology_extClass_comp_mk₀`.
* `CochainComplex.extToDualHomology_injective`,
  `CochainComplex.exact_extToDualHomology_dualKronecker`: the universal coefficient sequence.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 3.6.5.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian

universe w u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

/-! ### The Kronecker map -/

/-- **The Kronecker map of the dual complex** `Hᵢ(K^∨) →ₗ[R] Hom(Hⁱ(K), R)`: the class of a cycle
of `K^∨`, a linear form on `Kⁱ` vanishing on the boundaries of `K`, goes to the linear form it
induces on `Hⁱ(K)` (`HomologicalComplex.dualKronecker_homologyπ_homologyπ`). It is the evaluation
pairing of the cycles of `K^∨` with those of `K`, which vanishes on the boundaries on either side,
descended to homology. -/
def dualKronecker (i : ι) : K.dual.homology i →ₗ[R] Module.Dual R (K.homology i) :=
  LinearMap.liftOfSurjective₂ (K.dual.homologyπ i).hom (K.dual.moduleCat_homologyπ_surjective i)
    (K.homologyπ i).hom (K.moduleCat_homologyπ_surjective i)
    ((K.iCycles i).hom.dualMap ∘ₗ (K.dual.iCycles i).hom)
    (fun f hf ↦ by
      obtain ⟨g, rfl⟩ := (K.dual.moduleCat_homologyπ_eq_zero_iff rfl f).1 hf
      refine LinearMap.ext fun z ↦ ?_
      -- the boundary `g ∘ d` of `K^∨` vanishes on the cycle `z` of `K`
      rw [LinearMap.comp_apply, LinearMap.dualMap_apply, moduleCat_iCycles_toCycles_apply,
        dual_d_apply, moduleCat_d_iCycles_apply, map_zero, LinearMap.zero_apply])
    (fun z hz ↦ by
      obtain ⟨y, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff rfl z).1 hz
      refine LinearMap.ext fun f ↦ ?_
      -- the cycle `f` of `K^∨` vanishes on the boundary `d y` of `K`
      rw [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.dualMap_apply,
        moduleCat_iCycles_toCycles_apply, ← dual_d_apply, moduleCat_d_iCycles_apply,
        LinearMap.zero_apply, LinearMap.zero_apply])

/-- **The Kronecker map of the dual complex on classes**: the class of a cycle `f` of `K^∨`,
evaluated on the class of a cycle `z` of `K`, is `f z`. -/
@[simp]
lemma dualKronecker_homologyπ_homologyπ (i : ι) (f : K.dual.cycles i) (z : K.cycles i) :
    K.dualKronecker i (K.dual.homologyπ i f) (K.homologyπ i z) =
      K.dual.iCycles i f (K.iCycles i z) :=
  LinearMap.liftOfSurjective₂_apply ..

/-- **The Kronecker map of the dual complex on kernel classes**: for a linear form `f` on `Kⁱ`
vanishing on the boundaries and an element `z` of `Kⁱ` killed by the differential, the class of
`f` evaluated on the class of `z` is `f z`. Not `@[simp]`: `simp` unfolds the differential of
the abbreviation `HomologicalComplex.dual` in the type of `f`. -/
lemma dualKronecker_moduleCatKerHomologyClass {i i' i'' : ι} (h' : c.symm.next i = i')
    (h'' : c.next i = i'') (f : LinearMap.ker (K.dual.d i i').hom)
    (z : LinearMap.ker (K.d i i'').hom) :
    K.dualKronecker i (K.dual.moduleCatKerHomologyClass h' f) (K.moduleCatKerHomologyClass h'' z) =
      (f : Module.Dual R (K.X i)) z := by
  rw [moduleCatKerHomologyClass_apply, moduleCatKerHomologyClass_apply,
    dualKronecker_homologyπ_homologyπ, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]

/-- The Kronecker map of the dual complex is surjective when the cycles of `K` in degree `i` split
off: a form `φ` on `Hⁱ(K)` is induced by the cycle `φ ∘ π ∘ r` of `K^∨`, for `π` the projection of
the cycles onto homology and `r` a retraction of their inclusion. -/
theorem dualKronecker_surjective (i : ι) [IsSplitMono (K.iCycles i)] :
    Function.Surjective (K.dualKronecker i) := by
  intro φ
  have hr (z : K.cycles i) : retraction (K.iCycles i) (K.iCycles i z) = z :=
    ConcreteCategory.congr_hom (IsSplitMono.id (K.iCycles i)) z
  let g : Module.Dual R (K.X i) := φ ∘ₗ (K.homologyπ i).hom ∘ₗ (retraction (K.iCycles i)).hom
  have hg : (K.dual.d i (c.symm.next i)).hom g = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    -- `g` vanishes on the boundary `d x = iCycles (toCycles x)`
    rw [dual_d_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    rw [← moduleCat_iCycles_toCycles_apply, hr, ← ModuleCat.comp_apply, toCycles_comp_homologyπ]
    exact map_zero φ
  refine ⟨K.dual.homologyπ i (K.dual.moduleCatCyclesMk g _ rfl hg),
    moduleCat_linearMap_ext_homologyπ fun z ↦ ?_⟩
  rw [dualKronecker_homologyπ_homologyπ, iCycles_moduleCatCyclesMk, LinearMap.comp_apply,
    LinearMap.comp_apply, hr]

end HomologicalComplex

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

/-- `Hₙ(X) ≅ Hⁱ(K)` for `-n = i`. -/
private abbrev negChainHomologyIso (n i : α) (h : -n = i) :
    (negChain K).homology n ≅ K.homology i :=
  K.restrictionHomologyIsoOfSurjective _ (ComplexShape.embeddingDownUpNeg_f_surjective α) n i h

/-- `Zₙ(X) ≅ Zⁱ(K)` for `-n = i`. -/
private abbrev negChainCyclesIso (n i : α) (h : -n = i) : (negChain K).cycles n ≅ K.cycles i :=
  K.restrictionCyclesIsoOfSurjective _ (ComplexShape.embeddingDownUpNeg_f_surjective α) n i h

/-- The cycles of the restriction of `K^∨` along negation in degree `n` are `Zᵢ(K^∨)`, `-n = i`. -/
private abbrev dualNegCyclesIso (n i : α) (h : -n = i) :
    (K.dual.restriction (ComplexShape.embeddingDownUpNeg α).op).cycles n ≅ K.dual.cycles i :=
  K.dual.restrictionCyclesIsoOfSurjective (ComplexShape.embeddingDownUpNeg α).op
    (ComplexShape.embeddingDownUpNeg_f_surjective α) n i h

/-- `Hⁿ(Hom(X, R)) ≅ Hᵢ(K^∨)` for `-n = i`. -/
private def linearYonedaObjNegChainHomologyIso (n i : α) (h : -n = i) :
    ((negChain K).linearYonedaObj R (ModuleCat.of R R)).homology n ≅ K.dual.homology i :=
  (homologyFunctor _ _ n).mapIso (linearYonedaObjNegChainIso K) ≪≫
    K.dual.restrictionHomologyIsoOfSurjective (ComplexShape.embeddingDownUpNeg α).op
      (ComplexShape.embeddingDownUpNeg_f_surjective α) n i h

/-- The cycle of `Hom(X, R)` in degree `n` given by a cycle `f` of `K^∨` in degree `-n`. -/
private def dualCyclesToNegChain (n : α) (f : K.dual.cycles (-n)) :
    ((negChain K).linearYonedaObj R (ModuleCat.of R R)).cycles n :=
  cyclesMap (linearYonedaObjNegChainIso K).inv n ((dualNegCyclesIso K n (-n) rfl).inv f)

private lemma negChainHomologyIso_inv_homologyπ (n : α) (z : K.cycles (-n)) :
    (negChainHomologyIso K n (-n) rfl).inv (K.homologyπ (-n) z) =
      (negChain K).homologyπ n ((negChainCyclesIso K n (-n) rfl).inv z) :=
  ConcreteCategory.congr_hom (K.homologyπ_restrictionHomologyIsoOfSurjective_inv
    (ComplexShape.embeddingDownUpNeg α) (ComplexShape.embeddingDownUpNeg_f_surjective α) n _ rfl) z

private lemma negChain_iCycles_negChainCyclesIso_inv (n : α) (z : K.cycles (-n)) :
    (negChain K).iCycles n ((negChainCyclesIso K n (-n) rfl).inv z) = K.iCycles (-n) z :=
  ConcreteCategory.congr_hom (K.restrictionCyclesIsoOfSurjective_inv_iCycles_self
    (ComplexShape.embeddingDownUpNeg α) (ComplexShape.embeddingDownUpNeg_f_surjective α) n) z

private lemma linearYonedaObjNegChainHomologyIso_inv_homologyπ (n : α) (f : K.dual.cycles (-n)) :
    (linearYonedaObjNegChainHomologyIso K n (-n) rfl).inv (K.dual.homologyπ (-n) f) =
      ((negChain K).linearYonedaObj R (ModuleCat.of R R)).homologyπ n
        (dualCyclesToNegChain K n f) := by
  have key : K.dual.homologyπ (-n) ≫ (linearYonedaObjNegChainHomologyIso K n (-n) rfl).inv =
      (dualNegCyclesIso K n (-n) rfl).inv ≫ cyclesMap (linearYonedaObjNegChainIso K).inv n ≫
        homologyπ _ n := by
    simp only [linearYonedaObjNegChainHomologyIso, Iso.trans_inv, Functor.mapIso_inv,
      homologyFunctor_map]
    rw [homologyπ_restrictionHomologyIsoOfSurjective_inv_assoc, homologyπ_naturality]
  exact ConcreteCategory.congr_hom key f

/-- The underlying morphism `Xₙ ⟶ R` of `dualCyclesToNegChain K n f` is the form `f` on `K⁻ⁿ`. -/
private lemma iCycles_dualCyclesToNegChain (n : α) (f : K.dual.cycles (-n)) :
    ((negChain K).linearYonedaObj R (ModuleCat.of R R)).iCycles n (dualCyclesToNegChain K n f) =
      ModuleCat.ofHom (K.dual.iCycles (-n) f) := by
  have h : (K.dual.restriction (ComplexShape.embeddingDownUpNeg α).op).iCycles n
      ((dualNegCyclesIso K n (-n) rfl).inv f) = K.dual.iCycles (-n) f :=
    ConcreteCategory.congr_hom (K.dual.restrictionCyclesIsoOfSurjective_inv_iCycles_self
      (ComplexShape.embeddingDownUpNeg α).op (ComplexShape.embeddingDownUpNeg_f_surjective α) n) f
  rw [dualCyclesToNegChain, moduleCat_iCycles_cyclesMap_apply, h]
  -- the component of `linearYonedaObjNegChainIso.inv` is `ModuleCat.homLinearEquiv.symm`
  rfl

variable (R) in
/-- The Kronecker map of `X`, transported to `K`, with the degrees of `X` and of `K` presented
separately so that they can be identified by `subst`. -/
private def dualKroneckerAux (n i : α) (h : -n = i) :
    K.dual.homology i →ₗ[R] Module.Dual R (K.homology i) :=
  (negChainHomologyIso K n i h).toLinearEquiv.symm.dualMap.toLinearMap ∘ₗ
    (ModuleCat.homLinearEquiv (S := R)).toLinearMap ∘ₗ
    TauCeti.ChainComplex.kronecker R (negChain K) (ModuleCat.of R R) n ∘ₗ
    (linearYonedaObjNegChainHomologyIso K n i h).toLinearEquiv.symm.toLinearMap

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
  rw [iCycles_dualCyclesToNegChain]
  exact congrArg (K.dual.iCycles (-n) f) (negChain_iCycles_negChainCyclesIso_inv K n z)

/-- The Kronecker map of the dual complex is the Kronecker map of `X`, transported to `K`. -/
private lemma dualKronecker_eq_dualKroneckerAux (i : α) :
    K.dualKronecker i = dualKroneckerAux R K (-i) i (neg_neg i) :=
  moduleCat_linearMap_ext_homologyπ fun f ↦ moduleCat_linearMap_ext_homologyπ fun z ↦ by
    rw [dualKronecker_homologyπ_homologyπ, dualKroneckerAux_homologyπ_homologyπ]

/-! ### The universal coefficient sequence -/

/-- The boundaries of `X` in degree `m` are those of `K` in degree `-m`. -/
private abbrev negChainBoundariesMap (m : α) :
    kernel ((negChain K).homologyπ m) ⟶ kernel (K.homologyπ (-m)) :=
  kernel.map _ _ (negChainCyclesIso K m (-m) rfl).hom (negChainHomologyIso K m (-m) rfl).hom
    (K.homologyπ_restrictionHomologyIsoOfSurjective_hom _
      (ComplexShape.embeddingDownUpNeg_f_surjective α) m _ rfl)

/-- The kernel sequence `0 ⟶ Bₘ ⟶ Zₘ ⟶ Hₘ ⟶ 0` of `X` is that of `K` in degree `-m`. -/
private def negChainKernelSequenceHom (m : α) :
    ShortComplex.kernelSequence ((negChain K).homologyπ m) ⟶
      ShortComplex.kernelSequence (K.homologyπ (-m)) where
  τ₁ := negChainBoundariesMap K m
  τ₂ := (negChainCyclesIso K m (-m) rfl).hom
  τ₃ := (negChainHomologyIso K m (-m) rfl).hom
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := (K.homologyπ_restrictionHomologyIsoOfSurjective_hom _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) m _ rfl).symm

/-- The corestriction of the differential of `X` to its boundaries is that of `K`, through the
identification `Xₙ = K⁻ⁿ`. -/
private lemma toBoundaries_negChainBoundariesMap (n m : α) :
    (negChain K).toBoundaries n m ≫ negChainBoundariesMap K m =
      (K.restrictionXIso (ComplexShape.embeddingDownUpNeg α) (rfl : -n = -n)).hom ≫
        K.toBoundaries (-n) (-m) := by
  refine (cancel_mono (kernel.ι (K.homologyπ (-m)))).1 ?_
  simp only [Category.assoc, kernel.lift_ι, toBoundaries_ι_assoc, toBoundaries_ι]
  exact K.toCycles_restrictionCyclesIsoOfSurjective_hom _ _ n m (-n) (-m) rfl rfl

variable [HasExt.{w} (ModuleCat.{u} R)]

/-- The map `TauCeti.ChainComplex.extToHomology` of `X`, transported to `K`, with the degrees of
`X` and of `K` presented separately so that they can be identified by `subst`. -/
private def extToDualHomologyAux (n m i j : α) (hn : -n = i) (hm : -m = j)
    [Projective (K.cycles j)] [IsSplitMono (K.iCycles j)] :
    Ext.{w} (K.homology j) (ModuleCat.of R R) 1 →ₗ[R] K.dual.homology i :=
  have := K.projective_restriction_cycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) hm
  have := K.isSplitMono_restriction_iCycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) hm
  (linearYonedaObjNegChainHomologyIso K n i hn).toLinearEquiv.toLinearMap ∘ₗ
    TauCeti.ChainComplex.extToHomology.{w} R (negChain K) (ModuleCat.of R R) n m ∘ₗ
    (TauCeti.extLinearEquivOfIso R (negChainHomologyIso K m j hm).symm (Iso.refl _) 1).toLinearMap

/-- **The `Ext` term of the universal coefficient sequence of the dual complex**: the map
`Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)`, defined when the cocycles of `K` in degree `i + 1` are
projective and split off. It sends the class of `β : Bⁱ⁺¹ ⟶ R` to the class of the cycle
`Kⁱ ⟶ Bⁱ⁺¹ ⟶ R` (`CochainComplex.extToDualHomology_extClass_comp_mk₀`). It is injective
(`CochainComplex.extToDualHomology_injective`) with image the kernel of the Kronecker map
(`CochainComplex.exact_extToDualHomology_dualKronecker`). It is the map
`TauCeti.ChainComplex.extToHomology` of the chain complex with `K⁻ⁿ` in degree `n`, transported to
`K`. -/
def extToDualHomology (i : α) [Projective (K.cycles (i + 1))] [IsSplitMono (K.iCycles (i + 1))] :
    Ext.{w} (K.homology (i + 1)) (ModuleCat.of R R) 1 →ₗ[R] K.dual.homology i :=
  extToDualHomologyAux K (-i) (-(i + 1)) i (i + 1) (neg_neg i) (neg_neg (i + 1))

private lemma extToDualHomologyAux_extClass_comp_mk₀ (n m i j : α) (hn : -n = i) (hm : -m = j)
    [Projective (K.cycles j)] [IsSplitMono (K.iCycles j)]
    (β : kernel (K.homologyπ j) ⟶ ModuleCat.of R R) (φ : K.dual.cycles i)
    (hφ : K.dual.iCycles i φ = (K.toBoundaries i j ≫ β).hom) :
    extToDualHomologyAux K n m i j hn hm
        ((TauCeti.kernelSequence_shortExact (K.homologyπ j)).extClass.comp (Ext.mk₀ β)
          (add_zero 1)) =
      K.dual.homologyπ i φ := by
  subst hn hm
  have := K.projective_restriction_cycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) (rfl : -m = -m)
  have := K.isSplitMono_restriction_iCycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) (rfl : -m = -m)
  have hφ' : ((negChain K).linearYonedaObj R (ModuleCat.of R R)).iCycles n
      (dualCyclesToNegChain K n φ) =
        (negChain K).toBoundaries n m ≫ negChainBoundariesMap K m ≫ β := by
    rw [← Category.assoc, toBoundaries_negChainBoundariesMap, iCycles_dualCyclesToNegChain,
      hφ, ModuleCat.ofHom_hom, Category.assoc]
    -- `restrictionXIso` at `rfl` is `eqToIso rfl`, the identity
    exact (Category.id_comp _).symm
  -- the extension classes of the kernel sequences of `X` and `K` correspond, by naturality of
  -- the connecting map along the morphism `negChainKernelSequenceHom K m` of kernel sequences
  -- (`mk₀_τ₃_comp_extClass_comp`). The steps are chained by `Eq.trans`, since the objects of
  -- `kernelSequence` are kernels only by definition, so `rw` cannot form the motives.
  have hE : TauCeti.extLinearEquivOfIso R (negChainHomologyIso K m (-m) rfl).symm (Iso.refl _) 1
      ((TauCeti.kernelSequence_shortExact (K.homologyπ (-m))).extClass.comp (Ext.mk₀ β)
        (add_zero 1)) =
      (TauCeti.kernelSequence_shortExact ((negChain K).homologyπ m)).extClass.comp
        (Ext.mk₀ (negChainBoundariesMap K m ≫ β)) (add_zero 1) :=
    (TauCeti.extLinearEquivOfIso_apply _ _ _ _ _).trans <|
    (congrArg (fun y ↦ (Ext.mk₀ (negChainHomologyIso K m (-m) rfl).hom).comp y (zero_add 1))
      (Ext.comp_mk₀_id _)).trans <|
    ((TauCeti.kernelSequence_shortExact ((negChain K).homologyπ m)).mk₀_τ₃_comp_extClass_comp
      (TauCeti.kernelSequence_shortExact (K.homologyπ (-m))) (negChainKernelSequenceHom K m)
      (add_zero 1) (Ext.mk₀ β)).trans <|
    congrArg (fun y ↦ (TauCeti.kernelSequence_shortExact ((negChain K).homologyπ m)).extClass.comp
      y (add_zero 1)) (Ext.mk₀_comp_mk₀ _ _)
  simp only [extToDualHomologyAux, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  -- `rw [hE]` cannot form the motive, as in `hE`
  refine (congrArg (fun y ↦ (linearYonedaObjNegChainHomologyIso K n (-n) rfl).hom
    (TauCeti.ChainComplex.extToHomology R (negChain K) (ModuleCat.of R R) n m y)) hE).trans ?_
  exact (congrArg (linearYonedaObjNegChainHomologyIso K n (-n) rfl).hom
      (TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀ n m _ _ hφ')).trans
    ((congrArg _ (linearYonedaObjNegChainHomologyIso_inv_homologyπ K n φ).symm).trans
      (Iso.inv_hom_id_apply _ _))

/-- **The characterization of `CochainComplex.extToDualHomology`**: the class in `Ext¹(Hⁱ⁺¹(K), R)`
of a morphism `β : Bⁱ⁺¹ ⟶ R` from the boundaries goes to the class of a cycle `φ` of `K^∨` which,
as a form on `Kⁱ`, is `Kⁱ ⟶ Bⁱ⁺¹ ⟶ R`. -/
lemma extToDualHomology_extClass_comp_mk₀ (i : α) [Projective (K.cycles (i + 1))]
    [IsSplitMono (K.iCycles (i + 1))] (β : kernel (K.homologyπ (i + 1)) ⟶ ModuleCat.of R R)
    (φ : K.dual.cycles i) (hφ : K.dual.iCycles i φ = (K.toBoundaries i (i + 1) ≫ β).hom) :
    K.extToDualHomology.{w} i
        ((TauCeti.kernelSequence_shortExact (K.homologyπ (i + 1))).extClass.comp (Ext.mk₀ β)
          (add_zero 1)) =
      K.dual.homologyπ i φ :=
  extToDualHomologyAux_extClass_comp_mk₀ K _ _ _ _ _ _ β φ hφ

private lemma neg_add_one_add_one (i : α) : -(i + 1) + 1 = -i := by abel

/-- **Injectivity in the universal coefficient sequence of the dual complex**: the map
`Ext¹(Hⁱ⁺¹(K), R) →ₗ[R] Hᵢ(K^∨)` is injective. -/
theorem extToDualHomology_injective (i : α) [Projective (K.cycles (i + 1))]
    [IsSplitMono (K.iCycles (i + 1))] : Function.Injective (K.extToDualHomology.{w} i) := by
  have := K.projective_restriction_cycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) (neg_neg (i + 1))
  have := K.isSplitMono_restriction_iCycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) (neg_neg (i + 1))
  simp only [extToDualHomology, extToDualHomologyAux, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap]
  exact (linearYonedaObjNegChainHomologyIso K (-i) i _).toLinearEquiv.injective.comp
    ((TauCeti.ChainComplex.extToHomology_injective (neg_add_one_add_one i)).comp
      (TauCeti.extLinearEquivOfIso R (negChainHomologyIso K (-(i + 1)) (i + 1) (neg_neg _)).symm
        (Iso.refl _) 1).injective)

/-- **Exactness in the middle of the universal coefficient sequence of the dual complex**: a class
of `Hᵢ(K^∨)` induces the zero form on `Hⁱ(K)` exactly when it comes from `Ext¹(Hⁱ⁺¹(K), R)`. -/
theorem exact_extToDualHomology_dualKronecker (i : α) [Projective (K.cycles (i + 1))]
    [IsSplitMono (K.iCycles (i + 1))] :
    Function.Exact (K.extToDualHomology.{w} i) (K.dualKronecker i) := by
  have := K.projective_restriction_cycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) (neg_neg (i + 1))
  have := K.isSplitMono_restriction_iCycles_of_surjective _
    (ComplexShape.embeddingDownUpNeg_f_surjective α) (neg_neg (i + 1))
  have hex := TauCeti.ChainComplex.exact_extToHomology_kronecker.{w} (k := R)
    (X := negChain K) (Y := ModuleCat.of R R) (neg_add_one_add_one i)
  -- both maps are those of the chain complex `X` with `Xₙ = K⁻ⁿ`, composed with the
  -- isomorphism `B : Hᵢ(K^∨) ≅ H⁻ⁱ(Hom(X, R))` and its inverse
  set B := (linearYonedaObjNegChainHomologyIso K (-i) i (neg_neg i)).toLinearEquiv
  set A := (negChainHomologyIso K (-i) i (neg_neg i)).toLinearEquiv.symm.dualMap.toLinearMap ∘ₗ
    (ModuleCat.homLinearEquiv (M := (negChain K).homology (-i)) (N := ModuleCat.of R R)
      (S := R)).toLinearMap
  have hA : Function.Injective A :=
    (negChainHomologyIso K (-i) i _).toLinearEquiv.symm.dualMap.injective.comp
      (ModuleCat.homLinearEquiv (S := R)).injective
  have hK : K.dualKronecker i =
      (A ∘ₗ TauCeti.ChainComplex.kronecker R (negChain K) (ModuleCat.of R R) (-i)) ∘ₗ
        B.symm.toLinearMap := by
    rw [dualKronecker_eq_dualKroneckerAux, dualKroneckerAux]
    simp only [A, B, LinearMap.comp_assoc]
  rw [hK, extToDualHomology, extToDualHomologyAux, LinearEquiv.conj_exact_iff_exact,
    hA.comp_exact_iff_exact, LinearEquiv.precomp_exact_iff_exact]
  exact hex

end CochainComplex
