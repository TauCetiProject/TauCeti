/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Chains
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Singular.Twisted.FlatSection

/-!
# The components of the fibres of a Serre fibration

Let `p : E → B` be a Serre fibration. Every point `e` of `E` has a class `[e]` in the zeroth
homology `H₀(p⁻¹(p e); R)` of its fibre, the class of its path component. Transport in the local
system of fibre homology `b ↦ H₀(p⁻¹(b); R)` along the image of a path `γ` of `E` sends the class
of its starting point to the class of its end point
(`TauCeti.TopCat.singularHomology₀Section_comp_fiberHomologyTransport`), since the lift `γ` joins
the two points in the base change of `p` along `p ∘ γ`. So `e ↦ [e]` is a flat section of the
pullback of this local system to `E`: a morphism from the constant system `R` to it
(`TauCeti.TopCat.serreFiberClassSection`).

This section relates the homology of `E` to the homology of the base with coefficients in `H₀` of
the fibres: pushing ordinary homology forward along it
(`TauCeti.LocalCoefficientSystem.sectionHomologyMap`), a singular simplex `σ` of `E` goes to the
simplex `p ∘ σ` with coefficient the class of the initial vertex of `σ` in its fibre.

For a relative CW complex `C ⊆ B` with skeleta `Xⁿ`, this gives the **fibre-class maps**

`Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))`

(`TauCeti.TopCat.serreFiberClassMap`) from the row `q = 0` of the first page of the Serre spectral
sequence of `p` to the cellular chains of `C` with coefficients in the local system
`H₀(F) : b ↦ H₀(p⁻¹(b); R)`, where the fibres need not be path connected. They commute with the
first differentials, the connecting morphisms of the triples `(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`,
and the cellular differentials with these coefficients
(`TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`), so they form a map of chain
complexes. This is the comparison of the first differential with the cellular differential on
which the identification `E²_{n,0} ≅ Hₙ(B; H₀(F))` of the row `q = 0` of the second page rests; for
path-connected fibres `H₀(F)` is the constant system `R` and this row is computed in
`TauCeti.AlgebraicTopology.Singular.Fibration.BaseRow`.

## Main definitions

* `TauCeti.TopCat.serreFiberClassSection`: the flat section `e ↦ [e]` of the pullback to `E` of
  the local system `b ↦ H₀(p⁻¹(b); M)`, more generally along any map `φ : X ⟶ E`.
* `TauCeti.TopCat.serreSkeletonFiberClassSection`: the flat section over the skeletal pairs.
* `TauCeti.TopCat.serreFiberClassMap`: `Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))`.

## Main results

* `TauCeti.TopCat.singularHomology₀Section_comp_fiberHomologyTransport`: transport along a path of
  the base sends the class of the start of a lift to the class of its end.
* `TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`: the fibre-class maps commute with the
  first differential and the cellular differential with coefficients in `H₀(F)`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)

section FiberClass

variable {R : Type*} [Ring R] (M : ModuleCat.{u} R)

include hp

/-- **Transport sends the class of the start of a lift to the class of its end.** For a Serre
fibration `p`, a path `δ` in `B` from `b₀` to `b₁` and a lift `γ` of `δ` to `E`, from `e₀` to `e₁`,
transport in the local system of fibre homology along `δ` sends the class of `e₀` in
`H₀(p⁻¹(b₀); M)` to the class of `e₁` in `H₀(p⁻¹(b₁); M)`: in the base change of `p` along `δ`,
the points `(0, e₀)` and `(1, e₁)` are joined by the lift `t ↦ (t, γ t)`. -/
theorem singularHomology₀Section_comp_fiberHomologyTransport {b₀ b₁ : B} (δ : Path b₀ b₁)
    {e₀ e₁ : E} (γ : Path e₀ e₁) (hγ : ∀ t, p (γ t) = δ t) (h₀ : p e₀ = b₀) (h₁ : p e₁ = b₁) :
    singularHomology₀Section M (⟨e₀, h₀⟩ : p.fiber b₀) ≫ fiberHomologyTransport hp M 0 δ =
      singularHomology₀Section M (⟨e₁, h₁⟩ : p.fiber b₁) := by
  let g := (_root_.TopCat.pathEquiv.symm δ).hom
  have := isIso_singularHomologyMap_pullbackFiberι hp M 0 g
    (_root_.TopCat.pathEquiv.symm δ).hom₁
  rw [← cancel_mono (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj M).map
    (p.pullbackFiberι g (_root_.TopCat.pathEquiv.symm δ).hom₁)),
    Category.assoc, fiberHomologyTransport_comp_map_pullbackFiberι,
    singularHomology₀Section_naturality, singularHomology₀Section_naturality]
  refine singularHomology₀Section_eq_of_joined M ⟨?_⟩
  -- The lift `t ↦ (t, γ t)` of `δ` to its base change, reparametrized by `TopCat.I`.
  refine
    { toFun s := ⟨(_root_.TopCat.I.homeomorph.{u}.symm s, γ s), by
        rw [_root_.TopCat.pathEquiv_symm_hom_apply, Homeomorph.apply_symm_apply, hγ]⟩
      continuous_toFun := by fun_prop
      source' := ?_
      target' := ?_ }
  all_goals
    refine Subtype.ext ?_
    rw [TopCat.Hom.coe_pullbackFiberι_apply]
  · exact Prod.ext (_root_.TopCat.I.ext (by simp)) γ.source
  · exact Prod.ext (_root_.TopCat.I.ext (by simp)) γ.target

/-- The class of a point of `E` in its fibre, read in the local system `b ↦ H₀(p⁻¹(b); M)`, does
not depend on how the base point of the fibre is written: for `b = b'` and points `y` over `b` and
`y'` over `b'` with the same image in `E`, the two classes agree up to the transport `eqToHom`
between the two fibres of the local system. -/
lemma singularHomology₀Section_comp_serreFiberLocalSystemObjIso_inv_comp_eqToHom
    {b b' : B} (h : b = b') (y : p.fiber b) (y' : p.fiber b') (hy : (y : E) = y')
    (hL : (serreFiberLocalSystem hp M 0).obj ⟨b⟩ = (serreFiberLocalSystem hp M 0).obj ⟨b'⟩) :
    (singularHomology₀Section M y ≫ (serreFiberLocalSystemObjIso hp M 0 ⟨b⟩).inv) ≫
        eqToHom hL =
      singularHomology₀Section M y' ≫ (serreFiberLocalSystemObjIso hp M 0 ⟨b'⟩).inv := by
  subst h
  obtain rfl : y = y' := Subtype.ext hy
  rw [eqToHom_refl, Category.comp_id]

variable {X : _root_.TopCat.{u}} {φ : X ⟶ E} {g : X ⟶ B} (hφ : φ ≫ p = g)

omit hp in
include hφ in
private lemma apply_mem_fiber (x : X) : φ x ∈ p ⁻¹' {g x} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← ConcreteCategory.comp_apply, hφ]

include hφ in
/-- **The classes of the points in the fibres form a flat section.** For a Serre fibration `p`
and a map `φ : X ⟶ E` over `g : X ⟶ B`, the classes `[φ x] ∈ H₀(p⁻¹(g x); M)` of the points
`φ x` in their fibres, as maps from `M`, form a morphism from the constant local system `M` on `X`
to the pullback along `g` of the local system of fibre homology `b ↦ H₀(p⁻¹(b); M)`. For `φ` the
identity of `E` this is the section `e ↦ [e]` over `E`. -/
def serreFiberClassSection :
    (LocalCoefficientSystem.constantFunctor X).obj M ⟶
      (LocalCoefficientSystem.pullback g.hom).obj (serreFiberLocalSystem hp M 0) where
  app x := singularHomology₀Section M
      (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as)) ≫
    (serreFiberLocalSystemObjIso hp M 0 ⟨g x.as⟩).inv
  naturality {x₀ x₁} f := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    rw [LocalCoefficientSystem.constantFunctor_obj_map, LocalCoefficientSystem.pullback_obj_map]
    -- Transport along the image under `g` of a path of `X` is transport along the image of its
    -- lift `φ ∘ γ` under `p`. The constant system and the pullback are only matched up to
    -- unfolding their objects, hence `erw`.
    erw [Category.id_comp, serreFiberLocalSystem_map_mk hp M 0 (γ.map g.hom.continuous),
      Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      singularHomology₀Section_comp_fiberHomologyTransport hp M
        (γ.map g.hom.continuous) (γ.map φ.hom.continuous) (fun t ↦ apply_mem_fiber hφ (γ t))
        (apply_mem_fiber hφ x₀.as) (apply_mem_fiber hφ x₁.as)]
    -- The two sides now differ only in writing the points `φ x₁` and `g x₁` through
    -- `ConcreteCategory.hom` or through `TopCat.Hom.hom`.
    rfl

include hφ in
/-- The section `TauCeti.TopCat.serreFiberClassSection` takes at `x` the class of `φ x` in the
zeroth homology of its fibre. -/
@[simp]
lemma serreFiberClassSection_app (x : FundamentalGroupoid X) :
    (serreFiberClassSection hp M hφ).app x = singularHomology₀Section M
        (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as)) ≫
      (serreFiberLocalSystemObjIso hp M 0 ⟨g x.as⟩).inv :=
  (rfl)

end FiberClass

/-! ### The skeletal filtration -/

section Skeleton

variable {R : Type u} [Ring R] [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]

/-- The inclusion of a subset of `B` into `B`, the map along which `serreFiberLocalSystemOn`
restricts the local system of fibre homology. -/
private abbrev valMap (S : Set B) : C(_root_.TopCat.of S, B) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- The map from `p⁻¹(Xⁿ)` to `B` through the skeleton, along which the coefficients of the
cellular chains of `C` are pulled back to `p⁻¹(Xⁿ)`. -/
private abbrev skeletonBaseMap (n : ℕ) : (preimageSkeletonPair p C n).fst ⟶ B :=
  _root_.TopCat.ofHom (((valMap C).comp
    (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)).comp
      (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom)

include hp in
variable (p R) in
/-- **The classes of the points in the fibres, over the skeletal pairs.** The flat section
`x ↦ [x] ∈ H₀(p⁻¹(p x); M)` over `p⁻¹(Xⁿ)` of the pullback along the projection
`p⁻¹(Xⁿ) ⟶ Xⁿ` of the restriction to `Xⁿ` of the local system `b ↦ H₀(p⁻¹(b); M)`
(`TauCeti.TopCat.serreFiberClassSection`, with the comparisons of iterated pullbacks). -/
def serreSkeletonFiberClassSection (n : ℕ) :
    (LocalCoefficientSystem.constantFunctor (preimageSkeletonPair p C n).fst).obj
        (ModuleCat.of R R) ⟶
      (LocalCoefficientSystem.pullback (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom).obj
        (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) :=
  serreFiberClassSection hp (ModuleCat.of R R)
      (φ := _root_.TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (g := skeletonBaseMap C n)
      rfl ≫
    ((LocalCoefficientSystem.pullbackCompIso (Y := skeletonObj C (n + 1))
      (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom
      ((valMap C).comp (ContinuousMap.inclusion
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex))).app _).hom ≫
    (LocalCoefficientSystem.pullback _).map
      ((LocalCoefficientSystem.pullbackCompIso (X := skeletonObj C (n + 1))
        (Y := _root_.TopCat.of C) (ContinuousMap.inclusion
          (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex) (valMap C)).hom.app
            (serreFiberLocalSystem hp (ModuleCat.of R R) 0))

include hp in
/-- The section `TauCeti.TopCat.serreSkeletonFiberClassSection` takes at a point `x` of `p⁻¹(Xⁿ)`
the class of `x` in the zeroth homology of its fibre. -/
@[simp]
lemma serreSkeletonFiberClassSection_app (n : ℕ)
    (x : FundamentalGroupoid (preimageSkeletonPair p C n).fst) :
    (serreSkeletonFiberClassSection p hp R C n).app x =
      singularHomology₀Section (ModuleCat.of R R) (⟨x.as.val, rfl⟩ : p.fiber (p x.as.val)) ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 ⟨p x.as.val⟩).inv := by
  simp only [serreSkeletonFiberClassSection]
  erw [NatTrans.comp_app, NatTrans.comp_app, serreFiberClassSection_app,
    LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackCompIso_hom_app_app,
    LocalCoefficientSystem.pullbackCompIso_hom_app_app]
  -- What remains composes with the two identities left by the comparisons of iterated pullbacks,
  -- which `Category.comp_id` cannot rewrite on these unfolded objects, and reads the point
  -- `Subtype.val x` in the fibre over `p x`, presented as the base point of `x` in `B`.
  rfl

include hp in
variable (p R) in
/-- **The fibre-class map on the row `q = 0` of the first page.** For a Serre fibration `p` over a
relative CW complex `C`, the map `Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))` to the cellular
chains of `C` with coefficients in the local system of `H₀` of the fibres: a singular simplex `σ`
of `p⁻¹(Xⁿ)` goes to the simplex `p ∘ σ` with coefficient the class of the initial vertex of `σ`
in its fibre. It is the pushforward of ordinary homology along the flat section
`TauCeti.TopCat.serreSkeletonFiberClassSection`. -/
def serreFiberClassMap (n : ℕ) :
    (preimageSkeletonPair p C n).singularHomology (ModuleCat.of R R) n ⟶
      twistedCellularChainGroup C (serreFiberLocalSystemOn C R hp 0) n :=
  TopPair.sectionHomologyMap (preimageSkeletonPairProj p C n) _
    (serreSkeletonFiberClassSection p hp R C n) n

include hp in
variable (p R) in
/-- The fibre-class map is the pushforward of ordinary homology along the flat section
`TauCeti.TopCat.serreSkeletonFiberClassSection`. -/
lemma serreFiberClassMap_def (n : ℕ) :
    serreFiberClassMap p hp R C n =
      TopPair.sectionHomologyMap (preimageSkeletonPairProj p C n) _
        (serreSkeletonFiberClassSection p hp R C n) n :=
  (rfl)

include hp in
/-- The flat section over `p⁻¹(Xⁿ⁺¹)`, restricted to `p⁻¹(Xⁿ)` and read with the coefficients of
the `n`-th skeletal pair, is the flat section over `p⁻¹(Xⁿ)`: both take the class of each point in
its fibre. -/
private lemma subspaceSection_serreSkeletonFiberClassSection (n : ℕ) :
    TopPair.subspaceSection (TauCeti.TopTriple.outerPair.map (preimageSkeletonTripleProj p C n))
        (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1 + 1))
        (serreSkeletonFiberClassSection p hp R C (n + 1)) ≫
      (LocalCoefficientSystem.pullback (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom).map
        (skeletonPairSubspaceSystemIso C (serreFiberLocalSystemOn C R hp 0) (n + 1)).hom =
      serreSkeletonFiberClassSection p hp R C n := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  -- Both sides take the class of `x` in its fibre; the restriction to the subspace adds the
  -- transport `eqToHom` between two definitionally equal fibres, which the closing `rfl` of
  -- `erw` absorbs. The objects are only matched up to unfolding the pullbacks, hence `erw`.
  erw [NatTrans.comp_app, TopPair.subspaceSection_app, serreSkeletonFiberClassSection_app,
    serreSkeletonFiberClassSection_app, LocalCoefficientSystem.pullback_map_app,
    skeletonPairSubspaceSystemIso_hom_app, TopPair.subspaceSystemPullbackIso_hom_app,
    Category.comp_id]

include hp in
/-- **The fibre-class map commutes with the first differentials.** On the row `q = 0` of the first
page of the Serre spectral sequence, the first differential, the connecting morphism of the triple
`(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, corresponds under the fibre-class maps
`TauCeti.TopCat.serreFiberClassMap` to the cellular differential with coefficients in the local
system of `H₀` of the fibres. So the fibre-class maps form a map of chain complexes from the row
`q = 0` of the first page to the cellular chains of `C` with these coefficients. -/
theorem singularHomologyδ_comp_serreFiberClassMap (n : ℕ) :
    (preimageSkeletonTriple p C n).singularHomologyδ (ModuleCat.of R R) (n + 1) n rfl ≫
        serreFiberClassMap p hp R C n =
      serreFiberClassMap p hp R C (n + 1) ≫
        twistedCellularDifferential C (serreFiberLocalSystemOn C R hp 0) n := by
  have h := TauCeti.TopTriple.singularHomologyδ_comp_sectionHomologyMap_assoc
    (preimageSkeletonTripleProj p C n)
    (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1 + 1))
    (serreSkeletonFiberClassSection p hp R C (n + 1)) (n + 1) n rfl
    ((skeletonPair C n).twistedHomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C (serreFiberLocalSystemOn C R hp 0) (n + 1)).hom n)
  rw [twistedCellularDifferential_def]
  refine (congrArg (_ ≫ ·) ?_).trans h
  refine Eq.trans ?_ (TopPair.sectionHomologyMap_comp_twistedHomologyCoefficientMap _ _ _ _ _).symm
  exact congrArg (TopPair.sectionHomologyMap (preimageSkeletonPairProj p C n) _ · n)
    (subspaceSection_serreSkeletonFiberClassSection hp C n).symm

end Skeleton

end TauCeti.TopCat
