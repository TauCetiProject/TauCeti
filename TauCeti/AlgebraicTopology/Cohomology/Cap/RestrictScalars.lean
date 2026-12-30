/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
import TauCeti.Algebra.Homology.Linear

/-!
# Cap products under a change of coefficient ring

Let `f : R →+* k` be a homomorphism of commutative rings and write `G` for restriction of scalars
`ModuleCat k ⥤ ModuleCat R` along `f`. Given a map `c : T ⟶ G k` from an `R`-module `T`, singular
chains over `R` with coefficients in `T` map to singular chains over `k`
(`TopCat.restrictScalarsChainMap`, `TopCat.restrictScalarsHomologyMap`). Dually, a `k`-valued
cochain `φ` over `k` restricts to a cochain over `R` with values in `G k`, `σ ⊗ t ↦ φ(σ) c t`
(`TopCat.restrictScalarsCochainMap`). On cohomology this gives

`TopCat.restrictScalarsCohomologyMap : G Hᵖ(X; k) ⟶ Hᵖ(X; T, G k)`,

where the cohomology on the right is computed from chains over `R` with coefficients in `T` and
cochain values in `G k`. Unlike `TauCeti.singularCohomologyIntegralIso`, which compares the
cohomologies of chains over `k` and over `ℤ` as abelian groups, the cohomology over `k` here keeps
its `k`-linear structure, so that it is the source of `TopCat.singularCapLinearMap`. The
comparison is natural in the space (`TopCat.restrictScalarsCohomologyMap_naturality`), so it
carries classes pulled back along a continuous map to pulled-back classes.

The main result is that the cap product is compatible with these maps
(`TopCat.restrictScalarsHomologyMap_comp_map_singularCap`): for `x ∈ Hₙ(X; T)` and
`α ∈ Hᵖ(X; k)`,

`f_*(x) ⌢ α = f_*(x ⌢ f^*α)`,

where on the left the cap product is over `k` along the unitors of `k`, and on the right it is
over `R` along the right unitors of `T` and of `G k`. At the chain level both sides send a
simplex `σ` with coefficient `t` to its back face with coefficient `φ(front face of σ) c t`
(`TopCat.restrictScalarsChainMap_f_comp_map_capChain`).

For `T = ULift R` and `c` the map `x ↦ f x.down` (`ModuleCat.uliftUnitToRestrictScalars`), a
cochain over `k` is determined by its values on simplices, and so is a cochain over `R` on chains
with coefficients in `ULift R`; hence the cochain comparison and the cohomology comparison are
isomorphisms (`TopCat.bijective_restrictScalarsCochainMap_f`). With the compatibility of cap
products, this transports Poincaré duality from integral chains to chains over any commutative
ring.

## Main definitions and results

* `TopCat.restrictScalarsCochainMap`, `TopCat.restrictScalarsCohomologyMap`: the comparison of
  cochains and of cohomology.
* `TopCat.restrictScalarsCohomologyMap_naturality`: the cohomology comparison is natural in the
  space.
* `TopCat.map_smul_id_comp_restrictScalarsCochainMap`: the cochain comparison carries
  multiplication by `r : k` to the map induced by the endomorphism `x ↦ r x` of the cochain values.
* `TopCat.restrictScalarsCohomologyMap_smul`: the cohomology comparison carries multiplication by
  `r : k` to the map induced by the endomorphism `x ↦ r x` of the cochain values.
* `TopCat.restrictScalarsHomologyMap_comp_map_singularCap`: the cap product commutes with the
  comparisons.
* `TopCat.restrictScalarsChainMap_uliftUnit_comp_map_apply`: the values on simplices of a cochain
  restricted along `ULift R → k`.
* `TopCat.bijective_restrictScalarsCochainMap_f`: for `ULift R` and the map induced by `f`, the
  cochain comparison is bijective in each degree, so the cohomology comparison is an isomorphism.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (cap products) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Simplicial

universe w

namespace TopCat

variable (X : TopCat.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)
  {T : ModuleCat.{w} R} (c : T ⟶ (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))

/-! ### Cochains and cohomology -/

/-- The cochain map restricting a `k`-valued cochain over `k` to a cochain over `R` with
coefficients in `T`: it precomposes with `TopCat.restrictScalarsChainMap`. -/
def restrictScalarsCochainMap :
    ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj
        (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))) ⟶
      X.singularCochainComplex T R ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) where
  f p := ModuleCat.ofHom (X := (ModuleCat.restrictScalars f).obj
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).X p))
    { toFun φ := (X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map φ
      -- `G.map` is the identity on elements, so both laws hold pointwise by definition.
      map_add' φ ψ := by
        ext x
        rfl
      map_smul' r φ := by
        ext x
        rfl }
  comm' i j _ := by
    ext φ
    -- Both sides are the cochain `d ≫ θ ≫ G φ`, read through the definitional unfolding of the
    -- differentials of the two Hom complexes.
    have key (φ' : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X i ⟶ 𝟙_ _) :
        ((toSSet.obj X).chainComplex T).d j i ≫ (X.restrictScalarsChainMap f c).f i ≫
            (ModuleCat.restrictScalars f).map φ' =
          (X.restrictScalarsChainMap f c).f j ≫ (ModuleCat.restrictScalars f).map
            (((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).d j i ≫ φ') := by
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc,
        ← HomologicalComplex.Hom.comm, Functor.mapHomologicalComplex_obj_d]
    exact key φ

/-- The cochain comparison precomposes a cochain with the chain comparison. -/
lemma restrictScalarsCochainMap_f_apply (p : ℕ)
    (φ : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ (ModuleCat.{w} k)) :
    (X.restrictScalarsCochainMap f c).f p φ =
      (X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map φ :=
  (rfl)

/-- The comparison `G Hᵖ(X; k) ⟶ Hᵖ(X; T, G k)`: the identification of the restriction of the
cohomology with the cohomology of the restricted complex, followed by the map induced by
`TopCat.restrictScalarsCochainMap`. -/
def restrictScalarsCohomologyMap (p : ℕ) :
    (ModuleCat.restrictScalars f).obj
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) ⟶
      X.singularCohomology T R ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) p :=
  ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ p).inv.app _ ≫
    homologyMap (X.restrictScalarsCochainMap f c) p

/-- The cohomology comparison on the class of a cocycle `φ` is the class of the restricted cocycle
`f^* φ`. -/
@[reassoc]
lemma map_homologyπ_restrictScalarsCohomologyMap (p : ℕ) :
    (ModuleCat.restrictScalars f).map
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ p) ≫
      X.restrictScalarsCohomologyMap f c p =
    (((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).sc p).mapCyclesIso
        (ModuleCat.restrictScalars f)).inv ≫
      cyclesMap (X.restrictScalarsCochainMap f c) p ≫
        (X.singularCochainComplex T R ((ModuleCat.restrictScalars f).obj
          (𝟙_ (ModuleCat.{w} k)))).homologyπ p := by
  rw [restrictScalarsCohomologyMap,
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
    homologyπ_naturality]

/-- The cocycle representing the comparison of the class of a cocycle `φ` is the restriction
`f^* φ` of the cochain underlying `φ`. -/
lemma iCycles_cyclesMap_restrictScalarsCochainMap (p : ℕ)
    (φ : (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).cycles p) :
    (X.singularCochainComplex T R ((ModuleCat.restrictScalars f).obj
        (𝟙_ (ModuleCat.{w} k)))).iCycles p
      (cyclesMap (X.restrictScalarsCochainMap f c) p
        ((((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).sc
          p).mapCyclesIso
          (ModuleCat.restrictScalars f)).inv φ)) =
      (X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).iCycles p
          φ) := by
  have h₁ := ConcreteCategory.congr_hom (cyclesMap_i (X.restrictScalarsCochainMap f c) p)
    ((((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).sc p).mapCyclesIso
      (ModuleCat.restrictScalars f)).inv φ)
  have h₂ := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_inv_comp_iCycles
    ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).sc p)
    (ModuleCat.restrictScalars f)) φ
  -- `G.map` of the inclusion of cocycles is that inclusion on elements.
  exact ((ConcreteCategory.comp_apply _ _ _).symm.trans
    (h₁.trans (ConcreteCategory.comp_apply _ _ _))).trans
      (congrArg _ ((ConcreteCategory.comp_apply _ _ _).symm.trans h₂))

variable {X} in
/-- **The cochain comparison is natural in the space**: for a continuous map `g : X ⟶ Y`, the
comparison of cochains commutes with the cochain maps induced by `g` on both sides. -/
@[reassoc]
lemma restrictScalarsCochainMap_naturality {Y : TopCat.{w}} (g : X ⟶ Y) :
    ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map
        (singularCochainComplexMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
          (M := 𝟙_ (ModuleCat.{w} k)) g) ≫ X.restrictScalarsCochainMap f c =
      Y.restrictScalarsCochainMap f c ≫ singularCochainComplexMap g := by
  ext p φ : 3
  -- Both sides precompose `φ` with chain maps (`restrictScalarsCochainMap_f_apply`,
  -- `singularCochainComplexMap_f_apply`); `key` states this with `φ` read as a morphism
  -- `C_p(Y; k) ⟶ k` rather than as an element of the cochain module.
  have key (φ' : ((toSSet.obj Y).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ _) :
      (X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map
          ((SSet.chainComplexMap (toSSet.map g) (𝟙_ (ModuleCat.{w} k))).f p ≫ φ') =
        (SSet.chainComplexMap (toSSet.map g) T).f p ≫ (Y.restrictScalarsChainMap f c).f p ≫
          (ModuleCat.restrictScalars f).map φ' := by
    rw [Functor.map_comp, ← HomologicalComplex.comp_f_assoc, restrictScalarsChainMap_naturality,
      HomologicalComplex.comp_f_assoc, Functor.mapHomologicalComplex_map_f]
  exact key φ

variable {X} in
/-- **The cohomology comparison is natural in the space**: for a continuous map `g : X ⟶ Y`, the
comparison `G Hᵖ(-; k) ⟶ Hᵖ(-; T, G k)` commutes with the maps `g^*` on both sides. -/
@[reassoc]
lemma restrictScalarsCohomologyMap_naturality {Y : TopCat.{w}} (g : X ⟶ Y) (p : ℕ) :
    (ModuleCat.restrictScalars f).map (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k))
        (k := k) (M := 𝟙_ (ModuleCat.{w} k)) g p) ≫ X.restrictScalarsCohomologyMap f c p =
      Y.restrictScalarsCohomologyMap f c p ≫ TopCat.singularCohomologyMap g p := by
  rw [restrictScalarsCohomologyMap, restrictScalarsCohomologyMap, Category.assoc,
    ← homologyMap_comp, ← restrictScalarsCochainMap_naturality, homologyMap_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _)
    (((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ p).inv.naturality
      _)

/-! ### Compatibility with the scalar action -/

/-- **The cochain comparison is compatible with the scalar action of `k`**: multiplying a cochain
over `k` by `r` multiplies the values of the restricted cochain by `r`. -/
@[reassoc]
lemma map_smul_id_comp_restrictScalarsCochainMap (r : k) :
    ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map
        (r • 𝟙 (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)))) ≫
        X.restrictScalarsCochainMap f c =
      X.restrictScalarsCochainMap f c ≫ ((toSSet.obj X).chainComplex T).linearYonedaObjMap R
        ((ModuleCat.restrictScalars f).map (r • 𝟙 (𝟙_ (ModuleCat.{w} k)))) := by
  ext p φ : 3
  -- As in `restrictScalarsCochainMap_naturality`, `key` states the equation with `φ` read as a
  -- morphism `C_p(X; k) ⟶ k` rather than as an element of the cochain module.
  have key (φ' : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ _) :
      (X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map (r • φ') =
        ((X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map φ') ≫
          (ModuleCat.restrictScalars f).map (r • 𝟙 (𝟙_ (ModuleCat.{w} k))) := by
    rw [Category.assoc, ← Functor.map_comp, Linear.comp_smul, Category.comp_id]
  exact (key φ).trans
    (ChainComplex.linearYonedaObjMap_f_hom_apply (k := R) _ _ p _).symm

/-- **The cohomology comparison is compatible with the scalar action of `k`**: the comparison
`Hᵖ(X; k) → Hᵖ(X; T, G k)` turns multiplication by `r : k` into the map induced by the endomorphism
`x ↦ r x` of the cochain values `G k`. -/
lemma restrictScalarsCohomologyMap_smul (p : ℕ) (r : k)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    X.restrictScalarsCohomologyMap f c p (r • a :) =
      X.singularCohomologyValueMap R ((ModuleCat.restrictScalars f).map
        (r • 𝟙 (𝟙_ (ModuleCat.{w} k)))) p (X.restrictScalarsCohomologyMap f c p a) := by
  let K := X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
  have hs : homologyMap (r • 𝟙 K) p = r • 𝟙 (K.homology p) := by
    rw [homologyMap_smul, homologyMap_id]
  have h : (ModuleCat.restrictScalars f).map (homologyMap (r • 𝟙 K) p) ≫
      X.restrictScalarsCohomologyMap f c p = X.restrictScalarsCohomologyMap f c p ≫
        X.singularCohomologyValueMap R ((ModuleCat.restrictScalars f).map
          (r • 𝟙 (𝟙_ (ModuleCat.{w} k)))) p := by
    -- On the right, the cochain comparison followed by the change of values is the action of `r`
    -- on cochains followed by the comparison; the isomorphism `G H ≅ H G` is natural.
    rw [restrictScalarsCohomologyMap, Category.assoc, singularCohomologyValueMap,
      ← homologyMap_comp, ← map_smul_id_comp_restrictScalarsCochainMap, homologyMap_comp]
    exact ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _
      p).inv.naturality_assoc _ _
  rw [hs] at h
  exact ConcreteCategory.congr_hom h a

/-! ### Compatibility with cap products -/

/-- **Cap products of chains under a change of coefficient ring**: capping the chain comparison
of a chain with a cochain `φ` over `k` is the chain comparison of the cap product, over `R`, of the
chain with the restriction `f^* φ` of `φ`. -/
lemma restrictScalarsChainMap_f_comp_map_capChain (p q n : ℕ) (h : p + q = n)
    (φ : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ (ModuleCat.{w} k)) :
    (X.restrictScalarsChainMap f c).f n ≫
      (ModuleCat.restrictScalars f).map
        (TauCeti.ChainComplex.capChain k (X.alexanderWhitneyDiagonal (λ_ _).inv)
          ((toSSet.obj X).chainComplexPairing (λ_ _).hom) p q n h φ) =
    TauCeti.ChainComplex.capChain R (X.alexanderWhitneyDiagonal (ρ_ T).inv)
        ((toSSet.obj X).chainComplexPairing
          (ρ_ ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).hom) p q n h
        ((X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map φ) ≫
      (X.restrictScalarsChainMap f (𝟙 _)).f q := by
  refine SSet.chainComplex_hom_ext (fun σ ↦ ?_)
  rw [ιChainComplex_restrictScalarsChainMap_f_assoc, ← Functor.map_comp,
    ιChainComplex_capChain_alexanderWhitneyDiagonal,
    reassoc_of% (ιChainComplex_capChain_alexanderWhitneyDiagonal (k := R) X (ρ_ T).inv
      (ρ_ ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).hom p q n h
      ((X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map φ) σ)]
  -- On both sides the coefficient of the front face acts on the coefficient of the simplex
  -- through a unitor of the unit, which cancels.
  rw [unitors_inv_equal, unitors_equal, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  simp

/-- The chain-level compatibility on cycles: capping the comparison of a cycle with a cocycle `φ`
is the comparison of the cap product with the restricted cocycle `w`. -/
private lemma cyclesMap_restrictScalarsChainMap_comp_map_capCycles (p q n : ℕ) (h : p + q = n)
    (φ : (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).cycles p)
    (w : (X.singularCochainComplex T R ((ModuleCat.restrictScalars f).obj
      (𝟙_ (ModuleCat.{w} k)))).cycles p)
    (hw : (X.singularCochainComplex T R ((ModuleCat.restrictScalars f).obj
          (𝟙_ (ModuleCat.{w} k)))).iCycles p w =
        (X.restrictScalarsChainMap f c).f p ≫ (ModuleCat.restrictScalars f).map
          ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).iCycles p
            φ)) :
    cyclesMap (X.restrictScalarsChainMap f c) n ≫
      ((((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).sc n).mapCyclesIso
          (ModuleCat.restrictScalars f)).hom ≫
        (ModuleCat.restrictScalars f).map (TauCeti.ChainComplex.capCycles k
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{w} k))).inv)
          ((toSSet.obj X).chainComplexPairing (λ_ (𝟙_ (ModuleCat.{w} k))).hom) p q n h φ) =
      TauCeti.ChainComplex.capCycles R (X.alexanderWhitneyDiagonal (ρ_ T).inv)
          ((toSSet.obj X).chainComplexPairing
            (ρ_ ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).hom) p q n h w ≫
        cyclesMap (X.restrictScalarsChainMap f (𝟙 _)) q ≫
          ((((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).sc q).mapCyclesIso
            (ModuleCat.restrictScalars f)).hom := by
  refine (cancel_mono ((ModuleCat.restrictScalars f).map
    (((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).iCycles q))).1 ?_
  have hc (i : ℕ) : ((((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).sc i).mapCyclesIso
        (ModuleCat.restrictScalars f)).hom ≫ (ModuleCat.restrictScalars f).map
        (((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).iCycles i) =
      (((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj
        ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k)))).iCycles i :=
    ShortComplex.mapCyclesIso_hom_iCycles _ _
  simp only [Category.assoc, ← Functor.map_comp, TauCeti.ChainComplex.capCycles_i]
  rw [Functor.map_comp, reassoc_of% hc, hc]
  -- Both sides are now cap products of chains, compared by
  -- `TopCat.restrictScalarsChainMap_f_comp_map_capChain`.
  refine (cyclesMap_i_assoc _ n _).trans <| (congrArg (_ ≫ ·)
    (X.restrictScalarsChainMap_f_comp_map_capChain f c p q n h _)).trans <| Eq.symm ?_
  refine (congrArg (_ ≫ ·) (cyclesMap_i _ q)).trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (TauCeti.ChainComplex.capCycles_i _ _ _ _ _ _ _)).trans <|
    (Category.assoc _ _ _).trans ?_
  rw [hw]

/-- **The cap product under a change of coefficient ring**, `f_*(x) ⌢ α = f_*(x ⌢ f^*α)`: for a
class `x ∈ Hₙ(X; T)` and `α ∈ Hᵖ(X; k)`, capping the comparison of `x` in `Hₙ(X; k)` with `α`,
over `k` along the unitors of `k`, is the comparison of the cap product of `x` with the restricted
class `f^*α ∈ Hᵖ(X; T, G k)`, over `R` along the right unitors of `T` and `G k`. -/
theorem restrictScalarsHomologyMap_comp_map_singularCap (p q n : ℕ) (h : p + q = n)
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    X.restrictScalarsHomologyMap f c n ≫ (ModuleCat.restrictScalars f).map
        (X.singularCap k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom p q n h
          α) =
      X.singularCap R (ρ_ T).inv (ρ_ ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).hom
          p q n h (X.restrictScalarsCohomologyMap f c p α) ≫
        X.restrictScalarsHomologyMap f (𝟙 _) q := by
  obtain ⟨φ, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ p)).1
      inferInstance α
  set w := cyclesMap (X.restrictScalarsCochainMap f c) p
    ((((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).sc p).mapCyclesIso
      (ModuleCat.restrictScalars f)).inv φ)
  have hT : X.restrictScalarsCohomologyMap f c p
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ p φ) =
      (X.singularCochainComplex T R ((ModuleCat.restrictScalars f).obj
          (𝟙_ (ModuleCat.{w} k)))).homologyπ p w :=
    ConcreteCategory.congr_hom (X.map_homologyπ_restrictScalarsCohomologyMap f c p) φ
  rw [hT]
  refine (cancel_epi (((toSSet.obj X).chainComplex T).homologyπ n)).1 ?_
  have hk := singularCap_homologyπ X k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom p q n h φ
  have hR := singularCap_homologyπ X R (ρ_ T).inv
    (ρ_ ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).hom p q n h w
  have hkey := X.cyclesMap_restrictScalarsChainMap_comp_map_capCycles f c p q n h φ w
    (X.iCycles_cyclesMap_restrictScalarsCochainMap f c p φ)
  -- The class maps land in `homology` of the chain complexes, while `singularCap` and the
  -- comparisons are stated on `singularHomologyFunctor`; the two agree only after unfolding, so
  -- `rw` cannot cross the composites and the squares are pasted as terms.
  exact (X.homologyπ_restrictScalarsHomologyMap_assoc f c n _).trans <|
    (congrArg (_ ≫ _ ≫ ·) (((ModuleCat.restrictScalars f).map_comp _ _).symm.trans <|
      (congrArg (ModuleCat.restrictScalars f).map hk).trans
        ((ModuleCat.restrictScalars f).map_comp _ _))).trans <|
    ((reassoc_of% hkey) _).trans <|
    (congrArg (_ ≫ ·) (X.homologyπ_restrictScalarsHomologyMap f (𝟙 _) q).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hR.symm).trans <| Category.assoc _ _ _

/-! ### The comparison for `ULift R` -/

variable {X} in
/-- The restriction of a cochain `φ` over `k` along `ULift R → k` takes the value `φ(σ)` on the
simplex `σ` with coefficient `⟨1⟩`. -/
lemma restrictScalarsChainMap_uliftUnit_comp_map_apply {p : ℕ}
    (φ : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ (ModuleCat.{w} k))
    (σ : (toSSet.obj X) _⦋p⦌) :
    ((X.restrictScalarsChainMap f (ModuleCat.uliftUnitToRestrictScalars f)).f p ≫
        (ModuleCat.restrictScalars f).map φ)
        ((toSSet.obj X).ιChainComplex (R := ModuleCat.of R (ULift.{w} R)) σ ⟨1⟩) =
      φ ((toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{w} k)) σ 1) := by
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (X.ιChainComplex_restrictScalarsChainMap_f_assoc f
      (ModuleCat.uliftUnitToRestrictScalars f) σ ((ModuleCat.restrictScalars f).map φ)) ⟨1⟩).trans
        ?_)
  -- `G.map` is the identity on elements, and the unit map sends `⟨1⟩` to `f 1 = 1`.
  exact congrArg (fun x : k ↦ φ ((toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{w} k)) σ x))
    ((ModuleCat.uliftUnitToRestrictScalars_apply f ⟨1⟩).trans (map_one f))

/-- **Cochains over `k` are cochains over `R` on `ULift R`-chains**: restricting `k`-valued
cochains over `k` along `ULift R → k`, `x ↦ f x.down`, is bijective in every degree. Both kinds of
cochains are determined by their values on simplices. -/
theorem bijective_restrictScalarsCochainMap_f (p : ℕ) :
    Function.Bijective
      ((X.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f)).f p) := by
  have key : Function.Bijective fun φ : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶
      𝟙_ (ModuleCat.{w} k) ↦
        (X.restrictScalarsChainMap f (ModuleCat.uliftUnitToRestrictScalars f)).f p ≫
          (ModuleCat.restrictScalars f).map φ := by
    refine ⟨fun φ φ' hφ ↦ ?_, fun χ ↦ ?_⟩
    · apply (TauCeti.cochainValuesEquiv k (𝟙_ (ModuleCat.{w} k)) (toSSet.obj X) p).injective
      funext σ
      rw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply,
        ← restrictScalarsChainMap_uliftUnit_comp_map_apply f,
        ← restrictScalarsChainMap_uliftUnit_comp_map_apply f]
      simp only at hφ
      rw [hφ]
    · refine ⟨(TauCeti.cochainValuesEquiv k (𝟙_ (ModuleCat.{w} k)) (toSSet.obj X) p).symm
        fun σ ↦ χ ((toSSet.obj X).ιChainComplex (R := ModuleCat.of R (ULift.{w} R)) σ ⟨1⟩), ?_⟩
      refine SSet.chainComplex_hom_ext (fun σ ↦ ?_)
      rw [ιChainComplex_restrictScalarsChainMap_f_assoc, ← Functor.map_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
      have hm : m = m.down • (⟨1⟩ : ULift.{w} R) := ULift.ext (by simp)
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      conv_rhs => rw [hm, map_smul, map_smul]
      rw [ModuleCat.uliftUnitToRestrictScalars_apply]
      -- `G.map` is the identity on elements and the `R`-action on the restriction of scalars is
      -- the `k`-action through `f`.
      exact TauCeti.cochainValuesEquiv_symm_apply k (𝟙_ (ModuleCat.{w} k)) (toSSet.obj X) p _ σ
        (f m.down)
  -- The cochain comparison precomposes with the chain comparison; `key` states this with the
  -- source read as the morphisms `C_p(X; k) ⟶ k` rather than as the cochain module.
  rw [show ⇑((X.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f)).f p) =
      fun φ ↦ (X.restrictScalarsChainMap f (ModuleCat.uliftUnitToRestrictScalars f)).f p ≫
        (ModuleCat.restrictScalars f).map φ from
    funext (X.restrictScalarsCochainMap_f_apply f _ p)]
  exact key

/-- The cochain comparison along `ULift R → k` is an isomorphism of cochain complexes. -/
instance : IsIso (X.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f)) :=
  have (p : ℕ) :
      IsIso ((X.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f)).f p) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (X.bijective_restrictScalarsCochainMap_f f p)
  HomologicalComplex.Hom.isIso_of_components _

/-- The cohomology comparison along `ULift R → k` is an isomorphism. -/
instance (p : ℕ) :
    IsIso (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) p) :=
  IsIso.comp_isIso'
    (Iso.isIso_inv
      (((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ p).app _))
    (homologyMapIso (asIso (X.restrictScalarsCochainMap f
      (ModuleCat.uliftUnitToRestrictScalars f))) p).isIso_hom

end TopCat

/-!
## Restriction of scalars for pairs

The comparison of absolute cochains under a change of coefficient ring extends to
relative cochains by their kernel property. It commutes with the map from relative
to absolute cohomology.

The relative cochain construction follows the description by the HodgeConjecture
contributors in [relative singular cochains](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Cohomology.lean#L117-L121).
-/

namespace TopPair

variable (P : TopPair.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)

private def restrictScalarsCochainShortComplexMap :
    (P.singularCochainComplexShortComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).map
        ((ModuleCat.restrictScalars f).mapHomologicalComplex _) ⟶
      P.singularCochainComplexShortComplex (ModuleCat.of R (ULift.{w} R)) R
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) := by
  let F := (ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℕ)
  let S := P.singularCochainComplexShortComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
  let T := P.singularCochainComplexShortComplex (ModuleCat.of R (ULift.{w} R)) R
    ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))
  let a := P.fst.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f)
  let b := P.snd.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f)
  have hab : F.map S.g ≫ b = a ≫ T.g :=
    TopCat.restrictScalarsCochainMap_naturality f (ModuleCat.uliftUnitToRestrictScalars f) P.map
  have hz : (F.map S.f ≫ a) ≫ T.g = 0 := by
    rw [Category.assoc, ← hab, ← Category.assoc, ← F.map_comp, S.zero, F.map_zero, zero_comp]
  let l := (P.shortExact_singularCochainComplexShortComplex
    (ModuleCat.of R (ULift.{w} R)) R
      ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).fIsKernel
  exact
    { τ₁ := l.lift (KernelFork.ofι (F.map S.f ≫ a) hz)
      τ₂ := a
      τ₃ := b
      comm₁₂ := by
        exact l.fac (KernelFork.ofι (F.map S.f ≫ a) hz) WalkingParallelPair.zero
      comm₂₃ := hab.symm }

private theorem isIso_first_of_shortExact {C : Type*} [Category C] [Abelian C]
    {S T : ShortComplex C} (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    [IsIso φ.τ₂] [IsIso φ.τ₃] : IsIso φ.τ₁ := by
  have hz : (T.f ≫ inv φ.τ₂) ≫ S.g = 0 := by
    apply (cancel_mono φ.τ₃).1
    simp only [Category.assoc, ← φ.comm₂₃, IsIso.inv_hom_id_assoc, T.zero, zero_comp]
  let u := hS.fIsKernel.lift (KernelFork.ofι (T.f ≫ inv φ.τ₂) hz)
  have hu : u ≫ S.f = T.f ≫ inv φ.τ₂ :=
    hS.fIsKernel.fac (KernelFork.ofι (T.f ≫ inv φ.τ₂) hz) WalkingParallelPair.zero
  have : Mono S.f := hS.mono_f
  have : Mono T.f := hT.mono_f
  refine ⟨u, ?_, ?_⟩
  · apply (cancel_mono S.f).1
    simp only [Category.assoc, hu, ← Category.assoc φ.τ₁, φ.comm₁₂,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply (cancel_mono T.f).1
    simp only [Category.assoc, φ.comm₁₂, ← Category.assoc u, hu,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem restrictScalarsCochainShortComplexMap_isIso :
    IsIso (P.restrictScalarsCochainShortComplexMap f).τ₁ := by
  have hS := (P.shortExact_singularCochainComplexShortComplex
    (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).map_of_exact
      ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℕ))
  have hT := P.shortExact_singularCochainComplexShortComplex
    (ModuleCat.of R (ULift.{w} R)) R ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))
  have : IsIso (P.restrictScalarsCochainShortComplexMap f).τ₂ := by
    change IsIso (P.fst.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f))
    infer_instance
  have : IsIso (P.restrictScalarsCochainShortComplexMap f).τ₃ := by
    change IsIso (P.snd.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f))
    infer_instance
  exact isIso_first_of_shortExact (P.restrictScalarsCochainShortComplexMap f) hS hT

/-- The cochain comparison for a pair along a homomorphism of coefficient rings is an
isomorphism. Its source is the restricted complex of k-valued cochains and its target
uses R-chains with coefficients in ULift R. -/
def singularRestrictScalarsCochainIso :
    ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (P.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))) ≅
      P.singularCochainComplex (ModuleCat.of R (ULift.{w} R)) R
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) := by
  have := P.restrictScalarsCochainShortComplexMap_isIso f
  exact asIso (P.restrictScalarsCochainShortComplexMap f).τ₁

/-- The cohomology comparison for a pair is induced by the cochain isomorphism, after
identifying the restriction of cohomology with the cohomology of the restricted complex. -/
def singularRestrictScalarsCohomologyMap (n : ℕ) :
    (ModuleCat.restrictScalars f).obj
        (P.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) ⟶
      P.singularCohomology (ModuleCat.of R (ULift.{w} R)) R
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) n :=
  ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app _ ≫
    HomologicalComplex.homologyMap (P.singularRestrictScalarsCochainIso f).hom n

/-- The comparison on relative cohomology is an isomorphism. -/
instance (n : ℕ) : IsIso (P.singularRestrictScalarsCohomologyMap f n) :=
  IsIso.comp_isIso'
    (Iso.isIso_inv
      (((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).app _))
    (HomologicalComplex.homologyMapIso (P.singularRestrictScalarsCochainIso f) n).isIso_hom

/-- Restriction of scalars commutes with the map from relative to absolute cohomology. -/
@[reassoc]
lemma singularRestrictScalarsCohomologyMap_comp_singularCohomologyπ (n : ℕ) :
    P.singularRestrictScalarsCohomologyMap f n ≫
        P.singularCohomologyπ (ModuleCat.of R (ULift.{w} R)) R
          ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) n =
      (ModuleCat.restrictScalars f).map
          (P.singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) ≫
        P.fst.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n := by
  simp only [singularRestrictScalarsCohomologyMap, TopCat.restrictScalarsCohomologyMap,
    Category.assoc, ← HomologicalComplex.homologyMap_comp]
  change _ ≫ HomologicalComplex.homologyMap
    ((P.restrictScalarsCochainShortComplexMap f).τ₁ ≫
      (P.singularCochainComplexShortComplex (ModuleCat.of R (ULift.{w} R)) R
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).f) n = _
  rw [(P.restrictScalarsCochainShortComplexMap f).comm₁₂,
    HomologicalComplex.homologyMap_comp, ← Category.assoc]
  exact congrArg (· ≫ _)
    (((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso
      _ n).inv.naturality _).symm

end TopPair
