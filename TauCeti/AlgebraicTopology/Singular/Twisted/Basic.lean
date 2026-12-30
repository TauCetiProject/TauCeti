/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import TauCeti.AlgebraicTopology.LocalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Twisted.Transport
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# Singular chains with local coefficients

A local coefficient system `L` on a space `X` is a functor from its fundamental groupoid to
modules, so it assigns a module to every point and a transport isomorphism to every path class.
Twisting the singular chain complex by `L` replaces the free module on the singular `n`-simplices
by the coproduct, over singular `n`-simplices `σ`, of the fibre of `L` at the initial vertex of
`σ`.  Reindexing a simplex moves its initial vertex inside the simplex, so the structure maps of
the resulting simplicial module also transport the coefficients along the image of a path joining
the old initial vertex to the new one.

The topological simplex is simply connected, so that path class, and hence the transport, is
determined by its endpoints alone (`TauCeti.AlgebraicTopology.Singular.Twisted.Transport`).  This
is what makes the simplicial identities hold: a composite of transports is again the transport
between its endpoints, and the boundary of a twisted chain complex therefore squares to zero for
the same formal reason as in the untwisted case.

Simplex-coefficient projections and finite support live in
`TauCeti.AlgebraicTopology.Singular.Twisted.Coeff`, and the comparison with ordinary singular
homology for constant systems lives in
`TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Basic`.

## Main declarations

* `TauCeti.LocalCoefficientSystem.twistedChains`: the simplicial module of twisted chains, and
  `twistedChainComplex`, `twistedHomology` for its alternating face map complex and homology.
  Maps out of twisted chains are built summand by summand with `twistedChainsDesc`.
  Each degree is projective when the fibres of the system are
  (`projective_twistedChainComplex_X`).
* `TauCeti.LocalCoefficientSystem.twistedChainsFunctor`: twisted chains as a functor of the
  coefficient system, with `twistedChainComplexCoefficientMap` and
  `twistedHomologyCoefficientMap` for the induced maps of complexes and of homology, together
  with their identity and composition laws.
* `TauCeti.LocalCoefficientSystem.twistedChainComplexMap`: the chain map induced by a continuous
  map, and `twistedHomologyMap` the resulting map on twisted homology, together with their
  identity and composition laws and their naturality in the coefficient system.
* `TauCeti.LocalCoefficientSystem.subsetTwistedChainComplexMap`,
  `TauCeti.LocalCoefficientSystem.restrictTwistedChainComplexMap`: the maps of twisted chains of
  subspaces, with the restricted systems, induced by an inclusion `A ⊆ B` and by the restriction
  of a map `f` with `f '' A ⊆ B`.
* `CategoryTheory.SimplicialObject.Homotopy.toTwistedChainComplexHomotopy`: a simplicial homotopy
  between maps of twisted chains induced by continuous maps gives a chain homotopy.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits SimplexCategory

open scoped Simplicial

universe u v w

namespace TauCeti

namespace LocalCoefficientSystem

variable {R : Type u} [Ring R] {X Y : TopCat.{v}} {m n p : SimplexCategoryᵒᵖ}

section Chains

variable (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- The simplicial object of singular chains of `X` twisted by the local coefficient system `L`.
In degree `n` it is the coproduct, over the singular `n`-simplices `σ` of `X`, of the fibre of
`L` at the initial vertex of `σ`; a reindexing acts on the summands by transport along the
initial vertices. -/
def twistedChains : SimplicialObject (ModuleCat.{max v w} R) where
  obj n := ∐ fun σ : (TopCat.toSSet.obj X).obj n ↦ L.obj (initialVertex σ)
  map {m n} α :=
    Sigma.map' ((TopCat.toSSet.obj X).map α) fun σ ↦ L.map (vertexTransport α σ)
  map_id n := by
    refine Sigma.hom_ext _ _ fun σ ↦ ?_
    have hσ : σ = (TopCat.toSSet.obj X).map (𝟙 n) σ := by simp
    rw [Sigma.ι_comp_map', Category.comp_id, vertexTransport_id, eqToHom_map]
    exact Sigma.eqToHom_comp_ι
      (fun τ : (TopCat.toSSet.obj X).obj n ↦ L.obj (initialVertex τ)) hσ.symm
  map_comp {m n p} α β := by
    refine Sigma.hom_ext _ _ fun σ ↦ ?_
    have hσ : (TopCat.toSSet.obj X).map (α ≫ β) σ =
        (TopCat.toSSet.obj X).map β ((TopCat.toSSet.obj X).map α σ) := by simp
    rw [Sigma.ι_comp_map', ← Category.assoc, Sigma.ι_comp_map', Category.assoc,
      Sigma.ι_comp_map', ← Category.assoc, ← L.map_comp, vertexTransport_comp, L.map_comp,
      Category.assoc, eqToHom_map]
    exact congrArg (L.map (vertexTransport (α ≫ β) σ) ≫ ·)
      (Sigma.eqToHom_comp_ι (fun τ : (TopCat.toSSet.obj X).obj p ↦ L.obj (initialVertex τ))
        hσ.symm).symm

/-- The inclusion into twisted chains of the coefficient module attached to a singular simplex. -/
def ιTwistedChains (σ : (TopCat.toSSet.obj X).obj n) :
    L.obj (initialVertex σ) ⟶ (twistedChains L).obj n :=
  Sigma.ι (fun τ : (TopCat.toSSet.obj X).obj n ↦ L.obj (initialVertex τ)) σ

/-- Twisted chains in a simplicial degree are the coproduct of the coefficient fibres at the
initial vertices of its singular simplices. -/
def isColimitCofanTwistedChains (n : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk ((twistedChains L).obj n) (ιTwistedChains L)) := coproductIsCoproduct _

/-- Two maps out of a module of twisted chains agree as soon as they agree on every summand. -/
@[ext]
lemma twistedChains_hom_ext {A : ModuleCat.{max v w} R} {f g : (twistedChains L).obj n ⟶ A}
    (h : ∀ σ, ιTwistedChains L σ ≫ f = ιTwistedChains L σ ≫ g) : f = g := Sigma.hom_ext _ _ h

/-- Two maps into twisted chains through the summands of equal simplices agree when the maps into
the coefficient modules agree up to the identification of these modules. -/
lemma comp_ιTwistedChains_eq_of_heq {M : ModuleCat.{max v w} R}
    {τ τ' : (TopCat.toSSet.obj X).obj n} (h : τ = τ') {f : M ⟶ L.obj (initialVertex τ)}
    {f' : M ⟶ L.obj (initialVertex τ')} (hf : f ≍ f') :
    f ≫ ιTwistedChains L τ = f' ≫ ιTwistedChains L τ' := by
  subst h
  rw [eq_of_heq hf]

/-- Two identifications of a module with the coefficient modules of equal simplices, followed by
the inclusions of the corresponding summands of twisted chains, agree. -/
lemma eqToHom_comp_ιTwistedChains_eq {M : ModuleCat.{max v w} R}
    {τ τ' : (TopCat.toSSet.obj X).obj n} (h : τ = τ') (e : M = L.obj (initialVertex τ))
    (e' : M = L.obj (initialVertex τ')) :
    eqToHom e ≫ ιTwistedChains L τ = eqToHom e' ≫ ιTwistedChains L τ' := by
  subst h
  rfl

/-- The map out of a module of twisted chains given by a map out of the coefficient module of each
singular simplex. -/
def twistedChainsDesc {A : ModuleCat.{max v w} R}
    (φ : ∀ σ : (TopCat.toSSet.obj X).obj n, L.obj (initialVertex σ) ⟶ A) :
    (twistedChains L).obj n ⟶ A := Sigma.desc φ

/-- The map out of twisted chains given by a family of maps restricts to each member of the
family on the summand of the corresponding simplex. -/
@[reassoc (attr := simp)]
lemma ιTwistedChains_twistedChainsDesc {A : ModuleCat.{max v w} R}
    (φ : ∀ σ : (TopCat.toSSet.obj X).obj n, L.obj (initialVertex σ) ⟶ A)
    (σ : (TopCat.toSSet.obj X).obj n) :
    ιTwistedChains L σ ≫ twistedChainsDesc L φ = φ σ := Sigma.ι_comp_desc _ _

/-- A structure map of twisted chains sends the summand of a simplex `σ` into the summand of the
reindexed simplex, after transporting the coefficients along the initial vertices. -/
@[reassoc (attr := simp)]
lemma ιTwistedChains_map (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m) :
    ιTwistedChains L σ ≫ (twistedChains L).map α =
      L.map (vertexTransport α σ) ≫ ιTwistedChains L ((TopCat.toSSet.obj X).map α σ) :=
  Sigma.ι_comp_map' _ _ _

/-- A structure map of twisted chains along a reindexing which fixes `0` sends the summand of a
simplex `σ` identically onto the summand of the reindexed simplex. -/
@[reassoc]
lemma ιTwistedChains_map_of_toOrderHom_zero (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m)
    (hα : α.unop.toOrderHom 0 = 0) :
    ιTwistedChains L σ ≫ (twistedChains L).map α =
      eqToHom (congrArg L.obj (initialVertex_eq_initialVertex_map α σ hα)) ≫
        ιTwistedChains L ((TopCat.toSSet.obj X).map α σ) := by
  rw [ιTwistedChains_map, vertexTransport_eq_eqToHom α σ hα, eqToHom_map]

/-- A coface map other than the zeroth one sends the summand of a simplex `τ` of twisted chains
identically onto the summand of its face. -/
@[reassoc]
lemma ιTwistedChains_map_δ_of_ne_zero {k : ℕ} {i : Fin (k + 2)} (hi : i ≠ 0)
    (τ : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    ιTwistedChains L τ ≫ (twistedChains L).map (δ i).op =
      eqToHom (congrArg L.obj
          (initialVertex_eq_initialVertex_map (δ i).op τ (δ_toOrderHom_zero hi))) ≫
        ιTwistedChains L ((TopCat.toSSet.obj X).map (δ i).op τ) :=
  ιTwistedChains_map_of_toOrderHom_zero L (δ i).op τ (δ_toOrderHom_zero hi)

/-- A codegeneracy map sends the summand of a simplex `τ` of twisted chains identically onto the
summand of its degeneracy. -/
@[reassoc]
lemma ιTwistedChains_map_σ {k : ℕ} (i : Fin (k + 1)) (τ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChains L τ ≫ (twistedChains L).map (σ i).op =
      eqToHom (congrArg L.obj
          (initialVertex_eq_initialVertex_map (σ i).op τ (σ_toOrderHom_zero i))) ≫
        ιTwistedChains L ((TopCat.toSSet.obj X).map (σ i).op τ) :=
  ιTwistedChains_map_of_toOrderHom_zero L (σ i).op τ (σ_toOrderHom_zero i)

/-- The chain complex of singular chains of `X` twisted by the local coefficient system `L`. -/
def twistedChainComplex : ChainComplex (ModuleCat.{max v w} R) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (twistedChains L)

/-- The inclusion into the degree-`k` term of the twisted chain complex of the coefficient module
attached to a singular `k`-simplex. -/
def ιTwistedChainComplex (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    L.obj (initialVertex σ) ⟶ (twistedChainComplex L).X k :=
  ιTwistedChains L σ

/-- Twisted singular chains are the alternating face map complex of their simplicial module.
The comparison preserves the chosen simplex summands. -/
def twistedChainComplexIsoAlternatingFaceMapComplex :
    twistedChainComplex L ≅
      (AlgebraicTopology.alternatingFaceMapComplex _).obj (twistedChains L) :=
  Iso.refl _

/-- The alternating-face comparison preserves each simplex inclusion. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_isoAlternatingFaceMapComplex_hom_f (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex L k σ ≫
        (twistedChainComplexIsoAlternatingFaceMapComplex L).hom.f k =
      ιTwistedChains L σ :=
  Category.comp_id _

/-- The inverse alternating-face comparison preserves each simplex inclusion. -/
@[reassoc (attr := simp)]
lemma ιTwistedChains_isoAlternatingFaceMapComplex_inv_f (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChains L σ ≫ (twistedChainComplexIsoAlternatingFaceMapComplex L).inv.f k =
      ιTwistedChainComplex L k σ :=
  Category.comp_id _

/-- The cofan exhibiting the degree-`k` term of the twisted chain complex as a family indexed by the
singular `k`-simplices. -/
abbrev twistedChainComplexXCofan (k : ℕ) :
    Cofan fun σ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ L.obj (initialVertex σ) :=
  Cofan.mk _ (ιTwistedChainComplex L k)

/-- The degree-`k` term of the twisted chain complex is the coproduct, over the singular
`k`-simplices `σ`, of the fibres of `L` at the initial vertices of `σ`. -/
def isColimitTwistedChainComplexXCofan (k : ℕ) : IsColimit (twistedChainComplexXCofan L k) :=
  coproductIsCoproduct _

/-- Each degree of the twisted chain complex is the coproduct of the simplex fibres. -/
lemma twistedChainComplex_X (k : ℕ) :
    (twistedChainComplex L).X k =
      ∐ fun σ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ L.obj (initialVertex σ) := (rfl)

/-- A term of the twisted chain complex is the corresponding simplicial module of chains. -/
lemma twistedChainComplex_X_eq_twistedChains_obj (k : ℕ) :
    (twistedChainComplex L).X k = (twistedChains L).obj (Opposite.op ⦋k⦌) := (rfl)

/-- The differential, transported to the simplicial modules, is the native alternating
face-map differential. -/
lemma twistedChainComplex_d_eq_objD (k : ℕ) :
    (twistedChainComplex L).d (k + 1) k =
      eqToHom (twistedChainComplex_X_eq_twistedChains_obj L (k + 1)) ≫
        AlgebraicTopology.AlternatingFaceMapComplex.objD (twistedChains L) k ≫
          eqToHom (twistedChainComplex_X_eq_twistedChains_obj L k).symm := by
  exact AlgebraicTopology.alternatingFaceMapComplex_obj_d (twistedChains L) k

/-- The simplex inclusions agree under the identification with the simplicial module. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_eqToHom_twistedChains (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex L k σ ≫ eqToHom (twistedChainComplex_X_eq_twistedChains_obj L k) =
      ιTwistedChains L σ := Category.comp_id _

/-- Under the coproduct identification, a simplex inclusion is the coproduct inclusion. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_eqToHom (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex L k σ ≫ eqToHom (twistedChainComplex_X L k) =
      Sigma.ι (fun τ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ L.obj (initialVertex τ)) σ :=
  Category.comp_id _

/-- The inverse coproduct identification sends a coproduct inclusion to the simplex inclusion. -/
@[reassoc (attr := simp)]
lemma ι_eqToHom_twistedChainComplex_X_symm (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    Sigma.ι (fun τ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ L.obj (initialVertex τ)) σ ≫
        eqToHom (twistedChainComplex_X L k).symm = ιTwistedChainComplex L k σ :=
  Category.comp_id _

/-- Two maps out of a degree of the twisted chain complex agree as soon as they agree on every
summand. -/
@[ext]
lemma twistedChainComplex_hom_ext {k : ℕ} {A : ModuleCat.{max v w} R}
    {f g : (twistedChainComplex L).X k ⟶ A}
    (h : ∀ σ, ιTwistedChainComplex L k σ ≫ f = ιTwistedChainComplex L k σ ≫ g) : f = g :=
  twistedChains_hom_ext L h

/-- The summands of equal simplices agree on heterogeneously equal coefficients. -/
lemma ιTwistedChainComplex_congr {k : ℕ} {ρ τ : (TopCat.toSSet.obj X) _⦋k⦌} (h : ρ = τ)
    {b : L.obj (initialVertex ρ)} {b' : L.obj (initialVertex τ)} (hb : b ≍ b') :
    ιTwistedChainComplex L k ρ b = ιTwistedChainComplex L k τ b' := by
  subst h
  rw [eq_of_heq hb]

/-- The map out of the degree-`k` term of the twisted chain complex given by a map out of the
coefficient module of each singular `k`-simplex. -/
def twistedChainComplexDesc {k : ℕ} {A : ModuleCat.{max v w} R}
    (φ : ∀ σ : (TopCat.toSSet.obj X) _⦋k⦌, L.obj (initialVertex σ) ⟶ A) :
    (twistedChainComplex L).X k ⟶ A :=
  twistedChainsDesc L φ

/-- The map out of twisted chains given by a family of maps restricts to each member of the
family on the summand of the corresponding simplex. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_twistedChainComplexDesc {k : ℕ} {A : ModuleCat.{max v w} R}
    (φ : ∀ σ : (TopCat.toSSet.obj X) _⦋k⦌, L.obj (initialVertex σ) ⟶ A)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex L k σ ≫ twistedChainComplexDesc L φ = φ σ :=
  ιTwistedChains_twistedChainsDesc L φ σ

/-- If every fibre of `L` is projective, then so is every degree of the twisted chain complex, a
coproduct of fibres. -/
instance projective_twistedChainComplex_X [∀ x, Projective (L.obj x)] (k : ℕ) :
    Projective ((twistedChainComplex L).X k) where
  factors f e _ :=
    ⟨twistedChainComplexDesc L fun σ ↦ Projective.factorThru (ιTwistedChainComplex L k σ ≫ f) e,
      twistedChainComplex_hom_ext L fun σ ↦ by
        rw [ιTwistedChainComplex_twistedChainComplexDesc_assoc, Projective.factorThru_comp]⟩

/-- The boundary of the twisted chain complex sends the summand of a singular `(k + 1)`-simplex
`σ` to the alternating sum of the summands of the faces of `σ`, the coefficients being transported
from the initial vertex of `σ` to the initial vertex of each face. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_d (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    ιTwistedChainComplex L (k + 1) σ ≫ (twistedChainComplex L).d (k + 1) k =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        (L.map (vertexTransport (SimplexCategory.δ i).op σ) ≫
          ιTwistedChainComplex L k ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ)) := by
  simp [twistedChainComplex, ιTwistedChainComplex, SimplicialObject.δ, Preadditive.comp_sum]
  -- Both sides are now the same alternating sum, written once over the degree-`k` term of the
  -- complex and once over the module of twisted `k`-chains it is built from.
  rfl

/-- The twisted boundary of a chain supported on `σ` is a signed sum of chains supported on the
faces of `σ`. -/
lemma d_ιTwistedChainComplex_apply {k : ℕ} (σ : (TopCat.toSSet.obj X) _⦋k + 1⦌)
    (x : L.obj (initialVertex σ)) :
    ((twistedChainComplex L).d (k + 1) k).hom ((ιTwistedChainComplex L (k + 1) σ).hom x) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        (ιTwistedChainComplex L k ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ)).hom
          ((L.map (vertexTransport (SimplexCategory.δ i).op σ)).hom x) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ιTwistedChainComplex_d]
  simp

/-- Singular homology of `X` with coefficients in the local coefficient system `L`. -/
abbrev twistedHomology (k : ℕ) : ModuleCat.{max v w} R := (twistedChainComplex L).homology k

end Chains

section Coefficients

variable {L K J : LocalCoefficientSystem.{u, v, max v w} R X}

-- The degreewise map is kept as a separate definition so that the coefficient modules of the
-- two sides, which agree only definitionally, stay hidden from the naturality proof below.
private def twistedChainsCoefficientApp (η : L ⟶ K) (n : SimplexCategoryᵒᵖ) :
    (twistedChains L).obj n ⟶ (twistedChains K).obj n :=
  Limits.Sigma.map fun σ ↦ η.app (initialVertex σ)

@[reassoc]
private lemma ιTwistedChains_twistedChainsCoefficientApp (η : L ⟶ K) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) :
    ιTwistedChains L σ ≫ twistedChainsCoefficientApp η n =
      η.app (initialVertex σ) ≫ ιTwistedChains K σ :=
  Limits.Sigma.ι_map _ _

/-- The morphism of twisted chains induced by a morphism of local coefficient systems. -/
def twistedChainsCoefficientMap (η : L ⟶ K) : twistedChains L ⟶ twistedChains K where
  app := twistedChainsCoefficientApp η
  naturality _ _ _ := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    simp [ιTwistedChains_twistedChainsCoefficientApp,
      ιTwistedChains_twistedChainsCoefficientApp_assoc]

/-- A morphism of local coefficient systems acts on the summand of a simplex `σ` through its
component at the initial vertex of `σ`. -/
@[reassoc (attr := simp)]
lemma ιTwistedChains_twistedChainsCoefficientMap_app (η : L ⟶ K) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) :
    ιTwistedChains L σ ≫ (twistedChainsCoefficientMap η).app n =
      η.app (initialVertex σ) ≫ ιTwistedChains K σ :=
  ιTwistedChains_twistedChainsCoefficientApp η n σ

variable (R X) in
/-- Twisted singular chains as a functor of the local coefficient system. -/
def twistedChainsFunctor :
    LocalCoefficientSystem.{u, v, max v w} R X ⥤ SimplicialObject (ModuleCat.{max v w} R) where
  obj L := twistedChains L
  map η := twistedChainsCoefficientMap η
  map_id L := by
    refine NatTrans.ext (funext fun n ↦ twistedChains_hom_ext _ fun σ ↦ ?_)
    simp
  map_comp η θ := by
    refine NatTrans.ext (funext fun n ↦ twistedChains_hom_ext _ fun σ ↦ ?_)
    simp

/-- The identity morphism of a coefficient system induces the identity of twisted chains. -/
@[simp]
lemma twistedChainsCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    twistedChainsCoefficientMap (𝟙 L) = 𝟙 (twistedChains L) :=
  (twistedChainsFunctor R X).map_id L

/-- A composite of morphisms of coefficient systems induces the composite of the two induced
morphisms of twisted chains. -/
@[simp, reassoc]
lemma twistedChainsCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) :
    twistedChainsCoefficientMap (η ≫ θ) =
      twistedChainsCoefficientMap η ≫ twistedChainsCoefficientMap θ :=
  (twistedChainsFunctor R X).map_comp η θ

/-- The morphism of twisted chain complexes induced by a morphism of local coefficient systems. -/
def twistedChainComplexCoefficientMap (η : L ⟶ K) :
    twistedChainComplex L ⟶ twistedChainComplex K :=
  (AlgebraicTopology.alternatingFaceMapComplex _).map (twistedChainsCoefficientMap η)

/-- Changing coefficients commutes with the alternating-face comparison. -/
@[reassoc]
lemma twistedChainComplexIsoAlternatingFaceMapComplex_hom_naturality (η : L ⟶ K) :
    twistedChainComplexCoefficientMap η ≫
        (twistedChainComplexIsoAlternatingFaceMapComplex K).hom =
      (twistedChainComplexIsoAlternatingFaceMapComplex L).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map (twistedChainsCoefficientMap η) := by
  simp [twistedChainComplexIsoAlternatingFaceMapComplex, twistedChainComplexCoefficientMap,
    twistedChainComplex]

/-- In each degree, a morphism of local coefficient systems acts on the summand of a simplex `σ`
through its component at the initial vertex of `σ`. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_twistedChainComplexCoefficientMap_f (η : L ⟶ K) (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex L k σ ≫ (twistedChainComplexCoefficientMap η).f k =
      η.app (initialVertex σ) ≫ ιTwistedChainComplex K k σ :=
  ιTwistedChains_twistedChainsCoefficientMap_app η _ σ

/-- A morphism of local coefficient systems acts on the summand of a simplex through its component
at the initial vertex, evaluated at an element. -/
lemma twistedChainComplexCoefficientMap_f_ι_apply (η : L ⟶ K) (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) (v : L.obj (initialVertex σ)) :
    ((twistedChainComplexCoefficientMap η).f k).hom ((ιTwistedChainComplex L k σ).hom v) =
      (ιTwistedChainComplex K k σ).hom ((η.app (initialVertex σ)).hom v) :=
  congrArg (fun f ↦ f.hom v) (ιTwistedChainComplex_twistedChainComplexCoefficientMap_f η k σ)

/-- The identity morphism of a coefficient system induces the identity of twisted chain
complexes. -/
@[simp]
lemma twistedChainComplexCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    twistedChainComplexCoefficientMap (𝟙 L) = 𝟙 (twistedChainComplex L) :=
  (twistedChainsFunctor R X ⋙ AlgebraicTopology.alternatingFaceMapComplex _).map_id L

/-- A composite of morphisms of coefficient systems induces the composite of the two induced
morphisms of twisted chain complexes. -/
@[simp, reassoc]
lemma twistedChainComplexCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) :
    twistedChainComplexCoefficientMap (η ≫ θ) =
      twistedChainComplexCoefficientMap η ≫ twistedChainComplexCoefficientMap θ :=
  (twistedChainsFunctor R X ⋙ AlgebraicTopology.alternatingFaceMapComplex _).map_comp η θ

/-- An isomorphism of local coefficient systems induces an isomorphism of twisted chain
complexes. -/
def twistedChainComplexCoefficientIso (e : L ≅ K) :
    twistedChainComplex L ≅ twistedChainComplex K :=
  (twistedChainsFunctor R X ⋙ AlgebraicTopology.alternatingFaceMapComplex _).mapIso e

/-- The forward map of the induced isomorphism of twisted chain complexes is the map induced by
`e.hom`. -/
@[simp]
lemma twistedChainComplexCoefficientIso_hom (e : L ≅ K) :
    (twistedChainComplexCoefficientIso e).hom = twistedChainComplexCoefficientMap e.hom :=
  (rfl)

/-- The inverse of the induced isomorphism of twisted chain complexes is the map induced by
`e.inv`. -/
@[simp]
lemma twistedChainComplexCoefficientIso_inv (e : L ≅ K) :
    (twistedChainComplexCoefficientIso e).inv = twistedChainComplexCoefficientMap e.inv :=
  (rfl)

/-- An isomorphism of local coefficient systems induces an isomorphism of twisted chain
complexes. -/
instance isIso_twistedChainComplexCoefficientMap (η : L ⟶ K) [IsIso η] :
    IsIso (twistedChainComplexCoefficientMap η) :=
  inferInstanceAs
    (IsIso ((twistedChainsFunctor R X ⋙ AlgebraicTopology.alternatingFaceMapComplex _).map η))

/-- The map on twisted homology induced by a morphism of local coefficient systems. -/
abbrev twistedHomologyCoefficientMap (η : L ⟶ K) (k : ℕ) :
    twistedHomology L k ⟶ twistedHomology K k :=
  HomologicalComplex.homologyMap (twistedChainComplexCoefficientMap η) k

/-- The identity morphism of a coefficient system induces the identity of twisted homology. -/
@[simp]
lemma twistedHomologyCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R X) (k : ℕ) :
    twistedHomologyCoefficientMap (𝟙 L) k = 𝟙 (twistedHomology L k) :=
  (twistedChainsFunctor R X ⋙ AlgebraicTopology.alternatingFaceMapComplex _ ⋙
    HomologicalComplex.homologyFunctor _ _ k).map_id L

/-- A composite of morphisms of coefficient systems induces the composite of the two induced maps
of twisted homology. -/
@[simp, reassoc]
lemma twistedHomologyCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) (k : ℕ) :
    twistedHomologyCoefficientMap (η ≫ θ) k =
      twistedHomologyCoefficientMap η k ≫ twistedHomologyCoefficientMap θ k :=
  (twistedChainsFunctor R X ⋙ AlgebraicTopology.alternatingFaceMapComplex _ ⋙
    HomologicalComplex.homologyFunctor _ _ k).map_comp η θ

end Coefficients

section Map

variable (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, max v w} R Y)

-- The degreewise map is kept as a separate definition so that the coefficient modules of the
-- two sides, which agree only definitionally, stay hidden from the naturality proof below.
private def twistedChainsMapApp (n : SimplexCategoryᵒᵖ) :
    (twistedChains ((pullback f.hom).obj L)).obj n ⟶ (twistedChains L).obj n :=
  Sigma.map' ((TopCat.toSSet.map f).app n) fun _ ↦ 𝟙 _

private lemma ιTwistedChains_twistedChainsMapApp (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) :
    ιTwistedChains ((pullback f.hom).obj L) σ ≫ twistedChainsMapApp f L n =
      ιTwistedChains L ((TopCat.toSSet.map f).app n σ) :=
  (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)

/-- The morphism of twisted chains induced by a continuous map, from the chains twisted by the
pullback system to the chains twisted by `L`. -/
def twistedChainsMap : twistedChains ((pullback f.hom).obj L) ⟶ twistedChains L where
  app := twistedChainsMapApp f L
  naturality {m n} α := by
    refine twistedChains_hom_ext _ fun σ ↦ ?_
    rw [← Category.assoc, ιTwistedChains_map, Category.assoc,
      ιTwistedChains_twistedChainsMapApp, ← Category.assoc,
      ιTwistedChains_twistedChainsMapApp]
    refine Eq.trans ?_ (ιTwistedChains_map L α ((TopCat.toSSet.map f).app m σ)).symm
    exact congrArg (· ≫ ιTwistedChains L ((TopCat.toSSet.obj Y).map α
        ((TopCat.toSSet.map f).app m σ)))
      (congrArg L.map (map_vertexTransport f α σ))

/-- A continuous map sends the summand of a simplex `σ` of `X` identically onto the summand of its
image simplex in `Y`. -/
@[reassoc (attr := simp)]
lemma ιTwistedChains_twistedChainsMap_app (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) :
    ιTwistedChains ((pullback f.hom).obj L) σ ≫ (twistedChainsMap f L).app n =
      ιTwistedChains L ((TopCat.toSSet.map f).app n σ) :=
  ιTwistedChains_twistedChainsMapApp f L n σ

/-- The morphism of twisted chain complexes induced by a continuous map. -/
def twistedChainComplexMap :
    twistedChainComplex ((pullback f.hom).obj L) ⟶ twistedChainComplex L :=
  (AlgebraicTopology.alternatingFaceMapComplex _).map (twistedChainsMap f L)

/-- Continuous maps commute with the alternating-face comparison of twisted chains. -/
@[reassoc]
lemma twistedChainComplexIsoAlternatingFaceMapComplex_hom_space_naturality :
    twistedChainComplexMap f L ≫ (twistedChainComplexIsoAlternatingFaceMapComplex L).hom =
      (twistedChainComplexIsoAlternatingFaceMapComplex ((pullback f.hom).obj L)).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map (twistedChainsMap f L) := by
  simp [twistedChainComplexIsoAlternatingFaceMapComplex, twistedChainComplexMap,
    twistedChainComplex]

/-- Equal continuous maps induce the same map on twisted chain complexes, after the canonical
identification of their pullback coefficient systems. -/
lemma twistedChainComplexMap_congr {g : X ⟶ Y} (h : f = g) :
    twistedChainComplexMap f L =
      twistedChainComplexCoefficientMap
          (eqToIso (congrArg (fun k : X ⟶ Y ↦ (pullback k.hom).obj L) h)).hom ≫
        twistedChainComplexMap g L := by
  subst h
  simp

/-- In each degree, a continuous map sends the summand of a simplex `σ` of `X` identically onto
the summand of its image simplex in `Y`. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_twistedChainComplexMap_f (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex ((pullback f.hom).obj L) k σ ≫ (twistedChainComplexMap f L).f k =
      ιTwistedChainComplex L k ((TopCat.toSSet.map f).app _ σ) :=
  ιTwistedChains_twistedChainsMap_app f L _ σ

/-- In each degree, a continuous map sends a chain supported on a simplex `σ` of `X` to the chain
with the same coefficient supported on the image simplex, evaluated at an element. -/
lemma twistedChainComplexMap_f_ι_apply (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌)
    (x : ((pullback f.hom).obj L).obj (initialVertex σ)) :
    ((twistedChainComplexMap f L).f k).hom ((ιTwistedChainComplex _ k σ).hom x) =
      (ιTwistedChainComplex L k ((TopCat.toSSet.map f).app _ σ)).hom x :=
  congrArg (fun φ ↦ φ.hom x) (ιTwistedChainComplex_twistedChainComplexMap_f f L k σ)

/-- The map on twisted homology induced by a continuous map, from the homology of `X` twisted by
the pullback system to the homology of `Y` twisted by `L`. -/
abbrev twistedHomologyMap (k : ℕ) :
    twistedHomology ((pullback f.hom).obj L) k ⟶ twistedHomology L k :=
  HomologicalComplex.homologyMap (twistedChainComplexMap f L) k

/-- The monomorphism of twisted chains induced by a monomorphism of spaces is split in every
degree: the retraction keeps the summands of the simplices coming from the subspace and kills the
others.  This is what makes the twisted chain sequence of a pair stay exact after applying a
contravariant `Hom(-, M)`. -/
-- The term has type `IsSplitMono (Sigma.map' ((TopCat.toSSet.map f).app k) fun _ ↦ 𝟙 _)`, so it
-- uses two definitional equalities that the section otherwise keeps hidden: that `twistedChainsMap`
-- is `twistedChainsMapApp` in every degree, and that the summand `((pullback f.hom).obj L).obj
-- (initialVertex σ)` of the source is `L.obj (initialVertex ((TopCat.toSSet.map f).app k σ))`.
instance isSplitMono_twistedChainsMap_app [Mono f] (k : SimplexCategoryᵒᵖ) :
    IsSplitMono ((twistedChainsMap f L).app k) :=
  TauCeti.isSplitMono_sigmaMap' (fun σ ↦ L.obj (initialVertex σ)) ((TopCat.toSSet.map f).app k)
    ((mono_iff_injective _).1 inferInstance)

/-- A monomorphism of spaces induces a degreewise split monomorphism of twisted chain
complexes. -/
instance isSplitMono_twistedChainComplexMap_f [Mono f] (k : ℕ) :
    IsSplitMono ((twistedChainComplexMap f L).f k) :=
  isSplitMono_twistedChainsMap_app f L _

/-- A monomorphism of spaces induces a monomorphism of twisted chain complexes. -/
instance mono_twistedChainComplexMap [Mono f] : Mono (twistedChainComplexMap f L) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦ inferInstance

/-- A simplicial homotopy from the morphism of twisted chains induced by `f` to the composite of a
change of coefficients with the morphism induced by another map `g` gives a chain homotopy between
the corresponding morphisms of twisted chain complexes. -/
def _root_.CategoryTheory.SimplicialObject.Homotopy.toTwistedChainComplexHomotopy {g : X ⟶ Y}
    {η : (pullback f.hom).obj L ⟶ (pullback g.hom).obj L}
    (h : SimplicialObject.Homotopy (twistedChainsMap f L)
      (twistedChainsCoefficientMap η ≫ twistedChainsMap g L)) :
    Homotopy (twistedChainComplexMap f L)
      (twistedChainComplexCoefficientMap η ≫ twistedChainComplexMap g L) :=
  h.toChainHomotopy.trans (.ofEq ((AlgebraicTopology.alternatingFaceMapComplex _).map_comp _ _))

variable {f L} in
/-- The operator of the twisted chain homotopy is the simplicial prism operator, transported
through the canonical identifications of the terms with the twisted chain coproducts. -/
lemma _root_.CategoryTheory.SimplicialObject.Homotopy.toTwistedChainComplexHomotopy_hom
    {g : X ⟶ Y} {η : (pullback f.hom).obj L ⟶ (pullback g.hom).obj L}
    (h : SimplicialObject.Homotopy (twistedChainsMap f L)
      (twistedChainsCoefficientMap η ≫ twistedChainsMap g L)) (i j : ℕ) :
    h.toTwistedChainComplexHomotopy.hom i j =
      (twistedChainComplexIsoAlternatingFaceMapComplex _).hom.f i ≫
        h.toChainHomotopy.hom i j ≫
          (twistedChainComplexIsoAlternatingFaceMapComplex L).inv.f j := by
  simp only [SimplicialObject.Homotopy.toTwistedChainComplexHomotopy,
    Homotopy.trans, Homotopy.ofEq, add_zero, twistedChainComplexIsoAlternatingFaceMapComplex,
    Iso.refl_hom, Iso.refl_inv, HomologicalComplex.id_f]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Map

section MapComp

variable {Z : TopCat.{v}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The identity map induces on twisted chains the map coming from the identification of a
coefficient system with its pullback along the identity. -/
@[simp]
lemma twistedChainsMap_id (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    twistedChainsMap (𝟙 X) L = twistedChainsCoefficientMap ((pullbackIdIso X).hom.app L) := by
  refine NatTrans.ext (funext fun n ↦ twistedChains_hom_ext _ fun σ ↦ ?_)
  refine (ιTwistedChains_twistedChainsMap_app (𝟙 X) L n σ).trans ?_
  refine Eq.trans ?_
    (ιTwistedChains_twistedChainsCoefficientMap_app ((pullbackIdIso X).hom.app L) n σ).symm
  rw [pullbackIdIso_hom_app_app]
  exact (Category.id_comp (ιTwistedChains L σ)).symm

/-- A composite of continuous maps induces on twisted chains the composite of the two induced
maps, after the identification of the pullback along the composite with the iterated pullback. -/
@[simp, reassoc]
lemma twistedChainsMap_comp (L : LocalCoefficientSystem.{u, v, max v w} R Z) :
    twistedChainsMap (f ≫ g) L =
      twistedChainsCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L) ≫
        twistedChainsMap f ((pullback g.hom).obj L) ≫ twistedChainsMap g L := by
  refine NatTrans.ext (funext fun n ↦ twistedChains_hom_ext _ fun σ ↦ ?_)
  refine (ιTwistedChains_twistedChainsMap_app (f ≫ g) L n σ).trans ?_
  refine Eq.trans ?_ (ιTwistedChains_twistedChainsCoefficientMap_app_assoc
    ((pullbackCompIso f.hom g.hom).hom.app L) n σ _).symm
  rw [pullbackCompIso_hom_app_app]
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact ((ιTwistedChains_twistedChainsMap_app_assoc f ((pullback g.hom).obj L) n σ
    ((twistedChainsMap g L).app n)).trans
    (ιTwistedChains_twistedChainsMap_app g L n ((TopCat.toSSet.map f).app n σ))).symm

/-- The chain-complex form of `twistedChainsMap_id`. -/
@[simp]
lemma twistedChainComplexMap_id (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    twistedChainComplexMap (𝟙 X) L =
      twistedChainComplexCoefficientMap ((pullbackIdIso X).hom.app L) :=
  congrArg _ (twistedChainsMap_id L)

/-- The chain-complex form of `twistedChainsMap_comp`. -/
@[simp, reassoc]
lemma twistedChainComplexMap_comp (L : LocalCoefficientSystem.{u, v, max v w} R Z) :
    twistedChainComplexMap (f ≫ g) L =
      twistedChainComplexCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L) ≫
        twistedChainComplexMap f ((pullback g.hom).obj L) ≫ twistedChainComplexMap g L := by
  simp only [twistedChainComplexMap, twistedChainsMap_comp, Functor.map_comp]
  rfl

/-- The homology form of `twistedChainsMap_id`. -/
@[simp]
lemma twistedHomologyMap_id (L : LocalCoefficientSystem.{u, v, max v w} R X) (k : ℕ) :
    twistedHomologyMap (𝟙 X) L k =
      twistedHomologyCoefficientMap ((pullbackIdIso X).hom.app L) k := by
  rw [twistedHomologyMap, twistedChainComplexMap_id]

/-- The homology form of `twistedChainsMap_comp`. -/
@[simp, reassoc]
lemma twistedHomologyMap_comp (L : LocalCoefficientSystem.{u, v, max v w} R Z) (k : ℕ) :
    twistedHomologyMap (f ≫ g) L k =
      twistedHomologyCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L) k ≫
        twistedHomologyMap f ((pullback g.hom).obj L) k ≫ twistedHomologyMap g L k := by
  simp only [twistedHomologyMap, twistedChainComplexMap_comp, HomologicalComplex.homologyMap_comp]

end MapComp

section MapCoefficient

variable (f : X ⟶ Y) {L K : LocalCoefficientSystem.{u, v, max v w} R Y}

/-- The morphism of twisted chains induced by a continuous map is natural in the coefficient
system: pushing simplices forward along `f` and then applying a morphism of systems on `Y` is the
same as applying the pulled back morphism on `X` and then pushing forward. -/
lemma twistedChainsMap_naturality (η : L ⟶ K) :
    twistedChainsMap f L ≫ twistedChainsCoefficientMap η =
      twistedChainsCoefficientMap ((pullback f.hom).map η) ≫ twistedChainsMap f K := by
  refine NatTrans.ext (funext fun n ↦ twistedChains_hom_ext _ fun σ ↦ ?_)
  simp only [NatTrans.comp_app, ιTwistedChains_twistedChainsMap_app_assoc,
    ιTwistedChains_twistedChainsCoefficientMap_app_assoc, ιTwistedChains_twistedChainsMap_app,
    pullback_map_app]
  exact ιTwistedChains_twistedChainsCoefficientMap_app η n _

/-- The chain-complex form of `twistedChainsMap_naturality`. -/
@[reassoc]
lemma twistedChainComplexMap_naturality (η : L ⟶ K) :
    twistedChainComplexMap f L ≫ twistedChainComplexCoefficientMap η =
      twistedChainComplexCoefficientMap ((pullback f.hom).map η) ≫ twistedChainComplexMap f K :=
  ((CommSq.mk (twistedChainsMap_naturality f η)).map
    (AlgebraicTopology.alternatingFaceMapComplex _)).w

/-- The homology form of `twistedChainsMap_naturality`. -/
lemma twistedHomologyMap_naturality (η : L ⟶ K) (k : ℕ) :
    twistedHomologyMap f L k ≫ twistedHomologyCoefficientMap η k =
      twistedHomologyCoefficientMap ((pullback f.hom).map η) k ≫ twistedHomologyMap f K k :=
  ((CommSq.mk (twistedChainComplexMap_naturality f η)).map
    (HomologicalComplex.homologyFunctor _ _ k)).w

/-- Whether a map induces an isomorphism on homology with coefficients in `L` depends on `L` only up
to isomorphism. The form for pairs is `TopPair.isIso_twistedHomologyMap_iff_of_iso`. -/
lemma isIso_twistedHomologyMap_iff_of_iso (e : L ≅ K) (k : ℕ) :
    IsIso (twistedHomologyMap f L k) ↔ IsIso (twistedHomologyMap f K k) := by
  rw [← isIso_comp_right_iff _ (twistedHomologyCoefficientMap e.hom k),
    twistedHomologyMap_naturality f e.hom k, isIso_comp_left_iff]

end MapCoefficient

section MapSquare

variable {A B C D : TopCat.{v}} (a : A ⟶ B) (b : B ⟶ D)
  (c : A ⟶ C) (d : C ⟶ D)
  (L : LocalCoefficientSystem.{u, v, max v w} R D) (h : a ≫ b = c ≫ d)

/-- A commutative square of spaces induces a commutative square of twisted chain maps after
comparing the two iterated pullbacks of the coefficient system. -/
lemma twistedChainComplexMap_naturality_square :
    twistedChainComplexMap a ((pullback b.hom).obj L) ≫ twistedChainComplexMap b L =
      twistedChainComplexCoefficientMap
          (((pullbackCompIso a.hom b.hom).app L).symm ≪≫
            eqToIso (congrArg (fun k : A ⟶ D ↦ (pullback k.hom).obj L) h) ≪≫
            (pullbackCompIso c.hom d.hom).app L).hom ≫
        twistedChainComplexMap c ((pullback d.hom).obj L) ≫
          twistedChainComplexMap d L := by
  simp only [Iso.trans_hom, twistedChainComplexCoefficientMap_comp, Category.assoc, Iso.app_hom,
    ← twistedChainComplexMap_comp, ← twistedChainComplexMap_congr _ _ h]
  simp [← twistedChainComplexCoefficientMap_comp_assoc]

end MapSquare

section Subspace

variable {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X) {A B : Set X}

/-- The map of twisted chains induced by an inclusion `A ⊆ B` of subsets of `X`, with `L`
restricted to `A` and to `B`. -/
-- The source of the coefficient comparison is the pullback along
-- `(subtypeVal B).comp (inclusion h)`, which is `subtypeVal A` by definition
-- (`ContinuousMap.subtypeVal_comp_inclusion` is proved by `rfl`).
def subsetTwistedChainComplexMap (h : A ⊆ B) :
    ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).twistedChainComplex ⟶
      ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj L).twistedChainComplex :=
  twistedChainComplexCoefficientMap
      ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion h)).hom
        (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).hom.app L) ≫
    twistedChainComplexMap (TopCat.ofHom (ContinuousMap.inclusion h))
      ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj L)

/-- The map induced by `A ⊆ B` is the change of coefficients identifying the two restrictions of
`L` to `A`, followed by the map induced by the inclusion of `A` into `B`. -/
lemma subsetTwistedChainComplexMap_def (h : A ⊆ B) :
    subsetTwistedChainComplexMap L h = twistedChainComplexCoefficientMap
        ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion h)).hom
          (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).hom.app L) ≫
      twistedChainComplexMap (TopCat.ofHom (ContinuousMap.inclusion h))
        ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj L) := (rfl)

/-- The map induced by `A ⊆ B` followed by the map induced by `B ⊆ X` is the map induced by
`A ⊆ X`. -/
@[reassoc (attr := simp)]
lemma subsetTwistedChainComplexMap_twistedChainComplexMap (h : A ⊆ B) :
    subsetTwistedChainComplexMap L h ≫
        twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal B)) L =
      twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal A)) L := by
  rw [subsetTwistedChainComplexMap, Category.assoc]
  -- The composite of the two inclusions is the inclusion of `A` by definition, as above.
  exact (twistedChainComplexMap_comp (TopCat.ofHom (ContinuousMap.inclusion h))
    (TopCat.ofHom (ContinuousMap.subtypeVal B)) L).symm

variable (f : X ⟶ Y) (M : LocalCoefficientSystem.{u, v, max v w} R Y) {B : Set Y}
  (hf : Set.MapsTo f A B)

/-- The map of twisted chains of subspaces induced by the restriction `A ⟶ B` of a continuous map
`f : X ⟶ Y` carrying `A` into `B`, with coefficients in `f⁎M` restricted to `A` and in `M`
restricted to `B`. -/
def restrictTwistedChainComplexMap :
    ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj
        ((pullback f.hom).obj M)).twistedChainComplex ⟶
      ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj M).twistedChainComplex :=
  twistedChainComplexCoefficientMap
      (((pullbackCompIso (TopCat.ofHom (ContinuousMap.subtypeVal A)).hom f.hom).app M).symm ≪≫
        eqToIso (congrArg (fun k : TopCat.of A ⟶ Y ↦ (pullback k.hom).obj M)
          (TopCat.ofHom_subtypeVal_comp f hf)) ≪≫
        (pullbackCompIso (TopCat.ofHom ⟨hf.restrict, f.hom.continuous.restrict hf⟩).hom
          (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).app M).hom ≫
    twistedChainComplexMap (TopCat.ofHom ⟨hf.restrict, f.hom.continuous.restrict hf⟩)
      ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj M)

/-- The restriction of `f` followed by the inclusion of `B` is the inclusion of `A` followed by
`f`. -/
@[reassoc (attr := simp)]
lemma restrictTwistedChainComplexMap_twistedChainComplexMap :
    restrictTwistedChainComplexMap f M hf ≫
        twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal B)) M =
      twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal A))
          ((pullback f.hom).obj M) ≫ twistedChainComplexMap f M := by
  rw [restrictTwistedChainComplexMap, Category.assoc]
  exact (twistedChainComplexMap_naturality_square _ _ _ _ M
    (TopCat.ofHom_subtypeVal_comp f hf)).symm

end Subspace

end LocalCoefficientSystem

end TauCeti
