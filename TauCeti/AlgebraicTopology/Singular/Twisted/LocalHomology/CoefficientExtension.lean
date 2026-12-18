/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.System
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.AlgebraicTopology.LocalCoefficient.Chart
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall

/-!
# Coefficient extension in twisted local homology

Let `M` be a Hausdorff space modelled on a real normed space `E`, a topological manifold without
boundary, and let `L` be a local system of modules over `ℤ` on `M`, which need not be constant.
At a point `x`, a coefficient `ℓ` in the fibre `L_x` and an integral class `[c]` of the local
homology `Hₖ(M, M ∖ {x}; ℤ)` give a class `[c · ℓ]` of `Hₖ(M, M ∖ {x}; L)`: identify `L` near `x`
with a constant system, by transport along paths for instance, multiply the integral chain `c` by
the image of `ℓ`, and use excision. This is the coefficient extension

`L_x ⊗ Hₖ(M, M ∖ {x}; ℤ) ⟶ Hₖ(M, M ∖ {x}; L)`, `ℓ ⊗ [c] ↦ [c · ℓ]`

(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyCoefficientExtension`).

* It does not depend on the identification with a constant system: through any identification
  `e` on an open neighbourhood of `x` with the constant system on `N`, it is the coefficient map
  `ℤ ⟶ N`, `1 ↦ e ℓ`, followed by the change of coefficients along `e`
  (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyCoefficientExtension_tmul`).
* For a constant system it is the coefficient extension of ordinary local homology
  (`TauCeti.localHomologyCoefficientExtension`), read in twisted homology
  (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyCoefficientExtension_constantFunctor_tmul`).
* It is compatible with transport along path classes, of `L`, of integral local homology and of
  twisted local homology
  (`LocalCoefficientSystem.twistedLocalHomologyTransport_twistedLocalHomologyCoefficientExtension`).
* On a manifold of dimension `d` it is bijective in degree `d`
  (`TauCeti.LocalCoefficientSystem.bijective_twistedLocalHomologyCoefficientExtension`), since
  `H_d(M, M ∖ {x}; ℤ)` is infinite cyclic and the oriented local homology isomorphism
  `H_d(M, M ∖ {x}; N) ≅ N` is natural in the coefficients
  (`TauCeti.bijective_localHomologyCoefficientExtension`).

Hence the local top-homology system `T_L : x ↦ H_d(M, M ∖ {x}; L)` of `L` is the tensor product of
`L` with the integral orientation local system `o : x ↦ H_d(M, M ∖ {x}; ℤ)`
(`TauCeti.LocalCoefficientSystem.tensorLocalHomologySystemIso`), for spaces in the lowest
universe, where the monoidal structure of `ModuleCat ℤ` lives.

The integral coefficients are `ULift ℤ`, as for the integral local orientations, and the coefficient
map `ℤ ⟶ N`, `1 ↦ a`, is `TauCeti.uliftIntHom`. Since a tensor product over `ℤ` carries two
`ℤ`-module structures which are not definitionally equal, the coefficient extensions are stated
as additive maps.

## Implementation notes

The coefficient extension at `x` is defined through a chosen identification of `L` with a
constant system on an open neighbourhood of `x`. Two such identifications are compared on a
smaller neighbourhood, path-connected through `x`, where they differ by a constant isomorphism of
fibres; changing the coefficients near `x` does not depend on the neighbourhood
(`TopPair.twistedHomologyComplIsoOfRestrictIso_eq_of_subset`). Compatibility with transport is
checked along paths inside compact convex sets of charts, near which `L` is constant, using the
characterization of the transport of local homology by restrictions, and then propagated to all
path classes, which these paths generate.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations, local homology with
  coefficients in a ring) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Metric Module Set Topology
open scoped TensorProduct

universe u

namespace TauCeti

/-! ### Twisted coefficients -/

namespace LocalCoefficientSystem

section Twisted

variable {M : Type u} [TopologicalSpace M]
  (L : LocalCoefficientSystem.{0, u, u} ℤ (TopCat.of M))

/-- The coefficient extension through an identification `e` of `L` near `S` with the constant
system on `N`: the constant coefficient extension, followed by the identification of twisted
homology with constant coefficients and ordinary homology, and by the change of coefficients
along `e`. -/
private def extendOfIso {U : Set M} (hU : IsOpen U) {N : ModuleCat.{u} ℤ}
    (e : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj L ≅
      (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N))
    {S : Set M} (hS : closure S ⊆ U) (k : ℕ) (a : N) :
    localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) S k ⟶
      L.twistedLocalHomology S k :=
  TopPair.singularHomologyCoefficientMap (uliftIntHom a)
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) k ≫
    ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).inv ≫
    (TopPair.twistedHomologyComplIsoOfRestrictIso hU hS e k).inv

variable {L}

/-- The trivialized coefficient extension commutes with restriction. -/
private lemma localHomologyRestriction_comp_extendOfIso {U : Set M} (hU : IsOpen U)
    {N : ModuleCat.{u} ℤ}
    (e : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj L ≅
      (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N))
    {S T : Set M} (h : S ⊆ T) (hT : closure T ⊆ U) (k : ℕ) (a : N) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{u} ℤ)) h k ≫
        extendOfIso L hU e ((closure_mono h).trans hT) k a =
      extendOfIso L hU e hT k a ≫ L.twistedHomologyComplRestriction h k := by
  have h₁ := TopPair.singularHomologyMap_singularHomologyCoefficientMap (uliftIntHom a)
    (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 h)) k
  have h₂ := twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom
    (X := TopCat.of M) N h k
  have h₃ := twistedHomologyComplRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU hT h e k
  have h₂' : TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
        (compl_subset_compl.2 h)) N k ≫
        ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).inv =
      ((TopPair.ofSubset (Tᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).inv ≫
        ((constantFunctor (TopCat.of M)).obj N).twistedHomologyComplRestriction h k := by
    -- `rw` and `simp` cannot rewrite here: the map of pairs `ofSubsetMap (𝟙 _)` in `h₂` takes an
    -- inclusion `Tᶜ ⊆ Sᶜ` where a `MapsTo` along `𝟙 _` is expected, so the goal is not type-correct
    -- at the transparency `rw` checks it at. The chain is `Category.assoc`, `h₂`,
    -- `Iso.inv_hom_id_assoc`, composed by hand.
    refine (Iso.comp_inv_eq _).2 ?_
    exact ((Category.assoc _ _ _).trans ((congrArg _ h₂).trans (Iso.inv_hom_id_assoc _ _))).symm
  have h₃' : ((constantFunctor (TopCat.of M)).obj N).twistedHomologyComplRestriction h k ≫
        (TopPair.twistedHomologyComplIsoOfRestrictIso hU ((closure_mono h).trans hT) e k).inv =
      (TopPair.twistedHomologyComplIsoOfRestrictIso hU hT e k).inv ≫
        L.twistedHomologyComplRestriction h k := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h₃, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [localHomologyRestriction_def]
  simp only [extendOfIso, Category.assoc]
  -- Paste the squares `h₁`, `h₂'` and `h₃'`; by hand, for the same reason as in `h₂'`.
  exact ((reassoc_of% h₁) _).trans
    (congrArg (_ ≫ ·) (((reassoc_of% h₂') _).trans (congrArg (_ ≫ ·) h₃')))

/-- Composing an identification of `L` with the constant system on `N'` with a constant isomorphism
`c : N' ≅ N` does not change the trivialized coefficient extension, after transporting the
coefficient along `c`. -/
private lemma extendOfIso_trans_constant {W : Set M} (hW : IsOpen W) {N N' : ModuleCat.{u} ℤ}
    (e' : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of W, TopCat.of M))).obj L ≅
      (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of W, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N'))
    (c : N' ≅ N) {S : Set M} (hS : closure S ⊆ W) (k : ℕ) (v : N') :
    extendOfIso L hW (e' ≪≫ (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of W, TopCat.of M))).mapIso ((constantFunctor (TopCat.of M)).mapIso c)) hS k
        (c.hom v) =
      extendOfIso L hW e' hS k v := by
  let P := TopPair.ofSubset (Sᶜ : Set (TopCat.of M))
  have hof := TopPair.twistedHomologyComplIsoOfRestrictIso_hom_of_iso hW hS
    ((constantFunctor (TopCat.of M)).mapIso c) k
  -- Changing the coefficients along the constant isomorphism `c` is its coefficient map.
  have hJ : (TopPair.twistedHomologyComplIsoOfRestrictIso hW hS
      ((pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of W, TopCat.of M))).mapIso ((constantFunctor (TopCat.of M)).mapIso c)) k).inv =
      P.twistedHomologyCoefficientMap ((constantFunctor (TopCat.of M)).map c.inv) k := by
    refine Iso.inv_ext ((congrArg (· ≫ _) hof).trans ?_)
    refine (TopPair.twistedHomologyCoefficientMap_comp (P := P)
      (f := ((constantFunctor (TopCat.of M)).mapIso c).hom)
      (g := (constantFunctor (TopCat.of M)).map c.inv) (k := k)).symm.trans ?_
    exact (congrArg (P.twistedHomologyCoefficientMap · k)
      ((constantFunctor (TopCat.of M)).mapIso c).hom_inv_id).trans
      (TopPair.twistedHomologyCoefficientMap_id (P := P) (k := k) ..)
  have hc' : (P.twistedHomologyConstantIso N k).inv ≫
      P.twistedHomologyCoefficientMap ((constantFunctor (TopCat.of M)).map c.inv) k =
      P.singularHomologyCoefficientMap c.inv k ≫ (P.twistedHomologyConstantIso N' k).inv :=
    -- `rw` cannot rewrite here: the twisted homology of `P` takes a system on `P.fst`, which is
    -- `M` only after unfolding `TopPair.ofSubset`, so the goal is not type-correct at the
    -- transparency `rw` checks it at. This moves the isomorphisms of the naturality square of
    -- `twistedHomologyConstantIso` to the other sides.
    (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2
      (P.twistedHomologyConstantIso_hom_naturality c.inv k)).trans (Category.assoc _ _ _))
  simp only [extendOfIso]
  rw [TopPair.twistedHomologyComplIsoOfRestrictIso_trans, Iso.trans_inv, hJ, ← uliftIntHom_comp,
    TopPair.singularHomologyCoefficientMap_comp, Category.assoc]
  -- Substitute `hc'` and cancel `c.hom ≫ c.inv` by hand, for the same reason: the goal mentions
  -- twisted homology of `P` with the constant system on `M`. The chain is `reassoc_of% hc'`,
  -- `singularHomologyCoefficientMap_comp_assoc`, `Iso.hom_inv_id`,
  -- `singularHomologyCoefficientMap_id` and `Category.id_comp`.
  refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((reassoc_of% hc') _)).trans ?_)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans <|
    (TopPair.singularHomologyCoefficientMap_comp_assoc c.hom c.inv P k _).symm.trans <|
    (congrArg (· ≫ _) ((congrArg (P.singularHomologyCoefficientMap · k) c.hom_inv_id).trans
      (TopPair.singularHomologyCoefficientMap_id P k))).trans (Category.id_comp _)

section T1Space

variable [T1Space M]

/-- **Independence of the trivialization.** Let `W ⊆ U` be open, with every point of `W` joined to
`x` inside `W`. Then the coefficient extensions at `x` through identifications of `L` with
constant systems on `U` and on `W` agree, after transporting the coefficient along them. -/
private lemma extendOfIso_eq_of_subset {U W : Set M} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : W ⊆ U) {x : M} (hxW : x ∈ W) (hWx : ∀ y ∈ W, JoinedIn W x y) {N N' : ModuleCat.{u} ℤ}
    (e : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj L ≅
      (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N))
    (e' : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of W, TopCat.of M))).obj L ≅
      (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of W, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N'))
    (k : ℕ) (ℓ : L.obj (FundamentalGroupoid.mk x)) :
    extendOfIso L hU e (closure_singleton.subset.trans (singleton_subset_iff.2 (hWU hxW))) k
        (e.hom.app (FundamentalGroupoid.mk ⟨x, hWU hxW⟩) ℓ) =
      extendOfIso L hW e' (closure_singleton.subset.trans (singleton_subset_iff.2 hxW)) k
        (e'.hom.app (FundamentalGroupoid.mk ⟨x, hxW⟩) ℓ) := by
  -- The two identifications differ by the constant isomorphism `c : N' ≅ N` read off at `x`.
  let c : N' ≅ N := (e'.app (FundamentalGroupoid.mk ⟨x, hxW⟩)).symm ≪≫
    e.app (FundamentalGroupoid.mk ⟨x, hWU hxW⟩)
  have he : ∀ y : TopCat.of W, (e' ≪≫ (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(TopCat.of W, TopCat.of M))).mapIso ((constantFunctor (TopCat.of M)).mapIso c)).hom.app
        (FundamentalGroupoid.mk y) =
      e.hom.app (FundamentalGroupoid.mk ⟨y.val, hWU y.property⟩) := by
    intro y
    obtain ⟨γ, hγ⟩ := hWx y.val y.property
    have h₁ := map_comp_iso_hom_app e (x := ⟨x, hWU hxW⟩) (y := ⟨y.val, hWU y.property⟩) γ
      fun t ↦ hWU (hγ t)
    have h₂ := map_comp_iso_hom_app e' (x := ⟨x, hxW⟩) (y := y) γ hγ
    refine (cancel_epi (L.map (Path.Homotopic.Quotient.mk γ :
      FundamentalGroupoid.mk (X := TopCat.of M) x ⟶ FundamentalGroupoid.mk y.val))).1 ?_
    refine Eq.trans ?_ h₁.symm
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom, pullback_map_app,
      constantFunctor_map_app]
    exact ((reassoc_of% h₂) c.hom).trans
      (Iso.hom_inv_id_assoc (e'.app (FundamentalGroupoid.mk ⟨x, hxW⟩)) _)
  have hu : e.hom.app (FundamentalGroupoid.mk ⟨x, hWU hxW⟩) ℓ =
      c.hom (e'.hom.app (FundamentalGroupoid.mk ⟨x, hxW⟩) ℓ) :=
    (ConcreteCategory.congr_hom
      (Iso.hom_inv_id_assoc (e'.app (FundamentalGroupoid.mk ⟨x, hxW⟩))
        (e.hom.app (FundamentalGroupoid.mk ⟨x, hWU hxW⟩))) ℓ).symm
  have hA2 := TopPair.twistedHomologyComplIsoOfRestrictIso_eq_of_subset hU hW hWU
    (closure_singleton.subset.trans (singleton_subset_iff.2 hxW)) e _ he k
  have key (v : N) : extendOfIso L hU e
        (closure_singleton.subset.trans (singleton_subset_iff.2 (hWU hxW))) k v =
      extendOfIso L hW (e' ≪≫ (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of W, TopCat.of M))).mapIso ((constantFunctor (TopCat.of M)).mapIso c))
        (closure_singleton.subset.trans (singleton_subset_iff.2 hxW)) k v := by
    simp only [extendOfIso]
    rw [hA2]
  exact (congrArg (extendOfIso L hU e
    (closure_singleton.subset.trans (singleton_subset_iff.2 (hWU hxW))) k) hu).trans
    ((key _).trans (extendOfIso_trans_constant hW e' c
      (closure_singleton.subset.trans (singleton_subset_iff.2 hxW)) k _))

section Chart

variable (L) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- An identification of `L` with a constant system on an open neighbourhood of `x`. -/
private structure LocalTrivialization (x : M) where
  /-- The open neighbourhood. -/
  U : Set M
  isOpen : IsOpen U
  mem : x ∈ U
  /-- The fibre of the constant system. -/
  N : ModuleCat.{u} ℤ
  /-- The identification. -/
  iso : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(TopCat.of U, TopCat.of M))).obj L ≅
    (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N)

omit [T1Space M] in
variable (E) in
include E in
private lemma nonempty_localTrivialization (x : M) : Nonempty (LocalTrivialization L x) := by
  obtain ⟨W, hW, hxW, -, -, N, ⟨e⟩⟩ := exists_iso_constant_of_mem L E isOpen_univ (mem_univ x)
  exact ⟨⟨W, hW, hxW, N, e⟩⟩

variable (E) in
/-- **Coefficient extension in twisted local homology.** For a local system `L` of modules over
`ℤ` on a manifold `M` and a point `x`, the map `L_x ⊗ Hₖ(M, M ∖ {x}; ℤ) ⟶ Hₖ(M, M ∖ {x}; L)`
sending `ℓ ⊗ [c]` to `[c · ℓ]`: identify `L` near `x` with the constant system at a fibre `N`,
multiply the integral class `c` by the image of `ℓ` in `N`, and change the coefficients back.
It does not depend on the identification
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyCoefficientExtension_tmul`). It is stated
as an additive map, since the two `ℤ`-module structures of a tensor product over `ℤ` are not
definitionally equal. -/
def twistedLocalHomologyCoefficientExtension (k : ℕ) (x : M) :
    L.obj (FundamentalGroupoid.mk x) ⊗[ℤ]
        localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) ({x} : Set M) k →+
      L.twistedLocalHomology {x} k :=
  let t := Classical.choice (nonempty_localTrivialization L E x)
  ((TopPair.twistedHomologyComplIsoOfRestrictIso t.isOpen
      (closure_singleton.subset.trans (singleton_subset_iff.2 t.mem)) t.iso
        k).inv.hom.toAddMonoidHom.comp
      (TopPair.twistedHomologyConstantIso
        (TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M))) t.N k).inv.hom.toAddMonoidHom).comp
    ((localHomologyCoefficientExtension t.N ({x} : Set M) k).comp
      (TensorProduct.map (t.iso.hom.app (FundamentalGroupoid.mk ⟨x, t.mem⟩)).hom
        LinearMap.id).toAddMonoidHom)

/-- **Coefficient extension through any identification with a constant system.** If `e`
identifies `L` on an open neighbourhood `U` of `x` with the constant system on `N`, the coefficient
extension sends `ℓ ⊗ c` to the image of `c` under the map of coefficients `ℤ ⟶ N`, `1 ↦ e ℓ`,
followed by the identification of homology with constant coefficients and twisted homology and
by the change of coefficients along `e`. In particular the result does not depend on `U`, `N` or
`e`. -/
theorem twistedLocalHomologyCoefficientExtension_tmul {U : Set M} (hU : IsOpen U)
    {N : ModuleCat.{u} ℤ}
    (e : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj L ≅
      (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N))
    {x : M} (hx : x ∈ U) (k : ℕ) (ℓ : L.obj (FundamentalGroupoid.mk x))
    (c : localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) ({x} : Set M) k) :
    L.twistedLocalHomologyCoefficientExtension E k x (ℓ ⊗ₜ c) =
      (TopPair.twistedHomologyComplIsoOfRestrictIso hU
          (closure_singleton.subset.trans (singleton_subset_iff.2 hx)) e k).inv.hom
        ((TopPair.twistedHomologyConstantIso
            (TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M))) N k).inv.hom
          ((TopPair.singularHomologyCoefficientMap
            (uliftIntHom (e.hom.app (FundamentalGroupoid.mk ⟨x, hx⟩) ℓ))
            (TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M))) k).hom c)) := by
  let t := Classical.choice (nonempty_localTrivialization L E x)
  obtain ⟨W, hW, hxW, hWV, hWx, N', ⟨e'⟩⟩ :=
    exists_iso_constant_of_mem L E (t.isOpen.inter hU) ⟨t.mem, hx⟩
  have key := (extendOfIso_eq_of_subset t.isOpen hW (hWV.trans inter_subset_left) hxW hWx t.iso e'
    k ℓ).trans (extendOfIso_eq_of_subset hU hW (hWV.trans inter_subset_right) hxW hWx e e' k ℓ).symm
  refine Eq.trans ?_ (congrArg (fun f ↦ f.hom c) key)
  -- By definition, the coefficient extension at `ℓ ⊗ c` is the constant coefficient extension of
  -- `t.iso ℓ ⊗ c` followed by the two isomorphisms, for the chosen trivialization `t`.
  exact congrArg (fun v ↦ (TopPair.twistedHomologyComplIsoOfRestrictIso t.isOpen
      (closure_singleton.subset.trans (singleton_subset_iff.2 t.mem)) t.iso k).inv.hom
    ((TopPair.twistedHomologyConstantIso (TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M)))
      t.N k).inv.hom v)) (localHomologyCoefficientExtension_tmul t.N ({x} : Set M) k _ c)

/-- The coefficient extension through an identification with a constant system, as a
trivialized coefficient extension. -/
private lemma twistedLocalHomologyCoefficientExtension_tmul_eq_extendOfIso {U : Set M}
    (hU : IsOpen U) {N : ModuleCat.{u} ℤ}
    (e : (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj L ≅
      (pullback (R := ℤ) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N))
    {x : M} (hx : x ∈ U) (k : ℕ) (ℓ : L.obj (FundamentalGroupoid.mk x))
    (c : localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) ({x} : Set M) k) :
    L.twistedLocalHomologyCoefficientExtension E k x (ℓ ⊗ₜ c) =
      (extendOfIso L hU e (closure_singleton.subset.trans (singleton_subset_iff.2 hx)) k
        (e.hom.app (FundamentalGroupoid.mk ⟨x, hx⟩) ℓ)).hom c :=
  L.twistedLocalHomologyCoefficientExtension_tmul hU e hx k ℓ c

omit L in
/-- **Coefficient extension for a constant system.** For the constant system with fibre `N`, the
coefficient extension is the coefficient extension of local homology with constant coefficients,
read in twisted homology. -/
theorem twistedLocalHomologyCoefficientExtension_constantFunctor_tmul (N : ModuleCat.{u} ℤ)
    (k : ℕ) (x : M) (a : N)
    (c : localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) ({x} : Set M) k) :
    ((constantFunctor (TopCat.of M)).obj N).twistedLocalHomologyCoefficientExtension E k x
        (a ⊗ₜ c) =
      (TopPair.twistedHomologyConstantIso (TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M)))
        N k).inv.hom (localHomologyCoefficientExtension N ({x} : Set M) k (a ⊗ₜ c)) := by
  -- Changing the coefficients along the identity changes nothing.
  have h := TopPair.twistedHomologyComplIsoOfRestrictIso_hom_of_iso isOpen_univ
    (subset_univ (closure ({x} : Set (TopCat.of M))))
    (Iso.refl ((constantFunctor (TopCat.of M)).obj N)) k
  rw [Functor.mapIso_refl] at h
  have hI := (Iso.inv_eq_inv _ (Iso.refl _)).2
    (h.trans (TopPair.twistedHomologyCoefficientMap_id (k := k) ..))
  refine (((constantFunctor (TopCat.of M)).obj N).twistedLocalHomologyCoefficientExtension_tmul
    isOpen_univ (Iso.refl _) (mem_univ x) k a c).trans ((ConcreteCategory.congr_hom hI _).trans ?_)
  -- `hI` removes the change of coefficients along the identity. What remains is the constant
  -- coefficient extension of `a ⊗ c`, since the identity of the constant system fixes `a`;
  -- `rw` cannot reach these terms, which are type-correct only up to unfolding
  -- `TopPair.ofSubset`, so the identities are removed by `exact`.
  exact congrArg (TopPair.twistedHomologyConstantIso
      (TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M))) N k).inv.hom
    (localHomologyCoefficientExtension_tmul N ({x} : Set M) k a c).symm

end Chart

end T1Space

section Transport

variable (L) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] [T2Space M]
  [FiniteDimensional ℝ E]

/-- Compatibility of the coefficient extension with transport along a path inside a compact
convex set of a chart. -/
private lemma twistedLocalHomologyTransport_coefficientExtension_mk
    (φ : OpenPartialHomeomorph M E) {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) {x y : M} (γ : Path x y) (hγ : ∀ t, γ t ∈ φ.symm '' K) (k : ℕ)
    (ℓ : L.obj (FundamentalGroupoid.mk x))
    (c : localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) ({x} : Set M) k) :
    L.twistedLocalHomologyTransport E k
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk (X := TopCat.of M) x ⟶
          FundamentalGroupoid.mk y)
        (L.twistedLocalHomologyCoefficientExtension E k x (ℓ ⊗ₜ c)) =
      L.twistedLocalHomologyCoefficientExtension E k y
        (L.map (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk (X := TopCat.of M) x ⟶
          FundamentalGroupoid.mk y) ℓ ⊗ₜ
          localHomologyTransport (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) M E k
            (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)
            c) := by
  obtain ⟨z, hzK, hzx⟩ := γ.source ▸ hγ 0
  obtain ⟨U, hU, hKU, N, ⟨e⟩⟩ :=
    exists_iso_constant_of_isCompact L φ (hK.starConvex hzK) hKc hKφ hzK
  have hSU : φ.symm '' K ⊆ U := subset_closure.trans hKU
  have hxS : x ∈ φ.symm '' K := γ.source ▸ hγ 0
  have hyS : y ∈ φ.symm '' K := γ.target ▸ hγ 1
  have hxU : x ∈ U := hSU hxS
  have hyU : y ∈ U := hSU hyS
  have hx : x ∈ φ.source := hzx ▸ φ.map_target (hKφ hzK)
  have hxK : φ x ∈ K := by rw [← hzx, φ.right_inv (hKφ hzK)]; exact hzK
  -- Write `c` as the restriction of a class along `φ.symm '' K`, which the transport carries to
  -- the restriction at `y`.
  have hiso := isIso_localHomologyRestriction_symm_image (A := ModuleCat.{u} ℤ)
    (ModuleCat.of ℤ (ULift.{u} ℤ)) φ (hK.starConvex hxK) hKc hKφ hx hxK k
  obtain ⟨c', rfl⟩ : ∃ c', localHomologyRestriction (ModuleCat.of ℤ (ULift.{u} ℤ))
      (singleton_subset_iff.2 hxS) k c' = c :=
    ((ConcreteCategory.bijective_of_isIso _).2 c)
  -- `e` is invariant under transport along `γ`, applied to `ℓ`. The composite in
  -- `map_comp_iso_hom_app` passes through the fibre of the pullback of `L`, a fibre of `L` only up
  -- to unfolding `pullback`, so `ConcreteCategory.comp_apply` is applied by unification.
  have he : e.hom.app (FundamentalGroupoid.mk ⟨y, hyU⟩)
        (L.map (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk (X := TopCat.of M) x ⟶
          FundamentalGroupoid.mk y) ℓ) =
      e.hom.app (FundamentalGroupoid.mk ⟨x, hxU⟩) ℓ :=
    (ConcreteCategory.comp_apply _ _ ℓ).symm.trans (ConcreteCategory.congr_hom
      (map_comp_iso_hom_app e (x := ⟨x, hxU⟩) (y := ⟨y, hyU⟩) γ fun t ↦ hSU (hγ t)) ℓ)
  have key (a : N) : L.twistedLocalHomologyTransport E k
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk (X := TopCat.of M) x ⟶
          FundamentalGroupoid.mk y)
        ((extendOfIso L hU e (closure_singleton.subset.trans (singleton_subset_iff.2 hxU)) k a).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{u} ℤ)) (singleton_subset_iff.2 hxS) k
            c')) =
      (extendOfIso L hU e (closure_singleton.subset.trans (singleton_subset_iff.2 hyU)) k a).hom
        (localHomologyTransport (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) M E k
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{u} ℤ)) (singleton_subset_iff.2 hxS) k
            c')) := by
    have hrx := ConcreteCategory.congr_hom
      (localHomologyRestriction_comp_extendOfIso hU e (singleton_subset_iff.2 hxS) hKU k a) c'
    have hry := ConcreteCategory.congr_hom
      (localHomologyRestriction_comp_extendOfIso hU e (singleton_subset_iff.2 hyS) hKU k a) c'
    have hO := ConcreteCategory.congr_hom (localHomologyRestriction_comp_localHomologyTransport
      (ModuleCat.of ℤ (ULift.{u} ℤ)) φ hK hKc hKφ γ hγ k) c'
    simp only [ConcreteCategory.comp_apply] at hrx hry hO
    rw [hO, hry, ← twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport_apply L φ hK
      hKc hKφ γ hγ k, ← hrx]
  rw [twistedLocalHomologyCoefficientExtension_tmul_eq_extendOfIso L hU e hxU,
    twistedLocalHomologyCoefficientExtension_tmul_eq_extendOfIso L hU e hyU]
  exact (key _).trans (congrArg (fun a ↦ (extendOfIso L hU e
    (closure_singleton.subset.trans (singleton_subset_iff.2 hyU)) k a).hom _) he.symm)

/-- **The coefficient extension is compatible with transport.** Transport of twisted local
homology along a path class `f` from `x` to `y` carries the coefficient extension of `ℓ ⊗ c` to
that of the transported coefficient `L f ℓ` and the transported integral class: the coefficient
extensions form a natural transformation from `L ⊗ o` to the local homology system of `L`, where
`o` is the integral local homology system. -/
theorem twistedLocalHomologyTransport_twistedLocalHomologyCoefficientExtension (k : ℕ)
    {x y : FundamentalGroupoid (TopCat.of M)} (f : x ⟶ y) (ℓ : L.obj x)
    (c : localHomology (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) ({x.as} : Set M)
      k) :
    L.twistedLocalHomologyTransport E k f
        (L.twistedLocalHomologyCoefficientExtension E k x.as (ℓ ⊗ₜ c)) =
      L.twistedLocalHomologyCoefficientExtension E k y.as
        (L.map f ℓ ⊗ₜ
          localHomologyTransport (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) M E k f
            c) := by
  let T := L.twistedLocalHomologySystem E k
  let O := localHomologySystem (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) M E k
  have hinv {F : FundamentalGroupoid (TopCat.of M) ⥤ ModuleCat.{u} ℤ} {a b} (g : a ⟶ b)
      (v : F.obj b) : F.map g (F.map (Groupoid.inv g) v) = v := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, Groupoid.inv_comp,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  have hinv' {F : FundamentalGroupoid (TopCat.of M) ⥤ ModuleCat.{u} ℤ} {a b} (g : a ⟶ b)
      (v : F.obj a) : F.map (Groupoid.inv g) (F.map g v) = v := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, Groupoid.comp_inv,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  -- Closed chart balls about the points of `M` cover it by neighbourhoods.
  have hr (z : M) := (chartAt E z).exists_symm_image_closedBall_subset (mem_chart_source E z)
    Filter.univ_mem
  choose r _ hrt _ hrn using hr
  refine FundamentalGroupoid.hom_induction (X := TopCat.of M)
    (U := fun z ↦ (chartAt E z).symm '' Metric.closedBall (chartAt E z z) (r z))
    (fun z ↦ ⟨z, hrn z⟩)
    (motive := fun a b g ↦ ∀ (ℓ : L.obj a) (c : localHomology (A := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ({a.as} : Set M) k),
      T.map g (L.twistedLocalHomologyCoefficientExtension E k a.as (ℓ ⊗ₜ c)) =
        L.twistedLocalHomologyCoefficientExtension E k b.as (L.map g ℓ ⊗ₜ O.map g c))
    ?_ ?_ (fun z a b γ hγ ↦ twistedLocalHomologyTransport_coefficientExtension_mk L (chartAt E z)
      (convex_closedBall _ _) (isCompact_closedBall _ _) (hrt z) γ hγ k) f ℓ c
  · intro a b g hg ℓ c
    have h₁ : L.twistedLocalHomologyCoefficientExtension E k b.as (ℓ ⊗ₜ c) =
        T.map g (L.twistedLocalHomologyCoefficientExtension E k a.as
          (L.map (Groupoid.inv g) ℓ ⊗ₜ O.map (Groupoid.inv g) c)) := by
      refine (Eq.trans ?_ (hg (L.map (Groupoid.inv g) ℓ) (O.map (Groupoid.inv g) c)).symm)
      congr 2
      · exact (hinv (F := L) g ℓ).symm
      · exact (hinv (F := O) g c).symm
    exact (congrArg (T.map (Groupoid.inv g)) h₁).trans (hinv' (F := T) g _)
  · intro a b d g g' hg hg' ℓ c
    refine (ConcreteCategory.congr_hom (T.map_comp g g') _).trans
      ((congrArg (T.map g') (hg ℓ c)).trans ((hg' _ _).trans ?_))
    congr 2
    · exact (ConcreteCategory.congr_hom (L.map_comp g g') ℓ).symm
    · exact (ConcreteCategory.congr_hom (O.map_comp g g') c).symm

/-- **The coefficient extension is bijective in the top degree.** On a manifold `M` of dimension
`d`, the coefficient extension `L_x ⊗ H_d(M, M ∖ {x}; ℤ) ⟶ H_d(M, M ∖ {x}; L)` is an isomorphism
for every local system `L` of modules over `ℤ`. -/
theorem bijective_twistedLocalHomologyCoefficientExtension {d : ℕ} (hd : finrank ℝ E = d)
    (x : M) : Function.Bijective (L.twistedLocalHomologyCoefficientExtension E d x) := by
  let t := Classical.choice (nonempty_localTrivialization L E x)
  let ex := (t.iso.app (FundamentalGroupoid.mk ⟨x, t.mem⟩)).toLinearEquiv
  have hmap : ⇑(TensorProduct.map (t.iso.hom.app (FundamentalGroupoid.mk ⟨x, t.mem⟩)).hom
      (LinearMap.id (R := ℤ) (M := localHomology (A := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) ({x} : Set M) d))) =
      ⇑(TensorProduct.congr ex (LinearEquiv.refl _ _)) := by
    rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr,
      Iso.toLinearMap_toLinearEquiv, Iso.app_hom, LinearEquiv.refl_toLinearMap]
  -- The coefficient extension is defined through the chosen trivialization `t`, as the composite
  -- of `t ⊗ id`, the constant coefficient extension and two isomorphisms.
  unfold twistedLocalHomologyCoefficientExtension
  simp only [AddMonoidHom.coe_comp]
  refine (((TopPair.twistedHomologyComplIsoOfRestrictIso t.isOpen
      (closure_singleton.subset.trans (singleton_subset_iff.2 t.mem)) t.iso
        d).symm.toLinearEquiv.bijective).comp
      ((TopPair.twistedHomologyConstantIso (TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M)))
        t.N d).symm.toLinearEquiv.bijective)).comp
    ((bijective_localHomologyCoefficientExtension t.N hd x).comp ?_)
  exact hmap ▸ (TensorProduct.congr ex (LinearEquiv.refl _ _)).bijective

end Transport

end Twisted

/-! ### The natural isomorphism `T_L ≅ L ⊗ o` -/

section Lowest

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] (L : LocalCoefficientSystem.{0, 0, 0} ℤ (TopCat.of M))
  {d : ℕ}

open MonoidalCategory

/-- The component at `x` of the identification `L ⊗ o ≅ T_L`: the coefficient extension, which is
bijective in the top degree. -/
private def tensorLocalHomologySystemEquiv (hd : finrank ℝ E = d)
    (x : FundamentalGroupoid (TopCat.of M)) :
    ((L ⊗ localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d).obj x :
        Type) ≃ₗ[ℤ] (L.twistedLocalHomologySystem E d).obj x :=
  (AddEquiv.ofBijective (L.twistedLocalHomologyCoefficientExtension E d x.as)
    (L.bijective_twistedLocalHomologyCoefficientExtension hd x.as)).toIntLinearEquiv

/-- **The local top-homology system of a local system is its tensor product with the orientation
system.** On a manifold `M` of dimension `d`, for every local system `L` of modules over `ℤ`, the
coefficient extensions `ℓ ⊗ [c] ↦ [c · ℓ]` form a natural isomorphism from `L ⊗ o`, where `o` is
the integral orientation local system `x ↦ H_d(M, M ∖ {x}; ℤ)`, to the local top-homology system
`x ↦ H_d(M, M ∖ {x}; L)` of `L`. The spaces lie in the lowest universe, where the monoidal
structure of `ModuleCat ℤ` lives. -/
def tensorLocalHomologySystemIso (hd : finrank ℝ E = d) :
    L ⊗ localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d ≅
      L.twistedLocalHomologySystem E d :=
  NatIso.ofComponents (fun x ↦ (tensorLocalHomologySystemEquiv L hd x).toModuleIso) (by
    intro x y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    -- The functor-category tensor and `ModuleCat` composition hide the pure tensor from
    -- rewriting. Read this component equation as an equality in the underlying modules.
    change L.twistedLocalHomologyCoefficientExtension E d y.as (L.map f a ⊗ₜ
        localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E d f b) =
      L.twistedLocalHomologyTransport E d f
        (L.twistedLocalHomologyCoefficientExtension E d x.as (a ⊗ₜ b))
    exact (L.twistedLocalHomologyTransport_twistedLocalHomologyCoefficientExtension d f a b).symm)

/-- The identification `L ⊗ o ≅ T_L` is the coefficient extension. -/
theorem tensorLocalHomologySystemIso_hom_app_tmul (hd : finrank ℝ E = d)
    (x : FundamentalGroupoid (TopCat.of M)) (a : L.obj x)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x.as} : Set M)
      d) :
    ((L.tensorLocalHomologySystemIso hd).hom.app x).hom (a ⊗ₜ b) =
      L.twistedLocalHomologyCoefficientExtension E d x.as (a ⊗ₜ b) :=
  -- As in `TauCeti.localHomologySystemTensorSelfIso_hom_app_tmul`, the domain is the
  -- functor-category tensor, which is a tensor product of modules only after unfolding.
  (rfl)

end Lowest

end LocalCoefficientSystem

end TauCeti
