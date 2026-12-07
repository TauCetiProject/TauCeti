/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.CompactApproximation
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding
public import TauCeti.Topology.Category.TopCat.Compact
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Singular homology of a fibration over an approximated space

Let `F` be a sequence of spaces with a cocone `gₙ : Fₙ → X`, for instance the distance cuts `𝓛ⁿM`
of a Riemannian manifold `M`, mapped into its free loop space `X = 𝓛M` by the closed broken
geodesics `geoⁿ`, and let `p : E → X` be a Serre fibration. Its restrictions to the stages are the
base changes `Eₙ = Fₙ ×_X E` of `p` along the legs, which form a cocone over the base change of the
sequence with apex `E` (`CategoryTheory.Limits.Cocone.pullback`). This file shows that the singular
homology of the total space is the colimit of the singular homologies of these restrictions,

`Hₘ(E; V) = colimₙ Hₘ(Fₙ ×_X E; V)`,

with coefficients in any module, as soon as the map `colim Fₙ → X` from the colimit of the sequence
in `TopCat` is a weak homotopy equivalence and the maps from the stages to the colimit are
embeddings of `T1` spaces
(`TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsColimit`). This holds when the stages are
`T1` spaces, the maps of the sequence are closed embeddings, and the cocone approximates `X`
coherently on compact sets
(`TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox`), which is the case
of the broken-geodesic approximation of the free loop space.

The proof does not approximate `E` on compact sets directly: the coherent approximation of `X`
controls the homotopies only pointwise, not continuously over a compact family, so they cannot be
lifted to `E` along `p`. Instead the base change `E_∞ = colim Fₙ ×_X E` of `p` along the weak
homotopy equivalence `colim Fₙ → X` is used.

* Its projection to `E` is a weak homotopy equivalence, since `p` is a Serre fibration
  (`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`), hence an isomorphism on singular
  homology.
* It is approximated by the `Eₙ` on compact sets with constant homotopies: a compact subset of
  `E_∞` projects to a compact subset of the colimit, which lies in a single stage `Fₙ`
  (`TauCeti.TopCat.exists_lift_of_compactSpace`), and so the compact subset lies in `Eₙ`. So
  `Hₘ(E_∞; V)` is the colimit of the `Hₘ(Eₙ; V)`
  (`TauCeti.isColimitMapCoconeSingularHomologyOfCompactApprox`).

The composite `Eₙ → E_∞ → E` is the projection `Eₙ → E`, which gives the statement.

For the free loop space this is the topological half of the direct-limit form of the fibration
theorem of Barraud, Damian, Humilière and Oancea (Proposition 13.2.3 of their book). There the DG
Morse homology of `𝓛M` with coefficients in the chains on the fibre of `p` is defined as a colimit
over the finite-dimensional approximations, and the fibration theorem on each approximation
identifies its term with the homology of the restriction of `p` to that stage.

## Main results

* `TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsColimit`: the singular homology of the
  total space of a Serre fibration over the apex of a cocone whose map from the colimit is a weak
  homotopy equivalence is the colimit of the singular homologies of its restrictions to the stages.
* `TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox`: the same for a
  sequence of closed embeddings of `T1` spaces with a cocone approximating its apex coherently on
  compact sets.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2 (Proposition 13.2.3).
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry
  and topology*, IRMA Lect. Math. Theor. Phys. 24 (2015), §11.2, Proposition 11.2.4.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology

universe u

namespace TauCeti

variable {A : Type u} [Ring A] (M : ModuleCat.{u} A) (n : ℕ)

section Sequential

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c) (d : Cocone F) {E : TopCat.{u}}
  (p : E ⟶ d.pt)

/-- The base change `E_∞ = colim Fₙ ×_X E` of `p : E ⟶ X` along the map `colim Fₙ → X` induced by a
cocone `d` with apex `X`, as the apex of a cocone over the base changes `Fₙ ×_X E` of `p` along the
legs of `d`, with the legs `(x, e) ↦ (c.ι.app n x, e)`. -/
private def pullbackDescCocone : Cocone (d.pullbackFunctor p) where
  pt := TopCat.of {x : c.pt × E // hc.desc d x.1 = p x.2}
  ι :=
    { app k := TopCat.ofHom
        ⟨fun x ↦ ⟨(c.ι.app k x.val.1, x.val.2),
            (ConcreteCategory.congr_hom (hc.fac d k) x.val.1).trans x.property⟩,
          (by fun_prop : Continuous fun x : {x : F.obj k × E // d.ι.app k x.1 = p x.2} ↦
            (c.ι.app k x.val.1, x.val.2)).subtype_mk _⟩
      naturality k k' f := by
        ext x
        exact Subtype.ext (Prod.ext (c.w_apply f x.val.1) rfl) }

variable [∀ k, T1Space (F.obj k)] (hι : ∀ k, IsEmbedding (c.ι.app k))
include hι

/-- Every compact subset of the base change `colim Fₙ ×_X E` lies in a single stage
`Fₙ ×_X E`. -/
private lemma exists_pullbackDescCocone_ι_app_comp_eq (K : Set (pullbackDescCocone hc d p).pt)
    (hK : IsCompact K) :
    ∃ (k : ℕ) (e : C(K, (d.pullbackFunctor p).obj k)),
      ((pullbackDescCocone hc d p).ι.app k).hom.comp e = ContinuousMap.subtypeVal K := by
  have := isCompact_iff_compactSpace.1 hK
  -- The projection of `K` to the colimit lifts to a stage `k`.
  obtain ⟨k, g, hg⟩ := TopCat.exists_lift_of_compactSpace hc hι
    (⟨fun x : K ↦ x.val.val.1, by fun_prop⟩ : C(K, c.pt))
  have hg' (x : K) : c.ι.app k (g x) = x.val.val.1 := ContinuousMap.congr_fun hg x
  refine ⟨k, ⟨fun x ↦ ⟨(g x, x.val.val.2), ?_⟩, ?_⟩, ?_⟩
  · -- The lift lies over the same point of `X` as the point of `E`.
    exact (ConcreteCategory.congr_hom (hc.fac d k) (g x)).symm.trans
      ((congrArg (hc.desc d) (hg' x)).trans x.val.property)
  · exact (by fun_prop : Continuous fun x : K ↦ (g x, x.val.val.2)).subtype_mk _
  · ext x
    exact Subtype.ext (Prod.ext (hg' x) rfl)

/-- A compact subset `K` of a stage `Fⱼ ×_X E` and a compact subset `L` of `colim Fₙ ×_X E`
containing its image map to a later stage `Fₘ ×_X E`, by a map that agrees on `K` with the map of
the base change of the sequence. -/
private lemma exists_comp_pullbackDescCocone_ι_app_eq (j : ℕ)
    (K : Set ((d.pullbackFunctor p).obj j)) (L : Set (pullbackDescCocone hc d p).pt)
    (hL : IsCompact L) (hKL : Set.MapsTo ((pullbackDescCocone hc d p).ι.app j) K L) :
    ∃ (m : ℕ) (f : j ⟶ m) (e : C(L, (d.pullbackFunctor p).obj m)),
      e.comp ⟨hKL.restrict, ((pullbackDescCocone hc d p).ι.app j).hom.continuous.restrict hKL⟩ =
        ((d.pullbackFunctor p).map f).hom.comp (ContinuousMap.subtypeVal K) := by
  -- `L` lies in a single stage `i`, and so in the stage `m = max i j`.
  obtain ⟨i, e, he⟩ := exists_pullbackDescCocone_ι_app_comp_eq hc d p hι L hL
  let a : i ⟶ max i j := homOfLE (le_max_left i j)
  let f : j ⟶ max i j := homOfLE (le_max_right i j)
  refine ⟨max i j, f, ((d.pullbackFunctor p).map a).hom.comp e, ?_⟩
  ext x
  refine Subtype.ext (Prod.ext ?_ ?_)
  · -- On `K`, both maps are read back through the injective `c.ι.app m`: both sides are
    -- `c.ι.app j x`, by the compatibility of the legs of `c` with the maps of `F`.
    refine (hι (max i j)).injective
      ((c.w_apply a _).trans (Eq.trans ?_ (c.w_apply f x.val.val.1).symm))
    exact congrArg (fun y ↦ y.val.1) (ContinuousMap.congr_fun he ⟨_, hKL x.property⟩)
  · -- The point of `E` is kept.
    exact congrArg (fun y ↦ y.val.2) (ContinuousMap.congr_fun he ⟨_, hKL x.property⟩)

/-- The base change `colim Fₙ ×_X E` has the colimit of the singular homologies of the stages
`Fₙ ×_X E` as its singular homology. -/
private def isColimitMapCoconeSingularHomologyPullbackDescCocone :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).mapCocone
      (pullbackDescCocone hc d p)) :=
  isColimitMapCoconeSingularHomologyOfCompactApprox M n _
    (fun K hK ↦
      let ⟨k, e, he⟩ := exists_pullbackDescCocone_ι_app_comp_eq hc d p hι K hK
      ⟨k, e, he ▸ ContinuousMap.Homotopic.refl _⟩)
    fun j K L _ hL hKL ↦
      let ⟨m, f, e, he⟩ := exists_comp_pullbackDescCocone_ι_app_eq hc d p hι j K L hL hKL
      ⟨m, f, e, he ▸ ContinuousMap.Homotopic.refl _⟩

variable {p} in
/-- **Singular homology of a fibration over a space weakly equivalent to a sequential colimit.**
Let `F` be a sequence of `T1` spaces with a colimit `c` whose maps from the stages are embeddings,
and `d` a cocone over `F` such that the induced map `colim Fₙ → X` to its apex is a weak homotopy
equivalence. Then for every Serre fibration `p : E ⟶ X`, the singular homology of `E`, with
coefficients in a module, is the colimit of the singular homologies of the restrictions
`Fₙ ×_X E` of `p` to the stages. -/
def isColimitMapCoconeSingularHomologyPullbackOfIsColimit
    (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence) (hp : TopCat.serreFibrations p) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).mapCocone (d.pullback p)) :=
  -- The projection `colim Fₙ ×_X E → E` is a weak homotopy equivalence, as the base change of a
  -- weak homotopy equivalence along a Serre fibration.
  have hq : IsIso (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map
      (TopCat.pullbackSnd (hc.desc d) p)) :=
    (TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hd).isIso_singularHomologyMap M n
  -- The leg `Fₙ ×_X E → colim Fₙ ×_X E` followed by the projection is the projection.
  IsColimit.ofIsoColimit (isColimitMapCoconeSingularHomologyPullbackDescCocone M n hc d p hι)
    (Cocone.ext (@asIso _ _ _ _ _ hq) fun k ↦
      (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map_comp _ _).symm.trans
        (congrArg _ (TopCat.ext fun _ ↦ rfl :
          (pullbackDescCocone hc d p).ι.app k ≫ TopCat.pullbackSnd (hc.desc d) p =
            (d.pullback p).ι.app k)))

end Sequential

/-- **Singular homology of a fibration over a coherently approximated space.** Let `F` be a
sequence of `T1` spaces whose maps are closed embeddings, and `d` a cocone over `F` which
approximates its apex `X` coherently on compact sets, such as the closed broken geodesics in the
free loop space. Then for every Serre fibration `p : E ⟶ X`, the singular homology of `E`, with
coefficients in a module, is the colimit of the singular homologies of the restrictions
`Fₙ ×_X E` of `p` to the stages. -/
def isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox {F : ℕ ⥤ TopCat.{u}}
    [∀ k, T1Space (F.obj k)] (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ)))
    {d : Cocone F} (hd : d.IsCoherentCompactApprox) {E : TopCat.{u}} {p : E ⟶ d.pt}
    (hp : TopCat.serreFibrations p) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).mapCocone (d.pullback p)) :=
  have hι (k : ℕ) : IsEmbedding ((colimit.cocone F).ι.app k) :=
    (TopCat.isClosedEmbedding_ι_of_isColimit_of_succ hF (colimit.isColimit F) k).isEmbedding
  isColimitMapCoconeSingularHomologyPullbackOfIsColimit M n (colimit.isColimit F) d hι
    (TopCat.isWeakHomotopyEquivalence_desc_of_isColimit (colimit.isColimit F) hι hd) hp

end TauCeti
