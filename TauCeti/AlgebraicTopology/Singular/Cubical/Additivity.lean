/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import TauCeti.AlgebraicTopology.Singular.Cubical.ChainComplex
public import TauCeti.Topology.ContinuousMap.CodRestrict

/-!
# Additivity of normalized cubical chains along path components

Let `κ : X → ι` be a function that is constant along paths, such as the path component of a point,
or the path component of its image under a continuous map `p : X → B`. A singular cube is path
connected, so `κ` is constant on it, and the cube is a cube of exactly one of the pieces
`κ ⁻¹' {i}`. Hence the normalized cubical chain complex of `X` is the coproduct of the normalized
cubical chain complexes of the pieces, with the push-forwards along the inclusions as the cofan
legs (`TauCeti.isColimitCofanNormalizedCubicalChainComplex`). No openness or closedness of the
pieces is needed: the topology of a piece is the subspace topology, and a cube with values in a
piece is continuous into it. So `X` need not be the disjoint union of the pieces as a space, which
is the situation of the additivity of relative cubical homology
(`TopPair.isColimitCofanCubicalHomologyOfIsColimit`).

For the fibres of a map over the path components of its base, this splits the chains of the total
space into the chains over the components, which is how a statement about a path-connected base
extends to an arbitrary base.

## Main results

* `TauCeti.isColimitCofanNormalizedCubicalChain`: in each dimension, the normalized cubical chains
  of `X` are the coproduct of those of the pieces `κ ⁻¹' {i}`.
* `TauCeti.isColimitCofanNormalizedCubicalChainComplex`: the same for the chain complexes.
* `TauCeti.isSplitMono_normalizedCubicalChainComplex_map_subtypeVal` and
  `TauCeti.mono_homologyMap_normalizedCubicalChainComplex_map_subtypeVal`: the chains, and the
  homology, of a union of path components are a direct summand of those of `X`.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {ι : Type*} {κ : X → ι}

namespace NormalizedCubicalChain

variable (R : Type u) [Ring R]

/-- The class of a singular cube with values in the piece `κ ⁻¹' {i}`, read as a cube of that piece
and sent along the leg of a cofan, does not depend on how the index of the piece is written. -/
private theorem inj_ofCube_codRestrict_congr {n : ℕ}
    (s : Cofan fun i ↦ ModuleCat.of R (NormalizedCubicalChain (κ ⁻¹' {i} : Set X) R n))
    (c : SingularCube X n) {i j : ι} (e : i = j) (hi : ∀ t, c t ∈ κ ⁻¹' {i})
    (hj : ∀ t, c t ∈ κ ⁻¹' {j}) :
    s.inj i (ofCube _ R (c.codRestrict _ hi)) = s.inj j (ofCube _ R (c.codRestrict _ hj)) := by
  subst e
  rfl

variable (hκ : ∀ ⦃x y : X⦄, Joined x y → κ x = κ y)

include hκ in
/-- A singular cube has values in the piece `κ ⁻¹' {i}` of its value at `0`. -/
private theorem mem_preimage_apply_zero {n : ℕ} (c : SingularCube X n)
    (t : Fin n → unitInterval) : c t ∈ κ ⁻¹' {κ (c 0)} :=
  Set.mem_singleton_iff.2 (SingularCube.apply_eq_apply_zero_of_joined κ hκ c t)

/-- The linear map out of the normalized `n`-chains of `X` determined by a cofan of the chains of
the pieces: a cube goes, through the leg of the piece containing it, to its class there. -/
private def piecesDesc {n : ℕ}
    (s : Cofan fun i ↦ ModuleCat.of R (NormalizedCubicalChain (κ ⁻¹' {i} : Set X) R n)) :
    NormalizedCubicalChain X R n →ₗ[R] s.pt :=
  desc (fun c ↦ s.inj (κ (c 0)) (ofCube _ R (c.codRestrict _ (mem_preimage_apply_zero hκ c))))
    fun c hc ↦ by
      have hc' := (SingularCube.isDegenerate_comp_iff_of_injective (ContinuousMap.subtypeVal _)
        Subtype.val_injective (c.codRestrict (κ ⁻¹' {κ (c 0)}) (mem_preimage_apply_zero hκ c))).1
      rw [ofCube_eq_zero R (hc' (by rwa [ContinuousMap.subtypeVal_comp_codRestrict])), map_zero]

/-- `piecesDesc` sends a cube with values in `κ ⁻¹' {i}` along the leg of `i`. -/
private theorem piecesDesc_ofCube {n : ℕ}
    (s : Cofan fun i ↦ ModuleCat.of R (NormalizedCubicalChain (κ ⁻¹' {i} : Set X) R n))
    (c : SingularCube X n) {i : ι} (hi : ∀ t, c t ∈ κ ⁻¹' {i}) :
    piecesDesc R hκ s (ofCube X R c) = s.inj i (ofCube _ R (c.codRestrict _ hi)) := by
  rw [piecesDesc, desc_ofCube]
  exact inj_ofCube_codRestrict_congr R s c (hi 0) _ hi

end NormalizedCubicalChain

open NormalizedCubicalChain in
/-- **Additivity of normalized cubical chains.** Let `κ : X → ι` be constant along paths. In each
dimension, the normalized cubical chains of `X` are the coproduct of the normalized cubical chains
of the pieces `κ ⁻¹' {i}`, with the push-forwards along the inclusions as the cofan legs. -/
def isColimitCofanNormalizedCubicalChain (R : Type u) [Ring R]
    (hκ : ∀ ⦃x y : X⦄, Joined x y → κ x = κ y) (n : ℕ) :
    IsColimit (Cofan.mk (ModuleCat.of R (NormalizedCubicalChain X R n)) fun i ↦
      ModuleCat.ofHom (map R (ContinuousMap.subtypeVal (κ ⁻¹' {i})) n) :
        Cofan fun i ↦ ModuleCat.of R (NormalizedCubicalChain (κ ⁻¹' {i} : Set X) R n)) :=
  Cofan.IsColimit.mk _ (fun s ↦ ModuleCat.ofHom (piecesDesc R hκ s))
    (fun s i ↦ ModuleCat.hom_ext (linearMap_ext fun c ↦ by
      rw [Cofan.inj, Cofan.mk_ι_app, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        LinearMap.comp_apply, map_ofCube, piecesDesc_ofCube R hκ s _ fun t ↦ (c t).property]
      congr 2
      exact ContinuousMap.ext fun t ↦ Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ t)))
    fun s m hm ↦ ModuleCat.hom_ext (linearMap_ext fun c ↦ by
      rw [ModuleCat.hom_ofHom, piecesDesc_ofCube R hκ s c (mem_preimage_apply_zero hκ c), ← hm]
      simp)

/-- **Additivity of the normalized cubical chain complex.** Let `κ : X → ι` be constant along
paths, for instance the path component of the image of a point under a continuous map. The
normalized cubical chain complex of `X` is the coproduct of the normalized cubical chain complexes
of the pieces `κ ⁻¹' {i}`, with the push-forwards along the inclusions as the cofan legs. -/
def isColimitCofanNormalizedCubicalChainComplex (R : Type u) [Ring R]
    (hκ : ∀ ⦃x y : X⦄, Joined x y → κ x = κ y) :
    IsColimit (Cofan.mk ((normalizedCubicalChainComplex R).obj (TopCat.of X)) fun i ↦
      (normalizedCubicalChainComplex R).map (TopCat.ofHom (ContinuousMap.subtypeVal (κ ⁻¹' {i}))) :
        Cofan fun i ↦ (normalizedCubicalChainComplex R).obj (TopCat.of (κ ⁻¹' {i} : Set X))) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦
    (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ _ n) _ _).symm
      (isColimitCofanNormalizedCubicalChain R hκ n)

/-- **The chains on a union of path components split off.** Let `S` be a union of path components
of `X`. The push-forward of normalized cubical chains along the inclusion of `S` is a split
monomorphism of chain complexes: the chains of `X` are the direct sum of the chains of `S` and of
the chains of its complement (`TauCeti.isColimitCofanNormalizedCubicalChainComplex`). -/
theorem isSplitMono_normalizedCubicalChainComplex_map_subtypeVal (R : Type u) [Ring R]
    {S : Set X} (hS : ∀ ⦃x y : X⦄, Joined x y → x ∈ S → y ∈ S) :
    IsSplitMono ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, X)))) := by
  classical
  -- `S` is the piece at `true` of its indicator, which is constant along paths.
  let κ : X → Bool := fun x ↦ decide (x ∈ S)
  have hc := isColimitCofanNormalizedCubicalChainComplex R (κ := κ) fun _ _ h ↦
    Bool.eq_iff_iff.2 (by simp only [κ, decide_eq_true_iff]; exact ⟨hS h, hS h.symm⟩)
  have hSκ : S = κ ⁻¹' {true} := by ext; simp [κ]
  -- The projection onto the piece at `true` is the identity there and zero on the complement.
  let s : Cofan fun i ↦ (normalizedCubicalChainComplex R).obj (TopCat.of (κ ⁻¹' {i} : Set X)) :=
    Cofan.mk _ fun i ↦ Bool.rec (motive := fun i ↦
      (normalizedCubicalChainComplex R).obj (TopCat.of (κ ⁻¹' {i} : Set X)) ⟶
        (normalizedCubicalChainComplex R).obj (TopCat.of (κ ⁻¹' {true} : Set X))) 0 (𝟙 _) i
  have hr : (normalizedCubicalChainComplex R).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (κ ⁻¹' {true}))) ≫ hc.desc s = 𝟙 _ :=
    hc.fac s ⟨true⟩
  -- The inclusion of `S` is its identification with that piece, followed by the inclusion of the
  -- piece.
  let e : TopCat.of S ≅ TopCat.of (κ ⁻¹' {true} : Set X) :=
    TopCat.isoOfHomeo (Homeomorph.setCongr hSκ)
  have hfac : (normalizedCubicalChainComplex R).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, X))) =
      (normalizedCubicalChainComplex R).map e.hom ≫ (normalizedCubicalChainComplex R).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (κ ⁻¹' {true}))) := by
    -- Both inclusions send a point to itself.
    rw [← Functor.map_comp]
    exact congrArg _ (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
  rw [hfac]
  exact IsSplitMono.mk' ⟨hc.desc s ≫ (normalizedCubicalChainComplex R).map e.inv, by
    rw [Category.assoc, reassoc_of% hr, ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id]⟩

/-- **The homology of a union of path components injects.** Let `S` be a union of path components
of `X`. The map `Hₙ(S) → Hₙ(X)` induced by the inclusion is injective, since `Hₙ(S)` is a direct
summand of `Hₙ(X)`. -/
theorem mono_homologyMap_normalizedCubicalChainComplex_map_subtypeVal (R : Type u) [Ring R]
    {S : Set X} (hS : ∀ ⦃x y : X⦄, Joined x y → x ∈ S → y ∈ S) (n : ℕ) :
    Mono (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, X)))) n) :=
  have := isSplitMono_normalizedCubicalChainComplex_map_subtypeVal R hS
  inferInstanceAs (Mono ((HomologicalComplex.homologyFunctor _ _ n).map
    ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, X))))))

end TauCeti
