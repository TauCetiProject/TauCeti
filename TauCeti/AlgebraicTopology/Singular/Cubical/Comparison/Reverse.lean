/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Reverse
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ModuleCat.Cokernel

/-!
# The reversal of cubical chains is homotopic to the identity

The signed reversal of normalized cubical chains (`TauCeti.NormalizedCubicalChain.reverse`) sends
an `n`-cube `c` to `(-1) ^ (n choose 2) • reverse c`, the cube read with its coordinates in the
opposite order, weighted by the sign of the reversal permutation of the `n` coordinates. It is a
natural chain map (`TauCeti.cubicalChainReverse`) which is the identity on `0`-chains. The
normalized cubical chains are free on the cubes `Iⁿ` and acyclic on them
(`TauCeti.cubicalModelPresentation`,
`TauCeti.isAcyclicOn_normalizedCubicalChainComplex_cubicalModelPresentation`), so by the method of
acyclic models the signed reversal is naturally chain homotopic to the identity
(`TauCeti.cubicalChainReverseHomotopy`). It therefore induces the identity on cubical homology
(`TauCeti.homologyMap_cubicalChainReverse`).

The homotopy is natural, so it carries the chains of a subspace `A ⊆ X` to chains of `A`. Hence
the signed reversal of a relative cycle of `(X, A)` is again a relative cycle, with the same
relative class (`TopPair.IsCubicalRepresentative.reverse`). For instance, the signed reversal of a
fundamental chain of a compact manifold relative to its boundary is again a fundamental chain, with
the same class. Without the sign the class changes by `(-1) ^ (n choose 2)`, the degree of the
coordinate reversal of `Iⁿ`.

This is the homological input for reading a family of fundamental chains backwards, as the
trajectory spaces of `-f` read those of a Morse function `f`: the chains of a twisting chain
system, with their coordinates reversed, represent the same relative classes up to the signs of
the reversal.

## Main definitions

* `TauCeti.cubicalChainReverse`: the signed reversal, as a natural chain map of normalized cubical
  chains.
* `TauCeti.cubicalChainReverseHomotopy`: the chain homotopy from the signed reversal to the
  identity, natural in the space (`TauCeti.cubicalChainReverseHomotopy_hom_naturality`).

## Main results

* `TauCeti.homologyMap_cubicalChainReverse`: the signed reversal is the identity on cubical
  homology.
* `TopPair.IsCubicalRepresentative.reverse`: the signed reversal of a chain representing a
  relative class represents the same class.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
* S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

variable (k : Type u) [Ring k]

/-- **The signed reversal of normalized cubical chains**, as a natural chain map: on the
`n`-chains of a space `X` it is `NormalizedCubicalChain.reverse`, which sends a cube `c` to
`(-1) ^ (n choose 2) • reverse c`. -/
def cubicalChainReverse :
    normalizedCubicalChainComplex.{u} k ⟶ normalizedCubicalChainComplex.{u} k where
  app X := ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (NormalizedCubicalChain.reverse X k n))
    fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (normalizedCubicalChainComplex_obj_d_apply X n _).trans
        ((NormalizedCubicalChain.boundary_reverse k x).trans
          (congrArg _ (normalizedCubicalChainComplex_obj_d_apply X n x).symm))
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ (NormalizedCubicalChain.map_reverse k f.hom x).symm

/-- The signed reversal on the `n`-chains of `X` is `NormalizedCubicalChain.reverse`. -/
@[simp]
theorem cubicalChainReverse_app_f_apply (X : TopCat.{u}) (n : ℕ)
    (x : ((normalizedCubicalChainComplex k).obj X).X n) :
    ((cubicalChainReverse k).app X).f n x = NormalizedCubicalChain.reverse X k n x :=
  (rfl)

/-- **The signed reversal is homotopic to the identity.** Both are natural chain maps of normalized
cubical chains which are the identity on `0`-chains, so they are chain homotopic by the method of
acyclic models. -/
def cubicalChainReverseHomotopy (X : TopCat.{u}) :
    Homotopy ((cubicalChainReverse k).app X) (𝟙 _) :=
  (cubicalModelPresentation k).homotopy
    (isAcyclicOn_normalizedCubicalChainComplex_cubicalModelPresentation k)
    (cubicalChainReverse k) (𝟙 _) (fun X x ↦ congrArg (cubicalAugment k X)
      (LinearMap.congr_fun (NormalizedCubicalChain.reverse_zero (X := X) k) x)) X

/-- The homotopy `cubicalChainReverseHomotopy` is natural. -/
theorem cubicalChainReverseHomotopy_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (i j : ℕ) :
    ((normalizedCubicalChainComplex k).map f).f i ≫ (cubicalChainReverseHomotopy k Y).hom i j =
      (cubicalChainReverseHomotopy k X).hom i j ≫ ((normalizedCubicalChainComplex k).map f).f j :=
  AcyclicModels.ModelPresentation.homotopy_hom_naturality _ _ _ _ _ f i j

/-- **The signed reversal is the identity on cubical homology.** -/
@[simp]
theorem homologyMap_cubicalChainReverse (X : TopCat.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap ((cubicalChainReverse k).app X) n = 𝟙 _ :=
  ((cubicalChainReverseHomotopy k X).homologyMap_eq n).trans
    (HomologicalComplex.homologyMap_id _ n)

end TauCeti

namespace TopPair

open TauCeti

variable {k : Type u} [Ring k] {P : TopPair.{u}}

/-- **The signed reversal of a representative represents the same relative class.** If a chain `c`
of `X` is a relative cycle of the pair `(X, A)` with class `μ`, then so is its signed reversal
`NormalizedCubicalChain.reverse`. -/
theorem IsCubicalRepresentative.reverse {n : ℕ} {c : NormalizedCubicalChain P.fst k n}
    {μ : (P.cubicalChainComplex k).homology n} (h : P.IsCubicalRepresentative k c μ) :
    P.IsCubicalRepresentative k (NormalizedCubicalChain.reverse P.fst k n c) μ := by
  -- The reversal differs from `c` by the boundary of a chain of `X` plus the homotopy of `∂ c`,
  -- which is a chain of `A` by naturality of the homotopy.
  rcases n with _ | n
  · rwa [NormalizedCubicalChain.reverse_zero, LinearMap.id_apply]
  set N := normalizedCubicalChainComplex k
  set H := cubicalChainReverseHomotopy k P.fst
  -- Read `c` as an element of the chain complex, where the homotopy acts.
  obtain ⟨c, rfl⟩ : ∃ c' : (N.obj P.fst).X (n + 1), c' = c := ⟨c, rfl⟩
  -- The boundary of `c` is the push-forward of an `n`-chain `b` of `A`, since the image of `c` in
  -- the relative chains is a cycle.
  obtain ⟨b, hb⟩ : (N.obj P.fst).d (n + 1) n c ∈ LinearMap.range ((N.map P.map).f n).hom := by
    obtain ⟨r, hr, -⟩ := (isCubicalRepresentative_iff _ _).1 h
    rw [← HomologicalComplex.cokernel_π_f_apply_eq_zero_iff, ← HomologicalComplex.Hom.comm_apply]
    exact hr ▸ (P.cubicalChainComplex k).moduleCat_d_iCycles_apply (n := n + 1) n r
  -- The same equation, with the maps applied through the concrete-category coercion that the
  -- naturality square below uses.
  have hb' : (N.map P.map).f n b = (N.obj P.fst).d (n + 1) n c := hb
  -- The homotopy relation `reverse c = H (∂ c) + ∂ (H c) + c` in degree `n + 1`.
  have hcomm := H.comm_succ_apply n c
  -- The homotopy of `∂ c` is the push-forward of the homotopy of `b` in `A`.
  have hnat := ConcreteCategory.congr_hom
    (cubicalChainReverseHomotopy_hom_naturality k P.map n (n + 1)) b
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hb'] at hnat
  have hc := (h.add (isCubicalRepresentative_d (H.hom (n + 1) (n + 2) c))).of_sub_mem_range
    (c := NormalizedCubicalChain.reverse P.fst k (n + 1) c)
    ⟨(cubicalChainReverseHomotopy k P.snd).hom n (n + 1) b, ?_⟩
  · rwa [add_zero] at hc
  refine hnat.symm.trans (eq_sub_of_add_eq (Eq.trans ?_ hcomm.symm))
  rw [HomologicalComplex.id_f, ConcreteCategory.id_apply, add_comm c, ← add_assoc]

end TopPair
