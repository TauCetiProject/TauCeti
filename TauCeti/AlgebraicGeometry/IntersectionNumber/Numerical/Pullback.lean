/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Roof
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GenericFrame
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Numerical intersection numbers under finite flat pullback

Let `Y` be an irreducible scheme, proper over a field `k`, of dimension at most `|ι|`, and let
`(aᵢ)_{i ∈ ι}` be line-bundle classes on `Y`. This file proves the **projection formula** for the
numerical intersection numbers of `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber`: for a
finite flat morphism `f : X ⟶ Y` over `k`, of rank `d`,

`(∏ᵢ f^* aᵢ)_X = d · (∏ᵢ aᵢ)_Y`

(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_pullback_eq_finrank_mul`).
The scheme `X` may be reducible or nonreduced, and `Y` need not be reduced.

The proof computes both sides on `Y`. As `f` is affine, the Euler characteristics of twists of
`𝒪_X` are those of `f_* 𝒪_X` on `Y`
(`AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pushforward_of_isAffineHom`), so the left
side is `(∏ᵢ aᵢ · f_* 𝒪_X)`. The direct image `f_* 𝒪_X` is a vector bundle of rank `d`. A vector
bundle `E` of rank `r` has a frame over a nonempty affine open `D`, and a roof
`E ⟵ G ⟶ 𝒪_Y^r` of coherent modules, both morphisms bijective on stalks over `D`, compares it with
the trivial bundle (`AlgebraicGeometry.Scheme.Modules.exists_roof_free_of_basis`). Their kernels
and cokernels are supported in the complement of `D`, a proper closed subset of the irreducible
`Y`, of dimension less than `|ι|`; such modules have vanishing intersection numbers. Hence
`(∏ᵢ aᵢ · E) = r · (∏ᵢ aᵢ)_Y`
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.eulerIntersectionNumber_obj`).

For `Y` of dimension one this is the formula `deg f^* L = d · deg L` for line bundles on curves,
`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq`. In dimension `g`
it gives, for an isogeny `f` of abelian varieties and a class `c` with `f^* c = c^m`, the identity
`deg f · (c^g) = m^g · (c^g)`, from which the degree of multiplication by `n` is computed.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_mul_of_basis`: a coherent module
  with a frame of size `m` over an affine open meeting every irreducible component has `m` times
  the intersection numbers of `𝒪_Y`.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_genericRank_mul`: on an integral
  scheme, the same for every coherent module, with `m` its generic rank.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.eulerIntersectionNumber_obj`: the same for a
  vector bundle, with `m` its rank.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_pullback_eq_finrank_mul`: the
  projection formula for finite flat morphisms.

## References

* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL):
  Lemma 33.45.7 (0BET) for the projection formula, here for finite flat morphisms.
* J. S. Milne, *Abelian Varieties* (2022 revision), proof of Theorem 8.2.
-/

public section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- **Modules with a frame over an open meeting every component.** On a scheme `X`, proper over
`k`, of dimension at most `|ι|`, let `M` be a coherent module whose sections over an affine open `D`
meeting every irreducible component of `X` have a basis over `Γ(X, D)` indexed by `Fin m`. Then
`(∏ᵢ aᵢ · M) = m · (∏ᵢ aᵢ)_X`. On an irreducible `X` every nonempty `D` qualifies. -/
theorem eulerIntersectionNumber_eq_mul_of_basis (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (M : X.Modules) [M.IsFinitePresentation] {D : X.Opens} (hD : IsAffineOpen D)
    (hDX : ∀ C ∈ irreducibleComponents X, (C ∩ D).Nonempty) {m : ℕ}
    (b : Module.Basis (Fin m) Γ(X, D) Γ(M, D)) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a = m * LineBundleClass.eulerIntersectionNumber k a := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hroof := M.exists_roof_free_of_basis hD b
  rw [← FiniteLocallyFreeSheaf.free_obj] at hroof
  obtain ⟨G, _, ψ₁, ψ₂, h⟩ := hroof
  -- The complement of `D` has dimension less than `|ι|`, and both legs of the roof are
  -- bijective on stalks outside it.
  have hZ : topologicalKrullDim ↥(D : Set X)ᶜ < Fintype.card ι :=
    ENat.WithBot.add_one_le_natCast_iff.mp
      ((D.isOpen.topologicalKrullDim_compl_add_one_le hDX).trans hX)
  have hψ (x : X) (hx : x ∉ (D : Set X)ᶜ) := h x (Set.notMem_compl_iff.mp hx)
  rw [← eulerIntersectionNumber_eq_of_bijective_stalkₗ k ψ₁ hZ (fun x hx ↦ (hψ x hx).1) a,
    eulerIntersectionNumber_eq_of_bijective_stalkₗ k ψ₂ hZ (fun x hx ↦ (hψ x hx).2) a,
    eulerIntersectionNumber_free, Fintype.card_ulift, Fintype.card_fin,
    LineBundleClass.eulerIntersectionNumber_def]

/-- **Intersection numbers with a coherent module on an integral scheme.** On an integral scheme
`X`, proper over a field, of dimension at most `|ι|`, the intersection numbers with a coherent
module `M` are its generic rank times those of `𝒪_X`. -/
theorem eulerIntersectionNumber_eq_genericRank_mul [IsIntegral X]
    (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (M : X.Modules) [M.IsFinitePresentation] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a =
      M.genericRank * LineBundleClass.eulerIntersectionNumber k a := by
  obtain ⟨U, hU, hηU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (genericPoint X))
  obtain ⟨b, hb, ⟨B⟩⟩ := M.exists_basicOpen_basis_genericRank hU hηU
  refine eulerIntersectionNumber_eq_mul_of_basis k hX M (hU.basicOpen b) (fun C hC ↦ ?_) B a
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
  exact ⟨genericPoint X, by simp [hC], hb⟩

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IrreducibleSpace X]

/-- **Intersection numbers with a vector bundle.** On an irreducible scheme `X`, proper over `k`,
of dimension at most `|ι|`, the numerical intersection numbers with a vector bundle `E` are its rank
times those of `𝒪_X`: `(∏ᵢ aᵢ · E) = rank E · (∏ᵢ aᵢ)_X`. The rank may be taken at any point
`x`. -/
theorem eulerIntersectionNumber_obj (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (E : FiniteLocallyFreeSheaf X) (x : X) (a : ι → LineBundleClass X) :
    E.obj.eulerIntersectionNumber k a = E.rank x * LineBundleClass.eulerIntersectionNumber k a := by
  obtain ⟨D, hD, hxD, -, ⟨b⟩⟩ :=
    E.exists_isAffineOpen_basis_sections (W := ⊤) (TopologicalSpace.Opens.mem_top x)
  refine Scheme.Modules.eulerIntersectionNumber_eq_mul_of_basis k hX E.obj hD (fun C hC ↦ ?_) b a
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
  exact ⟨x, by simp [hC, hxD]⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
  [IrreducibleSpace Y]

/-- **The projection formula for finite flat morphisms.** Let `Y` be an irreducible scheme, proper
over `k`, of dimension at most `|ι|`, and `f : X ⟶ Y` a finite flat morphism over `k`. Then for
every family of line-bundle classes on `Y`,

`(∏ᵢ f^* aᵢ)_X = d · (∏ᵢ aᵢ)_Y`,

where `d = Scheme.Hom.finrank f y` is the rank of `f`, at any point `y` of `Y`. The scheme `X` may
be reducible or nonreduced. -/
theorem eulerIntersectionNumber_pullback_eq_finrank_mul
    (hY : topologicalKrullDim Y ≤ Fintype.card ι) (f : X ⟶ Y) [IsFinite f] [Flat f]
    [f.IsOver (Spec (.of k))] (a : ι → LineBundleClass Y) (y : Y) :
    eulerIntersectionNumber k (fun i ↦ pullback f (a i)) =
      f.finrank y * eulerIntersectionNumber k a := by
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  -- The left side is the intersection number with the vector bundle `f_* 𝒪_X` on `Y`.
  let E := (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))
  have hE : E.obj = (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
    FiniteLocallyFreeSheaf.pushforward_obj_obj f _
  rw [← FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f y,
    ← FiniteLocallyFreeSheaf.eulerIntersectionNumber_obj k hY E y a, hE,
    Scheme.Hom.eulerIntersectionNumber_pushforward_of_isAffineHom, eulerIntersectionNumber_def,
    Scheme.Modules.eulerIntersectionNumber_congr (InvertibleSheaf.trivialObjIsoUnit X)]

end TauCeti.AlgebraicGeometry.LineBundleClass
