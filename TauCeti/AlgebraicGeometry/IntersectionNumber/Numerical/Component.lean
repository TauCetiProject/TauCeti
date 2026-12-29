/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Devissage
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk.FiniteLength
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# The component formula for numerical intersection numbers

Let `X` be a proper scheme over a field `k`, `(aᵢ)_{i ∈ ι}` a finite family of classes of line
bundles on `X` and `r = |ι|`. If `X` has dimension at most `r`, then

`(∏ᵢ aᵢ)_X = ∑_ξ length(𝒪_{X,ξ}) · (∏ᵢ aᵢ · closure {ξ})`,

where `ξ` runs through the generic points of the irreducible components of `X` of dimension `r` and
each component `closure {ξ}` carries its reduced structure
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_eq_finsum_genericPoints`).
Components of smaller dimension do not contribute. The numbers are computed over `k`, so a closed
point counts with its degree over `k`.

More generally, for a coherent module `M` whose support has dimension at most `r`,

`(∏ᵢ aᵢ · M) = ∑_ξ length(M_ξ) · (∏ᵢ aᵢ · closure {ξ})`,

where `ξ` runs through the points of `X` whose closure has dimension `r`
(`AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_finsum`). The stalk `M_ξ` vanishes
unless `ξ` is the generic point of a component of the support of `M`, and then it has finite length.

When `X` itself has dimension at most `r`, both sides are additive in `M`, so by coherent dévissage
(`AlgebraicGeometry.Scheme.Modules.induction_isFinitePresentation`) it suffices to treat the
structure sheaves of integral closed subschemes. The general case is the special case on the
scheme-theoretic support of `M`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_finsum`: the component formula for a
  coherent module.
* `AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pullback_vanishingIdeal`: the intersection
  number along an integral closed subscheme is the one along the reduced closure of its generic
  point.
* `AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pullback_vanishingIdeal_apply`: the
  intersection number along the reduced closure of a point of a closed subscheme can be computed in
  the subscheme or in the ambient scheme.

In the namespace `TauCeti.AlgebraicGeometry.LineBundleClass`:

* `eulerIntersectionNumber_eq_finsum_genericPoints`: the component formula for a scheme.
* `eulerIntersectionNumber_pullback_subschemeι_eq_finsum`: the component formula for a closed
  subscheme.
* `eulerIntersectionNumber_eq_finsum_of_isReduced` and
  `eulerIntersectionNumber_pullback_vanishingIdeal_eq_finsum`: the formula without multiplicities,
  for a reduced scheme and for a closed subset with its reduced structure.

## References

* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL):
  Lemmas 33.45.2 and 33.45.6.
-/

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData (vanishingIdeal)

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Z.Over (Spec (.of k))]

/-- The numerical intersection number along an integral closed subscheme `i : Z ⟶ X` is the one
along the closure, with its reduced structure, of the image of the generic point of `Z`. -/
theorem eulerIntersectionNumber_pullback_vanishingIdeal (i : Z ⟶ X) [IsClosedImmersion i]
    [i.IsOver (Spec (.of k))] [IsIntegral Z] (a : ι → LineBundleClass X) :
    LineBundleClass.eulerIntersectionNumber k (fun j ↦ LineBundleClass.pullback
        (vanishingIdeal ⟨closure {i (genericPoint Z)}, isClosed_closure⟩).subschemeι (a j)) =
      LineBundleClass.eulerIntersectionNumber k fun j ↦ LineBundleClass.pullback i (a j) := by
  let C : Closeds X := ⟨closure {i (genericPoint Z)}, isClosed_closure⟩
  have hC : Set.range i = C := by
    have h := (genericPoint_spec Z).image i.continuous
    rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h.def.symm
  let e := IsClosedImmersion.lift (vanishingIdeal C).subschemeι i
    (by simpa using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i hC.le)
  have he : e ≫ (vanishingIdeal C).subschemeι = i := IsClosedImmersion.lift_fac _ _ _
  have : IsIso e := i.isIso_lift_subschemeι_vanishingIdeal hC
  have : e.IsOver (Spec (.of k)) :=
    ⟨by rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, reassoc_of% he, comp_over]⟩
  simp only [← he, ← LineBundleClass.pullback_comp]
  exact (LineBundleClass.eulerIntersectionNumber_pullback_of_isIso k e _).symm

/-- For a point `z` of a closed subscheme `i : Z ⟶ X`, the numerical intersection numbers along the
reduced closures of `z` in `Z` and of `i z` in `X` agree. -/
theorem eulerIntersectionNumber_pullback_vanishingIdeal_apply (i : Z ⟶ X) [IsClosedImmersion i]
    [i.IsOver (Spec (.of k))] (z : Z) (a : ι → LineBundleClass X) :
    LineBundleClass.eulerIntersectionNumber k (fun j ↦ LineBundleClass.pullback
        (vanishingIdeal ⟨closure {i z}, isClosed_closure⟩).subschemeι (a j)) =
      LineBundleClass.eulerIntersectionNumber k fun j ↦ LineBundleClass.pullback
        (vanishingIdeal ⟨closure {z}, isClosed_closure⟩).subschemeι
          (LineBundleClass.pullback i (a j)) := by
  let J := vanishingIdeal (⟨closure {z}, isClosed_closure⟩ : Closeds Z)
  have h := (J.subschemeι ≫ i).eulerIntersectionNumber_pullback_vanishingIdeal k a
  rw [comp_apply, Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    at h
  rw [h]
  simp only [J, LineBundleClass.pullback_comp]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))]

/-- Intersecting with `ι_* 𝒪_{V(I)}` is intersecting on the closed subscheme `V(I)`. -/
theorem eulerIntersectionNumber_pushforwardSubscheme (I : X.IdealSheafData)
    (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k I.pushforwardSubscheme a =
      LineBundleClass.eulerIntersectionNumber k
        fun j ↦ LineBundleClass.pullback I.subschemeι (a j) := by
  rw [LineBundleClass.eulerIntersectionNumber_def,
    ← I.subschemeι.eulerIntersectionNumber_pushforward k]
  exact eulerIntersectionNumber_congr
    ((pushforward I.subschemeι).mapIso (InvertibleSheaf.trivialObjIsoUnit I.subscheme).symm) a

/-! ### The sum over the points whose closure has a given dimension -/

section ComponentSum

variable {X : Scheme.{u}}

/-- The sum of `length(M_ξ) · c ξ` over the points `ξ` whose closure has dimension `r`: the right
hand side of the component formula for `M`, with an arbitrary weight `c`. -/
private def componentSum (r : ℕ) (c : X → ℤ) (M : X.Modules) : ℤ :=
  ∑ᶠ ξ ∈ {ξ : X | topologicalKrullDim (closure {ξ}) = r},
    ((Module.length (X.presheaf.stalk ξ) (M.presheaf.stalk ξ)).toNat : ℤ) * c ξ

variable {r : ℕ} (c : X → ℤ)

private theorem componentSum_congr {M N : X.Modules} (e : M ≅ N) :
    componentSum r c M = componentSum r c N := by
  simp only [componentSum, length_stalk_congr e]

private theorem componentSum_of_isZero {M : X.Modules} (hM : Limits.IsZero M) :
    componentSum r c M = 0 := by
  have := (isZero_iff_forall_subsingleton_stalk M).mp hM
  simp [componentSum]

/-- The sum is additive: the points that count are generic points of components, of which there are
finitely many and at which stalks have finite length. -/
private theorem componentSum_eq_add [IsNoetherian X] (hX : topologicalKrullDim X ≤ r)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsFinitePresentation]
    [S.X₃.IsFinitePresentation] :
    componentSum r c S.X₂ = componentSum r c S.X₁ + componentSum r c S.X₃ := by
  have hT : {ξ : X | topologicalKrullDim (closure {ξ}) = r}.Finite :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset
      fun ξ hξ ↦ mem_genericPoints_of_le_topologicalKrullDim_closure hX (Eq.ge hξ)
  have hfin (N : X.Modules) [N.IsFinitePresentation] {ξ : X}
      (hξ : topologicalKrullDim (closure {ξ}) = r) :
      Module.length (X.presheaf.stalk ξ) (N.presheaf.stalk ξ) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_stalk_of_forall_specializes N fun y _ hy ↦
      hy.eq_of_le_topologicalKrullDim_closure ((topologicalKrullDim_subspace_le X _).trans hX)
        hξ.ge)
  simp only [componentSum]
  rw [← finsum_mem_add_distrib hT]
  refine finsum_mem_congr rfl fun ξ hξ ↦ ?_
  have := hS.mono_f
  have := hS.epi_g
  rw [Module.length_eq_add_of_exact _ _ (S.f.stalkₗ_injective_of_mono ξ)
      (S.g.stalkₗ_surjective_of_epi ξ) (exact_stalkₗ_of_exact hS.exact ξ),
    ENat.toNat_add (hfin _ hξ) (hfin _ hξ)]
  push_cast
  ring

/-- For the structure sheaf of the closure of `ξ`, only `ξ` itself can contribute to the sum. -/
private theorem componentSum_pushforwardSubscheme_vanishingIdeal
    (hX : topologicalKrullDim X ≤ r) (ξ : X) :
    componentSum r c (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).pushforwardSubscheme =
      ∑ᶠ _ : topologicalKrullDim (closure {ξ}) = r, c ξ := by
  let I := vanishingIdeal (⟨closure {ξ}, isClosed_closure⟩ : Closeds X)
  have hη : I.subschemeι (genericPoint I.subscheme) = ξ :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton ξ
  have hlen : Module.length (X.presheaf.stalk ξ) (I.pushforwardSubscheme.presheaf.stalk ξ) = 1 :=
    hη ▸ I.length_stalk_pushforwardSubscheme_genericPoint
  rw [componentSum, finsum_eq_single _ ξ fun x hne ↦ ?_]
  · simp [I, hlen]
  · by_cases hx : topologicalKrullDim (closure {x}) = r
    swap
    · simp [hx]
    have : Subsingleton (I.pushforwardSubscheme.presheaf.stalk x) := by
      rw [← not_nontrivial_iff_subsingleton, I.nontrivial_stalk_pushforwardSubscheme_iff,
        ← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
      exact fun h ↦ hne ((specializes_iff_mem_closure.mpr h).eq_of_le_topologicalKrullDim_closure
        ((topologicalKrullDim_subspace_le X _).trans hX) hx.ge).symm
    simp [I]

/-- For the direct image along a closed immersion, the points that contribute to the sum are the
images of those of the source. -/
private theorem componentSum_pushforward {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (N : Z.Modules) : componentSum r c ((pushforward i).obj N) = componentSum r (c ∘ i) N := by
  have hi := i.isClosedEmbedding
  have himage : i '' {z | topologicalKrullDim (closure {z}) = r} =
      {ξ : X | topologicalKrullDim (closure {ξ}) = r} ∩ Set.range i := by
    rw [← Set.image_preimage_eq_inter_range]
    simp only [Set.preimage_ofPred_eq, hi.topologicalKrullDim_closure_singleton]
  simp only [componentSum]
  rw [← finsum_mem_inter_support_eq _
    (i '' {z | topologicalKrullDim (closure {z}) = r}), finsum_mem_image hi.injective.injOn]
  · simp only [length_stalk_pushforward, Function.comp_apply]
  · ext ξ
    simp only [himage, Set.mem_inter_iff, Function.mem_support, and_congr_left_iff,
      and_iff_left_iff_imp]
    intro h _
    by_contra hξ
    have := subsingleton_stalk_pushforward i N (hi.isClosed_range.closure_eq.symm ▸ hξ)
    simp at h

end ComponentSum

/-! ### The component formula for a coherent module -/

variable [IsProper (X ↘ Spec (.of k))]

/-- The component formula on a scheme of dimension at most `|ι|`. -/
private theorem eulerIntersectionNumber_eq_componentSum
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (M : X.Modules) [M.IsFinitePresentation]
    (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a = componentSum (Fintype.card ι) (fun ξ ↦
      LineBundleClass.eulerIntersectionNumber k fun j ↦ LineBundleClass.pullback
        (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι (a j)) M := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  refine induction_isFinitePresentation (fun N ↦ eulerIntersectionNumber k N a = componentSum _ _ N)
    (fun N hN ↦ ?_) (fun S hS _ _ _ ↦ ?_) (fun Z ξ _ _ hξ ↦ ?_) M
  · rw [componentSum_of_isZero _ hN, eulerIntersectionNumber_eq_sum]
    simp only [twistedEulerChar_of_isZero k hN, mul_zero, Finset.sum_const_zero]
  · have h₁ := eulerIntersectionNumber_eq_add k hS a
    have h₂ := componentSum_eq_add (fun ξ ↦ LineBundleClass.eulerIntersectionNumber k fun j ↦
      LineBundleClass.pullback (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι (a j))
      hX hS
    exact ⟨fun _ _ ↦ by linarith, fun _ _ ↦ by linarith, fun _ _ ↦ by linarith⟩
  · -- `Z` is the closure of `ξ`; take the structure sheaf of its reduced structure.
    obtain rfl := hξ.def
    let I := vanishingIdeal (⟨closure {ξ}, isClosed_closure⟩ : Closeds X)
    have hη : I.subschemeι (genericPoint I.subscheme) = ξ :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton ξ
    refine ⟨I.pushforwardSubscheme, inferInstance, Set.ext fun x ↦ ?_,
      hη ▸ I.length_stalk_pushforwardSubscheme_genericPoint, ?_⟩
    · rw [Set.mem_ofPred_eq, I.nontrivial_stalk_pushforwardSubscheme_iff, ← SetLike.mem_coe,
        Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
    rw [eulerIntersectionNumber_pushforwardSubscheme,
      componentSum_pushforwardSubscheme_vanishingIdeal _ hX]
    by_cases h : topologicalKrullDim (closure {ξ}) = Fintype.card ι
    · simp [h, I]
    · simp only [h, finsum_false]
      -- The closure of `ξ` has dimension less than `|ι|`.
      have hdim : topologicalKrullDim I.subscheme = topologicalKrullDim (closure {ξ}) := by
        rw [I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
          |>.topologicalKrullDim_eq, I.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
      exact LineBundleClass.eulerIntersectionNumber_eq_zero_of_lt k (hdim.trans_lt
        (lt_of_le_of_ne ((topologicalKrullDim_subspace_le X _).trans hX) h)) _

/-- **The component formula for a coherent module.** Let `M` be a coherent module on a proper scheme
`X` over a field `k`, with support of dimension at most `|ι|`. The numerical intersection number
`(∏ᵢ aᵢ · M)` is the sum of `length(M_ξ) · (∏ᵢ aᵢ · closure {ξ})` over the points `ξ` whose closure
has dimension `|ι|`, each closure with its reduced structure. Among these points, the stalk `M_ξ` is
nonzero only at the finitely many generic points of components of the support of `M`, where its
length is finite. -/
@[stacks 0BEN "its consequence for intersection numbers"]
theorem eulerIntersectionNumber_eq_finsum (M : X.Modules) [M.IsFinitePresentation]
    (hM : topologicalKrullDim {x : X | Nontrivial (M.presheaf.stalk x)} ≤ Fintype.card ι)
    (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a =
      ∑ᶠ ξ ∈ {ξ : X | topologicalKrullDim (closure {ξ}) = Fintype.card ι},
        ((Module.length (X.presheaf.stalk ξ) (M.presheaf.stalk ξ)).toNat : ℤ) *
          LineBundleClass.eulerIntersectionNumber k fun j ↦ LineBundleClass.pullback
            (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι (a j) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  -- `M` is the direct image of its restriction to its scheme-theoretic support `i : Z ⟶ X`.
  have hfin (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(M, U) :=
    M.finite_sections_of_isAffineOpen U U.property
  let i := (M.annihilator hfin).subschemeι
  have hrange : Set.range i = {x : X | Nontrivial (M.presheaf.stalk x)} := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Set.ext fun x ↦ M.mem_support_annihilator_iff_nontrivial_stalk hfin
  have hZ : topologicalKrullDim (M.annihilator hfin).subscheme ≤ Fintype.card ι := by
    rwa [i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq, hrange]
  have := isIso_unit_app_of_ker_ideal_le_annihilator i M fun U ↦ by
    rw [Scheme.IdealSheafData.ker_subschemeι, M.annihilator_ideal hfin]
  let e : M ≅ (pushforward i).obj ((pullback i).obj M) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M)
  rw [eulerIntersectionNumber_congr e, i.eulerIntersectionNumber_pushforward k,
    eulerIntersectionNumber_eq_componentSum k hZ]
  refine Eq.trans ?_ ((componentSum_pushforward _ i _).symm.trans (componentSum_congr _ e.symm))
  -- The two sums have the same weights, by functoriality of pullback.
  congr 1
  funext z
  exact (i.eulerIntersectionNumber_pullback_vanishingIdeal_apply k z a).symm

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- **The component formula.** On a proper scheme `X` of dimension at most `|ι|` over a field `k`,
the numerical intersection number of a family of line-bundle classes is the sum, over the
irreducible components of dimension `|ι|`, of the length of the local ring at the generic point
times the intersection number along the component with its reduced structure. -/
@[stacks 0BES]
theorem eulerIntersectionNumber_eq_finsum_genericPoints
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k a =
      ∑ᶠ ξ ∈ {ξ ∈ genericPoints X | topologicalKrullDim (closure {ξ}) = Fintype.card ι},
        ((Module.length (X.presheaf.stalk ξ) (X.presheaf.stalk ξ)).toNat : ℤ) *
          eulerIntersectionNumber k fun j ↦ pullback
            (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι (a j) := by
  rw [eulerIntersectionNumber_def, Scheme.Modules.eulerIntersectionNumber_eq_finsum k _
    ((topologicalKrullDim_subspace_le X _).trans hX)]
  refine finsum_mem_congr (Set.ext fun ξ ↦ ⟨fun hξ ↦
    ⟨mem_genericPoints_of_le_topologicalKrullDim_closure hX (Eq.ge hξ), hξ⟩, And.right⟩)
      fun ξ _ ↦ ?_
  -- Instance search does not find the module structure on the stalk of the unit sheaf.
  let := Scheme.Modules.stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) ξ
  rw [(Scheme.Modules.length_stalk_congr (InvertibleSheaf.trivialObjIsoUnit X) ξ).trans
    (Scheme.Modules.unitStalkLinearEquiv ξ).length_eq.symm]

/-- **The component formula for a closed subscheme.** Let `Z = V(I)` be a closed subscheme of
dimension at most `|ι|` of a proper scheme `X` over a field `k`. The numerical intersection number
of line-bundle classes on `X` along `Z` is the sum, over the irreducible components of `Z` of
dimension `|ι|`, of the length of the local ring of `Z` at the generic point times the intersection
number along the component, as a reduced closed subscheme of `X`. -/
@[stacks 0BES]
theorem eulerIntersectionNumber_pullback_subschemeι_eq_finsum (I : X.IdealSheafData)
    (hI : topologicalKrullDim I.subscheme ≤ Fintype.card ι) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k (fun j ↦ pullback I.subschemeι (a j)) =
      ∑ᶠ ξ ∈ {ξ ∈ genericPoints I.subscheme | topologicalKrullDim (closure {ξ}) = Fintype.card ι},
        ((Module.length (I.subscheme.presheaf.stalk ξ) (I.subscheme.presheaf.stalk ξ)).toNat : ℤ) *
          eulerIntersectionNumber k fun j ↦ pullback
            (vanishingIdeal ⟨closure {I.subschemeι ξ}, isClosed_closure⟩).subschemeι (a j) := by
  rw [eulerIntersectionNumber_eq_finsum_genericPoints k hI]
  exact finsum_mem_congr rfl fun ξ _ ↦ by
    rw [I.subschemeι.eulerIntersectionNumber_pullback_vanishingIdeal_apply k ξ a]

/-- **The component formula for a reduced scheme.** On a reduced proper scheme `X` of dimension at
most `|ι|` over a field `k`, the numerical intersection number of a family of line-bundle classes is
the sum of the intersection numbers along the irreducible components of dimension `|ι|`. -/
theorem eulerIntersectionNumber_eq_finsum_of_isReduced [IsReduced X]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k a =
      ∑ᶠ ξ ∈ {ξ ∈ genericPoints X | topologicalKrullDim (closure {ξ}) = Fintype.card ι},
        eulerIntersectionNumber k fun j ↦ pullback
          (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι (a j) := by
  rw [eulerIntersectionNumber_eq_finsum_genericPoints k hX]
  refine finsum_mem_congr rfl fun ξ hξ ↦ ?_
  -- The local ring at a generic point of a reduced scheme is a field.
  let := (isField_stalk_of_closure_mem_irreducibleComponents X ξ hξ.1).toField
  rw [Module.length_eq_finrank, Module.finrank_self, Nat.cast_one, ENat.toNat_one, Nat.cast_one,
    one_mul]

/-- **The component formula for a closed subset.** Let `T` be a closed subset of dimension at most
`|ι|` of a proper scheme `X` over a field `k`. The numerical intersection number of line-bundle
classes along `T`, with its reduced structure, is the sum of the intersection numbers along the
closures of the points `ξ ∈ T` whose closure has dimension `|ι|`. -/
theorem eulerIntersectionNumber_pullback_vanishingIdeal_eq_finsum (T : Closeds X)
    (hT : topologicalKrullDim T ≤ Fintype.card ι) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k (fun j ↦ pullback (vanishingIdeal T).subschemeι (a j)) =
      ∑ᶠ ξ ∈ {ξ ∈ (T : Set X) | topologicalKrullDim (closure {ξ}) = Fintype.card ι},
        eulerIntersectionNumber k fun j ↦ pullback
          (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι (a j) := by
  let i := (vanishingIdeal T).subschemeι
  have hi := i.isClosedEmbedding
  have hrange : Set.range i = T := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hdim : topologicalKrullDim (vanishingIdeal T).subscheme ≤ Fintype.card ι := by
    rw [hi.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq, hrange]
    exact hT
  rw [eulerIntersectionNumber_eq_finsum_of_isReduced k hdim]
  refine finsum_mem_eq_of_bijOn i ⟨fun z hz ↦ ⟨hrange ▸ Set.mem_range_self z, ?_⟩,
    hi.injective.injOn, ?_⟩ fun z _ ↦ ?_
  · exact (hi.topologicalKrullDim_closure_singleton z).trans hz.2
  · rintro ξ ⟨hξ, hξd⟩
    obtain ⟨z, rfl⟩ : ξ ∈ Set.range i := hrange ▸ hξ
    have hz := (hi.topologicalKrullDim_closure_singleton z).symm.trans hξd
    exact ⟨z, ⟨mem_genericPoints_of_le_topologicalKrullDim_closure hdim hz.ge, hz⟩, rfl⟩
  · exact (i.eulerIntersectionNumber_pullback_vanishingIdeal_apply k z a).symm

end TauCeti.AlgebraicGeometry.LineBundleClass
