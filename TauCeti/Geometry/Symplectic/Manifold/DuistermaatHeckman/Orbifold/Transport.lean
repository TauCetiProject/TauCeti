/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.BasicCohomology
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicCohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint

/-!
# The Gauss–Manin transport between the orbifold presentations of locally free reduced spaces

Let a compact Lie group `G` act smoothly on a σ-compact boundaryless manifold `M`, preserving a
closed two-form `σ`, with a `G`-invariant momentum map `μ : M → 𝔤*` for the fundamental vector
fields, `ι_{ξ_M} σ = d μ_ξ`, proper when read in a basis of `𝔤`, and let the segment `[c₀, c₁]`
of `𝔤*` consist of regular values, as it does for two values of a convex chamber of regular
values. The action on the levels `L_i = μ⁻¹(c_i)` is then locally free but in general not free,
and the reduced spaces `L_i ⧸ G` are orbifolds. Let the levels be presented by `G`-equivariant
smooth embeddings `i₀ : P₀ → M` and `i₁ : P₁ → M`.

An orbifold `P ⧸ G` is presented by the étale groupoid `S` of a covering family of slices
`s : X → P`, a map whose slice map `(g, x) ↦ g • s x` is a local diffeomorphism `G × X → P` and
which meets every orbit: the objects are the points of `X`, the arrows from `x` to `y` are the
elements `g` with `g • s x = s y`, every label being kept, including those acting trivially.
Its de Rham complex is the complex `Ω(S)` of invariant forms on `X`
(`TauCeti.Quiver.invariantSubcomplex`), and restriction to the slices identifies the basic
cohomology of `P` with `H(Ω(S))` (`IsLocalDiffeomorph.basicCohomologyEquivInvariantCohomology`).
The principal `G`-bundle of the presentation is the trivial bundle `X × G` with the arrow
`g : x ⟶ y` acting by `(x, t) ↦ (y, g t)`, and its map `(x, t) ↦ t⁻¹ • s x` to `P`
(`TauCeti.sliceBundleMap`) is the quotient by the arrows
(`TauCeti.Geometry.Manifold.Etale.Proper.Slice.Bibundle`). This is the orbifold principal bundle of
the level over the reduced orbifold, in the presentation model.

This file transports the reduced classes between such presentations of the two reduced spaces.

* **The Gauss–Manin transport on presentations.** For covering families of slices `s₀` of `P₀`
  and `s₁` of `P₁`, with presentations `S₀` and `S₁`, the isomorphism
  `H^k(Ω(S₁)) ≃ H^k(Ω(S₀))`
  (`TauCeti.SmoothTwoForm.IsMomentMap.sliceGaussManinTransport`) is the Gauss–Manin transport of
  basic cohomology (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport`), read on the two
  presentations. Like that transport, it does not depend on how the levels are moved into each
  other (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_eq`), and it is compatible with
  the Morita comparison of each presentation with its level
  (`sliceGaussManinTransport_basicCohomologyEquivInvariantCohomology`).
* **Transport of presentations and level bundles.** The level transport is a `G`-equivariant
  diffeomorphism `e : P₀ ≃ P₁` joined to `i₀` by a smooth equivariant homotopy through the levels
  over the segment, `μ (Φ (p, t)) = c₀ + t (c₁ - c₀)`, from `i₀` to `i₁ ∘ e`; it is built from
  invariant horizontal lifts and the properness of `μ`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`). It carries a
  covering family of slices `s₀` of `P₀` to the covering family `e ∘ s₀` of `P₁`
  (`TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul`,
  `TauCeti.exists_smul_comp_eq_of_surjective`), with the same objects, the same arrows and the same
  invariant forms (`CategoryTheory.InducedCategory.invariantForms_comp_eq_of_injective`). The two
  presentations have the same principal bundle `X₀ × G`, whose maps to the levels are intertwined
  by `e` (`TauCeti.sliceBundleMap_comp`), and the slice connection of a connection form `A` on
  `P₁` is that of `e^* A` on `P₀` (`TauCeti.sliceConnectionForm_comp`). Through this
  identification, the Gauss–Manin transport is the identity: it sends the class of a closed
  invariant form `φ` on `X₀` to the class of the same form
  (`TauCeti.SmoothTwoForm.IsMomentMap.sliceGaussManinTransport_mk_of_comp`).
* **The variation.** For every invariant one-form `α` on `P₀` with `α(ξ_{P₀}) = -(c₁ - c₀)(ξ)`,
  the transport carries the reduced class `[(i₁ ∘ s₁)^* σ]` to
  `[(i₀ ∘ s₀)^* σ] + [d (s₀^* α)]`
  (`TauCeti.SmoothTwoForm.IsMomentMap.sliceGaussManinTransport_mk_mpullback`). When `c₁ - c₀` is
  fixed by the coadjoint action, as for every value of a torus, and `A` is a connection form on
  `P₀`, `A(ξ_{P₀}) = -ξ` and `(g • ·)^* A = Ad(g) ∘ A`, this reads

  `[ω_red(c₁)] = [ω_red(c₀)] + ⟨c₁ - c₀, [F]⟩` in `H²(Ω(S₀))`,

  with `F = d (s₀^* A)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.sliceGaussManinTransport_mk_mpullback_of_connection`). The
  form `s₀^* A` is the restriction of the slice connection `π^* A` (`TauCeti.sliceConnectionForm`)
  of the principal bundle `X₀ × G` to its unit section
  (`TauCeti.mpullback_prodMk_one_sliceConnectionForm`), and the pairing of `d (π^* A)` with
  `c₁ - c₀` is the pullback of `⟨c₁ - c₀, F⟩` along the projection `X₀ × G → X₀`
  (`TauCeti.mapCoeff_mextDerivₗ_sliceConnectionForm`). So for a torus `F` is the curvature of the
  orbifold principal torus bundle of the level, read on the presentation. The sign is that of the
  conventions `ι_{ξ_M} σ = d μ_ξ` and `A(ξ_{P₀}) = -ξ`, which is `A(ξ^right) = ξ` for the
  principal right action `z · g = g⁻¹ • z`.

No freeness of the action on the levels is assumed, and neither nondegeneracy of `σ` nor
compactness of `M` is used. The symplectic classes are real: no integrality is asserted. When the
action on the levels is free, the presentations may be replaced by the quotient manifolds, and the
corresponding statement is
`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsMomentMap.sliceGaussManinTransport`: the Gauss–Manin transport between
  the cohomologies of the slice presentations of two locally free levels.

## Main results

The results are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `mpullback_comp_mem_closedForms_invariantSubcomplex`: the reduced form of a level is a closed
  invariant form on every slice presentation.
* `sliceGaussManinTransport_basicCohomologyEquivInvariantCohomology`: the restrictions to the slices
  intertwine the Gauss–Manin transports of basic cohomology and of the presentations.
* `sliceGaussManinTransport_mk_of_comp`: on presentations identified by a level transport, the
  Gauss–Manin transport is the identity.
* `sliceGaussManinTransport_mk_mpullback`,
  `sliceGaussManinTransport_mk_mpullback_of_connection`: the Duistermaat–Heckman variation of the
  reduced classes in the cohomology of the slice presentations.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

noncomputable section

open CategoryTheory Set Function
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The reduced form on a slice presentation -/

section ReducedForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M] {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {K' : Type*} [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} {X : Type*} [TopologicalSpace X] [ChartedSpace K' X]
  [IsManifold J' ∞ X] {s : X → P}

/-- **The reduced form on a slice presentation.** Let `σ` be closed and `G`-invariant, let
`f : P → M` be a smooth equivariant map into one level of `μ`, such as the inclusion of the level,
and let `s : X → P` be a family of slices. Then `(f ∘ s)^* σ` is a closed form of the complex of
invariant forms of the slice presentation. -/
theorem mpullback_comp_mem_closedForms_invariantSubcomplex
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hs : IsLocalDiffeomorph (I.prod J') I' ∞ fun p : G × X ↦ p.1 • s p.2) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {f : P → M} (hf : ContMDiff I' J ∞ f) (hfG : ∀ (g : G) p, f (g • p) = g • f p)
    (hfμ : ∀ p, μ (f p) = c) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hs.isLocalHomeomorph).chartedSpaceComap (H := K')
    letI : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G P)
        fun x : X ↦ ActionCategory.objEquiv G P (s x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback (f ∘ s) (hf.comp (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ ∈
      (TauCeti.Quiver.invariantSubcomplex J' J'
        ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs)).closedForms 2 :=
  haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
  hs.mem_closedForms_invariantSubcomplex_of_mpullback_eq
    (h.mpullback_mem_basicForms hσinv hf hfG hfμ)
    (by rw [SmoothForm.mextDerivₗ_mpullback, (mem_closedForms_iff_mextDerivₗ_eq_zero J _).1
      hσ.mem_closedForms, map_zero])
    (SmoothForm.mpullback_mpullback _ _ _ _ σ)

end ReducedForm

/-! ### The Gauss–Manin transport on presentations -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I' ∞ G P₁]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {K₀ : Type*} [TopologicalSpace K₀]
  {J₀ : ModelWithCorners ℝ F₀ K₀} {X₀ : Type*} [TopologicalSpace X₀] [ChartedSpace K₀ X₀]
  [IsManifold J₀ ∞ X₀] {s₀ : X₀ → P₀}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {K₁ : Type*} [TopologicalSpace K₁]
  {J₁ : ModelWithCorners ℝ F₁ K₁} {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace K₁ X₁]
  [IsManifold J₁ ∞ X₁] {s₁ : X₁ → P₁}

variable (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
  (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
  (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
  (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
  {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
  (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
  (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
  (hi₁μ : range i₁ = μ ⁻¹' {c₁})
  (hs₀ : IsLocalDiffeomorph (I.prod J₀) I' ∞ fun p : G × X₀ ↦ p.1 • s₀ p.2)
  (hcov₀ : ∀ y : P₀, ∃ g : G, ∃ x : X₀, g • s₀ x = y)

/-- **The Gauss–Manin transport between orbifold presentations of locally free reduced spaces.**
In the setting of `TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport`, let `s₀ : X₀ → P₀` and
`s₁ : X₁ → P₁` be covering families of slices of the two levels: their slice maps
`(g, x) ↦ g • s_i x` are smooth local diffeomorphisms `G × X_i → P_i` meeting every orbit. This is
the isomorphism `H^k(Ω(S₁)) ≃ H^k(Ω(S₀))` between the cohomologies of the complexes of invariant
forms of the two slice presentations, the de Rham cohomologies of the reduced orbifolds, induced by
moving `μ⁻¹(c₀)` equivariantly through the levels over the segment: the Gauss–Manin transport of
basic cohomology read through the restrictions to the slices. -/
def sliceGaussManinTransport
    (hs₁ : IsLocalDiffeomorph (I.prod J₁) I' ∞ fun p : G × X₁ ↦ p.1 • s₁ p.2)
    (hcov₁ : ∀ y : P₁, ∃ g : G, ∃ x : X₁, g • s₁ x = y) (k : ℕ) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hs₀.isLocalHomeomorph).chartedSpaceComap (H := K₀)
    letI : IsManifold J₀ ∞ (Quiver.Total (InducedCategory (ActionCategory G P₀)
        fun x : X₀ ↦ ActionCategory.objEquiv G P₀ (s₀ x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs₀.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hs₁.isLocalHomeomorph).chartedSpaceComap (H := K₁)
    letI : IsManifold J₁ ∞ (Quiver.Total (InducedCategory (ActionCategory G P₁)
        fun x : X₁ ↦ ActionCategory.objEquiv G P₁ (s₁ x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs₁.isLocalHomeomorph).isManifold_chartedSpaceComap
    (TauCeti.Quiver.invariantSubcomplex J₁ J₁
        ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs₁.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs₁)).cohomology k ≃ₗ[ℝ]
      (TauCeti.Quiver.invariantSubcomplex J₀ J₀
        ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs₀.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs₀)).cohomology k :=
  haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
  ((hs₁.basicCohomologyEquivInvariantCohomology hcov₁ k).symm.trans
    (h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k)).trans
    (hs₀.basicCohomologyEquivInvariantCohomology hcov₀ k)

/-- The Gauss–Manin transport on presentations is the Gauss–Manin transport of basic cohomology,
read through the restrictions to the slices. -/
theorem sliceGaussManinTransport_def
    (hs₁ : IsLocalDiffeomorph (I.prod J₁) I' ∞ fun p : G × X₁ ↦ p.1 • s₁ p.2)
    (hcov₁ : ∀ y : P₁, ∃ g : G, ∃ x : X₁, g • s₁ x = y) (k : ℕ) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    h.sliceGaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hs₀ hcov₀ hs₁ hcov₁ k =
      ((hs₁.basicCohomologyEquivInvariantCohomology hcov₁ k).symm.trans
        (h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k)).trans
        (hs₀.basicCohomologyEquivInvariantCohomology hcov₀ k) :=
  (rfl)

/-- **Compatibility with the Morita comparison.** The restrictions to the slices intertwine the
Gauss–Manin transport of basic cohomology with the Gauss–Manin transport on presentations. -/
@[simp]
theorem sliceGaussManinTransport_basicCohomologyEquivInvariantCohomology
    (hs₁ : IsLocalDiffeomorph (I.prod J₁) I' ∞ fun p : G × X₁ ↦ p.1 • s₁ p.2)
    (hcov₁ : ∀ y : P₁, ∃ g : G, ∃ x : X₁, g • s₁ x = y) (k : ℕ) (c : basicCohomology I G I' P₁ k) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    h.sliceGaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hs₀ hcov₀ hs₁ hcov₁ k
        (hs₁.basicCohomologyEquivInvariantCohomology hcov₁ k c) =
      hs₀.basicCohomologyEquivInvariantCohomology hcov₀ k
        (h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k c) := by
  rw [sliceGaussManinTransport_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- **On presentations identified by a level transport, the Gauss–Manin transport is the
identity.** Let `e : P₀ ≃ P₁` be a `G`-equivariant diffeomorphism and `Φ` a smooth equivariant
homotopy from `i₀` to `i₁ ∘ e` along which `μ` moves linearly from `c₀` to `c₁`, and let
`s = e ∘ s₀`, a covering family of slices of `P₁` by
`TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul` and
`TauCeti.exists_smul_comp_eq_of_surjective`. The slices `e ∘ s₀` of `P₁` present the reduced space
at `c₁` with the same objects and arrows as the slices `s₀` of `P₀`, so a closed form `φ` on `X₀`
is invariant for one presentation exactly when it is for the other. The Gauss–Manin transport
from the presentation along `e ∘ s₀` to the presentation along `s₀` sends the class of every such
`φ` to the class of `φ`. -/
theorem sliceGaussManinTransport_mk_of_comp (e : P₀ ≃ₘ⟮I', I'⟯ P₁)
    (he : ∀ (g : G) p, e (g • p) = g • e p) {Φ : P₀ × Icc (0 : ℝ) 1 → M}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ) (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) (hΦ₀ : ∀ p, Φ (p, 0) = i₀ p)
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p))
    {s : X₀ → P₁} (hse : ∀ x, s x = e (s₀ x))
    (hs₁ : IsLocalDiffeomorph (I.prod J₀) I' ∞ fun p : G × X₀ ↦ p.1 • s p.2)
    (hcov₁ : ∀ y : P₁, ∃ g : G, ∃ x : X₀, g • s x = y) {k : ℕ} {φ : SmoothForm J₀ X₀ ℝ k} :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hs₀.isLocalHomeomorph).chartedSpaceComap (H := K₀)
    letI : IsManifold J₀ ∞ (Quiver.Total (InducedCategory (ActionCategory G P₀)
        fun x : X₀ ↦ ActionCategory.objEquiv G P₀ (s₀ x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs₀.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hs₁.isLocalHomeomorph).chartedSpaceComap (H := K₀)
    letI : IsManifold J₀ ∞ (Quiver.Total (InducedCategory (ActionCategory G P₁)
        fun x : X₀ ↦ ActionCategory.objEquiv G P₁ (s x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs₁.isLocalHomeomorph).isManifold_chartedSpaceComap
    ∀ (hφ₁ : φ ∈ (TauCeti.Quiver.invariantSubcomplex J₀ J₀
        ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs₁.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs₁)).closedForms k)
      (hφ₀ : φ ∈ (TauCeti.Quiver.invariantSubcomplex J₀ J₀
        ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs₀.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs₀)).closedForms k),
      h.sliceGaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hs₀ hcov₀
          hs₁ hcov₁ k (DeRhamSubcomplex.cohomology.mk _ k ⟨φ, hφ₁⟩) =
        DeRhamSubcomplex.cohomology.mk _ k ⟨φ, hφ₀⟩ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  intro hφ₁ hφ₀
  -- The transport is pullback along `e`, and restriction to the slices is natural for `e`.
  rw [sliceGaussManinTransport_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    h.gaussManinTransport_eq hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ e he hΦ hΦμ hΦG hΦ₀ hΦ₁,
    basicCohomology.equivOfDiffeomorph_apply]
  exact hs₀.basicCohomologyEquivInvariantCohomology_map_symm_mk contMDiff_id e.contMDiff he hcov₀
    hse hs₁ hcov₁ hφ₁ hφ₀

variable [FiniteDimensional ℝ E'] [I'.Boundaryless]

/-- **The Duistermaat–Heckman variation on the orbifold presentations of locally free reduced
spaces.** In the setting of `TauCeti.SmoothTwoForm.IsMomentMap.sliceGaussManinTransport`, let `σ` be
closed and `G`-invariant, and let `α` be an invariant one-form on `P₀` with
`α(ξ_{P₀}) = -(c₁ - c₀)(ξ)` on every fundamental vector field. Then the Gauss–Manin transport
carries the class of the reduced form `(i₁ ∘ s₁)^* σ` on the presentation of the reduced space at
`c₁` to the class of `(i₀ ∘ s₀)^* σ + d (s₀^* α)` on the presentation of the reduced space at
`c₀`. -/
theorem sliceGaussManinTransport_mk_mpullback
    (hs₁ : IsLocalDiffeomorph (I.prod J₁) I' ∞ fun p : G × X₁ ↦ p.1 • s₁ p.2)
    (hcov₁ : ∀ y : P₁, ∃ g : G, ∃ x : X₁, g • s₁ x = y) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {α : SmoothForm I' P₀ ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P₀ ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = (-(c₁ - c₀)) ξ) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    haveI := hi₀.isEmbedding.t2Space
    h.sliceGaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hs₀ hcov₀ hs₁ hcov₁ 2
        (DeRhamSubcomplex.cohomology.mk _ 2 ⟨SmoothForm.mpullback (i₁ ∘ s₁)
            (hi₁.contMDiff.comp (contMDiff_of_contMDiff_smul_slice hs₁.contMDiff)) σ,
          h.mpullback_comp_mem_closedForms_invariantSubcomplex hs₁ hσ hσinv hi₁.contMDiff hi₁G
            fun p ↦ mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))⟩) =
      DeRhamSubcomplex.cohomology.mk _ 2 ⟨SmoothForm.mpullback (i₀ ∘ s₀)
            (hi₀.contMDiff.comp (contMDiff_of_contMDiff_smul_slice hs₀.contMDiff)) σ,
          h.mpullback_comp_mem_closedForms_invariantSubcomplex hs₀ hσ hσinv hi₀.contMDiff hi₀G
            fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))⟩ +
        DeRhamSubcomplex.cohomology.mk _ 2 ⟨mextDerivₗ J₀ 1 (SmoothForm.mpullback s₀
            (contMDiff_of_contMDiff_smul_slice hs₀.contMDiff) α),
          hs₀.mem_closedForms_invariantSubcomplex_of_mpullback_eq
            (mextDerivₗ_mem_basicForms_of_apply_fundamentalVectorField_eq hαinv hα)
            (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) α)
            (SmoothForm.mextDerivₗ_mpullback _ _ 1 α).symm⟩ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := hi₀.isEmbedding.t2Space
  -- Each class on a presentation is the restriction of the class of its level.
  have hσd := (mem_closedForms_iff_mextDerivₗ_eq_zero J _).1 hσ.mem_closedForms
  have hi₀μ' (p : P₀) : μ (i₀ p) = c₀ := mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))
  have hi₁μ' (p : P₁) : μ (i₁ p) = c₁ := mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))
  have hc₁ := hs₁.basicCohomologyEquivInvariantCohomology_mk_of_mpullback_eq hcov₁
    (h.mpullback_mem_basicForms hσinv hi₁.contMDiff hi₁G hi₁μ')
    (by rw [SmoothForm.mextDerivₗ_mpullback, hσd, map_zero])
    (SmoothForm.mpullback_mpullback _ _ _ _ σ)
  have hc₀ := hs₀.basicCohomologyEquivInvariantCohomology_mk_of_mpullback_eq hcov₀
    (h.mpullback_mem_basicForms hσinv hi₀.contMDiff hi₀G hi₀μ')
    (by rw [SmoothForm.mextDerivₗ_mpullback, hσd, map_zero])
    (SmoothForm.mpullback_mpullback _ _ _ _ σ)
  have hcF := hs₀.basicCohomologyEquivInvariantCohomology_mk_of_mpullback_eq hcov₀
    (mextDerivₗ_mem_basicForms_of_apply_fundamentalVectorField_eq hαinv hα)
    (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) α)
    (SmoothForm.mextDerivₗ_mpullback _ _ 1 α).symm
  rw [← h.basicClass_def hσ hσinv hi₁.contMDiff hi₁G hi₁μ'] at hc₁
  rw [← h.basicClass_def hσ hσinv hi₀.contMDiff hi₀G hi₀μ'] at hc₀
  rw [← basicCohomology.transgression_def hαinv hα] at hcF
  rw [← hc₁, ← hc₀, ← hcF, sliceGaussManinTransport_basicCohomologyEquivInvariantCohomology,
    h.gaussManinTransport_basicClass hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hσ hσinv hαinv hα,
    map_add]

/-- **The Duistermaat–Heckman variation on orbifold presentations, with a connection form.** In the
setting of `TauCeti.SmoothTwoForm.IsMomentMap.sliceGaussManinTransport_mk_mpullback`, suppose that
`c₁ - c₀` is fixed by the coadjoint action, as for every value of a torus, and let `A` be a
`𝔤`-valued one-form on `P₀` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_{P₀}) = -ξ`. Then the
Gauss–Manin transport carries the reduced class at `c₁` to the reduced class at `c₀` plus the class
of `⟨c₁ - c₀, d (s₀^* A)⟩`:

`[ω_red(c₁)] = [ω_red(c₀)] + ⟨c₁ - c₀, [F]⟩` in `H²(Ω(S₀))`, with `F = d (s₀^* A)`.

The form `s₀^* A` is the restriction of the slice connection `π^* A` on the principal bundle
`X₀ × G` of the presentation to its unit section
(`TauCeti.mpullback_prodMk_one_sliceConnectionForm`), and `⟨c₁ - c₀, d (π^* A)⟩` is the pullback
of `⟨c₁ - c₀, F⟩` to the bundle (`TauCeti.mapCoeff_mextDerivₗ_sliceConnectionForm`); for a torus,
`d (π^* A)` is the curvature of the slice connection. -/
theorem sliceGaussManinTransport_mk_mpullback_of_connection
    (hs₁ : IsLocalDiffeomorph (I.prod J₁) I' ∞ fun p : G × X₁ ↦ p.1 • s₁ p.2)
    (hcov₁ : ∀ y : P₁, ∃ g : G, ∃ x : X₁, g • s₁ x = y) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀)
    {A : SmoothForm I' P₀ E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P₀ ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I' ξ p] = -ξ) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    haveI := hi₀.isEmbedding.t2Space
    h.sliceGaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hs₀ hcov₀ hs₁ hcov₁ 2
        (DeRhamSubcomplex.cohomology.mk _ 2 ⟨SmoothForm.mpullback (i₁ ∘ s₁)
            (hi₁.contMDiff.comp (contMDiff_of_contMDiff_smul_slice hs₁.contMDiff)) σ,
          h.mpullback_comp_mem_closedForms_invariantSubcomplex hs₁ hσ hσinv hi₁.contMDiff hi₁G
            fun p ↦ mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))⟩) =
      DeRhamSubcomplex.cohomology.mk _ 2 ⟨SmoothForm.mpullback (i₀ ∘ s₀)
            (hi₀.contMDiff.comp (contMDiff_of_contMDiff_smul_slice hs₀.contMDiff)) σ,
          h.mpullback_comp_mem_closedForms_invariantSubcomplex hs₀ hσ hσinv hi₀.contMDiff hi₀G
            fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))⟩ +
        DeRhamSubcomplex.cohomology.mk _ 2 ⟨SmoothForm.mapCoeff (F := E)
            (LinearMap.toContinuousLinearMap (c₁ - c₀)) (mextDerivₗ J₀ 1 (SmoothForm.mpullback s₀
              (contMDiff_of_contMDiff_smul_slice hs₀.contMDiff) A)),
          hs₀.mem_closedForms_invariantSubcomplex_of_mpullback_eq
            (mapCoeff_mextDerivₗ_mem_basicForms_of_connection hc hAinv hA)
            ((SmoothForm.mextDerivₗ_mapCoeff _ _).trans ((congrArg _
              (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) A)).trans (map_zero _)))
            (by rw [SmoothForm.mpullback_mapCoeff, SmoothForm.mextDerivₗ_mpullback])⟩ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := hi₀.isEmbedding.t2Space
  rw [h.sliceGaussManinTransport_mk_mpullback hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
    hs₀ hcov₀ hs₁ hcov₁ hσ hσinv
    (fun g ↦ Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g) (hc g))
    (fun p ξ ↦ Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA p ξ) (c₁ - c₀))]
  -- The pairing `α = ⟨c₁ - c₀, A⟩` has `d (s₀^* α) = ⟨c₁ - c₀, d (s₀^* A)⟩`.
  congr 2
  exact Subtype.ext ((congrArg (mextDerivₗ J₀ 1) (SmoothForm.mpullback_mapCoeff _ _ _ A)).trans
    (SmoothForm.mextDerivₗ_mapCoeff _ _))

end IsMomentMap

end SmoothTwoForm

end TauCeti
