/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Cohomological bounds from finite homogeneous covers of Proj

If the preimages of `r` positive-degree homogeneous basic opens of `Proj 𝒜` cover a scheme `X`
affine over `Proj 𝒜`, then `X` has vanishing quasi-coherent cohomology in degrees at least `r`. The
same bound holds for the higher direct images of quasi-coherent sheaves along any morphism from `X`
to a scheme with affine diagonal, for instance a separated or affine scheme. In particular it holds
for the composite of `X ⟶ Proj 𝒜` with `Proj.toSpecZero 𝒜`.

In particular, if `r` elements span a module `M`, then every scheme affine over `Proj (Sym M)`
satisfies these bounds, since the basic opens of the `r` corresponding linear forms cover
`Proj (Sym M)`.

These are the finite affine-cover bounds used for the high-degree part of projective-space
cohomology. No generation-in-degree-one or Noetherian hypothesis on the graded ring is needed, and
no freeness of `M`.

A Noetherian scheme of dimension below `q` that is affine over a projective spectrum is covered
by `q` such affine opens, so its quasi-coherent cohomology vanishes in degree `q`. In particular
this is Grothendieck's vanishing theorem for schemes projective over a Noetherian ring, over any
field, finite or not: a projective scheme of dimension `d` has no quasi-coherent cohomology above
degree `d`, whatever the dimension of the ambient projective space.

Over a base, only the fibres matter. Let `p : X ⟶ S` be universally closed and locally of finite
type, with `X` affine over a projective spectrum. If the fibre over `s` has dimension below `q`,
then `q` such basic opens cover the fibre, and therefore the preimage of an open neighbourhood of
`s`, since `p` is closed. Hence:

* over a local ring `R`, the open neighbourhoods of the closed point are all of `Spec R`, so
  quasi-coherent cohomology on `X` vanishes in degree `q` as soon as the closed fibre has
  dimension below `q`; for a projective surface over a two-dimensional local ring with a curve as
  closed fibre this is the vanishing of `H²`;
* over a base with affine diagonal, `R^q p_*` vanishes on quasi-coherent sheaves when every fibre
  has dimension below `q`.

These are the quasi-coherent, projective forms of the vanishing of higher direct images above
the fibre dimension (Stacks, Lemma 30.20.9 (02V7), proved there for coherent sheaves and proper
morphisms by the theorem on formal functions); the covering argument needs no Noetherian
hypothesis on the base.

## Main results

In the namespace `AlgebraicGeometry.Scheme.Hom`:

* `subsingleton_cohomology_of_card_le_of_isAffineHom_to_proj`: vanishing in degrees at least `r`
  when `r` homogeneous basic opens cover;
* `isZero_higherDirectImage_of_card_le_of_isAffineHom_to_proj`: the same bound for higher direct
  images to a scheme with affine diagonal;
* `subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra` and
  `isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projSymmetricAlgebra`: the bounds over
  `Proj (Sym M)` for a module `M` spanned by `r` elements;
* `subsingleton_cohomology_of_topologicalKrullDim_lt_of_isAffineHom_to_proj`: vanishing above the
  dimension of a Noetherian scheme affine over a projective spectrum;
* `subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt_of_isAffineHom_to_proj`:
  vanishing above the dimension of the closed fibre, over a local base;
* `isZero_higherDirectImage_of_forall_topologicalKrullDim_fiber_lt_of_isAffineHom_to_proj`:
  vanishing of higher direct images above the dimension of every fibre.

In the namespace `AlgebraicGeometry.Scheme.Modules`:

* `subsingleton_cohomology_of_topologicalKrullDim_lt`: Grothendieck vanishing for schemes
  projective over a Noetherian ring;
* `subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt`: vanishing above the
  dimension of the closed fibre, for schemes projective over a local ring.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise III.4.8.
* The Stacks Project, Lemma 30.4.2 (tag 01XI).
* The Stacks Project, Proposition 20.20.7 (tag 02UZ), Grothendieck vanishing.
* Adapted from QPainleve (Apache-2.0),
  [`Cohomology/Support.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Cohomology/Support.lean),
  the vanishing theorem over an infinite field.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type*}

/-- If the preimages of `r` positive-degree homogeneous basic opens of `Proj 𝒜` cover a scheme
affine over `Proj 𝒜`, its quasi-coherent cohomology vanishes in degrees at least `r`. The case
`r = 0` is that of an empty scheme. -/
theorem subsingleton_cohomology_of_card_le_of_isAffineHom_to_proj
    {X : Scheme.{u}} (f : X ⟶ Proj 𝒜) [IsAffineHom f]
    {s : Finset ι} (a : ι → A)
    (ha : ∀ i ∈ s, ∃ m, 0 < m ∧ a i ∈ 𝒜 m)
    (hcov : ⨆ i ∈ s, f ⁻¹ᵁ Proj.basicOpen 𝒜 (a i) = ⊤)
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) (hq : s.card ≤ q) :
    Subsingleton (Cohomology F q) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  refine Modules.subsingleton_cohomology_of_isAffineOpen_of_card_le F
    (fun i ↦ f ⁻¹ᵁ Proj.basicOpen 𝒜 (a i)) (fun i hi ↦ ?_)
    (by simpa only [Finset.sup_eq_iSup] using hcov) q hq
  obtain ⟨m, hm, hai⟩ := ha i hi
  exact (Proj.isAffineOpen_basicOpen 𝒜 _ hai hm).preimage f

/-- Let `X` be a scheme affine over `Proj 𝒜`, covered by the preimages of `r` positive-degree
homogeneous basic opens, and `h : X ⟶ Y` any morphism to a base with affine diagonal, for instance a
separated or affine base. Then the higher direct images of a quasi-coherent sheaf on `X` along `h`
vanish in degrees at least `r`. The morphism `h` need not factor through `Proj 𝒜`. -/
theorem isZero_higherDirectImage_of_card_le_of_isAffineHom_to_proj
    {X Y : Scheme.{u}} (f : X ⟶ Proj 𝒜) [IsAffineHom f]
    (h : X ⟶ Y) [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {s : Finset ι} (a : ι → A)
    (ha : ∀ i ∈ s, ∃ m, 0 < m ∧ a i ∈ 𝒜 m)
    (hcov : ⨆ i ∈ s, f ⁻¹ᵁ Proj.basicOpen 𝒜 (a i) = ⊤)
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) (hq : s.card ≤ q) :
    IsZero ((h.higherDirectImage q).obj F) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  refine h.isZero_higherDirectImage_of_card_le_of_affineCover
    (fun i ↦ f ⁻¹ᵁ Proj.basicOpen 𝒜 (a i))
    (by simpa only [Finset.sup_eq_iSup] using hcov) (fun i hi ↦ ?_) F q hq
  obtain ⟨m, hm, hai⟩ := ha i hi
  have : IsAffine (f ⁻¹ᵁ Proj.basicOpen 𝒜 (a i)).toScheme :=
    (Proj.isAffineOpen_basicOpen 𝒜 _ hai hm).preimage f
  -- a morphism from an affine scheme to a scheme with affine diagonal is affine
  exact IsAffineHom.of_comp_of_affine_diagonal _ (terminal.from Y)

/-- A scheme affine over `Proj (Sym M)` has no quasi-coherent cohomology in degrees at least
the size of a finite spanning family of `M`. In particular this applies to any closed subscheme
of projective space, without a flatness hypothesis. -/
theorem subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
    {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
    {X : Scheme.{u}} (f : X ⟶ Proj (SymmetricAlgebra.homogeneousSubmodule R M))
    [IsAffineHom f] {κ : Type*} [Fintype κ] (v : κ → M)
    (hv : Submodule.span R (Set.range v) = ⊤)
    (F : X.Modules) [F.IsQuasicoherent]
    (q : ℕ) (hq : Fintype.card κ ≤ q) : Subsingleton (Cohomology F q) := by
  classical
  refine f.subsingleton_cohomology_of_card_le_of_isAffineHom_to_proj (s := Finset.univ)
    (fun i ↦ _root_.SymmetricAlgebra.ι R M (v i))
    (fun i _ ↦ ⟨1, by decide, SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (v i)⟩)
    ?_ F q (by simpa using hq)
  simpa only [Finset.mem_univ, iSup_pos] using
    f.iSup_preimage_eq_top (SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M v hv)

/-- Let `X` be a scheme affine over `Proj (Sym M)`, and `h : X ⟶ Y` any morphism to a base with
affine diagonal, for instance to `Spec R`. Then the higher direct images along `h` of a
quasi-coherent sheaf on `X` vanish in degrees at least the size of a finite spanning family of `M`.
No flatness or Noetherian hypothesis is required. -/
theorem isZero_higherDirectImage_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
    {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
    {X Y : Scheme.{u}} (f : X ⟶ Proj (SymmetricAlgebra.homogeneousSubmodule R M))
    [IsAffineHom f] (h : X ⟶ Y) [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {κ : Type*} [Fintype κ] (v : κ → M)
    (hv : Submodule.span R (Set.range v) = ⊤)
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) (hq : Fintype.card κ ≤ q) :
    IsZero ((h.higherDirectImage q).obj F) := by
  classical
  refine f.isZero_higherDirectImage_of_card_le_of_isAffineHom_to_proj h (s := Finset.univ)
    (fun i ↦ _root_.SymmetricAlgebra.ι R M (v i))
    (fun i _ ↦ ⟨1, by decide, SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (v i)⟩)
    ?_ F q (by simpa using hq)
  simpa only [Finset.mem_univ, iSup_pos] using
    f.iSup_preimage_eq_top (SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M v hv)

/-- **Grothendieck vanishing for schemes affine over a projective spectrum.** On a Noetherian
scheme of dimension below `q` with an affine morphism to a projective spectrum, quasi-coherent
cohomology vanishes in degree `q`. -/
@[stacks 02UZ "for schemes affine over a projective spectrum, by a cover with `q` affine opens"]
theorem subsingleton_cohomology_of_topologicalKrullDim_lt_of_isAffineHom_to_proj
    {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X] (f : X ⟶ Proj 𝒜) [IsAffineHom f]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hq : topologicalKrullDim X < q) :
    Subsingleton (Cohomology F q) := by
  obtain ⟨a, ha, hcov⟩ := f.exists_iSup_preimage_basicOpen_eq_top_of_topologicalKrullDim_lt hq
  exact f.subsingleton_cohomology_of_card_le_of_isAffineHom_to_proj (s := Finset.univ) a
    (fun j _ ↦ ha j) (by simpa only [Finset.mem_univ, iSup_pos] using hcov) F q (by simp)

/-- **Vanishing above the dimension of the closed fibre.** Let `R` be a local ring and
`p : X ⟶ Spec R` universally closed and locally of finite type, where `X` has an affine morphism
to a projective spectrum, as a scheme projective over `R` does. If the fibre of `p` over the closed
point has dimension below `q`, every quasi-coherent sheaf on `X` has vanishing cohomology in
degree `q`. No other fibre is involved: the opens of `Spec R` containing the closed point are all
of `Spec R`. -/
@[stacks 02V7 "for quasi-coherent sheaves on schemes affine over a projective spectrum, over a
local base and in terms of the closed fibre"]
theorem subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt_of_isAffineHom_to_proj
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
    [UniversallyClosed p] [LocallyOfFiniteType p] (f : X ⟶ Proj 𝒜) [IsAffineHom f]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ}
    (hq : topologicalKrullDim (p.fiber (IsLocalRing.closedPoint R)) < q) :
    Subsingleton (Cohomology F q) := by
  -- Name the closed point as a point of the scheme `Spec R`, for instance search on its fibre.
  obtain ⟨s, hs₀⟩ : ∃ s : Spec (.of R), IsLocalRing.closedPoint R = s := ⟨_, rfl⟩
  rw [hs₀] at hq
  have := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (p.fiberToSpecResidueField s)
  obtain ⟨a, ha, hs⟩ := p.exists_mem_fiberSubsetOpen_iSup_preimage_basicOpen f s hq
  -- The only open of `Spec R` containing the closed point is `Spec R` itself.
  have hle :=
    (p.le_fiberSubsetOpen_iff _ ⊤).mp ((IsLocalRing.closedPoint_mem_iff _).mp (hs₀ ▸ hs)).ge
  rw [Scheme.Hom.preimage_top] at hle
  exact f.subsingleton_cohomology_of_card_le_of_isAffineHom_to_proj (s := Finset.univ) a
    (fun j _ ↦ ha j) (by simpa only [Finset.mem_univ, iSup_pos] using top_unique hle) F q
    (by simp)

/-- **Vanishing of higher direct images above the fibre dimension.** Let `p : X ⟶ S` be
universally closed and locally of finite type, to a scheme with affine diagonal (for instance a
separated one), where `X` has an affine morphism to a projective spectrum. If every fibre of `p`
has dimension below `q`, then `R^q p_* F = 0` for every quasi-coherent sheaf `F` on `X`. -/
@[stacks 02V7 "for quasi-coherent sheaves on schemes affine over a projective spectrum"]
theorem isZero_higherDirectImage_of_forall_topologicalKrullDim_fiber_lt_of_isAffineHom_to_proj
    {X S : Scheme.{u}} (p : X ⟶ S) [UniversallyClosed p] [LocallyOfFiniteType p]
    [IsAffineHom (pullback.diagonal (terminal.from S))] (f : X ⟶ Proj 𝒜) [IsAffineHom f]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ}
    (hq : ∀ s, topologicalKrullDim (p.fiber s) < q) :
    IsZero ((p.higherDirectImage q).obj F) := by
  -- Every point `s` has an affine neighbourhood `W` with `p ⁻¹ W` covered by the preimages of
  -- `q` positive-degree homogeneous basic opens, which are affine.
  have key (s : S) : ∃ W : S.Opens, IsAffineOpen W ∧ s ∈ W ∧
      IsZero (((p ∣_ W).higherDirectImage q).obj (F.restrict (p ⁻¹ᵁ W).ι)) := by
    have := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (p.fiberToSpecResidueField s)
    obtain ⟨a, ha, hs⟩ := p.exists_mem_fiberSubsetOpen_iSup_preimage_basicOpen f s (hq s)
    obtain ⟨W, hW, hsW, hWle⟩ := exists_isAffineOpen_mem_and_subset hs
    have hle : p ⁻¹ᵁ W ≤ ⨆ j, f ⁻¹ᵁ Proj.basicOpen 𝒜 (a j) :=
      (p.le_fiberSubsetOpen_iff _ W).mp hWle
    have : IsAffine W := hW
    have : IsAffineHom W.ι := IsAffineOpen.isAffineHom_ι hW
    have : IsAffineHom (p ⁻¹ᵁ W).ι :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_morphismRestrict p W)
        inferInstance
    refine ⟨W, hW, hsW, ((p ⁻¹ᵁ W).ι ≫ f).isZero_higherDirectImage_of_card_le_of_isAffineHom_to_proj
      (p ∣_ W) (s := Finset.univ) a (fun j _ ↦ ha j) (top_unique fun y _ ↦ ?_) _ q (by simp)⟩
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hle y.property)
    -- `(p ⁻¹ᵁ W).ι y` is `y` viewed as a point of `X`.
    have : y ∈ ⨆ j, ((p ⁻¹ᵁ W).ι ≫ f) ⁻¹ᵁ Proj.basicOpen 𝒜 (a j) :=
      TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by
        rwa [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply (p ⁻¹ᵁ W) y]⟩
    simpa only [Finset.mem_univ, iSup_pos] using this
  choose W _ hsW hzero using key
  exact (p.isZero_higherDirectImage_iff_of_iSup_eq_top W
    (top_unique fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hsW s⟩) F q).mpr hzero

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- **Grothendieck vanishing on projective schemes.** If `X` is projective over a Noetherian ring
`R` and has dimension below `q`, every quasi-coherent sheaf on `X` has vanishing cohomology in
degree `q`. -/
@[stacks 02UZ "for schemes projective over a Noetherian ring"]
theorem subsingleton_cohomology_of_topologicalKrullDim_lt (R : Type u) [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hq : topologicalKrullDim X < q) :
    Subsingleton (Cohomology F q) := by
  obtain ⟨M, _, _, _, f, _, -⟩ := IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  have := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of R))
  exact f.subsingleton_cohomology_of_topologicalKrullDim_lt_of_isAffineHom_to_proj F hq

open Scheme.Hom in
/-- **Vanishing above the dimension of the closed fibre, on projective schemes over a local
ring.** If `X` is projective over a local ring `R` and its fibre over the closed point has dimension
below `q`, every quasi-coherent sheaf on `X` has vanishing cohomology in degree `q`. -/
@[stacks 02V7 "for quasi-coherent sheaves on schemes projective over a local ring, in terms of
the closed fibre"]
theorem subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt (R : Type u)
    [CommRing R] [IsLocalRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ}
    (hq : topologicalKrullDim ((X ↘ Spec (.of R)).fiber (IsLocalRing.closedPoint R)) < q) :
    Subsingleton (Cohomology F q) := by
  obtain ⟨M, _, _, _, f, _, -⟩ := IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  exact subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt_of_isAffineHom_to_proj
    (X ↘ Spec (.of R)) f F hq

end AlgebraicGeometry.Scheme.Modules
