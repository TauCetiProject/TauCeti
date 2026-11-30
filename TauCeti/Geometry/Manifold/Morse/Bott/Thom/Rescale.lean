/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.SegmentHomotopy

/-!
# Self-maps of the negative disc-sphere pair that rescale a fibrewise automorphism

Let `i : S → M` be a critical submanifold of `f`, `g` a fibre metric on its normal bundle, and
suppose that the negative normal spaces form a vector bundle `ν⁻` of rank `r`. For `ε > 0` the
inclusion `ι : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` of the negative disc-sphere pair into the Thom pair
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscThomPairMap`) is an isomorphism on
relative singular homology and cohomology.

Let `A` be a fibrewise continuous linear automorphism of `ν⁻`, continuous on the total space. It
does not preserve `(D_ε, S_ε)` in general, since it changes the normal Hessian of a vector. Suppose
instead that `ρ` is a self-map of `(D_ε, S_ε)` that sends each `v ∈ D_ε` to `c v • A v` in the same
fibre, with `c v > 0` for `v ∈ S_ε`: for instance the radial normalization of `A` onto the level
sets of the normal Hessian. Then `ι ∘ ρ` and `A ∘ ι` are joined by the fibrewise straight-line
homotopy in `(ν⁻, ν⁻₀)` (`TauCeti.singularHomologyMap_eq_of_forall_pos_smul`), so `ρ` acts on the
homology of `(D_ε, S_ε)` as `A` acts on the homology of the Thom pair:
`ρ_* ≫ ι_* = ι_* ≫ A_*`
(`IsCriticalSubmanifold.singularHomologyMap_comp_negativeDiscThomPairMap_of_pos_smul`), and so
`ρ_* = ι_* ≫ A_* ≫ ι_*⁻¹` (`IsCriticalSubmanifold.singularHomologyMap_eq_of_pos_smul`), in the
namespace `TauCeti.SmoothEmbedding`. The same holds in cohomology
(`IsCriticalSubmanifold.singularCohomologyMap_negativeDiscThomPairMap_comp_of_pos_smul`). No
continuity of `c` is needed.

This is how the map of `(D_ε, S_ε)` into a sublevel through one Morse–Bott normal form is compared
on homology with the map through another, whose transition differs from the first by a fibrewise
automorphism of `ν⁻` after a deformation: the effect of the automorphism is then read off on the
Thom pair, where the Thom isomorphism computes it.

## References

* J. W. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton (1963), §3, Remark 3.3
  and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsCriticalSubmanifold

variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} {S : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  [I.Boundaryless] [IsManifold I 2 M] (h : i.IsCriticalSubmanifold f) {P : Type*}
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) {ε : ℝ} (r : ℕ)

/-- The inclusion `(D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` sends a vector of `D_ε` written as a negative normal
vector `w` over `p` to `w` in the total space of `ν⁻`. -/
private theorem negativeDiscThomPairMap_fst_apply_of_eq (hε : 0 < ε)
    (x : h.negativeDiscBundle hn P g ε) {p : S} {w : h.negativeNormalSpace hn g p}
    (hx : x.val = TotalSpace.mk' P p (w : i.isImmersion.NormalSpace p hn)) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    TopPair.Hom.fst (h.negativeDiscThomPairMap hn P g r hε) x =
      TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g s) p w := by
  obtain ⟨⟨p', w'⟩, hx'⟩ := x
  obtain ⟨rfl, hw⟩ := TotalSpace.mk.inj hx
  obtain rfl := eq_of_heq hw
  exact h.negativeDiscThomPairMap_fst_apply hn P g r hε _

variable {hn h g r} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 1 S]

/-- **A self-map of the negative disc-sphere pair rescaling a fibrewise automorphism acts on
homology as the automorphism.** Let `i` be a critical submanifold of `f`, `g` a fibre metric on its
normal bundle, and suppose that the negative normal spaces have continuous local frames of size `r`,
so that they form a vector bundle `ν⁻`. Let `A` be a fibrewise continuous linear automorphism of
`ν⁻`, continuous on the total space, and `ρ` a self-map of the negative disc-sphere pair
`(D_ε, S_ε)`, `ε > 0`, with `ρ v = c v • A v` in the fibre of `v` for every `v ∈ D_ε`, where
`c v > 0` for `v ∈ S_ε`. Then the inclusion `ι : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` intertwines `ρ` with the
map of Thom pairs of `A` on relative singular homology: `ρ_* ≫ ι_* = ι_* ≫ A_*`. -/
theorem singularHomologyMap_comp_negativeDiscThomPairMap_of_pos_smul
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) {A : ∀ s, h.negativeNormalSpace hn g s ≃L[ℝ] h.negativeNormalSpace hn g s}
    (hA : letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
      Continuous fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g s) v.proj
          (A v.proj v.snd))
    {ρ : h.negativeDiscSpherePair hn P g ε ⟶ h.negativeDiscSpherePair hn P g ε}
    {c : h.negativeDiscBundle hn P g ε → ℝ}
    (hρ : ∀ x, (TopPair.Hom.fst ρ x).val = TotalSpace.mk' P x.val.proj
      ((c x • A x.val.proj ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn
        x.property⟩ : h.negativeNormalSpace hn g x.val.proj) : i.isImmersion.NormalSpace _ hn))
    (hc : ∀ x : (h.negativeDiscSpherePair hn P g ε).snd,
      0 < c ((h.negativeDiscSpherePair hn P g ε).map x))
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (k : ℕ) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    TopPair.singularHomologyMap ρ R k ≫
        TopPair.singularHomologyMap (h.negativeDiscThomPairMap hn P g r hε) R k =
      TopPair.singularHomologyMap (h.negativeDiscThomPairMap hn P g r hε) R k ≫
        TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA) R k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := hV.vectorBundle
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  -- At `v ∈ D_ε`, `A ∘ ι` is `A v` and `ι ∘ ρ` is `c v • A v`, in the fibre of `v`.
  refine (singularHomologyMap_eq_of_forall_pos_smul
    (b := fun x : h.negativeDiscBundle hn P g ε ↦ x.val.proj)
    (s := fun x : h.negativeDiscBundle hn P g ε ↦ A x.val.proj
      ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn x.property⟩)
    (fun x ↦ ?_) (fun x ↦ ?_) hc R k).symm
  · rw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
    exact (congrArg (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA))
      (h.negativeDiscThomPairMap_fst_apply hn P g r hε x)).trans
        (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id S) hA _)
  · rw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
    exact h.negativeDiscThomPairMap_fst_apply_of_eq hn g r hε _ (hρ x)

/-- **A self-map of the negative disc-sphere pair rescaling a fibrewise automorphism acts on
cohomology as the automorphism.** Under the hypotheses of
`singularHomologyMap_comp_negativeDiscThomPairMap_of_pos_smul`, the inclusion
`ι : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` intertwines the map of Thom pairs of `A` with `ρ` on relative singular
cohomology: `ι^* ≫ ρ^* = A^* ≫ ι^*`. -/
theorem singularCohomologyMap_negativeDiscThomPairMap_comp_of_pos_smul
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) {A : ∀ s, h.negativeNormalSpace hn g s ≃L[ℝ] h.negativeNormalSpace hn g s}
    (hA : letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
      Continuous fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g s) v.proj
          (A v.proj v.snd))
    {ρ : h.negativeDiscSpherePair hn P g ε ⟶ h.negativeDiscSpherePair hn P g ε}
    {c : h.negativeDiscBundle hn P g ε → ℝ}
    (hρ : ∀ x, (TopPair.Hom.fst ρ x).val = TotalSpace.mk' P x.val.proj
      ((c x • A x.val.proj ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn
        x.property⟩ : h.negativeNormalSpace hn g x.val.proj) : i.isImmersion.NormalSpace _ hn))
    (hc : ∀ x : (h.negativeDiscSpherePair hn P g ε).snd,
      0 < c ((h.negativeDiscSpherePair hn P g ε).map x))
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (h.negativeDiscThomPairMap hn P g r hε) k ≫ TopPair.singularCohomologyMap ρ k =
      TopPair.singularCohomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA) k ≫
        TopPair.singularCohomologyMap (h.negativeDiscThomPairMap hn P g r hε) k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := hV.vectorBundle
  rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
  -- At `v ∈ D_ε`, `A ∘ ι` is `A v` and `ι ∘ ρ` is `c v • A v`, in the fibre of `v`.
  refine (singularCohomologyMap_eq_of_forall_pos_smul
    (b := fun x : h.negativeDiscBundle hn P g ε ↦ x.val.proj)
    (s := fun x : h.negativeDiscBundle hn P g ε ↦ A x.val.proj
      ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn x.property⟩)
    (fun x ↦ ?_) (fun x ↦ ?_) hc R K N k).symm
  · rw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
    exact (congrArg (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA))
      (h.negativeDiscThomPairMap_fst_apply hn P g r hε x)).trans
        (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id S) hA _)
  · rw [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
    exact h.negativeDiscThomPairMap_fst_apply_of_eq hn g r hε _ (hρ x)

/-- **The action on homology of a self-map of the negative disc-sphere pair rescaling a fibrewise
automorphism.** Under the hypotheses of
`singularHomologyMap_comp_negativeDiscThomPairMap_of_pos_smul`, the map induced by `ρ` on
`Hₖ(D_ε, S_ε)` is the map of Thom pairs of `A` on `Hₖ(ν⁻, ν⁻₀)`, conjugated by the isomorphism
`ι_* : Hₖ(D_ε, S_ε) ≅ Hₖ(ν⁻, ν⁻₀)` induced by the inclusion. -/
theorem singularHomologyMap_eq_of_pos_smul
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) {A : ∀ s, h.negativeNormalSpace hn g s ≃L[ℝ] h.negativeNormalSpace hn g s}
    (hA : letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
      Continuous fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g s) v.proj
          (A v.proj v.snd))
    {ρ : h.negativeDiscSpherePair hn P g ε ⟶ h.negativeDiscSpherePair hn P g ε}
    {c : h.negativeDiscBundle hn P g ε → ℝ}
    (hρ : ∀ x, (TopPair.Hom.fst ρ x).val = TotalSpace.mk' P x.val.proj
      ((c x • A x.val.proj ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn
        x.property⟩ : h.negativeNormalSpace hn g x.val.proj) : i.isImmersion.NormalSpace _ hn))
    (hc : ∀ x : (h.negativeDiscSpherePair hn P g ε).snd,
      0 < c ((h.negativeDiscSpherePair hn P g ε).map x))
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : ℕ) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    haveI := isIso_singularHomologyMap_negativeDiscThomPairMap hn h g r hdim hV hε R k
    TopPair.singularHomologyMap ρ R k =
      TopPair.singularHomologyMap (h.negativeDiscThomPairMap hn P g r hε) R k ≫
        TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA) R k ≫
          inv (TopPair.singularHomologyMap (h.negativeDiscThomPairMap hn P g r hε) R k) := by
  rw [← Category.assoc, ← singularHomologyMap_comp_negativeDiscThomPairMap_of_pos_smul hdim hV hε
    hA hρ hc R k, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end TauCeti.SmoothEmbedding.IsCriticalSubmanifold
