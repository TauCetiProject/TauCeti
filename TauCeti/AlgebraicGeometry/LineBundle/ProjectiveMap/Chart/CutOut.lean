/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Chart.Flat
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Chart.Ideal
public import TauCeti.RingTheory.MvPolynomial.CutOut

/-!
# Flatness of a reduced scheme whose dense points have ideals cut out by points

Let `L` be an invertible sheaf on a reduced scheme `Y` over `Spec R`, with global sections `s j`
indexed by a finite type `J`. Let `y b w` be `K`-points of `Y` with dense images and homogeneous
coordinates `v b w`, grouped by their images `Spec ψ b` in `Spec R`. On the chart of `s c`, a
polynomial over `R` lies in the kernel of the chart map exactly when its image under each `ψ b`
lies in the ideal `TauCeti.chartIdeal (Set.range (v b)) c` of the coordinates of the points over
`ψ b`.

So when these ideals are cut out by points `ψ b ∘ P a`, with `P a ∈ R ^ J`, with ranks `n` up to
a degree bound, the theorem `TauCeti.IsCutOut.eq_map_and_flat` on flat families of cut-out ideals
applies to the kernels of the chart maps. If `R` is local and the `ψ b` have no common nonzero
kernel element, and `Y` is covered by the affine charts of the `s c`, with surjective chart maps,
it follows that `Y` is flat over `Spec R`, and that the reductions of the kernels along a local
homomorphism `φ : R →+* k` are the ideals `I₀ c` cut out in the charts by the points `φ ∘ P a`.

This is the local form of the flatness of closures of points whose ideals are cut out by linear
systems: for such a closure in a projective space over a reduced base, it applies over the local
rings of the base, with the affine coordinates of the linear systems at a point as the `P a`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.InvertibleSheaf`:

* `mem_ker_coordinateRingHom_iff_forall_map_mem_chartIdeal`: the kernel of a chart map of a
  reduced scheme with dense points, through the ideals of the coordinates of the points in the
  chart.
* `eq_map_ker_coordinateRingHom_and_flat`: over a local ring, a reduced scheme whose dense points
  have ideals cut out by points is flat, and the reductions of the kernels of its chart maps are
  the ideals cut out at the closed point.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Shimura/ThetaModuli/FlatClosure.lean`, the local step of the proof of
`New.Variety.ThetaNull.exists_isFlatClosure`, where the flatness of the chart rings
(`New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut`) is passed to the closure.
-/

public section

open CategoryTheory IsLocalRing MvPolynomial

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry Scheme

universe u

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {J : Type u} (s : J → Γ(L.obj, ⊤))
  {R : Type u} [CommRing R] (f : Y ⟶ Spec (.of R)) {K : Type u} [Field K] {κ W : Type*}

/-- **The kernel of a chart map, through chart ideals.** Let `Y` be reduced over `Spec R`, with
`K`-points `y b w` whose images are dense, lying over `Spec ψ b`, with homogeneous coordinates
`v b w` for the sections `s`. A polynomial `p` over `R` lies in the kernel of the chart map of
`s c` iff for every `b` its image under `ψ b` lies in the ideal of the vectors `v b w` in the
chart `c`. -/
theorem mem_ker_coordinateRingHom_iff_forall_map_mem_chartIdeal [IsReduced Y]
    {ψ : κ → R →+* K} {y : κ → W → (Spec (.of K) ⟶ Y)}
    (hy : Dense (Set.range fun p : κ × W ↦ y p.1 p.2 (closedPoint K)))
    (hyf : ∀ b w, y b w ≫ f = Spec.map (CommRingCat.ofHom (ψ b))) {v : κ → W → J → K}
    (hv : ∀ b w,
      (y b w).IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of K)).inv (v b w j))
    (c : J) (p : MvPolynomial J R) :
    p ∈ RingHom.ker (L.coordinateRingHom s f.specHomRingHom c) ↔
      ∀ b, p.map (ψ b) ∈ chartIdeal (Set.range (v b)) c := by
  rw [L.mem_ker_coordinateRingHom_iff s f hy (v := fun p ↦ v p.1 p.2) (fun p ↦ hv p.1 p.2) c p]
  -- the points over `ψ b` are the `y b w`, and `mem_chartIdeal` unfolds the chart ideals
  simp [hyf, Prod.forall]

/-- **Flatness from ideals cut out by points, over a local ring.** Let `Y` be a reduced scheme
over `Spec R`, for a ring `R` with a local homomorphism `φ : R →+* k` to a field, and let `L` be
an invertible sheaf on `Y` with sections `s j`, `J` finite, whose nonvanishing loci are affine and
cover `Y`, with surjective chart maps. Let `y b w` be `K`-points of `Y` with dense images, lying
over `Spec ψ b`, with homogeneous coordinates `v b w`, where the `ψ b : R →+* K` have no common
nonzero kernel element. Let `1 < r`, let `i` be a degree bound for the ranks `n`, and let
`P a ∈ R ^ J` be points such that in every chart `c`, the ideal of the `v b w` is cut out by the
points `ψ b ∘ P a` and `I₀ c` is cut out by the points `φ ∘ P a`, all with ranks `n` up to `i`.

Then each `I₀ c` is the reduction along `φ` of the kernel of the chart map of `s c`, and `Y` is
flat over `Spec R`. -/
theorem eq_map_ker_coordinateRingHom_and_flat [IsReduced Y] [Finite J] {k : Type*} [Field k]
    {φ : R →+* k} [IsLocalHom φ] {ψ : κ → R →+* K} (hψ : ∀ a : R, (∀ b, ψ b a = 0) → a = 0)
    {y : κ → W → (Spec (.of K) ⟶ Y)}
    (hy : Dense (Set.range fun p : κ × W ↦ y p.1 p.2 (closedPoint K)))
    (hyf : ∀ b w, y b w ≫ f = Spec.map (CommRingCat.ofHom (ψ b))) {v : κ → W → J → K}
    (hv : ∀ b w,
      (y b w).IsHomogeneousCoordinates L.obj s fun j ↦ (ΓSpecIso (.of K)).inv (v b w j))
    (hcover : ⨆ c, L.obj.nonvanishingLocus (s c) = ⊤)
    (haff : ∀ c, IsAffineOpen (L.obj.nonvanishingLocus (s c)))
    (hsurj : ∀ c, Function.Surjective (L.coordinateRingHom s f.specHomRingHom c))
    {ι : Type*} {r i : ℕ} {n : ℕ → ℕ} {P : ι → J → R} {I₀ : J → Ideal (MvPolynomial J k)}
    (hI₀ : ∀ c, IsCutOut r i n c (fun a ↦ φ ∘ P a) (I₀ c))
    (hI : ∀ b c, IsCutOut r i n c (fun a ↦ ψ b ∘ P a) (chartIdeal (Set.range (v b)) c))
    (hr : 1 < r) (h_degree : IsDegreeBound J r n i) :
    (∀ c, I₀ c = (RingHom.ker (L.coordinateRingHom s f.specHomRingHom c)).map
      (MvPolynomial.map φ)) ∧ Flat f := by
  -- In each chart, the kernel of the chart map is the ideal of the flat family of cut-out ideals.
  have key (c : J) := (hI₀ c).eq_map_and_flat (fun b ↦ hI b c) hψ hr h_degree
    (L.mem_ker_coordinateRingHom_iff_forall_map_mem_chartIdeal s f hy hyf hv c)
  exact ⟨fun c ↦ (key c).1,
    L.flat_of_coordinateRingHom s f hcover haff hsurj fun c ↦ (key c).2⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
