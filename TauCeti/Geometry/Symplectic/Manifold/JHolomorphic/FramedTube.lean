/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.OrientedTube
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# The Euler class of a line bundle vanishing along framed pseudoholomorphic curves

Let `E → B` be an oriented plane bundle over an almost complex manifold `(B, J)`, with a section
vanishing to order `mult i` along the cores `f i (S i)` of framed tubes `τ i : S i × ℂ → B`, and
nowhere else. The cap formula for the Euler class (`TauCeti.VectorBundleOrientation.`
`singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq`) writes
`z ⌢ e(E)` as `∑ i, mult i • (f i)_* y i` for classes `z` of `B` and `y i` of the cores satisfying
the orientation convention "core followed by fibre": at every point of a core, the local class of
`z` is the image under the tube of the local class of `y i` times the complex local orientation of
the fibre `ℂ`.

This file shows that the complex orientations satisfy that convention along pseudoholomorphic
cores. Let the cores `f i : S i → B` be pseudoholomorphic maps of almost complex manifolds
`(S i, j i)`, and let each tube have injective differential along its core (so it is
differentiable there), with fibre derivative `l` complex linear modulo the tangent space of the
core: `J (l 1) - l Complex.I` lies in the image of the differential of `f i`. Then the tube carries
the complex orientation of the core followed by `Complex.orientation` to the complex orientation
of `B`
(`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_model_complex`),
and the cap formula reads

`[B] ⌢ e(E) = ∑ i, mult i • (f i)_*[S i]`

for any classes `[B]`, `[S i]` whose local images are the local orientations of the complex
orientations, such as the fundamental classes of these orientations of closed manifolds
(`TauCeti.VectorBundleOrientation.singularCap_eulerClass_eq_sum_nsmul_of_isPseudoholomorphic`).
Thus, when the curves are framed by tubes, the Euler class caps to their weighted cycle, each curve
with its complex orientation. The intended use is the line bundle of a weighted pseudoholomorphic
divisor, where this would compare the cycle with the Poincaré dual of the first Chern class; that
reading still needs the identification of `e(E)` with `c₁(E)` and fundamental classes, which are not
provided here.

## Main results

* `TauCeti.VectorBundleOrientation.singularCap_eulerClass_eq_sum_nsmul_of_isPseudoholomorphic`:
  `z ⌢ e(E) = ∑ i, mult i • (f i)_* y i` for pseudoholomorphic framed cores and classes whose local
  images are the local orientations of the complex orientations.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (the limiting curve is Poincaré dual to the first
  Chern class).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (complex orientations along pseudoholomorphic
  curves and their normal bundles).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory AlgebraicTopology Module Set Topology Function

open scoped Manifold ContDiff

namespace TauCeti

namespace VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] [T2Space B] {E : B → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
  (o : VectorBundleOrientation ℂ E (Fin 2)) {s : ∀ b, E b}
  (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
  {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B}
  {EB EC HB HC : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [TopologicalSpace HB]
  [TopologicalSpace HC] {IB : ModelWithCorners ℝ EB HB} {IC : ModelWithCorners ℝ EC HC}
  [IB.Boundaryless] [IC.Boundaryless] [ChartedSpace HB B] [IsManifold IB ∞ B] [ChartedSpace EB B]
  [∀ i, T2Space (S i)] [∀ i, ChartedSpace HC (S i)] [∀ i, IsManifold IC ∞ (S i)]
  [∀ i, ChartedSpace EC (S i)] [∀ i, ChartedSpace (EC × ℂ) (S i × ℂ)] {m : ℕ}

/-- At a point of a pseudoholomorphic core whose tube has fibre derivative complex linear modulo
the core, the local class of a class of `B` with the local orientations of `J` is the image under
the tube of the local class of a class of the core with the local orientations of `j`, times the
complex local orientation of the fibre. -/
private theorem singularHomologyToLocalHomology_eq_localCross_of_isPseudoholomorphicAt
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace HC S] [IsManifold IC ∞ S]
    [ChartedSpace EC S] [ChartedSpace (EC × ℂ) (S × ℂ)] {f : S → B} {τ : S × ℂ → B}
    (h : IsFramedTube f τ) (j : SmoothAlmostComplexStructure IC S)
    (J : SmoothAlmostComplexStructure IB B) (hC : finrank ℝ EC = m + 1)
    (hB : finrank ℝ EB = m + 1 + 2) {x : S}
    (hf : IsPseudoholomorphicAt j J f x)
    (hν : ∃ w, mfderiv IC IB f x w =
      J (τ (x, 0)) (mfderiv 𝓘(ℝ, ℂ) IB (fun z ↦ τ (x, z)) 0 (1 : ℂ)) -
        mfderiv 𝓘(ℝ, ℂ) IB (fun z ↦ τ (x, z)) 0 Complex.I)
    (hinj : Function.Injective (mfderiv (IC.prod 𝓘(ℝ, ℂ)) IB τ (x, 0)))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))
    (hy : singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x (m + 1) y =
      ((j.orientation hC).toHomologicalOrientation hC x).val)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1 + 2)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B))
    (hz : singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (f x) (m + 1 + 2) z =
      ((J.orientation hB).toHomologicalOrientation hB (f x)).val) :
    singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f x)
        (m + 1 + 2) (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1 + 2)).map
          (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
      (h.localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) x (m + 1) 2 (m + 1 + 2) rfl).hom
        (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x (m + 1) y ⊗ₜ
          complexUnitLocalOrientation) := by
  -- The core of the tube is `f`.
  have hcore : (fun y ↦ τ (y, 0)) = f := funext h.apply_zero
  refine h.singularHomologyToLocalHomology_eq_localCross_complexUnitLocalOrientation hC hB
    (j.orientation hC) (J.orientation hB) x
    (j.isOrientationPreservingAt_prod_model_complex hC hB (fun w ↦ ?_) ?_ hinj)
    y hy z hz
  · rw [hcore, h.apply_zero]
    exact hf.mfderiv_apply_commute w
  · rwa [hcore]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
include hs in
/-- **The Euler class caps to the weighted pseudoholomorphic cycle.** Under the hypotheses of
`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`, let `(B, J)` and
the cores `(S i, j i)` be almost complex manifolds of dimensions `m + 3` and `m + 1`, let each core
`f i` be pseudoholomorphic, and let each tube `τ i` have injective differential at the points
`(x, 0)` of the zero section, with fibre derivative `l` complex linear modulo the
core: `J (l 1) - l Complex.I` is in the image of the differential of `f i` at `x`. Let
`z ∈ H_{m+3}(B; ℤ)` and `y i ∈ H_{m+1}(S i; ℤ)` be classes whose local images along the cores
are the local orientations of the complex orientations of `J` and `j i`, such as fundamental
classes of these orientations. Then

`z ⌢ e(E) = ∑ i, mult i • (f i)_* y i`.

So, for curves framed by tubes, this computes the cap product of `z` with the Euler class as the
weighted cycle of the curves, each with its complex orientation. (The intended use, identifying the
Poincaré dual of the first Chern class of a divisor's line bundle, additionally needs `e(E) = c₁(E)`
and fundamental classes.) -/
theorem singularCap_eulerClass_eq_sum_nsmul_of_isPseudoholomorphic
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hZd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (hZ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℝ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ W i),
      (e i).mapOrientation (Fin 2) (hWe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' range (f i) : Set (W i)), g i x ≠ 0) (mult : ι → ℕ)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ mult i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖)
    (J : SmoothAlmostComplexStructure IB B) (j : ∀ i, SmoothAlmostComplexStructure IC (S i))
    (hC : finrank ℝ EC = m + 1) (hB : finrank ℝ EB = m + 1 + 2)
    (hf : ∀ i, IsPseudoholomorphic (j i) J (f i))
    (hν : ∀ i x, ∃ w, mfderiv IC IB (f i) x w =
      J (τ i (x, 0)) (mfderiv 𝓘(ℝ, ℂ) IB (fun z ↦ τ i (x, z)) 0 (1 : ℂ)) -
        mfderiv 𝓘(ℝ, ℂ) IB (fun z ↦ τ i (x, z)) 0 Complex.I)
    (hinj : ∀ i x, Function.Injective (mfderiv (IC.prod 𝓘(ℝ, ℂ)) IB (τ i) (x, 0)))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1 + 2)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B))
    (hz : ∀ i x, singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (f i x)
      (m + 1 + 2) z = ((J.orientation hB).toHomologicalOrientation hB (f i x)).val)
    (y : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)))
    (hy : ∀ i x, singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x (m + 1) (y i) =
      (((j i).orientation hC).toHomologicalOrientation hC x).val) :
    ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (m + 1) (m + 1 + 2) (by omega)
        (o.eulerClass Complex.finrank_real_complex)) z =
      ∑ i, mult i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩)) (y i) :=
  o.singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq hs h hZd hZ hW hZW
    hWZ e hWe ho u g hu hg mult hsug hgτ (fun _ ↦ hC) (by omega) z y fun i x ↦
      singularHomologyToLocalHomology_eq_localCross_of_isPseudoholomorphicAt (h i) (j i) J hC hB
        ((hf i).isPseudoholomorphicAt x) (hν i x) (hinj i x) (y i) (hy i x) z (hz i x)

end VectorBundleOrientation

end TauCeti
