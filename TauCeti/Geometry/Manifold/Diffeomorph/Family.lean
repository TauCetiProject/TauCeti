/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Data.Set.InjOnUnion
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Topology.Compactness.Injectivity

/-!
# Smooth families of diffeomorphisms

Let `f p : M ≃ₘ^n⟮I, J⟯ N` be a family of `C^n` diffeomorphisms, `1 ≤ n`, indexed by the points
`p` of a manifold `P`, which is jointly `C^n`: `(p, x) ↦ f p x` is `C^n` on `P × M`. Then the
family of inverses `(p, y) ↦ (f p)⁻¹ y` is jointly `C^n` as well
(`Diffeomorph.contMDiff_symm_family`), and the fibre-preserving map `(p, x) ↦ (p, f p x)` is a
`C^n` diffeomorphism of `P × M` onto `P × N` (`Diffeomorph.prodCongrRight`), whose inverse is the
map `(p, y) ↦ (p, (f p)⁻¹ y)` of the inverse family. This is the smooth counterpart of
`Equiv.prodCongrRight`; `Diffeomorph.prodCongrLeft` is the counterpart of `Equiv.prodCongrLeft`,
with the parameter in the second factor, `(x, p) ↦ (f p x, p)`. Smoothness of each inverse
`(f p)⁻¹` separately does not give joint smoothness of the inverse family: the derivative of
`(p, y) ↦ (f p)⁻¹ y` in the parameter direction also involves the parameter derivative of `f`.
So a construction that modifies a product map fibre by fibre, through diffeomorphisms of the
fibres depending smoothly on a parameter, yields a diffeomorphism of the total space.

Conversely, being a diffeomorphism is stable in smooth families with compact support: if
`φ : P × M → N` is `C^n` near `{p₀} × M`, with `M` finite-dimensional and `N` Hausdorff, the slice
`x ↦ φ (p₀, x)` is a diffeomorphism `f₀`, and the slices near `p₀` agree with `f₀` off a fixed
compact set `K`, then every slice `x ↦ φ (p, x)` for `p` near `p₀` is a diffeomorphism
(`TauCeti.eventually_exists_diffeomorph_coe_eq_of_isCompact`). Near each point `(p₀, x)` the map
`(p, x) ↦ (p, φ (p, x))` is a local diffeomorphism, hence locally injective and locally onto.
Compactness makes these local statements uniform on a compact neighbourhood `L` of `K` and on
`f₀ '' K`: the slices near `p₀` are injective on `L`
(`TauCeti.eventually_injOn_of_injOn_fst_prodMk`) and map `K` into `f₀ '' L`, so two points with
the same image both lie in `L` unless both lie off `K`, where the slice is the injective map `f₀`.
A point `w` off `f₀ '' K` is the image under the slice of `f₀⁻¹ w`, which lies off `K`, and the
local inverses reach the points of the compact set `f₀ '' K`. No compactness of `M` is needed, and
a compact `M` is the case `K = M` (`TauCeti.eventually_exists_diffeomorph_coe_eq`).

The proof is the inverse function theorem
(`TauCeti.isLocalDiffeomorph_of_mfderiv_eq`). For a jointly `C^n` map `φ : P × M → N`, the
differential of `F (p, x) = (p, φ (p, x))` at `z` is block triangular,

`(u, v) ↦ (u, A u + B v)`,

where `A` and `B` are the differentials of `φ` in the parameter and in the fibre. When `B` is
invertible, so is this map (`ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq`), with inverse
`(u, w) ↦ (u, B⁻¹ (w - A u))`; this needs no finite-dimensionality. So `F` is a local
diffeomorphism as soon as the differential of every slice `x ↦ φ (p, x)` is invertible
(`TauCeti.isLocalDiffeomorph_fst_prodMk`), and a bijective local diffeomorphism is a
diffeomorphism (`IsLocalDiffeomorph.diffeomorphOfBijective`). The global results use boundaryless
source manifolds to apply the inverse function theorem at every point of `P × M`.

## Main results

* `TauCeti.isLocalDiffeomorphAt_fst_prodMk`: if `φ` is `C^n` on an open set, the map
  `(p, x) ↦ (p, φ (p, x))` is a `C^n` local diffeomorphism at an interior point in that set
  where the fibre differential is invertible.
* `TauCeti.isLocalDiffeomorph_fst_prodMk`: if `φ` is `C^n` and every slice `x ↦ φ (p, x)` has
  invertible differentials, then `(p, x) ↦ (p, φ (p, x))` is a `C^n` local diffeomorphism.
* `TauCeti.eventually_isLocalDiffeomorph_of_isCompact`: over a finite-dimensional source, the
  slices near a local diffeomorphism which agree with it off a fixed compact set are local
  diffeomorphisms.
* `TauCeti.eventually_exists_diffeomorph_coe_eq_of_isCompact`: over a finite-dimensional source,
  the slices near a diffeomorphic slice which agree with it off a fixed compact set are
  diffeomorphisms.
* `TauCeti.eventually_exists_diffeomorph_coe_eq`: over a compact finite-dimensional source, the
  slices near a diffeomorphic slice are diffeomorphisms.
* `TauCeti.eventually_exists_diffeomorph_comp_of_mem_of_isCompact`,
  `TauCeti.eventually_exists_diffeomorph_comp_of_mem`: the same for a family of points of an open
  set `W` followed by a smooth map out of `W`, with compact support or over a compact source;
  near `p₀` the whole slice lies in `W`.
* `Diffeomorph.contMDiff_symm_family`: the inverses of a jointly `C^n` family of diffeomorphisms
  form a jointly `C^n` family; `Diffeomorph.contDiff_symm_family` is the same for normed spaces.
* `Diffeomorph.contMDiff_mpullback_family`: the pullbacks of a `C^k` vector field along a jointly
  `C^n` family of diffeomorphisms form a jointly `C^k` family, for `k + 1 ≤ n`.
* `Diffeomorph.prodCongrRight`, `Diffeomorph.prodCongrLeft`: the diffeomorphisms
  `(p, x) ↦ (p, f p x)` and `(x, p) ↦ (f p x, p)` of a jointly `C^n` family `f`.
* `TauCeti.exists_contMDiff_inverse_slices_of_deriv_pos`: the inverses of a jointly `C^n` family of
  surjective functions of a real variable with positive derivatives form a jointly `C^n` family.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 4.5 (the inverse function theorem for manifolds).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, proof of Theorem 9.4.7 (diffeomorphisms of `S² × S²` assembled from
  families of diffeomorphisms of the fibres).
-/

public section

open scoped Manifold ContDiff

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕂 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕂 E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕂 F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}
  [IsManifold I' n P] [IsManifold I n M] [IsManifold J n N]
  [BoundarylessManifold I' P] [BoundarylessManifold I M]

namespace TauCeti

omit [BoundarylessManifold I' P] [BoundarylessManifold I M] in
/-- Invertibility of the fibre differential at an interior point makes the map retaining the
parameter a local diffeomorphism there if the family is smooth near that point. -/
theorem isLocalDiffeomorphAt_fst_prodMk {φ : P × M → N} {s : Set (P × M)} {z : P × M}
    (hφ : ContMDiffOn (I'.prod I) J n φ s) (hs : IsOpen s) (hz : z ∈ s)
    (hIz : (I'.prod I).IsInteriorPoint z)
    (hn : 1 ≤ n) (hφ' : (mfderiv I J (fun x ↦ φ (z.1, x)) z.2).IsInvertible) :
    IsLocalDiffeomorphAt (I'.prod I) (I'.prod J) n (fun z : P × M ↦ (z.1, φ z)) z := by
  have hdiff : MDifferentiableAt (I'.prod I) J φ z :=
    (hφ.contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt (by
      rintro rfl
      exact absurd hn (by simp))
  -- Read the differential as a map between the model spaces of the charts.
  obtain ⟨T, hT⟩ : ∃ T : E' × E →L[𝕂] E' × F,
      mfderiv (I'.prod I) (I'.prod J) (fun z : P × M ↦ (z.1, φ z)) z = T := ⟨_, rfl⟩
  have hd (v : E' × E) : T v = (v.1, mfderiv (I'.prod I) J φ z v) := by
    rw [← hT, mfderiv_prodMk mdifferentiableAt_fst hdiff, mfderiv_fst]
    -- This is `prod_apply`, read through `TangentSpace` being the model space.
    exact ContinuousLinearMap.prod_apply _ _ v
  -- The differential keeps the parameter coordinate and acts on the fibre by the slice
  -- differential, so it is invertible exactly when the slice differential is.
  have hfst : ContinuousLinearMap.fst 𝕂 E' F ∘L T = ContinuousLinearMap.fst 𝕂 E' E :=
    ContinuousLinearMap.ext fun v ↦ by simp [hd]
  have hslice : mfderiv I J (fun x ↦ φ (z.1, x)) z.2 =
      mfderiv (I'.prod I) J φ z ∘L ContinuousLinearMap.inr 𝕂 E' E := by
    have hincl : MDifferentiableAt I (I'.prod I) (fun x : M ↦ (z.1, x)) z.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    calc
      _ = mfderiv (I'.prod I) J φ z ∘L mfderiv I (I'.prod I) (fun x ↦ (z.1, x)) z.2 :=
        mfderiv_comp z.2 hdiff hincl
      _ = _ := congrArg (mfderiv (I'.prod I) J φ z).comp mfderiv_prod_right
  have hblock : ContinuousLinearMap.snd 𝕂 E' F ∘L T ∘L ContinuousLinearMap.inr 𝕂 E' E =
      mfderiv I J (fun x ↦ φ (z.1, x)) z.2 :=
    ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hd,
        ContinuousLinearMap.coe_snd']
      exact (congrArg (fun L ↦ L v) hslice).symm
  obtain ⟨e, he⟩ := (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst).2 (hblock ▸ hφ')
  exact isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_fst.contMDiffOn.prodMk hφ)
    hs hz hIz hn (he.trans hT.symm)

/-- **A map with invertible fibre differentials, paired with the parameter, is a local
diffeomorphism.** If `φ : P × M → N` is `C^n`, `1 ≤ n`, and every slice `x ↦ φ (p, x)` has
invertible differentials, then `(p, x) ↦ (p, φ (p, x))` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_fst_prodMk {φ : P × M → N} (hφ : ContMDiff (I'.prod I) J n φ)
    (hn : 1 ≤ n) (hφ' : ∀ z : P × M, (mfderiv I J (fun x ↦ φ (z.1, x)) z.2).IsInvertible) :
    IsLocalDiffeomorph (I'.prod I) (I'.prod J) n fun z : P × M ↦ (z.1, φ z) :=
  fun z ↦ isLocalDiffeomorphAt_fst_prodMk hφ.contMDiffOn isOpen_univ (Set.mem_univ z)
    BoundarylessManifold.isInteriorPoint hn (hφ' z)

section Compact

open Filter Function Set Topology

variable [FiniteDimensional 𝕂 E]

omit [CompleteSpace E'] [BoundarylessManifold I' P] in
/-- **Local diffeomorphisms persist in smooth families with compact support.** Let `φ : P × M → N`
be `C^n`, `1 ≤ n`, on an open set containing `{p₀} × K` for a closed compact subset `K` of a
boundaryless finite-dimensional manifold `M`. If the slice `x ↦ φ (p₀, x)` is a `C^n` local
diffeomorphism, and for `p` near `p₀` the slice `x ↦ φ (p, x)` agrees with it off `K`, then for
every `p` near `p₀` the slice `x ↦ φ (p, x)` is a `C^n` local diffeomorphism. -/
theorem eventually_isLocalDiffeomorph_of_isCompact {φ : P × M → N} {s : Set (P × M)}
    (hφ : ContMDiffOn (I'.prod I) J n φ s) (hs : IsOpen s) (hn : 1 ≤ n) {p₀ : P} {K : Set M}
    (hK : IsCompact K) (hKc : IsClosed K) (hs₀ : ∀ x ∈ K, (p₀, x) ∈ s)
    (hφ₀ : IsLocalDiffeomorph I J n fun x ↦ φ (p₀, x))
    (hφK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, φ (p, x) = φ (p₀, x)) :
    ∀ᶠ p in 𝓝 p₀, IsLocalDiffeomorph I J n fun x ↦ φ (p, x) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold J 1 N := IsManifold.of_le hn
  have : IsManifold I' 1 P := IsManifold.of_le hn
  have hsub : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, (p, x) ∈ s :=
    hK.eventually_forall_of_forall_eventually fun x hx ↦ hs.mem_nhds (hs₀ x hx)
  have hinj : ∀ᶠ p in 𝓝 p₀, ∀ x, Injective (mfderiv I J (curry φ p) x) :=
    eventually_forall_injective_mfderiv_of_isCompact_of_eventually_eq (F := curry φ)
      (fun x hx ↦ (uncurry_curry φ).symm ▸ hφ.contMDiffAt (hs.mem_nhds (hs₀ x hx))) hn
      (fun x ↦ (hφ₀.isInvertible_mfderiv hn0 x).injective) hK hKc hφK
  filter_upwards [hsub, hinj, hφK] with p hps hpinj hpK
  -- Each slice is `C^n`: near `K` by joint smoothness, off `K` because it agrees with the base
  -- slice.
  have hsmooth (x : M) : ContMDiffAt I J n (fun x ↦ φ (p, x)) x := by
    by_cases hx : x ∈ K
    · exact (hφ.contMDiffAt (hs.mem_nhds (hps x hx))).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
    · exact (hφ₀ x).contMDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (hKc.isOpen_compl.mem_nhds hx) hpK)
  -- Each slice has injective differential between spaces of the same finite dimension.
  intro x
  let e₀ := (hφ₀ x).mfderivToContinuousLinearEquiv hn0
  have : FiniteDimensional 𝕂 F := e₀.toLinearEquiv.finiteDimensional
  exact isLocalDiffeomorphAt_of_injective_mfderiv (fun x _ ↦ (hsmooth x).contMDiffWithinAt)
    isOpen_univ (mem_univ x) BoundarylessManifold.isInteriorPoint hn (hpinj x)
    e₀.toLinearEquiv.finrank_eq

variable [T2Space N]

/-- **Diffeomorphisms persist in smooth families with compact support.** Let `φ : P × M → N` be
`C^n`, `1 ≤ n`, on an open set containing `{p₀} × M`, where `M` is boundaryless and
finite-dimensional and `N` is Hausdorff. Suppose that the slice `x ↦ φ (p₀, x)` is a
diffeomorphism `f₀`, and that for `p` near `p₀` the slice `x ↦ φ (p, x)` agrees with `f₀` off a
fixed compact set `K`. Then for every `p` near `p₀` the slice `x ↦ φ (p, x)` is a diffeomorphism
as well. The manifold `M` need not be compact. -/
theorem eventually_exists_diffeomorph_coe_eq_of_isCompact {φ : P × M → N} {s : Set (P × M)}
    (hφ : ContMDiffOn (I'.prod I) J n φ s) (hs : IsOpen s) (hn : 1 ≤ n) {p₀ : P}
    (hs₀ : ∀ x, (p₀, x) ∈ s) (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hf₀ : ∀ x, φ (p₀, x) = f₀ x)
    {K : Set M} (hK : IsCompact K) (hφK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, φ (p, x) = f₀ x) :
    ∀ᶠ p in 𝓝 p₀, ∃ f : M ≃ₘ^n⟮I, J⟯ N, ⇑f = fun x ↦ φ (p, x) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have : T2Space M := f₀.toHomeomorph.isEmbedding.t2Space
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕂 E
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hslice₀ : (fun x ↦ φ (p₀, x)) = f₀ := funext hf₀
  have hφx (x : M) : ContMDiffAt (I'.prod I) J n φ (p₀, x) := hφ.contMDiffAt (hs.mem_nhds (hs₀ x))
  -- Near each `(p₀, x)`, the map `(p, x) ↦ (p, φ (p, x))` is a local diffeomorphism.
  have hG (x : M) : IsLocalDiffeomorphAt (I'.prod I) (I'.prod J) n
      (fun z : P × M ↦ (z.1, φ z)) (p₀, x) :=
    isLocalDiffeomorphAt_fst_prodMk hφ hs (hs₀ x) BoundarylessManifold.isInteriorPoint hn
      (hslice₀ ▸ f₀.isInvertible_mfderiv hn0)
  -- A compact set `L` with `K` in its interior; near `p₀` the slices are injective on `L` and
  -- map `K` into `f₀ '' L`.
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have hinjL : ∀ᶠ p in 𝓝 p₀, InjOn (fun x ↦ φ (p, x)) L :=
    eventually_injOn_of_injOn_fst_prodMk hL
      (fun x _ ↦ continuous_snd.continuousAt.comp (hG x).contMDiffAt.continuousAt)
      (fun x _ ↦ (hG x).exists_mem_nhds_injOn) (hslice₀ ▸ f₀.injective.injOn)
  have hmaps : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, φ (p, x) ∈ f₀ '' L :=
    hK.eventually_forall_of_forall_eventually fun x hx ↦
      (hφx x).continuousAt.preimage_mem_nhds (mem_of_superset
        ((f₀.toHomeomorph.isOpenMap _ isOpen_interior).mem_nhds
          (hf₀ x ▸ mem_image_of_mem f₀ (hKL hx))) (image_mono interior_subset))
  -- The images of the slices contain `f₀ '' K`, through the local inverses of `(p, x) ↦ (p, φ)`.
  have hrange : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ f₀ '' K, ∃ x, φ (p, x) = y :=
    (hK.image f₀.continuous).eventually_forall_of_forall_eventually fun y _ ↦ by
      have hL := hG (f₀.symm y)
      have hys : (p₀, y) ∈ hL.localInverse.source := by
        simpa [hf₀] using hL.localInverse_mem_source
      filter_upwards [hL.localInverse_open_source.mem_nhds hys] with q hq
      have h := hL.localInverse_right_inv hq
      have h₁ : (hL.localInverse q).1 = q.1 := congrArg Prod.fst h
      have h₂ : φ (hL.localInverse q) = q.2 := congrArg Prod.snd h
      exact ⟨(hL.localInverse q).2, by rw [← h₁]; exact h₂⟩
  have hloc := eventually_isLocalDiffeomorph_of_isCompact hφ hs hn hK hK.isClosed (fun x _ ↦ hs₀ x)
    (hslice₀ ▸ f₀.isLocalDiffeomorph) (hφK.mono fun p hp x hx ↦ (hp x hx).trans (hf₀ x).symm)
  filter_upwards [hinjL, hmaps, hrange, hloc, hφK] with p hpL hpm hpr hploc hpK
  -- Two points with the same image both lie in `L`, unless both lie off `K`.
  have hbij : Bijective fun x ↦ φ (p, x) :=
    f₀.bijective.bijective_of_eqOn_compl (fun x hx ↦ hpK x hx) (hKL.trans interior_subset) hpL
      hpm hpr
  exact ⟨hploc.diffeomorphOfBijective hbij, hploc.coe_diffeomorphOfBijective _⟩

/-- **Diffeomorphisms persist in smooth families out of a compact manifold.** Let `φ : P × M → N`
be `C^n`, `1 ≤ n`, on an open set containing `{p₀} × M`, where `M` is compact, boundaryless and
finite-dimensional and `N` is Hausdorff. If the slice `x ↦ φ (p₀, x)` is a diffeomorphism, then
for every `p` near `p₀` the slice `x ↦ φ (p, x)` is a diffeomorphism as well. -/
theorem eventually_exists_diffeomorph_coe_eq [CompactSpace M] {φ : P × M → N} {s : Set (P × M)}
    (hφ : ContMDiffOn (I'.prod I) J n φ s) (hs : IsOpen s) (hn : 1 ≤ n) {p₀ : P}
    (hs₀ : ∀ x, (p₀, x) ∈ s) (f₀ : M ≃ₘ^n⟮I, J⟯ N) (hf₀ : ∀ x, φ (p₀, x) = f₀ x) :
    ∀ᶠ p in 𝓝 p₀, ∃ f : M ≃ₘ^n⟮I, J⟯ N, ⇑f = fun x ↦ φ (p, x) :=
  eventually_exists_diffeomorph_coe_eq_of_isCompact hφ hs hn hs₀ f₀ hf₀ isCompact_univ
    (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)

/-- **Diffeomorphisms persist in smooth families read through an open set, with compact
support.** Let `u : P × M → X` be a `C^n` family of points of a manifold `X`, `1 ≤ n`, whose slice
at `p₀` lies in an open set `W`, and let `ψ : W → N` be a `C^n` map such that
`x ↦ ψ (u (p₀, x))` is a diffeomorphism `f₀`, where `M` is boundaryless and finite-dimensional and
`N` is Hausdorff. Suppose that for `p` near `p₀` the slice `u (p, ·)` agrees with `u (p₀, ·)` off a
fixed compact set `K`. Then for every `p` near `p₀` the whole slice `u (p, ·)` lies in `W`, and
`x ↦ ψ (u (p, x))` is a diffeomorphism. The manifold `M` need not be compact. -/
theorem eventually_exists_diffeomorph_comp_of_mem_of_isCompact {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace 𝕂 EX] [TopologicalSpace HX]
    {IX : ModelWithCorners 𝕂 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {W : TopologicalSpace.Opens X} {u : P × M → X}
    (hu : ContMDiff (I'.prod I) IX n u) {ψ : W → N} (hψ : ContMDiff IX J n ψ) (hn : 1 ≤ n)
    {p₀ : P} (hW₀ : ∀ x, u (p₀, x) ∈ W) (f₀ : M ≃ₘ^n⟮I, J⟯ N)
    (hψ₀ : ∀ x, ψ ⟨u (p₀, x), hW₀ x⟩ = f₀ x) {K : Set M} (hK : IsCompact K)
    (huK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, u (p, x) = u (p₀, x)) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hW : ∀ x, u (p, x) ∈ W) (f : M ≃ₘ^n⟮I, J⟯ N),
      ∀ x, f x = ψ ⟨u (p, x), hW x⟩ := by
  classical
  -- On the open set `s` where the family lies in `W`, `ψ ∘ u` is a `C^n` family of maps,
  -- extended by `f₀` off `s`; it is `f₀` at `p₀`.
  let s : TopologicalSpace.Opens (P × M) := ⟨u ⁻¹' W, W.isOpen.preimage hu.continuous⟩
  have hc : ContMDiff (I'.prod I) IX n fun q : s ↦ (⟨u q, q.property⟩ : W) :=
    (ContMDiff.subtypeVal_comp_iff W _).1 (hu.comp contMDiff_subtypeVal)
  let Φ (q : P × M) : N := if h : u q ∈ W then ψ ⟨u q, h⟩ else f₀ q.2
  have hΦ : ContMDiffOn (I'.prod I) J n Φ s := fun q hq ↦ by
    refine ((contMDiffAt_subtype_iff (U := s) (x := ⟨q, hq⟩)).1 ?_).contMDiffWithinAt
    have heq : (fun z : s ↦ Φ z) = fun z : s ↦ ψ ⟨u z, z.property⟩ :=
      funext fun z ↦ dite_eq_left z.property
    rw [heq]
    exact (hψ.comp hc).contMDiffAt
  have hΦ₀ (x : M) : Φ (p₀, x) = f₀ x := by
    simp only [Φ, dite_eq_left (hW₀ x), hψ₀]
  -- Near `p₀`, the whole slice lies in `W`: on `K` by compactness, off `K` because it agrees
  -- with the slice at `p₀`.
  have hWK : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, u (p, x) ∈ W :=
    hK.eventually_forall_of_forall_eventually fun x _ ↦
      hu.continuous.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds (hW₀ x))
  have hW : ∀ᶠ p in 𝓝 p₀, ∀ x, u (p, x) ∈ W := by
    filter_upwards [hWK, huK] with p hpK hpu x
    by_cases hx : x ∈ K
    · exact hpK x hx
    · exact hpu x hx ▸ hW₀ x
  -- Off `K` the slices of `Φ` near `p₀` are the slice at `p₀`, which is `f₀`.
  have hΦK : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, Φ (p, x) = f₀ x := by
    filter_upwards [huK] with p hpu x hx
    have hux : u (p, x) ∈ W := hpu x hx ▸ hW₀ x
    simp only [Φ, dite_eq_left hux]
    rw [← hψ₀ x]
    exact congrArg ψ (Subtype.ext (hpu x hx))
  filter_upwards [hW, eventually_exists_diffeomorph_coe_eq_of_isCompact hΦ s.isOpen hn hW₀ f₀ hΦ₀
    hK hΦK] with p hpW ⟨f, hf⟩
  exact ⟨hpW, f, fun x ↦ by rw [hf]; exact dite_eq_left _⟩

/-- **Diffeomorphisms persist in smooth families read through an open set.** Let
`u : P × M → X` be a `C^n` family of points of a manifold `X`, `1 ≤ n`, whose slice at `p₀` lies in
an open set `W`, and let `ψ : W → N` be a `C^n` map such that `x ↦ ψ (u (p₀, x))` is a
diffeomorphism `f₀`, where `M` is compact, boundaryless and finite-dimensional and `N` is
Hausdorff. Then for every `p` near `p₀` the whole slice `u (p, ·)` lies in `W`, and
`x ↦ ψ (u (p, x))` is a diffeomorphism. -/
theorem eventually_exists_diffeomorph_comp_of_mem [CompactSpace M] {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace 𝕂 EX] [TopologicalSpace HX]
    {IX : ModelWithCorners 𝕂 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {W : TopologicalSpace.Opens X} {u : P × M → X}
    (hu : ContMDiff (I'.prod I) IX n u) {ψ : W → N} (hψ : ContMDiff IX J n ψ) (hn : 1 ≤ n)
    {p₀ : P} (hW₀ : ∀ x, u (p₀, x) ∈ W) (f₀ : M ≃ₘ^n⟮I, J⟯ N)
    (hψ₀ : ∀ x, ψ ⟨u (p₀, x), hW₀ x⟩ = f₀ x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hW : ∀ x, u (p, x) ∈ W) (f : M ≃ₘ^n⟮I, J⟯ N),
      ∀ x, f x = ψ ⟨u (p, x), hW x⟩ :=
  eventually_exists_diffeomorph_comp_of_mem_of_isCompact hu hψ hn hW₀ f₀ hψ₀ isCompact_univ
    (.of_forall fun _ x hx ↦ absurd (mem_univ x) hx)

end Compact

end TauCeti

namespace Diffeomorph

variable {f : P → M ≃ₘ^n⟮I, J⟯ N}

/-- **The inverses of a smooth family of diffeomorphisms form a smooth family.** If
`(p, x) ↦ f p x` is `C^n` on `P × M`, `1 ≤ n`, then so is `(p, y) ↦ (f p)⁻¹ y` on `P × N`. -/
theorem contMDiff_symm_family (hf : ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2)
    (hn : 1 ≤ n) : ContMDiff (I'.prod J) I n fun z : P × N ↦ (f z.1).symm z.2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hn (by simp)
  let e : P × M ≃ P × N := Equiv.prodCongrRight fun p ↦ (f p).toEquiv
  let Φ := (TauCeti.isLocalDiffeomorph_fst_prodMk hf hn fun z ↦
    (f z.1).isInvertible_mfderiv hn0).diffeomorphOfBijective e.bijective
  -- `Φ` is `e` as a map, so its inverse is `e.symm`, whose second component is the family.
  have hΦ (z : P × N) : Φ.symm z = e.symm z := by
    have h : Φ (e.symm z) = z :=
      (congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) _).trans (e.apply_symm_apply z)
    calc Φ.symm z = Φ.symm (Φ (e.symm z)) := by rw [h]
      _ = e.symm z := Φ.symm_apply_apply _
  exact (contMDiff_snd.comp Φ.symm.contMDiff).congr fun z ↦ by simp [hΦ, e]

/-- **The pullbacks of a vector field along a smooth family of diffeomorphisms form a smooth
family.** If `(p, x) ↦ f p x` is `C^n` on `P × M` and the vector field `V` on `N` is `C^k`, with
`k + 1 ≤ n`, then `(p, x) ↦ ((f p)^* V) x` is `C^k` on `P × M`. -/
theorem contMDiff_mpullback_family [IsManifold I 1 M] [IsManifold J 1 N] {k : ℕ∞ω}
    (hf : ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2) {V : Π y : N, TangentSpace J y}
    (hV : ContMDiff J J.tangent k fun y ↦ (⟨y, V y⟩ : TangentBundle J N)) (hkn : k + 1 ≤ n) :
    ContMDiff (I'.prod I) I.tangent k fun z : P × M ↦
      (⟨z.2, VectorField.mpullback I J (f z.1) V z.2⟩ : TangentBundle I M) := by
  have hn : 1 ≤ n := le_add_self.trans hkn
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  -- The pullback at `x` is the image of `V (f p x)` under the differential of `(f p)⁻¹`.
  refine ((ContMDiff.contMDiff_tangentMap_family (f := fun p ↦ (f p).symm)
    (contMDiff_symm_family hf hn) hkn).comp
      (contMDiff_fst.prodMk (hV.comp (hf.of_le (le_self_add.trans hkn))))).congr fun ⟨p, x⟩ ↦ ?_
  rw [← (f p).tangentMap_symm_apply hn0 ⟨x, VectorField.mpullback I J (f p) V x⟩]
  exact congrArg (tangentMap J I (f p).symm)
    (congrArg (Bundle.TotalSpace.mk (f p x)) ((f p).mfderiv_apply_mpullback hn0 V x))

/-- **The inverses of a smooth family of diffeomorphisms of normed spaces form a smooth family.**
If `(p, x) ↦ f p x` is `C^n` on `E' × E`, `1 ≤ n`, then so is `(p, y) ↦ (f p)⁻¹ y` on `E' × F`.
This is `Diffeomorph.contMDiff_symm_family` for the model spaces. -/
theorem contDiff_symm_family {f : E' → E ≃ₘ^n⟮𝓘(𝕂, E), 𝓘(𝕂, F)⟯ F}
    (hf : ContDiff 𝕂 n fun z : E' × E ↦ f z.1 z.2) (hn : 1 ≤ n) :
    ContDiff 𝕂 n fun z : E' × F ↦ (f z.1).symm z.2 := by
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hf ⊢
  exact contMDiff_symm_family hf hn

/-- **A smooth family of diffeomorphisms is a diffeomorphism of the product.** For a family
`f p : M ≃ₘ^n⟮I, J⟯ N` such that `(p, x) ↦ f p x` is `C^n` on `P × M`, `1 ≤ n`, the map
`(p, x) ↦ (p, f p x)` is a `C^n` diffeomorphism of `P × M` onto `P × N`. Its inverse is
`(p, y) ↦ (p, (f p)⁻¹ y)` (`Diffeomorph.prodCongrRight_symm_apply`). This is the smooth
counterpart of `Equiv.prodCongrRight`. -/
def prodCongrRight (f : P → M ≃ₘ^n⟮I, J⟯ N)
    (hf : ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2) (hn : 1 ≤ n) :
    (P × M) ≃ₘ^n⟮I'.prod I, I'.prod J⟯ (P × N) where
  toEquiv := Equiv.prodCongrRight fun p ↦ (f p).toEquiv
  contMDiff_toFun := contMDiff_fst.prodMk hf
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_symm_family hf hn)

variable (hf : ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2) (hn : 1 ≤ n)

@[simp]
theorem coe_prodCongrRight : ⇑(prodCongrRight f hf hn) = fun z ↦ (z.1, f z.1 z.2) :=
  (rfl)

@[simp]
theorem prodCongrRight_apply (p : P) (x : M) : prodCongrRight f hf hn (p, x) = (p, f p x) :=
  (rfl)

@[simp]
theorem toEquiv_prodCongrRight :
    (prodCongrRight f hf hn).toEquiv = Equiv.prodCongrRight fun p ↦ (f p).toEquiv :=
  (rfl)

@[simp]
theorem prodCongrRight_symm_apply (p : P) (y : N) :
    (prodCongrRight f hf hn).symm (p, y) = (p, (f p).symm y) :=
  (rfl)

/-- **A smooth family of diffeomorphisms, with the parameter in the second factor, is a
diffeomorphism of the product.** For a family `f p : M ≃ₘ^n⟮I, J⟯ N` such that
`(x, p) ↦ f p x` is `C^n` on `M × P`, `1 ≤ n`, the map `(x, p) ↦ (f p x, p)` is a `C^n`
diffeomorphism of `M × P` onto `N × P`, with inverse `(y, p) ↦ ((f p)⁻¹ y, p)`. This is the smooth
counterpart of `Equiv.prodCongrLeft`. -/
def prodCongrLeft (f : P → M ≃ₘ^n⟮I, J⟯ N)
    (hf : ContMDiff (I.prod I') J n fun z : M × P ↦ f z.2 z.1) (hn : 1 ≤ n) :
    (M × P) ≃ₘ^n⟮I.prod I', J.prod I'⟯ (N × P) where
  toEquiv := Equiv.prodCongrLeft fun p ↦ (f p).toEquiv
  contMDiff_toFun := hf.prodMk contMDiff_snd
  contMDiff_invFun :=
    ((contMDiff_symm_family (hf.comp (contMDiff_snd.prodMk contMDiff_fst)) hn).comp
      (contMDiff_snd.prodMk contMDiff_fst)).prodMk contMDiff_snd

variable (hf' : ContMDiff (I.prod I') J n fun z : M × P ↦ f z.2 z.1)

@[simp]
theorem coe_prodCongrLeft : ⇑(prodCongrLeft f hf' hn) = fun z ↦ (f z.2 z.1, z.2) :=
  (rfl)

@[simp]
theorem prodCongrLeft_apply (x : M) (p : P) : prodCongrLeft f hf' hn (x, p) = (f p x, p) :=
  (rfl)

@[simp]
theorem toEquiv_prodCongrLeft :
    (prodCongrLeft f hf' hn).toEquiv = Equiv.prodCongrLeft fun p ↦ (f p).toEquiv :=
  (rfl)

@[simp]
theorem prodCongrLeft_symm_apply (y : N) (p : P) :
    (prodCongrLeft f hf' hn).symm (y, p) = ((f p).symm y, p) :=
  (rfl)

@[simp]
theorem prodCongrLeft_trans_prodComm :
    (prodCongrLeft f hf' hn).trans (prodComm J I' N P n) =
      (prodComm I I' M P n).trans
        (prodCongrRight f (hf'.comp (contMDiff_snd.prodMk contMDiff_fst)) hn) :=
  Diffeomorph.ext fun _ ↦ rfl

@[simp]
theorem prodCongrRight_trans_prodComm :
    (prodCongrRight f hf hn).trans (prodComm I' J P N n) =
      (prodComm I' I P M n).trans
        (prodCongrLeft f (hf.comp (contMDiff_snd.prodMk contMDiff_fst)) hn) :=
  Diffeomorph.ext fun _ ↦ rfl

section Symm

/-! The inverse of a family diffeomorphism is the diffeomorphism of the inverse family; this
needs the inverse family's hypotheses, a complete model and a boundaryless manifold `N`. -/

variable [CompleteSpace F] [BoundarylessManifold J N]

@[simp]
theorem prodCongrRight_symm :
    (prodCongrRight f hf hn).symm =
      prodCongrRight (fun p ↦ (f p).symm) (contMDiff_symm_family hf hn) hn :=
  (rfl)

@[simp]
theorem prodCongrLeft_symm :
    (prodCongrLeft f hf' hn).symm =
      prodCongrLeft (fun p ↦ (f p).symm)
        ((contMDiff_symm_family (hf'.comp (contMDiff_snd.prodMk contMDiff_fst)) hn).comp
          (contMDiff_snd.prodMk contMDiff_fst)) hn :=
  (rfl)

end Symm

end Diffeomorph

namespace TauCeti

open Function

/-- **Inverting a smooth family of increasing functions of a real variable.** Let `f (z, t)` be a
`C^n` function on `P × ℝ`, `1 ≤ n`, for a boundaryless real manifold `P`, whose slices in `t` have
positive derivative and are surjective. Then the inverses of the slices form a `C^n` function
`g (z, t)` on `P × ℝ`. -/
theorem exists_contMDiff_inverse_slices_of_deriv_pos {E H P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] {n : ℕ∞ω} [IsManifold I n P] [BoundarylessManifold I P]
    {f : P × ℝ → ℝ} (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) n f) (hn : 1 ≤ n)
    (hd : ∀ z t, 0 < deriv (fun t ↦ f (z, t)) t) (hs : ∀ z, Surjective fun t ↦ f (z, t)) :
    ∃ g : P × ℝ → ℝ, ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) n g ∧ (∀ z t, f (z, g (z, t)) = t) ∧
      ∀ z t, g (z, f (z, t)) = t := by
  have hmono (z : P) : StrictMono fun t ↦ f (z, t) := strictMono_of_deriv_pos (hd z)
  -- The family is a diffeomorphism of `P × ℝ` over `P`, by the inverse function theorem.
  have hloc := isLocalDiffeomorph_fst_prodMk hf hn fun q ↦ by
    have h := (differentiableAt_of_deriv_ne_zero (hd q.1 q.2).ne').hasDerivAt
    rw [mfderiv_eq_fderiv, (h.hasFDerivAt_equiv (hd q.1 q.2).ne').fderiv]
    simp only [ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv, ContinuousLinearMap.isInvertible_equiv]
  have hbij : Bijective fun q : P × ℝ ↦ (q.1, f q) := by
    refine ⟨fun q r h ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      obtain ⟨z, t⟩ := q
      obtain rfl : z = r.1 := h₁
      exact Prod.ext rfl ((hmono _).injective h₂)
    · obtain ⟨t, ht⟩ := hs q.1 q.2
      exact ⟨(q.1, t), Prod.ext rfl ht⟩
  let Ψ := hloc.diffeomorphOfBijective hbij
  have hΨ (q) : (((Ψ.symm q).1, f (Ψ.symm q)) : P × ℝ) = q :=
    (congrFun (hloc.coe_diffeomorphOfBijective hbij) _).symm.trans (Ψ.apply_symm_apply q)
  have hfg (z : P) (t : ℝ) : f (z, (Ψ.symm (z, t)).2) = t := by
    have h₁ : (Ψ.symm (z, t)).1 = z := congrArg Prod.fst (hΨ (z, t))
    have h₂ : f (Ψ.symm (z, t)) = t := congrArg Prod.snd (hΨ (z, t))
    rwa [← Prod.mk.eta (p := Ψ.symm (z, t)), h₁] at h₂
  exact ⟨fun q ↦ (Ψ.symm q).2, contMDiff_snd.comp Ψ.symm.contMDiff, hfg,
    fun z t ↦ (hmono z).injective (hfg z _)⟩

end TauCeti
