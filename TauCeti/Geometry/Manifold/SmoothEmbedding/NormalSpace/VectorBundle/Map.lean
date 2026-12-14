/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth maps between intrinsic normal bundles

A smooth commuting square between smooth embeddings induces a smooth map between their
intrinsic normal bundles. The construction loses one derivative: its fibre map is the ambient
differential, descended to the quotient by the tangent spaces of the embedded submanifolds.

The proof uses the smooth quotient presentation of the intrinsic normal bundle. On ambient
tangent representatives, the induced map is the tangent map of the ambient map, with its base
point identified by the commuting square.

When the ambient map `v : N → N'` carries an embedding `f : M → N` to an embedding `g : M → N'` of
the same manifold, the normal maps carry normal sections of `f` differentiable at a point to normal
sections of `g` differentiable there when `f`, `g` and `v` are `C²`
(`TauCeti.SmoothEmbedding.mdifferentiableAt_section_normalMap`). With invertible differential along
`f`, the normal maps are equivalences
(`TauCeti.SmoothEmbedding.normalSpaceEquivOfComp`) and form a diffeomorphism of normal bundles over
the identity of `M` (`TauCeti.SmoothEmbedding.normalBundleDiffeomorphOfComp`). For a
diffeomorphism `v`, a partial diffeomorphism `Θ` from the normal bundle of `g` to `N'`, such as a
tubular map or a normal form of a function near a critical submanifold, pulls back to the partial
diffeomorphism `v⁻¹ ∘ Θ ∘ dv` from the normal bundle of `f` to `N`
(`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`), which is continuous on the
preimage under `dv` of every set on which `Θ` is continuous, also off its source
(`TauCeti.SmoothEmbedding.continuousOn_comapNormalBundlePartialDiffeomorph`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, the normal-bundle construction
  preceding Theorem 6.24.
-/

public noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {𝕜 E V P E' V' P' H G H' G' M N M' N' : Type*}
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup V'] [NormedSpace 𝕜 V'] [FiniteDimensional 𝕜 V']
  [NormedAddCommGroup P'] [NormedSpace 𝕜 P'] [FiniteDimensional 𝕜 P']
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace H'] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 V G}
  {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 V' G'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N'] [ChartedSpace G' N']
  {n n' r : ℕ∞ω}

private def pullbackTangentMap
    (f : M → N) (g : M' → N') (u : M → M') (v : N → N')
    (_h : v ∘ f = g ∘ u)
    (p : TotalSpace V (f *ᵖ (TangentSpace J))) :
    TotalSpace V' (g *ᵖ (TangentSpace J')) :=
  ⟨u p.proj, tangentSpaceCast J' (v (f p.proj)) (g (u p.proj))
    (mfderiv J J' v (f p.proj) p.snd)⟩

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 E'] [FiniteDimensional 𝕜 V'] [TopologicalSpace M]
  [TopologicalSpace M'] in
/-- Lifting `pullbackTangentMap` to the ambient tangent bundle gives the ambient tangent map at
the lifted point. The base points agree by the commuting square, and over these equal base
points `tangentSpaceCast` identifies the two tangent spaces, by `heq_tangentSpaceCast`. -/
private theorem lift_pullbackTangentMap
    (f : M → N) (g : M' → N') (u : M → M') (v : N → N')
    (h : v ∘ f = g ∘ u) (p : TotalSpace V (f *ᵖ (TangentSpace J))) :
    Pullback.lift g (pullbackTangentMap (J := J) (J' := J') f g u v h p) =
      tangentMap J J' v (Pullback.lift f p) :=
  TotalSpace.ext (congrFun h p.proj).symm (heq_tangentSpaceCast (congrFun h p.proj) _)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 E'] [FiniteDimensional 𝕜 V'] in
private theorem contMDiff_pullbackTangentMap
    [IsManifold J (r + 1) N] [IsManifold J' (r + 1) N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n' M' N')
    (hfn : r ≤ n) (hgn : r ≤ n')
    (u : M → M') (v : N → N') (hv : ContMDiff J J' (r + 1) v)
    (h : v ∘ f = g ∘ u) :
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    ContMDiff (I.prod 𝓘(𝕜, V)) (I'.prod 𝓘(𝕜, V')) r
      (pullbackTangentMap (J := J) (J' := J') f g u v h) := by
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  rw [Bundle.Pullback.contMDiff_iff g (g.contMDiff.of_le hgn)]
  constructor
  · -- The base map is `C^r` because the embedding `g` reflects `C^r` regularity.
    have hu : ContMDiff I I' r u := (g.isSmoothEmbedding.of_le hgn).contMDiff_iff_comp.2
      (h ▸ (hv.of_le le_self_add).comp (f.contMDiff.of_le hfn))
    exact hu.comp (Bundle.contMDiff_proj (f *ᵖ (TangentSpace J)))
  · have hlift : ContMDiff (I.prod 𝓘(𝕜, V)) (J.prod 𝓘(𝕜, V)) r
        (fun p : TotalSpace V (f *ᵖ (TangentSpace J)) => Pullback.lift f p) :=
      ((Bundle.Pullback.contMDiff_iff f (f.contMDiff.of_le hfn)).mp contMDiff_id).2
    have htangent := (hv.contMDiff_tangentMap le_rfl).comp hlift
    exact htangent.congr (lift_pullbackTangentMap f g u v h)

/-- A commuting square between smooth embeddings induces a `C^r` map of their intrinsic normal
bundles when its map of ambient manifolds is `C^(r + 1)`; its map of embedded manifolds is then
`C^r`, since the target embedding reflects regularity. Thus the normal-bundle construction is
functorial with the expected one-derivative loss in the ambient map. -/
theorem contMDiff_normalBundleMap
    [IsManifold I (r + 1) M] [IsManifold J (r + 1) N]
    [IsManifold I' (r + 1) M'] [IsManifold J' (r + 1) N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n' M' N')
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hfn : r + 1 ≤ n) (hgn : r + 1 ≤ n')
    (hdim : Module.finrank 𝕜 P = Module.finrank 𝕜 V - Module.finrank 𝕜 E)
    (hdim' : Module.finrank 𝕜 P' = Module.finrank 𝕜 V' - Module.finrank 𝕜 E')
    {u : M → M'} {v : N → N'} (hv : ContMDiff J J' (r + 1) v) (h : v ∘ f = g ∘ u) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    ContMDiff (I.prod 𝓘(𝕜, P)) (I'.prod 𝓘(𝕜, P')) r
      (f.normalBundleMap (K := P) (K' := P') g hn hn' h) := by
  have : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  rw [f.contMDiff_normalBundle_iff hn hfn hdim]
  have hT := contMDiff_pullbackTangentMap f g
    ((le_add_right le_rfl).trans hfn) ((le_add_right le_rfl).trans hgn) u v hv h
  have hq := (g.contMDiff_normalQuotientMap hn' hgn hdim').comp hT
  convert hq using 1
  funext p
  exact f.normalBundleMap_normalQuotientMap g hn hn' h p

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V] [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 E'] [FiniteDimensional 𝕜 V']
  [NormedAddCommGroup P'] [NormedSpace 𝕜 P'] [FiniteDimensional 𝕜 P'] in
/-- The map of normal total spaces induced by a commuting square carries the zero section over `x`
to the zero section over `u x`. -/
theorem normalBundleMap_zeroSection (f : SmoothEmbedding I J n M N)
    (g : SmoothEmbedding I' J' n' M' N') (hn : n ≠ 0) (hn' : n' ≠ 0) {u : M → M'} {v : N → N'}
    (h : v ∘ f = g ∘ u) (x : M) :
    f.normalBundleMap (K := P) (K' := P') g hn hn' h
        (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) =
      zeroSection P' (fun x ↦ g.isImmersion.NormalSpace x hn') (u x) := by
  rw [normalBundleMap_apply, zeroSection_snd, map_zero, zeroSection_proj]
  rfl

/-! ### Squares over the identity of the embedded manifold -/

section OverId

variable (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I J' n' M N') (hn : n ≠ 0)
  (hn' : n' ≠ 0) {v : N → N'} (hvi : ∀ x, (mfderiv J J' v (f x)).IsInvertible) (h : v ∘ f = g)

/-- **The normal equivalences of a square over the identity.** Let `f : M → N` and `g : M → N'` be
embeddings of the same manifold and `v : N → N'` a map with `v ∘ f = g` whose differential is
invertible at `f x`. Then the normal map induced by `dv` at `x` (`normalMap`) is an equivalence of
normal spaces; it is `normalSpaceEquiv` for the identity of `M`. -/
def normalSpaceEquivOfComp (x : M) (hx : (mfderiv J J' v (f x)).IsInvertible) :
    f.isImmersion.NormalSpace x hn ≃L[𝕜] g.isImmersion.NormalSpace x hn' :=
  f.normalSpaceEquiv g (u := fun x ↦ x) hn hn' hx surjective_mfderiv_id (.of_eq h)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V] [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 V'] [NormedAddCommGroup P']
  [NormedSpace 𝕜 P'] [FiniteDimensional 𝕜 P'] in
/-- The normal equivalence of a square over the identity has the normal map as its underlying
continuous linear map. -/
theorem coe_normalSpaceEquivOfComp (x : M) (hx : (mfderiv J J' v (f x)).IsInvertible) :
    (f.normalSpaceEquivOfComp g hn hn' h x hx : f.isImmersion.NormalSpace x hn →L[𝕜]
      g.isImmersion.NormalSpace x hn') = f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h) :=
  normalSpaceEquiv_toContinuousLinearMap ..

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V] [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 V'] [NormedAddCommGroup P']
  [NormedSpace 𝕜 P'] [FiniteDimensional 𝕜 P'] in
/-- The normal equivalence of a square over the identity applies the normal map. -/
@[simp]
theorem normalSpaceEquivOfComp_apply {x : M} (hx : (mfderiv J J' v (f x)).IsInvertible)
    (w : f.isImmersion.NormalSpace x hn) :
    f.normalSpaceEquivOfComp g hn hn' h x hx w =
      f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h) w := by
  rw [← coe_normalSpaceEquivOfComp, ContinuousLinearEquiv.coe_coe]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V] [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 V'] [NormedAddCommGroup P']
  [NormedSpace 𝕜 P'] [FiniteDimensional 𝕜 P'] in
include hvi in
/-- For a square `v ∘ f = g` of embeddings of the same manifold over its identity, with `dv`
invertible along `f`, the map of normal total spaces is surjective. -/
theorem normalBundleMap_surjective :
    Surjective (f.normalBundleMap (K := P) (K' := P') g hn hn' (u := fun x ↦ x) h) := fun q ↦
  ⟨⟨q.proj, (f.normalSpaceEquivOfComp g hn hn' h q.proj (hvi q.proj)).symm q.snd⟩, by
    rw [normalBundleMap_apply, ← normalSpaceEquivOfComp_apply f g hn hn' h (hvi q.proj),
      ContinuousLinearEquiv.apply_symm_apply]⟩

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V] [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 V'] [NormedAddCommGroup P']
  [NormedSpace 𝕜 P'] [FiniteDimensional 𝕜 P'] in
/-- The normal map of a square `v ∘ f = g` over the identity sends the normal class of `w` to the
normal class of `dv w`, read in the tangent space at `g x = v (f x)`. -/
theorem normalMap_normalClass_of_comp {x : M} (w : TangentSpace J (f x)) :
    f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h) (f.isImmersion.normalClass x hn w) =
      g.isImmersion.normalClass x hn' (mfderiv J J' v (f x) w) := by
  rw [normalMap_normalClass]
  exact congrArg _ (eq_of_heq (heq_tangentSpaceCast (congrFun h x) _))

/-- **The normal maps of a square over the identity preserve differentiable sections.** Let
`v ∘ f = g` for `C²` embeddings `f` and `g` of the same manifold and a `C²` map `v`. The normal maps
induced by `dv` (`normalMap`) carry a normal section of `f` that is differentiable at `x` to a
normal section of `g` that is differentiable at `x`. -/
theorem mdifferentiableAt_section_normalMap [IsManifold I 2 M] [IsManifold J 2 N]
    [IsManifold J' 2 N'] (hfn : 2 ≤ n) (hgn : 2 ≤ n')
    (hdim : Module.finrank 𝕜 P = Module.finrank 𝕜 V - Module.finrank 𝕜 E)
    (hdim' : Module.finrank 𝕜 P' = Module.finrank 𝕜 V' - Module.finrank 𝕜 E)
    (hv : ContMDiff J J' 2 v) {ν : Π x, f.isImmersion.NormalSpace x hn} {x : M}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(𝕜, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) x) :
    letI := g.normalSpaceFiberBundle hn' hdim'
    MDifferentiableAt I (I.prod 𝓘(𝕜, P')) (fun y ↦ TotalSpace.mk' P' y
      (f.normalMap g (u := fun y ↦ y) hn hn' (.of_eq h) (ν y))) x := by
  have : IsManifold I (1 + 1) M := by rwa [one_add_one_eq_two]
  have : IsManifold J (1 + 1) N := by rwa [one_add_one_eq_two]
  have : IsManifold J' (1 + 1) N' := by rwa [one_add_one_eq_two]
  let := f.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  have hmap := f.contMDiff_normalBundleMap (P := P) (P' := P') (r := 1) g hn hn'
    (by rwa [one_add_one_eq_two]) (by rwa [one_add_one_eq_two]) hdim hdim' (u := fun y ↦ y)
    (by rwa [one_add_one_eq_two]) h
  convert (hmap.mdifferentiableAt one_ne_zero).comp x hν using 1
  funext y
  exact (normalBundleMap_apply f g hn hn' h (TotalSpace.mk' P y (ν y))).symm

/-! ### Normal bundles along an ambient map with invertible differential -/

variable {r : ℕ∞ω} [IsManifold I (r + 1) M] [IsManifold J (r + 1) N] [IsManifold J' (r + 1) N']
  (hfn : r + 1 ≤ n) (hgn : r + 1 ≤ n')
  (hdim : Module.finrank 𝕜 P = Module.finrank 𝕜 V - Module.finrank 𝕜 E)
  (hdim' : Module.finrank 𝕜 P' = Module.finrank 𝕜 V' - Module.finrank 𝕜 E)
  (hv : ContMDiff J J' (r + 1) v)

include hfn hgn hv in
/-- The normal equivalences of a square over the identity are `C^r` on total spaces. -/
private theorem contMDiff_normalSpaceEquivOfComp :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    ContMDiff (I.prod 𝓘(𝕜, P)) (I.prod 𝓘(𝕜, P')) r
      (fun p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        TotalSpace.mk' P' (E := fun x ↦ g.isImmersion.NormalSpace x hn') p.proj
          (f.normalSpaceEquivOfComp g hn hn' h p.proj (hvi p.proj) p.snd)) := by
  have : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  refine (f.contMDiff_normalBundleMap (P := P) (P' := P') g hn hn' hfn hgn hdim hdim' hv
    (u := fun x ↦ x) h).congr fun p ↦ ?_
  rw [normalBundleMap_apply, normalSpaceEquivOfComp_apply]

/-- **The normal bundles of an embedding along an ambient map.** Let `f : M → N` and
`g : M → N'` be smooth embeddings of the same manifold and `v : N → N'` a `C^(r + 1)` map with
`v ∘ f = g` whose differential is invertible at every point of `f`. Then the normal maps induced by
`dv` (`normalMap`) form a `C^r` diffeomorphism of the intrinsic normal bundles over the identity of
`M`; as a map it is `normalBundleMap` (`coe_normalBundleDiffeomorphOfComp`). -/
def normalBundleDiffeomorphOfComp :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^r⟮I.prod 𝓘(𝕜, P), I.prod 𝓘(𝕜, P')⟯
      TotalSpace P' (fun x ↦ g.isImmersion.NormalSpace x hn') :=
  haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := g.normalSpaceFiberBundle hn' hdim'
  letI := g.normalSpaceVectorBundle hn' hdim'
  bundleDiffeomorph (fun x ↦ f.normalSpaceEquivOfComp g hn hn' h x (hvi x))
    (contMDiff_normalSpaceEquivOfComp f g hn hn' hvi h hfn hgn hdim hdim' hv)

/-- The diffeomorphism of normal bundles applies the normal map induced by `dv` in each fibre. -/
@[simp]
theorem normalBundleDiffeomorphOfComp_apply
    (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    f.normalBundleDiffeomorphOfComp g hn hn' hvi h hfn hgn hdim hdim' hv p =
      ⟨p.proj, f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h) p.snd⟩ := by
  have : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  rw [← normalSpaceEquivOfComp_apply f g hn hn' h (hvi p.proj)]
  exact bundleDiffeomorph_apply _ _ p

/-- The diffeomorphism of normal bundles is the map of normal total spaces `normalBundleMap`
induced by the square `v ∘ f = g`. -/
theorem coe_normalBundleDiffeomorphOfComp :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    ⇑(f.normalBundleDiffeomorphOfComp g hn hn' hvi h hfn hgn hdim hdim' hv) =
      f.normalBundleMap (K := P) (K' := P') g hn hn' (u := fun x ↦ x) h := by
  funext p
  rw [normalBundleDiffeomorphOfComp_apply, normalBundleMap_apply]

/-- The inverse of the diffeomorphism of normal bundles applies, in each fibre, the inverse of the
normal equivalence `normalSpaceEquivOfComp` induced by `dv`. -/
@[simp]
theorem normalBundleDiffeomorphOfComp_symm_apply
    (p : TotalSpace P' (fun x ↦ g.isImmersion.NormalSpace x hn')) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    (f.normalBundleDiffeomorphOfComp g hn hn' hvi h hfn hgn hdim hdim' hv).symm p =
      ⟨p.proj, (f.normalSpaceEquivOfComp g hn hn' h p.proj (hvi p.proj)).symm p.snd⟩ := by
  have : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  let := g.normalSpaceVectorBundle hn' hdim'
  exact bundleDiffeomorph_symm_apply _ _ p

end OverId

/-! ### Partial diffeomorphisms out of normal bundles along an ambient diffeomorphism -/

section Comap

variable {r m : ℕ∞ω} [IsManifold I (r + 1) M] [IsManifold J (r + 1) N]
  [IsManifold J' (r + 1) N'] (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I J' n' M N')
  (hn : n ≠ 0) (hn' : n' ≠ 0) (hfn : r + 1 ≤ n) (hgn : r + 1 ≤ n')
  (hdim : Module.finrank 𝕜 P = Module.finrank 𝕜 V - Module.finrank 𝕜 E)
  (hdim' : Module.finrank 𝕜 P' = Module.finrank 𝕜 V' - Module.finrank 𝕜 E)
  (σ : N ≃ₘ^m⟮J, J'⟯ N') (hm : r + 1 ≤ m) (h : σ ∘ f = g)

/-- **A partial diffeomorphism out of a normal bundle, pulled back along an ambient
diffeomorphism.** Let `σ : N → N'` be a `C^m` diffeomorphism, `r + 1 ≤ m`, carrying an embedding
`f : M → N` to an embedding `g = σ ∘ f` of the same manifold, and let `Θ` be a `C^r` partial
diffeomorphism from the normal bundle of `g` to `N'`, such as a tubular map. Then
`σ⁻¹ ∘ Θ ∘ dσ` is a `C^r` partial diffeomorphism from the normal bundle of `f` to `N`, where `dσ`
is the diffeomorphism of normal bundles induced by `σ` (`normalBundleDiffeomorphOfComp`): it is
defined at a normal vector exactly when `Θ` is defined at its image under `dσ`
(`comapNormalBundlePartialDiffeomorph_source`), and `σ` carries it to `Θ ∘ dσ`
(`apply_comapNormalBundlePartialDiffeomorph`). -/
def comapNormalBundlePartialDiffeomorph
    (Θ : haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
      haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
      letI := g.normalSpaceFiberBundle hn' hdim'
      PartialDiffeomorph (I.prod 𝓘(𝕜, P')) J'
        (TotalSpace P' (fun x ↦ g.isImmersion.NormalSpace x hn')) N' r) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    PartialDiffeomorph (I.prod 𝓘(𝕜, P)) J
      (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) N r :=
  haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  letI := f.normalSpaceFiberBundle hn hdim
  letI := g.normalSpaceFiberBundle hn' hdim'
  (f.normalBundleDiffeomorphOfComp g hn hn'
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm)) h hfn hgn hdim hdim'
    (σ.contMDiff.of_le hm)).toPartialDiffeomorph.trans
      (Θ.trans (σ.symm.toPartialDiffeomorph.ofLE (le_self_add.trans hm)))

variable (Θ : haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := g.normalSpaceFiberBundle hn' hdim'
    PartialDiffeomorph (I.prod 𝓘(𝕜, P')) J'
      (TotalSpace P' (fun x ↦ g.isImmersion.NormalSpace x hn')) N' r)

/-- The pulled-back partial diffeomorphism sends a normal vector `v` at `x` to `σ⁻¹ (Θ (dσ v))`. -/
@[simp]
theorem comapNormalBundlePartialDiffeomorph_apply
    (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ p =
      σ.symm (Θ ⟨p.proj, f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h) p.snd⟩) := by
  simp only [comapNormalBundlePartialDiffeomorph, PartialDiffeomorph.coe_trans, Function.comp_apply]
  simp

/-- The inverse of the pulled-back partial diffeomorphism sends `y` to the normal vector of `f`
corresponding under `dσ` to `Θ⁻¹ (σ y)`. -/
theorem comapNormalBundlePartialDiffeomorph_symm_apply (y : N) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    (f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ).symm y =
      ⟨(Θ.symm (σ y)).proj, (f.normalSpaceEquivOfComp g hn hn' h (Θ.symm (σ y)).proj
        (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm))).symm (Θ.symm (σ y)).snd⟩ := by
  simp only [comapNormalBundlePartialDiffeomorph, PartialDiffeomorph.coe_trans_symm,
    Function.comp_apply]
  simp [PartialDiffeomorph.coe_toPartialEquiv_symm]

/-- `σ` carries the pulled-back partial diffeomorphism to `Θ` composed with the map of normal
bundles induced by `σ`. -/
theorem apply_comapNormalBundlePartialDiffeomorph
    (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    σ (f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ p) =
      Θ (f.normalBundleMap (K := P) (K' := P') g hn hn' (u := fun x ↦ x) h p) := by
  rw [comapNormalBundlePartialDiffeomorph_apply, Diffeomorph.apply_symm_apply,
    normalBundleMap_apply]

/-- The pulled-back partial diffeomorphism is defined at a normal vector exactly when `Θ` is
defined at its image under the map of normal bundles induced by `σ`. -/
theorem comapNormalBundlePartialDiffeomorph_source :
    (f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ).source =
      f.normalBundleMap (K := P) (K' := P') g hn hn' (u := fun x ↦ x) h ⁻¹' Θ.source := by
  ext p
  simp only [comapNormalBundlePartialDiffeomorph, PartialDiffeomorph.trans_source]
  simp

/-- The image of the pulled-back partial diffeomorphism is the preimage under `σ` of the image of
`Θ`. -/
theorem comapNormalBundlePartialDiffeomorph_target :
    (f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ).target =
      σ ⁻¹' Θ.target := by
  ext y
  simp only [comapNormalBundlePartialDiffeomorph, PartialDiffeomorph.trans_target]
  simp

/-- The pulled-back partial diffeomorphism sends the zero section over `x` to `σ⁻¹` of the image
under `Θ` of the zero section over `x`. -/
theorem comapNormalBundlePartialDiffeomorph_zeroSection (x : M) :
    f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ
        (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) =
      σ.symm (Θ (zeroSection P' (fun x ↦ g.isImmersion.NormalSpace x hn') x)) := by
  rw [← normalBundleMap_zeroSection (P := P) (P' := P') f g hn hn' (u := fun x ↦ x) h,
    ← apply_comapNormalBundlePartialDiffeomorph, Diffeomorph.symm_apply_apply]

/-- The zero section over `x` lies in the source of the pulled-back partial diffeomorphism exactly
when it lies in the source of `Θ`. -/
@[simp]
theorem zeroSection_mem_comapNormalBundlePartialDiffeomorph_source_iff (x : M) :
    zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x ∈
        (f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ).source ↔
      zeroSection P' (fun x ↦ g.isImmersion.NormalSpace x hn') x ∈ Θ.source := by
  rw [comapNormalBundlePartialDiffeomorph_source, Set.mem_preimage, normalBundleMap_zeroSection]

/-- `σ` carries the image of a set `A` of normal vectors of `f` under the pulled-back partial
diffeomorphism to the image under `Θ` of the image of `A` under the map of normal bundles induced
by `σ`. -/
theorem image_image_comapNormalBundlePartialDiffeomorph
    (A : Set (TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn))) :
    σ '' (f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ '' A) =
      Θ '' (f.normalBundleMap (K := P) (K' := P') g hn hn' (u := fun x ↦ x) h '' A) := by
  simp only [Set.image_image, apply_comapNormalBundlePartialDiffeomorph]

/-- The pulled-back partial diffeomorphism is continuous on the preimage, under the map of normal
bundles induced by `σ`, of every set of normal vectors of `g` on which `Θ` is continuous, whether
or not that set lies in the source of `Θ`. -/
theorem continuousOn_comapNormalBundlePartialDiffeomorph
    {A : Set (TotalSpace P' (fun x ↦ g.isImmersion.NormalSpace x hn'))} :
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    ContinuousOn Θ A →
    ContinuousOn (f.comapNormalBundlePartialDiffeomorph g hn hn' hfn hgn hdim hdim' σ hm h Θ)
      (f.normalBundleMap (K := P) (K' := P') g hn hn' (u := fun x ↦ x) h ⁻¹' A) := by
  intro hΘ
  have : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  -- The map of normal bundles is continuous, being a diffeomorphism of normal bundles.
  have hd := (f.normalBundleDiffeomorphOfComp g hn hn'
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm)) h hfn hgn hdim hdim'
    (σ.contMDiff.of_le hm)).continuous
  rw [coe_normalBundleDiffeomorphOfComp] at hd
  refine (σ.symm.continuous.comp_continuousOn (hΘ.comp hd.continuousOn
    (Set.mapsTo_preimage _ _))).congr fun p _ ↦ ?_
  rw [comapNormalBundlePartialDiffeomorph_apply, Function.comp_apply, Function.comp_apply,
    normalBundleMap_apply]

end Comap

end TauCeti.SmoothEmbedding
