/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Coordinates.Apply

/-!
# Regularity of differentials applied to sections and of derivatives in families

For a jointly `C^m` family of maps from a normed space to another normed space, the derivative
in the vector-space variable is jointly `C^n` when `n + 1 ≤ m`. The parameter may range over
a manifold. Iterating, the `i`-th derivative in the vector-space variable loses `i` orders of
joint regularity; the order `i` counts only derivatives in that variable. This supplies derivative
regularity for parameter-dependent coordinate formulas, including the Christoffel symbols of a
metric family and every finite jet of its coefficients.

The same holds for a jointly `C^m` family of maps `f q : M → N` between manifolds: the tangent
maps `T(f q) : TM → TN` form a jointly `C^n` map `Q × TM → TN`
(`ContMDiff.contMDiff_tangentMap_family`). This is how differentials of a smooth family of
diffeomorphisms act smoothly on tangent tensors, for instance in pulling back a family of almost
complex structures along a family of diffeomorphisms.

The differential of a vector-valued function is a section of the bundle of linear maps;
its regularity at a point also loses one derivative.

## Main results

* `ContMDiff.contMDiff_totalSpaceMk_mvfderiv`: the differential of a `C^(n+1)` function is a
  `C^n` section of the bundle of linear maps;
  `ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv` is the pointwise statement.

* `ContMDiffAt.mfderiv_right`: the differentials of the members of a jointly `C^m` family of
  maps between manifolds, in tangent coordinates, are jointly `C^n` when `n + 1 ≤ m`.
* `ContMDiffAt.fderiv_right`: the derivative in the vector-space variable of a jointly `C^m`
  family is jointly `C^n` when `n + 1 ≤ m`.
* `ContMDiffAt.deriv_uncurry`: the partial derivative in a scalar parameter of a jointly `C^m`
  function is jointly `C^n` when `n + 1 ≤ m`.
* `ContMDiffOn.continuousOn_derivWithin_fst`: the within-set partial derivative in a real
  parameter is jointly continuous when the parameter set has unique derivatives.
* `TauCeti.continuous_deriv_slice_fst_of_contMDiffAt`: the partial derivative in a scalar
  parameter is continuous along any slice where the family is jointly `C¹`.
* `TauCeti.continuous_mul_deriv_slice_fst_of_zero_off`: a continuous weight supported on a
  closed set only needs joint regularity on that part of the slice.
* `ContMDiffAt.iteratedFDeriv_right`: the `i`-th iterated derivative in the vector-space variable
  of a jointly `C^n` family is jointly `C^m` when `m + i ≤ n`.
* `ContMDiffAt.iteratedFDeriv_left_apply`: the same for the `i`-th derivative in a vector-space
  parameter written first, applied to fixed directions.
* `ContMDiff.contMDiff_tangentMap_family`: the tangent maps of a jointly `C^m` family of maps
  between manifolds form a jointly `C^n` map when `n + 1 ≤ m`.

Applying the differential of a `C^(n+1)` map to a `C^n` tangent section gives a `C^n`
tangent field along the map (`ContMDiffAt.mfderiv_apply_sectionAlong`). Conversely, where the
differential has a continuous linear left inverse, the regularity of a tangent field can be tested
on its image (`ContMDiffAt.sectionAlong_of_mfderiv`).

## Formal sources

* Mathlib's `ContMDiffAt.mfderiv` and `ContDiffAt.iteratedFDeriv_right`.
* Mathlib's `ContMDiff.contMDiff_tangentMap` and `contMDiff_equivTangentBundleProd_symm`: the
  tangent map of a member of a family is that of the uncurried family on the vectors `(0, v)`.
-/

public section

open scoped ContDiff Manifold Topology

section SectionAlong

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  [TopologicalSpace HP] [TopologicalSpace P] [ChartedSpace HP P]
  {IP : ModelWithCorners 𝕜 EP HP} {b : P → M}
  {f : M → N} {s : ∀ y : P, TangentSpace I (b y)} {x : P} {m n : ℕ∞ω} {u : Set P}

/-- The differential of a map regular at a point sends a tangent section regular within a
set to a field along the map, losing one derivative of the map. No metric or
finite-dimensionality assumption is needed. -/
theorem ContMDiffWithinAt.mfderiv_apply_sectionAlong
    (hs : ContMDiffWithinAt IP (I.prod 𝓘(𝕜, E)) n
      (fun y ↦ Bundle.TotalSpace.mk' E (b y) (s y)) u x)
    (hf : ContMDiffAt I J m f (b x)) (hnm : n + 1 ≤ m) :
    ContMDiffWithinAt IP (J.prod 𝓘(𝕜, F)) n
      (fun y ↦ Bundle.TotalSpace.mk' F (f (b y)) (mfderiv I J f (b y) (s y))) u x := by
  -- The tangent map composed with a section is the bundled differential applied to that section.
  simpa only [Function.comp_def, tangentMap] using
    (hf.contMDiffAt_tangentMap hnm).comp_contMDiffWithinAt x hs

/-- The differential of a `C^m` map sends a `C^n` tangent section to a `C^n` field along
it when `n + 1 ≤ m`. No metric or finite-dimensionality assumption is needed. -/
theorem ContMDiffAt.mfderiv_apply_sectionAlong (hf : ContMDiffAt I J m f (b x))
    (hs : ContMDiffAt IP (I.prod 𝓘(𝕜, E)) n
      (fun y ↦ Bundle.TotalSpace.mk' E (b y) (s y)) x)
    (hnm : n + 1 ≤ m) :
    ContMDiffAt IP (J.prod 𝓘(𝕜, F)) n
      (fun y ↦ Bundle.TotalSpace.mk' F (f (b y)) (mfderiv I J f (b y) (s y))) x :=
  ContMDiffWithinAt.mfderiv_apply_sectionAlong hs hf hnm

/-- The differential sends a tangent field along a base map, regular on a set, to a regular
field along the composite when the map is regular at the image points and `n + 1 ≤ m`. -/
theorem ContMDiffOn.mfderiv_apply_sectionAlong
    (hs : ContMDiffOn IP (I.prod 𝓘(𝕜, E)) n
      (fun y ↦ Bundle.TotalSpace.mk' E (b y) (s y)) u)
    (hf : ∀ x ∈ u, ContMDiffAt I J m f (b x)) (hnm : n + 1 ≤ m) :
    ContMDiffOn IP (J.prod 𝓘(𝕜, F)) n
      (fun y ↦ Bundle.TotalSpace.mk' F (f (b y)) (mfderiv I J f (b y) (s y))) u :=
  fun x hx ↦ (hs x hx).mfderiv_apply_sectionAlong (hf x hx) hnm

/-- The differential of a `C^m` map sends a `C^n` tangent field along any base map to a
`C^n` field along the composite when `n + 1 ≤ m`. -/
theorem ContMDiff.mfderiv_apply_sectionAlong (hf : ContMDiff I J m f)
    (hs : ContMDiff IP (I.prod 𝓘(𝕜, E)) n
      (fun y ↦ Bundle.TotalSpace.mk' E (b y) (s y))) (hnm : n + 1 ≤ m) :
    ContMDiff IP (J.prod 𝓘(𝕜, F)) n
      (fun y ↦ Bundle.TotalSpace.mk' F (f (b y)) (mfderiv I J f (b y) (s y))) :=
  fun x ↦ (hf (b x)).mfderiv_apply_sectionAlong (hs x) hnm

/-- A tangent field `s` along a `C^n` map `b` is `C^n` at `x` if its image under the differential
of a map `f` that is `C^m` at `b x` is, provided `n + 1 ≤ m` and the differential of `f` at `b x`
has a continuous linear left inverse. For `b = id` this is a statement about vector fields. It is a
converse of `ContMDiffAt.mfderiv_apply_sectionAlong`. -/
theorem ContMDiffAt.sectionAlong_of_mfderiv [CompleteSpace E] (hf : ContMDiffAt I J m f (b x))
    (hb : ContMDiffAt IP I n b x) (hnm : n + 1 ≤ m) (hinj : (mfderiv I J f (b x)).HasLeftInverse)
    (hs : ContMDiffAt IP J.tangent n
      (fun y ↦ (⟨f (b y), mfderiv I J f (b y) (s y)⟩ : TangentBundle J N)) x) :
    ContMDiffAt IP I.tangent n (fun y ↦ (⟨b y, s y⟩ : TangentBundle I M)) x := by
  -- In tangent-bundle charts, the differential is a smooth family of split injections.
  have hA := (hf.mfderiv_const hnm).comp x hb
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) (b x)
  have hy := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := TangentSpace J) (f (b x))
  have hleft : (inTangentCoordinates I J id f (mfderiv I J f) (b x) (b x)).HasLeftInverse :=
    (ContinuousLinearMap.hasLeftInverse_inCoordinates_iff hx hy).2 hinj
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hb, ?_⟩
  apply ContMDiffAt.of_clm_apply
    (A := inTangentCoordinates I J id f (mfderiv I J f) (b x) ∘ b)
    (hA := hA) (h := hleft)
  refine (Bundle.contMDiffAt_totalSpace_iff.mp hs).2.congr_of_eventuallyEq ?_
  have hsrc := hb.continuousAt.preimage_mem_nhds
    ((trivializationAt E (TangentSpace I) (b x)).open_baseSet.mem_nhds hx)
  have htgt := (hf.continuousAt.comp hb.continuousAt).preimage_mem_nhds
    ((trivializationAt F (TangentSpace J) (f (b x))).open_baseSet.mem_nhds hy)
  -- Applying the coordinate differential to the source coordinates gives the target coordinates.
  filter_upwards [hsrc, htgt] with y hy₁ hy₂
  rw [Set.mem_preimage] at hy₁
  rw [Set.mem_preimage, Function.comp_apply] at hy₂
  have h := ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt
    (F' := F) (W := (TangentSpace J : N → Type _)) (y₀ := f (b x)) hy₁
    (mfderiv I J f (b y)) (s y)
  rwa [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hy₁,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hy₂] at h

end SectionAlong

section ModelSectionAlong

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F D : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {f : E → N} {b s : D → E} {x : D} {m n : ℕ∞ω}

/-- In model-space coordinates, applying the differential to a varying vector gives a regular
tangent field along the composite, with the usual loss of one derivative. -/
theorem ContMDiffAt.mfderiv_apply_modelSpace (hf : ContMDiffAt 𝓘(𝕜, E) J m f (b x))
    (hb : ContDiffAt 𝕜 n b x) (hs : ContDiffAt 𝕜 n s x) (hnm : n + 1 ≤ m) :
    ContMDiffAt 𝓘(𝕜, D) J.tangent n
      (fun y ↦ Bundle.TotalSpace.mk' F (f (b y)) (mfderiv 𝓘(𝕜, E) J f (b y) (s y))) x :=
  hf.mfderiv_apply_sectionAlong
    (contMDiffAt_tangentBundle_mk_modelSpace hb.contMDiffAt hs.contMDiffAt) hnm

end ModelSectionAlong

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  [TopologicalSpace HP] [TopologicalSpace P] [ChartedSpace HP P]
  {IP : ModelWithCorners 𝕜 EP HP} [IsManifold IP 1 P] {m n : ℕ∞ω}

/-- The differentials of the members of a jointly `C^n` family of maps `f p : M → N`, written in
tangent coordinates, are jointly `C^m` in the parameter and the point when `m + 1 ≤ n`. -/
theorem ContMDiffAt.mfderiv_right {f : P → M → N} {p₀ : P × M}
    (hf : ContMDiffAt (IP.prod I) J n (Function.uncurry f) p₀) (hmn : m + 1 ≤ n) :
    ContMDiffAt (IP.prod I) 𝓘(𝕜, E →L[𝕜] F) m
      (inTangentCoordinates I J Prod.snd (fun p : P × M ↦ f p.1 p.2)
        (fun p ↦ mfderiv I J (f p.1) p.2) p₀) p₀ :=
  (hf.comp (p₀, p₀.2) ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)).mfderiv
    (fun (p : P × M) (x : M) ↦ f p.1 x) Prod.snd contMDiffAt_snd hmn

end Family

section WithinReal

open Function Set

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- A jointly `C¹` function on `s × K` has a continuous partial derivative in the
real variable within `s`, provided `s` has unique derivatives. -/
theorem ContMDiffOn.continuousOn_derivWithin_fst {s : Set ℝ} {K : Set M} {ρ : ℝ × M → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 1 ρ (s ×ˢ K)) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (fun p ↦ derivWithin (fun r ↦ ρ (r, p.2)) s p.1) (s ×ˢ K) := by
  intro p hp
  let f (q : ℝ × M) (r : ℝ) := ρ (r, q.2)
  have hmap : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) 1
      (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2)) :=
    contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
  have hmaps : MapsTo (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2))
      ((s ×ˢ K) ×ˢ s) (s ×ˢ K) := fun _ hq ↦ ⟨hq.2, hq.1.2⟩
  have hf : ContMDiffWithinAt ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) 1 (uncurry f)
      ((s ×ˢ K) ×ˢ s) (p, p.1) :=
    (hρ p hp).comp (p, p.1) (hmap _).contMDiffWithinAt hmaps
  have h := hf.mfderivWithin_apply (g := Prod.fst) (g₁ := id) (g₂ := fun _ ↦ (1 : ℝ))
    (m := 0) contMDiffWithinAt_fst contMDiffWithinAt_id contMDiffWithinAt_const
    (by simp) (mapsTo_id _) hp mapsTo_fst_prod hs.uniqueMDiffOn
  convert h.continuousWithinAt using 1
  funext q
  simp only [id_eq]
  -- The derivative uses the tangent-fibre instances but the model-space formula uses those
  -- on ℝ. `erw` unfolds the fibre instances to identify the two model-space coordinates.
  erw [inTangentCoordinates_model_space (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))]
  rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
  rfl

end WithinReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners 𝕜 G H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]
  {g : P → E → F} {m n : ℕ∞ω} {z : P × E}

/-- The derivative in the vector-space variable of a jointly `C^m` family is jointly `C^n`
at a point when `n + 1 ≤ m`. No finite-dimensionality or completeness is required. -/
theorem ContMDiffAt.fderiv_right
    (hg : ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, F) m (Function.uncurry g) z)
    (hnm : n + 1 ≤ m) :
    ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, E →L[𝕜] F) n
      (fun q : P × E ↦ fderiv 𝕜 (g q.1) q.2) z := by
  convert hg.mfderiv_right hnm using 1
  ext q : 1
  -- `mfderiv` uses the normed-space instances on tangent fibres, whereas the model-space
  -- lemma uses those on E and F. `erw` unfolds these fibre instances; `rw` cannot match them.
  erw [inTangentCoordinates_model_space (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, F))]
  exact (mfderiv_eq_fderiv (𝕜 := 𝕜) (f := g q.1) (x := q.2)).symm

/-- The `i`-th iterated derivative in the vector-space variable of a jointly `C^n` family is
jointly `C^m` at a point when `m + i ≤ n`. -/
theorem ContMDiffAt.iteratedFDeriv_right {i : ℕ}
    (hg : ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, F) n (Function.uncurry g) z)
    (hmn : m + i ≤ n) :
    ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, E [×i]→L[𝕜] F) m
      (fun q : P × E ↦ iteratedFDeriv 𝕜 i (g q.1) q.2) z := by
  induction i generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 𝕜 E F).symm.contDiff.contMDiff.contMDiffAt.comp z
      (hg.of_le (by simpa using hmn))
  | succ i ih =>
    have hi := ih (m := m + 1) (by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 (i : ℕ∞ω)] using hmn)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i + 1) ↦ E) F).symm.contDiff
      |>.contMDiff.contMDiffAt.comp z
        (hi.fderiv_right (g := fun p ↦ iteratedFDeriv 𝕜 i (g p)) le_rfl)

/-- For a jointly `C^n` family, all vector-space derivatives up to order `n` converge at a
point as its manifold parameters converge. -/
theorem ContMDiffAt.tendstoContDiffAt_of_tendsto {ι : Type*} {l : Filter ι} {p : ι → P}
    {n : ℕ∞} (hg : ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, F) n (Function.uncurry g) z)
    (hp : Filter.Tendsto p l (𝓝 z.1)) :
    TauCeti.TendstoContDiffAt 𝕜 n (fun i ↦ g (p i)) (g z.1) l z.2 := by
  refine TauCeti.tendstoContDiffAt_iff.2 fun k hk ↦ ?_
  have hk' : (0 : ℕ∞ω) + k ≤ n := by
    rw [zero_add]
    exact_mod_cast hk
  exact (hg.iteratedFDeriv_right (i := k) (m := 0) hk').continuousAt.tendsto.comp
    ((hp.comp Filter.tendsto_fst).prodMk_nhds Filter.tendsto_snd)

/-- **Regularity of iterated parameter derivatives.** If `(r, y) ↦ f r y` is jointly `C^n` at
`q`, for a parameter `r` in a vector space, then its `i`-th derivative in `r`, applied to fixed
directions `b`, is jointly `C^m` at `q` when `m + i ≤ n`. -/
theorem ContMDiffAt.iteratedFDeriv_left_apply {i : ℕ} {f : E → P → F} {q : E × P}
    (hf : ContMDiffAt (𝓘(𝕜, E).prod J) 𝓘(𝕜, F) n (Function.uncurry f) q) (hmn : m + i ≤ n)
    (b : Fin i → E) :
    ContMDiffAt (𝓘(𝕜, E).prod J) 𝓘(𝕜, F) m
      (Function.uncurry fun r y ↦ iteratedFDeriv 𝕜 i (fun r ↦ f r y) r b) q := by
  -- Swap the factors to use the derivative in the vector-space variable of a family.
  have hswap : ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, F) n
      (Function.uncurry fun y r ↦ f r y) q.swap :=
    hf.comp q.swap (contMDiffAt_snd.prodMk contMDiffAt_fst)
  exact (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin i ↦ E) F b).contDiff.contMDiff.contMDiffAt
    |>.comp q ((hswap.iteratedFDeriv_right hmn).comp q (contMDiffAt_snd.prodMk contMDiffAt_fst))

/-- **Regularity of the partial derivative in a scalar parameter.** If `(t, a) ↦ f t a` is `C^m`
at `p₀` and `n + 1 ≤ m`, then the partial derivative `(t, a) ↦ ∂_t f t a` is `C^n` at `p₀`. -/
theorem ContMDiffAt.deriv_uncurry {f : 𝕜 → P → F} {p₀ : 𝕜 × P}
    (hf : ContMDiffAt (𝓘(𝕜).prod J) 𝓘(𝕜, F) m (Function.uncurry f) p₀) (hnm : n + 1 ≤ m) :
    ContMDiffAt (𝓘(𝕜).prod J) 𝓘(𝕜, F) n (fun p : 𝕜 × P ↦ deriv (fun s ↦ f s p.2) p.1) p₀ := by
  -- Swap the factors to use the derivative in the vector-space variable of a family.
  have hswap : ContMDiffAt (J.prod 𝓘(𝕜)) 𝓘(𝕜, F) m
      (Function.uncurry fun (a : P) (s : 𝕜) ↦ f s a) (p₀.2, p₀.1) :=
    hf.comp (p₀.2, p₀.1) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have h := (hswap.fderiv_right hnm).comp p₀ (contMDiffAt_snd.prodMk contMDiffAt_fst)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv]
    using (ContinuousLinearMap.apply 𝕜 F (1 : 𝕜)).contMDiff.contMDiffAt.comp p₀ h

namespace TauCeti

/-- The derivatives of scalar slices at a fixed scalar value depend continuously on
the manifold parameter when the family is jointly `C¹` along that slice. -/
theorem continuous_deriv_slice_fst_of_contMDiffAt {u : 𝕜 → P → F} {t : 𝕜}
    (hu : ∀ x, ContMDiffAt (𝓘(𝕜).prod J) 𝓘(𝕜, F) 1 (Function.uncurry u) (t, x)) :
    Continuous (fun x ↦ deriv (fun s ↦ u s x) t) := by
  apply continuous_iff_continuousAt.2
  intro x
  exact ((hu x).deriv_uncurry (n := 0) (by simp)).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

/-- A continuous weight vanishing off a closed set gives a continuous weighted scalar
derivative when the family is jointly `C¹` along the slice on that set. -/
theorem continuous_mul_deriv_slice_fst_of_zero_off
    {K : Set P} {u : 𝕜 → P → 𝕜} {w : P → 𝕜} {t : 𝕜}
    (hK : IsClosed K) (hw : Continuous w) (hzero : ∀ x ∉ K, w x = 0)
    (hu : ∀ x ∈ K, ContMDiffAt (𝓘(𝕜).prod J) 𝓘(𝕜) 1 (Function.uncurry u) (t, x)) :
    Continuous (fun x ↦ w x * deriv (fun s ↦ u s x) t) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ K
  · exact hw.continuousAt.mul
      (((hu x hx).deriv_uncurry (n := 0) (by simp)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))
  · refine (continuousAt_const (y := (0 : 𝕜))).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isOpen_compl.mem_nhds hx
    exact hnear.mono fun y hy ↦ by simp only [hzero y hy, zero_mul]

end TauCeti

section TangentMap

open Bundle

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace 𝕜 EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners 𝕜 EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  {HM M : Type*} [TopologicalSpace HM] {I : ModelWithCorners 𝕜 E HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {HN N : Type*} [TopologicalSpace HN] {I' : ModelWithCorners 𝕜 F HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold I' 1 N]

/-- For a jointly `C^m` family of maps `f q : M → N` between manifolds, the tangent maps of the
members of the family form a jointly `C^n` map `Q × TM → TN` when `n + 1 ≤ m`. -/
theorem ContMDiff.contMDiff_tangentMap_family [IsManifold IQ m Q] {f : Q → M → N}
    (hf : ContMDiff (IQ.prod I) I' m (Function.uncurry f)) (hnm : n + 1 ≤ m) :
    ContMDiff (IQ.prod I.tangent) I'.tangent n
      (fun p : Q × TangentBundle I M ↦ tangentMap I I' (f p.1) p.2) := by
  have h1 : 1 ≤ m := le_add_self.trans hnm
  have : IsManifold IQ 1 Q := .of_le h1
  have : IsManifold IQ (n + 1) Q := .of_le hnm
  have : ContMDiffVectorBundle n EQ (TangentSpace IQ : Q → Type _) IQ :=
    TangentBundle.contMDiffVectorBundle
  -- The tangent map of `f q` at `v` is that of the uncurried family at `(0, v)`.
  have h := (hf.contMDiff_tangentMap hnm).comp
    (contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_zeroSection 𝕜 (TangentSpace IQ : Q → Type _)).comp contMDiff_fst).prodMk
        contMDiff_snd))
  refine h.congr fun ⟨q, x, v⟩ ↦ ?_
  -- `tangentMap`, `equivTangentBundleProd.symm`, `zeroSection` and `Function.uncurry` unfold to
  -- this by `rfl`. The vectors live in `TangentSpace`s, which are only definitionally the model
  -- spaces, so the goal is stated with `change` rather than reached by `simp`.
  change (⟨f q x, mfderiv I I' (f q) x v⟩ : TangentBundle I' N) =
    ⟨f q x, mfderiv (IQ.prod I) I' (Function.uncurry f) (q, x) (0, v)⟩
  congr 1
  exact ((hf.mdifferentiable (zero_lt_one.trans_le h1).ne' (q, x)).mfderiv_uncurry_apply_zero_mk
    v).symm

end TangentMap

section VectorValued

open Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The differential of a function that is `C^(n+1)` at a point is a `C^n` section of the
bundle of linear maps at that point. -/
theorem ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv [IsManifold I 1 M]
    {n : WithTop ℕ∞} {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(𝕜, F) (n + 1) f x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n (fun y ↦ TotalSpace.mk' (E →L[𝕜] F)
      (E := fun y : M ↦ TangentSpace I y →L[𝕜] F) y (mvfderiv I f y)) x := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (hf.mfderiv_const le_rfl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  -- The target trivialization and its tangent coordinates are identities; the remaining
  -- comparison is the evaluation lemma for the vector-valued derivative.
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space]
  ext v
  exact (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f y _).trans
    (NormedSpace.fromTangentSpace_apply _ _)

/-- **The differential of a `C^(n+1)` function is a `C^n` covector field**: `x ↦ df_x` is a `C^n`
section of the bundle of linear maps `TangentSpace I x →L[𝕜] F`, which is the cotangent bundle
when `F = 𝕜`. -/
theorem ContMDiff.contMDiff_totalSpaceMk_mvfderiv [IsManifold I 1 M] {n : WithTop ℕ∞}
    {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) (n + 1) f) :
    ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n (fun x ↦ TotalSpace.mk' (E →L[𝕜] F)
      (E := fun x : M ↦ TangentSpace I x →L[𝕜] F) x (mvfderiv I f x)) :=
  fun x ↦ (hf x).contMDiffAt_totalSpaceMk_mvfderiv

end VectorValued
