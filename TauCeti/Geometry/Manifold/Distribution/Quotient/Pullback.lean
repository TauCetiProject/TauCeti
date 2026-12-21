/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle.Pullback
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The quotient bundle `TM ⧸ D` along a map, and lifts of its maps

Let `D` be a `C^n` distribution of rank `k` on a manifold `M` of dimension `k + r`, and let
`f : Q → M` be a `C^n` map. The subspaces `D (f q)` of the fibres of the pullback `f^* TM` form a
`C^n` subbundle (`TauCeti.HasLocalContMDiffSubbundleFrames.pullback`), so the quotients
`T_(f q) M ⧸ D (f q)` form a `C^n` vector bundle over `Q` of rank `r`, the pullback of the
quotient bundle `TM ⧸ D` (`TauCeti.IsContMDiffDistribution.pullbackQuotientPrebundle`).

For a second smooth distribution `D'` on `N` and a smooth map `g : Q → N`, a field of linear maps
`c q : T_(f q) M ⧸ D (f q) → T_(g q) N ⧸ D' (g q)` is a smooth bundle map
`f^* (TM ⧸ D) → g^* (TN ⧸ D')` over `Q` when `(q, w) ↦ (q, c q w)` is smooth. A smooth field of
linear maps `C q : T_(f q) M → T_(g q) N` carrying `D` into `D'` induces such a map
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_mapQ`). Conversely, every smooth
bundle map `c` is induced by a field `C`, with `[C q v] = c q [v]`, smooth as a map
`(q, v) ↦ (g q, C q v)` from `f^* TM` to `TN`
(`TauCeti.IsContMDiffDistribution.exists_contMDiff_mkQ_apply_eq`): near a point,
`C q = L q ∘ c q ∘ mkQ` for a smooth linear local lift `L` of `g^* (TN ⧸ D')`, and these local
fields glue by a partition of unity, since the condition `[C q v] = c q [v]` is affine in `C q`.

For a contact structure the quotient bundle is the contact line, so this describes the maps of
contact lines along a pair of embeddings, the normal data of the isotropic neighbourhood theorem.

## Main definitions

* `TauCeti.IsContMDiffDistribution.pullbackQuotientPrebundle`: the bundle `f^* (TM ⧸ D)` over `Q`,
  as a vector prebundle with fibres `T_(f q) M ⧸ D (f q)`.

## Main results

* `TauCeti.IsContMDiffDistribution.contMDiffVectorBundle_pullbackQuotientPrebundle`: it is a `C^n`
  vector bundle.
* `TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_pullback_mkQ`: the quotient map
  `f^* TM → f^* (TM ⧸ D)` is `C^n`.
* `TauCeti.IsContMDiffDistribution.exists_contMDiff_mkQ_apply_eq`: smooth bundle maps
  `f^* (TM ⧸ D) → g^* (TN ⧸ D')` lift to smooth fields of linear maps between tangent spaces.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (subbundles, quotients and pullbacks of vector bundles) and Chapter 13 (partitions of unity).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.IsContMDiffDistribution

section Prebundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  [IsManifold I (n + 1) M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]
  {P : Type*} [FunLike P Q M] [ContinuousMapClass P Q M] {f : P}
  {k r : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsContMDiffDistribution I n k D) (hf : ContMDiff J I n f) (hr : k + r = finrank 𝕜 E)

/-- **The quotient bundle `TM ⧸ D` along a map.** For a `C^n` distribution `D` of rank `k` on a
manifold of dimension `k + r` and a `C^n` map `f : Q → M`, the quotients `T_(f q) M ⧸ D (f q)` form
a vector prebundle over `Q` with model fibre `Fin r → 𝕜`: the quotient of the pullback `f^* TM` by
its subbundle `q ↦ D (f q)`. Install the total-space topology
`(hD.pullbackQuotientPrebundle hf hr).totalSpaceTopology` and the fibre bundle structure
`(hD.pullbackQuotientPrebundle hf hr).toFiberBundle` with `letI`. -/
def pullbackQuotientPrebundle :
    VectorPrebundle 𝕜 (Fin r → 𝕜) fun q ↦ TangentSpace I (f q) ⧸ D (f q) :=
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  have := Bundle.Pullback.contMDiffVectorBundle (F := E) (E := TangentSpace I) hf
  (hD.hasLocalContMDiffSubbundleFrames.pullback hf).quotientPrebundle (by simpa using hr)

/-- **The quotient bundle `TM ⧸ D` along a `C^n` map is a `C^n` vector bundle.** -/
theorem contMDiffVectorBundle_pullbackQuotientPrebundle :
    letI := (hD.pullbackQuotientPrebundle hf hr).totalSpaceTopology
    letI := (hD.pullbackQuotientPrebundle hf hr).toFiberBundle
    letI := (hD.pullbackQuotientPrebundle hf hr).toVectorBundle
    ContMDiffVectorBundle n (Fin r → 𝕜) (fun q ↦ TangentSpace I (f q) ⧸ D (f q)) J :=
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  have := Bundle.Pullback.contMDiffVectorBundle (F := E) (E := TangentSpace I) hf
  (hD.hasLocalContMDiffSubbundleFrames.pullback hf).contMDiffVectorBundle_quotientPrebundle
    (by simpa using hr)

/-- **The quotient map `f^* TM → f^* (TM ⧸ D)` is `C^n`.** -/
theorem contMDiff_totalSpace_pullback_mkQ :
    letI := (hD.pullbackQuotientPrebundle hf hr).totalSpaceTopology
    letI := (hD.pullbackQuotientPrebundle hf hr).toFiberBundle
    ContMDiff (J.prod 𝓘(𝕜, E)) (J.prod 𝓘(𝕜, Fin r → 𝕜)) n
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' (Fin r → 𝕜) (E := fun q ↦ TangentSpace I (f q) ⧸ D (f q)) p.proj
          (Submodule.Quotient.mk p.snd)) :=
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  have := Bundle.Pullback.contMDiffVectorBundle (F := E) (E := TangentSpace I) hf
  (hD.hasLocalContMDiffSubbundleFrames.pullback hf).contMDiff_totalSpace_mkQ (by simpa using hr)

end Prebundle

section Lift

variable {E F E' H G H' M N Q P P' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F G} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K ∞ N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [FunLike P Q M] [ContinuousMapClass P Q M] [FunLike P' Q N] [ContinuousMapClass P' Q N]
  {f : P} {g : P'} {k r k' r' : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {D' : Π y : N, Submodule ℝ (TangentSpace K y)}

omit [FiniteDimensional ℝ E] in
/-- `C^(∞ + 1)` charts on `M`, needed by the smooth quotient bundles of smooth distributions. -/
local instance instIsManifoldPullbackQuotientSource :
    IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

omit [FiniteDimensional ℝ F] in
/-- `C^(∞ + 1)` charts on `N`, as for `M`. -/
local instance instIsManifoldPullbackQuotientTarget :
    IsManifold K ((∞ : WithTop ℕ∞) + 1) N :=
  IsManifold.of_le (n := ∞) (by simp)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- Near every point of `Q`, a smooth map `c` of quotient bundles along `f` and `g` is induced by
a field of linear maps `L q ∘ c q ∘ mkQ`, smooth in tangent coordinates, for a smooth linear local
lift `L` of `g^* (TN ⧸ D')`. -/
private theorem exists_local_mkQ_apply_eq (hD : IsContMDiffDistribution I ∞ k D)
    (hD' : IsContMDiffDistribution K ∞ k' D') (hf : ContMDiff J I ∞ f) (hg : ContMDiff J K ∞ g)
    (hr : k + r = finrank ℝ E) (hr' : k' + r' = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (f q) ⧸ D (f q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ D' (g q))
    (hc : letI := (hD.pullbackQuotientPrebundle hf hr).totalSpaceTopology
      letI := (hD.pullbackQuotientPrebundle hf hr).toFiberBundle
      letI := (hD'.pullbackQuotientPrebundle hg hr').totalSpaceTopology
      letI := (hD'.pullbackQuotientPrebundle hg hr').toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin r → ℝ)) (J.prod 𝓘(ℝ, Fin r' → ℝ)) ∞
        (fun p : TotalSpace (Fin r → ℝ) (fun q ↦ TangentSpace I (f q) ⧸ D (f q)) ↦
          TotalSpace.mk' (Fin r' → ℝ) (E := fun q ↦ TangentSpace K (g q) ⧸ D' (g q)) p.proj
            (c p.proj p.snd)))
    (q₀ : Q) :
    ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K f g A q) q) ∧
        ∀ q ∈ U, ∀ v, (D' (g q)).mkQ (A q v) = c q ((D (f q)).mkQ v) := by
  have := TangentBundle.contMDiffVectorBundle (n := ∞) (I := K) (M := N)
  have := Bundle.Pullback.contMDiffVectorBundle (F := F) (E := TangentSpace K) hg
  let := (hD.pullbackQuotientPrebundle hf hr).totalSpaceTopology
  let := (hD.pullbackQuotientPrebundle hf hr).toFiberBundle
  let := (hD'.pullbackQuotientPrebundle hg hr').totalSpaceTopology
  let := (hD'.pullbackQuotientPrebundle hg hr').toFiberBundle
  -- A smooth linear local lift of `g^* (TN ⧸ D')`, with its fibres read as quotients of `TN`.
  have hlift : ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ L : ∀ q, (TangentSpace K (g q) ⧸ D' (g q)) →ₗ[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ∀ w, Submodule.Quotient.mk (L q w) = w) ∧
        ∀ p : TotalSpace (Fin r' → ℝ) (fun q ↦ TangentSpace K (g q) ⧸ D' (g q)), p.proj ∈ U →
          ContMDiffAt (J.prod 𝓘(ℝ, Fin r' → ℝ)) (J.prod 𝓘(ℝ, F)) ∞
            (fun p ↦ TotalSpace.mk' F (E := (g : Q → N) *ᵖ (TangentSpace K)) p.proj
              (L p.proj p.snd)) p :=
    (hD'.hasLocalContMDiffSubbundleFrames.pullback hg).exists_contMDiffAt_linearMap_mk_eq
      (by simpa using hr' : Fintype.card (Fin k') + Fintype.card (Fin r') = finrank ℝ F) q₀
  obtain ⟨U, hU, hU₀, L, hL, hLn⟩ := hlift
  let A (q : Q) : TangentSpace I (f q) →L[ℝ] TangentSpace K (g q) :=
    LinearMap.toContinuousLinearMap (L q ∘ₗ c q ∘ₗ (D (f q)).mkQ)
  have hA (p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I))) (hp : p.proj ∈ U) :
      ContMDiffAt (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
        (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
          (⟨g p.proj, A p.proj p.snd⟩ : TangentBundle K N)) p :=
    (Bundle.Pullback.contMDiff_lift (F := F) (E := TangentSpace K) g hg).contMDiffAt.comp p
      ((hLn _ hp).comp p ((hc _).comp p (hD.contMDiff_totalSpace_pullback_mkQ hf hr).contMDiffAt))
  exact ⟨U, hU, hU₀, A, fun q hq ↦ Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt f g
    (hg q) A fun v ↦ hA ⟨q, v⟩ hq, fun q hq v ↦ hL _ hq _⟩

variable [T2Space Q] [SigmaCompactSpace Q]

/-- **Maps of quotient bundles lift.** Let `D` and `D'` be smooth distributions of ranks `k` and
`k'` on manifolds `M` and `N` of dimensions `k + r` and `k' + r'`, let `f : Q → M` and `g : Q → N`
be smooth, and let `c q : T_(f q) M ⧸ D (f q) → T_(g q) N ⧸ D' (g q)` be linear maps forming a
smooth bundle map `f^* (TM ⧸ D) → g^* (TN ⧸ D')` over `Q`
(`TauCeti.IsContMDiffDistribution.pullbackQuotientPrebundle`). Then there are linear maps
`C q : T_(f q) M → T_(g q) N` inducing `c`, `[C q v] = c q [v]`, which are smooth as a map
`(q, v) ↦ (g q, C q v)` from the pullback `f^* TM` to `TN`. -/
theorem exists_contMDiff_mkQ_apply_eq (hD : IsContMDiffDistribution I ∞ k D)
    (hD' : IsContMDiffDistribution K ∞ k' D') (hf : ContMDiff J I ∞ f) (hg : ContMDiff J K ∞ g)
    (hr : k + r = finrank ℝ E) (hr' : k' + r' = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (f q) ⧸ D (f q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ D' (g q))
    (hc : letI := (hD.pullbackQuotientPrebundle hf hr).totalSpaceTopology
      letI := (hD.pullbackQuotientPrebundle hf hr).toFiberBundle
      letI := (hD'.pullbackQuotientPrebundle hg hr').totalSpaceTopology
      letI := (hD'.pullbackQuotientPrebundle hg hr').toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin r → ℝ)) (J.prod 𝓘(ℝ, Fin r' → ℝ)) ∞
        (fun p : TotalSpace (Fin r → ℝ) (fun q ↦ TangentSpace I (f q) ⧸ D (f q)) ↦
          TotalSpace.mk' (Fin r' → ℝ) (E := fun q ↦ TangentSpace K (g q) ⧸ D' (g q)) p.proj
            (c p.proj p.snd))) :
    ∃ C : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace K (g q),
      ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
        (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
          (⟨g p.proj, C p.proj p.snd⟩ : TangentBundle K N)) ∧
      ∀ q v, (D' (g q)).mkQ (C q v) = c q ((D (f q)).mkQ v) := by
  -- The linear maps inducing `c` form an affine, hence convex, set at each point.
  have hS (q : Q) : Convex ℝ
      {A : TangentSpace I (f q) →L[ℝ] TangentSpace K (g q) |
        ∀ v, (D' (g q)).mkQ (A v) = c q ((D (f q)).mkQ v)} := by
    intro A hA B hB a b _ _ hab v
    simp only [add_apply, smul_apply, map_add, map_smul, hA v, hB v, ← add_smul, hab, one_smul]
  obtain ⟨C, hCs, hCm⟩ := TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local
    hS (exists_local_mkQ_apply_eq hD hD' hf hg hr hr' c hc)
  refine ⟨C, fun p ↦ ?_, hCm⟩
  -- Smoothness in tangent coordinates gives smoothness on the pulled-back tangent bundle.
  exact ContMDiffAt.clm_apply_of_inCoordinates
    ((hCs p.proj).comp p (Bundle.contMDiff_proj _).contMDiffAt)
    ((Bundle.Pullback.contMDiff_lift (F := E) (E := TangentSpace I) f hf).contMDiffAt)
    ((hg.comp (Bundle.contMDiff_proj _)).contMDiffAt)

end Lift

end TauCeti.IsContMDiffDistribution
