/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Quotient
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Maps of the quotient bundles `TM ⧸ D` along maps, and their lifts

Let `D` be a `C^n` distribution of rank `k` on a manifold `M` of dimension `k + r`, so that
`TM ⧸ D` is a `C^n` vector bundle (`TauCeti.IsContMDiffDistribution.quotientPrebundle`), and let
`f : Q → M` be a `C^n` map. The pullback `f^* (TM ⧸ D)` is the Mathlib pullback bundle
`(f : Q → M) *ᵖ fun x ↦ TangentSpace I x ⧸ D x`, with fibres `T_(f q) M ⧸ D (f q)`.

For a second `C^n` distribution `D'` on `N` and a `C^n` map `g : Q → N`, a field of linear maps
`c q : T_(f q) M ⧸ D (f q) → T_(g q) N ⧸ D' (g q)` is a `C^n` bundle map
`f^* (TM ⧸ D) → g^* (TN ⧸ D')` over `Q` when `(q, w) ↦ (q, c q w)` is `C^n`. A field of maps
`C q : T_(f q) M → T_(g q) N` with `[C q v] = c q [v]`, `C^n` as a map `(q, v) ↦ (g q, C q v)` from
`f^* TM` to `TN`, makes `c` a `C^n` bundle map
(`TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_of_mkQ_apply_eq`). Conversely, for real
manifolds, every such bundle map `c` is induced by a `C^n` field `C` of continuous linear maps
(`TauCeti.IsContMDiffDistribution.exists_contMDiff_mkQ_apply_eq`): near a point,
`C q = L (g q) ∘ c q ∘ mkQ` for a `C^n` linear local lift `L` of `TN ⧸ D'`
(`TauCeti.IsContMDiffDistribution.exists_contMDiffAt_linearMap_mk_eq`), and these local fields glue
by a partition of unity, since the condition `[C q v] = c q [v]` is affine in `C q`.

For a contact structure the quotient bundle is the contact line, so this describes the maps of
contact lines along a pair of embeddings, the normal data of the isotropic neighbourhood theorem.

## Main results

* `TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_of_mkQ_apply_eq`: a `C^n` field of maps
  `T_(f q) M → T_(g q) N` induces a `C^n` bundle map `f^* (TM ⧸ D) → g^* (TN ⧸ D')`.
* `TauCeti.IsContMDiffDistribution.exists_contMDiff_mkQ_apply_eq`: `C^n` bundle maps
  `f^* (TM ⧸ D) → g^* (TN ⧸ D')` lift to `C^n` fields of linear maps between tangent spaces.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (quotients and pullbacks of vector bundles) and Chapter 13 (partitions of unity).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.IsContMDiffDistribution

section Map

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E F E' H G H' M N Q P P' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {K : ModelWithCorners 𝕜 F G} {J : ModelWithCorners 𝕜 E' H'}
  {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K 1 N] [IsManifold K (n + 1) N]
  [TopologicalSpace Q] [ChartedSpace H' Q]
  [FunLike P Q M] [ContinuousMapClass P Q M] [FunLike P' Q N] [ContinuousMapClass P' Q N]
  {f : P} {g : P'} {k r k' r' : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}
  {D' : Π y : N, Submodule 𝕜 (TangentSpace K y)}

/-- **Maps of quotient bundles along maps.** Let `D` and `D'` be `C^n` distributions of ranks `k`
and `k'` on manifolds `M` and `N` of dimensions `k + r` and `k' + r'`, let `f : Q → M` be `C^n`
and let `g : Q → N` be continuous. If maps `C q : T_(f q) M → T_(g q) N` form a `C^n` map
`(q, v) ↦ (g q, C q v)` from the pullback `f^* TM` to `TN` and induce maps
`c q : T_(f q) M ⧸ D (f q) → T_(g q) N ⧸ D' (g q)`, `[C q v] = c q [v]`, then `c` is a `C^n` map
`f^* (TM ⧸ D) → g^* (TN ⧸ D')` over `Q`. Neither `C` nor `c` need be linear, and `g` need not be
assumed `C^n`: it is the base map of `(q, v) ↦ (g q, C q v)` along the zero section of `f^* TM`. -/
theorem contMDiff_totalSpace_of_mkQ_apply_eq (hD : IsContMDiffDistribution I n k D)
    (hD' : IsContMDiffDistribution K n k' D') (hf : ContMDiff J I n f)
    (hr : k + r = finrank 𝕜 E) (hr' : k' + r' = finrank 𝕜 F)
    (c : ∀ q, (TangentSpace I (f q) ⧸ D (f q)) → TangentSpace K (g q) ⧸ D' (g q))
    {C : ∀ q, TangentSpace I (f q) → TangentSpace K (g q)}
    (hC : ContMDiff (J.prod 𝓘(𝕜, E)) (K.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨g p.proj, C p.proj p.snd⟩ : TangentBundle K N)))
    (hCc : ∀ q v, (D' (g q)).mkQ (C q v) = c q ((D (f q)).mkQ v)) :
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    letI := (hD'.quotientPrebundle hr').totalSpaceTopology
    letI := (hD'.quotientPrebundle hr').toFiberBundle
    ContMDiff (J.prod 𝓘(𝕜, Fin r → 𝕜)) (J.prod 𝓘(𝕜, Fin r' → 𝕜)) n
      (fun p : TotalSpace (Fin r → 𝕜) ((f : Q → M) *ᵖ fun x ↦ TangentSpace I x ⧸ D x) ↦
        TotalSpace.mk' (Fin r' → 𝕜) (E := (g : Q → N) *ᵖ fun y ↦ TangentSpace K y ⧸ D' y)
          p.proj (c p.proj p.snd)) := by
  let := (hD.quotientPrebundle hr).totalSpaceTopology
  let := (hD.quotientPrebundle hr).toFiberBundle
  let := (hD'.quotientPrebundle hr').totalSpaceTopology
  let := (hD'.quotientPrebundle hr').toFiberBundle
  -- `g` is the base map of `C` along the zero section of `f^* TM`.
  have hg : ContMDiff J K n g :=
    (contMDiff_proj _).comp (hC.comp (contMDiff_zeroSection 𝕜 ((f : Q → M) *ᵖ (TangentSpace I))))
  intro p₀
  obtain ⟨U, hU, hU₀, L, hL, hLn⟩ := hD.exists_contMDiffAt_linearMap_mk_eq hr (f p₀.proj)
  have hproj : ContMDiffAt (J.prod 𝓘(𝕜, Fin r → 𝕜)) J n
      (fun p : TotalSpace (Fin r → 𝕜) ((f : Q → M) *ᵖ fun x ↦ TangentSpace I x ⧸ D x) ↦ p.proj)
      p₀ :=
    (contMDiff_proj _).contMDiffAt
  -- Near `p₀`, the classes of `f^* (TM ⧸ D)` lift to `f^* TM` through `L`.
  have hσ : ContMDiffAt (J.prod 𝓘(𝕜, Fin r → 𝕜)) (J.prod 𝓘(𝕜, E)) n
      (fun p : TotalSpace (Fin r → 𝕜) ((f : Q → M) *ᵖ fun x ↦ TangentSpace I x ⧸ D x) ↦
        TotalSpace.mk' E (E := (f : Q → M) *ᵖ (TangentSpace I)) p.proj (L (f p.proj) p.snd))
      p₀ :=
    (Bundle.Pullback.contMDiffAt_iff f (hf p₀.proj)).2
      ⟨hproj, (hLn (Pullback.lift f p₀) hU₀).comp p₀ (Pullback.contMDiffAt_lift f (hf p₀.proj))⟩
  refine (Bundle.Pullback.contMDiffAt_iff g (hg p₀.proj)).2 ⟨hproj,
    (hD'.contMDiffAt_totalSpace_iff_exists_mk_eq hr').2
      ⟨fun p ↦ C p.proj (L (f p.proj) p.snd), (hC _).comp p₀ hσ, ?_⟩⟩
  filter_upwards [hproj.continuousAt.preimage_mem_nhds
    ((hU.preimage (map_continuous f)).mem_nhds hU₀)] with p hp
  rw [Pullback.lift_mk, ← Submodule.mkQ_apply, hCc, Submodule.mkQ_apply]
  exact congrArg (c p.proj) (hL _ hp p.snd)

end Map

section Lift

variable {E F E' H G H' M N Q P P' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F G} {J : ModelWithCorners ℝ E' H'}
  {n : ℕ∞}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K 1 N] [IsManifold K (n + 1) N]
  [TopologicalSpace Q] [ChartedSpace H' Q]
  [FunLike P Q M] [ContinuousMapClass P Q M] [FunLike P' Q N] [ContinuousMapClass P' Q N]
  {f : P} {g : P'} {k r k' r' : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {D' : Π y : N, Submodule ℝ (TangentSpace K y)}

omit [FiniteDimensional ℝ E'] in
/-- Near every point of `Q`, a `C^n` map `c` of quotient bundles along `f` and `g` is induced by
a field of linear maps `L (g q) ∘ c q ∘ mkQ`, `C^n` in tangent coordinates, for a `C^n` linear
local lift `L` of `TN ⧸ D'`. -/
private theorem exists_local_mkQ_apply_eq (hD : IsContMDiffDistribution I n k D)
    (hD' : IsContMDiffDistribution K n k' D') (hf : ContMDiff J I n f) (hg : ContMDiff J K n g)
    (hr : k + r = finrank ℝ E) (hr' : k' + r' = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (f q) ⧸ D (f q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ D' (g q))
    (hc : letI := (hD.quotientPrebundle hr).totalSpaceTopology
      letI := (hD.quotientPrebundle hr).toFiberBundle
      letI := (hD'.quotientPrebundle hr').totalSpaceTopology
      letI := (hD'.quotientPrebundle hr').toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin r → ℝ)) (J.prod 𝓘(ℝ, Fin r' → ℝ)) n
        (fun p : TotalSpace (Fin r → ℝ) ((f : Q → M) *ᵖ fun x ↦ TangentSpace I x ⧸ D x) ↦
          TotalSpace.mk' (Fin r' → ℝ) (E := (g : Q → N) *ᵖ fun y ↦ TangentSpace K y ⧸ D' y)
            p.proj (c p.proj p.snd)))
    (q₀ : Q) :
    ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I K f g A q) q) ∧
        ∀ q ∈ U, ∀ v, (D' (g q)).mkQ (A q v) = c q ((D (f q)).mkQ v) := by
  let := (hD.quotientPrebundle hr).totalSpaceTopology
  let := (hD.quotientPrebundle hr).toFiberBundle
  let := (hD'.quotientPrebundle hr').totalSpaceTopology
  let := (hD'.quotientPrebundle hr').toFiberBundle
  obtain ⟨U, hU, hU₀, L, hL, hLn⟩ := hD'.exists_contMDiffAt_linearMap_mk_eq hr' (g q₀)
  let A (q : Q) : TangentSpace I (f q) →L[ℝ] TangentSpace K (g q) :=
    LinearMap.toContinuousLinearMap (L (g q) ∘ₗ c q ∘ₗ (D (f q)).mkQ)
  have hA_apply (q : Q) (v : TangentSpace I (f q)) :
      A q v = L (g q) (c q (Submodule.Quotient.mk v)) := by
    simp [A, LinearMap.coe_toContinuousLinearMap']
  -- The quotient map `f^* TM → f^* (TM ⧸ D)` is `C^n`.
  have hmk : ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, Fin r → ℝ)) n
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := (f : Q → M) *ᵖ fun x ↦ TangentSpace I x ⧸ D x) p.proj
          (Submodule.Quotient.mk p.snd)) :=
    (Bundle.Pullback.contMDiff_iff f hf).2
      ⟨contMDiff_proj _, (hD.contMDiff_totalSpace_mkQ hr).comp (Pullback.contMDiff_lift f hf)⟩
  have hA (p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I))) (hp : g p.proj ∈ U) :
      ContMDiffAt (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) n
        (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
          (⟨g p.proj, A p.proj p.snd⟩ : TangentBundle K N)) p := by
    have h := (hLn _ hp).comp p ((Pullback.contMDiff_lift g hg).contMDiffAt.comp p
      ((hc _).comp p (hmk _)))
    refine h.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, Pullback.lift_mk]
    exact congrArg (TotalSpace.mk' F (g p.proj)) (hA_apply p.proj p.snd)
  exact ⟨g ⁻¹' U, hU.preimage (map_continuous g), hU₀, A,
    fun q hq ↦ Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt f g (hg q) A
      fun v ↦ hA ⟨q, v⟩ hq,
    fun q hq v ↦ by rw [Submodule.mkQ_apply, hA_apply, hL _ hq, Submodule.mkQ_apply]⟩

variable [IsManifold J ∞ Q] [T2Space Q] [SigmaCompactSpace Q]

/-- **Maps of quotient bundles lift.** Let `D` and `D'` be `C^n` distributions of ranks `k` and
`k'` on real manifolds `M` and `N` of dimensions `k + r` and `k' + r'`, let `f : Q → M` and
`g : Q → N` be `C^n`, and let `c q : T_(f q) M ⧸ D (f q) → T_(g q) N ⧸ D' (g q)` be linear maps
forming a `C^n` bundle map `f^* (TM ⧸ D) → g^* (TN ⧸ D')` over `Q`. Then there are linear maps
`C q : T_(f q) M → T_(g q) N` inducing `c`, `[C q v] = c q [v]`, which are `C^n` as a map
`(q, v) ↦ (g q, C q v)` from the pullback `f^* TM` to `TN`. This is the converse of
`TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_of_mkQ_apply_eq`. -/
theorem exists_contMDiff_mkQ_apply_eq (hD : IsContMDiffDistribution I n k D)
    (hD' : IsContMDiffDistribution K n k' D') (hf : ContMDiff J I n f) (hg : ContMDiff J K n g)
    (hr : k + r = finrank ℝ E) (hr' : k' + r' = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (f q) ⧸ D (f q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ D' (g q))
    (hc : letI := (hD.quotientPrebundle hr).totalSpaceTopology
      letI := (hD.quotientPrebundle hr).toFiberBundle
      letI := (hD'.quotientPrebundle hr').totalSpaceTopology
      letI := (hD'.quotientPrebundle hr').toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin r → ℝ)) (J.prod 𝓘(ℝ, Fin r' → ℝ)) n
        (fun p : TotalSpace (Fin r → ℝ) ((f : Q → M) *ᵖ fun x ↦ TangentSpace I x ⧸ D x) ↦
          TotalSpace.mk' (Fin r' → ℝ) (E := (g : Q → N) *ᵖ fun y ↦ TangentSpace K y ⧸ D' y)
            p.proj (c p.proj p.snd))) :
    ∃ C : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace K (g q),
      ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) n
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
