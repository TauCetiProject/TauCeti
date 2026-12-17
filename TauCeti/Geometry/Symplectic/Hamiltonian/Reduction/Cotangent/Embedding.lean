/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.OrbitBundle

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Orbit
import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

/-!
# The embedding version of cotangent reduction

Let a Lie group `G` act smoothly, freely and properly on a manifold `Q`, with cotangent moment map
`⟨μ(q, p), ξ⟩ = p(ξ_Q(q))` (`TauCeti.CotangentBundle.momentMap`), and let `c ∈ 𝔤*` be any value,
with coadjoint stabilizer `G_c`, orbit projections `ρ : Q → Q ⧸ G` and `ρ_c : Q → Q ⧸ G_c`, and
projection `σ : Q ⧸ G_c → Q ⧸ G` of the orbit bundle. Fix a `G_c`-invariant one-form `α` on `Q`
with `α(ξ_Q) = -c(ξ)`, such as `⟨c, A⟩` for a principal connection `A`, and let `β_c` be the
two-form on `Q ⧸ G_c` with `ρ_c^* β_c = dα`. Besides the fibration version
(`TauCeti.CotangentBundle.fibrationReducedSpaceDiffeomorph`), cotangent reduction has an
*embedding version*: the reduced space `T*Q //_c G = μ⁻¹(c) / G_c` maps by an injective symplectic
immersion into the cotangent bundle of the orbit bundle, with its magnetic form,

`μ⁻¹(c) / G_c ↪ (T*(Q ⧸ G_c), ω - π^* β_c)`,

(`TauCeti.CotangentBundle.reducedSpaceEmbedding`), by sending the orbit of a covector `p` at `q` to
the unique covector `p''` at `ρ_c q` with `p + α_q = p'' ∘ d(ρ_c)_q`, its magnetic reduced
covector along `ρ_c` (`TauCeti.CotangentBundle.reducedSpaceEmbedding_mk`). This map is

* injective (`TauCeti.CotangentBundle.reducedSpaceEmbedding_injective`) and smooth
  (`TauCeti.CotangentBundle.contMDiff_reducedSpaceEmbedding`);
* symplectic: it pulls `ω - π^* β_c` back to the reduced symplectic form of the
  Marsden–Weinstein–Meyer theorem
  (`TauCeti.CotangentBundle.mpullback_reducedSpaceEmbedding_symplecticForm_sub_mpullback`), so its
  differential is injective (`TauCeti.CotangentBundle.injective_mfderiv_reducedSpaceEmbedding`);
* onto the covectors vanishing on the vertical tangent vectors of `σ`
  (`TauCeti.CotangentBundle.range_reducedSpaceEmbedding`), so, on a nonempty `Q`, onto all of
  `T*(Q ⧸ G_c)` exactly when the infinitesimal stabilizer `𝔤_c` of `c` is all of `𝔤`
  (`TauCeti.CotangentBundle.surjective_reducedSpaceEmbedding_iff`).

When `𝔤_c = 𝔤`, `σ` is a local diffeomorphism and the map is onto; for a value `c` fixed by the
coadjoint action `σ` is the identity of `Q ⧸ G`, and this recovers the magnetic model of
`T*Q //_c G` as all of `T*(Q ⧸ G)`. Otherwise the fibres of `σ`, the coadjoint orbits of `c`, have
positive dimension, and the image misses the covectors not vanishing along them.

The map is the orbit-bundle diffeomorphism `μ⁻¹(c) / G_c ≅ σ^* T*(Q ⧸ G)` followed by the pullback
of covectors along `σ`. The first part of the file studies that pullback for any smooth map
`σ : B_c → B`: the map `σ^* T*B → T*B_c`, `w ↦ w ∘ dσ`
(`TauCeti.CotangentBundle.pullbackCotangentMap`), is smooth, injective when every `dσ_b` is onto,
with image the covectors vanishing on `ker dσ`, and it pulls the Liouville and canonical forms of
`T*B_c` back to those of `T*B` along `Bundle.Pullback.lift σ`
(`TauCeti.CotangentBundle.mpullback_pullbackCotangentMap_liouvilleForm`,
`TauCeti.CotangentBundle.mpullback_pullbackCotangentMap_symplecticForm`). Hence it pulls the
magnetic form `ω_{B_c} + π^* β` back to the Sternberg form, the restriction of
`pr₁^* ω_B + pr₂^* β` to the fibre product `σ^* T*B = T*B ×_B B_c`
(`TauCeti.CotangentBundle.mpullback_pullbackCotangentMap_symplecticForm_add_mpullback`).

## Main definitions

* `TauCeti.CotangentBundle.pullbackCotangentMap`: the map `σ^* T*B → T*B_c`, `w ↦ w ∘ dσ`.
* `TauCeti.CotangentBundle.reducedSpaceEmbedding`: the embedding `μ⁻¹(c) / G_c → T*(Q ⧸ G_c)`.

## Main results

* `TauCeti.CotangentBundle.reducedSpaceEmbedding_mk`: the embedding sends the orbit of `p` to the
  covector `p''` with `p + α_q = p'' ∘ d(ρ_c)_q`.
* `TauCeti.CotangentBundle.mpullback_reducedSpaceEmbedding_symplecticForm_sub_mpullback`: it pulls
  the magnetic form `ω - π^* β_c` back to the reduced symplectic form.
* `TauCeti.CotangentBundle.range_reducedSpaceEmbedding`,
  `TauCeti.CotangentBundle.surjective_reducedSpaceEmbedding_iff`: its image, and the criterion
  `𝔤_c = 𝔤` for it to be onto.

## References

* Juan-Pablo Ortega and Tudor S. Ratiu, *Cotangent bundle reduction*, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (the embedding version of cotangent reduction, onto exactly
  when `𝔤_c = 𝔤`).
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, §2.2
  (cotangent bundle reduction, embedding version).
-/

public section

open Bundle Function Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

/-! ### Pulling covectors back along a map -/

section PullbackCotangent

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EBc HBc : Type*} [NormedAddCommGroup EBc] [NormedSpace ℝ EBc] [TopologicalSpace HBc]
  {IBc : ModelWithCorners ℝ EBc HBc} {Bc : Type*} [TopologicalSpace Bc] [ChartedSpace HBc Bc]
  {K : Type*} [FunLike K Bc B] {σ : K}

variable (IB IBc σ) in
/-- The map `σ^* T*B → T*B_c` which pulls covectors back along the differential of `σ : B_c → B`:
a covector `w` at `σ b`, read in the fibre of `σ^* T*B` over `b`, goes to the covector
`w ∘ dσ_b` at `b`. -/
noncomputable def pullbackCotangentMap
    (w : TotalSpace (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)) :
    CotangentBundle IBc Bc :=
  TotalSpace.mk' (EBc →L[ℝ] ℝ) w.proj ((Pullback.lift σ w).snd ∘L mfderiv IBc IB σ w.proj)

/-- The map `σ^* T*B → T*B_c` lies over the identity of `B_c`. -/
@[simp]
theorem proj_pullbackCotangentMap
    (w : TotalSpace (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)) :
    (pullbackCotangentMap IB IBc σ w).proj = w.proj :=
  (rfl)

/-- The covector `w ∘ dσ_b` pairs a tangent vector `v` at `b` with `w(dσ_b v)`. -/
@[simp]
theorem pullbackCotangentMap_snd_apply
    (w : TotalSpace (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ))
    (v : TangentSpace IBc w.proj) :
    (pullbackCotangentMap IB IBc σ w).snd v = (Pullback.lift σ w).snd (mfderiv IBc IB σ w.proj v) :=
  (rfl)

/-- A point `w` of `σ^* T*B` and its pullback `w ∘ dσ_b` are related by the cotangent relation of
`σ`. -/
theorem cotangentRel_pullbackCotangentMap
    (w : TotalSpace (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)) :
    cotangentRel IBc IB σ (pullbackCotangentMap IB IBc σ w) (Pullback.lift σ w) :=
  (cotangentRel_iff IBc IB σ _ _).2 ⟨rfl, rfl⟩

/-- **Pulling covectors back along a map with surjective differentials is injective.** -/
theorem pullbackCotangentMap_injective (hσ : ∀ b, Surjective (mfderiv IBc IB σ b)) :
    Injective (pullbackCotangentMap IB IBc σ) := by
  rintro ⟨b, p⟩ ⟨b', p'⟩ h
  obtain rfl : b = b' := congrArg (fun z : CotangentBundle IBc Bc ↦ z.proj) h
  -- The two covectors at `σ b` agree on the image of `dσ_b`, which is everything.
  rw [pullbackCotangentMap, pullbackCotangentMap] at h
  have hp := TotalSpace.mk_inj.1 h
  congr 1
  refine ContinuousLinearMap.ext fun u ↦ ?_
  obtain ⟨v, rfl⟩ := hσ b u
  exact DFunLike.congr_fun hp v

/-- **The image of `σ^* T*B` in `T*B_c`.** Where every `dσ_b` has a continuous right inverse, the
covectors `w ∘ dσ_b` are exactly the covectors on `B_c` which vanish on the vertical vectors
`ker dσ_b`. -/
theorem range_pullbackCotangentMap (hσ : ∀ b, (mfderiv IBc IB σ b).HasRightInverse) :
    range (pullbackCotangentMap IB IBc σ) =
      {z | ∀ v, mfderiv IBc IB σ z.proj v = 0 → z.snd v = 0} := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨⟨z.proj, (reductionMap IBc IB σ z).snd⟩,
    CotangentBundle.ext rfl fun v ↦ reductionMap_snd_apply_mfderiv (hσ z.proj) hz v⟩⟩
  rintro ⟨w, rfl⟩ v hv
  exact (pullbackCotangentMap_snd_apply w v).trans ((congrArg _ hv).trans (map_zero _))

/-- **Pulling covectors back along `σ` is onto exactly when `σ` is an immersion.** Where every
`dσ_b` has a continuous right inverse, every covector on `B_c` is a pullback `w ∘ dσ_b` exactly when
every `dσ_b` is injective. -/
theorem surjective_pullbackCotangentMap_iff (hσ : ∀ b, (mfderiv IBc IB σ b).HasRightInverse) :
    Surjective (pullbackCotangentMap IB IBc σ) ↔ ∀ b, Injective (mfderiv IBc IB σ b) := by
  rw [← range_eq_univ, range_pullbackCotangentMap hσ, eq_univ_iff_forall]
  refine ⟨fun h b ↦ (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_,
    fun h z v hv ↦ by rw [(injective_iff_map_eq_zero _).1 (h z.proj) v hv, map_zero]⟩
  -- A nonzero vertical vector is detected by some covector, which is then not a pullback.
  by_contra hv0
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (V := EBc) hv0
  exact hf (h (TotalSpace.mk' (EBc →L[ℝ] ℝ) b f) v hv)

section Smooth

variable [IsManifold IBc ∞ Bc] [IsManifold IB ∞ B] [ContinuousMapClass K Bc B]

/-- **Pulling covectors back along a smooth map is smooth** as a map `σ^* T*B → T*B_c`. -/
theorem contMDiff_pullbackCotangentMap (hσ : ContMDiff IBc IB ∞ σ) :
    ContMDiff (IBc.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (IBc.prod 𝓘(ℝ, EBc →L[ℝ] ℝ)) ∞
      (pullbackCotangentMap IB IBc σ) :=
  contMDiff_mk_comp_mfderiv (fun _ ↦ rfl) (Bundle.Pullback.contMDiff_lift σ hσ)
    (contMDiff_proj _) hσ (by simp)

/-- **The Liouville form under pullback of covectors.** For a smooth map `σ : B_c → B`, the map
`σ^* T*B → T*B_c`, `w ↦ w ∘ dσ`, pulls the Liouville form of `T*B_c` back to the pullback of the
Liouville form of `T*B` along the canonical map `Bundle.Pullback.lift σ : σ^* T*B → T*B`. -/
theorem mpullback_pullbackCotangentMap_liouvilleForm
    [ContMDiffVectorBundle ∞ (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
      IBc]
    (hσ : ContMDiff IBc IB ∞ σ) :
    SmoothForm.mpullback (pullbackCotangentMap IB IBc σ) (contMDiff_pullbackCotangentMap hσ)
        (liouvilleForm IBc Bc) =
      SmoothForm.mpullback (Pullback.lift σ) (Bundle.Pullback.contMDiff_lift σ hσ)
        (liouvilleForm IB B) := by
  apply Subtype.ext
  funext w
  ext v
  have hq : ContMDiff (IBc.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) IBc ∞
      (TotalSpace.proj : TotalSpace (EB →L[ℝ] ℝ)
        ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ) → Bc) :=
    contMDiff_proj _
  -- Both sides evaluate the covector `w` on `dσ (dπ v)`, by the chain rule for `σ ∘ π`.
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    mpullback_liouvilleForm_apply_of_proj_comp_eq (ψ := pullbackCotangentMap IB IBc σ)
      (g := TotalSpace.proj) (fun _ ↦ rfl)
      ((contMDiff_pullbackCotangentMap hσ w).mdifferentiableAt (by simp)),
    mpullback_liouvilleForm_apply_of_proj_comp_eq (ψ := Pullback.lift σ)
      (g := σ ∘ TotalSpace.proj) (fun _ ↦ rfl)
      ((Bundle.Pullback.contMDiff_lift σ hσ w).mdifferentiableAt (by simp)),
    mfderiv_comp_apply w (hσ.mdifferentiableAt (by simp)) ((hq w).mdifferentiableAt (by simp))]
  exact pullbackCotangentMap_snd_apply w _

/-- **The canonical form under pullback of covectors.** For a smooth map `σ : B_c → B`, the map
`σ^* T*B → T*B_c`, `w ↦ w ∘ dσ`, pulls the canonical symplectic form of `T*B_c` back to the
pullback of the canonical symplectic form of `T*B` along the canonical map
`Bundle.Pullback.lift σ : σ^* T*B → T*B`. -/
theorem mpullback_pullbackCotangentMap_symplecticForm
    [ContMDiffVectorBundle ∞ (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
      IBc]
    (hσ : ContMDiff IBc IB ∞ σ) :
    SmoothForm.mpullback (pullbackCotangentMap IB IBc σ) (contMDiff_pullbackCotangentMap hσ)
        (symplecticForm IBc Bc) =
      SmoothForm.mpullback (Pullback.lift σ) (Bundle.Pullback.contMDiff_lift σ hσ)
        (symplecticForm IB B) := by
  rw [symplecticForm_eq_mextDerivₗ, symplecticForm_eq_mextDerivₗ,
    ← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_pullbackCotangentMap_liouvilleForm hσ]

/-- **The Sternberg form is a pulled back magnetic form.** For a smooth map `σ : B_c → B` and a
two-form `β` on `B_c`, the map `σ^* T*B → T*B_c`, `w ↦ w ∘ dσ`, pulls the twisted form
`ω_{B_c} + π^* β` of `T*B_c` back to the restriction of `pr₁^* ω_B + pr₂^* β` along
`w ↦ (Bundle.Pullback.lift σ w, π w)`, which identifies `σ^* T*B` with the fibre product
`T*B ×_B B_c`. -/
theorem mpullback_pullbackCotangentMap_symplecticForm_add_mpullback
    [ContMDiffVectorBundle ∞ (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
      IBc]
    (hσ : ContMDiff IBc IB ∞ σ) (β : SmoothTwoForm IBc Bc) :
    SmoothForm.mpullback (pullbackCotangentMap IB IBc σ)
        (contMDiff_pullbackCotangentMap hσ)
        (symplecticForm IBc Bc +
          SmoothForm.mpullback (TotalSpace.proj : CotangentBundle IBc Bc → Bc) (contMDiff_proj _)
            β) =
      SmoothForm.mpullback (fun w ↦ (Pullback.lift σ w, w.proj))
        ((Bundle.Pullback.contMDiff_lift σ hσ).prodMk (contMDiff_proj _))
        (SmoothTwoForm.prod (symplecticForm IB B) β) := by
  rw [map_add, mpullback_pullbackCotangentMap_symplecticForm hσ, SmoothTwoForm.prod_def, map_add,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  -- The components of `w ↦ (lift w, π w)` are `lift` and `π`, and `w ↦ w ∘ dσ` lies over `π`.
  exact congrArg₂ (· + ·) rfl
    (SmoothForm.mpullback_congr _ _ (funext fun w ↦ proj_pullbackCotangentMap w) β)

/-- **Recognizing a pulled back magnetic form.** Let `σ : B_c → B` be a smooth map and `β` a
two-form on `B_c`. If a smooth map `Φ : R → σ^* T*B` pulls the
restriction of `pr₁^* ω_B + pr₂^* β` back to a two-form `η`, then a smooth map `f : R → T*B_c`
which is `Φ` followed by the pullback of covectors `σ^* T*B → T*B_c` pulls the twisted form
`ω_{B_c} + π^* β` back to `η`. -/
theorem mpullback_symplecticForm_add_mpullback_eq_of_eq_pullbackCotangentMap
    [ContMDiffVectorBundle ∞ (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
      IBc]
    {ER HR : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
    {IR : ModelWithCorners ℝ ER HR} {R : Type*} [TopologicalSpace R] [ChartedSpace HR R]
    [IsManifold IR ∞ R] (hσ : ContMDiff IBc IB ∞ σ) {β : SmoothTwoForm IBc Bc}
    {Φ : R → TotalSpace (EB →L[ℝ] ℝ) ((σ : Bc → B) *ᵖ fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)}
    (hΦ : ContMDiff IR (IBc.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) ∞ Φ) {η : SmoothTwoForm IR R}
    (hη : SmoothForm.mpullback Φ hΦ
        (SmoothForm.mpullback (fun w ↦ (Pullback.lift σ w, w.proj))
          ((Bundle.Pullback.contMDiff_lift σ hσ).prodMk (contMDiff_proj _))
          (SmoothTwoForm.prod (symplecticForm IB B) β)) = η)
    {f : R → CotangentBundle IBc Bc} (hf : ContMDiff IR (IBc.prod 𝓘(ℝ, EBc →L[ℝ] ℝ)) ∞ f)
    (hfΦ : ∀ x, f x = pullbackCotangentMap IB IBc σ (Φ x)) :
    SmoothForm.mpullback f hf
        (symplecticForm IBc Bc +
          SmoothForm.mpullback (TotalSpace.proj : CotangentBundle IBc Bc → Bc) (contMDiff_proj _)
            β) = η := by
  rw [SmoothForm.mpullback_congr hf ((contMDiff_pullbackCotangentMap hσ).comp hΦ)
      (funext hfΦ), ← SmoothForm.mpullback_mpullback Φ (pullbackCotangentMap IB IBc σ) hΦ
      (contMDiff_pullbackCotangentMap hσ),
    mpullback_pullbackCotangentMap_symplecticForm_add_mpullback hσ, hη]

end Smooth

/-! ### Comparison with magnetic reduction along the orbit bundle -/

section Magnetic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I 1 Q] {ρ : Q → B} {ρc : Q → Bc} {α : SmoothForm I Q ℝ 1}

/-- **Pulling the fibration reduced covector back along `σ`.** Let `σ ∘ ρ_c = ρ`, with `ρ_c` and `σ`
differentiable at `q` and `ρ_c q`, and `dρ_q`, `d(ρ_c)_q` having continuous right inverses. If
`p + α_q` vanishes on `ker dρ_q`, then the point of `σ^* T*B` given by the fibration reduction
map, pulled back along `dσ`, is the magnetic reduced covector of `p` along `ρ_c`: the unique
covector `p''` at `ρ_c q` with `p + α_q = p'' ∘ d(ρ_c)_q`. -/
theorem pullbackCotangentMap_pullbackFibrationReductionMap (hσ : ∀ q, σ (ρc q) = ρ q)
    {z : CotangentBundle I Q} (hρ : (mfderiv I IB ρ z.proj).HasRightInverse)
    (hρc : (mfderiv I IBc ρc z.proj).HasRightInverse)
    (hσd : MDifferentiableAt IBc IB σ (ρc z.proj)) (hρcd : MDifferentiableAt I IBc ρc z.proj)
    (hz : ∀ v, mfderiv I IB ρ z.proj v = 0 → z.snd v + α.val z.proj ![v] = 0) :
    pullbackCotangentMap IB IBc σ (pullbackFibrationReductionMap I IB ρ ρc σ α z) =
      magneticReductionMap I IBc ρc α z := by
  refine eq_magneticReductionMap_of_snd_apply_mfderiv hρc
    ((proj_pullbackCotangentMap _).trans (proj_pullbackFibrationReductionMap z)) fun v ↦ ?_
  -- The canonical map `σ^* T*B → T*B` sends the fibration reduced covector to the magnetic one.
  have hlift (u : EB) : (Pullback.lift σ (pullbackFibrationReductionMap I IB ρ ρc σ α z)).snd u =
      (magneticReductionMap I IB ρ α z).snd u :=
    congrArg (fun y : CotangentBundle IB B ↦ y.snd u) (lift_pullbackFibrationReductionMap hσ z)
  refine (pullbackCotangentMap_snd_apply _ _).trans ((hlift _).trans ?_)
  rw [proj_pullbackFibrationReductionMap]
  -- By the chain rule `dσ ∘ d(ρ_c) = dρ`.
  have hcomp : mfderiv IBc IB σ (ρc z.proj) (mfderiv I IBc ρc z.proj v) =
      mfderiv I IB ρ z.proj v :=
    (mfderiv_comp_apply _ hσd hρcd v).symm.trans
      (congrArg (fun f : Q → B ↦ mfderiv I IB f z.proj v) (funext hσ))
  exact (congrArg _ hcomp).trans (magneticReductionMap_snd_apply_mfderiv hρ hz v)

end Magnetic

end PullbackCotangent

/-! ### The embedding of the reduced space -/

section ReducedSpace

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] {G : Type*}
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ContMDiffConstSMul I ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]
  {h : (symplecticForm I Q).IsEquivariantMomentMap (momentMap IG G)}
  {α : SmoothForm I Q ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra IG G)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {hαinv : ∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
    SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α}
  {hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ}

variable (hreg : ∀ z, momentMap IG G z = c → Surjective (h.differential z))
  (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
  (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) F)

variable (h hαinv hα) in
/-- **The embedding version of cotangent reduction.** For a free and proper smooth action of a Lie
group `G` on `Q`, a value `c ∈ 𝔤*` with coadjoint stabilizer `G_c`, and a `G_c`-invariant one-form
`α` on `Q` pairing every fundamental vector field with `-c`, the map from the reduced space
`T*Q //_c G = μ⁻¹(c) / G_c` into the cotangent bundle `T*(Q ⧸ G_c)` of the orbit bundle which sends
the orbit of a covector `p` at `q` in `μ⁻¹(c)` to the unique covector `p''` at `[q] ∈ Q ⧸ G_c` with
`p + α_q = p'' ∘ dρ_c`, for the orbit projection `ρ_c : Q → Q ⧸ G_c`
(`TauCeti.CotangentBundle.reducedSpaceEmbedding_mk`). It is the orbit-bundle diffeomorphism
`μ⁻¹(c) / G_c ≅ σ^* T*(Q ⧸ G)` followed by the pullback of covectors along the projection
`σ : Q ⧸ G_c → Q ⧸ G`. -/
noncomputable def reducedSpaceEmbedding :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
        (h.levelSubMulAction c) →
      CotangentBundle 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q) :=
  haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  letI : T2Space G := IG.t2Space_of_lieGroup ∞
  haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  letI := h.orbitRelQuotientChartedSpace c hreg hn d
  letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  pullbackCotangentMap 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
      (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) ∘
    fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d

/-- The embedding of the reduced space is the orbit-bundle diffeomorphism followed by the pullback
of covectors along the projection `σ : Q ⧸ G_c → Q ⧸ G`. -/
theorem reducedSpaceEmbedding_apply
    (x : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
      (h.levelSubMulAction c)) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    reducedSpaceEmbedding h hαinv hα hreg hn d x =
      pullbackCotangentMap 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
            ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q)
        (fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d x) :=
  (rfl)

/-- The embedding of the reduced space as a composite: the orbit-bundle diffeomorphism followed by
the pullback of covectors along the projection `σ : Q ⧸ G_c → Q ⧸ G`. -/
theorem reducedSpaceEmbedding_eq_comp :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    reducedSpaceEmbedding h hαinv hα hreg hn d =
      pullbackCotangentMap 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
          𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
            ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
          (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) ∘
        fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d :=
  (rfl)

/-- **The embedding of the reduced space on orbits.** It sends the orbit of a covector `p` at `q` in
`μ⁻¹(c)` to the magnetic reduced covector of `p` along the orbit projection `ρ_c : Q → Q ⧸ G_c`:
the unique covector `p''` at `[q] ∈ Q ⧸ G_c` with `p + α_q = p'' ∘ dρ_c`. -/
@[simp]
theorem reducedSpaceEmbedding_mk (z : h.levelSubMulAction c) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    reducedSpaceEmbedding h hαinv hα hreg hn d (Quotient.mk _ z) =
      magneticReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
          (I := IG) ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q)) α
        (z : CotangentBundle I Q) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ := Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have hρc := Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q) hc
  rw [reducedSpaceEmbedding_apply, fibrationReducedSpaceDiffeomorph_mk]
  exact pullbackCotangentMap_pullbackFibrationReductionMap
    (Subgroup.orbitRelQuotientContinuousMap_mk _)
    (ProperSMul.isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp) _)
    (hρc.hasRightInverse_mfderiv (by simp) _) (hσ.contMDiff.mdifferentiableAt (by simp))
    (hρc.contMDiff.mdifferentiableAt (by simp))
    ((momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_quotientMk _) hα).1
      (h.mem_levelSubMulAction.1 z.property))

/-- **The embedding of the reduced space is injective.** -/
theorem reducedSpaceEmbedding_injective :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    Injective (reducedSpaceEmbedding h hαinv hα hreg hn d) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ := Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  exact (pullbackCotangentMap_injective fun b ↦ hσ.surjective_mfderiv (x := b) (by simp)).comp
    (fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d).injective

/-- **The embedding of the reduced space is smooth.** -/
theorem contMDiff_reducedSpaceEmbedding :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
      (𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E).prod
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E →L[ℝ] ℝ)) ∞
      (reducedSpaceEmbedding h hαinv hα hreg hn d) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ := Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  exact (contMDiff_pullbackCotangentMap hσ.contMDiff).comp
    (fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff

/-- **The image of the embedding of the reduced space.** It consists of the covectors on the orbit
bundle `Q ⧸ G_c` which vanish on the vertical tangent vectors of its projection
`σ : Q ⧸ G_c → Q ⧸ G`, that is, on the images `dρ_c(ξ_Q)` of the orbit directions of `G`
(`Subgroup.ker_mfderiv_orbitRelQuotientMap`). -/
theorem range_reducedSpaceEmbedding :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    range (reducedSpaceEmbedding h hαinv hα hreg hn d) =
      {w | ∀ v, mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) w.proj
          v = 0 → w.snd v = 0} := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ := Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  rw [reducedSpaceEmbedding_eq_comp,
    range_comp,
    Function.Surjective.range_eq fun y ↦
      ⟨(fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d).symm y, by simp⟩, image_univ,
    range_pullbackCotangentMap fun b ↦ hσ.hasRightInverse_mfderiv (by simp) b]

/-- **The embedding version of cotangent reduction: the symplectic forms.** Let `β_c` be a two-form
on the orbit bundle `Q ⧸ G_c` with `ρ_c^* β_c = dα`, which exists
(`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`), and `η` the reduced symplectic
form of the Marsden–Weinstein–Meyer theorem, the form on the reduced space with `π^* η = i^* ω` for
the orbit projection `π` and the inclusion `i` of the level into `T*Q`. The embedding of the reduced
space pulls the magnetic form `ω - π^* β_c` of `T*(Q ⧸ G_c)` back to `η`. -/
theorem mpullback_reducedSpaceEmbedding_symplecticForm_sub_mpullback :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isManifold_levelSubMulAction hreg hn
    ∀ {β : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q)},
      SmoothForm.mpullback
          (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
          (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
            (Lie.isClosed_stabilizer_coadjointRepresentation IG c)).contMDiff β =
        mextDerivₗ I 1 α →
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
            (h.levelSubMulAction c)),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
            SmoothForm.mpullback Subtype.val
              (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (symplecticForm I Q) →
          SmoothForm.mpullback (reducedSpaceEmbedding h hαinv hα hreg hn d)
              (contMDiff_reducedSpaceEmbedding hreg hn d)
              (symplecticForm 𝓘(ℝ, ProperSMul.QuotientModelSpace
                    (Lie.lieSubalgebraOfSubgroup (I := IG)
                      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
                  (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
                    Q) -
                SmoothForm.mpullback (TotalSpace.proj : CotangentBundle 𝓘(ℝ,
                    ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
                      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
                    (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
                      Q) → _)
                  (contMDiff_proj _) β) = η := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ := Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := Bundle.Pullback.contMDiffVectorBundle
    (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
    (E := fun x : MulAction.orbitRel.Quotient G Q ↦
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞) hσ.contMDiff
  intro β hβ η hη
  -- The embedding is the orbit-bundle diffeomorphism followed by the pullback of covectors, which
  -- carries the magnetic form to the Sternberg form.
  rw [sub_eq_add_neg, ← map_neg]
  exact mpullback_symplecticForm_add_mpullback_eq_of_eq_pullbackCotangentMap hσ.contMDiff
    (fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff
    (mpullback_fibrationReducedSpaceDiffeomorph_prod_symplecticForm hreg hn d hβ η hη) _
    (reducedSpaceEmbedding_apply hreg hn d)

/-- **The embedding of the reduced space is an immersion**: its differential is injective at every
point, since it pulls the magnetic form of `T*(Q ⧸ G_c)` back to the reduced symplectic form, which
is nondegenerate. -/
theorem injective_mfderiv_reducedSpaceEmbedding :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    ∀ x, Injective (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
      (𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E).prod
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E →L[ℝ] ℝ))
      (reducedSpaceEmbedding h hαinv hα hreg hn d) x) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  obtain ⟨β, hβ, -⟩ :=
    Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ (a := -c) hαinv hα
  obtain ⟨η, ⟨hηs, hη⟩, -⟩ := h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg
    hn d isSymplectic_symplecticForm mpullback_smul_symplecticForm
  exact ((SmoothTwoForm.isSymplecticMap_iff_mpullback_eq
    (contMDiff_reducedSpaceEmbedding hreg hn d)).2
      (mpullback_reducedSpaceEmbedding_symplecticForm_sub_mpullback hreg hn d hβ η
        hη)).mfderiv_injective hηs.isNondegenerate

/-- **The embedding version of cotangent reduction is onto exactly when `𝔤_c = 𝔤`.** On a nonempty
`Q`, the embedding of the reduced space into `T*(Q ⧸ G_c)` is onto exactly when the infinitesimal
stabilizer `𝔤_c = {ξ | ⁅ξ, c⁆ = 0}` of `c` is all of `𝔤`. Then `Q ⧸ G_c → Q ⧸ G` is a local
diffeomorphism, and otherwise its fibres, the coadjoint orbits of `c`, have positive dimension and
covectors not vanishing along them are missed. -/
theorem surjective_reducedSpaceEmbedding_iff [Nonempty Q] :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    Surjective (reducedSpaceEmbedding h hαinv hα hreg hn d) ↔
      lieAnnihilator ℝ (GroupLieAlgebra IG G) c = ⊤ := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hc := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q hc
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q) hc
  have hσ := Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  obtain ⟨q⟩ := ‹Nonempty Q›
  -- `dσ_b` is onto, so it is injective exactly when its source and target have equal dimension.
  have key (b) : Injective (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
      𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
      (((Lie.coadjointRepresentation ℝ IG G).stabilizer c).orbitRelQuotientContinuousMap Q) b) ↔
      finrank ℝ (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E) =
        finrank ℝ (ProperSMul.QuotientModelSpace EG E) :=
    ⟨fun hi ↦ (LinearEquiv.ofBijective (mfderiv _ _ _ b).toLinearMap
        ⟨hi, hσ.surjective_mfderiv (by simp) b⟩).finrank_eq,
      fun he ↦ (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).2
        (hσ.surjective_mfderiv (by simp) b)⟩
  rw [reducedSpaceEmbedding_eq_comp,
    Surjective.of_comp_iff _ fun y ↦
      ⟨(fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d).symm y, by simp⟩,
    surjective_pullbackCotangentMap_iff fun b ↦ hσ.hasRightInverse_mfderiv (by simp) b]
  refine Iff.trans ⟨fun H ↦ (key _).1 (H (Quotient.mk _ q)), fun H b ↦ (key b).2 H⟩ ?_
  rw [ProperSMul.finrank_quotientModelSpace, ProperSMul.finrank_quotientModelSpace,
    ← LieSubalgebra.toSubmodule_eq_top]
  -- Compare `dim G_c = dim 𝔤_c ≤ dim 𝔤 = dim G ≤ dim Q`.
  have hGc : finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := IG)
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule =
      finrank ℝ (lieAnnihilator ℝ (GroupLieAlgebra IG G) c).toSubmodule :=
    Lie.finrank_lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
      BoundarylessManifold.isInteriorPoint
  have hle := Submodule.finrank_le (lieAnnihilator ℝ (GroupLieAlgebra IG G) c).toSubmodule
  have hGE := finrank_le_of_properSMul_of_isCancelSMul IG G I Q
  have hG : finrank ℝ (GroupLieAlgebra IG G) = finrank ℝ EG := finrank_tangentSpace (1 : G)
  rw [hGc]
  refine ⟨fun he ↦ Submodule.eq_top_of_finrank_eq (by omega), fun ht ↦ ?_⟩
  rw [ht, finrank_top]
  omega

end ReducedSpace

end TauCeti.CotangentBundle
