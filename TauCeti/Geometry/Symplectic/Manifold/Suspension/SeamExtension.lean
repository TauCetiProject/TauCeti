/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.AlmostComplex

/-!
# Seam extensions of collar-constant paths of almost complex structures

Let `φ` be a diffeomorphism of a finite-dimensional manifold `M`, let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its mapping torus and let
`X_φ = (ℝ / ℤ)_s × Y_φ`. A block almost complex structure on `X_φ` descends from a vertical family
`K_((s,t),x)` of almost complex structures on `T_x M` which is periodic in `s` and satisfies the
seam identity `K_(t + 1) = φ^* K_t` (`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`).

This file builds such a family from an arbitrary path `γ : ℝ → J(M)` of almost complex structures
from `J₀ = γ 0` to `φ^* J₀`. Its *seam extension* is the path

`t ↦ (φ ^ ⌊t⌋)^* γ (t - ⌊t⌋)`

(`TauCeti.SmoothMappingTorus.seamExtension`). It agrees with `γ` on `[0, 1)` and satisfies the
seam rule `J_(t + 1) = φ^* J_t`, and it is the only path with these two properties
(`TauCeti.SmoothMappingTorus.eq_seamExtension_iff`). Only the values of `γ` on `[0, 1)` enter.

The seam extension is smooth when `γ` is smooth and *collar-constant*: equal to `γ 0` for times
near `0` and to `φ^* γ 0` for times near `1`. Then near each integer `k` the seam extension is the
constant structure `(φ ^ k)^* γ 0`, and on a neighbourhood of `[k, k + 1]` it is the smooth path
`t ↦ (φ ^ k)^* γ (t - k)`
(`TauCeti.SmoothMappingTorus.seamExtension_eq_pullback_of_mem_Ico_sub_one`,
`TauCeti.SmoothMappingTorus.seamExtension_eq_pullback_of_mem_Ico_add_one`). The vertical family
`K_((s,t),x) = (seamExtension φ γ t)_x` (`TauCeti.SmoothMappingTorus.seamExtensionFamily`) is
therefore jointly smooth, periodic in `s` and seam-compatible, so it descends to a block structure
on `X_φ`. If `φ` preserves a two-form `σ` and every `γ t` is `σ`-compatible, every member of the
family is compatible with `σ`, and the descended structure is compatible with
`Ω = ds ∧ dt + σ_v`. No `φ`-invariant structure on `M` is needed, and the path need not be the
Cayley path of `TauCeti.SmoothMappingTorus.seamFamily`, which is the seam extension of one such
path.

The construction depends smoothly on parameters. Let `γ_p` be paths and `Φ p` diffeomorphisms
depending on a parameter `p` in a manifold `P`, with the collars uniform near each parameter. If
the pullbacks `(Φ p ^ k)^* γ_p t` are jointly smooth in `(p, t, x)` for every `k`, the vertical
families are jointly smooth in `(p, ((s, t), x))`
(`TauCeti.SmoothMappingTorus.contMDiff_seamExtensionFamily_family_of_contMDiff_pullback`). This
holds when `Φ p = φ` is fixed and `γ_p t` is jointly smooth
(`TauCeti.SmoothMappingTorus.contMDiff_seamExtensionFamily_family`), and when `Φ p` and its
inverse are moreover jointly smooth
(`TauCeti.SmoothMappingTorus.contMDiff_seamExtensionFamily_family_of_contMDiff`).

For a diffeomorphism `e` conjugating `φ` to `ψ`, the seam extension of the pulled-back path `e^* γ'`
for `φ` is the pullback along `e` of the seam extension of `γ'` for `ψ`
(`TauCeti.SmoothMappingTorus.seamExtension_pullback`).

## Main definitions

* `TauCeti.SmoothMappingTorus.seamExtension φ γ`: the path `t ↦ (φ ^ ⌊t⌋)^* γ (t - ⌊t⌋)`.
* `TauCeti.SmoothMappingTorus.seamExtensionFamily φ γ`: the vertical family on `(ℝ × ℝ) × M`.

## Main results

* `TauCeti.SmoothMappingTorus.eq_seamExtension_iff`: the seam extension is the unique path
  satisfying the seam rule and agreeing with `γ` on `[0, 1)`.
* `TauCeti.SmoothMappingTorus.mfderiv_symm_seamExtensionFamily`: the seam identity.
* `TauCeti.SmoothMappingTorus.contMDiff_seamExtensionFamily`: smoothness for a smooth
  collar-constant path.
* `TauCeti.SmoothMappingTorus.compatible_suspensionAlmostComplexStructure_seamExtensionFamily`:
  the descended structure is compatible with `Ω`.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  `ℝ × Y_φ`).
-/

public noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : M ≃ₘ⟮I, I⟯ M}

/-! ### The seam extension of a path -/

variable (φ) in
/-- The seam extension of a path `γ` of almost complex structures on `M`: at time `t` it is the
pullback `(φ ^ ⌊t⌋)^* γ (t - ⌊t⌋)`. It agrees with `γ` on `[0, 1)` and satisfies the seam rule
`J_(t + 1) = φ^* J_t`. -/
def seamExtension (γ : ℝ → SmoothAlmostComplexStructure I M) (t : ℝ) :
    SmoothAlmostComplexStructure I M :=
  (γ (Int.fract t)).pullback (φ ^ ⌊t⌋)

variable {γ : ℝ → SmoothAlmostComplexStructure I M}

theorem seamExtension_def (t : ℝ) :
    seamExtension φ γ t = (γ (Int.fract t)).pullback (φ ^ ⌊t⌋) := (rfl)

/-- On `[0, 1)` the seam extension of `γ` is `γ`. -/
theorem seamExtension_of_mem_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : seamExtension φ γ t = γ t := by
  rw [seamExtension_def, Int.fract_eq_self.2 ht, Int.floor_eq_zero_iff.2 ht, zpow_zero,
    SmoothAlmostComplexStructure.pullback_one]

/-- The seam extension at time `t + k` is the pullback by `φ ^ k` of the seam extension at
time `t`. -/
theorem seamExtension_add_intCast (t : ℝ) (k : ℤ) :
    seamExtension φ γ (t + k) = (seamExtension φ γ t).pullback (φ ^ k) := by
  rw [seamExtension_def, seamExtension_def, Int.fract_add_intCast, Int.floor_add_intCast,
    zpow_add, SmoothAlmostComplexStructure.pullback_mul]

/-- **The seam rule.** The seam extension at time `t + 1` is the pullback by `φ` of the seam
extension at time `t`. -/
theorem seamExtension_add_one (t : ℝ) :
    seamExtension φ γ (t + 1) = (seamExtension φ γ t).pullback φ := by
  simpa using seamExtension_add_intCast (φ := φ) (γ := γ) t 1

/-- On `[k, k + 1)` the seam extension of `γ` is `t ↦ (φ ^ k)^* γ (t - k)`. -/
theorem seamExtension_of_mem_Ico_intCast {k : ℤ} {t : ℝ} (ht : t ∈ Ico (k : ℝ) (k + 1)) :
    seamExtension φ γ t = (γ (t - k)).pullback (φ ^ k) := by
  have h := seamExtension_add_intCast (φ := φ) (γ := γ) (t - k) k
  rwa [sub_add_cancel,
    seamExtension_of_mem_Ico (t := t - k) ⟨by linarith [ht.1], by linarith [ht.2]⟩] at h

/-- **Uniqueness of the seam extension.** A path `K` is the seam extension of `γ` exactly when it
satisfies the seam rule `K (t + 1) = φ^* K t` and agrees with `γ` on `[0, 1)`. -/
theorem eq_seamExtension_iff {K : ℝ → SmoothAlmostComplexStructure I M} :
    K = seamExtension φ γ ↔ (∀ t, K (t + 1) = (K t).pullback φ) ∧ EqOn K γ (Ico 0 1) := by
  refine ⟨?_, fun ⟨hK, hKγ⟩ ↦ funext fun t ↦ ?_⟩
  · rintro rfl
    exact ⟨seamExtension_add_one, fun t ht ↦ seamExtension_of_mem_Ico ht⟩
  -- The seam rule propagates to every integer translation, by induction on the integer.
  have hKz : ∀ (k : ℤ) (u : ℝ), K (u + k) = (K u).pullback (φ ^ k) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ i ih =>
      intro u
      have h := hK (u + i)
      push_cast at ih ⊢
      rw [← add_assoc, h, ih, zpow_add_one, SmoothAlmostComplexStructure.pullback_mul]
    | pred i ih =>
      intro u
      have h := congrArg (fun J ↦ J.pullback (φ ^ (-1 : ℤ))) (hK (u + (-(i : ℤ) - 1 : ℤ)))
      rw [← SmoothAlmostComplexStructure.pullback_mul, ← zpow_one_add, add_neg_cancel, zpow_zero,
        SmoothAlmostComplexStructure.pullback_one] at h
      rw [← h, show u + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih, ← SmoothAlmostComplexStructure.pullback_mul, ← zpow_add, ← sub_eq_add_neg]
  have h := hKz ⌊t⌋ (Int.fract t)
  rwa [Int.fract_add_floor, hKγ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩] at h

/-- On the collar `[k - 1, k)` below the integer `k`, the seam extension is still given by the
formula `(φ ^ k)^* γ (t - k)` on `[k, k + 1)`, provided `γ` is `γ 0` at `t - k` and `φ^* γ 0` at
`t - k + 1`. -/
theorem seamExtension_eq_pullback_of_mem_Ico_sub_one {k : ℤ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) - 1) k) (h₀ : γ (t - k) = γ 0)
    (h₁ : γ (t - k + 1) = (γ 0).pullback φ) :
    seamExtension φ γ t = (γ (t - k)).pullback (φ ^ k) := by
  rw [seamExtension_of_mem_Ico_intCast (k := k - 1)
      (by push_cast; exact ⟨ht.1, by linarith [ht.2]⟩),
    h₀, show t - ((k - 1 : ℤ) : ℝ) = t - k + 1 by push_cast; ring, h₁,
    ← SmoothAlmostComplexStructure.pullback_mul, ← zpow_one_add, add_sub_cancel]

/-- On the collar `[k + 1, k + 2)` above the integer `k + 1`, the seam extension is still given by
the formula `(φ ^ k)^* γ (t - k)` on `[k, k + 1)`, provided `γ` is `γ 0` at `t - k - 1` and
`φ^* γ 0` at `t - k`. -/
theorem seamExtension_eq_pullback_of_mem_Ico_add_one {k : ℤ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) + 1) (k + 2)) (h₀ : γ (t - k - 1) = γ 0)
    (h₁ : γ (t - k) = (γ 0).pullback φ) :
    seamExtension φ γ t = (γ (t - k)).pullback (φ ^ k) := by
  rw [seamExtension_of_mem_Ico_intCast (k := k + 1)
      (by push_cast; exact ⟨ht.1, by linarith [ht.2]⟩),
    show t - ((k + 1 : ℤ) : ℝ) = t - k - 1 by push_cast; ring, h₀, h₁,
    ← SmoothAlmostComplexStructure.pullback_mul, ← zpow_one_add, add_comm]

variable {σ : SmoothTwoForm I M}

/-- If `φ` preserves `σ` and `γ` is `σ`-compatible on `[0, 1)`, every structure of the seam
extension is `σ`-compatible. -/
theorem compatible_seamExtension (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hγ : ∀ t ∈ Ico (0 : ℝ) 1, σ.Compatible (γ t)) (t : ℝ) :
    σ.Compatible (seamExtension φ γ t) := by
  have h := (hγ _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).pullback (φ ^ ⌊t⌋)
  rwa [SmoothForm.mpullback_zpow_eq_self hσ] at h

/-! ### The vertical family -/

variable (φ γ) in
/-- The vertical family on `(ℝ × ℝ) × M` of the seam extension of `γ`: at `((s, t), x)` it is the
seam extension at time `t`, at `x`, independent of `s`. -/
def seamExtensionFamily (p : (ℝ × ℝ) × M) : AlmostComplexStructure (TangentSpace I p.2) :=
  (seamExtension φ γ p.1.2).almostComplexStructureAt p.2

theorem seamExtensionFamily_def (p : (ℝ × ℝ) × M) :
    seamExtensionFamily φ γ p = (seamExtension φ γ p.1.2).almostComplexStructureAt p.2 := (rfl)

/-- The vertical family applied to a tangent vector. -/
theorem seamExtensionFamily_apply (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2) :
    seamExtensionFamily φ γ p v = seamExtension φ γ p.1.2 p.2 v :=
  SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ _ _

/-- The vertical family at `((s, t), x)`, as a continuous linear map, is the endomorphism at `x` of
the seam extension at time `t`. -/
theorem toContinuousLinearMap_seamExtensionFamily (p : (ℝ × ℝ) × M) :
    LinearMap.toContinuousLinearMap (seamExtensionFamily φ γ p).toLinearMap =
      (seamExtension φ γ p.1.2).toEndomorphism p.2 :=
  SmoothAlmostComplexStructure.toContinuousLinearMap_almostComplexStructureAt _ _

/-- The vertical family is periodic in `s`. -/
theorem seamExtensionFamily_add_fst (p : (ℝ × ℝ) × M) :
    seamExtensionFamily φ γ (p.1 + (1, 0), p.2) = seamExtensionFamily φ γ p := by
  simp [seamExtensionFamily]

/-- The seam identity `dφ⁻¹ ∘ K_((s, t), x) = K_((s, t + 1), φ⁻¹ x) ∘ dφ⁻¹` of the vertical
family. -/
theorem mfderiv_symm_seamExtensionFamily (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2) :
    mfderiv I I φ.symm p.2 (seamExtensionFamily φ γ p v) =
      seamExtensionFamily φ γ (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v) := by
  -- The structure at time `t` is the pullback by `φ⁻¹` of the structure at time `t + 1`.
  have hpull : (seamExtension φ γ (p.1.2 + 1)).pullback φ.symm = seamExtension φ γ p.1.2 := by
    rw [seamExtension_add_one, ← SmoothAlmostComplexStructure.pullback_trans,
      Diffeomorph.symm_trans_self, SmoothAlmostComplexStructure.pullback_refl]
  rw [seamExtensionFamily_apply, seamExtensionFamily_apply, Prod.snd_add, ← hpull,
    SmoothAlmostComplexStructure.mfderiv_pullback_apply]

/-- If `φ` preserves the nondegenerate form `σ` and `γ` is `σ`-compatible on `[0, 1)`, every
member of the vertical family is compatible with `σ`. -/
theorem compatible_seamExtensionFamily (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hγ : ∀ t ∈ Ico (0 : ℝ) 1, σ.Compatible (γ t)) (hσn : σ.IsNondegenerate)
    (p : (ℝ × ℝ) × M) :
    (hσn.symplecticFormAt p.2).Compatible (seamExtensionFamily φ γ p) :=
  (compatible_seamExtension hσ hγ p.1.2).compatibleAt p.2

/-! ### Smoothness -/

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {Φ : P → M ≃ₘ⟮I, I⟯ M} {γ : P → ℝ → SmoothAlmostComplexStructure I M}

/-- For paths `γ_p` which are constant near time `0` and equal to `(Φ p)^* γ_p 0` near time `1`,
uniformly near each parameter, the seam extension of `γ_p` for `Φ p` is given near each `(p₀, t₀)`
by the formula `(Φ p ^ k)^* γ_p (t - k)` for `k = ⌊t₀⌋`. -/
private theorem eventually_seamExtension_eq_pullback
    (h₀ : ∀ p, ∀ᶠ q in 𝓝 (p, (0 : ℝ)), γ q.1 q.2 = γ q.1 0)
    (h₁ : ∀ p, ∀ᶠ q in 𝓝 (p, (1 : ℝ)), γ q.1 q.2 = (γ q.1 0).pullback (Φ q.1))
    (p₀ : P) (t₀ : ℝ) :
    ∀ᶠ q in 𝓝 (p₀, t₀),
      seamExtension (Φ q.1) (γ q.1) q.2 = (γ q.1 (q.2 - ⌊t₀⌋)).pullback (Φ q.1 ^ ⌊t₀⌋) := by
  set k := ⌊t₀⌋
  have hk₁ : t₀ < k + 1 := Int.lt_floor_add_one t₀
  rcases (Int.floor_le t₀).lt_or_eq with hk | hk
  · -- Away from the integers the floor is locally constant.
    have hopen : IsOpen {q : P × ℝ | q.2 ∈ Ioo (k : ℝ) (k + 1)} :=
      isOpen_Ioo.preimage continuous_snd
    filter_upwards [hopen.mem_nhds ⟨hk, hk₁⟩] with q hq
    exact seamExtension_of_mem_Ico_intCast ⟨hq.1.le, hq.2⟩
  · -- At the integer `k` both collars of `γ` are used.
    have hopen : IsOpen {q : P × ℝ | q.2 ∈ Ioo ((k : ℝ) - 1) (k + 1)} :=
      isOpen_Ioo.preimage continuous_snd
    have hc₀ : Tendsto (fun q : P × ℝ ↦ (q.1, q.2 - k)) (𝓝 (p₀, t₀)) (𝓝 (p₀, 0)) :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).tendsto' _ _ (by simp [k, hk])
    have hc₁ : Tendsto (fun q : P × ℝ ↦ (q.1, q.2 - k + 1)) (𝓝 (p₀, t₀)) (𝓝 (p₀, 1)) :=
      (continuous_fst.prodMk ((continuous_snd.sub continuous_const).add continuous_const)).tendsto'
        _ _ (by simp [k, hk])
    filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩, hc₀.eventually (h₀ p₀),
      hc₁.eventually (h₁ p₀)] with q hq hq₀ hq₁
    rcases lt_or_ge q.2 k with hlt | hge
    · exact seamExtension_eq_pullback_of_mem_Ico_sub_one ⟨hq.1.le, hlt⟩ hq₀ hq₁
    · exact seamExtension_of_mem_Ico_intCast ⟨hge, hq.2⟩

/-- Let `Φ p` be diffeomorphisms of `M` and `γ_p` paths of almost complex structures, depending on
a parameter `p` in a manifold `P`, such that `γ_p` is constant near time `0` and equal to
`(Φ p)^* γ_p 0` near time `1`, uniformly near each parameter. If the pullbacks `(Φ p ^ k)^* γ_p t`
are jointly smooth in `(p, t, x)` for every integer `k`, then the vertical families of the seam
extensions are jointly smooth in `(p, ((s, t), x))`. -/
theorem contMDiff_seamExtensionFamily_family_of_contMDiff_pullback
    (h₀ : ∀ p, ∀ᶠ q in 𝓝 (p, (0 : ℝ)), γ q.1 q.2 = γ q.1 0)
    (h₁ : ∀ p, ∀ᶠ q in 𝓝 (p, (1 : ℝ)), γ q.1 q.2 = (γ q.1 0).pullback (Φ q.1))
    (hs : ∀ k : ℤ, ContMDiff ((IP.prod 𝓘(ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (P × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (((γ q.1.1 q.1.2).pullback (Φ q.1.1 ^ k)).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap
          (seamExtensionFamily (Φ q.1) (γ q.1) q.2).toLinearMap)) := fun q₀ ↦ by
  -- Near `q₀` the family is the pullback by `Φ p ^ k`, `k = ⌊t₀⌋`, of the shifted path.
  set k := ⌊q₀.2.1.2⌋
  have hshift : ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) ((IP.prod 𝓘(ℝ)).prod I) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ ((q.1, q.2.1.2 - k), q.2.2)) :=
    (contMDiff_fst.prodMk ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞
      (fun r : ℝ × ℝ ↦ r.2 - k))).comp (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hev : ∀ᶠ q in 𝓝 q₀, seamExtension (Φ q.1) (γ q.1) q.2.1.2 =
      (γ q.1 (q.2.1.2 - k)).pullback (Φ q.1 ^ k) :=
    ((continuous_fst.prodMk (continuous_snd.comp (continuous_fst.comp continuous_snd))).tendsto
      q₀).eventually (eventually_seamExtension_eq_pullback h₀ h₁ q₀.1 q₀.2.1.2)
  refine (((hs k).comp hshift) q₀).congr_of_eventuallyEq ?_
  filter_upwards [hev] with q hq
  rw [toContinuousLinearMap_seamExtensionFamily, hq, Function.comp_apply]

/-- For paths `γ_p` of almost complex structures depending smoothly on a parameter `p` in a
manifold `P`, constant near time `0` and equal to `φ^* γ_p 0` near time `1` uniformly near each
parameter, the vertical families of the seam extensions are jointly smooth in
`(p, ((s, t), x))`. -/
theorem contMDiff_seamExtensionFamily_family
    (h₀ : ∀ p, ∀ᶠ q in 𝓝 (p, (0 : ℝ)), γ q.1 q.2 = γ q.1 0)
    (h₁ : ∀ p, ∀ᶠ q in 𝓝 (p, (1 : ℝ)), γ q.1 q.2 = (γ q.1 0).pullback φ)
    (hγ : ContMDiff ((IP.prod 𝓘(ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (P × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((γ q.1.1 q.1.2).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamExtensionFamily φ (γ q.1) q.2).toLinearMap)) :=
  contMDiff_seamExtensionFamily_family_of_contMDiff_pullback (Φ := fun _ ↦ φ) h₀ h₁
    fun k ↦ SmoothAlmostComplexStructure.contMDiff_pullback_family (φ ^ k)
      (J := fun r : P × ℝ ↦ γ r.1 r.2) hγ

/-- Let `Φ p` be diffeomorphisms of `M` and `γ_p` paths of almost complex structures, depending on
a parameter `p` in a manifold `P`, with `γ_p` constant near time `0` and equal to `(Φ p)^* γ_p 0`
near time `1`, uniformly near each parameter. If `Φ p x`, `(Φ p)⁻¹ x` and `γ_p t x` are jointly
smooth, the vertical families of the seam extensions are jointly smooth in `(p, ((s, t), x))`. -/
theorem contMDiff_seamExtensionFamily_family_of_contMDiff [IsManifold IP ∞ P]
    (h₀ : ∀ p, ∀ᶠ q in 𝓝 (p, (0 : ℝ)), γ q.1 q.2 = γ q.1 0)
    (h₁ : ∀ p, ∀ᶠ q in 𝓝 (p, (1 : ℝ)), γ q.1 q.2 = (γ q.1 0).pullback (Φ q.1))
    (hΦs : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ Φ q.1 q.2)
    (hΦs' : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ (Φ q.1).symm q.2)
    (hγ : ContMDiff ((IP.prod 𝓘(ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (P × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((γ q.1.1 q.1.2).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap
          (seamExtensionFamily (Φ q.1) (γ q.1) q.2).toLinearMap)) := by
  -- The powers `Φ p ^ k` and their inverses are jointly smooth families of diffeomorphisms
  -- with parameter `(p, t)`, so the pullbacks `(Φ p ^ k)^* γ_p t` are jointly smooth.
  have hfst : ContMDiff ((IP.prod 𝓘(ℝ)).prod I) (IP.prod I) ∞
      (fun q : (P × ℝ) × M ↦ (q.1.1, q.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  refine contMDiff_seamExtensionFamily_family_of_contMDiff_pullback h₀ h₁ fun k ↦ ?_
  refine SmoothAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff
    (h := fun r : P × ℝ ↦ Φ r.1 ^ k) (J := fun r : P × ℝ ↦ γ r.1 r.2)
    ((Diffeomorph.contMDiff_zpow_apply hΦs hΦs' k).comp hfst) ?_ hγ
  have hinv : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ (Φ q.1 ^ k).symm q.2 := by
    simpa only [zpow_neg, Diffeomorph.inv_apply] using
      Diffeomorph.contMDiff_zpow_apply hΦs hΦs' (-k)
  exact hinv.comp hfst

end Family

/-- For a smooth path `γ` of almost complex structures which is constant near time `0` and equal
to `φ^* γ 0` near time `1`, the vertical family of its seam extension is jointly smooth in
`((s, t), x)`. -/
theorem contMDiff_seamExtensionFamily (h₀ : ∀ᶠ t in 𝓝 0, γ t = γ 0)
    (h₁ : ∀ᶠ t in 𝓝 1, γ t = (γ 0).pullback φ)
    (hγ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((γ q.1).toEndomorphism q.2))) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (LinearMap.toContinuousLinearMap (seamExtensionFamily φ γ p).toLinearMap)) :=
  -- This is the case of the constant family, with parameter in `M` itself.
  (contMDiff_seamExtensionFamily_family (IP := I) (γ := fun _ : M ↦ γ)
    (fun p ↦ (continuous_snd.tendsto' (p, (0 : ℝ)) 0 rfl).eventually h₀)
    (fun p ↦ (continuous_snd.tendsto' (p, (1 : ℝ)) 1 rfl).eventually h₁)
    (hγ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))).comp
    (contMDiff_snd.prodMk contMDiff_id)

/-- If `φ` preserves the nondegenerate form `σ` and `γ` is `σ`-compatible on `[0, 1)`, the block
structure on `(ℝ / ℤ) × Y_φ` descended from the vertical family of the seam extension of `γ` is
compatible with `Ω = ds ∧ dt + σ_v`. -/
theorem compatible_suspensionAlmostComplexStructure_seamExtensionFamily [T2Space M]
    [LocallyCompactSpace M] (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hγ : ∀ t ∈ Ico (0 : ℝ) 1, σ.Compatible (γ t)) (hσn : σ.IsNondegenerate)
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (LinearMap.toContinuousLinearMap (seamExtensionFamily φ γ p).toLinearMap))) :
    (suspensionForm φ σ hσ).Compatible (suspensionAlmostComplexStructure φ hK
      seamExtensionFamily_add_fst mfderiv_symm_seamExtensionFamily) :=
  compatible_suspensionAlmostComplexStructure φ _ _ _ hσn
    (compatible_seamExtensionFamily hσ hγ hσn)

/-! ### Conjugacies -/

section Conjugacy

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {ψ : N ≃ₘ⟮I', I'⟯ N} {γ' : ℝ → SmoothAlmostComplexStructure I' N}
  (e : M ≃ₘ⟮I, I'⟯ N) (h : Semiconj e φ ψ)

include h in
/-- For a diffeomorphism `e` conjugating `φ` to `ψ` and a path `γ` which is the pullback along `e`
of a path `γ'` on `[0, 1)`, the seam extension of `γ` for `φ` is the pullback along `e` of the
seam extension of `γ'` for `ψ`. -/
theorem seamExtension_pullback (hγ : ∀ t ∈ Ico (0 : ℝ) 1, γ t = (γ' t).pullback e) (t : ℝ) :
    seamExtension φ γ t = (seamExtension ψ γ' t).pullback e := by
  have htrans : (φ ^ ⌊t⌋).trans e = e.trans (ψ ^ ⌊t⌋) :=
    Diffeomorph.ext fun x ↦ by simp [h.diffeomorph_zpow_right ⌊t⌋ x]
  rw [seamExtension_def, seamExtension_def, hγ _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    ← SmoothAlmostComplexStructure.pullback_trans, ← SmoothAlmostComplexStructure.pullback_trans,
    htrans]

include h in
/-- For a diffeomorphism `e` conjugating `φ` to `ψ` and a path `γ` which is the pullback along `e`
of a path `γ'` on `[0, 1)`, the differentials of `e` intertwine the vertical family of the seam
extension of `γ` for `φ` with that of `γ'` for `ψ`. -/
theorem mfderiv_seamExtensionFamily_of_semiconj
    (hγ : ∀ t ∈ Ico (0 : ℝ) 1, γ t = (γ' t).pullback e) (p : (ℝ × ℝ) × M)
    (v : TangentSpace I p.2) :
    mfderiv I I' e p.2 (seamExtensionFamily φ γ p v) =
      seamExtensionFamily ψ γ' (p.1, e p.2) (mfderiv I I' e p.2 v) := by
  rw [seamExtensionFamily_apply, seamExtensionFamily_apply, seamExtension_pullback e h hγ,
    SmoothAlmostComplexStructure.mfderiv_pullback_apply]

end Conjugacy

end TauCeti.SmoothMappingTorus
