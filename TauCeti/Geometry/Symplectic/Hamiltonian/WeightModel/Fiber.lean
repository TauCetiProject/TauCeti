/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Subspace
import TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-!
# Isolated slices for the fibres of a moment map in weight coordinates

In the weight coordinates `ℂⁿ` of the isotropy algebra `F` at a point of a symplectic toric manifold
or orbifold, with weights `βₖ ∈ F*`, the orbit directions are the image of a linear map
`A : E → ℂⁿ`, `dim E = n`, with kernel of dimension `dim F`. This image is isotropic and has no
coordinates of nonzero weight. This file contains the linear algebra which shows that the fibre of
the moment map through the point is locally an orbit.

Suppose that the weights span `F*`. Counting dimensions in the symplectic orthogonal `(im A)^σ`,
which contains `im A` and the coordinate space `ℂ^J` of the nonzero weights, shows that the nonzero
weights take independent values and that `(im A)^σ = im A ⊕ ℂ^J`. For a complement `Q` of `im A` in
the coordinate space of the zero weights, `S = ℂ^J ⊕ Q` is then a slice transverse to the orbit
directions which meets the fibre near `0` only in `0`.

## Main results

* `TauCeti.surjective_pi_and_orthogonal_eq`: the nonzero weights take independent values, and
  `(im A)^σ = im A + ℂ^J`.
* `TauCeti.exists_submodule_eventually_eq_zero`: the slice `ℂ^J ⊕ Q` spans `ℂⁿ` together with the
  image of `A`, and meets the fibre near `0` only in `0`.

## References

The dimension count is part of Delzant's proof that the fibres of the moment map of a symplectic
toric manifold are orbits.

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–28.
-/

public section

open Filter Function Module Set Topology

namespace TauCeti

variable {n : ℕ} {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {β : Fin n → StrongDual ℝ F}

omit [FiniteDimensional ℝ F] in
/-- If the image of `A` is isotropic for the standard symplectic form, has no coordinates of
nonzero weight, and `ker A` has dimension `dim F` with `dim E = n`, then the image of `A` and the
coordinate space `ℂ^J` of the nonzero weights span a subspace of `(im A)^σ`, with
`dim (im A + ℂ^J) + 2 dim F = dim (im A)^σ + dim ℂ^J`. In particular `dim ℂ^J ≤ 2 dim F`. -/
private theorem finrank_coordSubmodule_le (hn : finrank ℝ E = n)
    (hker : finrank ℝ (LinearMap.ker A) = finrank ℝ F)
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hωA : ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0) :
    finrank ℝ (coordSubmodule {k | β k ≠ 0}) ≤ 2 * finrank ℝ F ∧
      LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} ≤
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A) ∧
      finrank ℝ ↥(LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0}) + 2 * finrank ℝ F =
        finrank ℝ ↥((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal
          (LinearMap.range A)) + finrank ℝ (coordSubmodule {k | β k ≠ 0}) := by
  set ωs := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hWK : LinearMap.range A ≤ ωs.orthogonal (LinearMap.range A) := by
    rintro _ ⟨η, rfl⟩
    exact SymplecticForm.mem_orthogonal_iff.2 fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hωA ξ η
  have hAC (ξ : E) : A ξ ∈ coordSubmodule {k | β k ≠ 0}ᶜ :=
    mem_coordSubmodule.2 fun k hk ↦ hAβ ξ k (by simpa using hk)
  -- The orbit directions and `ℂ^J` have disjoint supports, so they pair to zero.
  have hCK : coordSubmodule {k | β k ≠ 0} ≤ ωs.orthogonal (LinearMap.range A) := by
    intro c hc
    rw [SymplecticForm.mem_orthogonal_iff]
    rintro _ ⟨ξ, rfl⟩
    exact stdSymplecticForm_eq_zero_of_mem_coordSubmodule (hAC ξ) (by rwa [compl_compl])
  have hdisj : LinearMap.range A ⊓ coordSubmodule {k | β k ≠ 0} = ⊥ :=
    eq_bot_iff.2 fun w ⟨⟨ξ, hξ⟩, hc⟩ ↦ (Submodule.mem_bot ℝ).2
      (Submodule.disjoint_def.1 (isCompl_coordSubmodule _).disjoint w hc (hξ ▸ hAC ξ))
  have h₁ := ωs.finrank_orthogonal (LinearMap.range A)
  have h₂ := Submodule.finrank_le (LinearMap.range A)
  have h₃ := LinearMap.finrank_range_add_finrank_ker A
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A)
    (coordSubmodule {k | β k ≠ 0})
  have h₅ := Submodule.finrank_mono (sup_le hWK hCK)
  rw [finrank_prod, finrank_euclideanSpace_fin] at h₁ h₂
  rw [hdisj, finrank_bot, add_zero] at h₄
  exact ⟨by omega, sup_le hWK hCK, by omega⟩

/-- **The weights at a point of a symplectic toric manifold.** Let `A : E → ℂⁿ` be a linear map,
`dim E = n`, whose image is isotropic for the standard symplectic form and has no coordinates of
nonzero weight, for weights `βₖ` which span `F*`, `dim F = dim ker A`. Then the nonzero weights take
independent values, `η ↦ (βₖ(η))_{βₖ ≠ 0}` is onto, and `(im A)^σ = im A + ℂ^J`, where `ℂ^J` is the
coordinate space of the nonzero weights. -/
theorem surjective_pi_and_orthogonal_eq (hn : finrank ℝ E = n)
    (hker : finrank ℝ (LinearMap.ker A) = finrank ℝ F)
    (hβ : ∀ η, (∀ k, β k η = 0) → η = 0)
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hωA : ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0) :
    Surjective (LinearMap.pi fun k : {k // β k ≠ 0} ↦ (β k : F →ₗ[ℝ] ℝ)) ∧
      LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} =
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A) := by
  classical
  obtain ⟨hle, hsub, hdim⟩ := finrank_coordSubmodule_le hn hker hAβ hωA
  -- The weights embed `F × F` into `ℂ^J`, so the bound is an equality.
  let P₀ : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun k ↦ (β k : F →ₗ[ℝ] ℝ)
  let P : F × F →ₗ[ℝ] coordSubmodule {k | β k ≠ 0} :=
    LinearMap.codRestrict _ (P₀.prodMap P₀) fun p ↦ mem_coordSubmodule.2 fun k hk ↦ by
      simp only [mem_ofPred_eq, not_not] at hk
      exact ⟨by simp [P₀, hk], by simp [P₀, hk]⟩
  have hP (p : F × F) (k : Fin n) :
      ((P p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).1 k = β k p.1) ∧
        ((P p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).2 k = β k p.2) := by
    simp [P, P₀]
  have hPinj : Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun p hp ↦ Prod.ext (hβ _ fun k ↦ ?_) (hβ _ fun k ↦ ?_)
    · rw [← (hP p k).1, hp]
      simp
    · rw [← (hP p k).2, hp]
      simp
  have hge := LinearMap.finrank_le_finrank_of_injective hPinj
  rw [finrank_prod, ← two_mul] at hge
  have hPsurj : Surjective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod]; omega)).1 hPinj
  refine ⟨fun t ↦ ?_, Submodule.eq_of_le_of_finrank_eq hsub (by omega)⟩
  obtain ⟨⟨η₁, η₂⟩, hη⟩ := hPsurj ⟨(WithLp.toLp 2 fun k ↦ if hk : β k = 0 then 0 else t ⟨k, hk⟩,
    0), mem_coordSubmodule.2 fun k hk ↦ by simp only [mem_ofPred_eq, not_not] at hk; simp [hk]⟩
  refine ⟨η₁, funext fun k ↦ ?_⟩
  have := congrArg (fun c : coordSubmodule {k | β k ≠ 0} ↦
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).1 k) hη
  rw [(hP _ k).1] at this
  simpa [k.property] using this

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **A slice transverse to the orbit directions.** If `(im A)^σ = im A ⊕ ℂ^J` and `im A` has no
coordinates of nonzero weight, there is a subspace `Q` supported on the zero weights such that
`ℂⁿ = im A + ℂ^J + Q`, and no nonzero vector of `Q` lies in `(im A)^σ`. -/
private theorem exists_slice
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hK : LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} =
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A)) :
    ∃ Q : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      Q ≤ coordSubmodule {k | β k ≠ 0}ᶜ ∧
      (∀ v, ∃ ξ, ∃ c ∈ coordSubmodule {k | β k ≠ 0}, ∃ q ∈ Q, v = A ξ + c + q) ∧
      ∀ q ∈ Q, (∀ ξ, stdSymplecticForm (A ξ) q = 0) → q = 0 := by
  set C := coordSubmodule {k | β k ≠ 0}ᶜ
  have hAC (ξ : E) : A ξ ∈ C := mem_coordSubmodule.2 fun k hk ↦ hAβ ξ k (by simpa using hk)
  obtain ⟨Q₀, hQ₀⟩ := Submodule.exists_isCompl ((LinearMap.range A).comap C.subtype)
  refine ⟨Q₀.map C.subtype, Submodule.map_subtype_le _ _, fun v ↦ ?_, ?_⟩
  · -- Split `v = c + w` along `ℂ^J ⊕ C`, then `w = A ξ + q` along the complement in `C`.
    obtain ⟨c, hc, w, hw, rfl⟩ := Submodule.mem_sup.1
      ((isCompl_coordSubmodule {k | β k ≠ 0}).sup_eq_top ▸ Submodule.mem_top (x := v))
    obtain ⟨a, ⟨ξ, hξ⟩, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (hQ₀.sup_eq_top ▸ Submodule.mem_top (x := (⟨w, hw⟩ : C)))
    refine ⟨ξ, c, hc, b, ⟨b, hb, rfl⟩, ?_⟩
    have := congrArg Subtype.val hab
    simp only [Submodule.coe_add] at this
    rw [show (a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = A ξ from hξ.symm] at this
    rw [← this]
    abel
  · rintro _ ⟨q, hq, rfl⟩ hqK
    -- `q ∈ (im A)^σ = im A ⊕ ℂ^J` and `q ∈ C` force `q ∈ im A`, which meets `Q₀` only in `0`.
    have hmem : (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} :=
      hK ▸ SymplecticForm.mem_orthogonal_iff.2 fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hqK ξ
    obtain ⟨_, ⟨ξ, rfl⟩, c, hc, hqc⟩ := Submodule.mem_sup.1 hmem
    have hc0 : c = 0 := Submodule.disjoint_def.1 (isCompl_coordSubmodule _).disjoint c hc
      (by rw [show c = q - A ξ by rw [← hqc]; abel]; exact C.sub_mem q.property (hAC ξ))
    rw [hc0, add_zero] at hqc
    have := hQ₀.disjoint.le_bot
      ⟨Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨ξ, hqc⟩), hq⟩
    simpa using this

/-- **An isolated slice for the fibre of a moment map in weight coordinates.** Let `A : E → ℂⁿ` be
a linear map, `dim E = n`, whose image is isotropic for the standard symplectic form and has no
coordinates of nonzero weight, for weights `βₖ` which span `F*`, `dim F = dim ker A`. Let `f` be a
map on `ℂⁿ` such that the vectors killed by `df₀` are symplectically orthogonal to the image of `A`,
as for a moment map with fundamental vector fields `A ξ` at `0`, and such that the weight model
moment map `μ_β` vanishes at the points of the fibre of `f` through `0` close to `0`. Then there is
a subspace `S`, spanning `ℂⁿ` together with the image of `A`, which meets this fibre near `0` only
in `0`. -/
theorem exists_submodule_eventually_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hn : finrank ℝ E = n) (hker : finrank ℝ (LinearMap.ker A) = finrank ℝ F)
    (hβ : ∀ η, (∀ k, β k η = 0) → η = 0)
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hωA : ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → W} (hf : DifferentiableAt ℝ f 0)
    (hfA : ∀ w, fderiv ℝ f 0 w = 0 → ∀ ξ, stdSymplecticForm (A ξ) w = 0)
    (hfβ : ∀ᶠ z in 𝓝 0, f z = f 0 → weightMomentMap β z = 0) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      (∀ v, ∃ ξ, ∃ w ∈ S, A ξ + w = v) ∧ ∀ᶠ z in 𝓝 0, z ∈ S → f z = f 0 → z = 0 := by
  obtain ⟨hsurj, hK⟩ := surjective_pi_and_orthogonal_eq hn hker hβ hAβ hωA
  obtain ⟨η₁, hη₁⟩ := hsurj fun _ ↦ 1
  obtain ⟨Q, hQC, hspan, hQK⟩ := exists_slice hAβ hK
  refine ⟨coordSubmodule {k | β k ≠ 0} ⊔ Q, fun v ↦ ?_, ?_⟩
  · obtain ⟨ξ, c, hc, q, hq, rfl⟩ := hspan v
    exact ⟨ξ, c + q, Submodule.add_mem_sup hc hq, (add_assoc _ _ _).symm⟩
  -- The derivative of `f` is injective on `Q`, so the fibre meets `Q` near `0` only in `0`.
  filter_upwards [hfβ, hf.hasFDerivAt.eventually_eq_of_sub_mem_of_apply_eq (Q := Q)
    fun q hq hDq ↦ hQK q hq (hfA q hDq)] with z hzβ hzQ hz hfz
  -- A point `c + q` of the fibre has no coordinates of nonzero weight, so `c = 0`.
  obtain ⟨c, hc, q, hq, rfl⟩ := Submodule.mem_sup.1 hz
  have hwC := mem_coordSubmodule_of_weightMomentMap_apply_eq_zero (η := η₁) (α := β)
    (fun k hk ↦ by simpa using congrFun hη₁ ⟨k, hk⟩) (by rw [hzβ hfz, zero_apply])
  have hc0 : c = 0 := Submodule.disjoint_def.1 (isCompl_coordSubmodule _).disjoint c hc
    ((Submodule.add_mem_iff_left _ (hQC hq)).1 hwC)
  exact hzQ (by simpa [hc0] using hq) hfz

end TauCeti
