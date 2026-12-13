/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Amenable.Diagonal
public import TauCeti.Analysis.Normed.Module.Unitization.Bimodule

/-!
# Amenability of the unitization

A normed algebra `A` is amenable if and only if its ℓ¹ unitization
`A⁺ = WithLp 1 (Unitization 𝕜 A)` is amenable (Runde, §2.3). Neither direction needs
`A` to have a bounded approximate identity.

**From `A⁺` to `A`.** A Banach `A`-bimodule `E` becomes a unital Banach `A⁺`-bimodule by letting
`(λ, a)` act as `λ • id + a` on both sides (`ContinuousLinearMap.unitizationActionL`), and a bounded
derivation `D : A → E*` extends to the bounded derivation `(λ, a) ↦ D a` of `A⁺`
(`ContinuousLinearMap.comp_unitizationSndL_mul`). If this extension is inner, implemented by `φ`,
then so is `D`.

**From `A` to `A⁺`.** Let `D : A⁺ → E*` be a bounded derivation into the dual of an arbitrary
Banach `A⁺`-bimodule `E`, on which the unit of `A⁺` need not act as the identity. Restricting the
actions and `D` to `A` gives a bounded derivation of `A`, so if `A` is amenable there is `φ ∈ E*`
with `D a = a · φ - φ · a` for every `a ∈ A`. The difference `ψ = D 1 - (1 · φ - φ · 1)` then
satisfies `ψ = 1 · ψ + ψ · 1` and `a · ψ = ψ · a = 0` for every `a ∈ A`, and `D` is implemented
by `φ + 1 · ψ - ψ · 1`.

The test bimodules in `TauCeti.IsAmenable` live in the universe of the algebra, so the equivalence
`TauCeti.isAmenable_unitization_iff` is stated for `𝕜` and `A` in one universe. For Banach
algebras over `ℝ` or `ℂ`, universe-polymorphic innerness
(`TauCeti.IsAmenable.exists_eq_dualAction_sub_dualAction'`) removes this restriction
(`TauCeti.isAmenable_unitization_iff'`).

## Main results

* `TauCeti.IsAmenable.unitization`: the unitization of an amenable normed algebra is amenable.
* `TauCeti.IsAmenable.of_unitization`: a normed algebra with amenable unitization is amenable.
* `TauCeti.isAmenable_unitization_iff`: `A⁺` is amenable if and only if `A` is.
* `TauCeti.IsAmenable.unitization'`, `TauCeti.IsAmenable.of_unitization'` and
  `TauCeti.isAmenable_unitization_iff'`: the same for Banach algebras over `ℝ` or `ℂ` in arbitrary
  universes.

## References

* V. Runde, *Lectures on Amenability*, Springer, 2002, §2.3.
* B. E. Johnson, *Cohomology in Banach algebras*, Mem. Amer. Math. Soc. 127 (1972).
-/

public section

noncomputable section

universe u

open ContinuousLinearMap Unitization WithLp

namespace TauCeti

section Transfer

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If every bounded derivation of `A` into `E*` is inner, then so is every bounded derivation of
the unitization `A⁺` into `E*`, for any bounded `A⁺`-bimodule structure on `E`. -/
private theorem exists_eq_dualAction_sub_dualAction_of_unitizationInrL
    {L R : WithLp 1 (Unitization 𝕜 A) →L[𝕜] E →L[𝕜] E}
    (hL : ∀ u v x, L (u * v) x = L u (L v x)) (hR : ∀ u v x, R (u * v) x = R v (R u x))
    (hLR : ∀ u v x, L u (R v x) = R v (L u x))
    (D : WithLp 1 (Unitization 𝕜 A) →L[𝕜] StrongDual 𝕜 E)
    (hD : ∀ u v, D (u * v) = dualAction R u (D v) + dualAction L v (D u))
    (hA : ∀ L' R' : A →L[𝕜] E →L[𝕜] E, (∀ a b x, L' (a * b) x = L' a (L' b x)) →
      (∀ a b x, R' (a * b) x = R' b (R' a x)) → (∀ a b x, L' a (R' b x) = R' b (L' a x)) →
      ∀ D' : A →L[𝕜] StrongDual 𝕜 E,
        (∀ a b, D' (a * b) = dualAction R' a (D' b) + dualAction L' b (D' a)) →
          ∃ φ : StrongDual 𝕜 E, ∀ a, D' a = dualAction R' a φ - dualAction L' a φ) :
    ∃ χ : StrongDual 𝕜 E, ∀ u, D u = dualAction R u χ - dualAction L u χ := by
  set ι := unitizationInrL 𝕜 A
  have hι : ∀ a b, ι (a * b) = ι a * ι b := unitizationInrL_mul 𝕜 A
  -- Restrict the actions and the derivation to `A`, and use the hypothesis there.
  obtain ⟨φ, hφ⟩ := hA (L ∘L ι) (R ∘L ι) (fun a b x ↦ by simp [hι, hL])
    (fun a b x ↦ by simp [hι, hR]) (fun a b x ↦ by simp [hLR]) (D ∘L ι)
    (fun a b ↦ by simpa [dualAction_apply, hι] using hD (ι a) (ι b))
  replace hφ : ∀ a, D (ι a) = dualAction R (ι a) φ - dualAction L (ι a) φ := fun a ↦ by
    simpa [dualAction_apply] using hφ a
  -- Normal forms for iterated dual actions: repeated actions merge into products, and the dual
  -- right action `dualAction L` is applied last.
  have hRR : ∀ u v ψ, dualAction R u (dualAction R v ψ) = dualAction R (u * v) ψ :=
    fun u v ψ ↦ (dualAction_mul_apply_of_right hR u v ψ).symm
  have hLL : ∀ u v ψ, dualAction L u (dualAction L v ψ) = dualAction L (v * u) ψ :=
    fun u v ψ ↦ (dualAction_mul_apply_of_left hL v u ψ).symm
  have hRL : ∀ u v ψ, dualAction R u (dualAction L v ψ) = dualAction L v (dualAction R u ψ) :=
    dualAction_apply_dualAction_apply_comm hLR
  -- The defect `ψ` of `φ` at the unit.
  set ψ := D 1 - (dualAction R 1 φ - dualAction L 1 φ) with hψ_def
  have hψ : ψ = dualAction R 1 ψ + dualAction L 1 ψ := by
    have h := hD 1 1
    rw [mul_one] at h
    simp only [hψ_def, map_sub, hRR, hLL, hRL, mul_one]
    conv_lhs => rw [h]
    abel
  have hRψ : ∀ a, dualAction R (ι a) ψ = 0 := fun a ↦ by
    have h := hD (ι a) 1
    rw [mul_one, hφ, map_sub, hLL, mul_one] at h
    simp only [hψ_def, map_sub, hRR, hRL, mul_one]
    linear_combination (norm := module) -h
  have hLψ : ∀ a, dualAction L (ι a) ψ = 0 := fun a ↦ by
    have h := hD 1 (ι a)
    rw [one_mul, hφ] at h
    simp only [map_sub, hRR, hRL, one_mul] at h
    simp only [hψ_def, map_sub, hLL, one_mul]
    linear_combination (norm := module) -h
  have hLRψ : dualAction L 1 (dualAction R 1 ψ) = 0 := by
    have h := congrArg (dualAction R 1) hψ
    rw [map_add, hRR, hRL, mul_one] at h
    exact left_eq_add.mp h
  have hLRψ' : ∀ a, dualAction L (ι a) (dualAction R 1 ψ) = 0 := fun a ↦ by
    rw [← hRL, hLψ, map_zero]
  -- `D` is implemented by `φ + 1 · ψ - ψ · 1`.
  refine ⟨φ + (dualAction R 1 ψ - dualAction L 1 ψ), fun u ↦ ?_⟩
  have hD1 : D 1 = dualAction R 1 ψ + dualAction L 1 ψ + (dualAction R 1 φ - dualAction L 1 φ) := by
    rw [← hψ, hψ_def, sub_add_cancel]
  obtain ⟨c, a, rfl⟩ : ∃ (c : 𝕜) (a : A), u = c • 1 + ι a :=
    ⟨_, _, by rw [unitizationInrL_apply]; exact unitization_eq_fst_smul_one_add_inr u⟩
  simp only [add_apply, smul_apply, map_add, map_smul, map_sub, hφ, hRR, hLL, hRL, mul_one,
    one_mul, hRψ, hLψ, hLRψ, hLRψ', map_zero, hD1]
  module

/-- If every bounded derivation of the unitization `A⁺` into `E*` is inner for the unitized
actions, then every bounded derivation of `A` into `E*` is inner. -/
private theorem exists_eq_dualAction_sub_dualAction_of_unitizationActionL
    {L R : A →L[𝕜] E →L[𝕜] E}
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hR : ∀ a b x, R (a * b) x = R b (R a x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (D : A →L[𝕜] StrongDual 𝕜 E)
    (hD : ∀ a b, D (a * b) = dualAction R a (D b) + dualAction L b (D a))
    (hA : ∀ L' R' : WithLp 1 (Unitization 𝕜 A) →L[𝕜] E →L[𝕜] E,
      (∀ u v x, L' (u * v) x = L' u (L' v x)) → (∀ u v x, R' (u * v) x = R' v (R' u x)) →
      (∀ u v x, L' u (R' v x) = R' v (L' u x)) →
      ∀ D' : WithLp 1 (Unitization 𝕜 A) →L[𝕜] StrongDual 𝕜 E,
        (∀ u v, D' (u * v) = dualAction R' u (D' v) + dualAction L' v (D' u)) →
          ∃ φ : StrongDual 𝕜 E, ∀ u, D' u = dualAction R' u φ - dualAction L' u φ) :
    ∃ φ : StrongDual 𝕜 E, ∀ a, D a = dualAction R a φ - dualAction L a φ := by
  have hdual : ∀ (M : A →L[𝕜] E →L[𝕜] E) (a : A),
      dualAction M.unitizationActionL (toLp 1 (a : Unitization 𝕜 A)) = dualAction M a :=
    fun M a ↦ by simp only [dualAction_apply, unitizationActionL_toLp_inr]
  have hone : ∀ (M : A →L[𝕜] E →L[𝕜] E) (ψ : StrongDual 𝕜 E),
      dualAction M.unitizationActionL 1 ψ = ψ :=
    fun M ψ ↦ by ext; simp
  obtain ⟨φ, hφ⟩ := hA L.unitizationActionL R.unitizationActionL
    ((unitizationActionL_mul_iff L).2 hL) ((unitizationActionL_mul_rev_iff R).2 hR)
    ((unitizationActionL_comm_iff L R).2 hLR) (D ∘L unitizationSndL 𝕜 A)
    (comp_unitizationSndL_mul D _ _ (hone R) (hone L) fun a b ↦ by rw [hdual, hdual, hD])
  exact ⟨φ, fun a ↦ by simpa [hdual] using hφ (toLp 1 (a : Unitization 𝕜 A))⟩

end Transfer

section SameUniverse

variable {𝕜 A : Type u} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- **Amenability of the unitization.** The ℓ¹ unitization of an amenable normed algebra is
amenable. Here `𝕜` and `A` live in one universe; see `TauCeti.IsAmenable.unitization'` for Banach
algebras over `ℝ` or `ℂ` in arbitrary universes. -/
theorem IsAmenable.unitization (h : IsAmenable 𝕜 A) :
    IsAmenable 𝕜 (WithLp 1 (Unitization 𝕜 A)) :=
  isAmenable_def.2 fun _ _ _ _ _ _ hL hR hLR D hD ↦
    exists_eq_dualAction_sub_dualAction_of_unitizationInrL hL hR hLR D hD
      fun _ _ hL' hR' hLR' D' hD' ↦ h.exists_eq_dualAction_sub_dualAction hL' hR' hLR' D' hD'

/-- A normed algebra whose ℓ¹ unitization is amenable is itself amenable. Here `𝕜` and `A` live in
one universe; see `TauCeti.IsAmenable.of_unitization'` for Banach algebras over `ℝ` or `ℂ` in
arbitrary universes. -/
theorem IsAmenable.of_unitization (h : IsAmenable 𝕜 (WithLp 1 (Unitization 𝕜 A))) :
    IsAmenable 𝕜 A :=
  isAmenable_def.2 fun _ _ _ _ _ _ hL hR hLR D hD ↦
    exists_eq_dualAction_sub_dualAction_of_unitizationActionL hL hR hLR D hD
      fun _ _ hL' hR' hLR' D' hD' ↦ h.exists_eq_dualAction_sub_dualAction hL' hR' hLR' D' hD'

/-- **Amenability of the unitization.** A normed algebra is amenable if and only if its ℓ¹
unitization is amenable. -/
theorem isAmenable_unitization_iff :
    IsAmenable 𝕜 (WithLp 1 (Unitization 𝕜 A)) ↔ IsAmenable 𝕜 A :=
  ⟨IsAmenable.of_unitization, IsAmenable.unitization⟩

end SameUniverse

section RCLike

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]

/-- **Amenability of the unitization**, for a Banach algebra over `ℝ` or `ℂ` in an arbitrary
universe: the ℓ¹ unitization of an amenable Banach algebra is amenable. -/
theorem IsAmenable.unitization' (h : IsAmenable 𝕜 A) :
    IsAmenable 𝕜 (WithLp 1 (Unitization 𝕜 A)) :=
  isAmenable_def.2 fun _ _ _ _ _ _ hL hR hLR D hD ↦
    exists_eq_dualAction_sub_dualAction_of_unitizationInrL hL hR hLR D hD
      fun _ _ hL' hR' hLR' D' hD' ↦ h.exists_eq_dualAction_sub_dualAction' hL' hR' hLR' D' hD'

/-- A Banach algebra over `ℝ` or `ℂ`, in an arbitrary universe, whose ℓ¹ unitization is amenable
is itself amenable. -/
theorem IsAmenable.of_unitization' (h : IsAmenable 𝕜 (WithLp 1 (Unitization 𝕜 A))) :
    IsAmenable 𝕜 A :=
  isAmenable_def.2 fun _ _ _ _ _ _ hL hR hLR D hD ↦
    exists_eq_dualAction_sub_dualAction_of_unitizationActionL hL hR hLR D hD
      fun _ _ hL' hR' hLR' D' hD' ↦ h.exists_eq_dualAction_sub_dualAction' hL' hR' hLR' D' hD'

/-- **Amenability of the unitization**, for a Banach algebra over `ℝ` or `ℂ` in an arbitrary
universe: it is amenable if and only if its ℓ¹ unitization is amenable. -/
theorem isAmenable_unitization_iff' :
    IsAmenable 𝕜 (WithLp 1 (Unitization 𝕜 A)) ↔ IsAmenable 𝕜 A :=
  ⟨IsAmenable.of_unitization', IsAmenable.unitization'⟩

end RCLike

end TauCeti
