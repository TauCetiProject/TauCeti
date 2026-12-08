/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.StandardWeights
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LowRank
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic

/-!
# The split-torus pair of a character of `GSpin₂`

For a hyperbolic pair `e, f` (isotropic vectors with `polar Q e f = 1`), the torus
`(c, t) ↦ c u(t)`, `u(t) = t e f + f e`, of the general spin group `GSpin(Q)`
(`CliffordAlgebra.hyperbolicPlaneTorus`) is the product of two cocharacters: the central
cocharacter `e₀∨ : c ↦ c` (`CliffordAlgebra.scalarSpecialCliffordGroup`) and `e₁∨ : t ↦ u(t)`,
whose vector action is the torus `diag(t, t⁻¹)` of the pair. On a hyperbolic plane over a field
this torus is all of `GSpin₂ ≅ 𝔾ₘ × 𝔾ₘ`
(`CliffordAlgebra.hyperbolicPlaneSpecialCliffordGroupEquiv`), so a character `π` of `GSpin₂` is
determined by the two characters `σ = π ∘ e₁∨` and `χ_π = π ∘ e₀∨` of the units:
`π (e₀∨(x) e₁∨(y)) = χ_π(x) σ(y)`. The character `χ_π` is the restriction of `π` along the central
cocharacter.

The *split-torus pair* of `π` is the unordered pair `{σ, σ⁻¹ χ_π}`. These are the characters
`π ∘ λ` for `λ` running over the weights `ε₁` and `ε₀ - ε₁` of the standard representation of the
dual group `GSO₂` (`TauCeti.gsoStandardWeights 1`), read as cocharacters of the torus: under the
correspondence for split tori they are the eigencharacters of the standard transfer of `π` to
`GL₂`. Their product is `χ_π`, the determinant rule `χ_π ^ n` for the standard transfer of
`GSpin_{2n}` at `n = 1`. Swapping `e` and `f` replaces
`σ` by `σ⁻¹ χ_π`; the pair, being unordered, does not depend on any choice: over a field, every
hyperbolic pair of the plane gives the same pair.

## Main definitions

* `CliffordAlgebra.hyperbolicPlaneCocharacter`: the cocharacter `t ↦ t ^ m u(t ^ y 0)` of the
  torus of a hyperbolic plane attached to `(y, m) ∈ ℤε₁ ⊕ ℤε₀`.
* `CliffordAlgebra.specialCliffordGroupSplitTorusPair`: the pair `{σ, σ⁻¹ χ_π}` of a character `π`
  of `GSpin(Q)`.

## Main results

* `CliffordAlgebra.apply_hyperbolicPlaneTorus`: `π (c u(t)) = χ_π(c) σ(t)`.
* `CliffordAlgebra.prod_specialCliffordGroupSplitTorusPair`: the product of the pair is `χ_π`.
* `CliffordAlgebra.specialCliffordGroupSplitTorusPair_eq_map_gsoStandardWeights`: the pair consists
  of the characters `π ∘ λ` for the standard weights `λ` of `GSO₂`.
* `CliffordAlgebra.specialCliffordGroupSplitTorusPair_swap`,
  `CliffordAlgebra.specialCliffordGroupSplitTorusPair_smul`: the pair does not change when the
  hyperbolic pair is swapped or rescaled.
* `CliffordAlgebra.specialCliffordGroupSplitTorusPair_eq_of_finrank_eq_two`: on a hyperbolic plane
  over a field, the pair does not depend on the hyperbolic pair.

## References

* Y. Cai, S. Friedberg, E. Kaplan, *Doubling constructions: local and global theory, with an
  application to global functoriality for non-generic cuspidal representations*, Ann. of Math.,
  §1, pp. 6–7, and §3.2.
* M. Asgari, *Local L-functions for split spinor groups*, Canad. J. Math. 54 (2002), §2.
-/

public section

open QuadraticMap

namespace CliffordAlgebra

variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  {e f : M}

/-- **On the torus of a hyperbolic plane, a homomorphism from `GSpin(Q)`** is the product of its
restrictions along the central cocharacter `c ↦ c` and the cocharacter `t ↦ u(t) = t e f + f e`:
`π (c u(t)) = π(c) π(u(t))`. -/
theorem apply_hyperbolicPlaneTorus [Monoid G] (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
    (π : specialCliffordGroup Q →* G) (x : Rˣ × Rˣ) :
    π (hyperbolicPlaneTorus Q he hf hef x) =
      π.comp (scalarSpecialCliffordGroup Q) x.1 *
        π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)) x.2 := by
  rw [← hyperbolicPlaneTorus_comp_inl he hf hef, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ← map_mul, MonoidHom.inl_apply,
    MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul]

/-! ### Cocharacters of the torus of a hyperbolic plane -/

variable (Q) in
/-- The cocharacter of the torus of a hyperbolic plane attached to `(y, m) ∈ (Fin 1 → ℤ) × ℤ`,
the cocharacter lattice `ℤε₁ ⊕ ℤε₀` in which `TauCeti.gsoStandardWeights 1` lives:
`t ↦ t ^ m u(t ^ y 0)`, where `u(t) = t e f + f e`. The cocharacter `ε₀` is the central
cocharacter `t ↦ t`, and `ε₁` is `t ↦ u(t)`. -/
noncomputable def hyperbolicPlaneCocharacter (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (w : (Fin 1 → ℤ) × ℤ) : Rˣ →* specialCliffordGroup Q :=
  (hyperbolicPlaneTorus Q he hf hef).comp ((zpowGroupHom w.2).prod (zpowGroupHom (w.1 0)))

/-- The cocharacter attached to `(y, m)` is `t ↦ t ^ m u(t ^ y 0)`. -/
@[simp]
theorem hyperbolicPlaneCocharacter_apply (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
    (w : (Fin 1 → ℤ) × ℤ) (t : Rˣ) :
    hyperbolicPlaneCocharacter Q he hf hef w t =
      hyperbolicPlaneTorus Q he hf hef (t ^ w.2, t ^ w.1 0) :=
  (rfl)

/-! ### The split-torus pair -/

variable [CommGroup G]

/-- **The split-torus pair of a character of `GSpin₂`.** For a hyperbolic pair `e, f` and a
character `π` of `GSpin(Q)`, write `σ = π ∘ e₁∨` for its restriction along `t ↦ u(t)`, where
`u(t) = t e f + f e`, and `χ_π = π ∘ e₀∨` for its restriction along the central cocharacter
`c ↦ c`. The split-torus pair of `π` is the unordered pair `{σ, σ⁻¹ χ_π}` of characters of the
units. -/
noncomputable def specialCliffordGroupSplitTorusPair (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) : Multiset (Rˣ →* G) :=
  {π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)),
    (π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)))⁻¹ *
      π.comp (scalarSpecialCliffordGroup Q)}

/-- The split-torus pair of `π` is `{σ, σ⁻¹ χ_π}`. -/
theorem specialCliffordGroupSplitTorusPair_def (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he hf hef π =
      {π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)),
        (π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)))⁻¹ *
          π.comp (scalarSpecialCliffordGroup Q)} :=
  (rfl)

/-- **The product of the split-torus pair of a character of `GSpin₂` is its restriction along the
central cocharacter**: `σ · σ⁻¹ χ_π = χ_π`. -/
@[simp]
theorem prod_specialCliffordGroupSplitTorusPair (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) :
    (specialCliffordGroupSplitTorusPair he hf hef π).prod =
      π.comp (scalarSpecialCliffordGroup Q) := by
  rw [specialCliffordGroupSplitTorusPair_def, Multiset.prod_pair, mul_inv_cancel_left]

/-- **The split-torus pair is the standard transfer**: it consists of the characters `π ∘ λ`, for
`λ` running over the weights `ε₁` and `ε₀ - ε₁` of the standard representation of the dual group
`GSO₂`, read as cocharacters of the torus of the hyperbolic plane. -/
theorem specialCliffordGroupSplitTorusPair_eq_map_gsoStandardWeights (he : Q e = 0)
    (hf : Q f = 0) (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he hf hef π =
      (TauCeti.gsoStandardWeights 1).val.map
        (fun w => π.comp (hyperbolicPlaneCocharacter Q he hf hef w)) := by
  symm
  have hw : TauCeti.gsoStandardWeights 1 = {(Pi.single 0 1, 0), (-Pi.single 0 1, 1)} := by
    ext x
    simp [TauCeti.mem_gsoStandardWeights, Fin.exists_fin_one]
  have hne : ((Pi.single 0 1, 0) : (Fin 1 → ℤ) × ℤ) ∉ ({(-Pi.single 0 1, 1)} : Finset _) := by
    simp
  rw [hw, Finset.insert_val_of_notMem hne, Finset.singleton_val, Multiset.map_cons,
    Multiset.map_singleton, specialCliffordGroupSplitTorusPair_def, Multiset.insert_eq_cons]
  congr 2 <;> ext t
  · simp
  · rw [MonoidHom.comp_apply, hyperbolicPlaneCocharacter_apply,
      apply_hyperbolicPlaneTorus he hf hef π, MonoidHom.mul_apply, MonoidHom.inv_apply]
    simp only [Pi.neg_apply, Pi.single_eq_same, zpow_one, zpow_neg, map_inv]
    exact mul_comm _ _

/-- **The split-torus pair does not depend on the order of the hyperbolic pair**: swapping `e`
and `f` replaces `σ` by `σ⁻¹ χ_π`, which exchanges the two characters of the pair. -/
theorem specialCliffordGroupSplitTorusPair_swap (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (hfe : polar Q f e = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair hf he hfe π =
      specialCliffordGroupSplitTorusPair he hf hef π := by
  have h : π.comp ((hyperbolicPlaneTorus Q hf he hfe).comp (MonoidHom.inr Rˣ Rˣ)) =
      (π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)))⁻¹ *
        π.comp (scalarSpecialCliffordGroup Q) :=
    MonoidHom.ext fun t => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inr_apply,
        hyperbolicPlaneTorus_swap he hf hef hfe, apply_hyperbolicPlaneTorus he hf hef]
      simp only [one_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply]
      exact mul_comm _ _
  rw [specialCliffordGroupSplitTorusPair_def, specialCliffordGroupSplitTorusPair_def, h,
    mul_inv_rev, inv_inv, inv_mul_cancel_comm, Multiset.pair_comm]

/-- The split-torus pair does not change when the hyperbolic pair `e, f` is rescaled to
`a e, a⁻¹ f`. -/
theorem specialCliffordGroupSplitTorusPair_smul (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (a : Rˣ) (he' : Q ((a : R) • e) = 0)
    (hf' : Q (((a⁻¹ : Rˣ) : R) • f) = 0) (hef' : polar Q ((a : R) • e) (((a⁻¹ : Rˣ) : R) • f) = 1)
    (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he' hf' hef' π =
      specialCliffordGroupSplitTorusPair he hf hef π := by
  rw [specialCliffordGroupSplitTorusPair_def, specialCliffordGroupSplitTorusPair_def,
    hyperbolicPlaneTorus_smul he hf hef a he' hf' hef']

/-- **The split-torus pair of a character of `GSpin₂` is intrinsic**: on a hyperbolic plane over
a field, in every characteristic, any two hyperbolic pairs give the same pair. -/
theorem specialCliffordGroupSplitTorusPair_eq_of_finrank_eq_two {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hV : Module.finrank K V = 2)
    {e f e' f' : V} (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1) (he' : Q e' = 0)
    (hf' : Q f' = 0) (hef' : polar Q e' f' = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he' hf' hef' π =
      specialCliffordGroupSplitTorusPair he hf hef π := by
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    QuadraticForm.exists_eq_smul_of_polar_eq_one hV he hf hef he' hf' hef'
  · exact specialCliffordGroupSplitTorusPair_smul he hf hef a he' hf' hef' π
  · rw [specialCliffordGroupSplitTorusPair_smul hf he (by rwa [polar_comm]) a he' hf' hef' π,
      specialCliffordGroupSplitTorusPair_swap he hf hef]

end CliffordAlgebra
