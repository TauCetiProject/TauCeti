/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HopfLink
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# The maps between the generalized Floer complexes of the Hopf link on homology

For the genus-zero diagram `H` of the Hopf link and its Alexander multigrading
(`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading`), the homology of each generalized Floer
complex `A⁻(H, s)` is a single tower `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)`
(`TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`). This file computes the maps
induced on these towers by the maps between the complexes in
`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`: the inclusions, the vertical maps and the
horizontal maps, from which Manolescu and Ozsváth build the edge maps of the surgery hypercube of a
link. The declarations below are in the namespace `TauCeti.HeegaardRegionSystem`.

Each of these maps is multiplication by a power of `U = U₀ = U₁`, read off from the function

`φ(s) = max(-s₀, 0) + max(-s₁, 0) + [s₀ ≤ 0 ∧ s₁ ≤ 0]`

(`hopfLinkTowerExponent`), where `[P]` is `1` when `P` holds and `0` otherwise. With
`a_{s,q}(x) = max(A_q(x) - s_q, 0)` and `b_{s,q}(x) = max(s_q - A_q(x), 0)`:

* for `s ≤ s'`, the inclusion `A⁻(H, s) → A⁻(H, s')`, `x ↦ U^{a_s(x) - a_{s'}(x)} x`, induces
  multiplication by `U^{φ(s) - φ(s')}`
  (`hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion`);
* the vertical map `x ↦ U^{a_s(x)} x`, from `A⁻(H, s)` to `A⁻(H, (1, 1))`, which is the minus
  complex of the diagram pointed at the `w`'s, induces multiplication by `U^{φ(s)}`
  (`hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap`);
* for `s' ≤ s`, the descending inclusion `A⁻(H, s) → A⁻(H, s')`, `x ↦ U^{b_s(x) - b_{s'}(x)} x`,
  induces multiplication by `U^{φ(1 - s) - φ(1 - s')}`
  (`hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion_neg`);
* the horizontal map `x ↦ U^{b_s(x)} x`, from `A⁻(H, s)` to `A⁻(H, (0, 0))`, which is the minus
  complex of the diagram pointed at the `z`'s, induces multiplication by `U^{φ(1 - s)}`
  (`hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap_neg`).

The function `φ` is antitone, vanishes at `(1, 1)`, and satisfies `φ(s) - φ(1 - s) = 1 - s₀ - s₁`
(`hopfLinkTowerExponent_sub_hopfLinkTowerExponent_one_sub`). So the exponents of the vertical and
horizontal maps of `A⁻(H, s)` differ by `1 - s₀ - s₁`, which is minus the sum of the coordinates
of `s` in the symmetric normalization `s - (1/2, 1/2)` of the Alexander multigrading.

Since `U₀ - U₁` is prime, the tower has no `U`-torsion, so all these maps are injective on homology
(`injective_homologyMap_linkSurgeryInclusion_hopfLink` and its companions). The inclusion for
`s ≤ s'` is an isomorphism on homology exactly when `φ(s) = φ(s')`
(`bijective_homologyMap_linkSurgeryInclusion_hopfLink_iff`). The vertical map is one exactly when
`s₀, s₁ ≥ 0` and `s ≠ (0, 0)` (`bijective_homologyMap_linkSurgeryVerticalMap_hopfLink_iff`), and
the horizontal map exactly when `s₀, s₁ ≤ 1` and `s ≠ (1, 1)`
(`bijective_homologyMap_linkSurgeryVerticalMap_neg_hopfLink_iff`).

As in `TauCeti.LowDimTopology.Heegaard.HopfLink`, the differentials count domains rather than
holomorphic disks, and the complexes are the polynomial ones.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent`: the exponent `φ(s)`.

## Main results

* `TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion`
  and its companions for the vertical, descending and horizontal maps: the maps on homology.
* `TauCeti.HeegaardRegionSystem.injective_homologyMap_linkSurgeryInclusion_hopfLink`,
  `TauCeti.HeegaardRegionSystem.bijective_homologyMap_linkSurgeryInclusion_hopfLink_iff` and
  their companions: injectivity, and when each map is an isomorphism on homology.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §4 (the complexes `A⁻(H, s)` and their
  inclusion maps).
-/

public section

noncomputable section

namespace TauCeti

namespace HeegaardRegionSystem

open MvPolynomial

/-! ### The exponent -/

/-- The exponent `φ(s) = max(-s₀, 0) + max(-s₁, 0) + [s₀ ≤ 0 ∧ s₁ ≤ 0]` of the power of `U` by which
the vertical map of the generalized Floer complex `A⁻(H, s)` of the Hopf link acts on its homology
tower (`hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap`). -/
def hopfLinkTowerExponent (s : Fin 2 → ℤ) : ℕ :=
  (-s 0).toNat + (-s 1).toNat + if s 0 ≤ 0 ∧ s 1 ≤ 0 then 1 else 0

theorem hopfLinkTowerExponent_def (s : Fin 2 → ℤ) :
    hopfLinkTowerExponent s = (-s 0).toNat + (-s 1).toNat + if s 0 ≤ 0 ∧ s 1 ≤ 0 then 1 else 0 :=
  (rfl)

/-- `φ` is antitone. -/
theorem hopfLinkTowerExponent_antitone : Antitone hopfLinkTowerExponent := fun s s' h => by
  have h0 : s 0 ≤ s' 0 := h 0
  have h1 : s 1 ≤ s' 1 := h 1
  simp only [hopfLinkTowerExponent_def]
  split_ifs <;> omega

/-- `φ(1, 1) = 0`: the vertical map of `A⁻(H, (1, 1))` is the identity. -/
@[simp]
theorem hopfLinkTowerExponent_one : hopfLinkTowerExponent 1 = 0 := by
  simp [hopfLinkTowerExponent_def]

/-- **The symmetry of `φ`**: `φ(s) - φ(1 - s) = 1 - s₀ - s₁`. -/
theorem hopfLinkTowerExponent_sub_hopfLinkTowerExponent_one_sub (s : Fin 2 → ℤ) :
    (hopfLinkTowerExponent s : ℤ) - hopfLinkTowerExponent (1 - s) = 1 - s 0 - s 1 := by
  simp only [hopfLinkTowerExponent_def, Pi.sub_apply, Pi.one_apply]
  split_ifs <;> omega

/-! ### Monomials in the tower -/

/-- In `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` a polynomial has the class of the polynomial obtained by renaming
`U₁` to `U₀`. -/
private theorem mk_rename_zero (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (Submodule.Quotient.mk (rename (fun _ => (0 : Fin 2)) p) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk p := by
  -- The difference vanishes after renaming both variables to `U₁`.
  have h : Function.update id (0 : Fin 2) 1 = fun _ => 1 := by
    funext k
    fin_cases k <;> rfl
  rw [Submodule.Quotient.eq, Ideal.mem_span_singleton, X_sub_X_dvd_iff, h, map_sub, rename_rename,
    sub_eq_zero]
  rfl

/-- `U_q^{[P]}`, the factor of the class map of the homology of `A⁻(H, s)`, as a power. -/
private theorem ite_X_eq_X_pow (q : Fin 2) (P : Prop) [Decidable P] :
    (if P then X q else 1 : MvPolynomial (Fin 2) (ZMod 2)) = X q ^ (if P then 1 else 0) := by
  split_ifs <;> simp

/-- The class map of the homology of `A⁻(H, s')` at the image of a cycle under a map multiplying
`x₀` and `x₂` by `M₀` and `M₂`, whose products with the factors `u_{s'}` and `v_{s'}` have the
classes of `U^N u_s` and `U^N v_s`, is `U^N` times the class map of the homology of `A⁻(H, s)`. -/
private theorem mk_sub_eq_X_pow_smul_mk_sub {s s' : Fin 2 → ℤ} {N : ℕ}
    {M₀ M₂ c₀ c₂ : MvPolynomial (Fin 2) (ZMod 2)}
    (h₀ : (Submodule.Quotient.mk ((if 1 ≤ s' 0 ∧ s' 1 ≤ 0 then X 0 else 1) * M₀) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk (X 0 ^ N * (if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1)))
    (h₂ : (Submodule.Quotient.mk ((if s' 0 ≤ 0 ∧ 1 ≤ s' 1 then X 1 else 1) * M₂) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk (X 0 ^ N * (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1))) :
    (Submodule.Quotient.mk ((if 1 ≤ s' 0 ∧ s' 1 ≤ 0 then X 0 else 1) * (c₀ * M₀) -
        (if s' 0 ≤ 0 ∧ 1 ≤ s' 1 then X 1 else 1) * (c₂ * M₂)) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) •
        Submodule.Quotient.mk ((if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1) * c₀ -
          (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1) * c₂) := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
  simp only [Ideal.Quotient.mk_eq_mk, map_mul, map_sub] at h₀ h₂ ⊢
  linear_combination Ideal.Quotient.mk _ c₀ * h₀ - Ideal.Quotient.mk _ c₂ * h₂

/-- The monomials of an ascending inclusion `A⁻(H, s) → A⁻(H, s')` at `x₀` and `x₂`, times the
factors `u_{s'}` and `v_{s'}` of the class map, have the classes of `U^{φ(s) - φ(s')} u_s` and
`U^{φ(s) - φ(s')} v_s`. Besides `s ≤ s'`, this holds for `s' = (1, 1)`, where the inclusion is the
vertical map. -/
private theorem mk_ite_mul_linkSurgeryInclusionShift {s s' : Fin 2 → ℤ} (h : s ≤ s' ∨ s' = 1) :
    (Submodule.Quotient.mk ((if 1 ≤ s' 0 ∧ s' 1 ≤ 0 then X 0 else 1) *
        (hopfLink ![0, 1, 2, 3]).linkSurgeryInclusionShift hopfLinkAlexanderGrading s s'
          (hopfLinkGenerator _ 0)) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk (X 0 ^ (hopfLinkTowerExponent s - hopfLinkTowerExponent s') *
        (if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1)) ∧
    (Submodule.Quotient.mk ((if s' 0 ≤ 0 ∧ 1 ≤ s' 1 then X 1 else 1) *
        (hopfLink ![0, 1, 2, 3]).linkSurgeryInclusionShift hopfLinkAlexanderGrading s s'
          (hopfLinkGenerator _ 2)) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk (X 0 ^ (hopfLinkTowerExponent s - hopfLinkTowerExponent s') *
        (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1)) := by
  -- Both sides are monomials, whose classes agree when their total degrees do.
  have hφ : hopfLinkTowerExponent s' ≤ hopfLinkTowerExponent s := by
    rcases h with h | rfl
    · exact hopfLinkTowerExponent_antitone h
    · simp
  have hs : (s 0 ≤ s' 0 ∧ s 1 ≤ s' 1) ∨ (s' 0 = 1 ∧ s' 1 = 1) :=
    h.imp (fun h => ⟨h 0, h 1⟩) fun h => by simp [h]
  refine ⟨?_, ?_⟩ <;>
  · rw [← mk_rename_zero, ← mk_rename_zero (X 0 ^ _ * _)]
    congr 1
    simp only [linkSurgeryInclusionShift_def, Fin.prod_univ_two,
      hopfLinkAlexanderGrading_hopfLinkGenerator, ite_X_eq_X_pow, map_mul, map_pow, rename_X,
      ← pow_add]
    congr 1
    simp only [hopfLinkTowerExponent_def] at hφ ⊢
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega

/-- The monomials of a descending inclusion `A⁻(H, s) → A⁻(H, s')` at `x₀` and `x₂`, times the
factors `u_{s'}` and `v_{s'}` of the class map, have the classes of `U^{φ(1 - s) - φ(1 - s')} u_s`
and `U^{φ(1 - s) - φ(1 - s')} v_s`. Besides `s' ≤ s`, this holds for `s' = (0, 0)`, where the
inclusion is the horizontal map. -/
private theorem mk_ite_mul_linkSurgeryInclusionShift_neg {s s' : Fin 2 → ℤ}
    (h : s' ≤ s ∨ s' = 0) :
    (Submodule.Quotient.mk ((if 1 ≤ s' 0 ∧ s' 1 ≤ 0 then X 0 else 1) *
        (hopfLink ![0, 1, 2, 3]).linkSurgeryInclusionShift (-hopfLinkAlexanderGrading) (-s) (-s')
          (hopfLinkGenerator _ 0)) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk
        (X 0 ^ (hopfLinkTowerExponent (1 - s) - hopfLinkTowerExponent (1 - s')) *
          (if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1)) ∧
    (Submodule.Quotient.mk ((if s' 0 ≤ 0 ∧ 1 ≤ s' 1 then X 1 else 1) *
        (hopfLink ![0, 1, 2, 3]).linkSurgeryInclusionShift (-hopfLinkAlexanderGrading) (-s) (-s')
          (hopfLinkGenerator _ 2)) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk
        (X 0 ^ (hopfLinkTowerExponent (1 - s) - hopfLinkTowerExponent (1 - s')) *
          (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1)) := by
  -- Both sides are monomials, whose classes agree when their total degrees do.
  have hφ : hopfLinkTowerExponent (1 - s') ≤ hopfLinkTowerExponent (1 - s) := by
    rcases h with h | rfl
    · exact hopfLinkTowerExponent_antitone (sub_le_sub_left h 1)
    · simp
  have hs : (s' 0 ≤ s 0 ∧ s' 1 ≤ s 1) ∨ (s' 0 = 0 ∧ s' 1 = 0) :=
    h.imp (fun h => ⟨h 0, h 1⟩) fun h => by simp [h]
  refine ⟨?_, ?_⟩ <;>
  · rw [← mk_rename_zero, ← mk_rename_zero (X 0 ^ _ * _)]
    congr 1
    simp only [linkSurgeryInclusionShift_neg, Fin.prod_univ_two,
      hopfLinkAlexanderGrading_hopfLinkGenerator, ite_X_eq_X_pow, map_mul, map_pow, rename_X,
      ← pow_add]
    congr 1
    simp only [hopfLinkTowerExponent_def, Pi.sub_apply, Pi.one_apply] at hφ ⊢
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega

/-! ### The maps on homology -/

/-- The induced map on homology of a chain map `A⁻(H, s) → A⁻(H, s')` multiplying `x₀` and `x₂` by
monomials `M₀` and `M₂` whose products with the factors `u_{s'}` and `v_{s'}` of the class map have
the classes of `U^N u_s` and `U^N v_s` is multiplication by `U^N` on the towers. -/
private theorem hopfLinkLinkSurgeryHomologyEquiv_homologyMap_of {s s' : Fin 2 → ℤ} {N : ℕ}
    (f : ((hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
      →ₗ[MvPolynomial (Fin 2) (ZMod 2)]
        (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
    (hf : f ∘ₗ (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
        hopfLinkAlexanderGrading s =
      (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s' ∘ₗ
        f)
    (M : (hopfLink ![0, 1, 2, 3]).Generator → MvPolynomial (Fin 2) (ZMod 2))
    (hfM : ∀ c x, f c x = c x * M x)
    (h : (Submodule.Quotient.mk ((if 1 ≤ s' 0 ∧ s' 1 ≤ 0 then X 0 else 1) *
        M (hopfLinkGenerator _ 0)) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk (X 0 ^ N * (if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1)) ∧
      (Submodule.Quotient.mk ((if s' 0 ≤ 0 ∧ 1 ≤ s' 1 then X 1 else 1) *
        M (hopfLinkGenerator _ 2)) :
        MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) =
      Submodule.Quotient.mk (X 0 ^ N * (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1)))
    (c : ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
      s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)) :
    hopfLinkLinkSurgeryHomologyEquiv s' (LinearMap.homologyMap f
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s') hf c) =
      (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) • hopfLinkLinkSurgeryHomologyEquiv s c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [LinearMap.homologyMap_mk, hopfLinkLinkSurgeryHomologyEquiv_mk,
    hopfLinkLinkSurgeryHomologyEquiv_mk, hfM, hfM]
  exact mk_sub_eq_X_pow_smul_mk_sub h.1 h.2

/-- **The inclusions of the Hopf link on homology.** For `s ≤ s'`, the inclusion
`A⁻(H, s) → A⁻(H, s')`, `x ↦ U^{a_s(x) - a_{s'}(x)} x`, acts on the homology towers
`𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` as multiplication by `U^{φ(s) - φ(s')}`, where
`φ = TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent`. -/
@[simp]
theorem hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion {s s' : Fin 2 → ℤ}
    (h : s ≤ s')
    (c : ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
      s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)) :
    hopfLinkLinkSurgeryHomologyEquiv s' (LinearMap.homologyMap
        ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion hopfLinkAlexanderGrading s s')
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
        (linkSurgeryDifferential_comp_linkSurgeryInclusion (zs := ![{2}, {3}])
          hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm c) =
      (X 0 ^ (hopfLinkTowerExponent s - hopfLinkTowerExponent s') :
          MvPolynomial (Fin 2) (ZMod 2)) •
        hopfLinkLinkSurgeryHomologyEquiv s c :=
  hopfLinkLinkSurgeryHomologyEquiv_homologyMap_of _ _ _ (fun _ _ => linkSurgeryInclusion_apply _ _)
    (mk_ite_mul_linkSurgeryInclusionShift (.inl h)) c

/-- **The vertical map of the Hopf link is a chain map** from `A⁻(H, s)` to `A⁻(H, (1, 1))`, which
is the minus complex of the diagram pointed at the `w`'s
(`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_le`). -/
theorem linkSurgeryVerticalMap_comp_linkSurgeryDifferential_hopfLink (s : Fin 2 → ℤ) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap hopfLinkAlexanderGrading s ∘ₗ
        (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s =
      (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading 1 ∘ₗ
        (hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap hopfLinkAlexanderGrading s := by
  rw [linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_le (s := 1)
    fun q x => hopfLinkAlexanderGrading_le_one q x]
  exact (aevalFullDifferential_comp_linkSurgeryVerticalMap (zs := ![{2}, {3}])
    hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading).symm

/-- **The vertical maps of the Hopf link on homology.** The vertical map `x ↦ U^{a_s(x)} x`, from
`A⁻(H, s)` to `A⁻(H, (1, 1))`, acts on the homology towers as multiplication by `U^{φ(s)}`, where
`φ = TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent`. -/
@[simp]
theorem hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap (s : Fin 2 → ℤ)
    (c : ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
      s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)) :
    hopfLinkLinkSurgeryHomologyEquiv 1 (LinearMap.homologyMap
        ((hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap hopfLinkAlexanderGrading s)
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero 1)
        (linkSurgeryVerticalMap_comp_linkSurgeryDifferential_hopfLink s) c) =
      (X 0 ^ hopfLinkTowerExponent s : MvPolynomial (Fin 2) (ZMod 2)) •
        hopfLinkLinkSurgeryHomologyEquiv s c := by
  -- The vertical map is the inclusion into `A⁻(H, (1, 1))`.
  have hV := linkSurgeryInclusion_eq_linkSurgeryVerticalMap (H := hopfLink ![0, 1, 2, 3]) (s := s)
    (s' := 1) fun q x => hopfLinkAlexanderGrading_le_one q x
  have h := mk_ite_mul_linkSurgeryInclusionShift (s := s) (s' := 1) (.inr rfl)
  rw [hopfLinkTowerExponent_one, Nat.sub_zero] at h
  exact hopfLinkLinkSurgeryHomologyEquiv_homologyMap_of _ _ _
    (fun _ _ => by rw [← hV, linkSurgeryInclusion_apply]) h c

/-- **The descending inclusions of the Hopf link on homology.** For `s' ≤ s`, the map
`A⁻(H, s) → A⁻(H, s')`, `x ↦ U^{b_s(x) - b_{s'}(x)} x` with `b_{s,q}(x) = max(s_q - A_q(x), 0)`,
acts on the homology towers as multiplication by `U^{φ(1 - s) - φ(1 - s')}`, where
`φ = TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent`. -/
@[simp]
theorem hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion_neg {s s' : Fin 2 → ℤ}
    (h : s' ≤ s)
    (c : ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
      s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)) :
    hopfLinkLinkSurgeryHomologyEquiv s' (LinearMap.homologyMap
        ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion (-hopfLinkAlexanderGrading) (-s) (-s'))
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
        (linkSurgeryDifferential_comp_linkSurgeryInclusion_neg (zs := ![{2}, {3}])
          hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm c) =
      (X 0 ^ (hopfLinkTowerExponent (1 - s) - hopfLinkTowerExponent (1 - s')) :
          MvPolynomial (Fin 2) (ZMod 2)) •
        hopfLinkLinkSurgeryHomologyEquiv s c :=
  hopfLinkLinkSurgeryHomologyEquiv_homologyMap_of _ _ _ (fun _ _ => linkSurgeryInclusion_apply _ _)
    (mk_ite_mul_linkSurgeryInclusionShift_neg (.inl h)) c

/-- **The horizontal map of the Hopf link is a chain map** from `A⁻(H, s)` to `A⁻(H, (0, 0))`,
which is the minus complex of the diagram pointed at the `z`'s
(`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_ge`). -/
theorem linkSurgeryVerticalMap_neg_comp_linkSurgeryDifferential_hopfLink (s : Fin 2 → ℤ) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap (-hopfLinkAlexanderGrading) (-s) ∘ₗ
        (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s =
      (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading 0 ∘ₗ
        (hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap (-hopfLinkAlexanderGrading) (-s) := by
  rw [linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_ge (zs := ![{2}, {3}])
    hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading (s := 0)
    fun q x => hopfLinkAlexanderGrading_nonneg q x]
  exact (aevalFullDifferential_comp_linkSurgeryVerticalMap_neg
    hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading).symm

/-- **The horizontal maps of the Hopf link on homology.** The horizontal map `x ↦ U^{b_s(x)} x`,
with `b_{s,q}(x) = max(s_q - A_q(x), 0)`, from `A⁻(H, s)` to `A⁻(H, (0, 0))`, acts on the homology
towers as multiplication by `U^{φ(1 - s)}`, where
`φ = TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent`. -/
@[simp]
theorem hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap_neg (s : Fin 2 → ℤ)
    (c : ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
      s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)) :
    hopfLinkLinkSurgeryHomologyEquiv 0 (LinearMap.homologyMap
        ((hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap (-hopfLinkAlexanderGrading) (-s))
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
        (linkSurgeryDifferential_hopfLink_comp_self_eq_zero 0)
        (linkSurgeryVerticalMap_neg_comp_linkSurgeryDifferential_hopfLink s) c) =
      (X 0 ^ hopfLinkTowerExponent (1 - s) : MvPolynomial (Fin 2) (ZMod 2)) •
        hopfLinkLinkSurgeryHomologyEquiv s c := by
  -- The horizontal map is the descending inclusion into `A⁻(H, (0, 0))`.
  have hV := linkSurgeryInclusion_eq_linkSurgeryVerticalMap (H := hopfLink ![0, 1, 2, 3])
    (A := -hopfLinkAlexanderGrading) (s := -s) (s' := -0) fun q x => by
      simpa using hopfLinkAlexanderGrading_nonneg q x
  have h := mk_ite_mul_linkSurgeryInclusionShift_neg (s := s) (s' := 0) (.inr rfl)
  rw [sub_zero, hopfLinkTowerExponent_one, Nat.sub_zero] at h
  exact hopfLinkLinkSurgeryHomologyEquiv_homologyMap_of _ _ _
    (fun _ _ => by rw [← hV, linkSurgeryInclusion_apply]) h c

/-! ### Injectivity and bijectivity on homology -/

/-- The action of a polynomial on the tower is multiplication by its class. -/
private theorem smul_eq_mk_mul (a : MvPolynomial (Fin 2) (ZMod 2))
    (r : MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) :
    a • r = Ideal.Quotient.mk _ a * r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, Ideal.Quotient.mk_eq_mk,
    map_mul, Ideal.Quotient.mk_eq_mk]

/-- Multiplication by `U^N` on the tower `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` is injective, and it is onto
only for `N = 0`. -/
private theorem injective_X_pow_smul_and_bijective_iff (N : ℕ) :
    Function.Injective (fun r : MvPolynomial (Fin 2) (ZMod 2) ⧸
        Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} =>
      (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) • r) ∧
      (Function.Bijective (fun r : MvPolynomial (Fin 2) (ZMod 2) ⧸
          Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} =>
        (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) • r) ↔ N = 0) := by
  have hp := prime_X_sub_X (R := ZMod 2) (by decide : (0 : Fin 2) ≠ 1)
  have : (Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).2 hp
  -- `U₀` is not in the ideal: renaming `U₁` to `U₀` kills `U₀ - U₁` but not `U₀`.
  have hX : Ideal.Quotient.mk (Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) (X 0) ≠
      0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rintro ⟨k, hk⟩
    have h := congr_arg (rename fun _ : Fin 2 => (0 : Fin 2)) hk
    simp only [rename_X, map_mul, map_sub, sub_self, zero_mul] at h
    exact X_ne_zero _ h
  have hinj : Function.Injective (fun r : MvPolynomial (Fin 2) (ZMod 2) ⧸
      Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} =>
        (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) • r) := fun r r' hr => by
    beta_reduce at hr
    rw [smul_eq_mk_mul, smul_eq_mk_mul, map_pow] at hr
    exact mul_left_cancel₀ (pow_ne_zero N hX) hr
  refine ⟨hinj, ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- `1` is not a multiple of `U^N` for `N ≥ 1`: evaluate at `U₀ = U₁ = 0`.
    by_contra hN
    obtain ⟨r, hr⟩ := h.2 1
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    beta_reduce at hr
    rw [smul_eq_mk_mul, ← map_mul, ← map_one (Ideal.Quotient.mk _),
      Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr
    obtain ⟨k, hk⟩ := hr
    have h0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → ZMod 2)) hk
    simp [zero_pow hN] at h0
  · subst h
    exact ⟨fun r r' hr => by simpa using hr, fun r => ⟨r, by simp⟩⟩

/-- A linear map between the homologies of `A⁻(H, s)` and `A⁻(H, s')` acting on the towers as
multiplication by `U^N` is injective, and bijective exactly when `N = 0`. -/
private theorem injective_and_bijective_iff_of_eq_X_pow_smul {s s' : Fin 2 → ℤ} {N : ℕ}
    (g : ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
      s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s) →
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
        s').homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s'))
    (hg : ∀ c, hopfLinkLinkSurgeryHomologyEquiv s' (g c) =
      (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) • hopfLinkLinkSurgeryHomologyEquiv s c) :
    Function.Injective g ∧ (Function.Bijective g ↔ N = 0) := by
  have h : ⇑(hopfLinkLinkSurgeryHomologyEquiv s') ∘ g =
      (fun r => (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) • r) ∘
        ⇑(hopfLinkLinkSurgeryHomologyEquiv s) := funext hg
  refine ⟨fun c c' hc => (hopfLinkLinkSurgeryHomologyEquiv s).injective
    ((injective_X_pow_smul_and_bijective_iff N).1 ?_), ?_⟩
  · simp only [← hg, hc]
  · rw [← (injective_X_pow_smul_and_bijective_iff N).2,
      ← Equiv.comp_bijective g (hopfLinkLinkSurgeryHomologyEquiv s').toEquiv,
      ← Equiv.bijective_comp (hopfLinkLinkSurgeryHomologyEquiv s).toEquiv]
    exact Iff.of_eq (congrArg Function.Bijective h)

/-- `φ(s) = 0` exactly when `s₀, s₁ ≥ 0` and `s ≠ (0, 0)`. -/
theorem hopfLinkTowerExponent_eq_zero_iff {s : Fin 2 → ℤ} :
    hopfLinkTowerExponent s = 0 ↔ 0 ≤ s 0 ∧ 0 ≤ s 1 ∧ (1 ≤ s 0 ∨ 1 ≤ s 1) := by
  simp only [hopfLinkTowerExponent_def, Nat.add_eq_zero_iff, Int.toNat_eq_zero, ite_eq_right_iff,
    one_ne_zero, imp_false, not_and, neg_nonpos]
  omega

/-- The inclusions of the Hopf link are injective on homology. -/
theorem injective_homologyMap_linkSurgeryInclusion_hopfLink {s s' : Fin 2 → ℤ} (h : s ≤ s') :
    Function.Injective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion hopfLinkAlexanderGrading s s')
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
      (linkSurgeryDifferential_comp_linkSurgeryInclusion (zs := ![{2}, {3}])
        hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm) :=
  (injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion h)).1

/-- For `s ≤ s'`, the inclusion `A⁻(H, s) → A⁻(H, s')` of the Hopf link is an isomorphism on
homology exactly when `φ(s) = φ(s')`. -/
theorem bijective_homologyMap_linkSurgeryInclusion_hopfLink_iff {s s' : Fin 2 → ℤ} (h : s ≤ s') :
    Function.Bijective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion hopfLinkAlexanderGrading s s')
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
      (linkSurgeryDifferential_comp_linkSurgeryInclusion (zs := ![{2}, {3}])
        hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm) ↔
      hopfLinkTowerExponent s = hopfLinkTowerExponent s' := by
  rw [(injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion h)).2]
  have := hopfLinkTowerExponent_antitone h
  omega

/-- The vertical maps of the Hopf link are injective on homology. -/
theorem injective_homologyMap_linkSurgeryVerticalMap_hopfLink (s : Fin 2 → ℤ) :
    Function.Injective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap hopfLinkAlexanderGrading s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero 1)
      (linkSurgeryVerticalMap_comp_linkSurgeryDifferential_hopfLink s)) :=
  (injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap s)).1

/-- The vertical map `A⁻(H, s) → A⁻(H, (1, 1))` of the Hopf link is an isomorphism on homology
exactly when `s₀, s₁ ≥ 0` and `s ≠ (0, 0)`. -/
theorem bijective_homologyMap_linkSurgeryVerticalMap_hopfLink_iff {s : Fin 2 → ℤ} :
    Function.Bijective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap hopfLinkAlexanderGrading s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero 1)
      (linkSurgeryVerticalMap_comp_linkSurgeryDifferential_hopfLink s)) ↔
      0 ≤ s 0 ∧ 0 ≤ s 1 ∧ (1 ≤ s 0 ∨ 1 ≤ s 1) := by
  rw [(injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap s)).2,
    hopfLinkTowerExponent_eq_zero_iff]

/-- The descending inclusions of the Hopf link are injective on homology. -/
theorem injective_homologyMap_linkSurgeryInclusion_neg_hopfLink {s s' : Fin 2 → ℤ} (h : s' ≤ s) :
    Function.Injective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion (-hopfLinkAlexanderGrading) (-s) (-s'))
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
      (linkSurgeryDifferential_comp_linkSurgeryInclusion_neg (zs := ![{2}, {3}])
        hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm) :=
  (injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion_neg h)).1

/-- For `s' ≤ s`, the descending inclusion `A⁻(H, s) → A⁻(H, s')` of the Hopf link is an
isomorphism on homology exactly when `φ(1 - s) = φ(1 - s')`. -/
theorem bijective_homologyMap_linkSurgeryInclusion_neg_hopfLink_iff {s s' : Fin 2 → ℤ}
    (h : s' ≤ s) :
    Function.Bijective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion (-hopfLinkAlexanderGrading) (-s) (-s'))
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
      (linkSurgeryDifferential_comp_linkSurgeryInclusion_neg (zs := ![{2}, {3}])
        hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm) ↔
      hopfLinkTowerExponent (1 - s) = hopfLinkTowerExponent (1 - s') := by
  rw [(injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion_neg h)).2]
  have := hopfLinkTowerExponent_antitone (sub_le_sub_left h 1)
  omega

/-- The horizontal maps of the Hopf link are injective on homology. -/
theorem injective_homologyMap_linkSurgeryVerticalMap_neg_hopfLink (s : Fin 2 → ℤ) :
    Function.Injective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap (-hopfLinkAlexanderGrading) (-s))
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero 0)
      (linkSurgeryVerticalMap_neg_comp_linkSurgeryDifferential_hopfLink s)) :=
  (injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap_neg s)).1

/-- The horizontal map `A⁻(H, s) → A⁻(H, (0, 0))` of the Hopf link is an isomorphism on homology
exactly when `s₀, s₁ ≤ 1` and `s ≠ (1, 1)`. -/
theorem bijective_homologyMap_linkSurgeryVerticalMap_neg_hopfLink_iff {s : Fin 2 → ℤ} :
    Function.Bijective (LinearMap.homologyMap
      ((hopfLink ![0, 1, 2, 3]).linkSurgeryVerticalMap (-hopfLinkAlexanderGrading) (-s))
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      (linkSurgeryDifferential_hopfLink_comp_self_eq_zero 0)
      (linkSurgeryVerticalMap_neg_comp_linkSurgeryDifferential_hopfLink s)) ↔
      s 0 ≤ 1 ∧ s 1 ≤ 1 ∧ (s 0 ≤ 0 ∨ s 1 ≤ 0) := by
  rw [(injective_and_bijective_iff_of_eq_X_pow_smul _
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryVerticalMap_neg s)).2,
    hopfLinkTowerExponent_eq_zero_iff]
  simp only [Pi.sub_apply, Pi.one_apply]
  omega

end HeegaardRegionSystem

end TauCeti
