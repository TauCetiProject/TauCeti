/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HopfLink.LinkSurgery
import TauCeti.Algebra.MvPolynomial.AevalConstX

/-!
# The homology of the generalized Floer complexes of the Hopf link as `𝔽₂[U]`-towers

The homology of each generalized Floer complex `A⁻(H, s)` of the Hopf link diagram is the module
`𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` over `𝔽₂[U₀, U₁]`
(`TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`). The two variables act alike on
it, and the homomorphism `𝔽₂[U₀, U₁] → 𝔽₂[U]` sending both to `U`
(`TauCeti.HeegaardRegionSystem.mergeVariables`) is onto with kernel `(U₀ - U₁)`. This file reads the
homology as a copy of `𝔽₂[U]` through it: a semilinear bijection
`H_*(A⁻(H, s)) → 𝔽₂[U]` for every `s` (`TauCeti.HeegaardRegionSystem.hopfLinkTower`).

**The identifications of the towers are unique.** The only unit of `𝔽₂[U]` is `1`, so for all `s`
and `s'` there is exactly one isomorphism `H_*(A⁻(H, s)) ≅ H_*(A⁻(H, s'))` of
`𝔽₂[U₀, U₁]`-modules (`TauCeti.HeegaardRegionSystem.hopfLinkSurgeryHomologyEquiv`,
`TauCeti.HeegaardRegionSystem.subsingleton_linearEquiv_hopfLinkSurgeryHomology`), and it is the
identity of `𝔽₂[U]` on the towers
(`TauCeti.HeegaardRegionSystem.hopfLinkTower_linearEquiv_apply`). In particular any homotopy
equivalence between two of these complexes induces this isomorphism.

**The two families of inclusions.** The map induced by the inclusion `A⁻(H, s) → A⁻(H, s')` for
`s ≤ s'` is `TauCeti.HeegaardRegionSystem.hopfLinkSurgeryPlusMap`, and the one induced by the
descending inclusion for `s' ≤ s` is `TauCeti.HeegaardRegionSystem.hopfLinkSurgeryMinusMap`. On the
towers they are multiplication by `U^{φ(s) - φ(s')}` and by `U^{φ(1 - s) - φ(1 - s')}`, for
`φ = TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent`.

**Large coordinates.** The complex `A⁻(H, s)` does not change when a coordinate `s_q` varies in one
of the ranges `s_q ≥ 1` and `s_q ≤ 0`
(`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_hopfLink_eq_of_forall`), so a coordinate
`+∞` or `-∞` of Manolescu and Ozsváth can be replaced by any integer in the corresponding range.
The two ranges for one component `v` differ, on the towers, by lowering the other coordinate by `1`:
`φ(s) = max(-s_v, 0) + φ(s')` for `s_v ≤ 0`, where `s'` has `s'_v = 1` and `s'_w = s_w - 1`
(`TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent_eq_add_of_nonpos`). This is the shift by the
linking number, which is `-1` for the orientation of the Hopf link given by the basepoints.

## Main definitions

* `TauCeti.HeegaardRegionSystem.HopfLinkSurgeryHomology s`: the homology of `A⁻(H, s)`.
* `TauCeti.HeegaardRegionSystem.mergeVariables`: the homomorphism `𝔽₂[U₀, U₁] → 𝔽₂[U]`.
* `TauCeti.HeegaardRegionSystem.hopfLinkTower s`: the homology of `A⁻(H, s)` as the tower `𝔽₂[U]`.
* `TauCeti.HeegaardRegionSystem.hopfLinkSurgeryHomologyEquiv`: the isomorphism between two towers.
* `TauCeti.HeegaardRegionSystem.hopfLinkSurgeryPlusMap` and
  `TauCeti.HeegaardRegionSystem.hopfLinkSurgeryMinusMap`: the maps induced by the inclusions.

## Main results

* `TauCeti.HeegaardRegionSystem.hopfLinkTower_bijective`: the homology is one tower `𝔽₂[U]`.
* `TauCeti.HeegaardRegionSystem.hopfLinkTower_linearEquiv_apply`: isomorphisms between the
  homologies are the identity on the towers.
* `TauCeti.HeegaardRegionSystem.hopfLinkTower_hopfLinkSurgeryPlusMap` and
  `TauCeti.HeegaardRegionSystem.hopfLinkTower_hopfLinkSurgeryMinusMap`: the inclusions on the
  towers.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §3.2 (the generalized Floer complexes
  `A⁻(H, s)`, also for `s` with infinite coordinates), §3.6 (their description by free modules for
  a link-minimal diagram) and §3.8 (their inclusion maps).
-/

public section

noncomputable section

namespace TauCeti

namespace HeegaardRegionSystem

open MvPolynomial

/-! ### The towers over `𝔽₂[U]` -/

/-- The homology of the generalized Floer complex `A⁻(H, s)` of the Hopf link diagram. -/
abbrev HopfLinkSurgeryHomology (s : Fin 2 → ℤ) : Type :=
  ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
    s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)

/-- The ring homomorphism `𝔽₂[U₀, U₁] → 𝔽₂[U]` sending both variables to `U`. -/
def mergeVariables : MvPolynomial (Fin 2) (ZMod 2) →+* Polynomial (ZMod 2) :=
  (aeval fun _ => Polynomial.X : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] _).toRingHom

/-- `mergeVariables p` is the evaluation `p(U, U)`. -/
theorem mergeVariables_apply (p : MvPolynomial (Fin 2) (ZMod 2)) :
    mergeVariables p = aeval (fun _ => Polynomial.X) p := by
  rw [mergeVariables, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

@[simp]
theorem mergeVariables_X (q : Fin 2) : mergeVariables (X q) = Polynomial.X :=
  aeval_X _ q

/-- The homomorphism `𝔽₂[U₀, U₁] → 𝔽₂[U]` sending both variables to `U` is onto. -/
theorem mergeVariables_surjective : Function.Surjective mergeVariables :=
  aeval_const_X_surjective (Fin 2) (ZMod 2)

/-- The kernel of `𝔽₂[U₀, U₁] → 𝔽₂[U]` is generated by `U₀ - U₁`. -/
theorem ker_mergeVariables :
    RingHom.ker mergeVariables = Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} :=
  ker_aeval_const_X_fin_two

/-- The kernel of `𝔽₂[U₀, U₁] → 𝔽₂[U]`, read as a semilinear map, is generated by `U₀ - U₁`. -/
private theorem ker_toSemilinearMap_mergeVariables :
    LinearMap.ker mergeVariables.toSemilinearMap =
      Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} := by
  ext p
  rw [LinearMap.mem_ker, RingHom.coe_toSemilinearMap, ← RingHom.mem_ker, ker_mergeVariables]

/-- **The homology of `A⁻(H, s)` as the tower `𝔽₂[U]`**: the isomorphism with
`𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` followed by the map induced by `U₀, U₁ ↦ U`. It is bijective
(`hopfLinkTower_bijective`). -/
def hopfLinkTower (s : Fin 2 → ℤ) :
    HopfLinkSurgeryHomology s →ₛₗ[mergeVariables] Polynomial (ZMod 2) :=
  ((Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}).liftQ
    mergeVariables.toSemilinearMap ker_toSemilinearMap_mergeVariables.ge).comp
      (hopfLinkLinkSurgeryHomologyEquiv s).toLinearMap

/-- If `hopfLinkLinkSurgeryHomologyEquiv s` sends a class to the class of a polynomial `p(U₀, U₁)`,
then the tower map sends it to `p(U, U)`. -/
theorem hopfLinkTower_apply_of_eq {s : Fin 2 → ℤ} {c : HopfLinkSurgeryHomology s}
    {p : MvPolynomial (Fin 2) (ZMod 2)}
    (h : hopfLinkLinkSurgeryHomologyEquiv s c = Submodule.Quotient.mk p) :
    hopfLinkTower s c = mergeVariables p := by
  rw [hopfLinkTower, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, Submodule.liftQ_apply,
    RingHom.coe_toSemilinearMap]

/-- **The homology of `A⁻(H, s)` is one tower `𝔽₂[U]`** for every `s`. -/
theorem hopfLinkTower_bijective (s : Fin 2 → ℤ) : Function.Bijective (hopfLinkTower s) := by
  rw [hopfLinkTower, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  refine Function.Bijective.comp ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _
    ker_toSemilinearMap_mergeVariables.le), Function.Surjective.of_comp (g := Submodule.mkQ _) ?_⟩
    (hopfLinkLinkSurgeryHomologyEquiv s).bijective
  rw [← LinearMap.coe_comp, Submodule.liftQ_mkQ, RingHom.coe_toSemilinearMap]
  exact mergeVariables_surjective

/-- **Isomorphisms between the homologies are the identity on the towers**, because the only unit of
`𝔽₂[U]` is `1`. -/
@[simp]
theorem hopfLinkTower_linearEquiv_apply {s s' : Fin 2 → ℤ}
    (e : HopfLinkSurgeryHomology s ≃ₗ[MvPolynomial (Fin 2) (ZMod 2)] HopfLinkSurgeryHomology s')
    (c : HopfLinkSurgeryHomology s) : hopfLinkTower s' (e c) = hopfLinkTower s c := by
  obtain ⟨g, hg⟩ := (hopfLinkTower_bijective s).2 1
  -- `e` multiplies the towers by the value at the generator, which is a unit of `𝔽₂[U]`.
  have key (c : HopfLinkSurgeryHomology s) :
      hopfLinkTower s' (e c) = hopfLinkTower s c * hopfLinkTower s' (e g) := by
    obtain ⟨p, hp⟩ := mergeVariables_surjective (hopfLinkTower s c)
    have hc : c = p • g := (hopfLinkTower_bijective s).1 (by simp [hg, hp])
    rw [hc]
    simp [hg]
  obtain ⟨c₁, hc₁⟩ := ((hopfLinkTower_bijective s').2.comp e.surjective) 1
  have hunit : IsUnit (hopfLinkTower s' (e g)) :=
    IsUnit.of_mul_eq_one_right _ ((key c₁).symm.trans hc₁)
  obtain ⟨a, ha, hag⟩ := Polynomial.isUnit_iff.1 hunit
  have ha1 : a = 1 := ha.eq_one
  rw [key, ← hag, ha1, map_one, mul_one]

/-- There is at most one isomorphism between the homologies of `A⁻(H, s)` and `A⁻(H, s')`. -/
instance subsingleton_linearEquiv_hopfLinkSurgeryHomology (s s' : Fin 2 → ℤ) :
    Subsingleton (HopfLinkSurgeryHomology s ≃ₗ[MvPolynomial (Fin 2) (ZMod 2)]
      HopfLinkSurgeryHomology s') :=
  ⟨fun e e' => LinearEquiv.ext fun c => (hopfLinkTower_bijective s').1 (by
    rw [hopfLinkTower_linearEquiv_apply, hopfLinkTower_linearEquiv_apply])⟩

/-- The isomorphism between the homologies of `A⁻(H, s)` and `A⁻(H, s')`, the only one there is
(`subsingleton_linearEquiv_hopfLinkSurgeryHomology`). -/
def hopfLinkSurgeryHomologyEquiv (s s' : Fin 2 → ℤ) :
    HopfLinkSurgeryHomology s ≃ₗ[MvPolynomial (Fin 2) (ZMod 2)] HopfLinkSurgeryHomology s' :=
  (hopfLinkLinkSurgeryHomologyEquiv s).trans (hopfLinkLinkSurgeryHomologyEquiv s').symm

/-! ### Large coordinates -/

/-- **Independence of large coordinates.** If on every component `s` and `s'` agree, or are both at
least `1`, or are both at most `0`, then `A⁻(H, s) = A⁻(H, s')`. -/
theorem linkSurgeryDifferential_hopfLink_eq_of_forall {s s' : Fin 2 → ℤ}
    (h : ∀ q, s q = s' q ∨ 1 ≤ s q ∧ 1 ≤ s' q ∨ s q ≤ 0 ∧ s' q ≤ 0) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s =
      (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
        s' := by
  have h1 (q : Fin 2) : 1 ≤ s q ↔ 1 ≤ s' q := by
    have := h q
    omega
  have h0 (q : Fin 2) : s q ≤ 0 ↔ s' q ≤ 0 := by
    have := h q
    omega
  refine LinearMap.ext fun c => Finsupp.ext fun x => ?_
  obtain ⟨e, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  simp only [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_hopfLink_apply, h1, h0]

/-- **The shift by the linking number.** For `s_v ≤ 0`, the exponent `φ(s)` is `-s_v` plus the
exponent at the point whose coordinate at `v` is `1`, the range of large coordinates, and whose
other coordinate is lowered by `1`. -/
theorem hopfLinkTowerExponent_eq_add_of_nonpos {s : Fin 2 → ℤ} {v : Fin 2} (h : s v ≤ 0) :
    hopfLinkTowerExponent s =
      (-s v).toNat + hopfLinkTowerExponent (Function.update (s - 1) v 1) := by
  obtain rfl | rfl : v = 0 ∨ v = 1 := (by decide : ∀ v : Fin 2, v = 0 ∨ v = 1) v <;>
  · simp only [hopfLinkTowerExponent_def, Function.update_apply, Pi.sub_apply, Pi.one_apply,
      zero_ne_one, one_ne_zero, ite_true, ite_false]
    split_ifs <;> omega

/-! ### The maps induced by the inclusions -/

/-- The map on homology induced by the inclusion `A⁻(H, s) → A⁻(H, s')`, for `s ≤ s'`. -/
def hopfLinkSurgeryPlusMap {s s' : Fin 2 → ℤ} (h : s ≤ s') :
    HopfLinkSurgeryHomology s →ₗ[MvPolynomial (Fin 2) (ZMod 2)] HopfLinkSurgeryHomology s' :=
  LinearMap.homologyMap
    ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion hopfLinkAlexanderGrading s s')
    (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
    (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
    (linkSurgeryDifferential_comp_linkSurgeryInclusion (zs := ![{2}, {3}])
      hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm

/-- The map on homology induced by the descending inclusion `A⁻(H, s) → A⁻(H, s')`,
`x ↦ U^{b_s(x) - b_{s'}(x)} x` with `b_{s,q}(x) = max(s_q - A_q(x), 0)`, for `s' ≤ s`. -/
def hopfLinkSurgeryMinusMap {s s' : Fin 2 → ℤ} (h : s' ≤ s) :
    HopfLinkSurgeryHomology s →ₗ[MvPolynomial (Fin 2) (ZMod 2)] HopfLinkSurgeryHomology s' :=
  LinearMap.homologyMap
    ((hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion (-hopfLinkAlexanderGrading) (-s) (-s'))
    (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
    (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s')
    (linkSurgeryDifferential_comp_linkSurgeryInclusion_neg (zs := ![{2}, {3}])
      hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm

/-- The map induced by the inclusion sends the class of a cycle `z` of `A⁻(H, s)` to the class of
its image in `A⁻(H, s')`. -/
@[simp]
theorem hopfLinkSurgeryPlusMap_mk {s s' : Fin 2 → ℤ} (h : s ≤ s')
    (z : LinearMap.ker ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s)) :
    hopfLinkSurgeryPlusMap h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion hopfLinkAlexanderGrading
        s s' z, LinearMap.map_mem_ker_of_comp_eq _
          (linkSurgeryDifferential_comp_linkSurgeryInclusion (zs := ![{2}, {3}])
            hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- The map induced by the descending inclusion sends the class of a cycle `z` of `A⁻(H, s)` to the
class of its image in `A⁻(H, s')`. -/
@[simp]
theorem hopfLinkSurgeryMinusMap_mk {s s' : Fin 2 → ℤ} (h : s' ≤ s)
    (z : LinearMap.ker ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s)) :
    hopfLinkSurgeryMinusMap h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(hopfLink ![0, 1, 2, 3]).linkSurgeryInclusion
        (-hopfLinkAlexanderGrading) (-s) (-s') z, LinearMap.map_mem_ker_of_comp_eq _
          (linkSurgeryDifferential_comp_linkSurgeryInclusion_neg (zs := ![{2}, {3}])
            hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading h).symm z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- Multiplication by `U₀^N` on `𝔽₂[U₀, U₁] ⧸ (U₀ - U₁)` is multiplication by `U^N` on the
towers. -/
private theorem hopfLinkTower_eq_X_pow_mul {s s' : Fin 2 → ℤ} {N : ℕ}
    {c : HopfLinkSurgeryHomology s} {c' : HopfLinkSurgeryHomology s'}
    (h : hopfLinkLinkSurgeryHomologyEquiv s' c' =
      (X 0 ^ N : MvPolynomial (Fin 2) (ZMod 2)) • hopfLinkLinkSurgeryHomologyEquiv s c) :
    hopfLinkTower s' c' = Polynomial.X ^ N * hopfLinkTower s c := by
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (hopfLinkLinkSurgeryHomologyEquiv s c)
  rw [← hp, ← Submodule.Quotient.mk_smul] at h
  rw [hopfLinkTower_apply_of_eq h, hopfLinkTower_apply_of_eq hp.symm]
  simp

/-- **The inclusions on the towers**: for `s ≤ s'`, multiplication by `U^{φ(s) - φ(s')}`. -/
@[simp]
theorem hopfLinkTower_hopfLinkSurgeryPlusMap {s s' : Fin 2 → ℤ} (h : s ≤ s')
    (c : HopfLinkSurgeryHomology s) :
    hopfLinkTower s' (hopfLinkSurgeryPlusMap h c) =
      Polynomial.X ^ (hopfLinkTowerExponent s - hopfLinkTowerExponent s') * hopfLinkTower s c :=
  hopfLinkTower_eq_X_pow_mul
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion h c)

/-- **The descending inclusions on the towers**: for `s' ≤ s`, multiplication by
`U^{φ(1 - s) - φ(1 - s')}`. -/
@[simp]
theorem hopfLinkTower_hopfLinkSurgeryMinusMap {s s' : Fin 2 → ℤ} (h : s' ≤ s)
    (c : HopfLinkSurgeryHomology s) :
    hopfLinkTower s' (hopfLinkSurgeryMinusMap h c) =
      Polynomial.X ^ (hopfLinkTowerExponent (1 - s) - hopfLinkTowerExponent (1 - s')) *
        hopfLinkTower s c :=
  hopfLinkTower_eq_X_pow_mul
    (hopfLinkLinkSurgeryHomologyEquiv_homologyMap_linkSurgeryInclusion_neg h c)

end HeegaardRegionSystem

end TauCeti
