/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Antipode
public import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Basic

/-!
# The sharp involution of character group rings

Let `O` be a commutative semiring and `G` a commutative group. The *sharp involution* `x ↦ x^#`
of the group ring `O[G]` is the `O`-algebra automorphism `g ↦ g⁻¹`, which is the antipode
`HopfAlgebra.antipode O` of the Hopf algebra `O[G]` (`MonoidAlgebra.antipode_single`); it is
involutive by `MonoidAlgebra.antipode_antipode`.

This file records how it interacts with evaluation at characters and with the character group
rings `R_Ψ` of `TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Basic`. Evaluating `x^#` at a
character `ψ` is evaluating `x` at the inverse character: `ψ(x^#) = ψ⁻¹(x)`. Consequently the
sharp involution maps the kernel of `α_Ψ : O[G] → R_Ψ` onto the kernel of `α_{Ψ⁻¹}`, where
`Ψ⁻¹ = {ψ⁻¹ : ψ ∈ Ψ}` is the pointwise inverse, and induces an isomorphism of `O`-algebras
`R_Ψ ≃ R_{Ψ⁻¹}`, written `R ↦ R^#` by Dasgupta and Kakde. It reads the coordinate of `y ∈ R_Ψ`
at `ψ⁻¹`, and it is an automorphism of `R_Ψ` only when `Ψ⁻¹ = Ψ`: for a single character of
order three it does not preserve the kernel of `α_Ψ` (see the examples at the end of the file).

The rings `R^#` and the transport of ideals `I ↦ I^#` along the sharp isomorphism are used in
Dasgupta and Kakde's Fitting-ideal formulation of the Brumer–Stark conjecture.

## Main results

* `MonoidHom.charEval_antipode`: `ψ(x^#) = ψ⁻¹(x)` for every character `ψ`.
* `Set.charGroupRing.map_antipode_ker_proj`: the sharp involution maps `ker α_Ψ` onto
  `ker α_{Ψ⁻¹}`.
* `Set.charGroupRing.sharpAlgEquiv`: the induced isomorphism `R_Ψ ≃ₐ[O] R_{Ψ⁻¹}`, with
  `Set.charGroupRing.sharpAlgEquiv_proj` (`#(α_Ψ(x)) = α_{Ψ⁻¹}(x^#)`),
  `Set.charGroupRing.coe_sharpAlgEquiv_apply` (`(#y)(ψ) = y(ψ⁻¹)`) and the corresponding
  statements for its inverse `R_{Ψ⁻¹} ≃ₐ[O] R_Ψ`.

## References

* S. Dasgupta, M. Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. 197 (2023), §1.1 and
  §6.1.
-/

public section

open scoped Pointwise

variable {O G : Type*} [CommSemiring O] [CommGroup G]

namespace MonoidHom

/-- **The sharp involution inverts characters**: evaluating the antipode `x^#` of `x ∈ O[G]` at a
character `ψ` is evaluating `x` at the inverse character, `ψ(x^#) = ψ⁻¹(x)`. -/
@[simp]
theorem charEval_antipode (ψ : G →* Oˣ) (x : MonoidAlgebra O G) :
    ψ.charEval (HopfAlgebra.antipode O x) = ψ⁻¹.charEval x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => simp

/-- Evaluation at `ψ` after the antipode is evaluation at `ψ⁻¹`, as `O`-algebra homomorphisms. -/
theorem charEval_comp_antipodeAlgHom (ψ : G →* Oˣ) :
    ψ.charEval.comp (HopfAlgebra.antipodeAlgHom O (MonoidAlgebra O G)) = ψ⁻¹.charEval :=
  AlgHom.ext fun x ↦ by simp

end MonoidHom

namespace Set.charGroupRing

variable {Ψ : Set (G →* Oˣ)}

/-- The sharp involution maps `ker α_Ψ` onto `ker α_{Ψ⁻¹}`: an element `x ∈ O[G]` is killed by
every character of `Ψ⁻¹` exactly when `x^#` is killed by every character of `Ψ`. -/
theorem map_antipode_ker_proj :
    (RingHom.ker (proj Ψ : MonoidAlgebra O G →+* Ψ.charGroupRing)).map
        (HopfAlgebra.antipodeAlgHom O (MonoidAlgebra O G)) =
      RingHom.ker (proj Ψ⁻¹ : MonoidAlgebra O G →+* Ψ⁻¹.charGroupRing) := by
  let S := (TauCeti.HopfAlgebra.antipodeAlgEquiv (R := O) (A := MonoidAlgebra O G)).toRingEquiv
  have hS : (HopfAlgebra.antipodeAlgHom O (MonoidAlgebra O G) : MonoidAlgebra O G →+* _) =
      (S : MonoidAlgebra O G →+* MonoidAlgebra O G) := by
    simp [S]
  rw [hS, Ideal.map_comap_of_equiv S]
  ext x
  simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, proj_eq_zero_iff]
  -- Reindex the characters of `Ψ⁻¹` by their inverses, which lie in `Ψ`.
  refine ⟨fun h ψ hψ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · have e : ψ⁻¹⁻¹ = ψ := inv_inv ψ
    simpa [S, e] using h ψ⁻¹ hψ
  · have e : ψ⁻¹⁻¹ = ψ := inv_inv ψ
    simpa [S] using h ψ⁻¹ (by rwa [Set.mem_inv, e])

/-- Inversion of characters identifies `Ψ⁻¹` with `Ψ`. -/
private def invEquiv (Ψ : Set (G →* Oˣ)) : (Ψ⁻¹ : Set (G →* Oˣ)) ≃ Ψ :=
  (Equiv.inv (G →* Oˣ)).subtypeEquiv fun _ ↦ Set.mem_inv

/-- Reading functions on `Ψ` at inverse characters, as an `O`-algebra isomorphism of the ambient
products `(Ψ → O) ≃ (↥(Ψ⁻¹) → O)`. -/
private def piInv (Ψ : Set (G →* Oˣ)) : (Ψ → O) ≃ₐ[O] (↥(Ψ⁻¹) → O) :=
  (AlgEquiv.piCongrLeft O (fun _ ↦ O) (invEquiv Ψ)).symm

private theorem piInv_apply (y : Ψ → O) (ψ : (Ψ⁻¹ : Set (G →* Oˣ))) :
    piInv Ψ y ψ = y ⟨ψ.val⁻¹, ψ.property⟩ :=
  (rfl)

private theorem map_piInv_charGroupRing :
    Ψ.charGroupRing.map (piInv Ψ : (Ψ → O) →ₐ[O] (↥(Ψ⁻¹) → O)) = Ψ⁻¹.charGroupRing := by
  let S := TauCeti.HopfAlgebra.antipodeAlgEquiv (R := O) (A := MonoidAlgebra O G)
  have hcomp : (piInv Ψ : (Ψ → O) →ₐ[O] (↥(Ψ⁻¹) → O)).comp Ψ.jointEval =
      Ψ⁻¹.jointEval.comp (S : MonoidAlgebra O G →ₐ[O] MonoidAlgebra O G) := by
    ext x ψ
    simp [piInv_apply, S]
  rw [charGroupRing_def, charGroupRing_def, ← AlgHom.range_comp, hcomp, AlgHom.range_comp,
    (AlgHom.range_eq_top _).mpr S.surjective, Algebra.map_top]

/-- **The sharp isomorphism** `# : R_Ψ ≃ₐ[O] R_{Ψ⁻¹}` of character group rings, induced by the
sharp involution `x ↦ x^#` of `O[G]` (`Set.charGroupRing.sharpAlgEquiv_proj`). It reads the
coordinate at `ψ⁻¹` (`Set.charGroupRing.coe_sharpAlgEquiv_apply`). It is written `R ↦ R^#` by
Dasgupta and Kakde. -/
noncomputable def sharpAlgEquiv (Ψ : Set (G →* Oˣ)) :
    Ψ.charGroupRing ≃ₐ[O] Ψ⁻¹.charGroupRing :=
  ((piInv Ψ).subalgebraMap Ψ.charGroupRing).trans
    (Subalgebra.equivOfEq _ _ map_piInv_charGroupRing)

/-- The sharp isomorphism reads the coordinate at the inverse character: `(#y)(ψ) = y(ψ⁻¹)`. -/
@[simp]
theorem coe_sharpAlgEquiv_apply (y : Ψ.charGroupRing) (ψ : (Ψ⁻¹ : Set (G →* Oˣ))) :
    (sharpAlgEquiv Ψ y : ↥(Ψ⁻¹) → O) ψ = (y : Ψ → O) ⟨ψ.val⁻¹, ψ.property⟩ :=
  (rfl)

/-- The sharp isomorphism is induced by the sharp involution of `O[G]`:
`#(α_Ψ(x)) = α_{Ψ⁻¹}(x^#)`. -/
@[simp]
theorem sharpAlgEquiv_proj (x : MonoidAlgebra O G) :
    sharpAlgEquiv Ψ (proj Ψ x) = proj Ψ⁻¹ (HopfAlgebra.antipode O x) := by
  ext ψ
  simp

/-- The sharp isomorphism after `α_Ψ` is `α_{Ψ⁻¹}` after the sharp involution, as `O`-algebra
homomorphisms. -/
theorem sharpAlgEquiv_comp_proj :
    (sharpAlgEquiv Ψ : Ψ.charGroupRing →ₐ[O] Ψ⁻¹.charGroupRing).comp (proj Ψ) =
      (proj Ψ⁻¹).comp (HopfAlgebra.antipodeAlgHom O (MonoidAlgebra O G)) :=
  AlgHom.ext fun x ↦ by simp

/-- The inverse of the sharp isomorphism reads the coordinate at the inverse character:
`(#⁻¹z)(ψ) = z(ψ⁻¹)`. -/
@[simp]
theorem coe_sharpAlgEquiv_symm_apply (z : Ψ⁻¹.charGroupRing) (ψ : Ψ) :
    ((sharpAlgEquiv Ψ).symm z : Ψ → O) ψ =
      (z : ↥(Ψ⁻¹) → O) ⟨ψ.val⁻¹, Set.inv_mem_inv.mpr ψ.property⟩ := by
  obtain ⟨y, rfl⟩ := (sharpAlgEquiv Ψ).surjective z
  rw [AlgEquiv.symm_apply_apply, coe_sharpAlgEquiv_apply]
  exact congrArg _ (Subtype.ext (inv_inv ψ.val).symm)

/-- The inverse `R_{Ψ⁻¹} ≃ₐ[O] R_Ψ` of the sharp isomorphism is again induced by the sharp
involution: `#⁻¹(α_{Ψ⁻¹}(x)) = α_Ψ(x^#)`. -/
@[simp]
theorem sharpAlgEquiv_symm_proj (x : MonoidAlgebra O G) :
    (sharpAlgEquiv Ψ).symm (proj Ψ⁻¹ x) = proj Ψ (HopfAlgebra.antipode O x) := by
  rw [AlgEquiv.symm_apply_eq, sharpAlgEquiv_proj, MonoidAlgebra.antipode_antipode]

/-- The sharp isomorphism commutes with the restriction maps along `Ψ' ⊆ Ψ` and `Ψ'⁻¹ ⊆ Ψ⁻¹`. -/
@[simp]
theorem restrictAlgHom_sharpAlgEquiv {Ψ' : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ) (y : Ψ.charGroupRing) :
    restrictAlgHom (Set.inv_subset_inv.mpr h) (sharpAlgEquiv Ψ y) =
      sharpAlgEquiv Ψ' (restrictAlgHom h y) := by
  ext ψ
  simp

end Set.charGroupRing

/-! ### Examples -/

section Examples

open Set.charGroupRing

/-- A character taking the value `ζ` at `τ` takes the value `ζ²` at `τ^#` when `ζ³ = 1`. -/
example {O G : Type*} [CommSemiring O] [CommGroup G] (ψ : G →* Oˣ) (τ : G) (ζ : Oˣ)
    (hτ : ψ τ = ζ) (hζ : ζ ^ 3 = 1) :
    ψ.charEval (HopfAlgebra.antipode O (MonoidAlgebra.single τ 1)) = ((ζ ^ 2 : Oˣ) : O) := by
  have : ζ⁻¹ = ζ ^ 2 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', hζ]
  simp [hτ, this]

/-- For a single character `ψ` of a domain with `ψ(τ) = ζ` a primitive cube root of unity, the
sharp involution does not preserve the kernel of `α_{ψ}`: it contains `τ - ζ`, but not
`(τ - ζ)^# = τ⁻¹ - ζ`, whose value at `ψ` is `ζ² - ζ ≠ 0`. -/
example {O G : Type*} [CommRing O] [IsDomain O] [CommGroup G] (ψ : G →* Oˣ) (τ : G) (ζ : Oˣ)
    (hτ : ψ τ = ζ) (hζ : IsPrimitiveRoot ζ 3) :
    proj {ψ} (MonoidAlgebra.single τ 1 - MonoidAlgebra.single 1 (ζ : O)) = 0 ∧
      proj {ψ} (HopfAlgebra.antipode O
        (MonoidAlgebra.single τ 1 - MonoidAlgebra.single 1 (ζ : O))) ≠ 0 := by
  refine ⟨proj_eq_zero_iff.mpr fun χ hχ ↦ ?_, fun h ↦ ?_⟩
  · cases Set.mem_singleton_iff.mp hχ
    simp [hτ]
  · have h₀ := proj_eq_zero_iff.mp h ψ rfl
    have hinv : ζ⁻¹ = ζ ^ 2 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', hζ.pow_eq_one]
    have hne : ((ζ ^ 2 : Oˣ) : O) ≠ ζ := fun h' ↦ by
      have := hζ.pow_ne_one_of_pos_of_lt (l := 1) one_ne_zero (by norm_num)
      refine this (Units.ext ?_)
      have h'' : ((ζ : O)) * (ζ - 1) = 0 := by
        rw [mul_sub, mul_one, ← sq, ← Units.val_pow_eq_pow_val, h', sub_self]
      simpa [sub_eq_zero] using (mul_eq_zero.mp h'').resolve_left ζ.ne_zero
    exact hne (by simpa [hτ, hinv, sub_eq_zero] using h₀)

end Examples
