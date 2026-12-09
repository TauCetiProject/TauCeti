/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Group
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.Newforms.QuadraticSelfTwist
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.ModularForms.Newforms.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus

/-!
# Inner twists of newforms

Fix the algebraic numbers `ℚᵃˡᵍ = algebraicClosure ℚ ℂ` inside `ℂ`. They contain the coefficients
of every newform (`HeckeRing.GL2.Newform.qExpansion_coeff_mem_algebraicClosure`), so an
automorphism `σ` of `ℚᵃˡᵍ` conjugates a newform `f` to the newform `f^σ` with coefficients
`σ(aₙ(f))`. An *inner twist* of `f` is a pair `(ψ, σ)` of a primitive Dirichlet character `ψ` and
an automorphism `σ` of `ℚᵃˡᵍ` mapping the coefficient field `K_f` onto itself, such that `f^σ` is
the primitive twist of `f` by `ψ`: `aₙ(primitive(f ⊗ ψ)) = σ(aₙ(f))` for every `n ≥ 1`.

Characters are identified with the primitive characters inducing them, which form a group
(`TauCeti.PrimitiveDirichletCharacter.instCommGroup`) on which `σ` acts through the values. The
inner twists of `f` form a subgroup `HeckeRing.GL2.Newform.innerTwists f` of the semidirect
product of this group by `Gal(ℚᵃˡᵍ/ℚ)`, whose law `(ψ, σ) (φ, τ) = (ψ · σ(φ), σ ∘ τ)` applies
`(φ, τ)` first: if `f^τ = f ⊗ φ` and `f^σ = f ⊗ ψ`, then
`f^{στ} = (f ⊗ φ)^σ = f^σ ⊗ σ(φ) = f ⊗ ψ σ(φ)`, all twists being primitive. The identity is
`(1, id)`, and the inverse of `(ψ, σ)` is `(σ⁻¹(ψ⁻¹), σ⁻¹)`. The middle step is the
compatibility of Galois conjugation with primitive twisting
(`HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist_ringHomComp`): for an automorphism `σ` of
`ℂ`, the conjugate of the primitive twist of `f` by `ψ` and the primitive twist of the conjugate
of `f` by `σ ∘ ψ` have the same nebentypus and the same eigenvalues at the good primes, so they
are equal by the uniqueness of primitive twists. The group law needs the primitive twists: the
raw twist by `ψ` and then by `ψ⁻¹` deletes the coefficients at the primes dividing the modulus.

The inner twists `(ψ, id)` are the self-twists `primitive(f ⊗ ψ) = f`. They are quadratic, since
twisting by `ψ` multiplies the nebentypus by `ψ²`, and the nontrivial ones are the quadratic
self-twists, the CM case of Atkin–Li, §§3–4.

## Main definitions

* `HeckeRing.GL2.Newform.IsInnerTwist`: `(ψ, σ)` is an inner twist of a newform.
* `HeckeRing.GL2.Newform.innerTwists`: the group of inner twists of a newform.

## Main results

* `HeckeRing.GL2.Newform.qExpansion_coeff_mem_algebraicClosure`: the coefficients of a newform
  are algebraic.
* `HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist_ringHomComp`: Galois conjugation
  commutes with primitive twisting.
* `HeckeRing.GL2.Newform.coe_primitiveTwist_character_of`,
  `HeckeRing.GL2.Newform.coe_primitiveTwist_primitiveTwist_character`: twisting by a character is
  twisting by its primitive character, and twisting twice is twisting by the product in the group
  of primitive characters.
* `HeckeRing.GL2.Newform.isInnerTwist_one`, `HeckeRing.GL2.Newform.IsInnerTwist.mul`,
  `HeckeRing.GL2.Newform.IsInnerTwist.inv`: the identity, the composition law and the inverse.
* `HeckeRing.GL2.Newform.mk_one_mem_innerTwists_iff`: the inner twists with `σ = id` are the
  self-twists.
* `HeckeRing.GL2.Newform.sq_eq_one_of_coe_primitiveTwist_eq`,
  `HeckeRing.GL2.Newform.sq_eq_one_of_mk_one_mem_innerTwists`: self-twists are quadratic.
* `HeckeRing.GL2.Newform.isQuadraticSelfTwist_iff_mk_one_mem_innerTwists`: the nontrivial
  self-twists are the quadratic self-twists.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), §§3–4.
* K. A. Ribet, *Twists of modular forms and endomorphisms of abelian varieties*, Math. Ann. 253
  (1980).
-/

public section

namespace HeckeRing.GL2.Newform

open TauCeti UpperHalfPlane

variable {M N : ℕ} [NeZero N] {k : ℤ}

/-- The Fourier coefficients of a newform are algebraic numbers. -/
theorem qExpansion_coeff_mem_algebraicClosure (f : Newform N k) (n : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff n ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr ((f.isIntegral_qExpansion_coeff n).tower_top (A := ℚ)).isAlgebraic

/-- **Galois conjugation commutes with primitive twisting.** Let `σ` be an automorphism of `ℂ`
and `g` a newform whose coefficients are the conjugates by `σ` of those of `f`. Then the
coefficients of the primitive twist of `g` by `σ ∘ ψ` are the conjugates by `σ` of those of the
primitive twist of `f` by `ψ`. -/
theorem qExpansion_coeff_primitiveTwist_ringHomComp [NeZero M] {R : ℕ} [NeZero R]
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (σ : ℂ ≃+* ℂ) (g : Newform R k)
    (hg : ∀ n : ℕ+,
      (qExpansion 1 g.toCuspForm).coeff n = σ ((qExpansion 1 f.toCuspForm).coeff n))
    (n : ℕ) :
    (qExpansion 1 (g.primitiveTwist (ψ.ringHomComp σ)).toCuspForm).coeff n =
      σ ((qExpansion 1 (f.primitiveTwist ψ).toCuspForm).coeff n) := by
  obtain ⟨G, hGχ, hG⟩ := (f.primitiveTwist ψ).exists_χ_eq_and_qExpansion_eq_map σ
  obtain ⟨F, hFχ, hF⟩ := f.exists_χ_eq_and_qExpansion_eq_map σ
  -- compare at the level `L = P R N M`, with `P` the level of the primitive twist of `f`
  set P := f.primitiveTwistLevel ψ
  have hPL : P ∣ P * R * N * M := Dvd.intro (R * N * M) (by ring)
  have hRL : R ∣ P * R * N * M := Dvd.intro (P * N * M) (by ring)
  have hNL : N ∣ P * R * N * M := Dvd.intro (P * R * M) (by ring)
  have hML : M ∣ P * R * N * M := Dvd.intro_left _ rfl
  -- the nebentypus of `g` is that of `F = f^σ`, namely `σ ∘ χ_f`
  have hgF : g.χ.comp (ZMod.unitsMap hRL) = F.χ.comp (ZMod.unitsMap hNL) :=
    χ_comp_unitsMap_eq_of_forall_notMem_qExpansion_coeff_eq g F hRL hNL (S := ∅) fun n _ _ ↦ by
      rw [hg n, hF, PowerSeries.coeff_map]
      rfl
  have hχ : G.χ.comp (ZMod.unitsMap hPL) = g.χ.comp (ZMod.unitsMap hRL) *
      ((ψ.ringHomComp σ).toUnitHom.comp (ZMod.unitsMap hML)) ^ 2 := by
    rw [hGχ, MonoidHom.comp_assoc, primitiveTwist_χ_comp_unitsMap f ψ hPL hNL hML, hgF, hFχ]
    ext u
    simp
  have hprime (p : ℕ) (hp : p.Prime) (hpL : p.Coprime (P * R * N * M)) :
      (qExpansion 1 G.toCuspForm).coeff p =
        ψ.ringHomComp σ p * (qExpansion 1 g.toCuspForm).coeff p := by
    rw [hG, PowerSeries.coeff_map, qExpansion_coeff_primitiveTwist f ψ hp
      (hpL.coprime_dvd_right hNL) (hpL.coprime_dvd_right hML)]
    have := hg ⟨p, hp.pos⟩
    simp only [PNat.mk_coe] at this
    simp [this]
  obtain ⟨-, hcoe⟩ := g.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist
    (ψ.ringHomComp σ) G hPL hRL hML hχ (S := ∅) fun p hp hpL _ ↦ hprime p hp hpL
  rw [← hcoe, hG, PowerSeries.coeff_map]
  rfl

/-- Twisting by a Dirichlet character is twisting by the primitive character inducing it. -/
theorem coe_primitiveTwist_character_of [NeZero M] (f : Newform N k)
    (χ : DirichletCharacter ℂ M) :
    ⇑(f.primitiveTwist (PrimitiveDirichletCharacter.of χ).character).toCuspForm =
      ⇑(f.primitiveTwist χ).toCuspForm := by
  rw [← coe_primitiveTwist_changeLevel f _ (PrimitiveDirichletCharacter.level_of_dvd χ),
    PrimitiveDirichletCharacter.changeLevel_character_of]

/-- Twisting by `ψ` and then by `ψ'` is twisting by the product `ψψ'` of primitive
characters. -/
theorem coe_primitiveTwist_primitiveTwist_character (f : Newform N k)
    (ψ ψ' : PrimitiveDirichletCharacter) :
    ⇑((f.primitiveTwist ψ.character).primitiveTwist ψ'.character).toCuspForm =
      ⇑(f.primitiveTwist (ψ * ψ').character).toCuspForm := by
  rw [coe_primitiveTwist_primitiveTwist_of_dvd f _ _ (Nat.dvd_lcm_left _ _)
    (Nat.dvd_lcm_right _ _), PrimitiveDirichletCharacter.mul_def, coe_primitiveTwist_character_of,
    DirichletCharacter.mul]

/-- **Inner twists.** `(ψ, σ)` is an inner twist of `f` when the automorphism `σ` of `ℚᵃˡᵍ` maps
the coefficient field `K_f` onto itself and the primitive twist of `f` by the primitive character
`ψ` is the Galois conjugate `f^σ`: `aₙ(primitive(f ⊗ ψ)) = σ(aₙ(f))` for every `n ≥ 1`. -/
structure IsInnerTwist (f : Newform N k) (ψ : PrimitiveDirichletCharacter)
    (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) : Prop where
  /-- `σ` maps the coefficient field onto itself. -/
  mem_coefficientField_iff (a : algebraicClosure ℚ ℂ) :
    (σ a : ℂ) ∈ CoefficientField f ↔ (a : ℂ) ∈ CoefficientField f
  /-- The coefficients of the primitive twist by `ψ` are the conjugates by `σ` of those of `f`. -/
  qExpansion_coeff_primitiveTwist (n : ℕ+) :
    (qExpansion 1 (f.primitiveTwist ψ.character).toCuspForm).coeff n =
      σ ⟨(qExpansion 1 f.toCuspForm).coeff n, f.qExpansion_coeff_mem_algebraicClosure n⟩

/-- **The identity inner twist** is `(1, id)`. -/
theorem isInnerTwist_one (f : Newform N k) : f.IsInnerTwist 1 1 where
  mem_coefficientField_iff _ := Iff.rfl
  qExpansion_coeff_primitiveTwist n := by
    rw [PrimitiveDirichletCharacter.character_one, coe_primitiveTwist_one]
    rfl

/-- **The composition law.** Applying the inner twist `(φ, τ)` and then `(ψ, σ)` gives the inner
twist `(ψ · σ(φ), σ ∘ τ)`, where `σ(φ)` is the primitive character with values conjugated by
`σ`: `f^{στ} = (f ⊗ φ)^σ = f^σ ⊗ σ(φ) = f ⊗ ψ σ(φ)`, all twists being primitive. -/
theorem IsInnerTwist.mul {f : Newform N k} {ψ φ : PrimitiveDirichletCharacter}
    {σ τ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ} (h : f.IsInnerTwist ψ σ)
    (h' : f.IsInnerTwist φ τ) : f.IsInnerTwist (ψ * σ • φ) (σ * τ) where
  mem_coefficientField_iff a :=
    (h.mem_coefficientField_iff (τ a)).trans (h'.mem_coefficientField_iff a)
  qExpansion_coeff_primitiveTwist n := by
    obtain ⟨σ', hσ'⟩ := σ.toRingEquiv.exists_ringEquiv_apply_algebraMap (Ω := ℂ)
    replace hσ' : ∀ x : algebraicClosure ℚ ℂ, σ' x = σ x := hσ'
    rw [← coe_primitiveTwist_primitiveTwist_character, PrimitiveDirichletCharacter.character_smul,
      MulChar.smul_eq_ringHomComp σ φ.character (τ := σ') hσ',
      qExpansion_coeff_primitiveTwist_ringHomComp f φ.character σ' _
        fun m ↦ (h.qExpansion_coeff_primitiveTwist m).trans (hσ' ⟨_, _⟩).symm,
      h'.qExpansion_coeff_primitiveTwist n, AlgEquiv.mul_apply]
    exact hσ' _

/-- **The inverse.** The inverse of the inner twist `(ψ, σ)` is `(σ⁻¹(ψ⁻¹), σ⁻¹)`. -/
theorem IsInnerTwist.inv {f : Newform N k} {ψ : PrimitiveDirichletCharacter}
    {σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ} (h : f.IsInnerTwist ψ σ) :
    f.IsInnerTwist (σ⁻¹ • ψ⁻¹) σ⁻¹ where
  mem_coefficientField_iff a := by
    simpa using (h.mem_coefficientField_iff (σ⁻¹ a)).symm
  qExpansion_coeff_primitiveTwist n := by
    obtain ⟨ρ, hρ⟩ := (σ⁻¹).toRingEquiv.exists_ringEquiv_apply_algebraMap (Ω := ℂ)
    replace hρ : ∀ x : algebraicClosure ℚ ℂ, ρ x = σ⁻¹ x := hρ
    rw [PrimitiveDirichletCharacter.character_smul, PrimitiveDirichletCharacter.character_inv,
      MulChar.smul_eq_ringHomComp σ⁻¹ ψ.character⁻¹ (τ := ρ) hρ,
      qExpansion_coeff_primitiveTwist_ringHomComp (f.primitiveTwist ψ.character)
        ψ.character⁻¹ ρ f fun m ↦ ?_, coe_primitiveTwist_primitiveTwist_inv]
    · exact hρ ⟨_, _⟩
    rw [h.qExpansion_coeff_primitiveTwist m, hρ, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]

/-- **The group of inner twists of a newform**: the inner twists `(ψ, σ)` of `f`, a subgroup of
the semidirect product of the group of primitive Dirichlet characters by `Gal(ℚᵃˡᵍ/ℚ)` acting on
values. The product `(ψ, σ) (φ, τ) = (ψ · σ(φ), σ ∘ τ)` applies `(φ, τ)` first. -/
noncomputable def innerTwists (f : Newform N k) :
    Subgroup (PrimitiveDirichletCharacter ⋊[MulDistribMulAction.toMulAut _ _]
      (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)) where
  carrier := {x | f.IsInnerTwist x.left x.right}
  one_mem' := f.isInnerTwist_one
  mul_mem' h h' := h.mul h'
  inv_mem' h := h.inv

/-- Membership in the group of inner twists of `f`. -/
theorem mem_innerTwists_iff (f : Newform N k)
    (x : PrimitiveDirichletCharacter ⋊[MulDistribMulAction.toMulAut _ _]
      (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)) :
    x ∈ f.innerTwists ↔ f.IsInnerTwist x.left x.right :=
  Iff.rfl

/-- **Self-twists.** `(ψ, id)` is an inner twist of `f` exactly when the primitive twist of `f`
by `ψ` is `f`. -/
theorem mk_one_mem_innerTwists_iff (f : Newform N k) (ψ : PrimitiveDirichletCharacter) :
    SemidirectProduct.mk ψ 1 ∈ f.innerTwists ↔
      ⇑(f.primitiveTwist ψ.character).toCuspForm = ⇑f.toCuspForm := by
  rw [mem_innerTwists_iff]
  refine ⟨fun h' ↦ (level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq _ f (S := ∅)
    fun n _ _ _ ↦ h'.qExpansion_coeff_primitiveTwist n).2, fun h ↦ ⟨fun _ ↦ Iff.rfl, fun n ↦ ?_⟩⟩
  rw [h]
  rfl

/-- **Self-twists are quadratic.** If the primitive twist of `f` by `ψ` is `f`, then `ψ² = 1`:
twisting by `ψ` multiplies the nebentypus by `ψ²`. -/
theorem sq_eq_one_of_coe_primitiveTwist_eq [NeZero M] {f : Newform N k}
    {ψ : DirichletCharacter ℂ M} (h : ⇑(f.primitiveTwist ψ).toCuspForm = ⇑f.toCuspForm) :
    ψ ^ 2 = 1 := by
  set P := f.primitiveTwistLevel ψ
  have hPL : P ∣ P * N * M := Dvd.intro (N * M) (by ring)
  have hNL : N ∣ P * N * M := Dvd.intro (P * M) (by ring)
  have hML : M ∣ P * N * M := Dvd.intro_left _ rfl
  have hχ := χ_comp_unitsMap_eq_of_forall_notMem_qExpansion_coeff_eq (f.primitiveTwist ψ) f hPL
    hNL (S := ∅) fun n _ _ ↦ by rw [h]
  rw [primitiveTwist_χ_comp_unitsMap f ψ hPL hNL hML] at hχ
  ext u
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hML u
  have hv := DFunLike.congr_fun hχ v
  rw [MonoidHom.mul_apply, mul_eq_left] at hv
  simpa [pow_two] using congrArg Units.val hv

/-- **Self-twists are quadratic**: an inner twist `(ψ, id)` of `f` has `ψ² = 1`. -/
theorem sq_eq_one_of_mk_one_mem_innerTwists {f : Newform N k} {ψ : PrimitiveDirichletCharacter}
    (h : SemidirectProduct.mk ψ 1 ∈ f.innerTwists) : ψ ^ 2 = 1 := by
  have := congrArg PrimitiveDirichletCharacter.of
    (sq_eq_one_of_coe_primitiveTwist_eq ((mk_one_mem_innerTwists_iff f ψ).mp h))
  rwa [pow_two, PrimitiveDirichletCharacter.of_mul, PrimitiveDirichletCharacter.of_character,
    PrimitiveDirichletCharacter.of_one, ← pow_two] at this

/-- **Quadratic self-twists are inner twists.** A nonprincipal `ψ` is a quadratic self-twist of
`f`, the CM case of Atkin–Li §§3–4, exactly when `(ψ₀, id)` is an inner twist of `f`, where `ψ₀`
is the primitive character inducing `ψ`. -/
theorem isQuadraticSelfTwist_iff_mk_one_mem_innerTwists [NeZero M] {f : Newform N k}
    {ψ : DirichletCharacter ℂ M} (hψ : ψ ≠ 1) :
    f.IsQuadraticSelfTwist ψ ↔
      SemidirectProduct.mk (PrimitiveDirichletCharacter.of ψ) 1 ∈ f.innerTwists := by
  rw [mk_one_mem_innerTwists_iff, coe_primitiveTwist_character_of]
  exact ⟨IsQuadraticSelfTwist.coe_primitiveTwist, fun h ↦
    (isQuadraticSelfTwist_iff_coe_primitiveTwist_eq hψ (sq_eq_one_of_coe_primitiveTwist_eq h)).mpr
      h⟩

end HeckeRing.GL2.Newform
