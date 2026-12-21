/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteRestriction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep

/-!
# Matrix coefficients, vacuum coefficients, and sharp data for unitary dual pairs

Let `E` be a CM field with CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, let `s`, `s′` be sign vectors on finite index types `n`, `n′`,
and let `b` be an automorphic character of `U(1)`
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters`).

For data `f, f′ ∈ 𝒮(Hom(S, T))` and `g ∈ G(s)`, the **matrix coefficient** of the pair Weil
representation `ω_{1,b}` is `c_b(f, f′; g) = ⟨f′, ω_{1,b}(g, 1) f⟩`
(`TauCeti.WeilData.weilMatrixCoeff`). For a finite point `γ ∈ G_f(n)` and a rank `M : ℕ`, the
**vacuum coefficient** is `mc_{M,b}(γ) = (b(det γ) · Δ_f(γ)^M)⁻¹`
(`TauCeti.WeilData.vacuumCoeff`), whose modulus is the `vacuumCoeffNorm`
`[Ôⁿ : Ôⁿ ∩ γ⁻¹ Ôⁿ]^{-M/2}` (`TauCeti.WeilData.norm_vacuumCoeff`).

When `f, f′` are fixed by the vacuum projection `P^A` above a set `A` of finite places,
`γ ∈ G_f(n)` is supported on `A ∪ conj A`, and `g ∈ G(s)` has finite part integral on `A`, the
compression `P^A ω_{1,b}(γ, 1)` multiplies the image of `P^A` by `mc_{|n′|,b}(γ)`, giving
`c_b(f, f′; γ g) = mc_{|n′|,b}(γ) · c_b(f, f′; g)`
(`TauCeti.WeilData.weilMatrixCoeff_ofFinite_mul`).

A datum `f` is **clean** (`TauCeti.WeilData.IsClean`) if all signs of `s` agree, or `f` is named
by a Schwartz–Bruhat function above a conjugation-free set of places whose support consists of
matrices with a left inverse at some finite place. A finite datum `f` is **sharp** for a subgroup
`J ≤ G_f(n)` off a set `S₀` of finite places with mass `c` (`TauCeti.WeilData.IsSharp`) if
`⟨f, f⟩ ≠ 0`, `f ∈ 𝒮_f`, `P^A f = f` for every `A` disjoint from `S₀`, `c_b(f, f; g)` equals
`⟨f, f⟩` on `J ∩ K₀` and `0` elsewhere among points integral off `S₀`,
`⟨f, f⟩ = [K₀ : J ∩ K₀] · c`, and `v ⊗ f` is clean for every Fock vector `v`. Sharp data force
`K₀ ∩ G_f^{S₀ᶜ ∪ conj S₀ᶜ} ≤ J` (`IsSharp.inf_supportedOn_le`), unramifiedness of `b ∘ det` off
`S₀` (`IsSharp.character_det_eq_one`), and the full factorization of `c_b(v ⊗ f, v ⊗ f; x u g)`
into archimedean, unramified vacuum, and level factors
(`IsSharp.weilMatrixCoeff_realIntegrated_mul`). The vacuum itself is sharp for `K₀` off `∅` when
all signs of `s` agree and `b ∘ det` is trivial on `K₀` (`isSharp_dataVacuum`).

## Main definitions

* `TauCeti.WeilData.vacuumCoeff`: the vacuum coefficient `(b(det γ) · Δ_f(γ)^M)⁻¹`.
* `TauCeti.WeilData.weilMatrixCoeff`: the matrix coefficient `⟨f′, ω_{1,b}(g, 1) f⟩`.
* `TauCeti.WeilData.IsClean`: cleanness of a datum on `Hom(S, T)`.
* `TauCeti.WeilData.IsSharp`: sharpness of a finite datum for a subgroup `J` off `S₀` with mass `c`.

## Main results

* `TauCeti.WeilData.norm_vacuumCoeff`: `‖mc_{M,b}(γ)‖ = [Ôⁿ : Ôⁿ ∩ γ⁻¹ Ôⁿ]^{-M/2}`.
* `TauCeti.WeilData.projOn_pairWeilRep_ofFinite_one`: `P^A ω_{1,b}(γ, 1) f = mc_{|n′|,b}(γ) • f`.
* `TauCeti.WeilData.weilMatrixCoeff_ofFinite_mul`:
  `c_b(f, f′; γ g) = mc_{|n′|,b}(γ) · c_b(f, f′; g)`.
* `TauCeti.WeilData.isSharp_dataVacuum`: the vacuum is sharp for `K₀` off `∅` when signs agree and
  `b ∘ det` is trivial on `K₀`.
* `TauCeti.WeilData.IsSharp.inf_supportedOn_le`: `K₀ ∩ G_f^{S₀ᶜ ∪ conj S₀ᶜ} ≤ J`.
* `TauCeti.WeilData.IsSharp.character_det_eq_one`: `b(det k) = 1` for
  `k ∈ K₀ ∩ G_f^{S₀ᶜ ∪ conj S₀ᶜ}`.
* `TauCeti.WeilData.IsSharp.weilMatrixCoeff_realIntegrated_mul`: factorization of
  `c_b(v ⊗ f, v ⊗ f; x u g)`.

## Attribution

Adapted from `New.SiegelWeil.weilMatrixCoeff`, `New.SiegelWeil.IsClean`, `New.SiegelWeil.IsSharp`,
`New.SiegelWeil.weilMatrixCoeff_mul` in `grh/src/Lib/SiegelWeil/RallisInner/Doubling.lean` and
`New.SiegelWeil.IsSharp.inf_supportedOn_le`, `New.SiegelWeil.IsSharp.isUnramifiedOn`,
`New.SiegelWeil.IsSharp.weilMatrixCoeff_integrated_mul` in
`grh/src/Lib/SiegelWeil/RallisInner/SharpData.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).

## References

* S. Rallis, *Injectivity properties of liftings associated to Weil representations*,
  Compositio Math. 52 (1984), 139–169.
* J.-S. Li, *Non-vanishing theorems for the cohomology of certain arithmetic quotients*,
  J. Reine Angew. Math. 428 (1992), 177–217.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-! ### Vacuum coefficients -/

/-- The **vacuum coefficient** `mc_{M,b}(γ) = (b(det γ) · Δ_f(γ)^M)⁻¹` of a finite unitary
element `γ ∈ G_f(n)` for exponent `M : ℕ` and automorphic character `b` of `U(1)`. -/
def vacuumCoeff (M : ℕ) (b : normOneAutomorphicCharacters E) (γ : finiteAdelicUnitaryGroup E n) :
    ℂ :=
  ((b.val ⟨(finiteAdelicUnitaryGroup.detNormOne E n γ : IdeleGroup (𝓞 E) E),
      mem_normOneIdeles_iff.2
        (MonoidHom.mem_ker.1 (finiteAdelicUnitaryGroup.detNormOne E n γ).property)⟩
    : ℂ) * W.finMultiplier (γ : GL n 𝔸ᶠ[E]) ^ M)⁻¹

/-- The defining formula of `vacuumCoeff`. -/
theorem vacuumCoeff_def (M : ℕ) (b : normOneAutomorphicCharacters E)
    (γ : finiteAdelicUnitaryGroup E n) :
    W.vacuumCoeff M b γ =
      ((b.val ⟨(finiteAdelicUnitaryGroup.detNormOne E n γ : IdeleGroup (𝓞 E) E),
        mem_normOneIdeles_iff.2
          (MonoidHom.mem_ker.1 (finiteAdelicUnitaryGroup.detNormOne E n γ).property)⟩ : ℂ) *
        W.finMultiplier (γ : GL n 𝔸ᶠ[E]) ^ M)⁻¹ :=
  (rfl)

/-- The vacuum coefficient at the identity is `1`. -/
@[simp]
theorem vacuumCoeff_one (M : ℕ) (b : normOneAutomorphicCharacters E) :
    W.vacuumCoeff M b (1 : finiteAdelicUnitaryGroup E n) = 1 := by
  have h1 : (⟨(finiteAdelicUnitaryGroup.detNormOne E n (1 : finiteAdelicUnitaryGroup E n) :
      IdeleGroup (𝓞 E) E), mem_normOneIdeles_iff.2
        (MonoidHom.mem_ker.1 (finiteAdelicUnitaryGroup.detNormOne E n 1).property)⟩ :
      normOneIdeles (maximalRealSubfield E) E) = 1 := by
    refine Subtype.ext ?_
    simp
  rw [vacuumCoeff_def, h1, map_one, Units.val_one, OneMemClass.coe_one, finMultiplier_one,
    one_pow, mul_one, inv_one]

/-- The vacuum coefficient never vanishes. -/
theorem vacuumCoeff_ne_zero (M : ℕ) (b : normOneAutomorphicCharacters E)
    (γ : finiteAdelicUnitaryGroup E n) : W.vacuumCoeff M b γ ≠ 0 := by
  rw [vacuumCoeff_def]
  exact inv_ne_zero (mul_ne_zero (Units.ne_zero _) (pow_ne_zero M (W.finMultiplier_ne_zero _)))

/-- The modulus of `vacuumCoeff` equals `finiteAdelicUnitaryGroup.vacuumCoeffNorm`. -/
theorem norm_vacuumCoeff (M : ℕ) (b : normOneAutomorphicCharacters E)
    (γ : finiteAdelicUnitaryGroup E n) :
    ‖W.vacuumCoeff M b γ‖ = finiteAdelicUnitaryGroup.vacuumCoeffNorm M γ := by
  rw [vacuumCoeff_def, norm_inv, norm_mul, norm_val_apply_normOneAutomorphicCharacters, one_mul,
    norm_pow, finiteAdelicUnitaryGroup.vacuumCoeffNorm_def,
    ← W.norm_finMultiplier_sq_eq_relIndexLattice γ]
  have hpos : 0 < ‖W.finMultiplier (γ : GL n 𝔸ᶠ[E])‖ := norm_pos_iff.2 (W.finMultiplier_ne_zero _)
  rw [← Real.rpow_natCast ‖W.finMultiplier (γ : GL n 𝔸ᶠ[E])‖ 2,
    ← Real.rpow_mul hpos.le, neg_div, mul_neg, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Real.rpow_neg hpos.le, Real.rpow_natCast]

/-- On the integral subgroup `K₀`, the vacuum coefficient reduces to `b(det γ)⁻¹`. -/
theorem vacuumCoeff_eq_inv_of_mem_integralAdelicUnitaryGroup (M : ℕ)
    (b : normOneAutomorphicCharacters E) {γ : finiteAdelicUnitaryGroup E n}
    (hγ : γ ∈ integralAdelicUnitaryGroup E n) :
    W.vacuumCoeff M b γ =
      (b.val ⟨(finiteAdelicUnitaryGroup.detNormOne E n γ : IdeleGroup (𝓞 E) E),
        mem_normOneIdeles_iff.2
          (MonoidHom.mem_ker.1 (finiteAdelicUnitaryGroup.detNormOne E n γ).property)⟩ : ℂ)⁻¹ := by
  rw [vacuumCoeff_def, W.finMultiplier_eq_one_of_mem hγ, one_pow, mul_one]

/-! ### Matrix coefficients and vacuum-projection laws -/

section MatrixCoeff

variable (s : n → ℤˣ) (s' : n' → ℤˣ) (b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **matrix coefficient** `c_b(f, f′; g) = ⟨f′, ω_{1,b}(g, 1) f⟩` of the pair Weil
representation `ω_{1,b}` on `𝒮(Hom(S, T))`. -/
def weilMatrixCoeff (f f' : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) : ℂ :=
  ReproducingModel.innerSL f' (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f)

/-- The defining formula of `weilMatrixCoeff`. -/
theorem weilMatrixCoeff_def (f f' : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) :
    W.weilMatrixCoeff s s' b h₄ h₇ f f' g =
      ReproducingModel.innerSL f' (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f) :=
  (rfl)

/-- At the identity `1 ∈ G(s)`, the matrix coefficient is the inner product `⟨f′, f⟩`. -/
@[simp]
theorem weilMatrixCoeff_one (f f' : W.spaceOfData (pairSigns s' s)) :
    W.weilMatrixCoeff s s' b h₄ h₇ f f' 1 = ReproducingModel.innerSL f' f := by
  rw [weilMatrixCoeff_def]
  have h1 : ((1 : adelicUnitaryGroup E s), (1 : adelicUnitaryGroup E s')) = 1 := rfl
  rw [h1, map_one]
  rfl

/-- If `γ ∈ G_f(n)` is supported on `A ∪ conj A` and `P^A f = f`, then
`P^A ω_{1,b}((1, γ), 1) f = mc_{|n′|,b}(γ) • f`. -/
theorem projOn_pairWeilRep_ofFinite_one {A : Set (HeightOneSpectrum (𝓞 E))}
    {γ : finiteAdelicUnitaryGroup E n}
    (hγ : γ ∈ finiteAdelicUnitaryGroup.supportedOn E n (A ∪ conjPlace ⁻¹' A))
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) A f = f) :
    W.projOn (pairSigns s' s) A
        (W.pairWeilRep s s' 1 b h₄ h₇ (adelicUnitaryGroup.ofFinite E s γ, 1) f) =
      W.vacuumCoeff (Fintype.card n') b γ • f := by
  set γHom : finiteAdelicUnitaryGroup E (n' × n) :=
    adelicUnitaryGroup.finitePart E (pairSigns s' s)
      (adelicUnitaryGroup.onHom E s s'
        (adelicUnitaryGroup.ofFinite E s γ, adelicUnitaryGroup.ofFinite E s' 1))
  have hcoe : ((γHom : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      (1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ
        (((γ⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])ᵀ := by
    simp [γHom]
  have hsupp : γHom ∈ finiteAdelicUnitaryGroup.supportedOn E (n' × n) (A ∪ conjPlace ⁻¹' A) := by
    rw [finiteAdelicUnitaryGroup.mem_supportedOn_iff]
    intro w hw
    have hγinv : γ⁻¹ ∈ finiteAdelicUnitaryGroup.supportedOn E n (A ∪ conjPlace ⁻¹' A) :=
      Subgroup.inv_mem _ hγ
    have hγw := finiteAdelicUnitaryGroup.mem_supportedOn_iff.1 hγinv w hw
    refine Units.ext (Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_)
    rw [finiteAdelicUnitaryGroup.proj_apply, hcoe]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
      Units.val_one]
    by_cases hij : i₁ = j₁
    · subst hij
      have hji := congr_arg
        (fun m : GL n (w.adicCompletion E) ↦ (m : Matrix n n (w.adicCompletion E)) j₂ i₂) hγw
      rw [finiteAdelicUnitaryGroup.proj_apply, Units.val_one] at hji
      simpa [Matrix.one_apply, eq_comm] using hji
    · simp [hij]
  have hmult : W.finMultiplier (γHom : GL (n' × n) 𝔸ᶠ[E]) =
      conj (W.finMultiplier (γ : GL n 𝔸ᶠ[E])) ^ Fintype.card n' := by
    have hcoe' : ((γHom : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
        (1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ
          (((Matrix.GeneralLinearGroup.transposeMulEquiv n ((γ : GL n 𝔸ᶠ[E])⁻¹)).unop :
            GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := hcoe
    rw [W.finMultiplier_eq_pow_of_eq_one_kronecker hcoe', W.finMultiplier_transpose,
      W.finMultiplier_coe_inv]
  have hof : adelicUnitaryGroup.onHom E s s' (adelicUnitaryGroup.ofFinite E s γ, 1) =
      adelicUnitaryGroup.ofFinite E (pairSigns s' s) γHom := by
    rw [← map_one (adelicUnitaryGroup.ofFinite E s')]
    exact (adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite (E := E) (s := s) (s' := s')
      γ 1).symm
  have hdet : adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s γ) =
      ⟨(finiteAdelicUnitaryGroup.detNormOne E n γ : IdeleGroup (𝓞 E) E),
        mem_normOneIdeles_iff.2
          (MonoidHom.mem_ker.1 (finiteAdelicUnitaryGroup.detNormOne E n γ).property)⟩ :=
    Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite γ)
  rw [pairWeilRep_apply, map_smul, hof, W.projOn_dataWeilRep_ofFinite h₄ h₇ hsupp hf,
    smul_smul, pairCharacter_apply, hmult, map_pow, Complex.conj_conj, Units.val_mul,
    Units.val_inv_eq_inv_val, hdet, vacuumCoeff_def, _root_.mul_inv_rev, mul_comm]
  simp

/-- **Unramified factorization of matrix coefficients.** If `f, f′` are fixed by `P^A`,
`γ ∈ G_f(n)` is supported on `A ∪ conj A`, and `g ∈ G(s)` has finite part integral on `A`, then
`c_b(f, f′; γ g) = mc_{|n′|,b}(γ) · c_b(f, f′; g)`. -/
theorem weilMatrixCoeff_ofFinite_mul {A : Set (HeightOneSpectrum (𝓞 E))}
    {f f' : W.spaceOfData (pairSigns s' s)}
    (hf : W.projOn (pairSigns s' s) A f = f) (hf' : W.projOn (pairSigns s' s) A f' = f')
    {γ : finiteAdelicUnitaryGroup E n}
    (hγ : γ ∈ finiteAdelicUnitaryGroup.supportedOn E n (A ∪ conjPlace ⁻¹' A))
    {g : adelicUnitaryGroup E s}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n A) :
    W.weilMatrixCoeff s s' b h₄ h₇ f f' (adelicUnitaryGroup.ofFinite E s γ * g) =
      W.vacuumCoeff (Fintype.card n') b γ * W.weilMatrixCoeff s s' b h₄ h₇ f f' g := by
  have hgf : W.projOn (pairSigns s' s) A (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f) =
      W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f := by
    rw [← W.pairWeilRep_one_projOn 1 b h₄ h₇ hg f, hf]
  have hprod : (adelicUnitaryGroup.ofFinite E s γ * g, (1 : adelicUnitaryGroup E s')) =
      (adelicUnitaryGroup.ofFinite E s γ, 1) * (g, 1) := by
    ext <;> simp
  calc W.weilMatrixCoeff s s' b h₄ h₇ f f' (adelicUnitaryGroup.ofFinite E s γ * g)
      = ReproducingModel.innerSL (W.projOn (pairSigns s' s) A f')
          (W.pairWeilRep s s' 1 b h₄ h₇ (adelicUnitaryGroup.ofFinite E s γ, 1)
            (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f)) := by
        rw [weilMatrixCoeff_def, hf', hprod, map_mul]
        rfl
    _ = ReproducingModel.innerSL f'
          (W.projOn (pairSigns s' s) A
            (W.pairWeilRep s s' 1 b h₄ h₇ (adelicUnitaryGroup.ofFinite E s γ, 1)
              (W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f))) :=
        W.innerSL_projOn f' _
    _ = W.vacuumCoeff (Fintype.card n') b γ * W.weilMatrixCoeff s s' b h₄ h₇ f f' g := by
        rw [W.projOn_pairWeilRep_ofFinite_one s s' b h₄ h₇ hγ hgf, map_smul, smul_eq_mul,
          weilMatrixCoeff_def]

end MatrixCoeff

/-! ### Clean data and sharp data -/

/-- A datum `f ∈ 𝒮(Hom(S, T))` is **clean** if all signs of `s` are equal, or `f` is obtained by
applying the Schrödinger operator of a Schwartz–Bruhat function `Ψ` above a conjugation-free set
`A` of finite places such that at some finite place `w`, every matrix in the support of `Ψ` has a
left inverse at `w`. -/
def IsClean (s : n → ℤˣ) (s' : n' → ℤˣ) (f : W.spaceOfData (pairSigns s' s)) : Prop :=
  (∀ i j, s i = s j) ∨
    ∃ (A : Set (HeightOneSpectrum (𝓞 E)))
      (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
      (Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ) (hΨ : IsSchwartzBruhatAbove A Ψ)
      (f₀ : W.spaceOfData (pairSigns s' s)) (w : HeightOneSpectrum (𝓞 E)),
      f = W.schrodingerOp (pairSigns s' s) hc
        ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀ ∧
      ∀ y : n' × n → 𝔸ᶠ[E], Ψ y ≠ 0 →
        ∃ L : Matrix n n' (w.adicCompletion E),
          L * (Matrix.of (Function.curry y)).map (proj E w) = 1

/-- Characterization of `IsClean` by its defining disjunction. -/
theorem isClean_iff {s : n → ℤˣ} {s' : n' → ℤˣ} {f : W.spaceOfData (pairSigns s' s)} :
    W.IsClean s s' f ↔
      (∀ i j, s i = s j) ∨
        ∃ (A : Set (HeightOneSpectrum (𝓞 E)))
          (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
          (Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ) (hΨ : IsSchwartzBruhatAbove A Ψ)
          (f₀ : W.spaceOfData (pairSigns s' s)) (w : HeightOneSpectrum (𝓞 E)),
          f = W.schrodingerOp (pairSigns s' s) hc
            ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀ ∧
          ∀ y : n' × n → 𝔸ᶠ[E], Ψ y ≠ 0 →
            ∃ L : Matrix n n' (w.adicCompletion E),
              L * (Matrix.of (Function.curry y)).map (proj E w) = 1 :=
  Iff.rfl

/-- Every datum is clean when all signs of `s` are equal. -/
theorem isClean_of_forall_eq {s : n → ℤˣ} {s' : n' → ℤˣ} (hs : ∀ i j, s i = s j)
    (f : W.spaceOfData (pairSigns s' s)) : W.IsClean s s' f :=
  Or.inl hs

/-- A datum obtained by applying the Schrödinger operator of a Schwartz–Bruhat function above a
conjugation-free set of places whose support consists of matrices with a left inverse at some
finite place is clean. -/
theorem isClean_of_schrodingerOp {s : n → ℤˣ} {s' : n' → ℤˣ}
    {A : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove A Ψ)
    (f₀ : W.spaceOfData (pairSigns s' s)) (w : HeightOneSpectrum (𝓞 E))
    (hL : ∀ y : n' × n → 𝔸ᶠ[E], Ψ y ≠ 0 →
      ∃ L : Matrix n n' (w.adicCompletion E),
        L * (Matrix.of (Function.curry y)).map (proj E w) = 1) :
    W.IsClean s s' (W.schrodingerOp (pairSigns s' s) hc
      ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀) :=
  Or.inr ⟨A, hc, Ψ, hΨ, f₀, w, rfl, hL⟩

section Sharp

variable [DecidableEq (InfinitePlace E)]

open scoped Classical in
/-- A datum `f ∈ 𝒮(Hom(S, T))` is **sharp** for a subgroup `J ≤ G_f(n)` off a set `S₀` of finite
places with mass `c : ℝ`, relative to `b`, if `⟨f, f⟩ ≠ 0`, `f ∈ 𝒮_f`, `P^A f = f` for every `A`
disjoint from `S₀`, `c_b(f, f; g)` is `⟨f, f⟩` on `J ∩ K₀` and `0` elsewhere among points integral
off `S₀`, `⟨f, f⟩ = [K₀ : J ∩ K₀] · c`, and `v ⊗ f` is clean for every Fock vector `v`. -/
structure IsSharp (s : n → ℤˣ) (s' : n' → ℤˣ) (b : normOneAutomorphicCharacters E)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (J : Subgroup (finiteAdelicUnitaryGroup E n)) (S₀ : Set (HeightOneSpectrum (𝓞 E)))
    (c : ℝ) (f : W.spaceOfData (pairSigns s' s)) : Prop where
  inner_self_ne_zero : ReproducingModel.innerSL f f ≠ 0
  mem_finitePart : f ∈ W.finitePart (pairSigns s' s)
  projOn_eq : ∀ A : Set (HeightOneSpectrum (𝓞 E)), Disjoint A S₀ →
    W.projOn (pairSigns s' s) A f = f
  weilMatrixCoeff_ofFinite_eq : ∀ g : finiteAdelicUnitaryGroup E n,
    g ∈ finiteAdelicUnitaryGroup.integralOn E n S₀ᶜ →
      W.weilMatrixCoeff s s' b h₄ h₇ f f (adelicUnitaryGroup.ofFinite E s g) =
        if g ∈ J ⊓ integralAdelicUnitaryGroup E n then ReproducingModel.innerSL f f else 0
  mass_eq : ReproducingModel.innerSL f f =
    (((J ⊓ integralAdelicUnitaryGroup E n).relIndex (integralAdelicUnitaryGroup E n) : ℕ) : ℂ) *
      (c : ℂ)
  isClean_realIntegrated :
    ∀ v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)),
      W.IsClean s s' (W.realIntegrated (pairSigns s' s) v f)

variable {s : n → ℤˣ} {s' : n' → ℤˣ} {b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  {J : Subgroup (finiteAdelicUnitaryGroup E n)} {S₀ : Set (HeightOneSpectrum (𝓞 E))}
  {c : ℝ} {f : W.spaceOfData (pairSigns s' s)}

/-- The vacuum is sharp for `K₀` off `∅` with mass `1` whenever all signs of `s` agree and
`b ∘ det` is trivial on `K₀`. -/
theorem isSharp_dataVacuum (hs : ∀ i j, s i = s j)
    (hb : ∀ g ∈ integralAdelicUnitaryGroup E n,
      (b.val (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g)) : ℂ) = 1) :
    W.IsSharp s s' b h₄ h₇ (integralAdelicUnitaryGroup E n) ∅ 1
      (W.dataVacuum (pairSigns s' s)) where
  inner_self_ne_zero := by
    rw [W.innerSL_dataVacuum, W.dataVacuum_eq, ReproducingModel.vacuum_apply_zero]
    exact one_ne_zero
  mem_finitePart := W.dataVacuum_mem_finitePart (pairSigns s' s)
  projOn_eq A _ := W.projOn_dataVacuum
  weilMatrixCoeff_ofFinite_eq g hg := by
    have hK : g ∈ integralAdelicUnitaryGroup E n := by
      simpa [Set.compl_empty, finiteAdelicUnitaryGroup.integralOn_univ] using hg
    have hhomK : adelicUnitaryGroup.finitePart E (pairSigns s' s)
        (adelicUnitaryGroup.onHom E s s'
          (adelicUnitaryGroup.ofFinite E s g, adelicUnitaryGroup.ofFinite E s' 1)) ∈
          integralAdelicUnitaryGroup E (n' × n) :=
      adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup
        (E := E) (s := s) (s' := s') hK (one_mem _)
    have hof : adelicUnitaryGroup.onHom E s s' (adelicUnitaryGroup.ofFinite E s g, 1) =
        adelicUnitaryGroup.ofFinite E (pairSigns s' s)
          (adelicUnitaryGroup.finitePart E (pairSigns s' s)
            (adelicUnitaryGroup.onHom E s s'
              (adelicUnitaryGroup.ofFinite E s g, adelicUnitaryGroup.ofFinite E s' 1))) := by
      rw [← map_one (adelicUnitaryGroup.ofFinite E s')]
      exact (adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite (E := E) (s := s) (s' := s')
        g 1).symm
    simp only [inf_idem, hK, ↓reduceIte]
    rw [weilMatrixCoeff_def, pairWeilRep_apply, pairCharacter_apply, Units.val_mul,
      Units.val_inv_eq_inv_val, hb g hK, inv_one, hof,
      W.dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup h₄ h₇ hhomK]
    simp
  mass_eq := by
    rw [W.innerSL_dataVacuum, W.dataVacuum_eq, ReproducingModel.vacuum_apply_zero, inf_idem,
      Subgroup.relIndex_self]
    simp
  isClean_realIntegrated v := W.isClean_of_forall_eq hs _

variable {W}

/-- Every real insertion `v ⊗ f` of a sharp datum is fixed by `P^A` for `A` disjoint from `S₀`. -/
theorem IsSharp.projOn_realIntegrated_eq (hf : W.IsSharp s s' b h₄ h₇ J S₀ c f)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    {A : Set (HeightOneSpectrum (𝓞 E))} (hA : Disjoint A S₀) :
    W.projOn (pairSigns s' s) A (W.realIntegrated (pairSigns s' s) v f) =
      W.realIntegrated (pairSigns s' s) v f := by
  rw [W.projOn_realIntegrated, hf.projOn_eq A hA]

/-- If `f` is sharp for `J` off `S₀`, then `K₀ ∩ G_f^{S₀ᶜ ∪ conj S₀ᶜ} ≤ J`. -/
theorem IsSharp.inf_supportedOn_le (hf : W.IsSharp s s' b h₄ h₇ J S₀ c f) :
    integralAdelicUnitaryGroup E n ⊓
        finiteAdelicUnitaryGroup.supportedOn E n (S₀ᶜ ∪ conjPlace ⁻¹' S₀ᶜ) ≤ J := by
  intro k ⟨hkK, hkS⟩
  have hkint : k ∈ finiteAdelicUnitaryGroup.integralOn E n S₀ᶜ :=
    finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S₀ᶜ hkK
  have hmc : W.weilMatrixCoeff s s' b h₄ h₇ f f (adelicUnitaryGroup.ofFinite E s k) =
      W.vacuumCoeff (Fintype.card n') b k * ReproducingModel.innerSL f f := by
    have h := W.weilMatrixCoeff_ofFinite_mul s s' b h₄ h₇
      (hf.projOn_eq S₀ᶜ disjoint_compl_left) (hf.projOn_eq S₀ᶜ disjoint_compl_left)
      hkS (g := 1) (by simp)
    simpa [mul_one] using h
  have hne : W.weilMatrixCoeff s s' b h₄ h₇ f f (adelicUnitaryGroup.ofFinite E s k) ≠ 0 := by
    rw [hmc]
    exact mul_ne_zero (W.vacuumCoeff_ne_zero _ _ _) hf.inner_self_ne_zero
  rw [hf.weilMatrixCoeff_ofFinite_eq k hkint] at hne
  by_contra hkJ
  have hnot : k ∉ J ⊓ integralAdelicUnitaryGroup E n := fun h ↦ hkJ h.1
  simp [hnot] at hne

/-- If `f` is sharp for `J` off `S₀`, then `b(det k) = 1` for every
`k ∈ K₀ ∩ G_f^{S₀ᶜ ∪ conj S₀ᶜ}`. -/
theorem IsSharp.character_det_eq_one (hf : W.IsSharp s s' b h₄ h₇ J S₀ c f)
    {k : finiteAdelicUnitaryGroup E n} (hkK : k ∈ integralAdelicUnitaryGroup E n)
    (hkS : k ∈ finiteAdelicUnitaryGroup.supportedOn E n (S₀ᶜ ∪ conjPlace ⁻¹' S₀ᶜ)) :
    (b.val (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) : ℂ) = 1 := by
  have hkJ : k ∈ J := hf.inf_supportedOn_le ⟨hkK, hkS⟩
  have hkint : k ∈ finiteAdelicUnitaryGroup.integralOn E n S₀ᶜ :=
    finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S₀ᶜ hkK
  have h1 := hf.weilMatrixCoeff_ofFinite_eq k hkint
  simp only [Subgroup.mem_inf, hkJ, hkK, and_self, ↓reduceIte] at h1
  have h2 : W.weilMatrixCoeff s s' b h₄ h₇ f f (adelicUnitaryGroup.ofFinite E s k) =
      W.vacuumCoeff (Fintype.card n') b k * ReproducingModel.innerSL f f := by
    have h := W.weilMatrixCoeff_ofFinite_mul s s' b h₄ h₇
      (hf.projOn_eq S₀ᶜ disjoint_compl_left) (hf.projOn_eq S₀ᶜ disjoint_compl_left)
      hkS (g := 1) (by simp)
    simpa [mul_one] using h
  have hvac : W.vacuumCoeff (Fintype.card n') b k = 1 := by
    have heq : W.vacuumCoeff (Fintype.card n') b k * ReproducingModel.innerSL f f =
        1 * ReproducingModel.innerSL f f := by
      rw [one_mul, ← h2, h1]
    exact mul_right_cancel₀ hf.inner_self_ne_zero heq
  have hdet : adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k) =
      ⟨(finiteAdelicUnitaryGroup.detNormOne E n k : IdeleGroup (𝓞 E) E),
        mem_normOneIdeles_iff.2
          (MonoidHom.mem_ker.1 (finiteAdelicUnitaryGroup.detNormOne E n k).property)⟩ :=
    Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite k)
  rw [W.vacuumCoeff_eq_inv_of_mem_integralAdelicUnitaryGroup _ _ hkK, ← hdet, inv_eq_one] at hvac
  exact hvac

open scoped Classical in
/-- **Factorization of matrix coefficients for sharp data.** If `f` is sharp for `J` off `S₀` and
`b` has weight `γ′`, then for every Fock vector `v`, real point `x`, finite point
`u ∈ G_f^{S₀ᶜ ∪ conj S₀ᶜ}`, and finite point `g` integral off `S₀`,
`c_b(v ⊗ f, v ⊗ f; x u g) = ⟨v, Ω(x) v⟩ · mc_{|n′|,b}(u) · (if g ∈ J ∩ K₀ then ⟨f, f⟩ else 0)`. -/
theorem IsSharp.weilMatrixCoeff_realIntegrated_mul (hf : W.IsSharp s s' b h₄ h₇ J S₀ c f)
    {γ γ' : InfinitePlace E → ℤ}
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
        (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (x : infiniteAdelicUnitaryGroup E s)
    {u : finiteAdelicUnitaryGroup E n}
    (hu : u ∈ finiteAdelicUnitaryGroup.supportedOn E n (S₀ᶜ ∪ conjPlace ⁻¹' S₀ᶜ))
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n S₀ᶜ) :
    W.weilMatrixCoeff s s' b h₄ h₇
        (W.realIntegrated (pairSigns s' s) v f) (W.realIntegrated (pairSigns s' s) v f)
        (adelicUnitaryGroup.ofInfinite E s x * adelicUnitaryGroup.ofFinite E s u *
          adelicUnitaryGroup.ofFinite E s g) =
      ReproducingModel.innerSL v (realPairWeil Φ s s' γ γ' (x, 1) v) *
        W.vacuumCoeff (Fintype.card n') b u *
        if g ∈ J ⊓ integralAdelicUnitaryGroup E n then ReproducingModel.innerSL f f else 0 := by
  have h1a : ∀ t : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E t.val = 1 →
        ((1 : normOneAutomorphicCharacters E).val t : ℂ) = Φ.normOneWeightCharacter 0 t := by
    intro t _
    rw [Φ.coe_normOneWeightCharacter_apply]
    simp
  set ug := adelicUnitaryGroup.ofFinite E s u * adelicUnitaryGroup.ofFinite E s g
  have hinf : adelicUnitaryGroup.infinitePart E s (adelicUnitaryGroup.ofInfinite E s x * ug) =
      x := by
    simp [ug]
  have hfin : adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofInfinite E s x * ug) =
      u * g := by
    simp [ug]
  have hpair := W.pairWeilRep_realIntegrated (1 : normOneAutomorphicCharacters E) b h₄ h₇ h1a hb
    (adelicUnitaryGroup.ofInfinite E s x * ug, (1 : adelicUnitaryGroup E s')) v f
  have hreal_indep : realPairWeil Φ s s' 0 γ' (x, 1) v = realPairWeil Φ s s' γ γ' (x, 1) v := by
    simp [realPairWeil_apply, Fock.piPairWeil_def, Fock.piPairCharacter_apply,
      Fock.pairCharacter_apply]
  have hfinmem : W.pairWeilRep s s' 1 b h₄ h₇ (ug, 1) f ∈ W.finitePart (pairSigns s' s) := by
    have hof : adelicUnitaryGroup.onHom E s s' (ug, 1) =
        adelicUnitaryGroup.ofFinite E (pairSigns s' s)
          (adelicUnitaryGroup.finitePart E (pairSigns s' s)
            (adelicUnitaryGroup.onHom E s s'
              (adelicUnitaryGroup.ofFinite E s (u * g), adelicUnitaryGroup.ofFinite E s' 1))) := by
      rw [← map_one (adelicUnitaryGroup.ofFinite E s')]
      simpa [ug, map_mul] using
        (adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite (E := E) (s := s) (s' := s')
          (u * g) 1).symm
    rw [pairWeilRep_apply, hof]
    exact Submodule.smul_mem _ _ (W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇ _ hf.mem_finitePart)
  rw [weilMatrixCoeff_def, mul_assoc, hpair, hinf, hfin, map_one, map_one, map_one, hreal_indep,
    map_mul, W.innerSL_realIntegrated,
    W.projReal_eq_self_of_mem_finitePart _ hf.mem_finitePart,
    W.projReal_eq_self_of_mem_finitePart _ hfinmem, ← weilMatrixCoeff_def,
    W.weilMatrixCoeff_ofFinite_mul s s' b h₄ h₇
      (hf.projOn_eq S₀ᶜ disjoint_compl_left) (hf.projOn_eq S₀ᶜ disjoint_compl_left)
      hu (by simpa using hg),
    hf.weilMatrixCoeff_ofFinite_eq g hg, mul_assoc]

end Sharp

end TauCeti.WeilData
