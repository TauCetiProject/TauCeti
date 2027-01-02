/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Tannaka
public import TauCeti.NumberTheory.ModularForms.Adelization.Hecke.Cosets
public import TauCeti.NumberTheory.ModularForms.Adelization.Nebentypus
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
public import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
public import TauCeti.NumberTheory.ModularForms.UnitaryEigenvalue
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime
import TauCeti.NumberTheory.ModularForms.SlashActionRat
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Factor
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Hecke operators on adelic lifts

Let `p` be a prime and `K_p = GL₂(ℤ_p)`. The operator `R_p` on functions on `GL₂(𝔸)` is the action
by right translation of the double coset `K_p diag(p, 1) K_p`, placed at `p`, where `K_p` has
volume one. On functions that are right invariant under `K_p` it is the sum

`(R_p φ)(x) = φ(x diag(1, p)_p) + ∑_{0 ≤ b < p} φ(x !![p, b; 0, 1]_p)`.

Let `f` be a modular form of weight `k` for `Γ₁(N)` with `p ∤ N`, and let `φ_f` be its adelization,
which is normalized by the unitary slash. The classical operator `T_p` is normalized by the slash
with the factor `(det g)^{k-1}`. The comparison is

`R_p φ_f = p^{1-k/2} φ_{T_p f}`.

It holds at every level that contains `K₁(N)` and whose component at `p` lies in `K_p`, and for
every character of the level that is trivial on `K₁(N)`: in particular at the level `K₀(N)` for
forms with nebentypus, and at the level `K₁(N)` for all forms for `Γ₁(N)`. So if `T_p f = a_p f`,
then the eigenvalue of `p^{-1/2} R_p` on `φ_f` is `a_p / p^{(k-1)/2}`, the unitary normalization of
`a_p`.

The representatives of the local cosets can be chosen to be the images of the rational matrices
`(p⁻¹ γ)⁻¹`, for `γ` the representatives of the classical operator. Left invariance under `p⁻¹ γ`
moves the translation at `p` to the real place, where it is the slash by `γ`, and to the other
finite places, where it lies in `K₁(N)`.

## Main definitions

* `TauCeti.AdelicGL2.finiteRightTranslation`: the representation of `GL₂(𝔸ᶠ)` on functions on
  `GL₂(𝔸)` by right translation.
* `TauCeti.AdelicGL2.rightTranslationAt v`: the representation of `GL₂(ℚ_v)` on functions on
  `GL₂(𝔸)` by right translation.
* `TauCeti.AdelicGL2.heckeOperator hp`: the operator `R_p`.

## Main results

* `TauCeti.AdelicGL2.heckeOperator_apply`: the sum over the `p + 1` cosets.
* `TauCeti.AdelicGL2.IsAdelicLift.apply_mul_ofFinite_ofAdicCompletionGL`: an adelic lift of level
  prime to `p` is right invariant under `K_p`.
* `TauCeti.AdelicGL2.heckeOperator_adelize`: `R_p φ_f = p^{1-k/2} φ_{T_p f}` at a level that
  contains `K₁(N)` and is integral at `p`; `TauCeti.AdelicGL2.heckeOperator_adelize_level0` and
  `TauCeti.AdelicGL2.heckeOperator_adelize_level1` are the cases of `K₀(N)` and `K₁(N)`, for
  modular forms and cusp forms at once.
* `TauCeti.AdelicGL2.hecke_adelize`, `TauCeti.AdelicGL2.hecke_adelize_cuspForm`: the case of the
  level `K₀(N)` and of forms with nebentypus.
* `TauCeti.AdelicGL2.hecke_adelize_Gamma1`, `TauCeti.AdelicGL2.hecke_adelize_cuspForm_Gamma1`: the
  case of the level `K₁(N)`, with no condition on the diamond operators.
* `TauCeti.AdelicGL2.IsAdelicLift.smul_heckeOperator_eq_unitaryEigenvalue_smul`: the eigenvalue of
  `p^{-1/2} R_p` is `TauCeti.unitaryEigenvalue k p a_p`, which is `a_p / p^{(k-1)/2}`.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf),
  §6.4, Lemma 6.19 and Remark 6.20.
-/

public noncomputable section

open CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField Rat.HeightOneSpectrum
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

/-! ### Right translation by finite adelic matrices -/

/-- The representation of `GL₂(𝔸ᶠ)` on the functions on `GL₂(𝔸)` by right translation: `g` acts by
`φ ↦ (x ↦ φ(x g))`. -/
def finiteRightTranslation :
    Representation ℂ (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) :=
  (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := GL (Fin 2) (AdeleRing ℤ ℚ))).comp ofFinite

/-- The value of a right translate. -/
@[simp]
theorem finiteRightTranslation_apply (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    finiteRightTranslation g φ x = φ (x * ofFinite g) :=
  (rfl)

/-- The representation of `GL₂(ℚ_v)` on the functions on `GL₂(𝔸)` by right translation: `g` acts by
`φ ↦ (x ↦ φ(x g_v))`, with `g_v` the matrix `g` placed at `v`. -/
def rightTranslationAt (v : HeightOneSpectrum ℤ) :
    Representation ℂ (GL (Fin 2) (v.adicCompletion ℚ)) (GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) :=
  finiteRightTranslation.comp (ofAdicCompletionGL ℚ v)

/-- The restriction of `finiteRightTranslation` to `GL₂(ℚ_v)` is `rightTranslationAt v`. -/
@[simp]
theorem finiteRightTranslation_comp_ofAdicCompletionGL (v : HeightOneSpectrum ℤ) :
    MonoidHom.comp finiteRightTranslation (ofAdicCompletionGL ℚ v) = rightTranslationAt v :=
  (rfl)

/-- The value of a right translate. -/
@[simp]
theorem rightTranslationAt_apply (v : HeightOneSpectrum ℤ) (g : GL (Fin 2) (v.adicCompletion ℚ))
    (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    rightTranslationAt v g φ x = φ (x * ofFinite (ofAdicCompletionGL ℚ v g)) :=
  (rfl)

variable {p : ℕ} (hp : p.Prime)

/-! ### The operator `R_p` -/

/-- The **Hecke operator `R_p`** on functions on `GL₂(𝔸)`: the double coset operator of
`K_p diag(p, 1) K_p`, `K_p = GL₂(ℤ_p)`, for right translation at the place `p`. It is the action of
the characteristic function of the double coset for the Haar measure with `vol K_p = 1` on the
functions that are right invariant under `K_p`. -/
def heckeOperator : Module.End ℂ (GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) :=
  (rightTranslationAt (primePlace hp)).doubleCosetOperator
    (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2))
    (GeneralLinearGroup.diagonal ![primeUnit _ hp, 1])

/-- The defining equation of `heckeOperator`. -/
theorem heckeOperator_def :
    heckeOperator hp = (rightTranslationAt (primePlace hp)).doubleCosetOperator
      (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
      (GeneralLinearGroup.diagonal ![primeUnit _ hp, 1]) :=
  (rfl)

section Invariant

variable {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- A function right invariant under `K_p` is a fixed vector of `K_p` for right translation. -/
private theorem mem_weightSpace_of_forall_apply_mul
    (hφ : ∀ g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2),
      ∀ x, φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g)) = φ x) :
    φ ∈ Representation.weightSpace ((rightTranslationAt (primePlace hp)).comp
      (HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2)).subtype) 1 :=
  Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.mpr fun g hg ↦ funext fun x ↦ by
    rw [rightTranslationAt_apply, hφ g hg x]

/-- **`R_p` as a sum over cosets**: on a function `φ` that is right invariant under
`K_p = GL₂(ℤ_p)`, `(R_p φ)(x) = φ(x diag(1, p)_p) + ∑_{0 ≤ b < p} φ(x !![p, b; 0, 1]_p)`. -/
theorem heckeOperator_apply
    (hφ : ∀ g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2),
      ∀ x, φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g)) = φ x)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    heckeOperator hp φ x =
      φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp)
        (GeneralLinearGroup.diagonal ![1, primeUnit _ hp]))) +
      ∑ b : Fin p, φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp)
        (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
            ((b : ℕ) : (primePlace hp).adicCompletion ℚ) *
          GeneralLinearGroup.diagonal ![primeUnit _ hp, 1]))) := by
  rw [heckeOperator_def, Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_diagonal_primeUnit hp) (mem_weightSpace_of_forall_apply_mul hp hφ),
    finsum_eq_sum_of_fintype, Fintype.sum_option]
  simp only [Pi.add_apply, Finset.sum_apply, Option.elim_none, Option.elim_some,
    rightTranslationAt_apply]

-- The algebra structure is that of the adic completion, as in `isCosetSystem_inv_heckeRep`.
attribute [-instance] DivisionRing.toRatAlgebra in
/-- `R_p` as a sum over the rational representatives of the cosets. -/
private theorem heckeOperator_apply_eq_sum_heckeRep
    (hφ : ∀ g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2),
      ∀ x, φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g)) = φ x)
    (σ : SL(2, ℤ)) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    heckeOperator hp φ x = ∑ o : Option (Fin p), φ (x * ofFinite
      (ofAdicCompletionGL ℚ (primePlace hp)
        (GeneralLinearGroup.map (algebraMap ℚ ((primePlace hp).adicCompletion ℚ))
          (heckeRep hp σ o)⁻¹))) := by
  rw [heckeOperator_def, Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_inv_heckeRep hp σ) (mem_weightSpace_of_forall_apply_mul hp hφ),
    finsum_eq_sum_of_fintype, Finset.sum_apply]
  simp only [rightTranslationAt_apply]

/-- `R_p` preserves the functions that are right invariant under `K_p`. -/
theorem heckeOperator_apply_mul_of_mem_integralGL
    (hφ : ∀ g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2),
      ∀ x, φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g)) = φ x)
    {g : GL (Fin 2) ((primePlace hp).adicCompletion ℚ)}
    (hg : g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2)) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    heckeOperator hp φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g)) =
      heckeOperator hp φ x := by
  have h := Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.mp
    (Representation.doubleCosetOperator_apply_mem_weightSpace
      (GeneralLinearGroup.diagonal ![primeUnit _ hp, 1])
      (mem_weightSpace_of_forall_apply_mul hp hφ)) g hg
  rw [← heckeOperator_def hp] at h
  exact (rightTranslationAt_apply (primePlace hp) g (heckeOperator hp φ) x).symm.trans
    (congrFun h x)

end Invariant

/-- `R_p` commutes with composition with a map `T` that commutes with right translation at `p`. -/
private theorem heckeOperator_comp
    {T : GL (Fin 2) (AdeleRing ℤ ℚ) → GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hT : ∀ g z, T (z * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g)) =
      T z * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g))
    (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    heckeOperator hp (fun z ↦ φ (T z)) x = heckeOperator hp φ (T x) := by
  have h := Representation.doubleCosetOperator_apply_map
    (ρ := rightTranslationAt (primePlace hp)) (ρ' := rightTranslationAt (primePlace hp))
    (K := HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2))
    (g := GeneralLinearGroup.diagonal ![primeUnit _ hp, 1])
    (LinearMap.funLeft ℂ ℂ T) (fun g _ ψ ↦ by
      funext z
      simp only [LinearMap.funLeft_apply, rightTranslationAt_apply, hT]) φ
  rw [← heckeOperator_def hp] at h
  exact (congrFun h x).symm

/-- `R_p` commutes with left translations. -/
theorem heckeOperator_comp_mul_left (y : GL (Fin 2) (AdeleRing ℤ ℚ))
    (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    heckeOperator hp (fun z ↦ φ (y * z)) x = heckeOperator hp φ (y * x) :=
  heckeOperator_comp hp (fun _ _ ↦ (mul_assoc _ _ _).symm) φ x

/-- `R_p` commutes with right translation by a finite adelic matrix with component `1` at `p`. -/
theorem heckeOperator_comp_mul_ofFinite {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hu : GeneralLinearGroup.map (proj ℚ (primePlace hp) :
      FiniteAdeleRing ℤ ℚ →+* (primePlace hp).adicCompletion ℚ) u = 1)
    (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    heckeOperator hp (fun z ↦ φ (z * ofFinite u)) x = heckeOperator hp φ (x * ofFinite u) := by
  -- `u` commutes with every matrix placed at `p`
  have hcomm (g : GL (Fin 2) ((primePlace hp).adicCompletion ℚ)) :
      Commute u (ofAdicCompletionGL ℚ (primePlace hp) g) :=
    commute_of_forall_map_proj_eq_one_or fun w ↦ by
      rcases eq_or_ne w (primePlace hp) with rfl | hw
      · exact Or.inl hu
      · exact Or.inr (map_proj_ofAdicCompletionGL_of_ne hw g)
  exact heckeOperator_comp hp (T := (· * ofFinite u)) (fun g z ↦ by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, (hcomm g).eq]) φ x

/-- **`R_p` preserves level and character.** Let `φ` transform by `η` under right translation by
`J`, where `J` contains `K_p = GL₂(ℤ_p)` and `η` is trivial on `K_p`. Then `R_p φ` transforms by
`η` under the elements of `J` whose component at `p` lies in `K_p`. -/
theorem heckeOperator_apply_mul_ofFinite {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    {η : J →* ℂˣ} {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (hJ : ∀ g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2), ∃ w : J,
        (w : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = ofAdicCompletionGL ℚ (primePlace hp) g ∧ η w = 1)
    (h : ∀ (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (u : J), φ (x * ofFinite u) = η u * φ x) {u : J}
    (hu : GeneralLinearGroup.map (proj ℚ (primePlace hp) :
        FiniteAdeleRing ℤ ℚ →+* (primePlace hp).adicCompletion ℚ) u ∈
      HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2)) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    heckeOperator hp φ (x * ofFinite u) = η u * heckeOperator hp φ x := by
  -- split `u` into its component at `p`, the element `w` of `J`, and `u w⁻¹`, which is `1` at `p`
  obtain ⟨w, hw, hηw⟩ := hJ _ hu
  have hone : GeneralLinearGroup.map (proj ℚ (primePlace hp) :
      FiniteAdeleRing ℤ ℚ →+* (primePlace hp).adicCompletion ℚ)
        ((u * w⁻¹ : J) : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hw, map_mul, map_inv,
      map_proj_ofAdicCompletionGL_self, mul_inv_cancel]
  have hφ : (fun z ↦ φ (z * ofFinite ((u * w⁻¹ : J) : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) =
      (η u : ℂ) • φ := by
    funext z
    rw [h, map_mul, map_inv, hηw, inv_one, mul_one, Pi.smul_apply, smul_eq_mul]
  have hx : x * ofFinite (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) =
      x * ofFinite ((u * w⁻¹ : J) : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) *
        ofFinite (w : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) := by
    rw [mul_assoc, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
  rw [hx, hw, heckeOperator_apply_mul_of_mem_integralGL hp (fun g hg z ↦ ?_) hu,
    ← heckeOperator_comp_mul_ofFinite hp hone, hφ, map_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨w', hw', hηw'⟩ := hJ g hg
  rw [← hw', h, hηw', Units.val_one, one_mul]

/-! ### The comparison with the classical operator -/

section Comparison

/-- The unitary slash by `p⁻¹ γ` is `p^{1-k/2}` times the slash by `γ`: the scalar `p⁻¹` acts
trivially and `det γ = p`. -/
private theorem unitarySlash_map_heckeRep (k : ℤ) (σ : SL(2, ℤ)) (o : Option (Fin p))
    (f : ℍ → ℂ) :
    unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) (heckeRep hp σ o)) f =
      (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) • (f ∣[k] primeRep σ p o) := by
  have hs : GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (GeneralLinearGroup.scalar (Fin 2) (primeUnit ℚ hp)) =
        GeneralLinearGroup.scalar (Fin 2) (primeUnit ℝ hp) := by
    rw [GeneralLinearGroup.map_scalar]
    exact congrArg _ (Units.ext (by simp))
  have hinv : unitarySlash k (GeneralLinearGroup.scalar (Fin 2) (primeUnit ℝ hp))⁻¹ f = f := by
    rw [← map_inv]
    refine unitarySlash_scalar k ?_ f
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  rw [heckeRep_def, map_mul, map_inv, hs, unitarySlash_mul, hinv, unitarySlash_def,
    ← ModularForm.rat_slash, GeneralLinearGroup.val_det_map, val_det_primeRep hp.pos, map_natCast,
    Nat.abs_cast]

variable {N : ℕ} (hpN : p.Coprime N)

include hpN in
/-- For `p ∤ N`, the matrices of `GL₂(ℤ_p)` placed at `p` lie in `K₁(N)`. -/
theorem ofAdicCompletionGL_mem_level1
    {g : GL (Fin 2) ((primePlace hp).adicCompletion ℚ)}
    (hg : g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2)) :
    ofAdicCompletionGL ℚ (primePlace hp) g ∈ level1 ℚ (Ideal.span {(N : ℤ)}) := by
  rw [← Subgroup.mem_comap, comap_ofAdicCompletionGL_level1_of_not_le ℚ
    (not_span_le_asIdeal_primePlace hp hpN)]
  -- `algebraMap 𝒪_p ℚ_p` is by definition the inclusion of the valuation subring
  exact hg

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ}
  {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

include hpN in
/-- **Adelic lifts are right invariant under `K_p = GL₂(ℤ_p)`** for `p ∤ N`, at a level containing
`K₁(N)` with a character trivial on `K₁(N)`. This is the hypothesis of `heckeOperator_apply` and
`heckeOperator_apply_mul_of_mem_integralGL`. -/
theorem IsAdelicLift.apply_mul_ofFinite_ofAdicCompletionGL {f : ℍ → ℂ}
    (hJ₁ : level1 ℚ (Ideal.span {(N : ℤ)}) ≤ J)
    (hη : ∀ u : J, (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) →
      η u = 1) (h : IsAdelicLift J η k f φ) {g : GL (Fin 2) ((primePlace hp).adicCompletion ℚ)}
    (hg : g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
      ((primePlace hp).adicCompletion ℚ) (Fin 2)) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    φ (x * ofFinite (ofAdicCompletionGL ℚ (primePlace hp) g)) = φ x := by
  have hmem := ofAdicCompletionGL_mem_level1 hp hpN hg
  rw [h.mul_ofFinite x ⟨_, hJ₁ hmem⟩, hη _ hmem, Units.val_one, one_mul]

/-- **`R_p` on adelic lifts.** Let `J` contain `K₁(N)` and have its component at `p` in
`K_p = GL₂(ℤ_p)`, let `η` be a character of `J` that is trivial on `K₁(N)`, and let `p ∤ N`. If
`φ` is an adelic lift of `f`, then `R_p φ` is an adelic lift of `p^{1-k/2} ∑_γ f ∣[k] γ`, where `γ`
runs over the `p + 1` representatives of the classical operator `T_p`. -/
theorem IsAdelicLift.heckeOperator_sum_primeRep {f : ℍ → ℂ}
    (hJ₁ : level1 ℚ (Ideal.span {(N : ℤ)}) ≤ J)
    (hJp : ∀ u : J, GeneralLinearGroup.map (proj ℚ (primePlace hp) :
        FiniteAdeleRing ℤ ℚ →+* (primePlace hp).adicCompletion ℚ) u ∈
      HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
    (hη : ∀ u : J, (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) →
      η u = 1) (h : IsAdelicLift J η k f φ) :
    IsAdelicLift J η k ((((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
      ∑ o : Option (Fin p), f ∣[k] primeRep (gamma0Twist N p hpN) p o) (heckeOperator hp φ) := by
  have hJ (g : GL (Fin 2) ((primePlace hp).adicCompletion ℚ))
      (hg : g ∈ HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2)) : ∃ w : J,
      (w : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = ofAdicCompletionGL ℚ (primePlace hp) g ∧
        η w = 1 := by
    have hmem := ofAdicCompletionGL_mem_level1 hp hpN hg
    exact ⟨⟨_, hJ₁ hmem⟩, rfl, hη _ hmem⟩
  refine ⟨fun γ x ↦ ?_, fun x u ↦ heckeOperator_apply_mul_ofFinite hp hJ h.mul_ofFinite (hJp u) x,
    fun g hg ↦ ?_⟩
  · have hγ : (fun z ↦ φ (ofRat γ * z)) = φ := funext (h.ofRat_mul γ)
    rw [← heckeOperator_comp_mul_left, hγ]
  · refine Eq.trans ?_ (unitarySlash_apply_of_det_pos k hg _ UpperHalfPlane.I)
    rw [heckeOperator_apply_eq_sum_heckeRep hp
        (fun _ ↦ h.apply_mul_ofFinite_ofAdicCompletionGL hp hpN hJ₁ hη) (gamma0Twist N p hpN),
      unitarySlash_smul k hg, unitarySlash_sum, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have hmem := map_heckeRep_mul_ofAdicCompletionGL_mem_level1 hp hpN o
    rw [h.apply_ofReal_mul_ofFinite (val_det_heckeRep_pos hp _ o) hg (hJ₁ hmem),
      hη ⟨_, hJ₁ hmem⟩ hmem, Units.val_one, one_mul, unitarySlash_map_heckeRep hp,
      unitarySlash_smul k hg, Pi.smul_apply]

variable [NeZero N] {F : Type*} [FunLike F ℍ ℂ]
  [SlashInvariantFormClass F ((Gamma1 N).map (mapGL ℝ)) k]

include hpN in
/-- **`R_p` lifts `p^{1-k/2} T_p`**, at a level `J` that contains `K₁(N)` and whose component at
`p` lies in `GL₂(ℤ_p)`, with a character trivial on `K₁(N)`. The classical operator is
stated as the slash sum of its double coset, which is the function underlying both
`HeckeRing.GL2.heckeTNat` and `HeckeRing.GL2.heckeTCuspNat`. -/
theorem IsAdelicLift.heckeOperator_heckeSlashSum (hJ₁ : level1 ℚ (Ideal.span {(N : ℤ)}) ≤ J)
    (hJp : ∀ u : J, GeneralLinearGroup.map (proj ℚ (primePlace hp) :
        FiniteAdeleRing ℤ ℚ →+* (primePlace hp).adicCompletion ℚ) u ∈
      HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
    (hη : ∀ u : J, (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) →
      η u = 1) (f : F) (h : IsAdelicLift J η k f φ) :
    IsAdelicLift J η k ((((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
      heckeSlashSum k (diagCosetGamma1 N p) ⇑f) (heckeOperator hp φ) := by
  rw [heckeSlashSum_diagCosetGamma1_eq_sum_primeRep k hp hpN f]
  exact h.heckeOperator_sum_primeRep hp hpN hJ₁ hJp hη

/-- A level containing `K₁(N)`, `N ≥ 1`, is open. -/
private theorem isOpen_of_level1_le (hJ₁ : level1 ℚ (Ideal.span {(N : ℤ)}) ≤ J) :
    IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
  Subgroup.isOpen_mono hJ₁
    (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))

omit [NeZero N] in
/-- The determinants of a level containing `K₁(N)` contain the everywhere-integral units. -/
private theorem integralUnits_le_map_det_of_level1_le
    (hJ₁ : level1 ℚ (Ideal.span {(N : ℤ)}) ≤ J) :
    integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det :=
  (map_det_level1 ℚ _).ge.trans (Subgroup.map_mono hJ₁)

include hpN in
/-- **`R_p φ_f = p^{1-k/2} φ_{T_p f}`** at a level `J` that contains `K₁(N)` and whose
component at `p` lies in `GL₂(ℤ_p)`, for `p ∤ N` and a character of `J` trivial on `K₁(N)`. -/
theorem heckeOperator_adelize (hJ₁ : level1 ℚ (Ideal.span {(N : ℤ)}) ≤ J)
    (hJp : ∀ u : J, GeneralLinearGroup.map (proj ℚ (primePlace hp) :
        FiniteAdeleRing ℤ ℚ →+* (primePlace hp).adicCompletion ℚ) u ∈
      HeckeRing.GLn.integralGL ((primePlace hp).adicCompletionIntegers ℚ)
        ((primePlace hp).adicCompletion ℚ) (Fin 2))
    (hη : ∀ u : J, (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) ∈ level1 ℚ (Ideal.span {(N : ℤ)}) →
      η u = 1) (f : F) (hf : ⇑f ∈ levelFunctions J η k) :
    heckeOperator hp (adelize J η k f) = (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
      adelize J η k (heckeSlashSum k (diagCosetGamma1 N p) ⇑f) := by
  have hL := (adelize_isAdelicLift hf).heckeOperator_heckeSlashSum hp hpN hJ₁ hJp hη f
  have hc : (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _).ne'
  have hT : heckeSlashSum k (diagCosetGamma1 N p) ⇑f ∈ levelFunctions J η k :=
    (Submodule.smul_mem_iff _ hc).mp hL.mem_levelFunctions
  exact hL.unique (isOpen_of_level1_le hJ₁) (integralUnits_le_map_det_of_level1_le hJ₁)
    ((adelize_isAdelicLift hT).smul _)

include hpN in
/-- **`R_p φ_f = p^{1-k/2} φ_{T_p f}` at level `K₀(N)`**, for `p ∤ N` and `f` in the character space
of `χ`, with the character `u ↦ χ(d_u)⁻¹` of `K₀(N)`. -/
theorem heckeOperator_adelize_level0 {χ : (ZMod N)ˣ →* ℂˣ} (f : F)
    (hf : ⇑f ∈ functionCharSpace k χ) :
    heckeOperator hp (adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f) =
      (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k
          (heckeSlashSum k (diagCosetGamma1 N p) ⇑f) :=
  heckeOperator_adelize hp hpN (level1_le_level0 ℚ _)
    (fun u ↦ map_proj_mem_range_of_mem_level0 u.property (primePlace hp))
    (fun _ hu ↦ levelCharacter_eq_one_of_mem_level1 N χ hu) f
    (isAdelicLift_of_mem_functionCharSpace hf).mem_levelFunctions

include hpN in
/-- **`R_p φ_f = p^{1-k/2} φ_{T_p f}` at level `K₁(N)`**, for `p ∤ N` and every slash-invariant form
`f` for `Γ₁(N)`, with the trivial character of `K₁(N)`. -/
theorem heckeOperator_adelize_level1 (f : F) :
    heckeOperator hp (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) =
      (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
        adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k
          (heckeSlashSum k (diagCosetGamma1 N p) ⇑f) :=
  heckeOperator_adelize hp hpN le_rfl
    (fun u ↦ map_proj_mem_range_of_mem_level1 u.property (primePlace hp)) (fun _ _ ↦ by simp) f
    (isAdelicLift_slashInvariantForm_Gamma1 f).mem_levelFunctions

include hpN in
/-- **Hecke operators and adelization, with nebentypus.** For a modular form `f` of weight `k`,
level `N` and nebentypus `χ`, and a prime `p ∤ N`, `R_p φ_f = p^{1-k/2} φ_{T_p f}`, for the
adelization at level `K₀(N)` with character `u ↦ χ(d_u)⁻¹`. -/
theorem hecke_adelize {χ : (ZMod N)ˣ →* ℂˣ} {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) :
    heckeOperator hp (adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f) =
      (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k
          (heckeTNat k p (_hn := ⟨hp.ne_zero⟩) f) := by
  rw [coe_heckeTNat]
  exact heckeOperator_adelize_level0 hp hpN f
    ((coe_mem_functionCharSpace_iff k χ f).mpr hf)

include hpN in
/-- For a cusp form `f` of weight `k`, level `N` and nebentypus `χ`, and a prime `p ∤ N`,
`R_p φ_f = p^{1-k/2} φ_{T_p f}`. -/
theorem hecke_adelize_cuspForm {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    heckeOperator hp (adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f) =
      (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k
          (heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f) := by
  rw [coe_heckeTCuspNat]
  exact heckeOperator_adelize_level0 hp hpN f
    ((coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace k χ f).mpr hf)

include hpN in
/-- **Hecke operators and adelization at level `K₁(N)`**: for every modular form `f` for `Γ₁(N)`,
with no condition on the diamond operators, `R_p φ_f = p^{1-k/2} φ_{T_p f}` for `p ∤ N`. -/
theorem hecke_adelize_Gamma1 (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    heckeOperator hp (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) =
      (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
        adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k
          (heckeTNat k p (_hn := ⟨hp.ne_zero⟩) f) := by
  rw [coe_heckeTNat]
  exact heckeOperator_adelize_level1 hp hpN f

include hpN in
/-- For every cusp form `f` for `Γ₁(N)` and every prime `p ∤ N`, `R_p φ_f = p^{1-k/2} φ_{T_p f}`,
for the adelization at level `K₁(N)`. -/
theorem hecke_adelize_cuspForm_Gamma1 (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    heckeOperator hp (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) =
      (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) •
        adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k
          (heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f) := by
  rw [coe_heckeTCuspNat]
  exact heckeOperator_adelize_level1 hp hpN f

/-! ### Eigenvalues -/

include hpN in
/-- **The eigenvalue of `R_p`**: if `T_p f = a f`, then `R_p φ = p^{1-k/2} a φ` for an adelic lift
`φ` of `f` at the level `K₁(N)`, `p ∤ N`. By `IsAdelicLift.level1_of_level0` this applies to
lifts at the level `K₀(N)` with nebentypus, and by `IsAdelicLift.mono_of_forall_eq_one` to lifts at
any larger level with a character trivial on `K₁(N)`. -/
theorem IsAdelicLift.heckeOperator_eq_smul (f : F)
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ) {a : ℂ}
    (ha : heckeSlashSum k (diagCosetGamma1 N p) ⇑f = a • ⇑f) :
    heckeOperator hp φ = ((((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) * a) • φ := by
  have hL := h.heckeOperator_heckeSlashSum hp hpN le_rfl
    (fun u ↦ map_proj_mem_range_of_mem_level1 u.property (primePlace hp)) (fun _ _ ↦ by simp) f
  rw [ha, smul_smul] at hL
  exact hL.unique (isOpen_of_level1_le le_rfl) (integralUnits_le_map_det_of_level1_le le_rfl)
    (h.smul _)

include hpN in
/-- **The unitary eigenvalue**: if `T_p f = a f`, then `p^{-1/2} R_p` acts on an adelic lift of `f`
at the level `K₁(N)` by `a / p^{(k-1)/2}`. -/
theorem IsAdelicLift.smul_heckeOperator_eq_unitaryEigenvalue_smul (f : F)
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ) {a : ℂ}
    (ha : heckeSlashSum k (diagCosetGamma1 N p) ⇑f = a • ⇑f) :
    (((p : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • heckeOperator hp φ = unitaryEigenvalue k p a • φ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hexp : (-(1 / 2) : ℝ) + (1 - (k : ℝ) / 2) = -(((k : ℝ) - 1) / 2) := by ring
  rw [h.heckeOperator_eq_smul hp hpN f ha, smul_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add hp0, hexp, Real.rpow_neg hp0.le, Complex.ofReal_inv,
    unitaryEigenvalue_def, div_eq_inv_mul a]

/-- **The eigenvalues of an eigenform away from the level**: `p^{-1/2} R_p` acts on the
adelization of `f` by `a_p / p^{(k-1)/2}`, for `p ∤ N` and `a_p` the eigenvalue of `T_p`. -/
theorem smul_heckeOperator_adelize_eigenformAwayFromLevel (f : EigenformAwayFromLevel N k) :
    (((p : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • heckeOperator hp
        (adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N f.χ) k f.toCuspForm) =
      unitaryEigenvalue k p (f.eigenvalue ⟨p, hp.pos⟩ hpN) •
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N f.χ) k f.toCuspForm := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine (isAdelicLift_of_mem_functionCharSpace
    ((coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace k f.χ f.toCuspForm).mpr
      f.mem_charSpace)).level1_of_level0
      |>.smul_heckeOperator_eq_unitaryEigenvalue_smul hp hpN f.toCuspForm ?_
  rw [← coe_heckeTCuspNat, f.heckeTCuspNat_eq_eigenvalue_smul hp hpN, FunLike.coe_smul]

include hpN in
/-- **The eigenvalues of a full eigenform** at the primes `p ∤ N`: `p^{-1/2} R_p` acts on the
adelization of `f` by `a_p / p^{(k-1)/2}`. -/
theorem smul_heckeOperator_adelize_eigenform (f : Eigenform N k) :
    (((p : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) • heckeOperator hp
        (adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N f.χ) k f.toCuspForm) =
      unitaryEigenvalue k p (f.eigenvalue ⟨p, hp.pos⟩) •
        adelize (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N f.χ) k f.toCuspForm := by
  simpa only [Eigenform.toEigenformAwayFromLevel_eigenvalue f ⟨p, hp.pos⟩ hpN,
    Eigenform.toEigenformAwayFromLevel_χ, Eigenform.toEigenformAwayFromLevel_toCuspForm] using
    smul_heckeOperator_adelize_eigenformAwayFromLevel hp hpN f.toEigenformAwayFromLevel

end Comparison

end AdelicGL2

end TauCeti
