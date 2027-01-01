/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Verma
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Comparison

/-!
# Indecomposability and non-integrability of Verma modules

Let `M(λ)` be the Verma module of the quantized enveloping algebra `U` of a Cartan datum of any
symmetrizable type, with highest vector `m_λ`, and let `q ≠ 0`. Since `M(λ)` is free of rank one
over the half `f`, an idempotent endomorphism maps `m_λ` to `x⁻ m_λ` for an idempotent `x` of `f`.
The degree-zero part of `f` consists of the scalars, so `x` is `0` or `1`: Verma modules are
indecomposable, also when `q` is a root of unity.

If `⟨λ, hᵢ⟩ = n ≥ 0`, then `Fᵢ^(n+1) m_λ` is killed by every `Eⱼ`, so it gives a `U`-linear map
`M(λ - (n+1) αᵢ) → M(λ)`, which is not surjective. When `θᵢ^(n+1)` has nonzero norm for Lusztig's
form, for instance for generic `qᵢ`, the map is nonzero. Then its image has no complement, so `M(λ)`
is not semisimple. For generic `q` the map is injective. In particular, for generic `q`, the
Verma module `M(0)` of `U_q(sl₂)` contains a copy of `M(-α)` without a complement. The quotient of
`M(λ)` by the image is integrable along `i`, that is, `Eᵢ` and `Fᵢ` act locally nilpotently on it,
if `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i`, for instance for generic `q`.

If all powers of `θᵢ` have nonzero norm for some `i`, for instance for generic `qᵢ`, then no power
of `Fᵢ` kills `m_λ`, so `M(λ)` is not integrable, whatever `λ` is. In particular it does not lie in
Kashiwara's category `O_int`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.singularHom`: the map
  `M(λ - (n+1) αᵢ) → M(λ)` that sends the highest vector to `Fᵢ^(n+1) m_λ`, for `⟨λ, hᵢ⟩ = n`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.isIndecomposableModule`: `M(λ)` is
  indecomposable for `q ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.not_isCompl_range_singularHom_of_norm_ne_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.not_isCompl_range_singularHom`: the image of
  `singularHom` has no complement when `q ≠ 0` and `θᵢ^(n+1)` has nonzero norm, for instance for
  generic `qᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.isIntegrableAlong_quotient_range_singularHom`: for
  `⟨λ, hᵢ⟩ = n ≥ 0`, the quotient of `M(λ)` by the image of `singularHom` is integrable along `i`,
  if `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i`.
* `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.singularHom_injective`: `singularHom` is injective
  for generic `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.not_isIntegrable_of_norm_ne_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.not_isIntegrable`: `M(λ)` is not integrable, so it
  is not in `O_int` (`not_inOint_of_norm_ne_zero`, `not_inOint`), when `q ≠ 0` and all powers of
  some `θᵢ` have nonzero norm, for instance for generic `qᵢ`.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapters 2 and 5.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra.VermaModule

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)

local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)

/-! ### Indecomposability -/

/-- **Verma modules are indecomposable** for `q ≠ 0`, also when `q` is a root of unity. -/
theorem isIndecomposableModule (hq : q ≠ 0) (lam : X) :
    IsIndecomposableModule (QuantizedEnvelopingAlgebra D q) (VermaModule D q lam) := by
  have := nontrivial_of_ne _ 0 (vermaVector_ne_zero (D := D) hq lam)
  refine isIndecomposableModule_of_forall_isIdempotentElem fun φ hφ => ?_
  -- `φ(m_λ) = x⁻ m_λ` for an element `x` of the half, which is idempotent because `φ` is.
  obtain ⟨x, hx⟩ := (negativeHalfEquiv hq lam).surjective (φ (vermaVector D q lam))
  rw [negativeHalfEquiv_apply] at hx
  have hx2 : IsIdempotentElem x := (negativeHalfEquiv hq lam).injective <| by
    rw [negativeHalfEquiv_apply, negativeHalfEquiv_apply, map_mul, mul_smul, hx, ← map_smul, hx]
    exact LinearMap.congr_fun hφ _
  refine ((isIdempotentElem_half_iff _ _).mp hx2).imp (fun h => hom_ext ?_) fun h => hom_ext ?_
  · rw [← hx, h, map_zero, zero_smul, LinearMap.zero_apply]
  · rw [← hx, h, map_one, one_smul, one_apply_eq_self]

/-! ### Powers of `Fᵢ` on the highest vector -/

/-- `Fᵢⁿ m_λ ≠ 0` in `M(λ)` when `q ≠ 0` and `θᵢⁿ` has nonzero norm for Lusztig's form. -/
theorem f_pow_smul_vermaVector_ne_zero_of_norm_ne_zero (hq : q ≠ 0) {i : ι} {n : ℕ}
    (h : freePairing (cartanBraiding D q) (FreeAlgebra.ι K i ^ n) (FreeAlgebra.ι K i ^ n) ≠ 0) :
    f D q i ^ n • vermaVector D q lam ≠ 0 := by
  simpa only [negativeHalfEquiv_apply, map_pow, negativeHalf_generator] using
    (negativeHalfEquiv hq lam).map_ne_zero_iff.mpr
      (halfGenerator_pow_ne_zero _ (cartanBraiding_symm D q) h)

/-- No power of `Fᵢ` kills the highest vector of `M(λ)`, for `qᵢ` generic. -/
theorem f_pow_smul_vermaVector_ne_zero {i : ι}
    (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (n : ℕ) :
    f D q i ^ n • vermaVector D q lam ≠ 0 :=
  f_pow_smul_vermaVector_ne_zero_of_norm_ne_zero
    ((pow_ne_zero_iff (D.symmetrizer_pos i).ne').mp hi.ne_zero)
    (freePairing_ι_pow_ι_pow_ne_zero D hi n)

/-- **`M(λ)` is not integrable**, for any weight `λ`, when `q ≠ 0` and all powers of `θᵢ` have
nonzero norm for Lusztig's form, for some `i`: `Fᵢ` does not act locally nilpotently. -/
theorem not_isIntegrable_of_norm_ne_zero (hq : q ≠ 0) {i : ι}
    (h : ∀ n : ℕ,
      freePairing (cartanBraiding D q) (FreeAlgebra.ι K i ^ n) (FreeAlgebra.ι K i ^ n) ≠ 0)
    (lam : X) : ¬ IsIntegrable D q (VermaModule D q lam) := fun hint =>
  let ⟨n, hn⟩ := hint.exists_pow_f_smul_eq_zero i (vermaVector D q lam)
  f_pow_smul_vermaVector_ne_zero_of_norm_ne_zero hq (h n) hn

/-- `M(λ)` is not in Kashiwara's category `O_int`, for any weight `λ`, when `q ≠ 0` and all powers
of `θᵢ` have nonzero norm for Lusztig's form, for some `i`. -/
theorem not_inOint_of_norm_ne_zero (hq : q ≠ 0) {i : ι}
    (h : ∀ n : ℕ,
      freePairing (cartanBraiding D q) (FreeAlgebra.ι K i ^ n) (FreeAlgebra.ι K i ^ n) ≠ 0)
    (lam : X) : ¬ InOint D q (VermaModule D q lam) := fun hO =>
  not_isIntegrable_of_norm_ne_zero hq h lam hO.isIntegrable

/-- `M(λ)` is not integrable, for any weight `λ`, when `qᵢ` is generic for some `i`. -/
theorem not_isIntegrable {i : ι} (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (lam : X) :
    ¬ IsIntegrable D q (VermaModule D q lam) :=
  not_isIntegrable_of_norm_ne_zero ((pow_ne_zero_iff (D.symmetrizer_pos i).ne').mp hi.ne_zero)
    (freePairing_ι_pow_ι_pow_ne_zero D hi) lam

/-- `M(λ)` is not in Kashiwara's category `O_int`, for any weight `λ`, when `qᵢ` is generic for
some `i`. -/
theorem not_inOint {i : ι} (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (lam : X) :
    ¬ InOint D q (VermaModule D q lam) := fun h =>
  not_isIntegrable hi lam h.isIntegrable

/-! ### The submodule generated by a singular vector -/

section Singular

variable {i : ι} {n : ℕ}

/-- The `U`-linear map `M(λ - (n+1) αᵢ) → M(λ)` given by the singular vector `Fᵢ^(n+1) m_λ`, for
`⟨λ, hᵢ⟩ = n`. -/
noncomputable def singularHom (hn : D.coweight lam i = n) :
    VermaModule D q (lam - (n + 1) • D.root i) →ₗ[QuantizedEnvelopingAlgebra D q]
      VermaModule D q lam :=
  lift (f D q i ^ (n + 1) • vermaVector D q lam)
    (f_pow_smul_mem_weightSpace vermaVector_mem_weightSpace i (n + 1))
    (e_smul_f_pow_succ_smul_eq_zero vermaVector_mem_weightSpace e_smul_vermaVector hn)

@[simp]
theorem singularHom_vermaVector (hn : D.coweight lam i = n) :
    singularHom (q := q) hn (vermaVector D q _) = f D q i ^ (n + 1) • vermaVector D q lam :=
  lift_vermaVector ..

/-- The image of `singularHom` is the submodule generated by `Fᵢ^(n+1) m_λ`. -/
theorem range_singularHom (hn : D.coweight lam i = n) :
    LinearMap.range (singularHom (q := q) hn) =
      Submodule.span (QuantizedEnvelopingAlgebra D q)
        {f D q i ^ (n + 1) • vermaVector D q lam} := by
  rw [LinearMap.range_eq_map, ← span_vermaVector, Submodule.map_span_singleton,
    singularHom_vermaVector]

/-- For `⟨λ, hᵢ⟩ = n ≥ 0`, the quotient of `M(λ)` by the submodule generated by `Fᵢ^(n+1) m_λ`,
which is the image of `singularHom`, is integrable along `i`, if `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every
`j ≠ i` (for instance if `q` is generic). -/
theorem isIntegrableAlong_quotient_range_singularHom
    (hfac : ∀ j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (hn : D.coweight lam i = n) :
    IsIntegrableAlong D q
      (VermaModule D q lam ⧸ LinearMap.range (singularHom (q := q) hn)) {i} := by
  set N := LinearMap.range (singularHom (q := q) hn)
  refine isIntegrableAlong_of_span_singleton_eq_top (v := N.mkQ (vermaVector D q lam))
    (map_mem_weightSpace N.mkQ vermaVector_mem_weightSpace)
    (fun j => by rw [← map_smul, e_smul_vermaVector, map_zero]) ?_ ?_ ?_
  · rw [← Set.image_singleton, ← Submodule.map_span, span_vermaVector, Submodule.map_top,
      Submodule.range_mkQ]
  · simpa only [Set.mem_singleton_iff, forall_eq] using hfac
  · simp only [Set.mem_singleton_iff, forall_eq]
    refine ⟨n + 1, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, singularHom_vermaVector hn⟩

/-- For `q ≠ 0`, when Verma modules are identified with `f`, `singularHom` is right multiplication
by `θᵢ^(n+1)`. -/
theorem singularHom_negativeHalfEquiv (hq : q ≠ 0) (hn : D.coweight lam i = n) (x : H) :
    singularHom hn (negativeHalfEquiv hq _ x) = negativeHalfEquiv hq lam (x * θ i ^ (n + 1)) := by
  simp [mul_smul]

/-- `singularHom` is nonzero when `q ≠ 0` and `θᵢ^(n+1)` has nonzero norm for Lusztig's form. -/
theorem singularHom_ne_zero_of_norm_ne_zero (hq : q ≠ 0)
    (h : freePairing (cartanBraiding D q) (FreeAlgebra.ι K i ^ (n + 1))
      (FreeAlgebra.ι K i ^ (n + 1)) ≠ 0)
    (hn : D.coweight lam i = n) : singularHom (q := q) hn ≠ 0 := fun h0 =>
  f_pow_smul_vermaVector_ne_zero_of_norm_ne_zero (lam := lam) hq h <| by
    rw [← singularHom_vermaVector hn, h0, LinearMap.zero_apply]

/-- `singularHom` is nonzero for `qᵢ` generic. -/
theorem singularHom_ne_zero (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hn : D.coweight lam i = n) : singularHom (q := q) hn ≠ 0 :=
  singularHom_ne_zero_of_norm_ne_zero ((pow_ne_zero_iff (D.symmetrizer_pos i).ne').mp hi.ne_zero)
    (freePairing_ι_pow_ι_pow_ne_zero D hi (n + 1)) hn

/-- `singularHom` is not surjective for `q ≠ 0`: its image does not contain the highest vector. -/
theorem range_singularHom_ne_top (hq : q ≠ 0) (hn : D.coweight lam i = n) :
    LinearMap.range (singularHom (q := q) hn) ≠ ⊤ := fun h => by
  obtain ⟨m, hm⟩ := h ▸ Submodule.mem_top (x := vermaVector D q lam)
  obtain ⟨x, rfl⟩ := (negativeHalfEquiv hq _).surjective m
  rw [singularHom_negativeHalfEquiv] at hm
  have h1 : x * θ i ^ (n + 1) = 1 := (negativeHalfEquiv hq lam).injective (by simp [hm])
  simpa using congrArg (halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q)) h1

/-- **A submodule of `M(λ)` without a complement**: for `⟨λ, hᵢ⟩ = n ≥ 0`, `q ≠ 0` and `θᵢ^(n+1)` of
nonzero norm for Lusztig's form, the submodule generated by `Fᵢ^(n+1) m_λ` is not a direct
summand. -/
theorem not_isCompl_range_singularHom_of_norm_ne_zero (hq : q ≠ 0)
    (h : freePairing (cartanBraiding D q) (FreeAlgebra.ι K i ^ (n + 1))
      (FreeAlgebra.ι K i ^ (n + 1)) ≠ 0)
    (hn : D.coweight lam i = n)
    (P : Submodule (QuantizedEnvelopingAlgebra D q) (VermaModule D q lam)) :
    ¬ IsCompl (LinearMap.range (singularHom (q := q) hn)) P := fun hP => by
  rcases (isIndecomposableModule hq lam).eq_bot_or_eq_bot hP with h0 | rfl
  · exact singularHom_ne_zero_of_norm_ne_zero hq h hn (LinearMap.range_eq_bot.mp h0)
  · exact range_singularHom_ne_top hq hn (eq_top_of_isCompl_bot hP)

/-- For `⟨λ, hᵢ⟩ = n ≥ 0` and generic `qᵢ`, the submodule of `M(λ)` generated by `Fᵢ^(n+1) m_λ` is
not a direct summand. -/
theorem not_isCompl_range_singularHom (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hn : D.coweight lam i = n)
    (P : Submodule (QuantizedEnvelopingAlgebra D q) (VermaModule D q lam)) :
    ¬ IsCompl (LinearMap.range (singularHom (q := q) hn)) P :=
  not_isCompl_range_singularHom_of_norm_ne_zero
    ((pow_ne_zero_iff (D.symmetrizer_pos i).ne').mp hi.ne_zero)
    (freePairing_ι_pow_ι_pow_ne_zero D hi (n + 1)) hn P

/-- `M(λ)` is not semisimple when `⟨λ, hᵢ⟩ = n ≥ 0`, `q ≠ 0` and `θᵢ^(n+1)` has nonzero norm for
Lusztig's form, for some `i`. -/
theorem not_isSemisimpleModule_of_norm_ne_zero (hq : q ≠ 0)
    (h : freePairing (cartanBraiding D q) (FreeAlgebra.ι K i ^ (n + 1))
      (FreeAlgebra.ι K i ^ (n + 1)) ≠ 0)
    (hn : D.coweight lam i = n) :
    ¬ IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) (VermaModule D q lam) := fun _ =>
  let ⟨P, hP⟩ := exists_isCompl (LinearMap.range (singularHom (q := q) hn))
  not_isCompl_range_singularHom_of_norm_ne_zero hq h hn P hP

/-- `M(λ)` is not semisimple when `⟨λ, hᵢ⟩ = n ≥ 0` and `qᵢ` is generic for some `i`. -/
theorem not_isSemisimpleModule (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hn : D.coweight lam i = n) :
    ¬ IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) (VermaModule D q lam) := fun _ =>
  let ⟨P, hP⟩ := exists_isCompl (LinearMap.range (singularHom (q := q) hn))
  not_isCompl_range_singularHom hi hn P hP

/-- For generic `q`, `singularHom` embeds `M(λ - (n+1) αᵢ)` into `M(λ)`. -/
theorem singularHom_injective (hq : IsGenericQuantumParameter q) (hn : D.coweight lam i = n) :
    Function.Injective (singularHom (q := q) hn) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm => ?_
  obtain ⟨x, rfl⟩ := (negativeHalfEquiv hq.ne_zero _).surjective m
  rw [singularHom_negativeHalfEquiv, LinearEquiv.map_eq_zero_iff] at hm
  have hr := (isRightRegular_halfGenerator D q
    (fun j => hq.pow (D.symmetrizer_pos j)) i).pow (n + 1)
  rw [hr.mul_right_eq_zero_iff.mp hm, map_zero]

end Singular

/-- The Verma module `M(0)` for a rank-one datum, such as that of `U_q(sl₂)`, and generic `q`: the
image of an injective map `M(-α) → M(0)` is a submodule without a complement, and `M(0)` is not in
`O_int`. -/
example {Y : Type*} [AddCommGroup Y] [IsReflexive ℤ Y] (α : Dual ℤ Y) (h : Y) (hα : α h = 2)
    (hq : IsGenericQuantumParameter q) :
    (∃ g : VermaModule (CartanDatum.rankOne α h hα) q (-α)
        →ₗ[QuantizedEnvelopingAlgebra (CartanDatum.rankOne α h hα) q]
          VermaModule (CartanDatum.rankOne α h hα) q 0,
      Function.Injective g ∧ ∀ P, ¬ IsCompl (LinearMap.range g) P) ∧
      ¬ InOint (CartanDatum.rankOne α h hα) q (VermaModule (CartanDatum.rankOne α h hα) q 0) := by
  have h0 : (CartanDatum.rankOne α h hα).coweight 0 () = (0 : ℕ) := by
    simp
  have hw : (0 : Dual ℤ Y) - (0 + 1) • (CartanDatum.rankOne α h hα).root () = -α := by simp
  refine ⟨?_, not_inOint (i := ()) (hq.pow (CartanDatum.symmetrizer_pos _ _)) 0⟩
  rw [← hw]
  exact ⟨singularHom h0, singularHom_injective hq h0,
    not_isCompl_range_singularHom (hq.pow (CartanDatum.symmetrizer_pos _ _)) h0⟩

end TauCeti.QuantizedEnvelopingAlgebra.VermaModule
