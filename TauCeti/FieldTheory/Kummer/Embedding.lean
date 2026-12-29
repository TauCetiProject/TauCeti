/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Degree
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.KummerExtension

/-!
# Embeddings of Kummer fields and extensions of automorphisms

Let `L` be a field, `n ≠ 0` and `Δ` a subgroup of `Lˣ`. The Kummer field `L(Δ^{1/n})`
(`TauCeti.kummerField`) is formed inside an extension of `L`. This file compares different ambient
extensions: `L(Δ^{1/n})` embeds over `L` in every extension that contains the `n`-th roots of unity
and an `n`-th root of every element of `Δ`. If `Δ` comes from `Fˣ` for a subfield `F` of `L`, the
automorphisms of `L/F` fix `Δ`, so they extend to `L(Δ^{1/n})`. This is how `Gal(L/F)` acts on
objects defined in `L(Δ^{1/n})` that descend to `L`.

If `L` contains the `n`-th roots of unity, an extension `s` of `σ ∈ Gal(L/F)` to `E = L(Δ^{1/n})`
satisfies `τ ∘ s = s ∘ τ ^ m` for all `τ ∈ Gal(E/L)`, where `m` only depends on `σ`, because `s`
permutes the `n`-th roots of an element of `F`. It follows that `s x / x` is fixed by `Gal(E/L)` if
`xⁿ = v ∈ L`, so `σ v` and `v` differ by an `n`-th power in `L`: the power classes of `L` that
become trivial in `E` are invariant under `Gal(L/F)`.

## Main results

* `TauCeti.nonempty_kummerField_algHom`, `TauCeti.exists_kummerField_ringHom_comp_algebraMap_eq`:
  the embedding of `L(Δ^{1/n})`, over `L` and along a homomorphism of fields.
* `TauCeti.exists_algHom_apply_algebraMap_of_kummerField_map_eq_top`: automorphisms of `L/F` extend
  to `L(Δ^{1/n})`.
* `TauCeti.apply_apply_eq_apply_pow_apply_of_kummerField_map_eq_top`: the relation
  `τ ∘ s = s ∘ τ ^ m`.
* `TauCeti.exists_apply_eq_pow_mul_of_kummerField_map_eq_top`: if `v ∈ L` is an `n`-th power in
  `E`, then `σ v` is the product of `v` and an `n`-th power in `L` for every `σ ∈ Gal(L/F)`.
* `TauCeti.exists_apply_eq_pow_mul_of_dvd_of_kummerField_map_eq_top`: the same for the `m`-th powers
  in `E = L(Δ^{1/n})`, for `m ∣ n`.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, §8.
-/

public section

open IntermediateField Polynomial

namespace TauCeti

variable {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] {n : ℕ}
  [NeZero n]

/-- **Kummer fields embed.** Let `E` and `M` be extensions of `L`, and let `E` contain the `n`-th
roots of unity and an `n`-th root of every element of `Δ` that has one in `M`. Then the Kummer field
`L(Δ^{1/n})` formed in `M` embeds in `E` over `L`. -/
theorem nonempty_kummerField_algHom [HasEnoughRootsOfUnity E n] {Δ : Subgroup Lˣ} {M : Type*}
    [Field M] [Algebra L M]
    (hroots : ∀ a ∈ Δ, (∃ y : M, y ^ n = algebraMap L M a) → ∃ x : E, x ^ n = algebraMap L E a) :
    Nonempty (kummerField M n Δ →ₐ[L] E) := by
  rw [kummerField_def]
  refine nonempty_algHom_adjoin_of_splits fun y ⟨a, ha, hy⟩ ↦ ?_
  obtain ⟨x, hx⟩ := hroots a ha ⟨y, hy⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E n
  have hdvd : minpoly L y ∣ X ^ n - C (a : L) := minpoly.dvd L y (by simp [hy])
  exact ⟨.of_pow (NeZero.pos n) (hy ▸ isIntegral_algebraMap),
    (X_pow_sub_C_splits_of_isPrimitiveRoot hζ hx).of_dvd (X_pow_sub_C_ne_zero (NeZero.pos n) _)
      (by simpa using Polynomial.map_dvd (algebraMap L E) hdvd)⟩

/-- **Kummer fields embed**, for a homomorphism `ι : L → N` of fields in place of an extension of
`L`: if `N` contains the `n`-th roots of unity and an `n`-th root of `ι a` for every `a ∈ Δ` that
has an `n`-th root in `M`, then `ι` extends to the Kummer field `L(Δ^{1/n})` formed in `M`. This
applies in particular if `N` is already an extension of `L` in a different way. -/
theorem exists_kummerField_ringHom_comp_algebraMap_eq {N : Type*} [Field N]
    [HasEnoughRootsOfUnity N n] {Δ : Subgroup Lˣ} {M : Type*} [Field M] [Algebra L M] (ι : L →+* N)
    (hroots : ∀ a ∈ Δ, (∃ y : M, y ^ n = algebraMap L M a) → ∃ x : N, x ^ n = ι a) :
    ∃ φ : kummerField M n Δ →+* N, φ.comp (algebraMap L (kummerField M n Δ)) = ι := by
  let _ : Algebra L N := ι.toAlgebra
  obtain ⟨φ⟩ := nonempty_kummerField_algHom (E := N) hroots
  exact ⟨φ, φ.comp_algebraMap⟩

/-- **Extending automorphisms to a Kummer extension.** Let `E = L(Δ^{1/n})` for a subgroup `Δ` of
`Fˣ`. If `E` contains a primitive `n`-th root of unity, every automorphism `σ` of `L/F` extends to
an endomorphism of `E`. Here `L/F` need not be normal: `E` embeds over `L` in `E` with `L` acting
through `σ`, which fixes the elements of `Δ`. -/
theorem exists_algHom_apply_algebraMap_of_kummerField_map_eq_top [Algebra F E]
    [IsScalarTower F L E] {ζ : E} (hζ : IsPrimitiveRoot ζ n) {Δ : Subgroup Fˣ}
    (htop : kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) = ⊤) (σ : L ≃ₐ[F] L) :
    ∃ s : E →ₐ[F] E, ∀ z, s (algebraMap L E z) = algebraMap L E (σ z) := by
  have : HasEnoughRootsOfUnity E n := ⟨⟨ζ, hζ⟩, inferInstance⟩
  set Δ' := Δ.map (Units.map (algebraMap F L : F →* L))
  obtain ⟨φ, hφ⟩ := exists_kummerField_ringHom_comp_algebraMap_eq (M := E) (n := n) (Δ := Δ')
    ((algebraMap L E).comp (σ : L →+* L)) (by
      rintro _ ⟨a, -, rfl⟩ ⟨y, hy⟩
      exact ⟨y, by simpa using hy⟩)
  let e : E ≃ₐ[L] kummerField E n Δ' := topEquiv.symm.trans (equivOfEq htop.symm)
  have he (z : L) : φ (e (algebraMap L E z)) = algebraMap L E (σ z) := by
    simpa using congr($hφ z)
  exact ⟨{ φ.comp (e : E →+* kummerField E n Δ') with
    commutes' a := by
      simpa [← IsScalarTower.algebraMap_apply F L E] using he (algebraMap F L a) }, he⟩

variable [HasEnoughRootsOfUnity L n]

/-- **Conjugation in a Kummer extension.** Let `L` contain the `n`-th roots of unity and let
`E = L(Δ^{1/n})` for a subgroup `Δ` of `Fˣ`. Let `s` be an endomorphism of the field `E` that
restricts to `σ ∈ Gal(L/F)` on `L`, and let `m` be such that `σ (w ^ m) = w` for the `n`-th roots of
unity `w`. Then `τ ∘ s = s ∘ τ ^ m` for every `τ ∈ Gal(E/L)`. -/
theorem apply_apply_eq_apply_pow_apply_of_kummerField_map_eq_top {Δ : Subgroup Fˣ}
    (htop : kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) = ⊤)
    {σ : L ≃ₐ[F] L} {s : E →+* E} (hs : ∀ z, s (algebraMap L E z) = algebraMap L E (σ z)) {m : ℕ}
    (hm : ∀ w : L, w ^ n = 1 → σ (w ^ m) = w) (τ : E ≃ₐ[L] E) (y : E) :
    τ (s y) = s ((τ ^ m) y) := by
  have hy : y ∈ kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) := htop ▸ mem_top
  rw [kummerField_def] at hy
  induction hy using adjoin_induction with
  | mem y hy =>
    obtain ⟨_, ⟨a, -, rfl⟩, hy⟩ := hy
    -- `s y` is another `n`-th root of `a ∈ F`, so `τ` multiplies it by the same root of unity.
    have hsy : s y ^ n = y ^ n := by rw [← map_pow, hy, hs]; simp
    obtain ⟨w, hw, hτ⟩ := τ.exists_pow_eq_one_forall_pow_apply_eq hy
    obtain ⟨z, hz⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := L) hsy
    have h1 : τ y = algebraMap L E w * y := by simpa using hτ 1
    rw [hτ, map_mul, hs, hm w hw, hz, map_mul, τ.commutes, h1, mul_left_comm]
  | algebraMap y => simp [hs]
  | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
  | inv _ _ hx => simp only [map_inv₀, hx]
  | mul _ _ _ _ hx hy => simp only [map_mul, hx, hy]

omit [NeZero n] in
/-- **Invariance of the classes that become trivial in a Kummer extension.** Let `L` contain the
`n`-th roots of unity and let `E = L(Δ^{1/n})` for a subgroup `Δ` of `Fˣ`. If `v ∈ L` is an `n`-th
power in `E`, every automorphism `σ` of `L/F` changes `v` by the `n`-th power of a nonzero element
of `L`. -/
theorem exists_apply_eq_pow_mul_of_kummerField_map_eq_top [Algebra F E] [IsScalarTower F L E]
    {Δ : Subgroup Fˣ}
    (htop : kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) = ⊤) {v : L} {x : E}
    (hx : x ^ n = algebraMap L E v) (σ : L ≃ₐ[F] L) : ∃ c : L, c ≠ 0 ∧ σ v = c ^ n * v := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hv : v = 1 := (algebraMap L E).injective <| by rw [← hx, pow_zero, map_one]
    exact ⟨1, one_ne_zero, by simp [hv]⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L n
  rcases eq_or_ne x 0 with rfl | hx0
  · have hv : v = 0 := (algebraMap L E).injective <| by
      rw [← hx, zero_pow (NeZero.ne n), map_zero]
    exact ⟨1, one_ne_zero, by simp [hv]⟩
  have : IsGalois L E := isGalois_iff_isGalois_top.1 (htop ▸ inferInstance)
  obtain ⟨s, hs⟩ := exists_algHom_apply_algebraMap_of_kummerField_map_eq_top
    (hζ.map_of_injective (algebraMap L E).injective) htop σ
  obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ.symm ζ)
    (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hroot (w : L) (hw : w ^ n = 1) : σ (w ^ m) = w := by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw
    rw [← pow_mul, mul_comm, pow_mul, hm, map_pow, σ.apply_symm_apply]
  -- The quotient of `x` and its image under an extension of `σ` is fixed by `Gal(E/L)`.
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (s x / x)).2 fun τ ↦ by
    obtain ⟨w, hw, hτ⟩ := τ.exists_pow_eq_one_forall_pow_apply_eq hx
    have hw0 : algebraMap L E w ≠ 0 :=
      (_root_.map_ne_zero _).2 (ne_zero_pow (NeZero.ne n) (hw ▸ one_ne_zero))
    have h1 : τ x = algebraMap L E w * x := by simpa using hτ 1
    have hτs : τ (s x) = s ((τ ^ m) x) :=
      apply_apply_eq_apply_pow_apply_of_kummerField_map_eq_top (s := (s : E →+* E)) htop hs hroot
        τ x
    rw [map_div₀, hτs, hτ, map_mul, hs, hroot w hw, h1, mul_div_mul_left _ _ hw0]
  refine ⟨c, (_root_.map_ne_zero (algebraMap L E)).1
    (hc ▸ div_ne_zero ((_root_.map_ne_zero _).2 hx0) hx0), (algebraMap L E).injective ?_⟩
  rw [map_mul, map_pow, hc, ← hx, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hx0), ← map_pow, hx, hs]

/-- **Invariance of the `m`-th power classes that become trivial in a Kummer extension of exponent
`n`**, for `m ∣ n`. Let `L` contain the `n`-th roots of unity and let `E = L(Δ^{1/n})` for a
subgroup `Δ` of `Fˣ`. If `v ∈ L` is an `m`-th power in `E`, every automorphism `σ` of `L/F` changes
`v` by the `m`-th power of a nonzero element of `L`. -/
theorem exists_apply_eq_pow_mul_of_dvd_of_kummerField_map_eq_top {m : ℕ} (h : m ∣ n)
    {Δ : Subgroup Fˣ}
    (htop : kummerField E n (Δ.map (Units.map (algebraMap F L : F →* L))) = ⊤) {v : L} {x : E}
    (hx : x ^ m = algebraMap L E v) (σ : L ≃ₐ[F] L) : ∃ c : L, c ≠ 0 ∧ σ v = c ^ m * v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, one_ne_zero, by simp⟩
  let := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := .of_algebraMap_eq' rfl
  obtain ⟨k, rfl⟩ := h
  obtain ⟨c, hc0, hc⟩ := exists_apply_eq_pow_mul_of_kummerField_map_eq_top htop
    (v := v ^ k) (x := x) (by rw [pow_mul, hx, map_pow]) σ
  -- `σ v / (cᵐ v)` is a `k`-th root of unity, so it is the `m`-th power of an `m * k`-th one.
  have hcv : c ^ m * v ≠ 0 := mul_ne_zero (pow_ne_zero m hc0) hv
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (m * k)
  have : NeZero k := ⟨right_ne_zero_of_mul (NeZero.ne (m * k))⟩
  obtain ⟨i, -, hi⟩ := (hζ.pow (NeZero.pos _) rfl).eq_pow_of_pow_eq_one
    (ξ := σ v / (c ^ m * v)) (by
      rw [div_pow, mul_pow, ← pow_mul, ← map_pow, hc,
        div_self (mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero k hv))])
  refine ⟨ζ ^ i * c, mul_ne_zero (pow_ne_zero i (hζ.ne_zero (NeZero.ne _))) hc0, ?_⟩
  rw [mul_pow, mul_assoc, pow_right_comm, hi, div_mul_cancel₀ _ hcv]

end TauCeti
