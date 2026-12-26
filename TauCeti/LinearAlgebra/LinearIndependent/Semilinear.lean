/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear independence over a fixed field

Let `σ` be an endomorphism of a field `E` whose fixed elements all come from a field `F`
(for instance the fixed field of a field automorphism). Suppose a family `v` in an `E`-module
`M` lies in the equalizer of a `σ`-semilinear map `P : M → N` and an injective `E`-linear map
`Q : M → N`. Then `v` is linearly independent over `E` as soon as it is linearly independent
over `F`: `LinearIndependent.extend_scalars_of_semilinear_eq`.

Taking `P` to be a `σ`-semilinear endomorphism of `M` and `Q` the identity recovers the
injectivity half of Galois descent for vector spaces (Speiser's lemma): vectors fixed by `P`
that are linearly independent over `F` stay linearly independent over `E`. The equalizer
form also covers `E`-linear maps `f : V → W` intertwining a `σ`-semilinear map `φ` whose range
spans `V` with a `σ`-semilinear map `ψ` of `W` (`f ∘ φ = ψ ∘ f`), taking `P g = ψ ∘ g` and
`Q g = g ∘ φ`: `TauCeti.linearIndependent_of_intertwining`. Hence
when `V` and `W` are finite-dimensional
over `E`, an `F`-subspace of such
intertwiners has dimension at most `dim_E V · dim_E W` (`TauCeti.rank_le_of_intertwining`).
These two results generalize the argument of Lawrence–Venkatesh, Lemma 2.1, from endomorphisms
commuting with a Frobenius to intertwiners between two semilinear maps.

The proof is the minimal-relation argument of Artin's proof of Dedekind's independence of
characters (Mathlib's `linearIndependent_monoidHom`), also used by Mathlib for
`FixedPoints.linearIndependent_smul_of_linearIndependent`. We also show that if a finite
`C`-linearly independent family of semilinear maps `v : ι → (T →ₛₗ[σ] C)` and a linear
combination `u = ∑ k, a k • v k` both transform equivariantly under a surjective map `ρ` and
a ring endomorphism `σC` with the same twist `χ`, then every coefficient `a k` is fixed by
`σC` (`LinearIndependent.map_coeff_eq_of_equivariant`).

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.1, Lemma 2.1.
* `LinearIndependent.map_coeff_eq_of_equivariant` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/PadicHodge/Kisin/Modules.lean`
  (`exists_span_formsOfType_mod_pred`).
-/

public section

open Finsupp

/-- **Descent of linear independence.** Let `σ` be an endomorphism of `E` whose fixed elements lie
in `F`, `P` a `σ`-semilinear map and `Q` an injective `E`-linear map with the same domain and
codomain. A family on which `P` and `Q` agree is linearly independent over `E` as soon as it is
linearly independent over `F`. -/
theorem LinearIndependent.extend_scalars_of_semilinear_eq {F E M N ι : Type*} [CommRing F]
    [Field E] [Algebra F E] [AddCommGroup M] [Module F M] [Module E M] [IsScalarTower F E M]
    [AddCommGroup N] [Module E N] {σ : E →+* E}
    (hσ : ∀ x, σ x = x → x ∈ (algebraMap F E).range) (P : M →ₛₗ[σ] N) (Q : M →ₗ[E] N)
    (hQ : Function.Injective Q) {v : ι → M} (hPQ : ∀ i, P (v i) = Q (v i))
    (hv : LinearIndependent F v) : LinearIndependent E v := by
  classical
  -- Applying `σ` to the coefficients of a relation gives a relation.
  have hrel (l : ι →₀ E) (hl : linearCombination E v l = 0) :
      linearCombination E v (l.mapRange σ (map_zero σ)) = 0 := by
    apply hQ
    simpa [apply_linearCombinationₛₗ, apply_linearCombination, Function.comp_def, hPQ] using
      congrArg P hl
  -- A nonzero relation of minimal support, normalized to have a coefficient `1`, is fixed by
  -- `σ`; so it is a relation over `F`.
  rw [linearIndependent_iff]
  intro l
  induction hn : l.support.card using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl
  by_contra hne
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
  set l' := (l i)⁻¹ • l
  have hl' : linearCombination E v l' = 0 := by simp [l', hl]
  have hl'i : l' i = 1 := by simp [l', inv_mul_cancel₀ hi]
  set d := l'.mapRange σ (map_zero σ) - l'
  have hd : linearCombination E v d = 0 := by simp [d, hrel l' hl', hl']
  have hsub : d.support ⊂ l.support := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simpa using hi, by simp [d, hl'i]⟩
    · intro j hj
      rw [Finsupp.mem_support_iff] at hj ⊢
      intro hlj
      simp [d, l', hlj] at hj
  have hd0 : d = 0 := ih _ (hn ▸ Finset.card_lt_card hsub) d rfl hd
  have hfix (j : ι) : σ (l' j) = l' j := by
    simpa [d, sub_eq_zero] using DFunLike.congr_fun hd0 j
  choose a ha using fun j ↦ hσ _ (hfix j)
  have ha0 : a i = 0 := by
    refine linearIndependent_iff'.1 hv l'.support a ?_ i (by simp [hl'i])
    rw [← hl', linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← ha j, algebraMap_smul]
  simpa [ha0, hl'i] using ha i

namespace TauCeti

section Descent

variable {F E V W : Type*} [CommRing F] [Field E] [Algebra F E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W] {σ : E →+* E} {φ : V →ₛₗ[σ] V}

/-- **Descent for semilinear intertwiners** (after Lawrence–Venkatesh, Lemma 2.1). If every
`σ`-fixed element of `E` comes from `F` and `φ` has spanning range, a family of `E`-linear maps
`f i : V → W` intertwining `φ` with a `σ`-semilinear map `ψ` (`f i ∘ φ = ψ ∘ f i`) that is linearly
independent over `F` is linearly independent over `E`. -/
theorem linearIndependent_of_intertwining
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    (hφ : Submodule.span E (Set.range φ) = ⊤)
    {ψ : W →ₛₗ[σ] W} {ι : Type*} {f : ι → V →ₗ[E] W} (hf : ∀ i v, f i (φ v) = ψ (f i v))
    (hli : LinearIndependent F f) : LinearIndependent E f := by
  -- `g ↦ ψ ∘ g` is `σ`-semilinear, `g ↦ g ∘ φ` is linear and injective, and they agree on the
  -- intertwiners.
  let P : (V →ₗ[E] W) →ₛₗ[σ] V → W :=
    { toFun g := ψ ∘ g
      map_add' g h := by ext; simp
      map_smul' a g := by ext; simp }
  let Q : (V →ₗ[E] W) →ₗ[E] V → W :=
    { toFun g := g ∘ φ
      map_add' g h := by ext; simp
      map_smul' a g := by ext; simp }
  have hQ : Function.Injective Q := fun g h hgh ↦
    LinearMap.ext_on_range hφ (congr_fun hgh)
  exact LinearIndependent.extend_scalars_of_semilinear_eq hfix P Q hQ
    (fun i ↦ funext fun v ↦ (hf i v).symm) hli

/-- **Dimension of a space of semilinear intertwiners** (after Lawrence–Venkatesh, Lemma 2.1).
For finite-dimensional `E`-spaces `V` and `W`, if all `σ`-fixed elements come from `F` and `φ` has
spanning range, an `F`-subspace `S` of
`V →ₗ[E] W` whose members intertwine `φ` with a `σ`-semilinear map `ψ` has
`dim_F S ≤ dim_E V · dim_E W`, as a bound on the rank. -/
theorem rank_le_of_intertwining [FiniteDimensional E V] [FiniteDimensional E W]
    (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    (hφ : Submodule.span E (Set.range φ) = ⊤)
    {ψ : W →ₛₗ[σ] W} {S : Submodule F (V →ₗ[E] W)}
    (hS : ∀ f ∈ S, ∀ v, f (φ v) = ψ (f v)) :
    Module.rank F S ≤ (Module.finrank E V * Module.finrank E W : ℕ) := by
  refine rank_le fun s hs ↦ ?_
  have h := (linearIndependent_of_intertwining hfix hφ (f := fun i : s ↦ ((i : S) : V →ₗ[E] W))
    (fun i ↦ hS _ (i : S).property) (hs.map' S.subtype (Submodule.ker_subtype _))
    ).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_linearMap] at h

end Descent

end TauCeti

/-- If a finite family `v : ι → (T →ₛₗ[σ] C)` is `C`-linearly independent and both `v` and
`u = ∑ k, a k • v k` transform equivariantly under a surjective map `ρ : T → T` and a ring
endomorphism `σC : C →+* C` with the same twist `χ : C`, then every coefficient `a k` is fixed by
`σC`. -/
theorem LinearIndependent.map_coeff_eq_of_equivariant {R₀ C T ι : Type*} [CommSemiring R₀]
    [CommRing C] [AddCommMonoid T] [Module R₀ T] {σ : R₀ →+* C} [Fintype ι]
    {v : ι → (T →ₛₗ[σ] C)} (hv : LinearIndependent C v) {u : T →ₛₗ[σ] C} {a : ι → C}
    (ha : ∑ k, a k • v k = u) {ρ : T → T} (hρ : Function.Surjective ρ) {σC : C →+* C} {χ : C}
    (hv_act : ∀ k x, v k (ρ x) = χ * σC (v k x)) (hu_act : ∀ x, u (ρ x) = χ * σC (u x)) (k : ι) :
    σC (a k) = a k := by
  have hcomb : ∑ j, σC (a j) • v j = ∑ j, a j • v j := by
    ext x
    obtain ⟨y, rfl⟩ := hρ x
    have hy := DFunLike.congr_fun ha y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hy ⊢
    calc ∑ j, σC (a j) * v j (ρ y)
        = ∑ j, σC (a j) * (χ * σC (v j y)) := Finset.sum_congr rfl fun j _ ↦ by rw [hv_act]
      _ = χ * σC (∑ j, a j * v j y) := by
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      _ = χ * σC (u y) := by rw [hy]
      _ = u (ρ y) := (hu_act y).symm
      _ = ∑ j, a j * v j (ρ y) := by
            simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
              (DFunLike.congr_fun ha (ρ y)).symm
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv (fun j ↦ σC (a j) - a j) (by
    simp only [sub_smul, Finset.sum_sub_distrib, hcomb, sub_self]) k)
