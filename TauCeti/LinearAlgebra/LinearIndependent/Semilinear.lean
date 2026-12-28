/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Finsupp.SupportMinimal

/-!
# Linear independence and semilinear maps

Let `σ` be an endomorphism of a division ring `E` whose fixed elements all come from a ring `F`,
that is, have the form `a • 1` with `a` in `F` (for instance the fixed field of a field
automorphism). The ring `F` need not be central in `E`. Suppose a family `v` in an `E`-module
`M` lies in the equalizer of a `σ`-semilinear map `P : M → N` and an injective `E`-linear map
`Q : M → N`. Then `v` is linearly independent over `E` as soon as it is linearly independent
over `F`: `LinearIndependent.extend_scalars_of_semilinear_eq`.

This is the case `c = 1` of a statement about semilinear eigenvectors, that is, a family with
`P (v i) = c i • Q (v i)` for scalars `c i`: such a family is linearly independent over `E` as soon
as it is linearly independent over `F`, if every solution `x` of an equation `σ x * c j = c i * x`
comes from `F` (`LinearIndependent.extend_scalars_of_semilinear_eq_smul`).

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

Finally, an injective map that is semilinear over a power map of an algebraically closed field
preserves linear independence (`LinearMap.linearIndependent_comp_of_injective_of_forall_eq_pow`).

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

/-- **Linear independence of semilinear eigenvectors.** Let `P` be a `σ`-semilinear map and `Q` an
injective `E`-linear map with the same domain and codomain, and let `v` be a family with
`P (v i) = c i • Q (v i)`. Suppose that every `x` with `σ x * c j = c i * x`, for some `i` and `j`,
lies in `F`. Then `v` is linearly independent over `E` as soon as it is linearly independent
over `F`. -/
theorem LinearIndependent.extend_scalars_of_semilinear_eq_smul {F E M N ι : Type*} [Ring F]
    [DivisionRing E] [Module F E] [AddCommGroup M] [Module F M] [Module E M] [IsScalarTower F E M]
    [AddCommGroup N] [Module E N] {σ : E →+* E} (P : M →ₛₗ[σ] N) (Q : M →ₗ[E] N)
    (hQ : Function.Injective Q) {v : ι → M} {c : ι → E} (hPQ : ∀ i, P (v i) = c i • Q (v i))
    (hc : ∀ i j x, σ x * c j = c i * x → ∃ a : F, a • (1 : E) = x)
    (hv : LinearIndependent F v) : LinearIndependent E v := by
  by_contra hli
  -- Take a nonzero relation `l` of minimal support, normalized to have a coefficient `1`.
  obtain ⟨l, i, hl, hli1⟩ :=
    Submodule.exists_isSupportMinimal_apply_eq_one (mt linearIndependent_iff_ker.2 hli)
  -- Applying `P` gives the relation with coefficients `σ (l j) * c j`, so it is a multiple of `l`.
  let l' : ι →₀ E := linearCombination E (fun j ↦ single j (c j)) (l.mapRange σ (map_zero σ))
  have hl'c (j : ι) : l' j = σ (l j) * c j := by simp [l', linearCombination_single_apply_eq_mul]
  have hl' : l' ∈ LinearMap.ker (linearCombination E v) := by
    refine LinearMap.mem_ker.2 (hQ ?_)
    simpa [l', apply_linearCombinationₛₗ, apply_linearCombination, Function.comp_def, hPQ] using
      congrArg P (LinearMap.mem_ker.1 hl.mem)
  have hsupp : l'.support ⊆ l.support := fun j hj ↦
    mem_support_iff.2 fun h0 ↦ mem_support_iff.1 hj (by simp [hl'c, h0])
  have hli' : i ∈ l.support := by simp [hli1]
  have hmul (j : ι) : σ (l j) * c j = c i * l j := by
    simpa [hl'c, hli1] using
      DFunLike.congr_fun (hl.eq_smul_of_support_subset hl' hsupp hli') j
  -- So the coefficients of `l` lie in `F`, and `l` is a relation over `F`.
  choose a ha using fun j ↦ hc i j _ (hmul j)
  have ha0 : a i = 0 := by
    refine linearIndependent_iff'.1 hv l.support a ?_ i hli'
    rw [← LinearMap.mem_ker.1 hl.mem, linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← ha j, smul_one_smul]
  simpa [ha0, hli1] using ha i

/-- **Descent of linear independence.** Let `σ` be an endomorphism of `E` whose fixed elements lie
in `F`, `P` a `σ`-semilinear map and `Q` an injective `E`-linear map with the same domain and
codomain. A family on which `P` and `Q` agree is linearly independent over `E` as soon as it is
linearly independent over `F`. -/
theorem LinearIndependent.extend_scalars_of_semilinear_eq {F E M N ι : Type*} [Ring F]
    [DivisionRing E] [Module F E] [AddCommGroup M] [Module F M] [Module E M] [IsScalarTower F E M]
    [AddCommGroup N] [Module E N] {σ : E →+* E}
    (hσ : ∀ x, σ x = x → ∃ a : F, a • (1 : E) = x) (P : M →ₛₗ[σ] N) (Q : M →ₗ[E] N)
    (hQ : Function.Injective Q) {v : ι → M} (hPQ : ∀ i, P (v i) = Q (v i))
    (hv : LinearIndependent F v) : LinearIndependent E v :=
  hv.extend_scalars_of_semilinear_eq_smul P Q hQ (c := 1) (by simpa using hPQ)
    fun _ _ x hx ↦ hσ x (by simpa using hx)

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
  exact LinearIndependent.extend_scalars_of_semilinear_eq
    (fun x hx ↦ (hfix x hx).imp fun a ha ↦ (Algebra.algebraMap_eq_smul_one a).symm.trans ha) P Q hQ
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

/-- An injective map that is semilinear over a power map `c ↦ c ^ q` of an algebraically closed
field preserves linear independence. -/
theorem LinearMap.linearIndependent_comp_of_injective_of_forall_eq_pow {Ω V V' ι : Type*}
    [Field Ω] [IsAlgClosed Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {q : ℕ}
    {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ q) {F : V →ₛₗ[σ] V'} (hF : Function.Injective F)
    {v : ι → V} (hv : LinearIndependent Ω v) : LinearIndependent Ω (F ∘ v) := by
  -- if `q = 0`, then `σ 0 = 0 ^ 0 = 1`
  have hq : 0 < q := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using hσ 0
  exact hv.map_of_surjective_injectiveₛ σ F.toAddMonoidHom
    (fun c ↦ (IsAlgClosed.exists_pow_nat_eq c hq).imp fun z hz ↦ (hσ z).trans hz) hF F.map_smulₛₗ
