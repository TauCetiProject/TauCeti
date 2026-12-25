/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RingTheory.Length

/-!
# The relations of a module of maps and the length of the maps obeying them

A *relation* on maps `z : G → V`, for a semiring `A` acting on `V`, is a finitely supported
`R : G →₀ A`, and `z` *obeys* `R` when `∑_g R(g) • z(g) = 0`, that is when Mathlib's
`Finsupp.linearCombination A z R` vanishes. The relations obeyed by every member of a set `Z` of
maps form a left `A`-submodule of `G →₀ A` (`TauCeti.relationsOn A Z`). Composing the members of
`Z` with an `A`-linear map of coefficients, such as a reduction modulo an ideal, preserves them
(`TauCeti.linearCombination_comp_eq_zero_of_mem_relationsOn`).

Over a principal ideal domain `O`, let `Z ⊆ (G → Oⁿ)` be a finitely generated submodule. The maps
`G → Bⁿ` obeying the relations of `Z`, for an `O`-module `B` with `Mₙ(O)` acting through
`Matrix.Module.matrixModule`, form a module of length at most `rk Z · ℓ(B)`
(`Submodule.length_le_finrank_mul_length_of_forall_mem_relationsOn`). Fix a coordinate `i`. The
relations modulo those whose `i`-th row holds on `Z` form a free module of rank at most `rk Z`,
since `f ↦ (z ↦ (∑_g f(g) z(g))_i)` embeds it into the dual of `Z`; and a map `c` obeying the
relations is determined by the linear form `f ↦ (∑_g f(g) • c(g))_i` on it.

## Main definitions

* `TauCeti.relationsOn A Z`: the relations `G →₀ A` that hold on a set `Z` of maps.

## Main results

* `TauCeti.linearCombination_comp_eq_zero_of_mem_relationsOn`: composing the members of `Z` with
  an `A`-linear map of coefficients preserves the relations of `Z`.
* `Submodule.length_le_finrank_mul_length_of_forall_mem_relationsOn`: the length bound
  `rk Z · ℓ(B)`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/General/Algebra/FittingIdealsAndLengths.lean`: `New.relationsOn`,
`New.mkQ_mem_obeying_relationsOn` and `New.length_obeying_relationsOn_le`. There the module of maps
obeying the relations is a separate definition and `O` is a discrete valuation ring; here the bound
is stated for any submodule all of whose members obey them, and `O` is a principal ideal domain.
-/

public section

namespace TauCeti

variable {G : Type*}

section Relations

variable (A : Type*) {V W : Type*} [Semiring A] [AddCommMonoid V] [Module A V] [AddCommMonoid W]
  [Module A W]

/-- **The relations of a set of maps** `Z ⊆ (G → V)`: the relations `R : G →₀ A` obeyed by every
member of `Z`, that is `∑_g R(g) • z(g) = 0` for all `z ∈ Z`. -/
noncomputable def relationsOn (Z : Set (G → V)) : Submodule A (G →₀ A) :=
  ⨅ z ∈ Z, LinearMap.ker (Finsupp.linearCombination A z)

variable {A}

/-- Membership in the relations of `Z`. -/
@[simp]
theorem mem_relationsOn_iff {Z : Set (G → V)} {R : G →₀ A} :
    R ∈ relationsOn A Z ↔ ∀ z ∈ Z, Finsupp.linearCombination A z R = 0 := by
  simp [relationsOn]

/-- A larger set of maps obeys fewer relations. -/
theorem relationsOn_anti {Z Z' : Set (G → V)} (h : Z ⊆ Z') : relationsOn A Z' ≤ relationsOn A Z :=
  fun _ hR ↦ mem_relationsOn_iff.mpr fun z hz ↦ mem_relationsOn_iff.mp hR z (h hz)

/-- Composing a member of `Z` with an `A`-linear map `f` of coefficients gives a map obeying the
relations of `Z`; for instance the reduction modulo an ideal of a member of `Z`. -/
theorem linearCombination_comp_eq_zero_of_mem_relationsOn {Z : Set (G → V)} {R : G →₀ A}
    (hR : R ∈ relationsOn A Z) (f : V →ₗ[A] W) {z : G → V} (hz : z ∈ Z) :
    Finsupp.linearCombination A (f ∘ z) R = 0 := by
  rw [← Finsupp.apply_linearCombination, mem_relationsOn_iff.mp hR z hz, map_zero]

end Relations

section Length

open Module
open scoped Matrix.Module

variable {O n B : Type*} [CommRing O] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module O B]

/-- `R ↦ (∑_g R(g) • c(g))_i`, the `i`-th coordinate of the value of a relation at `c : G → Vⁿ`,
as a bilinear map of `c` and `R`. -/
private noncomputable def relationCoord (i : n) (V : Type*) [AddCommGroup V] [Module O V] :
    (G → n → V) →ₗ[O] (G →₀ Matrix n n O) →ₗ[O] V :=
  ((Finsupp.bilinearCombination (Matrix n n O) O).restrictScalars₁₂ O O).compr₂
    (LinearMap.proj i)

private theorem relationCoord_apply (i : n) (V : Type*) [AddCommGroup V] [Module O V]
    (c : G → n → V) (R : G →₀ Matrix n n O) :
    relationCoord i V c R = Finsupp.linearCombination (Matrix n n O) c R i :=
  rfl

/-- **The length bound for maps obeying the relations of a module of maps.** Let `O` be a
principal ideal domain and `Z` a finitely generated `O`-module of maps `G → Oⁿ`. A submodule `M`
of maps `G → Bⁿ` all of whose members obey the relations of `Z` has length at most
`rk Z · ℓ(B)`. -/
theorem _root_.Submodule.length_le_finrank_mul_length_of_forall_mem_relationsOn [IsDomain O]
    [IsPrincipalIdealRing O] (Z : Submodule O (G → n → O)) [Module.Finite O Z]
    {M : Submodule O (G → n → B)}
    (hM : ∀ c ∈ M, ∀ R ∈ relationsOn (Matrix n n O) (Z : Set (G → n → O)),
      Finsupp.linearCombination (Matrix n n O) c R = 0) :
    length O M ≤ finrank O Z * length O B := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp [Module.length_eq_zero]
  | inr h =>
  obtain ⟨i⟩ := h
  -- `φ R` is the linear form `z ↦ (∑_g R(g) z(g))_i` on `Z`; the quotient by its kernel is free of
  -- rank at most that of `Z`, and `c ∈ M` gives a linear form on it.
  let φ : (G →₀ Matrix n n O) →ₗ[O] Z →ₗ[O] O :=
    (relationCoord (G := G) (O := O) i O).flip.compl₂ Z.subtype
  have hker (c : G → n → B) (hc : c ∈ M) :
      LinearMap.ker φ ≤ LinearMap.ker (relationCoord (O := O) i B c) :=
    fun R hR ↦ by
      -- Row `i` of `R`, with the other rows set to zero, is a relation of `Z`.
      have hrel : Matrix.single i i (1 : O) • R ∈ relationsOn (Matrix n n O) (Z : Set _) :=
        mem_relationsOn_iff.mpr fun (z : G → n → O) (hz : z ∈ Z) ↦ by
          have h0 : Finsupp.linearCombination (Matrix n n O) z R i = 0 := by
            simpa [φ, relationCoord_apply] using
              LinearMap.congr_fun (LinearMap.mem_ker.mp hR) ⟨z, hz⟩
          rw [map_smul, Matrix.Module.single_smul, one_smul, h0, Pi.single_zero]
      have h := hM c hc _ hrel
      rw [map_smul, Matrix.Module.single_smul, one_smul] at h
      exact LinearMap.mem_ker.mpr (by simpa [relationCoord_apply] using congrFun h i)
  -- `c` is recovered from its linear form: `c g j` is its value at `single g (single i j 1)`.
  let ev : ((G →₀ Matrix n n O) ⧸ LinearMap.ker φ →ₗ[O] B) →ₗ[O] G → n → B :=
    LinearMap.pi fun g ↦ LinearMap.pi fun j ↦
      LinearMap.applyₗ ((LinearMap.ker φ).mkQ (Finsupp.single g (Matrix.single i j 1)))
  have hM_le : M ≤ LinearMap.range ev := fun c hc ↦
    ⟨(LinearMap.ker φ).liftQ (relationCoord (O := O) i B c) (hker c hc), by
      ext g j
      simp [ev, relationCoord_apply, Finsupp.linearCombination_single, Matrix.single_apply]⟩
  have : Module.Free O Z := Module.free_of_finite_type_torsion_free'
  have : Module.Free O (LinearMap.range φ) :=
    Module.free_of_finite_type_torsion_free' (R := O) (M := LinearMap.range φ)
  let b := (Module.finBasis O (LinearMap.range φ)).map φ.quotKerEquivRange.symm
  calc length O M
    _ ≤ length O (LinearMap.range ev) := length_le_of_injective (Submodule.inclusion hM_le)
        (Submodule.inclusion_injective hM_le)
    _ ≤ length O ((G →₀ Matrix n n O) ⧸ LinearMap.ker φ →ₗ[O] B) :=
        length_le_of_surjective ev.rangeRestrict ev.surjective_rangeRestrict
    _ = length O (Fin (finrank O (LinearMap.range φ)) → B) := (b.constr O).length_eq.symm
    _ = finrank O (LinearMap.range φ) * length O B := by simp
    _ ≤ finrank O Z * length O B := by
        grw [(LinearMap.range φ).finrank_le, Module.finrank_linearMap_self O O Z]

end Length

end TauCeti
