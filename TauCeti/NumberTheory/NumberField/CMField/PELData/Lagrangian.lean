/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PELData
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass

/-!
# Self-annihilating subgroups for the pairing of PEL data

Let `E` be a CM field with finite adeles `𝔸_f`, integral finite adeles `Ô`, and standard character
`ψ_f`. A finite adele `t` defines the pairing `(z, y) ↦ ψ_f(t zᴴ y)` on `𝔸_fⁿ`. For PEL data
(`TauCeti.PELData`), `t` is the image of `ξ`. The group `T ⊆ T_n = (𝔸_f / Ô)ⁿ` consists of the
classes `[y]` with `ψ_f(t zᴴ y) = 1` for every integral `z`, and the subgroup `Λ ⊆ T` must be its
own annihilator: `[y] ∈ Λ` exactly when `ψ_f(t zᴴ y) = 1` for every `z` with `[z] ∈ Λ`.

This file constructs such subgroups. When `t` is skew-adjoint, `t* = -t`, as for PEL data
(`TauCeti.PELData.star_xi`), the pairing is alternating: `t yᴴ y` is skew-adjoint, and `ψ_f` is
trivial on skew-adjoint finite adeles. Every isotropic set of classes in `T` therefore lies in a
self-annihilating subgroup `Λ ⊆ T`
(`TauCeti.exists_subset_addSubgroup_mem_iff_forall_finiteAdeleAddChar_eq_one`). This is
`AddMonoidHom.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero` applied to the preimage of
`T` in `𝔸_fⁿ`. Integral vectors pair trivially with that preimage from both sides, so the subgroup
it produces contains them and descends to `T_n`.

If `t = r² t'` with `ψ_f(t' Ô) = 1`, that is with `t'` in the finite adelic ideal of the inverse
different, then every class killed by `r` lies in `T`, and these classes pair trivially with one
another. Hence `Λ` can be taken to contain every class killed by `r`
(`TauCeti.exists_addSubgroup_nsmul_eq_zero_mem_mem_iff_forall_finiteAdeleAddChar_eq_one`), as the
fields `TauCeti.PELData.mem_lagrangian_iff` and `TauCeti.PELData.mem_lagrangian_of_nsmul_eq_zero`
of PEL data require.

## Main results

* `TauCeti.exists_subset_addSubgroup_mem_iff_forall_finiteAdeleAddChar_eq_one`: every isotropic
  set of classes in `T` lies in a subgroup `Λ ⊆ T` that is its own annihilator.
* `TauCeti.exists_addSubgroup_nsmul_eq_zero_mem_mem_iff_forall_finiteAdeleAddChar_eq_one`: if
  `t = r² t'` with `ψ_f(t' Ô) = 1`, such a `Λ` exists containing every class killed by `r`.
* `TauCeti.PELData.star_xi`, `TauCeti.PELData.algebraMap_xi_mem_skewAdjoint`: the element `ξ`
  of PEL data is purely imaginary, `conj ξ = -ξ`, so its pairing is alternating.

## References

* The existence of self-annihilating subgroups for this pairing is `New.Variety.exists_lagrangian`,
  used in `New.Variety.exists_pel`, in `Lib/Shimura/IntegralModel/PELDataExistence.lean` of the
  folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0). The statements here are adapted to
  `T_n = (𝔸_f / Ô)ⁿ` and to the fields of `TauCeti.PELData`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]

/-! ### The pairing on `𝔸_fⁿ` -/

variable (n) in
/-- The pairing `(z, y) ↦ ψ_f(t zᴴ y)` on `𝔸_fⁿ` of a finite adele `t`, biadditive with values in
the circle written additively, the form in which
`AddMonoidHom.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero` takes it. For skew-adjoint
`t` it is the swapped finite Heisenberg datum `TauCeti.finiteHeisenbergDatum`,
whose values lie in `ℂ`. -/
private def finiteAdelePairing (t : 𝔸ᶠ[E]) : (n → 𝔸ᶠ[E]) →+ (n → 𝔸ᶠ[E]) →+ Additive Circle :=
  AddMonoidHom.mk'
    (fun z ↦ AddMonoidHom.mk' (fun y ↦ Additive.ofMul (finiteAdeleAddChar E (t * (star z ⬝ᵥ y))))
      fun y y' ↦ by simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul])
    fun z z' ↦ by ext y; simp [star_add, add_dotProduct, mul_add, AddChar.map_add_eq_mul]

private theorem finiteAdelePairing_eq_zero_iff (t : 𝔸ᶠ[E]) (z y : n → 𝔸ᶠ[E]) :
    finiteAdelePairing n t z y = 0 ↔ finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1 :=
  ofMul_eq_zero

/-- For skew-adjoint `t` the pairing `ψ_f(t zᴴ y)` is alternating: `t yᴴ y` is skew-adjoint, and
`ψ_f` is trivial on skew-adjoint finite adeles. -/
private theorem finiteAdelePairing_self {t : 𝔸ᶠ[E]} (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) (y : n → 𝔸ᶠ[E]) :
    finiteAdelePairing n t y y = 0 := by
  rw [finiteAdelePairing_eq_zero_iff]
  refine finiteAdeleAddChar_eq_one_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff] at ht ⊢
  rw [star_mul, ← star_dotProduct, ht, mul_neg, mul_comm]

/-- For skew-adjoint `t` the pairing `ψ_f(t zᴴ y)` is antisymmetric, as it is alternating. -/
private theorem finiteAdelePairing_swap {t : 𝔸ᶠ[E]} (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) (z y : n → 𝔸ᶠ[E]) :
    finiteAdelePairing n t y z = -finiteAdelePairing n t z y := by
  have h := finiteAdelePairing_self ht (z + y)
  simp only [map_add, AddMonoidHom.add_apply, finiteAdelePairing_self ht, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### Self-annihilating subgroups of `T_n` -/

/-- The upstairs form of
`TauCeti.exists_subset_addSubgroup_mem_iff_forall_finiteAdeleAddChar_eq_one`: a subgroup `L` of
`𝔸_fⁿ` containing the representatives of `S` and the integral vectors, equal to its annihilator in
`𝔸_fⁿ`. It is `AddMonoidHom.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero` on the preimage
`T'` of `T`, whose integral vectors pair trivially with all of `T'`. -/
private theorem exists_addSubgroup_finiteAdele {t : 𝔸ᶠ[E]}
    (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) {T : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    (hT : ∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ T ↔ ∀ z : n → 𝔸ᶠ[E],
      (∀ k, z k ∈ integralAdeles (𝓞 E) E) → finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1)
    {S : Set (n → AdeleQuotient (𝓞 E) E)} (hST : S ⊆ T)
    (hS : ∀ y z : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ S → Submodule.Quotient.mk ∘ z ∈ S →
      finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1) :
    ∃ L : AddSubgroup (n → 𝔸ᶠ[E]), (∀ y, Submodule.Quotient.mk ∘ y ∈ S → y ∈ L) ∧
      (∀ y, (∀ k, y k ∈ integralAdeles (𝓞 E) E) → y ∈ L) ∧
      ∀ y, y ∈ L ↔ ∀ z ∈ L, finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1 := by
  -- the preimage `T'` of `T` in `𝔸_fⁿ`, and the pairing restricted to it
  set T' : AddSubgroup (n → 𝔸ᶠ[E]) := T.comap
    ((Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)).mkQ.compLeft n).toAddMonoidHom
  have hT' (y : n → 𝔸ᶠ[E]) : y ∈ T' ↔ Submodule.Quotient.mk ∘ y ∈ T := Iff.rfl
  set b := ((finiteAdelePairing n t).compl₂ T'.subtype).comp T'.subtype
  have hb (z y : T') : b z y = 0 ↔ finiteAdeleAddChar E (t * (star (z : n → 𝔸ᶠ[E]) ⬝ᵥ y)) = 1 :=
    finiteAdelePairing_eq_zero_iff t _ _
  obtain ⟨H, hsH, hH⟩ := AddMonoidHom.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero b
    (fun y ↦ finiteAdelePairing_self ht (y : n → 𝔸ᶠ[E]))
    (s := {y : T' | Submodule.Quotient.mk ∘ (y : n → 𝔸ᶠ[E]) ∈ S})
    fun z hz y hy ↦ (hb z y).2 (hS y z hy hz)
  -- integral vectors lie in `T'`, and pair trivially with it, hence lie in `H`
  have hintT (o : n → 𝔸ᶠ[E]) (ho : ∀ k, o k ∈ integralAdeles (𝓞 E) E) : o ∈ T' := by
    rw [hT', mk_comp_eq_zero_iff.2 ho]
    exact T.zero_mem
  have hint (o : n → 𝔸ᶠ[E]) (ho : ∀ k, o k ∈ integralAdeles (𝓞 E) E) : ⟨o, hintT o ho⟩ ∈ H := by
    refine (hH _).2 fun w _ ↦ ?_
    change finiteAdelePairing n t w o = 0
    rw [finiteAdelePairing_swap ht,
      (finiteAdelePairing_eq_zero_iff t _ _).2 ((hT w).1 w.property o ho), neg_zero]
  refine ⟨H.map T'.subtype, fun y hy ↦ ⟨⟨y, hST hy⟩, hsH hy, rfl⟩,
    fun o ho ↦ ⟨_, hint o ho, rfl⟩, fun y ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (hb z y).1 ((hH y).1 hy z hz)
  · have hy : y ∈ T' := (hT y).2 fun o ho ↦ h o ⟨_, hint o ho, rfl⟩
    exact ⟨⟨y, hy⟩, (hH _).2 fun w hw ↦ (hb w ⟨y, hy⟩).2 (h w ⟨w, hw, rfl⟩), rfl⟩

/-- **Isotropic sets lie in self-annihilating subgroups**, for the pairing `ψ_f(t zᴴ y)` with
skew-adjoint `t`. Let `T ⊆ (𝔸_f / Ô)ⁿ` consist of the classes `[y]` with `ψ_f(t zᴴ y) = 1` for
every integral `z`, and let `S ⊆ T` be a set of classes on which the pairing is trivial. Then `S`
lies in a subgroup `Λ ⊆ T` that is its own annihilator: `[y] ∈ Λ` exactly when `ψ_f(t zᴴ y) = 1`
for every `z` with `[z] ∈ Λ`.

No finiteness of `T` is needed. The subgroup is obtained by applying
`AddMonoidHom.exists_subset_addSubgroup_mem_iff_forall_apply_eq_zero` to the preimage of `T` in
`𝔸_fⁿ`, where integral vectors pair trivially with everything, and taking its image. -/
theorem exists_subset_addSubgroup_mem_iff_forall_finiteAdeleAddChar_eq_one {t : 𝔸ᶠ[E]}
    (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) {T : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    (hT : ∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ T ↔ ∀ z : n → 𝔸ᶠ[E],
      (∀ k, z k ∈ integralAdeles (𝓞 E) E) → finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1)
    {S : Set (n → AdeleQuotient (𝓞 E) E)} (hST : S ⊆ T)
    (hS : ∀ y z : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ S → Submodule.Quotient.mk ∘ z ∈ S →
      finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1) :
    ∃ Λ : AddSubgroup (n → AdeleQuotient (𝓞 E) E), S ⊆ Λ ∧ Λ ≤ T ∧
      ∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ Λ ↔ ∀ z : n → 𝔸ᶠ[E],
        Submodule.Quotient.mk ∘ z ∈ Λ → finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1 := by
  obtain ⟨L, hSL, hintL, hL⟩ := exists_addSubgroup_finiteAdele ht hT hST hS
  -- `Λ` is the image of `L` in `T_n`; as `L` contains the integral vectors, `[y] ∈ Λ ↔ y ∈ L`
  set π : (n → 𝔸ᶠ[E]) →+ n → AdeleQuotient (𝓞 E) E :=
    ((Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)).mkQ.compLeft n).toAddMonoidHom
  have hmem (y : n → 𝔸ᶠ[E]) : Submodule.Quotient.mk ∘ y ∈ L.map π ↔ y ∈ L := by
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    have hd : ∀ k, (y - x) k ∈ integralAdeles (𝓞 E) E := by
      rw [← mk_comp_eq_zero_iff]
      change π (y - x) = 0
      rw [map_sub, hxy]
      exact sub_self _
    simpa using L.add_mem (hintL _ hd) hx
  refine ⟨L.map π, fun s hs ↦ ?_, fun s hs ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
    exact (hmem y).2 (hSL y hs)
  · obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
    exact (hT y).2 fun z hz ↦ (hL y).1 ((hmem y).1 hs) z (hintL z hz)
  · simp only [hmem]
    exact hL y

/-- If `t = r² t'` with `ψ_f(t' Ô) = 1`, then `ψ_f(t zᴴ y) = 1` for all `y, z` with `r y` and
`r z` integral: `t zᴴ y = t' (r z)ᴴ (r y)`, and `(r z)ᴴ (r y)` is integral. -/
private theorem finiteAdeleAddChar_mul_star_dotProduct_eq_one {t t' : 𝔸ᶠ[E]} {r : ℕ}
    (htr : t = (r : 𝔸ᶠ[E]) ^ 2 * t')
    (ht' : ∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (t' * u) = 1)
    {y z : n → 𝔸ᶠ[E]} (hy : ∀ k, (r : 𝔸ᶠ[E]) * y k ∈ integralAdeles (𝓞 E) E)
    (hz : ∀ k, (r : 𝔸ᶠ[E]) * z k ∈ integralAdeles (𝓞 E) E) :
    finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1 := by
  have h : t * (star z ⬝ᵥ y) =
      t' * ∑ k, star ((r : 𝔸ᶠ[E]) * z k) * ((r : 𝔸ᶠ[E]) * y k) := by
    simp only [htr, dotProduct, Pi.star_apply, Finset.mul_sum, star_mul', star_natCast]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h]
  exact ht' _ (sum_mem fun k _ ↦ mul_mem (star_mem_integralAdeles_iff.2 (hz k)) (hy k))

omit [IsCMField E] [Fintype n] in
/-- The class of `y` is killed by `r` exactly when `r y` is integral. -/
private theorem nsmul_mk_comp_eq_zero_iff {r : ℕ} {y : n → 𝔸ᶠ[E]} :
    r • (Submodule.Quotient.mk ∘ y : n → AdeleQuotient (𝓞 E) E) = 0 ↔
      ∀ k, (r : 𝔸ᶠ[E]) * y k ∈ integralAdeles (𝓞 E) E := by
  have : r • (Submodule.Quotient.mk ∘ y : n → AdeleQuotient (𝓞 E) E) =
      Submodule.Quotient.mk ∘ fun k ↦ (r : 𝔸ᶠ[E]) * y k := by
    ext k
    simp only [Pi.smul_apply, Function.comp_apply, ← nsmul_eq_mul]
    exact (map_nsmul (Submodule.mkQ _) r (y k)).symm
  rw [this, mk_comp_eq_zero_iff]

/-- **A self-annihilating subgroup containing the `r`-torsion.** Let `t = r² t'` be skew-adjoint
with `ψ_f(t' Ô) = 1`, that is with `t'` in the finite adelic ideal of the inverse different
(`TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff`). Let `T ⊆ (𝔸_f / Ô)ⁿ`
consist of the classes `[y]` with `ψ_f(t zᴴ y) = 1` for every integral `z`. Then there is a
subgroup `Λ ⊆ T` that contains every class killed by `r` and is its own annihilator: `[y] ∈ Λ`
exactly when `ψ_f(t zᴴ y) = 1` for every `z` with `[z] ∈ Λ`. These are the conditions
`TauCeti.PELData.mem_lagrangian_iff` and `TauCeti.PELData.mem_lagrangian_of_nsmul_eq_zero` on
the subgroup `Λ` of PEL data. -/
theorem exists_addSubgroup_nsmul_eq_zero_mem_mem_iff_forall_finiteAdeleAddChar_eq_one
    {t t' : 𝔸ᶠ[E]} (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) {r : ℕ} (htr : t = (r : 𝔸ᶠ[E]) ^ 2 * t')
    (ht' : ∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (t' * u) = 1)
    {T : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    (hT : ∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ T ↔ ∀ z : n → 𝔸ᶠ[E],
      (∀ k, z k ∈ integralAdeles (𝓞 E) E) → finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1) :
    ∃ Λ : AddSubgroup (n → AdeleQuotient (𝓞 E) E), Λ ≤ T ∧
      (∀ s : n → AdeleQuotient (𝓞 E) E, r • s = 0 → s ∈ Λ) ∧
      ∀ y : n → 𝔸ᶠ[E], Submodule.Quotient.mk ∘ y ∈ Λ ↔ ∀ z : n → 𝔸ᶠ[E],
        Submodule.Quotient.mk ∘ z ∈ Λ → finiteAdeleAddChar E (t * (star z ⬝ᵥ y)) = 1 := by
  have hST : {s : n → AdeleQuotient (𝓞 E) E | r • s = 0} ⊆ T := fun s hs ↦ by
    obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
    refine (hT y).2 fun z hz ↦ finiteAdeleAddChar_mul_star_dotProduct_eq_one htr ht'
      (nsmul_mk_comp_eq_zero_iff.1 hs) fun k ↦ mul_mem (natCast_mem _ r) (hz k)
  obtain ⟨Λ, hSΛ, hΛT, hΛ⟩ :=
    exists_subset_addSubgroup_mem_iff_forall_finiteAdeleAddChar_eq_one ht hT hST
      fun y z hy hz ↦ finiteAdeleAddChar_mul_star_dotProduct_eq_one htr ht'
        (nsmul_mk_comp_eq_zero_iff.1 hy) (nsmul_mk_comp_eq_zero_iff.1 hz)
  exact ⟨Λ, hΛT, fun s hs ↦ hSΛ hs, hΛ⟩

/-! ### PEL data -/

namespace PELData

variable {Φ : CMType E} {φ₀ : Φ} (D : PELData E Φ φ₀ n)

/-- The element `ξ` of PEL data is purely imaginary: `conj ξ = -ξ`, as `φ₀(ξ)` has real part
`0`. -/
theorem star_xi : star D.xi = -D.xi := by
  refine (φ₀ : E →+* ℂ).injective ?_
  rw [star_eq_complexConj, complexEmbedding_complexConj, map_neg]
  exact Complex.ext (by simp [D.re_xi φ₀]) (by simp)

/-- The image of `ξ` in the finite adeles is skew-adjoint, so the pairing `ψ_f(ξ zᴴ y)` of PEL
data is alternating, and
`TauCeti.exists_subset_addSubgroup_mem_iff_forall_finiteAdeleAddChar_eq_one` applies to it. -/
theorem algebraMap_xi_mem_skewAdjoint : algebraMap E 𝔸ᶠ[E] D.xi ∈ skewAdjoint 𝔸ᶠ[E] := by
  rw [skewAdjoint.mem_iff, ← algebraMap_star_comm, D.star_xi, map_neg]

end PELData

end TauCeti
