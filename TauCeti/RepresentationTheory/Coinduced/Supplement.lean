/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Precomp
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Restricting coinduction to a supplement

Let `H` and `K` be subgroups of a group `G` and `σ` a representation of `H`. Restricting a function
in the coinduction `σ.coind H.subtype` to `K` gives a function on `K` that is left covariant under
`H ∩ K`, that is, a function in the coinduction from `H ∩ K` to `K` of the restriction of `σ`. This
restriction map commutes with right translation by `K`.

If `G = H K`, the restriction map is bijective: a function `f` in the coinduction is determined by
its values on `K` through `f (h * k) = σ h (f k)`, and every `(H ∩ K)`-covariant function `φ` on `K`
extends to `G` by `h * k ↦ σ h (φ k)`, which is well defined because two decompositions
`h * k = h' * k'` differ by the element `h'⁻¹ * h = k' * k⁻¹` of `H ∩ K`. So the restriction of
`Ind_H^G σ` to `K` is `Ind_{H ∩ K}^K σ`. This is the case of a single double coset `H \ G / K` of
the Mackey restriction formula. For a parabolic subgroup `P` and a maximal compact subgroup `K` of
a reductive group with `G = P K` (the Iwasawa decomposition), it is the *compact picture* of a
representation induced from `P`: its vectors are the functions on `K` covariant under `P ∩ K`.

For a topological group `G` and an open subgroup `K`, a vector is smooth for `G` exactly when it is
smooth for `K` (`Representation.mem_smoothVectors_comp_subtype_iff`), so under `G = H K`
restriction also identifies the smooth induction, the smooth vectors of `σ.coind H.subtype`, with
the smooth vectors of the coinduction from `H ∩ K` to `K`.

The representation of `H ∩ K` is any `τ` that acts through `σ`, rather than the composite of `σ`
with the inclusion, so that a character of `H` given by a different formula on `H ∩ K` can be used
directly.

## Main definitions

* `Representation.coindRes σ τ hτ`: restriction to `K` of the coinduction `σ.coind H.subtype`, a
  `K`-equivariant map to the coinduction of `τ` from `H ∩ K` to `K`.
* `Representation.coindResEquivOfMulEqUniv σ τ hτ hHK`: under `G = H K`, this restriction is an
  isomorphism of representations of `K`.

## Main results

* `Representation.coindRes_injective`: under `G = H K`, a coinduced function is determined by its
  restriction to `K`.
* `Representation.coindRes_surjective`: under `G = H K`, every `(H ∩ K)`-covariant function on `K`
  extends to a function in the coinduction.
* `Representation.coindResEquivOfMulEqUniv_symm_apply_mul`: the extension takes the value
  `σ h (φ k)` at `h * k` (and `φ k` at `k`, `Representation.coindResEquivOfMulEqUniv_symm_apply`).
* `Representation.coindRes_mem_smoothVectors_iff`,
  `Representation.coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff`: for `K` open and
  `G = H K`, a coinduced function is smooth exactly when its restriction to `K` is, so restriction
  identifies smooth induction `Ind_H^G σ` with the smooth vectors of `Ind_{H ∩ K}^K σ`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4 and §3.1.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open scoped Pointwise

namespace Representation

variable {A G W : Type*} [Semiring A] [Group G] [AddCommMonoid W] [Module A W]
  {H K : Subgroup G} (σ : Representation A H W) (τ : Representation A ↥(H ⊓ K) W)

/-- **Restriction of coinduction to `K`.** For a representation `τ` of `H ∩ K` acting through `σ`,
restricting functions on `G` to `K` is a `K`-equivariant map from the coinduction
`σ.coind H.subtype`, restricted to `K`, to the coinduction of `τ` from `H ∩ K` to `K`. -/
def coindRes (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x)) :
    Representation.IntertwiningMap ((σ.coind H.subtype).comp K.subtype)
      (τ.coind (Subgroup.inclusion inf_le_right)) :=
  coindPrecomp (α := Subgroup.inclusion inf_le_left) (MonoidHom.ext fun _ ↦ rfl) hτ

variable {σ τ}

/-- `coindRes` restricts a function on `G` to `K`. -/
@[simp]
theorem coindRes_apply (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (f : σ.coindV H.subtype) (k : K) :
    (coindRes σ τ hτ f).val k = f.val k :=
  coindPrecomp_apply _ hτ f k

/-- **A coinduced function is determined by its restriction to a supplement.** Under `G = H K`,
two functions in the coinduction `σ.coind H.subtype` with the same values on `K` are equal. -/
theorem coindRes_injective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Injective (coindRes σ τ hτ) :=
  coindPrecomp_injective _ hτ (Subgroup.exists_mul_eq_of_mul_eq_univ hHK)

/-- An element of `K` and an element of `H` with the same image in `G` come from `H ∩ K`. -/
private theorem exists_inclusion_eq (k : K) (h : H) (hkh : K.subtype k = H.subtype h) :
    ∃ x : ↥(H ⊓ K), Subgroup.inclusion inf_le_right x = k ∧ Subgroup.inclusion inf_le_left x = h :=
  ⟨⟨k, (congrArg (· ∈ H) hkh).mpr h.property, k.property⟩, rfl, Subtype.ext hkh⟩

/-- Under `G = H K`, restriction to `K` is a bijection from the coinduction `σ.coind H.subtype` onto
the `(H ∩ K)`-covariant functions on `K`. -/
theorem coindRes_bijective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Bijective (coindRes σ τ hτ) :=
  coindPrecomp_bijective _ hτ (Subgroup.exists_mul_eq_of_mul_eq_univ hHK) exists_inclusion_eq

/-- **Extension from a supplement.** Under `G = H K`, every `(H ∩ K)`-covariant function on `K` is
the restriction of a function in the coinduction `σ.coind H.subtype`. -/
theorem coindRes_surjective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Surjective (coindRes σ τ hτ) :=
  (coindRes_bijective hτ hHK).surjective

variable (σ τ) in
/-- **Restriction of coinduction to a supplement.** If `G = H K`, restricting functions to `K`
identifies the coinduction `σ.coind H.subtype`, restricted to `K`, with the coinduction to `K` of a
representation `τ` of `H ∩ K` acting through `σ`. -/
noncomputable def coindResEquivOfMulEqUniv
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Representation.Equiv ((σ.coind H.subtype).comp K.subtype)
      (τ.coind (Subgroup.inclusion inf_le_right)) :=
  coindPrecompEquiv (α := Subgroup.inclusion inf_le_left) (MonoidHom.ext fun _ ↦ rfl) hτ
    (Subgroup.exists_mul_eq_of_mul_eq_univ hHK) exists_inclusion_eq

/-- `coindResEquivOfMulEqUniv` restricts a function on `G` to `K`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_apply (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (f : σ.coindV H.subtype) (k : K) :
    (coindResEquivOfMulEqUniv σ τ hτ hHK f).val k = f.val k :=
  coindPrecompEquiv_apply _ hτ _ exists_inclusion_eq f k

/-- The isomorphism `coindResEquivOfMulEqUniv` is the restriction map `coindRes`. -/
theorem coe_coindResEquivOfMulEqUniv (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    ⇑(coindResEquivOfMulEqUniv σ τ hτ hHK) = coindRes σ τ hτ :=
  coe_coindPrecompEquiv _ hτ _ exists_inclusion_eq

/-- The inverse of `coindResEquivOfMulEqUniv` extends an `(H ∩ K)`-covariant function `φ` on `K`
by `h * k ↦ σ h (φ k)`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_symm_apply_mul
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (φ : τ.coindV (Subgroup.inclusion inf_le_right)) (h : H) (k : K) :
    ((coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ).val (h * k) = σ h (φ.val k) :=
  coindPrecompEquiv_symm_apply_mul _ hτ _ exists_inclusion_eq φ h k

/-- The inverse of `coindResEquivOfMulEqUniv` extends an `(H ∩ K)`-covariant function `φ` on `K`:
its value at `k ∈ K` is `φ k`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_symm_apply
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (φ : τ.coindV (Subgroup.inclusion inf_le_right)) (k : K) :
    ((coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ).val k = φ.val k :=
  coindPrecompEquiv_symm_apply _ hτ _ exists_inclusion_eq φ k

/-! ### Smooth vectors -/

section SmoothVectors

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Smoothness in the compact picture.** For an open subgroup `K` with `G = H K`, a function in
the coinduction `σ.coind H.subtype` is smooth for `G` exactly when its restriction to `K` is smooth
for `K`. -/
theorem coindRes_mem_smoothVectors_iff (hK : IsOpen (K : Set G))
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) {f : σ.coindV H.subtype} :
    coindRes σ τ hτ f ∈ (τ.coind (Subgroup.inclusion inf_le_right)).smoothVectors ↔
      f ∈ (σ.coind H.subtype).smoothVectors := by
  rw [← coe_coindResEquivOfMulEqUniv hτ hHK, ← mem_smoothVectors_comp_subtype_iff _ hK,
    mem_smoothVectors_iff, mem_smoothVectors_iff, Equiv.stabilizer_apply]

/-- **Smoothness of the extension from the compact picture.** For an open subgroup `K` with
`G = H K`, the extension to `G` of an `(H ∩ K)`-covariant function `φ` on `K` is smooth for `G`
exactly when `φ` is smooth for `K`. -/
theorem coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff (hK : IsOpen (K : Set G))
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    {φ : τ.coindV (Subgroup.inclusion inf_le_right)} :
    (coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ ∈ (σ.coind H.subtype).smoothVectors ↔
      φ ∈ (τ.coind (Subgroup.inclusion inf_le_right)).smoothVectors := by
  rw [← coindRes_mem_smoothVectors_iff hK hτ hHK, ← coe_coindResEquivOfMulEqUniv hτ hHK,
    Equiv.apply_symm_apply]

end SmoothVectors

end Representation
